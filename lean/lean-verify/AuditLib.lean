/-
Closure audit of the P2 Lean formalization (lean-p2, library P2) and of the fidelity bridge
(fidelity-bridge: libraries P2FidelityA, P2FidelityB, FidelityBridge). NOT part of any library.
Copied from <RESEARCH_ROOT>/tauceti-audit/AuditLib.lean (itself adapted from the audit of an earlier,
separate Lean formalization by the same author; same `fullClosure`), with: the P2 / fidelity-bridge
roots, the package split extended by P2 and the fidelity-bridge libraries, the statement (type) of
each root printed, and library scans of every imported P2, fidelity-bridge and TauCeti module.
Run from the fidelity-bridge Lake project (see scripts/run-audit.sh):
  lake env lean Audit.lean       (Audit.lean: import AuditLib + the audited modules)
Environment variables:
  AUDIT_DECLS  space-separated roots (default: `defaultRoots`)
  AUDIT_OUT    directory for closure listings (default: current directory)

For each root: the full constant closure (types, definition values, theorem proofs, opaque
values, inductive constructors/recursors) and in it the axioms (required: exactly propext,
Classical.choice, Quot.sound), sorryAx, Lean.ofReduceBool/ofReduceNat (native_decide),
Lean.trustCompiler, opaque/partial/unsafe/@[extern]/@[implemented_by] constants, and the per-package
split (P2 / fidelity bridge / TauCeti / Mathlib / Mathlib deps / core).
-/
import Lean

open Lean Meta Elab Command

/-- Full closure: types, definition values, theorem proofs, opaque values, inductive ctors/recs. -/
partial def fullClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots.toList
  while !stack.isEmpty do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      match env.find? n with
      | none => pure ()
      | some ci =>
        let mut es := #[ci.type]
        match ci with
        | .defnInfo d => es := es.push d.value
        | .thmInfo t => es := es.push t.value
        | .opaqueInfo d => es := es.push d.value
        | .inductInfo i => for c in i.ctors ++ i.all do stack := c :: stack
        | .ctorInfo c => stack := c.induct :: stack
        | .recInfo r => for c in r.all do stack := c :: stack
        | .quotInfo _ => pure ()
        | .axiomInfo _ => pure ()
        for e in es do
          for c in e.getUsedConstants do
            unless seen.contains c do stack := c :: stack
  return seen

def pkgOf (mod : Name) : String :=
  match mod.getRoot.toString with
  | "Init" | "Std" | "Lean" | "Lake" => "core (Init/Std/Lean)"
  | "Mathlib" => "Mathlib"
  | "Batteries" => "Batteries"
  | "Aesop" | "Qq" | "ProofWidgets" | "Plausible" | "LeanSearchClient" | "ImportGraph" =>
      "other Mathlib deps"
  | "TauCeti" => "TauCeti"
  | "P2" => "P2"
  | "P2FidelityA" | "P2FidelityB" | "FidelityBridge" => "fidelity bridge"
  | s => s!"OTHER ({s})"

def modOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `«<current file>»

def sortNames (a : Array Name) : Array Name := a.qsort (·.toString < ·.toString)

def permittedAxioms : Array Name := #[``Classical.choice, ``Quot.sound, ``propext]

def defaultRoots : Array Name := #[
  `P2.theorem1Honda, `P2.mainStatement_honda, `P2.mainStatement_honda_padicInt, `P2.theorem2,
  `P2.theorem3,
  `FidelityBridge.A_general_iff, `FidelityBridge.B_general_iff,
  `FidelityBridge.A_katzMinQuestion_Honda_Zp, `FidelityBridge.B_Q_Honda,
  `FidelityBridge.A_katzMinQuestion_general_proved, `FidelityBridge.B_Q_general_proved,
  `FidelityBridge.A_katzMinQuestion_W_proved, `FidelityBridge.B_Q_proved,
  `FidelityBridge.B_Q_Zp_proved]

def getRoots : IO (Array Name) := do
  match ← IO.getEnv "AUDIT_DECLS" with
  | some s =>
    let ws := (s.splitOn " ").filter (· ≠ "") |>.map String.toName
    return if ws.isEmpty then defaultRoots else ws.toArray
  | none => return defaultRoots

def forbidden : Array Name := #[``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat,
  `Lean.reduceBool, `Lean.reduceNat, `Lean.trustCompiler]

def usesSorryDirectly (ci : ConstantInfo) : Bool :=
  let es := #[ci.type] ++ ((ci.value? (allowOpaque := true)).toArray)
  es.any (·.getUsedConstants.contains ``sorryAx)

def usesConstDirectly (ci : ConstantInfo) (c : Name) : Bool :=
  let es := #[ci.type] ++ ((ci.value? (allowOpaque := true)).toArray)
  es.any (·.getUsedConstants.contains c)

def closureAxioms (env : Environment) (s : NameSet) : Array Name :=
  sortNames (s.toArray.filter fun c => env.find? c matches some (.axiomInfo _))

def auditOne (n : Name) (writeFiles : Bool := true) : CommandElabM Unit := do
  let env ← getEnv
  let s := fullClosure env #[n]
  let mut counts : Std.HashMap String Nat := {}
  let mut mods : Std.HashMap Name Nat := {}
  let mut opaques : Array Name := #[]
  let mut partials : Array Name := #[]
  let mut unsafes : Array Name := #[]
  let mut externs : Array Name := #[]
  let mut implBy : Array Name := #[]
  let mut lines : Array String := #[]
  for c in sortNames s.toArray do
    let some ci := env.find? c | logWarning m!"constant {c} referenced but not in environment"
    let m := modOf env c
    let pkg := pkgOf m
    counts := counts.insert pkg (counts.getD pkg 0 + 1)
    mods := mods.insert m (mods.getD m 0 + 1)
    if ci matches .opaqueInfo _ then opaques := opaques.push c
    if ci.isPartial then partials := partials.push c
    if ci.isUnsafe then unsafes := unsafes.push c
    if isExtern env c then externs := externs.push c
    if (Compiler.implementedByAttr.getParam? env c).isSome then implBy := implBy.push c
    lines := lines.push s!"{c}\t{m}\t{pkg}"
  if writeFiles then
    let out := ((← IO.getEnv "AUDIT_OUT").getD ".")
    IO.FS.writeFile (System.FilePath.mk out / s!"closure-{n}.tsv") (String.intercalate "\n" lines.toList ++ "\n")
  let axs := closureAxioms env s
  let kind := match env.find? n with
    | some (.thmInfo _) => "theorem" | some (.defnInfo _) => "def" | some (.axiomInfo _) => "AXIOM"
    | some (.opaqueInfo _) => "opaque" | some _ => "other" | none => "MISSING"
  logInfo m!"closure of {n} ({kind}, module {modOf env n}): {s.size} constants in {mods.size} modules"
  if let some ci := env.find? n then
    logInfo m!"  statement: {n}.{ci.levelParams} : {ci.type}"
  for (k, v) in counts.toList.toArray.qsort (·.1 < ·.1) do
    let nm := (mods.toList.filter (fun (m, _) => pkgOf m == k)).length
    logInfo m!"  {k}: {v} constants, {nm} modules"
  let other := (mods.toList.filter (fun (m, _) => (pkgOf m).startsWith "OTHER")).toArray
  logInfo m!"  modules outside core/Mathlib(+deps)/TauCeti/P2/fidelity bridge: {other.map (·.1)}"
  logInfo m!"  axioms in closure: {axs}"
  logInfo m!"  axioms exactly [Classical.choice, Quot.sound, propext]: {axs == permittedAxioms}"
  logInfo m!"  unpermitted axioms in closure: {axs.filter (!permittedAxioms.contains ·)}"
  logInfo m!"  forbidden constants present: {forbidden.filter s.contains}"
  logInfo m!"  sorryAx in closure: {s.contains ``sorryAx}"
  logInfo m!"  Lean.ofReduceBool/ofReduceNat (native_decide) in closure: {s.contains `Lean.ofReduceBool || s.contains `Lean.ofReduceNat}"
  logInfo m!"  partial defs in closure ({partials.size}): {partials}"
  logInfo m!"  unsafe constants in closure ({unsafes.size}): {unsafes}"
  logInfo m!"  opaque constants in closure ({opaques.size}): {opaques}"
  logInfo m!"  @[extern] constants in closure ({externs.size}): {externs}"
  logInfo m!"  @[implemented_by] constants in closure ({implBy.size}): {implBy}"
  let nonCore := (externs ++ implBy ++ opaques).filter fun c => pkgOf (modOf env c) != "core (Init/Std/Lean)"
  logInfo m!"  @[extern]/@[implemented_by]/opaque constants outside core (Init/Std/Lean): {nonCore}"

/-- Scan every declaration of the modules selected by `inLib`. -/
def libraryScan (label : String) (inLib : Name → Bool) (writeModules : Option String) : CommandElabM Unit := do
  let env ← getEnv
  let mut mods : Array Name := #[]
  let mut decls : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if inLib m then
      mods := mods.push m
      decls := decls ++ env.header.moduleData[i]!.constNames
  let mut axiomDecls : Array Name := #[]
  let mut sorryDecls : Array Name := #[]
  let mut nativeDecls : Array Name := #[]
  let mut unsafes : Array Name := #[]
  let mut partials : Array Name := #[]
  let mut opaques : Array Name := #[]
  let mut externs : Array Name := #[]
  let mut implBy : Array Name := #[]
  let mut thmNoValue : Nat := 0
  let mut nThm : Nat := 0
  let mut nPrivate : Nat := 0
  for c in decls do
    let some ci := env.find? c | continue
    if isPrivateName c then nPrivate := nPrivate + 1
    if ci matches .axiomInfo _ then axiomDecls := axiomDecls.push c
    if let .thmInfo t := ci then
      nThm := nThm + 1
      if t.value.getUsedConstants.isEmpty && !t.value.isLambda then thmNoValue := thmNoValue + 1
    if usesSorryDirectly ci then sorryDecls := sorryDecls.push c
    if usesConstDirectly ci `Lean.ofReduceBool || usesConstDirectly ci `Lean.ofReduceNat then
      nativeDecls := nativeDecls.push c
    if ci.isUnsafe then unsafes := unsafes.push c
    if ci.isPartial then partials := partials.push c
    if ci matches .opaqueInfo _ then opaques := opaques.push c
    if isExtern env c then externs := externs.push c
    if (Compiler.implementedByAttr.getParam? env c).isSome then implBy := implBy.push c
  let cl := fullClosure env decls
  let axs := closureAxioms env cl
  if let some fname := writeModules then
    let out := ((← IO.getEnv "AUDIT_OUT").getD ".")
    IO.FS.writeFile (System.FilePath.mk out / fname)
      (String.intercalate "\n" ((sortNames mods).map toString).toList ++ "\n")
  logInfo m!"{label}: {mods.size} modules, {decls.size} declarations ({nThm} theorems, {nPrivate} private names)"
  logInfo m!"{label}: theorems with a trivial/absent proof term: {thmNoValue}"
  logInfo m!"{label}: axiom declarations: {sortNames axiomDecls}"
  logInfo m!"{label}: declarations whose type or value uses sorryAx: {sortNames sorryDecls}"
  logInfo m!"{label}: declarations using Lean.ofReduceBool/ofReduceNat: {sortNames nativeDecls}"
  logInfo m!"{label}: unsafe declarations ({unsafes.size}): {sortNames unsafes}"
  logInfo m!"{label}: partial declarations ({partials.size}): {sortNames partials}"
  logInfo m!"{label}: opaque declarations ({opaques.size}): {sortNames opaques}"
  logInfo m!"{label}: @[extern] declarations ({externs.size}): {sortNames externs}"
  logInfo m!"{label}: @[implemented_by] declarations ({implBy.size}): {sortNames implBy}"
  logInfo m!"{label}: closure of all declarations: {cl.size} constants"
  logInfo m!"{label}: axioms in closure: {axs}"
  logInfo m!"{label}: axioms in closure within [Classical.choice, Quot.sound, propext]: {axs.all permittedAxioms.contains}"
  logInfo m!"{label}: sorryAx in closure: {cl.contains ``sorryAx}"
  logInfo m!"{label}: native_decide (ofReduceBool/ofReduceNat) in closure: {cl.contains `Lean.ofReduceBool || cl.contains `Lean.ofReduceNat}"

elab "#p2ClosureAudit" : command => do
  let auditRoots ← getRoots
  logInfo m!"audit roots ({auditRoots.size}): {auditRoots}"
  for n in auditRoots do
    unless (← getEnv).contains n do throwError "audit root {n} not found in environment"
  for n in auditRoots do auditOne n
  let env ← getEnv
  let u := fullClosure env auditRoots
  let mut counts : Std.HashMap String Nat := {}
  for c in u.toArray do
    let k := pkgOf (modOf env c)
    counts := counts.insert k (counts.getD k 0 + 1)
  logInfo m!"union closure of all {auditRoots.size} roots: {u.size} constants; split: {counts.toList.toArray.qsort (·.1 < ·.1)}"
  logInfo m!"union closure axioms: {closureAxioms env u}"
  logInfo m!"union closure forbidden constants present: {forbidden.filter u.contains}"
  let tc := (sortNames u.toArray).filter (fun c => pkgOf (modOf env c) == "TauCeti")
  let tcMods := (tc.map (modOf env ·)).toList.eraseDups.toArray
  logInfo m!"TauCeti constants in union closure: {tc.size}, in {tcMods.size} TauCeti modules: {sortNames tcMods}"
  let out := ((← IO.getEnv "AUDIT_OUT").getD ".")
  IO.FS.writeFile (System.FilePath.mk out / "union-tauceti-constants.txt")
    (String.intercalate "\n" (tc.map fun c => s!"{c}\t{modOf env c}").toList ++ "\n")
  IO.FS.writeFile (System.FilePath.mk out / "union-tauceti-modules.txt")
    (String.intercalate "\n" ((sortNames tcMods).map toString).toList ++ "\n")
  for (pk, fname) in #[("P2", "union-p2-modules.txt"), ("fidelity bridge", "union-fidelity-modules.txt")] do
    let cs := (sortNames u.toArray).filter (fun c => pkgOf (modOf env c) == pk)
    let ms := (cs.map (modOf env ·)).toList.eraseDups.toArray
    logInfo m!"{pk} constants in union closure: {cs.size}, in {ms.size} modules: {sortNames ms}"
    IO.FS.writeFile (System.FilePath.mk out / fname)
      (String.intercalate "\n" ((sortNames ms).map toString).toList ++ "\n")
  libraryScan "all imported P2 modules" (fun m => m.getRoot == `P2) (some "p2-modules-imported.txt")
  libraryScan "all imported fidelity-bridge modules"
    (fun m => m.getRoot == `P2FidelityA || m.getRoot == `P2FidelityB || m.getRoot == `FidelityBridge)
    (some "fidelity-modules-imported.txt")
  libraryScan "all imported TauCeti modules" (fun m => m.getRoot == `TauCeti) (some "tauceti-modules-imported.txt")

/-- Negative control: the same functions applied to the scratch module `NegControl`. -/
elab "#p2ControlAudit" : command => do
  let env ← getEnv
  for n in #[`NegControl.uses_bogus, `NegControl.uses_sorry] do
    unless env.contains n do throwError "control declaration {n} not found"
    auditOne n (writeFiles := false)
  let sB := fullClosure env #[`NegControl.uses_bogus]
  let sS := fullClosure env #[`NegControl.uses_sorry]
  logInfo m!"control: unpermitted axioms in closure of NegControl.uses_bogus (expect [bogus]): {(closureAxioms env sB).filter (!permittedAxioms.contains ·)}"
  logInfo m!"control: axiom set of NegControl.uses_bogus accepted (expect false): {closureAxioms env sB == permittedAxioms}"
  logInfo m!"control: sorryAx in closure of NegControl.uses_sorry (expect true): {sS.contains ``sorryAx}"
  logInfo m!"control: axiom set of NegControl.uses_sorry accepted (expect false): {closureAxioms env sS == permittedAxioms}"
  libraryScan "control: scratch module NegControl" (fun m => m == `NegControl) none

