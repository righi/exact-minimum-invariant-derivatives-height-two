import P2

/-!
# WORK IN PROGRESS — contains `sorry`. Not part of the `P2` library.

Build separately with `lake build P2WIP`.  Stage 3: Theorem 3 is reduced in the library to
`P2.TypicalizationHyp` (`P2.theorem3_of_typicalization`, `P2/Theorem3Reduction.lean`).  The
hypothesis is discharged, with no sorry, in `P2/Theorem3.lean` (`P2.typicalizationHyp`,
`P2.theorem3`) from TauCeti's `Typical` and `Typical/Universal` modules, whose oleans are not yet
built in this project (see `lean-stage3.md`).  Once they are, `P2.lean` imports `P2.Theorem3` and
this target is deleted.
-/

namespace P2

-- Stage 3 complete: `P2.theorem3 : Theorem3Spec p` is proved in `P2/Theorem3.lean` (no sorry).

end P2
