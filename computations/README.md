# Computations package for P2 draft v3.2

This package reproduces every numerical claim in `../proof-v3.2.md` (exact minimum of
ord_p (D^n f)(0) at height two). Each check prints `PASS` or `FAIL` against the value stated
in the paper, and each script exits non-zero if any check fails.

- **Language:** pure Python 3, standard library only (`fractions`, `math`, `hashlib`). No numpy or sympy.
- **Arithmetic:** exact throughout, using Python integers, `Fraction`, or residues modulo p^M.
  Residues are used only for p-integral quantities. M is chosen above every valuation that must be
  exact, and the scripts assert this. `s03` also recomputes with 40 extra 2-adic digits as a check.
- **Randomness:** none. The "random" coordinates are derived deterministically from SHA-256
  (`p2lib.hash_int`), so every run gives identical output.
- **Tested with:** Python 3.14.4 on Linux x86-64, one core.

## How to run

```
cd computations
bash run_all.sh                         # all scripts; about 27 s in total
python3 -I -B s03_theorem1.py           # or any single script
```

`run_all.sh` does three things:
- writes each script's output to `out/<script>.txt` and a summary to `out/SUMMARY.txt`;
- regenerates `SHA256SUMS`;
- prints `ALL CHECKS PASSED`, or `SOME CHECKS FAILED` with exit status 1.

To use a different interpreter, set `PYTHON=/path/to/python3`.

## Scripts

| script | paper items | checks | time (s) |
|---|---|---|---|
| `p2lib.py` | shared library: valuations; A(n), r(n), j(n), c(r); power series over Q or Z/p^M; reversion and composition; the recursion X(n+1,j) = j·Σ_{i≥j−1} X(n,i)v_{i−j+1} for X(n,k) = (D^n t^k)(0); Honda, Hazewinkel and Lubin–Tate logarithms; bivariate laws | — | — |
| `s01_arithmetic.py` | Lemma 2.2, base case of Lemma 2.3, Claim 2.4, ties, Key Lemma Steps 2–3, Remark 2.5, Corollary 1, [BK, Prop. 3.3] inequality | 13 | 1.2 |
| `s02_honda_law.py` | integrality of G₂ (I1), Lemma 2.1 against the group law, (I5), e(z) for p = 2, identity (2.6.1) of Remark 2.6 | 15 | 0.8 |
| `s03_theorem1.py` | Theorem 1(a), (b); Remarks 4.1, 4.2, 2.7(iii); Corollary 1; mutation and precision tests | 58 | 10.5 |
| `s04_keylemma.py` | recursion (∗∗), Key Lemma, tie and sharp counts 197/98, 71/24, 36/21 (and p = 7), Remark 3.2 supports | 27 | 0.4 |
| `s05_lagrange.py` | Lemma 7.1 against direct iteration of D; Remark 4.3 (93 orders, first n = 46) | 7 | 2.5 |
| `s06_theorem2_examples.py` | Katz's G(α) (Theorem 2), with integrality to total degree 40/40/60; Lubin–Tate laws outside (L2) | 44 | 0.6 |
| `s07_theorem3.py` | Theorem 3 on 80 non-p-typical laws; Lemma 6.2 (θ integral); Remark 6.3; naive witness; controls | 86 | 6.5 |
| `s08_remark61.py` | Remark 6.1: exact counterexamples and pseudo-random coordinates (scheme in the docstring) | 10 | 4.4 |
| `s09_hypotheses.py` | Remark 6.4, Proposition 6.5, Remarks 6.6 and 6.7 (Z_p×Z_p, Z₂[√2], Z₃[√3], Z₂[y]/(y²), height 3, Z_p[√p]) | 29 | 0.2 |

Each script's docstring states exactly what it checks, the ranges, and the expected values.
Lines marked `INFO` report observations, such as counts or residues, that the paper quotes as
observations rather than as checked claims.

## Expected output (`out/SUMMARY.txt`, run of 3 December 2026)

```
SUMMARY s01_arithmetic: 13 PASS, 0 FAIL, 1.2 s   (wall 1.2 s)
SUMMARY s02_honda_law: 15 PASS, 0 FAIL, 0.8 s   (wall 0.8 s)
SUMMARY s03_theorem1: 58 PASS, 0 FAIL, 10.5 s   (wall 10.5 s)
SUMMARY s04_keylemma: 27 PASS, 0 FAIL, 0.4 s   (wall 0.4 s)
SUMMARY s05_lagrange: 7 PASS, 0 FAIL, 2.5 s   (wall 2.6 s)
SUMMARY s06_theorem2_examples: 44 PASS, 0 FAIL, 0.6 s   (wall 0.7 s)
SUMMARY s07_theorem3: 86 PASS, 0 FAIL, 6.5 s   (wall 6.5 s)
SUMMARY s08_remark61: 10 PASS, 0 FAIL, 4.4 s   (wall 4.4 s)
SUMMARY s09_hypotheses: 29 PASS, 0 FAIL, 0.2 s   (wall 0.3 s)
Python 3.14.4
ALL CHECKS PASSED
```

In total there are 289 checks, all passing. The timings will vary by machine.

## Checksums (`SHA256SUMS`)

```
81b1ef560b633bcba9b8bbba535fe7a9e24c4915e56fe55d28a688c6c3cb5a4c  p2lib.py
17873945cf5fa69521b2f4145acda433459da40aec315a7a9210dd16a63be5c2  s01_arithmetic.py
b0b1804326ae3af2d756524145e9508a9e81f5c39b8b5484bbe0e5d4efe6139c  s02_honda_law.py
24894005babeb23b98e52046bf1ec8925d5188384e3d8cbcd5b60ba3a8e60946  s03_theorem1.py
f31ed648f71bfc0862927eab74ac1d4f32823dd6aeaf7911d383bdad9ca2b236  s04_keylemma.py
c732a2d070b4f3a537de9027eab720aec29c02c7d53d98806acb1b36abb5d197  s05_lagrange.py
1e6e1e292b5838fe992a0ccfd4fbd331ca131639e574b319272cc085cbf2d17b  s06_theorem2_examples.py
912c1f666b19265c305a4fb03f5f14b91353057aa99aea5e0a4d658ddd348017  s07_theorem3.py
e091c4888985834040cfb49c0b28eaf7fff8953cbce98d387b660e2b88d326b4  s08_remark61.py
bf3466dfb9c926d6d7167789113d0e68a640397cb8128009e86a16dc2560b0dd  s09_hypotheses.py
0cbd206d90c19d6bcb691bee0af7f45c5cbf16977606c88cb8742dc38e760557  run_all.sh
```

To verify, run `sha256sum -c SHA256SUMS`. Note that `run_all.sh` regenerates this file, so check before running.

## Scope and independence

The package was written afresh for draft v3.2 and imports none of the earlier scripts. Its basic
tool is direct iteration of D, through the recursion above. `s04` computes Δ_q from Lemma 2.1,
and `s02` checks Lemma 2.1 against the bivariate group law. The package checks numerical claims
only. It proves nothing, and it has so far been run only by its author, an AI agent.

License: Apache-2.0.
