# Record of the check

Date: 25 December 2026. Lean sources as in commit e77aa6f, plus `GateBlock`, `GateLimit` and `GateAxioms` (Theorem G), which were
added later the same day and checked in the same way. Fresh clone, Lean 4.38.0-rc2, Mathlib at tag
v4.38.0-rc2 (3b556f815b813d7d43e156c4ffc2c07abb413ce0), as pinned in `lake-manifest.json`.

1. `lake exe cache get && lake build`: "Build completed successfully (18581 jobs)."
2. `lake env lean SuperGap/X.lean` for X = SignedAxioms, ThresholdAxioms, StackAxioms, SgnAxioms, GateAxioms, Axioms:
   79 `#print axioms` lines. 78 give `[propext, Classical.choice, Quot.sound]`, one gives `[propext]`.
   No `sorryAx`.
3. `./replay.sh`:

```
corollary4_signed: Lean default kernel accepts the solution
thresholdA_gen_bits: Lean default kernel accepts the solution
thresholdA_bits: Lean default kernel accepts the solution
thresholdB: Lean default kernel accepts the solution
thresholdC_limit: Lean default kernel accepts the solution
thresholdCS_limit: Lean default kernel accepts the solution
thresholdD_limit: Lean default kernel accepts the solution
thresholdD_upper: Lean default kernel accepts the solution
sparse_fails: Lean default kernel accepts the solution
sparseS_fails: Lean default kernel accepts the solution
thresholdCS_upper_net: Lean default kernel accepts the solution
stacking: Lean default kernel accepts the solution
Edge.stacking_sharp: Lean default kernel accepts the solution
Edge.stacking_upper: Lean default kernel accepts the solution
Sgn.sgn_sharp: Lean default kernel accepts the solution
Sgn.sgn_upper: Lean default kernel accepts the solution
Edge.gates_sharp: Lean default kernel accepts the solution
Edge.gates_upper: Lean default kernel accepts the solution
```

Earlier builds of this branch used `run.sh` with a Mathlib checkout three days newer than the pinned tag
(36878561658c0677ba31eeff99ee19d71aa02b39). They passed as well.

This shows that the Lean statements are proved. It does not show that they say what a reader expects. For
that, compare them with the statements in `notes/`.
