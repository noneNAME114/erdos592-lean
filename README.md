# erdos592-lean

A Lean 4 formalization of the **three-summand case of Erdős Problem 592** —
the last open case of the problem (γ = exactly three indecomposable summands,
smallest β = ω³; Hajnal–Larson, *Handbook of Set Theory* §10, Question 10.2,
open since 1987).

The companion papers — "The First Three-Summand Case of Erdős Problem 592"
and "The Three-Summand Family of Erdős Problem 592" — are under review at
*Annals of Pure and Applied Logic* (Paper 1: manuscript APAL-D-26-00295).
Manuscripts: [erdos592-three-summand](https://github.com/noneNAME114/erdos592-three-summand).

## Status

Formalization proceeds in bricks, following `erdos592_lean_survey.md`;
the running log is `PROGRESS.md`.

- **Bricks 0–6: complete** — statement and equivalence lemmas; the Schipperus
  machinery built from scratch (W_α trees, simultaneous games, Δδ labels,
  good trees — none of this exists in Mathlib): partition API, Φ termination
  metric, (EXT) extension step, preservation lemma and the (S3)/(S4) machinery.
- **Brick 7 (in progress):** γ=3 assembly — the target theorem
  `Erdos592GammaThree`. Part 1 done: the completion theorem at the
  ledger level (`thm:completion`: a finite chain of ledger steps from
  any well-formed state to a complete state).
- **Brick 8 (planned):** the three-summand family `Erdos592ThreeSummandFamily`.

As of 2026-12-05: **437 declarations** in `Audit.lean`, full build green,
**zero `sorry`**. Every audited declaration depends only on the three standard
axioms `[propext, Classical.choice, Quot.sound]` or a subset of them.
One known residual inside brick 6 (successor-node realizability for a general
X-set) is recorded openly in `PROGRESS.md`.

The target theorem is **not yet proved in Lean** — this repository reports
only compiled, axiom-audited facts.

## Verify it yourself

Toolchain: Lean 4.33.1 via elan (see `lean-toolchain`). Mathlib is pinned —
never run `lake update`. The formal-conjectures dependency is expected at the
relative path `../erdos128/formal-conjectures` (pin `9097e2f`).

```sh
lake build                 # full build
lake env lean Audit.lean   # axiom audit: no sorryAx, standard axioms only
```

GitHub CI runs the full build plus the axiom audit on every push and fails
if `sorryAx` appears anywhere.

## Rules of the house

- A proof counts only if the Lean kernel accepts it: **no `sorry`,
  no `native_decide`, no custom axioms.**
- Steps that cannot yet be proved stay out of the commits and are recorded
  as blockers in `PROGRESS.md`.

## Author

Haojia Jiang ([@noneNAME114](https://github.com/noneNAME114)),
Zhongkai University of Agriculture and Engineering.
