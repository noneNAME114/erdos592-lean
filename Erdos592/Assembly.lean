/-
Brick 7 (part 4): the TSAL-3 interface, in conditional form.

The 21:08 round established that the pipeline from a completed scheduled
play (`IterState.exists_complete_sched_state`, brick 7 part 3) to
`Erdos592GammaThree` does not exist in Lean yet: the dichotomy (paper
step 3), the Builder branch (step 4), the Erdős–Milner reduction
(step 6) and the `σ`-strategy interface that turns a completed play into
TSAL-3's colour-`1` triangle are all missing (only `otW_three`, the
representation step 1, is proved). This file nails the interface down:

* §1 transports colourings between the ordinal side
  `(ω ^ (ω ^ 3)).ToType` and the tree side `W₃` (proved, from
  `otW_three`): `w3OrderIso`, the colouring pullback `treeColoring`,
  and the two transport lemmas that carry a homogeneous set and a
  colour-`1` triangle across.
* §2 the good-pair interface: `Blk`, the oscillation partition and
  `GoodPair`, following Schipperus's thesis definition (equal `Blk`,
  or disjoint `Seq`s, good induced partitions, disjoint `Full` sets,
  and the two min-order conditions).
* §3 the `σ`-strategy interface: `ArchitectStrategy` (a strategy for
  one pair game, over the existing `GamePlay`), `GamePlay.Follows`,
  the reading `CompleteStateReading` of a completed state as three
  pairwise-good trees whose pair projections follow `σ` and are
  `H`-big, and `IsWinningArchitect`.
* §4 the conditional TSAL-3 theorem: from a winning `σ` and a reading
  of the completed scheduled state, the colour-`1` triangle
  (`Triangle`). The completed state itself is supplied by brick 7 part
  3; the reading is the outstanding hypothesis.
* §5 the conditional assembly: dichotomy + Builder branch + TSAL-3 +
  Erdős–Milner reduction (as explicit hypotheses) imply
  `Erdos592GammaThree`.

What is NOT done here (named open items, to be discharged one by one):
* (R-σ) the reading hypothesis of `tsal3_of_complete_state`: read
  three pairwise-good trees off a completed scheduled state, with all
  three pair projections following `σ` and `H`-big. Two sub-gaps:
  the projection plays `G'.play.play.plays` are currently stubs — no
  step ever extends them (`StrongPlay.extend` carries `plays` over
  unchanged) — so projection maintenance has to be built before the
  "follows `σ`" conjunct can be discharged; and the three trees
  themselves have to be extracted from the completed state (the
  iteration builds a single labelled tree; the three trees of the
  paper are not yet Lean objects). Projection maintenance is now
  built in stages: the three-tree simultaneous iteration
  (`GameIter.lean`, section `ThreeTree`), the σ-generation table
  (`Assembly.lean`, section `SigmaTable`), and the table-wired step
  relations and chains (`Assembly.lean`, section `TableSteps`), with
  `Follows` preservation proved at each level. Built since (2026-12-07
  03:xx round): the balanced-round discipline (`Assembly.lean`,
  section `BalancedRounds`): tree-indexed table steps
  (`TableStepAt`), three steps one per tree with at most one leaf
  step as the first step of the round, each round appending exactly
  two rounds to every pair play (`balancedRound_plays_length`), so
  equal lengths — hence separation — are restored at every round
  boundary, and the balanced chain (`BalancedChain`) keeps every pair
  play following the final table's σ from equal initial lengths and
  initial following alone (`balancedChain_follows`), with no residual
  per-state separation hypothesis. This discharges
  (R-σ-leaf-prefix) for balanced iterations: the leaf refinement
  condition is supplied by the round discipline, not assumed. What
  remains of (R-σ) is the extraction of the three trees from a
  completed state (sub-gap ②).
* Design record (2026-12-06 late round, projection-maintenance
  infrastructure landed): the reading must be σ-TIED, not merely
  σ-compatible-looking. `CompleteStateReading` quantifies the trees
  existentially, so any three pairwise-good trees would discharge
  `hread` formally — but `IsWinningArchitect` then demands `χ = 1` on
  every such triple, which no `σ` can guarantee for arbitrary `χ`
  (e.g. three same-`Blk` scheduled trees are pairwise good by
  `goodPair_of_blk_eq`, yet `χ` may be `0` on their pairs). Such a
  discharge would make the Architect arm of the dichotomy unprovable
  and the conditional TSAL-3 useless. So the trees must be the ones
  the σ-plays build, and the plays must genuinely record the pair
  games: the required construction is the three-tree simultaneous
  iteration of the paper (three trees in parallel, each step's
  Architect moves given by σ-compatible table data, per-pair play
  maintenance). What this round built, as reusable infrastructure
  (`Erdos592/WGame.lean`, section `ProjectionMaintenance`;
  `Erdos592/GameIter.lean`, section `PlaysEmpty`): the two rounds a
  focus step determines (`FocusStep.roundI` / `roundJ`, fresh above
  the bound), the leaf round (`leafRound`), the pair index
  (`pairIdx`, `0 = (0, 1)`, `1 = (0, 2)`, `2 = (1, 2)`), appending a
  round to one pair play while preserving `H`-bigness and the value
  bound (`PartialPlay.appendRound` and its API), the fact that the
  current iteration's plays stay empty along any chain
  (`IterState.plays_empty_of_chain`), the formal σ-compatibility
  predicate (`FocusData.SigmaCompatible`), and the one-step
  σ-following maintenance lemma (`GamePlay.follows_snoc`). Built since
  (2026-12-07 01:xx round): the three-tree simultaneous state
  (`ThreeIterState` with focus/leaf step synchronisation, `GameIter.lean`,
  section `ThreeTree`) and the σ-generation table (`Assembly.lean`,
  section `SigmaTable`): `sigmaGenData` reads the two moves off σ at
  the two current pair plays, so table-generated focus data is
  σ-compatible by construction and table-generated focus steps keep
  every pair play σ-following (`stepFocusGen_follows` /
  `stepFocusTable_follows`); leaf steps keep the plays following the
  σ refined to stay silent at the two current prefixes
  (`stepLeafRefined_follows`, conditional on the play-separation
  hypothesis (R-σ-leaf-prefix)). Built since (2026-12-07 02:xx
  round): the table-wired step relations (`Assembly.lean`, section
  `TableSteps`): `StepFocusTable` / `StepLeafTable` (the tree index is
  part of the relations), the stateful `TableStep` (a focus step keeps
  the table, a leaf step refines its σ to stay silent at the two pair
  prefixes through the stepping tree) with its `ThreeInv` and
  `Follows` preservation, the separation predicate `Separated` with
  the equal-length discharge (`prefix_sep_of_plays_length_eq`), and
  the table chain `TableChain` with its invariant and σ-following
  preservation (`tableChain_threeInv` / `tableChain_follows`, the
  latter quantified over the chain's own reachable states). The
  separation hypothesis is now known NOT to follow from the bare step
  relations (see `Separated`'s doc: the interleaving "tree 1
  leaf-steps twice while tree 0 never steps, then tree 2 steps" makes
  `plays 0` a strict prefix of `plays 2`), since both leaf rounds are
  the same silent round), so it must be supplied by the stepping
  discipline — the balance discipline (equal pair-play lengths,
  restored by every full round of three steps, one per tree) is the
  intended route. Built since (2026-12-07 03:xx round): the
  balanced-round chain theorem (`BalancedRounds` section), which
  supplies separation at every round boundary and preserves
  σ-following along balanced chains with no residual separation
  hypothesis. Built since (2026-12-07 04:xx round): the three-tree
  extraction (`Assembly.lean`, section `ThreeTreeExtraction`): the
  three-tree reading (`ThreeTreeReading`, the analogue of
  `CompleteStateReading` over the genuinely maintained shared plays),
  the extraction theorem (`threeTreeReading_of_complete`, reading a
  complete invariant three-tree state off as its own three ambient
  trees, given `WLT` order, pairwise `GoodPair`, and `σ`-following
  plays), the concrete chain triple (`chainTree 0 < chainTree 1 <
  chainTree 2`, `WLT`-ordered with equal `Blk`, hence pairwise good),
  and the balanced-chain form (`threeTreeReading_of_balancedChain` /
  `threeTreeReading_of_initial_balancedChain`, carrying the reading
  along a balanced chain from the initial state over the chain triple;
  ambient trees and fundamental sequences are preserved by every step,
  round and chain). The single-state play conjuncts are now proved
  vacuous in Lean (`completeStateReading_plays_of_chain`: the completed
  scheduled state's pair plays stay empty, hence follow every `σ` and
  are `H`-big) — so the single-state `hread` reduces to its tree
  content alone, which by design cannot be closed at the single-state
  level in a `σ`-tied way (see the design record above). Built since
  (2026-12-07 05:xx round): the three-tree completion skeleton
  (`Assembly.lean`, section `ThreeTreeCompletion`) and the three-tree
  TSAL-3 interface (`Assembly.lean`, section `ThreeTreeTSAL`): the
  total termination measure `ThreeIterState.totalPhi` (the multiset
  sum of the three trees' Φ's), with every focus/leaf step strictly
  decreasing it (`stepFocus_totalPhi_decrease` /
  `stepLeaf_totalPhi_decrease`, via `syncTwoRounds_phi` — the
  synchronisation keeps the ledger entries, hence Φ — and the
  single-tree ledger-step decrease), every table step and every
  balanced round strictly decreasing it
  (`tableStepAt_totalPhi_decrease` /
  `balancedRound_totalPhi_decrease`), and the conditional completion
  theorem (`exists_balancedChain_to_complete_aux` /
  `exists_balancedChain_to_complete`, well-founded induction on the
  total Φ, the three-tree analogue of
  `IterState.exists_chain_to_complete_any_aux`); the three-tree
  winning notion `IsWinningArchitectThree` and the three-tree
  conditional TSAL-3 (`tsal3_of_threeTreeReading`, consuming the
  reading from `threeTreeReading_of_initial_balancedChain`); and the
  equal starting Φ's of the chain triple (`chainTriple_initial_phi`,
  each initial Φ the single obligation `(3, 1)`). What remains of
  (R-σ): (a) discharging the balanced-round oracle for the chain
  triple — the one open design point is that a balanced round needs a
  step from EVERY tree, but a tree whose Φ already vanished cannot
  step (any ledger step strictly decreases Φ, and `0` is
  Dershowitz–Manna-minimal), so the oracle is only dischargeable on
  states where no tree has finished early; the intended route is
  simultaneous completion — the three chain trees start with equal Φ
  (`chainTriple_initial_phi`) and the oracle takes corresponding
  steps in the three trees, keeping their Φ's equal, so that
  "not complete" implies "every tree unfinished" along the chain.
  BLOCKED (2026-12-07 06:xx round, proved, not asserted): the oracle
  is FALSE for the chain triple (`chainTriple_oracle_false`, section
  `ThreeTreeOracle`) — no balanced round exists from the initial
  chain-triple state, because no tree can take a first step there: a
  focus step at a chain node is impossible (room is necessary,
  `IterState.step_needs_room`: the bound plus one must lie below the
  node's successor count, but every chain node has one child and the
  bound starts at `0`), and the designated node is the label-`2`
  node, not a leaf, so no leaf step applies either
  (`no_step_of_initial_chainTree` /
  `no_leafStep_of_initial_chainTree`, lifted to the triple and to
  rounds by `no_balancedRound_of_initial_chainTriple`). The chain
  triple stays valid as reading content (`WLT`-ordered, pairwise
  good), but it cannot be the iteration's ambient trees: the oracle
  needs roomy trees — nodes with superincreasing successor counts,
  as in the scheduling tree — and which roomy triple replaces the
  chain triple is the next design decision (see `PROGRESS.md`).
  Built since (2026-12-07 07:xx round): the scheduled-variant triple
  (section `SchedTriple`) — three `schedTree` variants
  (`schedTreeVar k`, level-two successor count `k + 2`), `WLT`-ordered
  with equal `Blk` (hence pairwise good), with the reading
  (`threeTreeReading_schedTriple`), equal initial Φ's
  (`schedTriple_initial_phi`), and room at the initial designated node
  (`schedTreeVar_initial_roomAtDesignated`, plus the per-tree
  scheduled-room wrapper `schedTriple_roomAtDesignated`). The oracle
  is STILL false at the scheduled initial state, for a different
  reason (`schedTriple_oracle_false`): a σ whose first answers carry
  positive bounds cannot take a table focus step there
  (`no_stepFocusTableAt_of_schedTab_initial`) — the generated data's
  label cards must match the tree table datum's (`boundA = 0`), since
  a step records its label in the strong play's nodes. Room is not the
  obstruction here; the discharge needs bound-respecting σ (answers'
  bounds fitting the schedule's table bounds) and the label-sharing
  construction, with σ-matched tree tabs — a design decision, see
  `PROGRESS.md`. The ∀-σ oracle as stated in
  `exists_balancedChain_to_complete` is therefore too strong; the
  pipeline needs it only for the (bound-respecting) σ the dichotomy
  produces.
  Built since (2026-12-07 08:xx round): the bound-respecting
  restatement (section `BoundRespecting`, design ruling (F) of the
  08:xx marathon round, flagged to Lewis in the morning report,
  reversible on his veto) — the ∀-σ oracle is replaced by a
  bound-respecting oracle: a balanced round is required only of σ
  that never answer `(true, d > 0)` (`ArchitectStrategy.BoundRespecting`),
  with the σ-matched combined table `schedTripleTab` (position `t :: q`
  reads tree `t`'s own scheduled table at `q`). The restatement is
  justified because a single-tree step only reads a datum's label and
  focus position (`IterState.step` / `StrongPlay.extend`), so only the
  bounds need to agree, not the moves; every scheduled table datum has
  bounds `0`, so bound-respecting is exactly the steppable condition,
  and `refineSilent` preserves it. The first balanced round is proved
  at the scheduled initial state
  (`balancedRound_of_boundRespecting_initial`, steps in increasing
  tree order `0, 1, 2`: after each step the shared bound is the
  stepped tree's common maximum `1`, then `2`, and room
  `bound + 1 < t + 2` holds at each step), and the completion theorem
  is restated in bound-respecting form
  (`exists_balancedChain_to_complete_of_boundRespecting`, same
  Dershowitz–Manna induction, the oracle returning a bound-respecting
  table). The old ∀-σ theorem is kept as is (a true implication).
  What remains of (R-σ) (a): a balanced round for every reachable
  invariant unfinished state under a bound-respecting σ (the first
  round is done; the general state needs `SchedInv` + room along the
  round), and (R-dich) must produce a bound-respecting winning σ (or
  show any winning σ refines to a bound-respecting one without losing
  winning) — see `PROGRESS.md`.
  BLOCKED (2026-12-07 09:xx round, proved, not asserted): the
  bound-respecting balanced-round oracle is FALSE for the scheduled
  triple (`schedTriple_boundRespecting_oracle_false`, section
  `BoundRespecting`) — the first balanced round exists
  (`balancedRound_of_boundRespecting_initial_data`, bound `3` after
  the round, tree `0`'s next designated `[0, 0]`, a level-one node
  with four children, state unfinished with tree `0`'s ledger
  `[(2, 2)]`), but NO second balanced round exists from that state
  (`no_balancedRound_of_tree0_stuck`): every round must step tree
  `0` at its designated `[0, 0]`, a focus step there needs room
  `3 + 1 < 4` (false by exactly one) and the node is no leaf, and the
  stuckness survives the other trees' steps
  (`tree0_facts_of_tableStepAt_ne`: bound only grows, tree `0`'s
  build and ambient tree untouched). Deeper diagnosis (not in Lean):
  even with minimal common maxima in round 1 the route dies at round
  3 on leaf freshness — the scheduled leaf values start at `0` while
  the bound is `≥ 1` after any focus step, so a three-tree leaf step
  (`G.bound < n`) can never fire. Possible rescues (design decisions,
  see `PROGRESS.md`): offset leaf values above the maximum bound,
  multi-leaf rounds, or a different tree family. The single-tree
  schedule oracle (`schedOracle`, `Realize.lean`) is unaffected — its
  leaf steps carry no freshness hypothesis. (R-σ) (a) is therefore
  blocked as stated; (R-dich) still owes a bound-respecting winning
  σ.
  FALSIFIED (2026-12-07 10:xx round, proved, not asserted): no
  balanced chain from the scheduled initial state reaches a complete
  state, for a counting reason (`no_balancedChain_to_complete_schedTriple`,
  section `CountingObstruction`) — the bound-respecting oracle
  hypothesis of `exists_balancedChain_to_complete_of_boundRespecting`
  is unsatisfiable on the scheduled triple
  (`schedTriple_boundRespecting_oracle_false_of_counting`). Each round
  takes at least two focus steps and at most one leaf step, so a chain
  of `n` rounds creates at most `n` leaves but needs at least `2n`
  focus steps; only twelve focus positions exist in the triple
  (`3 + 4 + 5`, `countFocusCreated_le_twelve`), so `n ≤ 6`, but a
  complete state has at least eight created leaves — tree 2's
  level-one node `[0, 0]` alone has eight leaf children, all forced
  created by pending-empty plus `TreeLinked` plus `nextSlot`
  (`complete_leafCreated_ge_eight`). This supersedes the (A) re-basing
  of the 10:00 ruling (leaf-value offset + width re-basing) as a fix
  for (R-σ)(a): it addresses the room/freshness symptoms, but the
  round discipline itself cannot complete on any non-degenerate tree
  family. The fix must change the discipline — the natural candidate
  is leaf rounds (all three trees leaf-step in one round, with a
  single combined σ-refinement at the round-boundary prefixes,
  preserving the +2-per-play length accounting) — together with a
  triple whose trees exhaust their focuses in the same round (equal
  level-two successor counts, WLT carried by the lex order of the leaf
  lists, equal total leaf counts so the trees also finish together).
  (R-σ)(a) is therefore blocked as stated; (R-dich) still owes a
  bound-respecting winning σ.
  Built since (2026-12-07 12:xx round): the (A′) leaf-round discipline
  (section `LeafRounds`) — the combined boundary refinement
  (`ArchitectStrategy.refineSilentLeaf`, silencing σ at the three
  boundary plays and their one- and two-leaf-round extensions, proved
  following-preserving at equal-length boundaries by length alone),
  the table-fixed leaf step (`ThreeIterState.StepLeafAt`), the leaf
  round (`ThreeIterState.LeafRound`: three leaf steps, one per tree,
  one combined refinement, +2 per pair play, σ-following, Φ-decreasing,
  bound-respecting-preserving), the mixed chain (`MixedChain`,
  interleaving balanced and leaf rounds, with the same invariant /
  length / separation / following / Φ / completion API as the balanced
  chain), and the count-first check
  (`mixedChainCounted_complete_needs_leafRound`): any mixed chain from
  the scheduled initial state to a complete state uses at most six
  balanced rounds and at least one leaf round — and (6, 1) is
  arithmetically feasible (`leafRound_counts_feasible`), so the
  counting obstruction no longer blocks the route. What remains of
  (R-σ) (a): exhibiting a leaf round from a reachable state (designated
  leaves, freshness, room) and the triple synchronisation (equal
  level-two successor counts, WLT by leaf-list lex order, equal total
  leaf counts); (R-dich) still owes a bound-respecting winning σ.
  BLOCKED (2026-12-07 13:xx round, proved, not asserted): the first
  leaf round does NOT exist on the scheduled triple — three
  independent obstructions (section `FirstLeafRound`). (1) ROOM:
  after the first balanced round no mixed round of either kind exists
  (`no_mixedRound_after_first_balanced`): bound `3`, tree `0` stuck
  at `[0, 0]` (level-one, four children), focus needs `3 + 1 < 4`,
  leaf needs a terminal node. (2) FRESHNESS: every variant's first
  leaf `[0, 0, 0]` carries terminal value `0`
  (`schedTreeVar_leaf_zero_zero_zero`), while a leaf step needs
  `G.bound < n` (`no_stepLeafAt_of_designated_leaf_zero`). (3) SYNC:
  the level-two successor counts are `2, 3, 4` and the total leaf
  counts are `12, 42, 120` (`schedTriple_levelTwo_counts`,
  `schedTriple_totalLeaves`) — both synchronisation requirements
  fail, so the trees cannot finish together under one-step-per-round
  (`schedTriple_sync_fails`). The rescue needs a tree-family change
  — (A) re-basing revived as a companion to (A′) (leaf-value offset
  + first-group widening + equalised total position counts) or a new
  family (C) — a design decision owed to main Muse / Lewis, see
  `PROGRESS.md`. (R-dich) still owes a bound-respecting winning σ.
  (b) is now done in conditional form: `tsal3_of_threeTreeReading`
  takes the completed balanced chain (with a winning final-table σ)
  as its hypothesis; the assembly theorems
  (`gammaThree_of_treeAssembly` / `erdos592GammaThree_of_conditional`)
  still consume the single-state `hTSAL3` until (R-dich) is re-shaped
  to produce three-tree winning.
* (R-dich) the Ramsey dichotomy (paper step 3): for every tree
  colouring, either Architect has a winning strategy or every large
  Builder play wins (i.e. the Builder-branch conclusion).
* (R-build) the Builder branch (paper step 4): from "every large
  Builder play wins" to a pairwise-good `0`-homogeneous set of order
  type `ω ^ (ω ^ 3)`.
* (R-EM) the Erdős–Milner reduction (paper step 6): the `EMReduction`
  disjunction below. Its proof belongs to the dichotomy stage: the
  second arm is the already-done case, the first arm is the assumption
  under which the dichotomy is applied.
* (R-osc) the oscillation partition in `GoodPair` is stated as the
  "no separator strictly between" reading of the thesis's "partition
  defined by its oscillation" (thesis §6, `lem:correct`); it is to be
  cross-checked against Schipperus's formal definition when the
  dichotomy is proved. Only `OscillationPartition`'s body would change;
  `GoodPair`'s shape is stable.
* (R-win) `IsWinningArchitect` is stated at the completed-state level
  (every completed state with a `σ`-reading yields the triangle),
  because the pair-game-to-tree production function does not exist
  yet. When it is built, this definition is to be re-proved equivalent
  to the pair-level winning statement.

No `sorry`, no `native_decide`, no new axioms anywhere in this file:
every theorem is proved from the stated hypotheses, and the pipeline
hypotheses are carried as explicit premises, never as axioms.
-/

import Erdos592.Realize
import Erdos592.Statement
import Mathlib.SetTheory.Ordinal.Enum
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Fin

open Ordinal Erdos592

namespace Erdos592

section Transport

/-- `lift` (from `Ordinal.{0}` to `Ordinal.{1}`) commutes with `⨆`
over a small index type. -/
theorem lift_iSup_01 {ι : Type 1} [Small.{1, 1} ι] [Small.{0, 1} ι]
    (f : ι → Ordinal.{0}) :
    Ordinal.lift.{1} (⨆ i, f i) = ⨆ i, Ordinal.lift.{1} (f i) := by
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨b', hb'⟩ :=
      Ordinal.liftInitialSeg.mem_range_of_rel' (⨆ i, f i) (⨆ i, Ordinal.lift.{1} (f i)) hlt
    have hlb : Ordinal.lift.{1} b' = ⨆ i, Ordinal.lift.{1} (f i) := hb'
    rw [← hlb] at hlt
    have hlt' : b' < ⨆ i, f i := Ordinal.lift_lt.mp hlt
    obtain ⟨i, hi⟩ := (Ordinal.lt_iSup_iff).mp hlt'
    have hle : Ordinal.lift.{1} (f i) ≤ ⨆ j, Ordinal.lift.{1} (f j) :=
      Ordinal.le_iSup (fun j => Ordinal.lift.{1} (f j)) i
    rw [← hlb] at hle
    exact absurd (lt_of_lt_of_le (Ordinal.lift_lt.mpr hi) hle) (lt_irrefl _)
  · rw [Ordinal.iSup_le_iff]
    intro i
    exact Ordinal.lift_le.mpr (Ordinal.le_iSup f i)

/-- Reindexing an `⨆` over `Iio (lift b)` to an `⨆` over `Iio b`. -/
theorem iSup_Iio_lift_01 (b : Ordinal.{0}) (g : Ordinal.{1} → Ordinal.{1}) :
    (⨆ x : Set.Iio (Ordinal.lift.{1} b), g x.1)
      = ⨆ y : Set.Iio b, g (Ordinal.lift.{1} y.1) := by
  apply le_antisymm
  · rw [Ordinal.iSup_le_iff]
    intro x
    obtain ⟨y, hy⟩ :=
      Ordinal.liftInitialSeg.mem_range_of_rel' b x.1 x.2
    have hyl : Ordinal.lift.{1} y = x.1 := hy
    have hyb : y < b := Ordinal.lift_lt.mp (hyl ▸ x.2)
    have hle : g x.1 ≤ ⨆ y : Set.Iio b, g (Ordinal.lift.{1} y.1) := by
      rw [← hyl]
      exact Ordinal.le_iSup (fun y : Set.Iio b => g (Ordinal.lift.{1} y.1)) ⟨y, hyb⟩
    exact hle
  · rw [Ordinal.iSup_le_iff]
    intro y
    have hyb : (Ordinal.lift.{1} y.1) < Ordinal.lift.{1} b :=
      Ordinal.lift_lt.mpr y.2
    exact Ordinal.le_iSup (fun x : Set.Iio (Ordinal.lift.{1} b) => g x.1)
      ⟨(Ordinal.lift.{1} y.1), hyb⟩

/-- `lift` commutes with `ω ^ ·` (universe `0 → 1`). -/
theorem lift_omega_opow_01 (a : Ordinal.{0}) :
    Ordinal.lift.{1} (ω ^ a) = ω ^ Ordinal.lift.{1} a := by
  induction a using Ordinal.limitRecOn with
  | zero => simp [Ordinal.opow_zero, Ordinal.lift_one]
  | add_one a ih =>
    rw [Ordinal.opow_add_one, Ordinal.lift_mul, ih, Ordinal.lift_omega0,
      Ordinal.lift_add_one, Ordinal.opow_add_one]
  | limit b hb ih =>
    have hne : (ω : Ordinal.{0}) ≠ 0 := by simp
    have hne' : (ω : Ordinal.{1}) ≠ 0 := by simp
    rw [Ordinal.opow_limit hne hb,
      Ordinal.opow_limit hne' (Ordinal.isSuccLimit_lift.mpr hb),
      lift_iSup_01, iSup_Iio_lift_01]
    apply iSup_congr
    intro x
    exact ih x.1 x.2

/-- The `ω`-tower at `γ = 3` is stable under `lift`. -/
theorem lift_omega_tower :
    Ordinal.lift.{1} (ω ^ (ω ^ (3 : Ordinal.{0})))
      = ω ^ (ω ^ (3 : Ordinal.{1})) := by
  rw [lift_omega_opow_01, lift_omega_opow_01, Ordinal.lift_ofNat]

/-- The type of `W₃` trees (for a fixed fundamental sequence). -/
abbrev W3Tree (fund : Ordinal.{0} → ℕ → Ordinal.{0}) : Type 1 :=
  {T : WTree.{0} // MemW fund 3 T}

/-- The order isomorphism between the `ω ^ (ω ^ 3)`-many points (lifted
to `Type 1`) and the `W₃` trees: the representation step 1
(`otW_three`) made usable for colourings. -/
noncomputable def w3OrderIso (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund)
    (hmono : ∀ γ, Order.IsSuccLimit γ → StrictMono (fund γ))
    (hcof : ∀ γ, Order.IsSuccLimit γ → ⨆ k, fund γ k = γ) :
    @OrderIso (ULift.{1} (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType)
      {T : WTree.{0} // MemW fund 3 T} inferInstance (wltLinearOrder hfund 3).toLE := by
  classical
  -- Step A: `(ω ^ (ω ^ 3) : Ordinal.{1}).ToType ≃o W₃`-trees, via `enum` + `otW_three`.
  letI : LinearOrder {T : WTree.{0} // MemW fund 3 T} := wltLinearOrder hfund 3
  haveI : IsWellOrder {T : WTree.{0} // MemW fund 3 T}
      (fun a b => WLT a.1 b.1) := wlt_isWellOrder hfund 3
  have htype : Ordinal.type (fun a b : {T : WTree.{0} // MemW fund 3 T} => WLT a.1 b.1)
      = ω ^ (ω ^ (3 : Ordinal.{1})) := otW_three hfund hmono hcof
  have hA := Ordinal.enum (fun a b : {T : WTree.{0} // MemW fund 3 T} => WLT a.1 b.1)
  rw [htype] at hA
  let eA : (ω ^ (ω ^ (3 : Ordinal.{1}))).ToType ≃o
      {T : WTree.{0} // MemW fund 3 T} :=
    (Ordinal.ToType.mk (o := ω ^ (ω ^ (3 : Ordinal.{1})))).symm.trans
      (OrderIso.ofRelIsoLT hA)
  -- Step B: `(ω ^ (ω ^ 3) : Ordinal.{1}).ToType ≃o ULift` of the `Ordinal.{0}` points.
  have hB := Ordinal.enum
    (ULift.down ⁻¹'o (· < · : (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType → _ → Prop))
  rw [Ordinal.type_ulift, Ordinal.type_toType, lift_omega_tower] at hB
  let eB : (ω ^ (ω ^ (3 : Ordinal.{1}))).ToType ≃o
      ULift.{1} (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType :=
    (Ordinal.ToType.mk (o := ω ^ (ω ^ (3 : Ordinal.{1})))).symm.trans
      (OrderIso.ofRelIsoLT hB)
  exact eB.symm.trans eA

/-- The pullback of an ordinal colouring to a colouring of pairs of
`W₃` trees, along `w3OrderIso`. -/
noncomputable def treeColoring (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund)
    (hmono : ∀ γ, Order.IsSuccLimit γ → StrictMono (fund γ))
    (hcof : ∀ γ, Order.IsSuccLimit γ → ⨆ k, fund γ k = γ)
    (col : Sym2 (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType → Fin 2) :
    Sym2 (W3Tree fund) → Fin 2 :=
  letI : LinearOrder (W3Tree fund) := wltLinearOrder hfund 3
  fun s => col (Sym2.map
    (fun (T : W3Tree fund) => ((w3OrderIso fund hfund hmono hcof).symm T).down) s)

/-- `WLT` is a well-order on any set of `W₃` trees, as a subtype.
Proved directly from `wlt_isWellOrder` (the ambient well-order). -/
theorem wlt_isWellOrder_subtype {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (A : Set (W3Tree fund)) :
    IsWellOrder ↥A (fun a b => WLT a.1.1 b.1.1) where
  trichotomous a b h1 h2 := Subtype.ext
    ((wlt_isWellOrder hfund 3).trichotomous a.1 b.1 h1 h2)
  wf := InvImage.wf Subtype.val (wlt_isWellOrder hfund 3).wf

/-- Order type of a set of `W₃` trees, via the explicit `WLT` relation.
`typeLT` cannot be used here: it needs a `LinearOrder` instance on
`W₃` trees, which only exists locally (from `wltLinearOrder hfund 3`),
never in a theorem statement. The well-order proof is passed
explicitly, as in `otW`. -/
noncomputable def typeW3 (fund : Ordinal.{0} → ℕ → Ordinal.{0}) (hfund : IsFundSeq fund)
    (A : Set (W3Tree fund)) : Ordinal.{1} :=
  @Ordinal.type ↥A (fun a b => WLT a.1.1 b.1.1) (wlt_isWellOrder_subtype hfund A)

/-- Transport of a homogeneous set from `W₃`-trees back to ordinals:
a `0`-homogeneous set of `W₃`-trees of order type `ω ^ (ω ^ 3)`
(at `Ordinal.{1}`, i.e. the lift) gives a `0`-homogeneous set of
ordinals of order type `ω ^ (ω ^ 3)`. -/
theorem homogSet_of_treeHomog {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    (hmono : ∀ γ, Order.IsSuccLimit γ → StrictMono (fund γ))
    (hcof : ∀ γ, Order.IsSuccLimit γ → ⨆ k, fund γ k = γ)
    {col : Sym2 (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType → Fin 2}
    {A : Set (W3Tree fund)} (hA : typeW3 fund hfund A = ω ^ (ω ^ (3 : Ordinal.{1})))
    (hhom : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      treeColoring fund hfund hmono hcof col s(x, y) = 0) :
    ∃ A' : Set (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType,
      typeLT A' = ω ^ (ω ^ (3 : Ordinal.{0})) ∧
      ∀ x ∈ A', ∀ y ∈ A', x ≠ y → col s(x, y) = 0 := by
  classical
  letI : LinearOrder (W3Tree fund) := wltLinearOrder hfund 3
  let e := w3OrderIso fund hfund hmono hcof
  refine ⟨(fun x => e (ULift.up x)) ⁻¹' A, ?_, ?_⟩
  · -- Order type: `lift (typeLT A') = typeLT A`, via the restricted order iso.
    let iso : ULift ↥((fun x => e (ULift.up x)) ⁻¹' A) ≃o ↥A :=
      { toFun := fun x => ⟨e (ULift.up x.down.1), x.down.2⟩
        invFun := fun y => ULift.up ⟨(e.symm y.1).down, by
          show e (ULift.up (e.symm y.1).down) ∈ A
          rw [ULift.up_down, OrderIso.apply_symm_apply]
          exact y.2⟩
        left_inv := fun x => by
          dsimp only
          have hdown : (e.symm (e (ULift.up x.down.1))).down = x.down.1 := by
            rw [OrderIso.symm_apply_apply, ULift.down_up]
          simp only [hdown]
        right_inv := fun y => by
          apply Subtype.ext
          show e (ULift.up (e.symm y.1).down) = y.1
          rw [ULift.up_down]
          exact e.apply_symm_apply y.1
        map_rel_iff' := fun {a b} => by
          show e (ULift.up a.down.1) ≤ e (ULift.up b.down.1) ↔ a ≤ b
          exact e.map_rel_iff' }
    haveI : IsWellOrder ↥A (· < ·) := wlt_isWellOrder_subtype hfund A
    have htype : typeLT (ULift ↥((fun x => e (ULift.up x)) ⁻¹' A)) = typeLT ↥A := by
      rw [Ordinal.type_eq]
      exact ⟨iso.toRelIsoLT⟩
    have h1 : Ordinal.lift.{1}
        (typeLT ↥((fun x => e (ULift.up x)) ⁻¹' A)) = typeLT ↥A := by
      rw [← Ordinal.type_lt_ulift]
      exact htype
    have h2 : Ordinal.lift.{1}
        (typeLT ↥((fun x => e (ULift.up x)) ⁻¹' A)) = ω ^ (ω ^ (3 : Ordinal.{1})) := by
      rw [h1]
      exact hA
    have h3 : Ordinal.lift.{1}
        (typeLT ↥((fun x => e (ULift.up x)) ⁻¹' A))
          = Ordinal.lift.{1} (ω ^ (ω ^ (3 : Ordinal.{0}))) := by
      rw [h2, lift_omega_tower]
    exact Ordinal.lift_inj.mp h3
  · intro x hx y hy hne
    have hxe : e (ULift.up x) ∈ A := hx
    have hye : e (ULift.up y) ∈ A := hy
    have hne' : e (ULift.up x) ≠ e (ULift.up y) := by
      intro hcon
      apply hne
      have h2 := congrArg ULift.down (e.injective hcon)
      rwa [ULift.down_up, ULift.down_up] at h2
    have h0 := hhom _ hxe _ hye hne'
    have h1 : (w3OrderIso fund hfund hmono hcof).symm (e (ULift.up x)) = ULift.up x :=
      OrderIso.symm_apply_apply _ _
    have h2 : (w3OrderIso fund hfund hmono hcof).symm (e (ULift.up y)) = ULift.up y :=
      OrderIso.symm_apply_apply _ _
    simp only [treeColoring, Sym2.map_mk] at h0
    rw [h1, h2] at h0
    exact h0

/-- Transport of a colour-`1` triangle from `W₃`-trees back to ordinals. -/
theorem triangle_of_treeTriangle {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    (hmono : ∀ γ, Order.IsSuccLimit γ → StrictMono (fund γ))
    (hcof : ∀ γ, Order.IsSuccLimit γ → ⨆ k, fund γ k = γ)
    {col : Sym2 (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType → Fin 2}
    {T₁ T₂ T₃ : W3Tree fund}
    (h12 : WLT T₁.1 T₂.1) (h23 : WLT T₂.1 T₃.1)
    (hc12 : treeColoring fund hfund hmono hcof col s(T₁, T₂) = 1)
    (hc13 : treeColoring fund hfund hmono hcof col s(T₁, T₃) = 1)
    (hc23 : treeColoring fund hfund hmono hcof col s(T₂, T₃) = 1) :
    ∃ x y z : (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      col s(x, y) = 1 ∧ col s(x, z) = 1 ∧ col s(y, z) = 1 := by
  classical
  letI : LinearOrder (W3Tree fund) := wltLinearOrder hfund 3
  let e := w3OrderIso fund hfund hmono hcof
  refine ⟨(e.symm T₁).down, (e.symm T₂).down, (e.symm T₃).down, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hcon
    have h1 : e.symm T₁ = e.symm T₂ := by
      have h2 := congrArg ULift.up hcon
      rwa [ULift.up_down, ULift.up_down] at h2
    have hT : T₁ = T₂ := e.symm.injective h1
    exact (ne_of_lt h12) hT
  · intro hcon
    have h1 : e.symm T₁ = e.symm T₃ := by
      have h2 := congrArg ULift.up hcon
      rwa [ULift.up_down, ULift.up_down] at h2
    have hT : T₁ = T₃ := e.symm.injective h1
    exact (ne_of_lt (wlt_trans hfund 3 T₁.1 T₂.1 T₃.1 T₁.2 T₂.2 T₃.2 h12 h23)) hT
  · intro hcon
    have h1 : e.symm T₂ = e.symm T₃ := by
      have h2 := congrArg ULift.up hcon
      rwa [ULift.up_down, ULift.up_down] at h2
    have hT : T₂ = T₃ := e.symm.injective h1
    exact (ne_of_lt h23) hT
  · have h1 : ((w3OrderIso fund hfund hmono hcof).symm T₁).down = (e.symm T₁).down := rfl
    have h2 : ((w3OrderIso fund hfund hmono hcof).symm T₂).down = (e.symm T₂).down := rfl
    simp only [treeColoring, Sym2.map_mk] at hc12
    rw [h1, h2] at hc12
    exact hc12
  · have h1 : ((w3OrderIso fund hfund hmono hcof).symm T₁).down = (e.symm T₁).down := rfl
    have h2 : ((w3OrderIso fund hfund hmono hcof).symm T₃).down = (e.symm T₃).down := rfl
    simp only [treeColoring, Sym2.map_mk] at hc13
    rw [h1, h2] at hc13
    exact hc13
  · have h1 : ((w3OrderIso fund hfund hmono hcof).symm T₂).down = (e.symm T₂).down := rfl
    have h2 : ((w3OrderIso fund hfund hmono hcof).symm T₃).down = (e.symm T₃).down := rfl
    simp only [treeColoring, Sym2.map_mk] at hc23
    rw [h1, h2] at hc23
    exact hc23

end Transport

section GoodPair

/-- Schipperus's first block invariant of a tree: at a successor root
label it is the number of successors of the root (thesis, `Blk`
definition). For `γ = 3` the root label is `3`, a successor, so this
is the full definition at the level we need; the limit-root case
(`Blk = n` where the successor to the root is labelled `γ(n)`) does
not occur in `W₃`. -/
def Blk (T : WTree.{0}) : ℕ := T.children.length

/-- The partition of `Seq T` defined by its oscillation with `Seq S`
(thesis §6, `lem:correct`): two elements of `Seq T` lie in the same
block exactly when no element of `Seq S` lies strictly between them.
The blocks cover `Seq T` and are pairwise disjoint. See the file
header (R-osc) for the verification status of this reading. -/
def OscillationPartition (T S : WTree.{0}) (D : Finset (Finset ℕ)) : Prop :=
  (∀ C ∈ D, C ⊆ T.Seq) ∧
  (∀ x ∈ T.Seq, ∃ C ∈ D, x ∈ C) ∧
  (∀ C₁ ∈ D, ∀ C₂ ∈ D, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
  ∀ x ∈ T.Seq, ∀ y ∈ T.Seq,
    (∃ C ∈ D, x ∈ C ∧ y ∈ C) ↔
      ∀ z ∈ S.Seq, ¬ ((x < z ∧ z < y) ∨ (y < z ∧ z < x))

/-- A pair of trees is *good* (thesis, good-pair definition): either
their block types agree, or their `Seq`s are disjoint, the induced
oscillation partitions are good, the `Full` sets are disjoint, and
the two min-order conditions hold — the smaller-`Blk` tree's `Seq`
starts below the larger's, and its largest element below the larger's
minimum is below every value of the larger tree's root `Δ`-label.
The min-order conditions are phrased without `min'` (existential /
universal form), which is equivalent when the `Seq`s are nonempty and
vacuous otherwise; `Seq` is nonempty for every `W₃` tree. -/
def GoodPair (fund : Ordinal.{0} → ℕ → Ordinal.{0}) (T S : WTree.{0}) : Prop :=
  Blk T = Blk S ∨
    (Disjoint T.Seq S.Seq ∧
     (Blk T < Blk S → ∃ a ∈ T.Seq, ∀ b ∈ S.Seq, a < b) ∧
     (Blk S < Blk T → ∃ b ∈ S.Seq, ∀ a ∈ T.Seq, b < a) ∧
     ∃ D E : Finset (Finset ℕ),
       OscillationPartition T S D ∧ OscillationPartition S T E ∧
       IsGoodPartition fund T D ∧ IsGoodPartition fund S E ∧
       Disjoint (FullSet fund (Xvals T.Seq D) T) (FullSet fund (Xvals S.Seq E) S) ∧
       (Blk T < Blk S → ∀ k ∈ T.Seq, (∀ b ∈ S.Seq, k < b) →
         (∀ a ∈ T.Seq, (∀ b ∈ S.Seq, a < b) → a ≤ k) →
         ∀ m ∈ deltaLabel fund (Xvals S.Seq E) S, k < m) ∧
       (Blk S < Blk T → ∀ k ∈ S.Seq, (∀ a ∈ T.Seq, k < a) →
         (∀ b ∈ S.Seq, (∀ a ∈ T.Seq, b < a) → b ≤ k) →
         ∀ m ∈ deltaLabel fund (Xvals T.Seq D) T, k < m))

/-- Equal block types make a good pair (first disjunct of the thesis
definition). -/
theorem goodPair_of_blk_eq {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {T S : WTree.{0}} (h : Blk T = Blk S) : GoodPair fund T S :=
  Or.inl h

end GoodPair

section Strategy

/-- An Architect strategy for one pair game: given the play so far, the
Architect's next move — whether he moves, and his number `d`. This is
what a `GameRound` consumes (`movesArch`, `d`); the move *kind*
(`away` / `belowFirst` / `belowDelta` of the paper §2.3) is abstracted
away in the current game layer, which does not record it in
`GameRound`. -/
abbrev ArchitectStrategy : Type := GamePlay → Bool × ℕ

/-- A play follows `σ` when every round's move is the one `σ`
prescribes on the play so far. -/
def GamePlay.Follows (σ : ArchitectStrategy) (p : GamePlay) : Prop :=
  ∀ i (h : i < p.length),
    ((p.get ⟨i, h⟩).movesArch, (p.get ⟨i, h⟩).d) = σ (p.take i)

/-- The empty play follows every strategy. -/
theorem GamePlay.follows_nil (σ : ArchitectStrategy) : GamePlay.Follows σ [] := by
  intro i h
  simp only [List.length_nil] at h
  exact absurd h (Nat.not_lt_zero i)

/-- The reading of a completed scheduled state as three pairwise-good
`W₃` trees whose pair projections are genuine `σ`-plays: the three
trees are ordered `T₁ < T₂ < T₃` in `WLT`, pairwise good, and each of
the three pair-projection plays of the completed state follows `σ`
and is `H`-big. The index convention for the projections is
`0 = (T₁, T₂)`, `1 = (T₁, T₃)`, `2 = (T₂, T₃)`; it is to be verified
when projection maintenance is built (see the file header, R-σ). -/
def CompleteStateReading (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (G' : IterState) (σ : ArchitectStrategy)
    (T₁ T₂ T₃ : W3Tree fund) : Prop :=
  WLT T₁.1 T₂.1 ∧ WLT T₂.1 T₃.1 ∧
  GoodPair fund T₁.1 T₂.1 ∧ GoodPair fund T₁.1 T₃.1 ∧ GoodPair fund T₂.1 T₃.1 ∧
  ∀ k : Fin 3, GamePlay.Follows σ (G'.play.play.plays k) ∧
    GamePlay.IsHBig (G'.play.play.plays k)

/-- `σ` is winning for `χ` (completed-state form): every complete
invariant state whose three trees can be read off as a
`CompleteStateReading` yields the colour-`1` triangle. Stated at the
completed-state level because the pair-game-to-tree production
function does not exist yet (see the file header, R-win); when it is
built, this is to be re-proved equivalent to the pair-level winning
statement ("every complete `H`-big `σ`-play produces a pair of colour
`1`"). -/
def IsWinningArchitect (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (σ : ArchitectStrategy) (χ : Sym2 (W3Tree fund) → Fin 2) : Prop :=
  ∀ (G' : IterState), G'.fund = fund → G'.play.Complete → G'.Inv →
    ∀ T₁ T₂ T₃ : W3Tree fund, CompleteStateReading fund G' σ T₁ T₂ T₃ →
      χ s(T₁, T₂) = 1 ∧ χ s(T₁, T₃) = 1 ∧ χ s(T₂, T₃) = 1

/-- A focus datum is σ-compatible on the two play prefixes: the
Architect's move in each of the two games through the node is exactly
the move σ prescribes on that game's play so far. This is the formal
form of the "σ-compatible focus data" the game layer has so far only
mentioned in comments (`Erdos592/WGame.lean`,
`Erdos592/PlayLedger.lean`): the two prefixes are supplied by the
caller — in the three-tree simultaneous construction they are the two
pair plays through the tree the datum belongs to (see the file
header, R-σ). -/
def FocusData.SigmaCompatible (σ : ArchitectStrategy) (F : FocusData)
    (p₁ p₂ : GamePlay) : Prop :=
  (F.moves₁, F.d₁) = σ p₁ ∧ (F.moves₂, F.d₂) = σ p₂

/-- Appending a round whose move is σ's prescription on the play so
far keeps the play σ-following: earlier rounds keep their witness
(the prefix taken at their index is unchanged), and the new round is
σ's move on the whole old play. This is the one-step maintenance
lemma for the projection plays: a step whose focus data is
σ-compatible on the current pair prefixes extends each affected pair
play to a longer σ-following play. -/
theorem GamePlay.follows_snoc {σ : ArchitectStrategy} {p : GamePlay} {r : GameRound}
    (hp : GamePlay.Follows σ p) (hr : (r.movesArch, r.d) = σ p) :
    GamePlay.Follows σ (p ++ [r]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < p.length
  · have hget : (p ++ [r]).get ⟨i, by omega⟩ = p.get ⟨i, hlt⟩ := by
      simp only [List.get_eq_getElem]
      exact List.getElem_append_left hlt
    have htake : (p ++ [r]).take i = p.take i :=
      List.take_append_of_le_length hlt.le
    rw [hget, htake]
    exact hp i hlt
  · have heq : i = p.length := by omega
    subst heq
    have hget : (p ++ [r]).get ⟨p.length, by omega⟩ = r := by
      simp
    have htake : (p ++ [r]).take p.length = p := by
      rw [List.take_append_of_le_length (le_refl _), List.take_length]
    rw [hget, htake]
    exact hr

/-- A three-tree focus step keeps every pair play σ-following, when
the step's focus data is σ-compatible on the two pair prefixes
through the stepping tree: the two affected plays each gain the round
σ prescribes (by `follows_snoc`), and the third play is untouched.
The hypothesis `Tp.data = F` is the data part of `IterState.Step`
for the stepping tree. -/
theorem ThreeIterState.stepFocus_follows {G : ThreeIterState}
    {σ : ArchitectStrategy} {t : Fin 3} {p : List ℕ} {F : FocusData}
    {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound}
    (hdata : Tp.data = F)
    (hfol : ∀ k, GamePlay.Follows σ (G.plays k))
    (hcomp : F.SigmaCompatible σ (G.plays (treeGamePair t 0))
      (G.plays (treeGamePair t 1))) :
    ∀ k, GamePlay.Follows σ ((G.stepFocus t p F Tp nq Xi Xj hG hT).plays k) := by
  intro k
  rw [ThreeIterState.stepFocus_plays]
  by_cases hk1 : k = treeGamePair t 0
  · subst hk1
    rw [if_pos rfl]
    apply GamePlay.follows_snoc (hfol _)
    show (Tp.data.moves₁, Tp.data.d₁) = σ (G.plays (treeGamePair t 0))
    rw [hdata]
    exact hcomp.1
  · by_cases hk2 : k = treeGamePair t 1
    · subst hk2
      rw [if_neg hk1, if_pos rfl]
      apply GamePlay.follows_snoc (hfol _)
      show (Tp.data.moves₂, Tp.data.d₂) = σ (G.plays (treeGamePair t 1))
      rw [hdata]
      exact hcomp.2
    · rw [if_neg hk1, if_neg hk2]
      exact hfol k

/-- A three-tree leaf step keeps every pair play σ-following, when σ
prescribes the silent move `(false, 0)` on the two pair prefixes
through the stepping tree: the two affected plays each gain the leaf
round (by `follows_snoc`), and the third play is untouched. The
premise is the open sub-item (R-σ-leaf): it is to be discharged by
the σ refinement (or a refinement of `Follows`) once the σ-generated
table exists. -/
theorem ThreeIterState.stepLeaf_follows {G : ThreeIterState}
    {σ : ArchitectStrategy} {t : Fin 3} {p : List ℕ} {n : ℕ}
    {nq : WTree.{0}} {hG : G.ThreeInv} {hfresh : G.bound < n}
    (hfol : ∀ k, GamePlay.Follows σ (G.plays k))
    (hleaf : σ (G.plays (treeGamePair t 0)) = (false, 0) ∧
      σ (G.plays (treeGamePair t 1)) = (false, 0)) :
    ∀ k, GamePlay.Follows σ ((G.stepLeaf t p n nq hG hfresh).plays k) := by
  intro k
  rw [ThreeIterState.stepLeaf_plays]
  by_cases hk1 : k = treeGamePair t 0
  · subst hk1
    rw [if_pos rfl]
    apply GamePlay.follows_snoc (hfol _)
    show (false, 0) = σ (G.plays (treeGamePair t 0))
    exact hleaf.1.symm
  · by_cases hk2 : k = treeGamePair t 1
    · subst hk2
      rw [if_neg hk1, if_pos rfl]
      apply GamePlay.follows_snoc (hfol _)
      show (false, 0) = σ (G.plays (treeGamePair t 1))
      exact hleaf.2.symm
    · rw [if_neg hk1, if_neg hk2]
      exact hfol k

end Strategy

section SigmaTable

open Classical

/-- The σ-generation rule: the focus data for the next step of the
three-tree iteration, generated from a strategy σ, the current
three-tree state `G`, the stepping tree `t`, and a template datum `F₀`
carrying the tree-side components (focus position, label, `G`-successor
flags, forced sets, declarations). The two moves are σ's answers on
the two pair plays through `t`; everything else is copied from the
template. This is the σ-generation table in functional form: the table
does not invent moves, it reads them off σ at the current plays, so
the generated data is σ-compatible by construction
(`sigmaGenData_sigmaCompatible`) and no step needs σ-compatibility as
a separate hypothesis. Legality is the template's business: the
generated data is legal whenever the template's forced sets fit the
new bounds — always when the template has no forced sets
(`sigmaGenData_legal_of_forced_empty`, the scheduled case), and in
general when σ keeps the template's move pattern with at least as
large a `d` (`sigmaGenData_legal_of`). -/
def sigmaGenData (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (F₀ : FocusData) : FocusData :=
  { F₀ with
    moves₁ := (σ (G.plays (treeGamePair t 0))).1,
    d₁ := (σ (G.plays (treeGamePair t 0))).2,
    moves₂ := (σ (G.plays (treeGamePair t 1))).1,
    d₂ := (σ (G.plays (treeGamePair t 1))).2 }

theorem sigmaGenData_moves₁ (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (F₀ : FocusData) :
    (sigmaGenData σ G t F₀).moves₁ = (σ (G.plays (treeGamePair t 0))).1 := rfl

theorem sigmaGenData_d₁ (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (F₀ : FocusData) :
    (sigmaGenData σ G t F₀).d₁ = (σ (G.plays (treeGamePair t 0))).2 := rfl

theorem sigmaGenData_moves₂ (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (F₀ : FocusData) :
    (sigmaGenData σ G t F₀).moves₂ = (σ (G.plays (treeGamePair t 1))).1 := rfl

theorem sigmaGenData_d₂ (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (F₀ : FocusData) :
    (sigmaGenData σ G t F₀).d₂ = (σ (G.plays (treeGamePair t 1))).2 := rfl

theorem sigmaGenData_pos (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (F₀ : FocusData) :
    (sigmaGenData σ G t F₀).pos = F₀.pos := rfl

theorem sigmaGenData_label (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (F₀ : FocusData) :
    (sigmaGenData σ G t F₀).label = F₀.label := rfl

theorem sigmaGenData_gSucc₁ (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (F₀ : FocusData) :
    (sigmaGenData σ G t F₀).gSucc₁ = F₀.gSucc₁ := rfl

theorem sigmaGenData_gSucc₂ (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (F₀ : FocusData) :
    (sigmaGenData σ G t F₀).gSucc₂ = F₀.gSucc₂ := rfl

theorem sigmaGenData_Fi (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (F₀ : FocusData) :
    (sigmaGenData σ G t F₀).Fi = F₀.Fi := rfl

theorem sigmaGenData_Fj (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (F₀ : FocusData) :
    (sigmaGenData σ G t F₀).Fj = F₀.Fj := rfl

/-- The generated data is σ-compatible on the two current pair plays,
by construction: its two moves are exactly σ's answers there. -/
theorem sigmaGenData_sigmaCompatible (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (F₀ : FocusData) :
    (sigmaGenData σ G t F₀).SigmaCompatible σ (G.plays (treeGamePair t 0))
      (G.plays (treeGamePair t 1)) := by
  unfold FocusData.SigmaCompatible
  refine ⟨?_, ?_⟩ <;>
    simp only [sigmaGenData_moves₁, sigmaGenData_d₁, sigmaGenData_moves₂,
      sigmaGenData_d₂, Prod.mk.eta]

/-- The bound of a focus datum is monotone in the move pattern: the
same move flag and `G`-successor flag, and at least as large a `d`,
give at least as large a bound. -/
theorem FocusData.boundA_le_of {F F' : FocusData}
    (hm : F'.moves₁ = F.moves₁) (hd : F.d₁ ≤ F'.d₁) (hg : F'.gSucc₁ = F.gSucc₁) :
    F.boundA ≤ F'.boundA := by
  unfold FocusData.boundA
  rw [hm, hg]
  by_cases h : F.moves₁
  · simp only [h, if_true]
    exact hd
  · simp [h]

/-- The second game's bound is monotone in its move pattern. -/
theorem FocusData.boundB_le_of {F F' : FocusData}
    (hm : F'.moves₂ = F.moves₂) (hd : F.d₂ ≤ F'.d₂) (hg : F'.gSucc₂ = F.gSucc₂) :
    F.boundB ≤ F'.boundB := by
  unfold FocusData.boundB
  rw [hm, hg]
  by_cases h : F.moves₂
  · simp only [h, if_true]
    exact hd
  · simp [h]

/-- The generated data stays legal when σ answers with the template's
move pattern and at least as large a `d` in each game: the bounds only
grow, so the forced sets still fit. -/
theorem sigmaGenData_legal_of (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (F₀ : FocusData) (hF₀ : F₀.Legal)
    (h₁ : (σ (G.plays (treeGamePair t 0))).1 = F₀.moves₁)
    (hd₁ : F₀.d₁ ≤ (σ (G.plays (treeGamePair t 0))).2)
    (h₂ : (σ (G.plays (treeGamePair t 1))).1 = F₀.moves₂)
    (hd₂ : F₀.d₂ ≤ (σ (G.plays (treeGamePair t 1))).2) :
    (sigmaGenData σ G t F₀).Legal := by
  obtain ⟨hA, hB⟩ := hF₀
  refine ⟨le_trans hA ?_, le_trans hB ?_⟩
  · exact FocusData.boundA_le_of (by rw [sigmaGenData_moves₁]; exact h₁)
      (by rw [sigmaGenData_d₁]; exact hd₁) (sigmaGenData_gSucc₁ σ G t F₀)
  · exact FocusData.boundB_le_of (by rw [sigmaGenData_moves₂]; exact h₂)
      (by rw [sigmaGenData_d₂]; exact hd₂) (sigmaGenData_gSucc₂ σ G t F₀)

/-- The generated data is legal for every σ when the template has no
forced sets: the legality bounds are vacuous. This is the scheduled
case — every `schedDatum` has empty forced sets
(`schedDatum_forced_empty`), so the σ-generation table never breaks
legality on the scheduled iteration. -/
theorem sigmaGenData_legal_of_forced_empty (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (F₀ : FocusData) (hFi : F₀.Fi = ∅) (hFj : F₀.Fj = ∅) :
    (sigmaGenData σ G t F₀).Legal := by
  refine ⟨?_, ?_⟩
  · rw [sigmaGenData_Fi, hFi]
    simp
  · rw [sigmaGenData_Fj, hFj]
    simp

/-- Every scheduled datum has empty forced sets. -/
theorem schedDatum_forced_empty (n : WTree.{0}) (lbl : ℕ) (h : 1 ≤ lbl ∧ lbl ≤ 3)
    (s : ℕ) :
    (schedDatum n lbl h s).Fi = ∅ ∧ (schedDatum n lbl h s).Fj = ∅ :=
  ⟨rfl, rfl⟩

/-- The σ-generation table never breaks legality on scheduled data:
any σ's answers generate legal data from a `schedDatum` template. -/
theorem sigmaGenData_schedDatum_legal (σ : ArchitectStrategy) (G : ThreeIterState)
    (t : Fin 3) (n : WTree.{0}) (lbl : ℕ) (h : 1 ≤ lbl ∧ lbl ≤ 3) (s : ℕ) :
    (sigmaGenData σ G t (schedDatum n lbl h s)).Legal :=
  sigmaGenData_legal_of_forced_empty σ G t _ rfl rfl

/-- A σ-generation table: a strategy σ together with a template data
table. At a step, the table generates the focus data by taking the
template's datum at the step position and overwriting its two moves
with σ's answers on the two current pair plays through the stepping
tree (`SigmaGenTable.genData`). The template supplies the tree-side
data (position, label, forced sets, declarations); σ supplies the
moves. The next step after this one is wiring the table into the
three-tree step relations — the state must carry the tree index (see
the file header, R-σ). -/
structure SigmaGenTable where
  σ : ArchitectStrategy
  tab : DataTable

/-- The focus data the table generates at position `q` in the
three-tree state `G` stepping tree `t`. -/
def SigmaGenTable.genData (T : SigmaGenTable) (G : ThreeIterState)
    (t : Fin 3) (q : List ℕ) : Option FocusData :=
  (T.tab q).map (sigmaGenData T.σ G t)

theorem SigmaGenTable.genData_of_tab {T : SigmaGenTable} {G : ThreeIterState}
    {t : Fin 3} {q : List ℕ} {F₀ : FocusData}
    (h : T.tab q = some F₀) :
    T.genData G t q = some (sigmaGenData T.σ G t F₀) := by
  simp [SigmaGenTable.genData, h]

/-- The data the table generates is σ-compatible on the two current
pair plays, by construction. -/
theorem SigmaGenTable.genData_sigmaCompatible {T : SigmaGenTable} {G : ThreeIterState}
    {t : Fin 3} {q : List ℕ} {F : FocusData}
    (hF : T.genData G t q = some F) :
    F.SigmaCompatible T.σ (G.plays (treeGamePair t 0)) (G.plays (treeGamePair t 1)) := by
  cases htab : T.tab q with
  | none => simp [SigmaGenTable.genData, htab] at hF
  | some F₀ =>
    have hFeq : F = sigmaGenData T.σ G t F₀ := by
      rw [SigmaGenTable.genData_of_tab htab] at hF
      exact (Option.some.inj hF).symm
    subst hFeq
    exact sigmaGenData_sigmaCompatible T.σ G t F₀

/-- The data the table generates from a template with empty forced
sets is legal, for every σ. -/
theorem SigmaGenTable.genData_legal_of_forced_empty {T : SigmaGenTable}
    {G : ThreeIterState} {t : Fin 3} {q : List ℕ} {F : FocusData}
    (hF : T.genData G t q = some F)
    (hforced : ∀ F₀, T.tab q = some F₀ → F₀.Fi = ∅ ∧ F₀.Fj = ∅) :
    F.Legal := by
  cases htab : T.tab q with
  | none => simp [SigmaGenTable.genData, htab] at hF
  | some F₀ =>
    have hFeq : F = sigmaGenData T.σ G t F₀ := by
      rw [SigmaGenTable.genData_of_tab htab] at hF
      exact (Option.some.inj hF).symm
    obtain ⟨hFi, hFj⟩ := hforced F₀ htab
    subst hFeq
    exact sigmaGenData_legal_of_forced_empty T.σ G t F₀ hFi hFj

/-- Refine a strategy to stay silent at two given play prefixes: the
refined strategy answers `(false, 0)` at exactly those two prefixes
and agrees with σ everywhere else. This is the σ refinement that
discharges the leaf premise (R-σ-leaf): a leaf step appends the silent
round `(false, 0)` to the two pair plays through the stepping tree, so
the plays follow the σ refined at those two prefixes — provided the
refined prefixes do not occur as proper prefixes of the plays being
followed (`GamePlay.follows_refineSilent`). Whether the refined
strategy is still winning is the (R-win) question: the refinement only
changes σ at prefixes actually reached by this iteration, to the move
actually played there. -/
noncomputable def ArchitectStrategy.refineSilent (σ : ArchitectStrategy)
    (p₁ p₂ : GamePlay) : ArchitectStrategy :=
  fun p => if p = p₁ ∨ p = p₂ then (false, 0) else σ p

theorem ArchitectStrategy.refineSilent_apply_left {σ : ArchitectStrategy}
    {p₁ p₂ : GamePlay} :
    σ.refineSilent p₁ p₂ p₁ = (false, 0) := by
  simp [ArchitectStrategy.refineSilent]

theorem ArchitectStrategy.refineSilent_apply_right {σ : ArchitectStrategy}
    {p₁ p₂ : GamePlay} :
    σ.refineSilent p₁ p₂ p₂ = (false, 0) := by
  simp [ArchitectStrategy.refineSilent]

theorem ArchitectStrategy.refineSilent_apply_of_ne {σ : ArchitectStrategy}
    {p p₁ p₂ : GamePlay} (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) :
    σ.refineSilent p₁ p₂ p = σ p := by
  simp [ArchitectStrategy.refineSilent, h₁, h₂]

/-- Refining σ at two prefixes preserves following of a play, provided
neither refined prefix occurs as a proper prefix of the play (the
rounds already recorded keep their witness, since the refined strategy
agrees with σ on every strict prefix of the play). -/
theorem GamePlay.follows_refineSilent {σ : ArchitectStrategy} {p p₁ p₂ : GamePlay}
    (h : GamePlay.Follows σ p)
    (hpre : ∀ i (_hi : i < p.length), p.take i ≠ p₁ ∧ p.take i ≠ p₂) :
    GamePlay.Follows (σ.refineSilent p₁ p₂) p := by
  intro i hi
  rw [ArchitectStrategy.refineSilent_apply_of_ne (hpre i hi).1 (hpre i hi).2]
  exact h i hi

/-- A three-tree focus step whose data is generated by the σ-generation
table keeps every pair play σ-following: the generated data is
σ-compatible by construction, so `stepFocus_follows` applies with no
extra hypothesis. This is the focus half of the table wiring. -/
theorem ThreeIterState.stepFocusGen_follows {G : ThreeIterState}
    {σ : ArchitectStrategy} {t : Fin 3} {p : List ℕ} {F₀ : FocusData}
    {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound}
    (hdata : Tp.data = sigmaGenData σ G t F₀)
    (hfol : ∀ k, GamePlay.Follows σ (G.plays k)) :
    ∀ k, GamePlay.Follows σ
      ((G.stepFocus t p (sigmaGenData σ G t F₀) Tp nq Xi Xj hG hT).plays k) :=
  ThreeIterState.stepFocus_follows hdata hfol
    (sigmaGenData_sigmaCompatible σ G t F₀)

/-- The table form: a focus step whose data is the table's generated
datum at some position keeps every pair play following the table's σ. -/
theorem ThreeIterState.stepFocusTable_follows {G : ThreeIterState}
    {T : SigmaGenTable} {t : Fin 3} {p : List ℕ} {q : List ℕ} {F : FocusData}
    {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound}
    (hgen : T.genData G t q = some F) (hdata : Tp.data = F)
    (hfol : ∀ k, GamePlay.Follows T.σ (G.plays k)) :
    ∀ k, GamePlay.Follows T.σ
      ((G.stepFocus t p F Tp nq Xi Xj hG hT).plays k) := by
  cases htab : T.tab q with
  | none => simp [SigmaGenTable.genData, htab] at hgen
  | some F₀ =>
    have hFeq : F = sigmaGenData T.σ G t F₀ := by
      rw [SigmaGenTable.genData_of_tab htab] at hgen
      exact (Option.some.inj hgen).symm
    subst hFeq
    exact ThreeIterState.stepFocusGen_follows hdata hfol

/-- A three-tree leaf step keeps every pair play following the σ
refined to stay silent at the two pair prefixes through the stepping
tree — the leaf half of the table wiring, discharging (R-σ-leaf)
conditionally on the play-separation hypothesis `hpre`: neither of the
two current plays occurs as a proper prefix of any current play. The
separation itself is the remaining open sub-item
(R-σ-leaf-prefix). -/
theorem ThreeIterState.stepLeafRefined_follows {G : ThreeIterState}
    {σ : ArchitectStrategy} {t : Fin 3} {p : List ℕ} {n : ℕ}
    {nq : WTree.{0}} {hG : G.ThreeInv} {hfresh : G.bound < n}
    (hfol : ∀ k, GamePlay.Follows σ (G.plays k))
    (hpre : ∀ k, ∀ i (_hi : i < (G.plays k).length),
      (G.plays k).take i ≠ G.plays (treeGamePair t 0) ∧
      (G.plays k).take i ≠ G.plays (treeGamePair t 1)) :
    ∀ k, GamePlay.Follows
      (σ.refineSilent (G.plays (treeGamePair t 0)) (G.plays (treeGamePair t 1)))
      ((G.stepLeaf t p n nq hG hfresh).plays k) := by
  have hfol' : ∀ k, GamePlay.Follows
      (σ.refineSilent (G.plays (treeGamePair t 0)) (G.plays (treeGamePair t 1)))
      (G.plays k) :=
    fun k => GamePlay.follows_refineSilent (hfol k) (hpre k)
  exact ThreeIterState.stepLeaf_follows hfol'
    ⟨ArchitectStrategy.refineSilent_apply_left,
      ArchitectStrategy.refineSilent_apply_right⟩

end SigmaTable

section TableSteps

/-- One focus step of the three-tree iteration driven by the σ-generation
table: tree `t` takes a legal single-tree focus step whose focus data
is the datum the table generates at position `q` (the table's template
at `q`, with its two moves overwritten by σ's answers on the two
current pair plays through `t`), and the result is the synchronised
state. The tree index is part of the relation — the table is wired
into the step, not carried as a side hypothesis. -/
def ThreeIterState.StepFocusTable (T : SigmaGenTable) (G G' : ThreeIterState) : Prop :=
  ∃ t p q F Tp nq Xi Xj, ∃ (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound),
    T.genData G t q = some F ∧ Tp.data = F ∧
    IterState.Step (G.trees t) ((G.trees t).step p F Tp nq Xi Xj) ∧
    G' = G.stepFocus t p F Tp nq Xi Xj hG hT

/-- A table-driven focus step preserves the three-tree invariants. -/
theorem ThreeIterState.stepFocusTable_threeInv {T : SigmaGenTable} {G G' : ThreeIterState}
    (h : ThreeIterState.StepFocusTable T G G') : G'.ThreeInv := by
  obtain ⟨t, p, q, F, Tp, nq, Xi, Xj, hG', hT, hgen, hdata, hstep, rfl⟩ := h
  exact ThreeIterState.stepFocus_threeInv hstep

/-- A table-driven focus step keeps every pair play following the
table's σ: the generated data is σ-compatible by construction, so the
function-level lemma applies with no extra hypothesis. -/
theorem ThreeIterState.stepFocusTable_follows_rel {T : SigmaGenTable}
    {G G' : ThreeIterState}
    (h : ThreeIterState.StepFocusTable T G G')
    (hfol : ∀ k, GamePlay.Follows T.σ (G.plays k)) :
    ∀ k, GamePlay.Follows T.σ (G'.plays k) := by
  obtain ⟨t, p, q, F, Tp, nq, Xi, Xj, hG', hT, hgen, hdata, hstep, rfl⟩ := h
  exact ThreeIterState.stepFocusTable_follows hgen hdata hfol

/-- One leaf step of the three-tree iteration, in table-driven form:
the leaf round is fixed (the silent round `(false, 0)`), so the table
contributes no data — the step is the plain three-tree leaf step. The
table's σ is refined at the leaf step instead (see `TableStep`): the
refinement is a change of strategy, not of data. -/
def ThreeIterState.StepLeafTable (G G' : ThreeIterState) : Prop :=
  ThreeIterState.StepLeaf G G'

/-- A table-driven leaf step preserves the three-tree invariants. -/
theorem ThreeIterState.stepLeafTable_threeInv {G G' : ThreeIterState}
    (h : ThreeIterState.StepLeafTable G G') : G'.ThreeInv :=
  ThreeIterState.stepLeaf_of_stepLeaf h

/-- A table-driven leaf step keeps every pair play following the σ
refined to stay silent at the two current pair prefixes through the
stepping tree — the relation form of `stepLeafRefined_follows`. The
refined strategy is returned existentially (it depends on the
stepping tree, which the relation hides); the separation hypothesis
`hpre` is the open sub-item (R-σ-leaf-prefix), discharged by the
balance discipline (`prefix_sep_of_plays_length_eq`). -/
theorem ThreeIterState.stepLeafTable_follows_refined {G G' : ThreeIterState}
    {σ : ArchitectStrategy}
    (h : ThreeIterState.StepLeafTable G G')
    (hfol : ∀ k, GamePlay.Follows σ (G.plays k))
    (hpre : ∀ t, ∀ k, ∀ i (_hi : i < (G.plays k).length),
      (G.plays k).take i ≠ G.plays (treeGamePair t 0) ∧
      (G.plays k).take i ≠ G.plays (treeGamePair t 1)) :
    ∃ σ' : ArchitectStrategy, (∀ k, GamePlay.Follows σ' (G'.plays k)) ∧
      ∃ t, σ' = σ.refineSilent (G.plays (treeGamePair t 0))
        (G.plays (treeGamePair t 1)) := by
  obtain ⟨t, p, n, nq, hG', hfresh, hstep, rfl⟩ := h
  exact ⟨σ.refineSilent (G.plays (treeGamePair t 0)) (G.plays (treeGamePair t 1)),
    ThreeIterState.stepLeafRefined_follows hfol (hpre t), t, rfl⟩

/-- The play-separation property at a three-tree state: no pair play
occurs as a strict prefix of any pair play, for either pair through
any tree. This is the hypothesis (R-σ-leaf-prefix) in predicate form:
it is what a leaf step's σ refinement needs
(`GamePlay.follows_refineSilent`), and it is NOT implied by the bare
step relations — the interleaving "tree 1 leaf-steps twice while tree
0 never steps, then tree 2 steps" makes `plays 0` a strict prefix of
`plays 2` (both leaf rounds are the same silent round, so the two
plays share the prefix). Separation must come from the stepping
discipline, not from the step definitions: the balance discipline
(equal pair-play lengths, restored by every full round of three
steps, one per tree) is the intended discharge route. -/
def ThreeIterState.Separated (G : ThreeIterState) : Prop :=
  ∀ t, ∀ k, ∀ i (_hi : i < (G.plays k).length),
    (G.plays k).take i ≠ G.plays (treeGamePair t 0) ∧
    (G.plays k).take i ≠ G.plays (treeGamePair t 1)

/-- Equal pair-play lengths give separation: a strict prefix of a play
is strictly shorter than the play, hence strictly shorter than every
play of the same length, so it cannot equal any current pair play.
This discharges (R-σ-leaf-prefix) at every round boundary of a
balanced iteration (all three plays have equal length there). -/
theorem ThreeIterState.prefix_sep_of_plays_length_eq {G : ThreeIterState}
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    G.Separated := by
  intro t k i hi
  refine ⟨?_, ?_⟩ <;> intro hEq
  · have h1 : ((G.plays k).take i).length = i := by
      rw [List.length_take]
      exact min_eq_left hi.le
    have h2 := congrArg List.length hEq
    rw [h1, hlen (treeGamePair t 0) k] at h2
    omega
  · have h1 : ((G.plays k).take i).length = i := by
      rw [List.length_take]
      exact min_eq_left hi.le
    have h2 := congrArg List.length hEq
    rw [h1, hlen (treeGamePair t 1) k] at h2
    omega

/-- One table-driven step of the three-tree iteration, carrying the
table along as part of the state: a focus step keeps the table (its σ
unchanged — the generated moves are read off the same σ); a leaf step
refines the table's σ to stay silent at the two pair prefixes through
the stepping tree (the refinement that keeps the plays following after
the silent leaf round) and keeps the template. The table is therefore
stateful: the iteration's "current strategy" evolves exactly by these
refinements, and the `Follows` invariant is stated against the current
table's σ (`tableStep_follows`, `tableChain_follows`). -/
def ThreeIterState.TableStep (T T' : SigmaGenTable) (G G' : ThreeIterState) : Prop :=
  (T' = T ∧ ThreeIterState.StepFocusTable T G G') ∨
  ∃ t p n nq, ∃ (hG : G.ThreeInv) (hfresh : G.bound < n),
    T' = ⟨T.σ.refineSilent (G.plays (treeGamePair t 0))
      (G.plays (treeGamePair t 1)), T.tab⟩ ∧
    IterState.LeafStep (G.trees t) ((G.trees t).leafStep p n nq) ∧
    G' = G.stepLeaf t p n nq hG hfresh

/-- A table step preserves the three-tree invariants. -/
theorem ThreeIterState.tableStep_threeInv {T T' : SigmaGenTable} {G G' : ThreeIterState}
    (h : ThreeIterState.TableStep T T' G G') : G'.ThreeInv := by
  rcases h with ⟨-, hfocus⟩ | ⟨t, p, n, nq, hG', hfresh, -, hstep, rfl⟩
  · exact ThreeIterState.stepFocusTable_threeInv hfocus
  · exact ThreeIterState.stepLeaf_threeInv hstep

/-- A table step keeps every pair play following the (possibly refined)
table's σ, when the plays follow the old σ and the state is separated:
the focus arm needs nothing more (generated data is σ-compatible by
construction); the leaf arm applies the refinement lemma at the
stepping tree, with separation supplying `hpre`. -/
theorem ThreeIterState.tableStep_follows {T T' : SigmaGenTable} {G G' : ThreeIterState}
    (h : ThreeIterState.TableStep T T' G G')
    (hfol : ∀ k, GamePlay.Follows T.σ (G.plays k))
    (hsep : G.Separated) :
    ∀ k, GamePlay.Follows T'.σ (G'.plays k) := by
  rcases h with ⟨rfl, hfocus⟩ | ⟨t, p, n, nq, hG', hfresh, hT', hstep, rfl⟩
  · exact ThreeIterState.stepFocusTable_follows_rel hfocus hfol
  · subst hT'
    exact ThreeIterState.stepLeafRefined_follows hfol (hsep t)

/-- The table-step relation on table/state pairs, for chaining. -/
abbrev ThreeIterState.TableStepPair (X Y : SigmaGenTable × ThreeIterState) : Prop :=
  ThreeIterState.TableStep X.1 Y.1 X.2 Y.2

/-- A table-driven chain of the three-tree iteration: a (possibly
empty) sequence of table steps from `(T, G)` to `(T', G')`. -/
abbrev ThreeIterState.TableChain (T T' : SigmaGenTable) (G G' : ThreeIterState) :
    Prop :=
  Relation.ReflTransGen ThreeIterState.TableStepPair (T, G) (T', G')

/-- A table chain preserves the three-tree invariants (the initial
state's invariants are the only input; every step carries its own
`ThreeInv` hypothesis internally). Proved on pair variables so the
`ReflTransGen` induction sees a variable index. -/
theorem ThreeIterState.tableChain_threeInv_aux {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.TableStepPair X Y)
    (hG : X.2.ThreeInv) : Y.2.ThreeInv := by
  induction h with
  | refl => exact hG
  | tail _ hstep _ => exact ThreeIterState.tableStep_threeInv hstep

theorem ThreeIterState.tableChain_threeInv {T T' : SigmaGenTable} {G G' : ThreeIterState}
    (h : ThreeIterState.TableChain T T' G G') (hG : G.ThreeInv) : G'.ThreeInv :=
  ThreeIterState.tableChain_threeInv_aux h hG

/-- A table chain keeps every pair play following the final table's σ,
when the plays follow the initial σ and every state reachable along
the chain is separated. The separation hypothesis is quantified over
the chain's own reachable states, so a later "balanced chain" theorem
can supply it from the round discipline (equal play lengths at every
round boundary, via `prefix_sep_of_plays_length_eq`). Proved on pair
variables so the `ReflTransGen` induction sees a variable index. -/
theorem ThreeIterState.tableChain_follows_aux {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.TableStepPair X Y)
    (hfol : ∀ k, GamePlay.Follows X.1.σ (X.2.plays k))
    (hsep : ∀ Z : SigmaGenTable × ThreeIterState,
      Relation.ReflTransGen ThreeIterState.TableStepPair X Z → Z.2.Separated) :
    ∀ k, GamePlay.Follows Y.1.σ (Y.2.plays k) := by
  induction h with
  | refl => exact hfol
  | tail hchain hstep ih =>
    exact ThreeIterState.tableStep_follows hstep ih (hsep _ hchain)

theorem ThreeIterState.tableChain_follows {T T' : SigmaGenTable} {G G' : ThreeIterState}
    (h : ThreeIterState.TableChain T T' G G')
    (hfol : ∀ k, GamePlay.Follows T.σ (G.plays k))
    (hsep : ∀ X : SigmaGenTable × ThreeIterState,
      Relation.ReflTransGen ThreeIterState.TableStepPair (T, G) X → X.2.Separated) :
    ∀ k, GamePlay.Follows T'.σ (G'.plays k) :=
  ThreeIterState.tableChain_follows_aux h hfol hsep

end TableSteps

section BalancedRounds

/-- One table-driven focus step of the three-tree iteration at a
specified tree `t`: the tree-indexed form of `StepFocusTable`, with
the tree exposed so a round can require its three steps to use three
distinct trees. -/
def ThreeIterState.StepFocusTableAt (T : SigmaGenTable) (G G' : ThreeIterState)
    (t : Fin 3) : Prop :=
  ∃ p q F Tp nq Xi Xj, ∃ (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound),
    T.genData G t q = some F ∧ Tp.data = F ∧
    IterState.Step (G.trees t) ((G.trees t).step p F Tp nq Xi Xj) ∧
    G' = G.stepFocus t p F Tp nq Xi Xj hG hT

/-- A tree-indexed focus step is a focus step. -/
theorem ThreeIterState.stepFocusTableAt_stepFocusTable {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) :
    ThreeIterState.StepFocusTable T G G' := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  exact ⟨t, p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩

/-- A tree-indexed focus step preserves the three-tree invariants. -/
theorem ThreeIterState.stepFocusTableAt_threeInv {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) : G'.ThreeInv := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  exact ThreeIterState.stepFocus_threeInv hstep

/-- A tree-indexed focus step keeps every pair play following the
table's σ, with no separation hypothesis: the generated data is
σ-compatible by construction. -/
theorem ThreeIterState.stepFocusTableAt_follows {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t)
    (hfol : ∀ k, GamePlay.Follows T.σ (G.plays k)) :
    ∀ k, GamePlay.Follows T.σ (G'.plays k) := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  exact ThreeIterState.stepFocusTable_follows hgen hdata hfol

/-- A tree-indexed focus step appends one round to each of the two pair
plays through `t` and leaves the third play untouched. -/
theorem ThreeIterState.stepFocusTableAt_plays_length {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) (k : Fin 3) :
    (G'.plays k).length =
      (G.plays k).length +
        (if k = treeGamePair t 0 ∨ k = treeGamePair t 1 then 1 else 0) := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  rw [ThreeIterState.stepFocus_plays]
  by_cases hk1 : k = treeGamePair t 0
  · rw [if_pos hk1, if_pos (Or.inl hk1)]
    simp
  · by_cases hk2 : k = treeGamePair t 1
    · rw [if_neg hk1, if_pos hk2, if_pos (Or.inr hk2)]
      simp
    · rw [if_neg hk1, if_neg hk2, if_neg (not_or.mpr ⟨hk1, hk2⟩)]
      simp

/-- One table step of the three-tree iteration at a specified tree
`t`: the tree-indexed form of `TableStep` — a focus step keeps the
table, a leaf step refines its σ to stay silent at the two pair
prefixes through `t`. -/
def ThreeIterState.TableStepAt (T T' : SigmaGenTable) (G G' : ThreeIterState)
    (t : Fin 3) : Prop :=
  (T' = T ∧ ThreeIterState.StepFocusTableAt T G G' t) ∨
  ∃ p n nq, ∃ (hG : G.ThreeInv) (hfresh : G.bound < n),
    T' = ⟨T.σ.refineSilent (G.plays (treeGamePair t 0))
      (G.plays (treeGamePair t 1)), T.tab⟩ ∧
    IterState.LeafStep (G.trees t) ((G.trees t).leafStep p n nq) ∧
    G' = G.stepLeaf t p n nq hG hfresh

/-- A tree-indexed table step is a table step. -/
theorem ThreeIterState.tableStepAt_tableStep {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) :
    ThreeIterState.TableStep T T' G G' := by
  rcases h with ⟨rfl, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hstep, rfl⟩
  · exact Or.inl ⟨rfl, ThreeIterState.stepFocusTableAt_stepFocusTable hfocus⟩
  · exact Or.inr ⟨t, p, n, nq, hG, hfresh, hT', hstep, rfl⟩

/-- A tree-indexed table step preserves the three-tree invariants. -/
theorem ThreeIterState.tableStepAt_threeInv {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) : G'.ThreeInv :=
  ThreeIterState.tableStep_threeInv (ThreeIterState.tableStepAt_tableStep h)

/-- A tree-indexed table step keeps every pair play following the
(possibly refined) table's σ, when the plays follow the old σ and
the state is separated. -/
theorem ThreeIterState.tableStepAt_follows {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t)
    (hfol : ∀ k, GamePlay.Follows T.σ (G.plays k)) (hsep : G.Separated) :
    ∀ k, GamePlay.Follows T'.σ (G'.plays k) :=
  ThreeIterState.tableStep_follows (ThreeIterState.tableStepAt_tableStep h)
    hfol hsep

/-- A tree-indexed table step appends one round to each of the two pair
plays through `t` and leaves the third play untouched, whether the
step is a focus step or a leaf step. -/
theorem ThreeIterState.tableStepAt_plays_length {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) (k : Fin 3) :
    (G'.plays k).length =
      (G.plays k).length +
        (if k = treeGamePair t 0 ∨ k = treeGamePair t 1 then 1 else 0) := by
  rcases h with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, -, hstep, rfl⟩
  · exact ThreeIterState.stepFocusTableAt_plays_length hfocus k
  · rw [ThreeIterState.stepLeaf_plays]
    by_cases hk1 : k = treeGamePair t 0
    · rw [if_pos hk1, if_pos (Or.inl hk1)]
      simp
    · by_cases hk2 : k = treeGamePair t 1
      · rw [if_neg hk1, if_pos hk2, if_pos (Or.inr hk2)]
        simp
      · rw [if_neg hk1, if_neg hk2, if_neg (not_or.mpr ⟨hk1, hk2⟩)]
        simp

/-- Three distinct trees touch each pair play exactly twice: a pair
play is touched by precisely the two trees it belongs to. Decided
over the finite type, in the style of `treeGamePair_ne`. -/
theorem touched_count_eq_two {t₁ t₂ t₃ : Fin 3}
    (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₂₃ : t₂ ≠ t₃) (k : Fin 3) :
    (if k = treeGamePair t₁ 0 ∨ k = treeGamePair t₁ 1 then 1 else 0) +
    (if k = treeGamePair t₂ 0 ∨ k = treeGamePair t₂ 1 then 1 else 0) +
    (if k = treeGamePair t₃ 0 ∨ k = treeGamePair t₃ 1 then 1 else 0) = 2 := by
  revert t₁ t₂ t₃ k h₁₂ h₁₃ h₂₃
  decide

/-- One balanced round of the three-tree iteration: three table steps,
one per tree, in any order — with at most one leaf step, and if there
is one, it is the FIRST step of the round, when all three pair plays
still have equal length and the state is separated. The second and
third steps are focus steps, which need no separation hypothesis.
This is the discipline that discharges (R-σ-leaf-prefix): a leaf
step mid-round would refine σ at a prefix that may already be a
strict prefix of another play (first-round case: after tree 0's
focus step, `plays 2 = []` is a strict prefix of `plays 0`), breaking
the already-recorded rounds' σ-following; at a round boundary no
current play is a strict prefix of any play, so the refinement is
safe. -/
def ThreeIterState.BalancedRound (T T' : SigmaGenTable) (G G' : ThreeIterState) :
    Prop :=
  ∃ (t₁ t₂ t₃ : Fin 3) (T₁ T₂ : SigmaGenTable) (G₁ G₂ : ThreeIterState),
    t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
    ThreeIterState.TableStepAt T T₁ G G₁ t₁ ∧
    (T₂ = T₁ ∧ ThreeIterState.StepFocusTableAt T₁ G₁ G₂ t₂) ∧
    (T' = T₂ ∧ ThreeIterState.StepFocusTableAt T₂ G₂ G' t₃)

/-- A balanced round appends exactly two rounds to every pair play:
each play is touched by precisely the two steps of its two trees. -/
theorem ThreeIterState.balancedRound_plays_length {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedRound T T' G G')
    (k : Fin 3) :
    (G'.plays k).length = (G.plays k).length + 2 := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, h₁₂, h₁₃, h₂₃, hstep₁, ⟨rfl, hstep₂⟩,
    ⟨rfl, hstep₃⟩⟩ := h
  rw [ThreeIterState.stepFocusTableAt_plays_length hstep₃,
    ThreeIterState.stepFocusTableAt_plays_length hstep₂,
    ThreeIterState.tableStepAt_plays_length hstep₁]
  have hcount := touched_count_eq_two h₁₂ h₁₃ h₂₃ k
  omega

/-- A balanced round preserves the three-tree invariants. -/
theorem ThreeIterState.balancedRound_threeInv {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedRound T T' G G') :
    G'.ThreeInv := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, -, -, -, hstep₁, ⟨rfl, hstep₂⟩,
    ⟨rfl, hstep₃⟩⟩ := h
  exact ThreeIterState.stepFocusTableAt_threeInv hstep₃

/-- A balanced round preserves equal pair-play lengths. -/
theorem ThreeIterState.balancedRound_length_eq {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedRound T T' G G')
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    ∀ k₁ k₂ : Fin 3, (G'.plays k₁).length = (G'.plays k₂).length := by
  intro k₁ k₂
  rw [ThreeIterState.balancedRound_plays_length h,
    ThreeIterState.balancedRound_plays_length h, hlen k₁ k₂]

/-- A balanced round ends separated, when it starts with equal
pair-play lengths: equal lengths are preserved, and equal lengths
give separation. -/
theorem ThreeIterState.balancedRound_separated {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedRound T T' G G')
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    G'.Separated :=
  ThreeIterState.prefix_sep_of_plays_length_eq
    (ThreeIterState.balancedRound_length_eq h hlen)

/-- A balanced round keeps every pair play following the (possibly
refined) table's σ, when the plays follow the old σ and the round
starts separated: the first step — the only one that may be a leaf
step — discharges its refinement hypothesis from the round-boundary
separation, and the two focus steps need none. -/
theorem ThreeIterState.balancedRound_follows {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedRound T T' G G')
    (hfol : ∀ k, GamePlay.Follows T.σ (G.plays k)) (hsep : G.Separated) :
    ∀ k, GamePlay.Follows T'.σ (G'.plays k) := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, -, -, -, hstep₁, ⟨rfl, hstep₂⟩,
    ⟨rfl, hstep₃⟩⟩ := h
  exact ThreeIterState.stepFocusTableAt_follows hstep₃
    (ThreeIterState.stepFocusTableAt_follows hstep₂
      (ThreeIterState.tableStepAt_follows hstep₁ hfol hsep))

/-- The balanced-round relation on table/state pairs, for chaining. -/
abbrev ThreeIterState.BalancedRoundPair (X Y : SigmaGenTable × ThreeIterState) :
    Prop :=
  ThreeIterState.BalancedRound X.1 Y.1 X.2 Y.2

/-- A balanced chain of the three-tree iteration: a (possibly empty)
sequence of balanced rounds from `(T, G)` to `(T', G')`. -/
abbrev ThreeIterState.BalancedChain (T T' : SigmaGenTable) (G G' : ThreeIterState) :
    Prop :=
  Relation.ReflTransGen ThreeIterState.BalancedRoundPair (T, G) (T', G')

/-- A balanced chain preserves the three-tree invariants (the initial
state's invariants are the only input; every step carries its own
`ThreeInv` hypothesis internally). Proved on pair variables so the
`ReflTransGen` induction sees a variable index. -/
theorem ThreeIterState.balancedChain_threeInv_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.BalancedRoundPair X Y)
    (hG : X.2.ThreeInv) : Y.2.ThreeInv := by
  induction h with
  | refl => exact hG
  | tail _ hstep _ => exact ThreeIterState.balancedRound_threeInv hstep

theorem ThreeIterState.balancedChain_threeInv {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedChain T T' G G')
    (hG : G.ThreeInv) : G'.ThreeInv :=
  ThreeIterState.balancedChain_threeInv_aux h hG

/-- A balanced chain preserves equal pair-play lengths. Proved on pair
variables so the `ReflTransGen` induction sees a variable index. -/
theorem ThreeIterState.balancedChain_length_eq_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.BalancedRoundPair X Y)
    (hlen : ∀ k₁ k₂ : Fin 3, (X.2.plays k₁).length = (X.2.plays k₂).length) :
    ∀ k₁ k₂ : Fin 3, (Y.2.plays k₁).length = (Y.2.plays k₂).length := by
  induction h with
  | refl => exact hlen
  | tail _ hstep ih => exact ThreeIterState.balancedRound_length_eq hstep ih

theorem ThreeIterState.balancedChain_length_eq {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedChain T T' G G')
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    ∀ k₁ k₂ : Fin 3, (G'.plays k₁).length = (G'.plays k₂).length :=
  ThreeIterState.balancedChain_length_eq_aux h hlen

/-- Every round boundary along a balanced chain is separated, when the
chain starts with equal pair-play lengths: equal lengths are
preserved along the chain, and equal lengths give separation. -/
theorem ThreeIterState.balancedChain_separated {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedChain T T' G G')
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    G'.Separated :=
  ThreeIterState.prefix_sep_of_plays_length_eq
    (ThreeIterState.balancedChain_length_eq h hlen)

/-- A balanced chain keeps every pair play following the final table's
σ, when the plays follow the initial σ and the chain starts with
equal pair-play lengths: separation at every round boundary is
supplied by the discipline itself (`balancedChain_separated` on the
chain's own prefixes), so no per-state separation hypothesis remains
— this discharges (R-σ-leaf-prefix) for balanced iterations. Proved
on pair variables so the `ReflTransGen` induction sees a variable
index. -/
theorem ThreeIterState.balancedChain_follows_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.BalancedRoundPair X Y)
    (hfol : ∀ k, GamePlay.Follows X.1.σ (X.2.plays k))
    (hlen : ∀ k₁ k₂ : Fin 3, (X.2.plays k₁).length = (X.2.plays k₂).length) :
    ∀ k, GamePlay.Follows Y.1.σ (Y.2.plays k) := by
  induction h with
  | refl => exact hfol
  | tail hchain hstep ih =>
    exact ThreeIterState.balancedRound_follows hstep ih
      (ThreeIterState.balancedChain_separated hchain hlen)

theorem ThreeIterState.balancedChain_follows {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedChain T T' G G')
    (hfol : ∀ k, GamePlay.Follows T.σ (G.plays k))
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    ∀ k, GamePlay.Follows T'.σ (G'.plays k) :=
  ThreeIterState.balancedChain_follows_aux h hfol hlen

/-- The initial three-tree state has empty pair plays. -/
theorem ThreeIterState.initial_plays_empty (T₁ T₂ T₃ : WTree.{0})
    (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund)
    (hT₁ : MemW fund 3 T₁) (hT₂ : MemW fund 3 T₂) (hT₃ : MemW fund 3 T₃)
    (tab₁ tab₂ tab₃ : DataTable)
    (hdata₁ : ∀ q n, T₁.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₁ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₂ : ∀ q n, T₂.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₂ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₃ : ∀ q n, T₃.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₃ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label) (k : Fin 3) :
    (ThreeIterState.initial T₁ T₂ T₃ fund hfund hT₁ hT₂ hT₃ tab₁ tab₂ tab₃
      hdata₁ hdata₂ hdata₃).plays k = [] :=
  (IterState.initial_plays_empty T₁ fund hfund hT₁ tab₁ hdata₁).2 k

/-- The initial three-tree state has equal pair-play lengths, so a
balanced chain can start there: the entry point for
`balancedChain_follows`. -/
theorem ThreeIterState.initial_plays_length_eq (T₁ T₂ T₃ : WTree.{0})
    (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund)
    (hT₁ : MemW fund 3 T₁) (hT₂ : MemW fund 3 T₂) (hT₃ : MemW fund 3 T₃)
    (tab₁ tab₂ tab₃ : DataTable)
    (hdata₁ : ∀ q n, T₁.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₁ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₂ : ∀ q n, T₂.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₂ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₃ : ∀ q n, T₃.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₃ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label) :
    ∀ k₁ k₂ : Fin 3,
      ((ThreeIterState.initial T₁ T₂ T₃ fund hfund hT₁ hT₂ hT₃ tab₁ tab₂ tab₃
        hdata₁ hdata₂ hdata₃).plays k₁).length =
      ((ThreeIterState.initial T₁ T₂ T₃ fund hfund hT₁ hT₂ hT₃ tab₁ tab₂ tab₃
        hdata₁ hdata₂ hdata₃).plays k₂).length := by
  intro k₁ k₂
  rw [ThreeIterState.initial_plays_empty, ThreeIterState.initial_plays_empty]

end BalancedRounds

section ThreeTreeExtraction

/-- A three-tree state is complete when every tree's play is complete
(`PlayState.Complete`, i.e. its `Φ` is `0`). -/
def ThreeIterState.Complete (G : ThreeIterState) : Prop :=
  ∀ i, (G.trees i).play.Complete

/-- The reading of a completed three-tree state as three pairwise-good
`W₃` trees whose pair projections are genuine `σ`-plays: the
three-tree analogue of `CompleteStateReading`, with the genuinely
maintained shared pair plays (`G.plays`) in place of the single-tree
stubs. The index convention is the same: `0 = (T₁, T₂)`,
`1 = (T₁, T₃)`, `2 = (T₂, T₃)`. -/
def ThreeTreeReading (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (G : ThreeIterState) (σ : ArchitectStrategy)
    (T₁ T₂ T₃ : W3Tree fund) : Prop :=
  WLT T₁.1 T₂.1 ∧ WLT T₂.1 T₃.1 ∧
  GoodPair fund T₁.1 T₂.1 ∧ GoodPair fund T₁.1 T₃.1 ∧ GoodPair fund T₂.1 T₃.1 ∧
  ∀ k : Fin 3, GamePlay.Follows σ (G.plays k) ∧
    GamePlay.IsHBig (G.plays k)

/-- The `W₃` tree of tree `i` of a three-tree state: the ambient tree
with its `MemW` proof from the state's own `htree` field, transported
along the shared fundamental sequence. -/
noncomputable def ThreeIterState.treeW3 (G : ThreeIterState)
    (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : ∀ i, (G.trees i).fund = fund) (i : Fin 3) : W3Tree fund :=
  ⟨(G.trees i).region.tree, by
    have h := (G.trees i).htree
    rwa [hfund i] at h⟩

/-- Extraction (sub-gap ②): a complete invariant three-tree state
yields the three-tree reading for its own three ambient trees, when
those trees are `WLT`-ordered and pairwise good and the shared pair
plays follow `σ`. The `H`-big half is automatic (`plays_hbig`); the
`WLT` / `GoodPair` hypotheses are the tree content, discharged for a
concrete triple by `chainTree` below. Completeness and invariance are
carried as the state context the future three-tree TSAL-3 consumes;
the reading's content is the tree conditions plus the genuinely
maintained plays. -/
theorem threeTreeReading_of_complete {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {G : ThreeIterState} {σ : ArchitectStrategy}
    (hfund : ∀ i, (G.trees i).fund = fund)
    (hcomplete : G.Complete) (hinv : G.ThreeInv)
    (hfol : ∀ k, GamePlay.Follows σ (G.plays k))
    (hwlt12 : WLT (G.trees 0).region.tree (G.trees 1).region.tree)
    (hwlt23 : WLT (G.trees 1).region.tree (G.trees 2).region.tree)
    (hg12 : GoodPair fund (G.trees 0).region.tree (G.trees 1).region.tree)
    (hg13 : GoodPair fund (G.trees 0).region.tree (G.trees 2).region.tree)
    (hg23 : GoodPair fund (G.trees 1).region.tree (G.trees 2).region.tree) :
    ThreeTreeReading fund G σ (G.treeW3 fund hfund 0) (G.treeW3 fund hfund 1)
      (G.treeW3 fund hfund 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hwlt12
  · exact hwlt23
  · exact hg12
  · exact hg13
  · exact hg23
  · intro k
    exact ⟨hfol k, G.plays_hbig k⟩

/-- A minimal `W₃` chain tree: one child at each level, terminal value
`n`. Labels are written in successor form so `IsWTree.succ` and
`wlt_succ_iff` apply syntactically; the root label is definitionally
`3`. -/
abbrev chainTree (n : ℕ) : WTree.{0} :=
  WTree.node (0 + 1 + 1 + 1) none
    [WTree.node (0 + 1 + 1) none
      [WTree.node (0 + 1) none [WTree.node 0 (some n) []]]]

/-- The terminal values of a chain tree. -/
theorem chainTree_terminals (n : ℕ) : (chainTree n).terminals = [n] := by
  simp [chainTree, WTree.terminals]

/-- A chain tree lies in `W₃`, for every fundamental sequence. -/
theorem chainTree_memW (fund : Ordinal.{0} → ℕ → Ordinal.{0}) (n : ℕ) :
    MemW fund 3 (chainTree n) := by
  refine ⟨?_, ?_⟩
  · show IsWTree fund (0 + 1 + 1 + 1) (chainTree n)
    apply IsWTree.succ
    · simp
    · intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      apply IsWTree.succ
      · simp
      · intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        apply IsWTree.succ
        · simp
        · intro c hc
          simp only [List.mem_singleton] at hc
          subst hc
          exact IsWTree.leaf
  · rw [chainTree_terminals]
    exact List.pairwise_singleton _ _

/-- Chain trees are `WLT`-ordered by their terminal values. -/
theorem chainTree_wlt {a b : ℕ} (h : a < b) : WLT (chainTree a) (chainTree b) := by
  rw [wlt_succ_iff]
  right
  refine ⟨rfl, ListLex.head ?_⟩
  rw [wlt_succ_iff]
  right
  refine ⟨rfl, ListLex.head ?_⟩
  rw [wlt_succ_iff]
  right
  refine ⟨rfl, ListLex.head ?_⟩
  exact wlt_leaf_iff.mpr h

/-- A chain tree has one root child. -/
theorem chainTree_blk (n : ℕ) : Blk (chainTree n) = 1 := rfl

/-- Any two chain trees form a good pair, by equal block type. -/
theorem chainTree_goodPair (fund : Ordinal.{0} → ℕ → Ordinal.{0}) {a b : ℕ} :
    GoodPair fund (chainTree a) (chainTree b) :=
  goodPair_of_blk_eq (by rw [chainTree_blk, chainTree_blk])

/-- The chain triple discharges the tree content of the extraction:
any complete invariant three-tree state over the chain trees
`chainTree 0 < chainTree 1 < chainTree 2`, whose shared pair plays
follow `σ`, yields the reading. -/
theorem threeTreeReading_chainTriple {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {G : ThreeIterState} {σ : ArchitectStrategy}
    (hfund : ∀ i, (G.trees i).fund = fund)
    (hcomplete : G.Complete) (hinv : G.ThreeInv)
    (hfol : ∀ k, GamePlay.Follows σ (G.plays k))
    (htree0 : (G.trees 0).region.tree = chainTree 0)
    (htree1 : (G.trees 1).region.tree = chainTree 1)
    (htree2 : (G.trees 2).region.tree = chainTree 2) :
    ThreeTreeReading fund G σ (G.treeW3 fund hfund 0) (G.treeW3 fund hfund 1)
      (G.treeW3 fund hfund 2) := by
  apply threeTreeReading_of_complete hfund hcomplete hinv hfol
  · rw [htree0, htree1]
    exact chainTree_wlt (by omega)
  · rw [htree1, htree2]
    exact chainTree_wlt (by omega)
  · rw [htree0, htree1]
    exact chainTree_goodPair fund
  · rw [htree0, htree2]
    exact chainTree_goodPair fund
  · rw [htree1, htree2]
    exact chainTree_goodPair fund

/-- A tree-indexed focus step keeps the ambient tree of every tree. -/
theorem ThreeIterState.stepFocusTableAt_region_tree {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) (i : Fin 3) :
    (G'.trees i).region.tree = (G.trees i).region.tree := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  exact ThreeIterState.stepFocus_region_tree G t p F Tp nq Xi Xj hG hT i

/-- A tree-indexed focus step keeps the fundamental sequence of every
tree. -/
theorem ThreeIterState.stepFocusTableAt_fund {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) (i : Fin 3) :
    (G'.trees i).fund = (G.trees i).fund := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  exact ThreeIterState.stepFocus_fund G t p F Tp nq Xi Xj hG hT i

/-- A tree-indexed table step keeps the ambient tree of every tree. -/
theorem ThreeIterState.tableStepAt_region_tree {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) (i : Fin 3) :
    (G'.trees i).region.tree = (G.trees i).region.tree := by
  rcases h with ⟨rfl, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hstep, rfl⟩
  · exact ThreeIterState.stepFocusTableAt_region_tree hfocus i
  · exact ThreeIterState.stepLeaf_region_tree G t p n nq hG hfresh i

/-- A tree-indexed table step keeps the fundamental sequence of every
tree. -/
theorem ThreeIterState.tableStepAt_fund {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) (i : Fin 3) :
    (G'.trees i).fund = (G.trees i).fund := by
  rcases h with ⟨rfl, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hstep, rfl⟩
  · exact ThreeIterState.stepFocusTableAt_fund hfocus i
  · exact ThreeIterState.stepLeaf_fund G t p n nq hG hfresh i

/-- A balanced round keeps the ambient tree of every tree. -/
theorem ThreeIterState.balancedRound_region_tree {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedRound T T' G G') (i : Fin 3) :
    (G'.trees i).region.tree = (G.trees i).region.tree := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, -, -, -, hstep₁, ⟨rfl, hstep₂⟩, ⟨rfl, hstep₃⟩⟩ := h
  rw [ThreeIterState.stepFocusTableAt_region_tree hstep₃,
    ThreeIterState.stepFocusTableAt_region_tree hstep₂,
    ThreeIterState.tableStepAt_region_tree hstep₁]

/-- A balanced round keeps the fundamental sequence of every tree. -/
theorem ThreeIterState.balancedRound_fund {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedRound T T' G G') (i : Fin 3) :
    (G'.trees i).fund = (G.trees i).fund := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, -, -, -, hstep₁, ⟨rfl, hstep₂⟩, ⟨rfl, hstep₃⟩⟩ := h
  rw [ThreeIterState.stepFocusTableAt_fund hstep₃,
    ThreeIterState.stepFocusTableAt_fund hstep₂,
    ThreeIterState.tableStepAt_fund hstep₁]

/-- A balanced chain keeps the ambient tree of every tree. Proved on
pair variables so the `ReflTransGen` induction sees a variable
index. -/
theorem ThreeIterState.balancedChain_region_tree_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.BalancedRoundPair X Y) (i : Fin 3) :
    (Y.2.trees i).region.tree = (X.2.trees i).region.tree := by
  induction h with
  | refl => rfl
  | tail hchain hstep ih =>
    exact (ThreeIterState.balancedRound_region_tree hstep i).trans ih

theorem ThreeIterState.balancedChain_region_tree {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedChain T T' G G') (i : Fin 3) :
    (G'.trees i).region.tree = (G.trees i).region.tree :=
  ThreeIterState.balancedChain_region_tree_aux h i

/-- A balanced chain keeps the fundamental sequence of every tree.
Proved on pair variables so the `ReflTransGen` induction sees a
variable index. -/
theorem ThreeIterState.balancedChain_fund_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.BalancedRoundPair X Y) (i : Fin 3) :
    (Y.2.trees i).fund = (X.2.trees i).fund := by
  induction h with
  | refl => rfl
  | tail hchain hstep ih =>
    exact (ThreeIterState.balancedRound_fund hstep i).trans ih

theorem ThreeIterState.balancedChain_fund {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedChain T T' G G') (i : Fin 3) :
    (G'.trees i).fund = (G.trees i).fund :=
  ThreeIterState.balancedChain_fund_aux h i

/-- A balanced chain carries the reading setup forward: from a
three-tree state whose plays follow `σ` with equal lengths and whose
trees are the chain triple, to the chain's end — the end state is
invariant, its plays follow the final table's `σ`, and its trees are
still the chain triple, so the reading holds there once it is
complete. -/
theorem threeTreeReading_of_balancedChain
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {T T' : SigmaGenTable} {G₀ G' : ThreeIterState}
    (hfund' : ∀ i, (G'.trees i).fund = fund)
    (hinv₀ : G₀.ThreeInv)
    (hfol₀ : ∀ k, GamePlay.Follows T.σ (G₀.plays k))
    (hlen₀ : ∀ k₁ k₂ : Fin 3, (G₀.plays k₁).length = (G₀.plays k₂).length)
    (htree0 : (G₀.trees 0).region.tree = chainTree 0)
    (htree1 : (G₀.trees 1).region.tree = chainTree 1)
    (htree2 : (G₀.trees 2).region.tree = chainTree 2)
    (hchain : ThreeIterState.BalancedChain T T' G₀ G')
    (hcomplete : G'.Complete) :
    ThreeTreeReading fund G' T'.σ (G'.treeW3 fund hfund' 0)
      (G'.treeW3 fund hfund' 1) (G'.treeW3 fund hfund' 2) := by
  have hinv' : G'.ThreeInv := ThreeIterState.balancedChain_threeInv hchain hinv₀
  have hfol' : ∀ k, GamePlay.Follows T'.σ (G'.plays k) :=
    ThreeIterState.balancedChain_follows hchain hfol₀ hlen₀
  have ht0 : (G'.trees 0).region.tree = chainTree 0 :=
    (ThreeIterState.balancedChain_region_tree hchain 0).trans htree0
  have ht1 : (G'.trees 1).region.tree = chainTree 1 :=
    (ThreeIterState.balancedChain_region_tree hchain 1).trans htree1
  have ht2 : (G'.trees 2).region.tree = chainTree 2 :=
    (ThreeIterState.balancedChain_region_tree hchain 2).trans htree2
  exact threeTreeReading_chainTriple hfund' hcomplete hinv' hfol' ht0 ht1 ht2

/-- The chain-triple reading from the initial state: a balanced chain
starting at the initial three-tree state over the chain triple,
ending in a complete state, yields the reading at the end — with the
plays following the final table's `σ` by the balanced-chain
discipline. -/
theorem threeTreeReading_of_initial_balancedChain
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T T' : SigmaGenTable} {G' : ThreeIterState}
    {tab₁ tab₂ tab₃ : DataTable}
    (hdata₁ : ∀ q n, (chainTree 0).atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₁ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₂ : ∀ q n, (chainTree 1).atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₂ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₃ : ∀ q n, (chainTree 2).atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₃ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hchain : ThreeIterState.BalancedChain T T'
      (ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2) fund hfund
        (chainTree_memW fund 0) (chainTree_memW fund 1) (chainTree_memW fund 2)
        tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃) G')
    (hcomplete : G'.Complete) :
    ThreeTreeReading fund G' T'.σ
      ⟨chainTree 0, chainTree_memW fund 0⟩
      ⟨chainTree 1, chainTree_memW fund 1⟩
      ⟨chainTree 2, chainTree_memW fund 2⟩ := by
  have hfund' : ∀ i, (G'.trees i).fund = fund := fun i =>
    (ThreeIterState.balancedChain_fund hchain i).trans
      (ThreeIterState.initial_trees_fund (chainTree 0) (chainTree 1) (chainTree 2)
        fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
        (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃ i)
  have hinv₀ : (ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2)
      fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
      (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).ThreeInv :=
    ThreeIterState.initial_threeInv (chainTree 0) (chainTree 1) (chainTree 2)
      fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
      (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃
  have hfol₀ : ∀ k, GamePlay.Follows T.σ
      ((ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2) fund hfund
        (chainTree_memW fund 0) (chainTree_memW fund 1) (chainTree_memW fund 2)
        tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).plays k) := fun k => by
    rw [ThreeIterState.initial_plays_empty (chainTree 0) (chainTree 1) (chainTree 2)
      fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
      (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃ k]
    exact GamePlay.follows_nil _
  have hlen₀ : ∀ k₁ k₂ : Fin 3,
      ((ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2) fund hfund
        (chainTree_memW fund 0) (chainTree_memW fund 1) (chainTree_memW fund 2)
        tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).plays k₁).length =
      ((ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2) fund hfund
        (chainTree_memW fund 0) (chainTree_memW fund 1) (chainTree_memW fund 2)
        tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).plays k₂).length :=
    ThreeIterState.initial_plays_length_eq (chainTree 0) (chainTree 1) (chainTree 2)
      fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
      (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃
  have h0 : ((ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2)
      fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
      (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).trees 0).region.tree
      = chainTree 0 :=
    ThreeIterState.initial_trees_region_tree (chainTree 0) (chainTree 1) (chainTree 2)
      fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
      (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃ 0
  have h1 : ((ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2)
      fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
      (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).trees 1).region.tree
      = chainTree 1 :=
    ThreeIterState.initial_trees_region_tree (chainTree 0) (chainTree 1) (chainTree 2)
      fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
      (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃ 1
  have h2 : ((ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2)
      fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
      (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).trees 2).region.tree
      = chainTree 2 :=
    ThreeIterState.initial_trees_region_tree (chainTree 0) (chainTree 1) (chainTree 2)
      fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
      (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃ 2
  have ht0 : (G'.trees 0).region.tree = chainTree 0 := by
    have h := ThreeIterState.balancedChain_region_tree hchain 0
    rw [ThreeIterState.initial_trees_region_tree (chainTree 0) (chainTree 1)
      (chainTree 2) fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
      (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃ 0] at h
    exact h
  have ht1 : (G'.trees 1).region.tree = chainTree 1 := by
    have h := ThreeIterState.balancedChain_region_tree hchain 1
    rw [ThreeIterState.initial_trees_region_tree (chainTree 0) (chainTree 1)
      (chainTree 2) fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
      (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃ 1] at h
    exact h
  have ht2 : (G'.trees 2).region.tree = chainTree 2 := by
    have h := ThreeIterState.balancedChain_region_tree hchain 2
    rw [ThreeIterState.initial_trees_region_tree (chainTree 0) (chainTree 1)
      (chainTree 2) fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
      (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃ 2] at h
    exact h
  have h := threeTreeReading_of_balancedChain hfund' hinv₀ hfol₀ hlen₀ h0 h1 h2
    hchain hcomplete
  have e0 : G'.treeW3 fund hfund' 0 = ⟨chainTree 0, chainTree_memW fund 0⟩ :=
    Subtype.ext ht0
  have e1 : G'.treeW3 fund hfund' 1 = ⟨chainTree 1, chainTree_memW fund 1⟩ :=
    Subtype.ext ht1
  have e2 : G'.treeW3 fund hfund' 2 = ⟨chainTree 2, chainTree_memW fund 2⟩ :=
    Subtype.ext ht2
  rwa [e0, e1, e2] at h

/-- The single-tree reading's play conjuncts are vacuous: along any
chain from the initial scheduled state the pair plays stay empty, so
they follow every `σ` and are `H`-big. This pins down the status of
the single-state `hread` (see the file header, R-σ): its play content
is empty, and its tree content cannot be closed at the single-state
level in a `σ`-tied way — the trees must come from the three-tree
simultaneous iteration. -/
theorem completeStateReading_plays_of_chain
    {B : ℕ} {s₀ : ℕ} {ss' : List ℕ} (hlen : ss'.length = B + s₀ + 2)
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {σ : ArchitectStrategy} {G' : IterState}
    (hchain : Relation.ReflTransGen IterState.AnyStep
      (IterState.initial (schedTree B (s₀ :: ss')) fund hfund
        (schedTree_memW hlen) (schedTab B (s₀ :: ss'))
        (fun _q _n hat h0 => schedTab_spec hlen hfund hat h0)) G') :
    ∀ k : Fin 3, GamePlay.Follows σ (G'.play.play.plays k) ∧
      GamePlay.IsHBig (G'.play.play.plays k) := by
  have h := IterState.plays_empty_of_initial_chain (schedTree B (s₀ :: ss')) fund hfund
    (schedTree_memW hlen) (schedTab B (s₀ :: ss'))
    (fun _q _n hat h0 => schedTab_spec hlen hfund hat h0) hchain
  intro k
  rw [h.1 k]
  exact ⟨GamePlay.follows_nil σ, isHBig_nil⟩

end ThreeTreeExtraction

section ThreeTreeCompletion

/-- Synchronising two rounds keeps Φ: the synchronisation rewrites
the partial play but carries the ledger entries over unchanged, and
Φ is read off the entries alone. -/
theorem IterState.syncTwoRounds_phi {G : IterState} {k₁ k₂ : Fin 3}
    (hk : k₁ ≠ k₂) {r₁ r₂ : GameRound} {B : ℕ}
    (hB : G.strong.play.Bounded B)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x)
    (hne₁ : r₁.Δ.Nonempty) (hne₂ : r₂.Δ.Nonempty) :
    (G.syncTwoRounds k₁ k₂ hk r₁ r₂ hB hfresh₁ hfresh₂ hne₁ hne₂).play.phi =
      G.play.phi := rfl

/-- A focus step's trees keep the Φ of every tree other than the
stepping one (those trees only synchronise the two rounds). -/
theorem ThreeIterState.stepFocusTrees_phi_of_ne (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ)
    (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) (i : Fin 3) (hi : i ≠ t) :
    (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).play.phi = (G.trees i).play.phi := by
  simp only [ThreeIterState.stepFocusTrees, hi, if_false]
  exact IterState.syncTwoRounds_phi _ _ _ _ _ _

/-- A focus step's trees keep the stepping tree's Φ up to its own
single-tree step (the synchronisation on top adds nothing). -/
theorem ThreeIterState.stepFocusTrees_phi_of_eq (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ)
    (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) :
    (G.stepFocusTrees t p F Tp nq Xi Xj hG hT t).play.phi =
      ((G.trees t).step p F Tp nq Xi Xj).play.phi := by
  simp only [ThreeIterState.stepFocusTrees, if_true]
  exact IterState.syncTwoRounds_phi _ _ _ _ _ _

/-- A focus step of the three-tree state keeps the Φ of every tree
other than the stepping one. -/
theorem ThreeIterState.stepFocus_phi_of_ne (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ)
    (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) (i : Fin 3) (hi : i ≠ t) :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).play.phi =
      (G.trees i).play.phi := by
  show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).play.phi = (G.trees i).play.phi
  exact ThreeIterState.stepFocusTrees_phi_of_ne G t p F Tp nq Xi Xj hG hT i hi

/-- A focus step of the three-tree state keeps the stepping tree's Φ
up to its own single-tree step. -/
theorem ThreeIterState.stepFocus_phi_of_eq (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ)
    (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees t).play.phi =
      ((G.trees t).step p F Tp nq Xi Xj).play.phi := by
  show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT t).play.phi =
    ((G.trees t).step p F Tp nq Xi Xj).play.phi
  exact ThreeIterState.stepFocusTrees_phi_of_eq G t p F Tp nq Xi Xj hG hT

/-- A focus step strictly decreases the stepping tree's Φ (the
single-tree ledger step does, and the synchronisation adds nothing). -/
theorem ThreeIterState.stepFocus_phi_decrease {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound}
    (hstep : IterState.Step (G.trees t) ((G.trees t).step p F Tp nq Xi Xj)) :
    Multiset.IsDershowitzMannaLT
      ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees t).play.phi
      (G.trees t).play.phi := by
  rw [ThreeIterState.stepFocus_phi_of_eq]
  exact PlayState.ledgerStep_phi_decrease (IterState.step_of_step (hG.1 t) hstep).1

/-- A leaf step's trees keep the Φ of every tree other than the
stepping one. -/
theorem ThreeIterState.stepLeafTrees_phi_of_ne (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) (i : Fin 3) (hi : i ≠ t) :
    (G.stepLeafTrees t p n nq hG hfresh i).play.phi = (G.trees i).play.phi := by
  simp only [ThreeIterState.stepLeafTrees, hi, if_false]
  exact IterState.syncTwoRounds_phi _ _ _ _ _ _

/-- A leaf step's trees keep the stepping tree's Φ up to its own
single-tree leaf step. -/
theorem ThreeIterState.stepLeafTrees_phi_of_eq (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) :
    (G.stepLeafTrees t p n nq hG hfresh t).play.phi =
      ((G.trees t).leafStep p n nq).play.phi := by
  simp only [ThreeIterState.stepLeafTrees, if_true]
  exact IterState.syncTwoRounds_phi _ _ _ _ _ _

/-- A leaf step of the three-tree state keeps the Φ of every tree
other than the stepping one. -/
theorem ThreeIterState.stepLeaf_phi_of_ne (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) (i : Fin 3) (hi : i ≠ t) :
    ((G.stepLeaf t p n nq hG hfresh).trees i).play.phi =
      (G.trees i).play.phi := by
  show (G.stepLeafTrees t p n nq hG hfresh i).play.phi = (G.trees i).play.phi
  exact ThreeIterState.stepLeafTrees_phi_of_ne G t p n nq hG hfresh i hi

/-- A leaf step of the three-tree state keeps the stepping tree's Φ
up to its own single-tree leaf step. -/
theorem ThreeIterState.stepLeaf_phi_of_eq (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) :
    ((G.stepLeaf t p n nq hG hfresh).trees t).play.phi =
      ((G.trees t).leafStep p n nq).play.phi := by
  show (G.stepLeafTrees t p n nq hG hfresh t).play.phi =
    ((G.trees t).leafStep p n nq).play.phi
  exact ThreeIterState.stepLeafTrees_phi_of_eq G t p n nq hG hfresh

/-- A leaf step strictly decreases the stepping tree's Φ. -/
theorem ThreeIterState.stepLeaf_phi_decrease {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n}
    (hstep : IterState.LeafStep (G.trees t) ((G.trees t).leafStep p n nq)) :
    Multiset.IsDershowitzMannaLT
      ((G.stepLeaf t p n nq hG hfresh).trees t).play.phi
      (G.trees t).play.phi := by
  rw [ThreeIterState.stepLeaf_phi_of_eq]
  exact PlayState.ledgerStep_phi_decrease
    (IterState.leafStep_of_leafStep (hG.1 t) hstep).1

/-- The total termination measure of a three-tree state: the multiset
sum of the three trees' Φ's. A step of any one tree strictly
decreases it (that tree's Φ drops, the other two are untouched), so
a balanced round — three steps, one per tree — does too. -/
def ThreeIterState.totalPhi (G : ThreeIterState) : Multiset Ordinal.{0} :=
  (G.trees 0).play.phi + (G.trees 1).play.phi + (G.trees 2).play.phi

/-- A focus step of the three-tree state strictly decreases the total
Φ. -/
theorem ThreeIterState.stepFocus_totalPhi_decrease {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound}
    (hstep : IterState.Step (G.trees t) ((G.trees t).step p F Tp nq Xi Xj)) :
    Multiset.IsDershowitzMannaLT
      (G.stepFocus t p F Tp nq Xi Xj hG hT).totalPhi G.totalPhi := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · have hdec := ThreeIterState.stepFocus_phi_decrease (hG := hG) (hT := hT) hstep
    have e1 : ((G.stepFocus 0 p F Tp nq Xi Xj hG hT).trees 1).play.phi =
        (G.trees 1).play.phi :=
      ThreeIterState.stepFocus_phi_of_ne G 0 p F Tp nq Xi Xj hG hT 1 (by decide)
    have e2 : ((G.stepFocus 0 p F Tp nq Xi Xj hG hT).trees 2).play.phi =
        (G.trees 2).play.phi :=
      ThreeIterState.stepFocus_phi_of_ne G 0 p F Tp nq Xi Xj hG hT 2 (by decide)
    unfold ThreeIterState.totalPhi
    rw [e1, e2]
    exact dm_add_right (dm_add_right hdec)
  · have hdec := ThreeIterState.stepFocus_phi_decrease (hG := hG) (hT := hT) hstep
    have e0 : ((G.stepFocus 1 p F Tp nq Xi Xj hG hT).trees 0).play.phi =
        (G.trees 0).play.phi :=
      ThreeIterState.stepFocus_phi_of_ne G 1 p F Tp nq Xi Xj hG hT 0 (by decide)
    have e2 : ((G.stepFocus 1 p F Tp nq Xi Xj hG hT).trees 2).play.phi =
        (G.trees 2).play.phi :=
      ThreeIterState.stepFocus_phi_of_ne G 1 p F Tp nq Xi Xj hG hT 2 (by decide)
    unfold ThreeIterState.totalPhi
    rw [e0, e2]
    exact dm_add_right (dm_add_left hdec)
  · have hdec := ThreeIterState.stepFocus_phi_decrease (hG := hG) (hT := hT) hstep
    have e0 : ((G.stepFocus 2 p F Tp nq Xi Xj hG hT).trees 0).play.phi =
        (G.trees 0).play.phi :=
      ThreeIterState.stepFocus_phi_of_ne G 2 p F Tp nq Xi Xj hG hT 0 (by decide)
    have e1 : ((G.stepFocus 2 p F Tp nq Xi Xj hG hT).trees 1).play.phi =
        (G.trees 1).play.phi :=
      ThreeIterState.stepFocus_phi_of_ne G 2 p F Tp nq Xi Xj hG hT 1 (by decide)
    unfold ThreeIterState.totalPhi
    rw [e0, e1]
    exact dm_add_left hdec

/-- A leaf step of the three-tree state strictly decreases the total
Φ. -/
theorem ThreeIterState.stepLeaf_totalPhi_decrease {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n}
    (hstep : IterState.LeafStep (G.trees t) ((G.trees t).leafStep p n nq)) :
    Multiset.IsDershowitzMannaLT
      (G.stepLeaf t p n nq hG hfresh).totalPhi G.totalPhi := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · have hdec := ThreeIterState.stepLeaf_phi_decrease (hG := hG) (hfresh := hfresh) hstep
    have e1 : ((G.stepLeaf 0 p n nq hG hfresh).trees 1).play.phi =
        (G.trees 1).play.phi :=
      ThreeIterState.stepLeaf_phi_of_ne G 0 p n nq hG hfresh 1 (by decide)
    have e2 : ((G.stepLeaf 0 p n nq hG hfresh).trees 2).play.phi =
        (G.trees 2).play.phi :=
      ThreeIterState.stepLeaf_phi_of_ne G 0 p n nq hG hfresh 2 (by decide)
    unfold ThreeIterState.totalPhi
    rw [e1, e2]
    exact dm_add_right (dm_add_right hdec)
  · have hdec := ThreeIterState.stepLeaf_phi_decrease (hG := hG) (hfresh := hfresh) hstep
    have e0 : ((G.stepLeaf 1 p n nq hG hfresh).trees 0).play.phi =
        (G.trees 0).play.phi :=
      ThreeIterState.stepLeaf_phi_of_ne G 1 p n nq hG hfresh 0 (by decide)
    have e2 : ((G.stepLeaf 1 p n nq hG hfresh).trees 2).play.phi =
        (G.trees 2).play.phi :=
      ThreeIterState.stepLeaf_phi_of_ne G 1 p n nq hG hfresh 2 (by decide)
    unfold ThreeIterState.totalPhi
    rw [e0, e2]
    exact dm_add_right (dm_add_left hdec)
  · have hdec := ThreeIterState.stepLeaf_phi_decrease (hG := hG) (hfresh := hfresh) hstep
    have e0 : ((G.stepLeaf 2 p n nq hG hfresh).trees 0).play.phi =
        (G.trees 0).play.phi :=
      ThreeIterState.stepLeaf_phi_of_ne G 2 p n nq hG hfresh 0 (by decide)
    have e1 : ((G.stepLeaf 2 p n nq hG hfresh).trees 1).play.phi =
        (G.trees 1).play.phi :=
      ThreeIterState.stepLeaf_phi_of_ne G 2 p n nq hG hfresh 1 (by decide)
    unfold ThreeIterState.totalPhi
    rw [e0, e1]
    exact dm_add_left hdec

/-- A tree-indexed focus step strictly decreases the total Φ. -/
theorem ThreeIterState.stepFocusTableAt_totalPhi_decrease {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) :
    Multiset.IsDershowitzMannaLT G'.totalPhi G.totalPhi := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  exact ThreeIterState.stepFocus_totalPhi_decrease hstep

/-- A tree-indexed table step — focus or leaf — strictly decreases
the total Φ. -/
theorem ThreeIterState.tableStepAt_totalPhi_decrease {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) :
    Multiset.IsDershowitzMannaLT G'.totalPhi G.totalPhi := by
  rcases h with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hstep, rfl⟩
  · obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := hfocus
    exact ThreeIterState.stepFocus_totalPhi_decrease hstep
  · exact ThreeIterState.stepLeaf_totalPhi_decrease hstep

/-- A balanced round strictly decreases the total Φ: each of its
three steps does. -/
theorem ThreeIterState.balancedRound_totalPhi_decrease {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedRound T T' G G') :
    Multiset.IsDershowitzMannaLT G'.totalPhi G.totalPhi := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, -, -, -, hstep₁, ⟨rfl, hstep₂⟩,
    ⟨rfl, hstep₃⟩⟩ := h
  exact (ThreeIterState.stepFocusTableAt_totalPhi_decrease hstep₃).trans
    ((ThreeIterState.stepFocusTableAt_totalPhi_decrease hstep₂).trans
      (ThreeIterState.tableStepAt_totalPhi_decrease hstep₁))

/-- The three-tree completion, conditional on a balanced-round oracle:
from any invariant three-tree state there is a finite balanced chain
ending in a complete invariant state — the total Φ strictly
decreases along the chain in the Dershowitz–Manna order, so the
chain terminates. This is the three-tree analogue of
`IterState.exists_chain_to_complete_any_aux`; discharging the oracle
for the chain triple is the remaining work of (R-σ) (a), see the file
header. -/
theorem ThreeIterState.exists_balancedChain_to_complete_aux
    (oracle : ∀ (T : SigmaGenTable) (G : ThreeIterState), G.ThreeInv → ¬ G.Complete →
      ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.BalancedRound T T' G G' ∧ G'.ThreeInv)
    (M : Multiset Ordinal.{0}) :
    ∀ (T : SigmaGenTable) (G : ThreeIterState), G.ThreeInv → G.totalPhi = M →
      ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.BalancedChain T T' G G' ∧ G'.Complete ∧ G'.ThreeInv := by
  refine dm_wellFounded.induction
    (C := fun M => ∀ (T : SigmaGenTable) (G : ThreeIterState), G.ThreeInv →
      G.totalPhi = M → ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.BalancedChain T T' G G' ∧ G'.Complete ∧ G'.ThreeInv) M ?_
  intro M ih T G hG hphi
  rcases Classical.em G.Complete with hcomp | hcomp
  · exact ⟨T, G, Relation.ReflTransGen.refl, hcomp, hG⟩
  · obtain ⟨T₂, G₂, hround, hG₂⟩ := oracle T G hG hcomp
    have hdec : Multiset.IsDershowitzMannaLT G₂.totalPhi M := by
      rw [← hphi]
      exact ThreeIterState.balancedRound_totalPhi_decrease hround
    obtain ⟨T', G', hchain, hcomp', hG'⟩ := ih G₂.totalPhi hdec T₂ G₂ hG₂ rfl
    exact ⟨T', G', Relation.ReflTransGen.head hround hchain, hcomp', hG'⟩

/-- The three-tree completion, conditional on a balanced-round oracle:
from any invariant three-tree state there is a finite balanced chain
ending in a complete invariant state. -/
theorem ThreeIterState.exists_balancedChain_to_complete
    (oracle : ∀ (T : SigmaGenTable) (G : ThreeIterState), G.ThreeInv → ¬ G.Complete →
      ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.BalancedRound T T' G G' ∧ G'.ThreeInv)
    (T : SigmaGenTable) (G : ThreeIterState) (hG : G.ThreeInv) :
    ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.BalancedChain T T' G G' ∧ G'.Complete ∧ G'.ThreeInv :=
  ThreeIterState.exists_balancedChain_to_complete_aux oracle G.totalPhi T G hG rfl

/-- A chain tree has one root child. -/
theorem chainTree_children_length (n : ℕ) : (chainTree n).children.length = 1 := rfl

/-- The Φ of one tree of the initial three-tree state is the single
obligation of the root: label `3` with the root's child count as
remaining quota. -/
theorem ThreeIterState.initial_phi (T₁ T₂ T₃ : WTree.{0})
    (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund)
    (hT₁ : MemW fund 3 T₁) (hT₂ : MemW fund 3 T₂) (hT₃ : MemW fund 3 T₃)
    (tab₁ tab₂ tab₃ : DataTable)
    (hdata₁ : ∀ q n, T₁.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₁ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₂ : ∀ q n, T₂.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₂ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₃ : ∀ q n, T₃.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₃ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label) (i : Fin 3) :
    ((ThreeIterState.initial T₁ T₂ T₃ fund hfund hT₁ hT₂ hT₃ tab₁ tab₂ tab₃
      hdata₁ hdata₂ hdata₃).trees i).play.phi =
      phiOf ([(3, (if i = 0 then T₁ else if i = 1 then T₂ else T₃).children.length)] :
        List (Ordinal.{0} × ℕ)) := by
  rcases fin_three_eq i with rfl | rfl | rfl <;> rfl

/-- The three trees of the initial chain-triple state start with equal
Φ — the common starting point of the simultaneous-completion design
for the balanced-round oracle (see the file header, R-σ (a)): all
three chain trees have one root child, so each initial Φ is the
single obligation `(3, 1)`. -/
theorem chainTriple_initial_phi {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    {tab₁ tab₂ tab₃ : DataTable}
    (hdata₁ : ∀ q n, (chainTree 0).atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₁ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₂ : ∀ q n, (chainTree 1).atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₂ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₃ : ∀ q n, (chainTree 2).atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₃ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (i j : Fin 3) :
    ((ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2) fund hfund
      (chainTree_memW fund 0) (chainTree_memW fund 1) (chainTree_memW fund 2)
      tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).trees i).play.phi =
    ((ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2) fund hfund
      (chainTree_memW fund 0) (chainTree_memW fund 1) (chainTree_memW fund 2)
      tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).trees j).play.phi := by
  rw [ThreeIterState.initial_phi, ThreeIterState.initial_phi]
  rcases fin_three_eq i with rfl | rfl | rfl <;>
    rcases fin_three_eq j with rfl | rfl | rfl <;> rfl

end ThreeTreeCompletion

section ThreeTreeOracle

/- The balanced-round oracle of `exists_balancedChain_to_complete` is
FALSE at the initial chain-triple state — the (R-σ) (a)
simultaneous-completion route cannot run on chain trees. The
obstruction is proved here, not asserted: a focus step at a chain
node would need room (`IterState.step_needs_room`: the bound plus one
below the node's successor count), but every chain node has one child
and the bound starts at `0`; and the designated node is the label-`2`
node, not a leaf, so no leaf step applies either. The first step of
any balanced round is therefore impossible, for every tree. The chain
triple stays valid as reading content (`WLT`-ordered, pairwise good),
but it cannot serve as the iteration's ambient trees: the oracle needs
roomy trees — nodes with superincreasing successor counts, as in the
scheduling tree — and which roomy triple replaces the chain triple
(three scheduling-tree variants with distinct terminals? how do
`WLT`/`GoodPair` transfer?) is the next design decision. -/

/-- No focus step is possible from the initial state over a chain tree:
the only created position is the root, whose next slot is `[0]`, the
label-`2` node with a single child — and `step_needs_room` forces any
focus step's node to have more children than the bound plus one, while
the bound here is `0`. -/
theorem no_step_of_initial_chainTree {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (n : ℕ) {tab : DataTable}
    (hdata : ∀ q m, (chainTree n).atPath q = some m → m.label ≠ 0 →
      ∃ F : FocusData, tab q = some F ∧ F.Legal ∧ F.pos.1 = m ∧
        (F.label : Ordinal) = m.label) :
    ¬ ∃ G', IterState.Step
      (IterState.initial (chainTree n) fund hfund (chainTree_memW fund n) tab hdata)
      G' := by
  rintro ⟨G', p, F, Tp, nq, Xi, Xj, hp, hqpos, hdes, htab, hF, hat, hnq0, hFpos,
    hTpD, hT, hTex, hrecI, hrecJ, rfl⟩
  have hcreated : (IterState.initial (chainTree n) fund hfund (chainTree_memW fund n)
      tab hdata).build.created = {[]} := rfl
  rw [hcreated, Finset.mem_singleton] at hp
  subst hp
  have hns : (IterState.initial (chainTree n) fund hfund (chainTree_memW fund n)
      tab hdata).build.nextSlot [] = 0 := by
    show Nat.find (exists_missing_slot
      (IterState.initial (chainTree n) fund hfund (chainTree_memW fund n)
        tab hdata).build []) = 0
    rw [Nat.find_eq_iff]
    constructor
    · show [0] ∉ ({[]} : Finset (List ℕ))
      decide
    · intro m hm
      omega
  -- The designated node is the label-`2` node at `[0]`, with one child.
  have hat0 : (chainTree n).atPath [0] =
      some (WTree.node (0 + 1 + 1) none
        [WTree.node (0 + 1) none [WTree.node 0 (some n) []]]) := rfl
  have hat' : (chainTree n).atPath [0] = some nq := by
    have h := hat
    rw [hns] at h
    simp only [List.nil_append] at h
    exact h
  rw [hat0] at hat'
  have hnode : nq = WTree.node (0 + 1 + 1) none
      [WTree.node (0 + 1) none [WTree.node 0 (some n) []]] :=
    (Option.some.inj hat').symm
  have hδ : nq.label = (0 + 1) + 1 := by simp [hnode]
  have hchildren : nq.children.length = 1 := by simp [hnode]
  have hbound : (IterState.initial (chainTree n) fund hfund (chainTree_memW fund n)
      tab hdata).strong.bound = 0 := rfl
  have hroom := IterState.step_needs_room (G := IterState.initial (chainTree n) fund
    hfund (chainTree_memW fund n) tab hdata) (F := F) (Xj := Xj) hat hT hrecI
    (δ := 0 + 1) hδ
  rw [hbound, hchildren] at hroom
  omega

/-- No leaf step is possible from the initial state over a chain tree
either: the designated node at `[0]` has one child, while a leaf step
needs a childless terminal node. -/
theorem no_leafStep_of_initial_chainTree {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (n : ℕ) {tab : DataTable}
    (hdata : ∀ q m, (chainTree n).atPath q = some m → m.label ≠ 0 →
      ∃ F : FocusData, tab q = some F ∧ F.Legal ∧ F.pos.1 = m ∧
        (F.label : Ordinal) = m.label) :
    ¬ ∃ G', IterState.LeafStep
      (IterState.initial (chainTree n) fund hfund (chainTree_memW fund n) tab hdata)
      G' := by
  rintro ⟨G', p, n', nq, hp, hqpos, hdes, hat, hnq, rfl⟩
  have hcreated : (IterState.initial (chainTree n) fund hfund (chainTree_memW fund n)
      tab hdata).build.created = {[]} := rfl
  rw [hcreated, Finset.mem_singleton] at hp
  subst hp
  have hns : (IterState.initial (chainTree n) fund hfund (chainTree_memW fund n)
      tab hdata).build.nextSlot [] = 0 := by
    show Nat.find (exists_missing_slot
      (IterState.initial (chainTree n) fund hfund (chainTree_memW fund n)
        tab hdata).build []) = 0
    rw [Nat.find_eq_iff]
    constructor
    · show [0] ∉ ({[]} : Finset (List ℕ))
      decide
    · intro m hm
      omega
  have hat0 : (chainTree n).atPath [0] =
      some (WTree.node (0 + 1 + 1) none
        [WTree.node (0 + 1) none [WTree.node 0 (some n) []]]) := rfl
  have hat' : (chainTree n).atPath [0] = some nq := by
    have h := hat
    rw [hns] at h
    simp only [List.nil_append] at h
    exact h
  rw [hat0] at hat'
  have hnode : nq = WTree.node (0 + 1 + 1) none
      [WTree.node (0 + 1) none [WTree.node 0 (some n) []]] :=
    (Option.some.inj hat').symm
  have hc0 : nq.children.length = 0 := by simp [hnq]
  have hc1 : nq.children.length = 1 := by simp [hnode]
  rw [hc0] at hc1
  omega

/-- No focus step is possible from any tree of the initial chain-triple
state. -/
theorem no_step_of_initial_chainTriple {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    {tab₁ tab₂ tab₃ : DataTable}
    (hdata₁ : ∀ q m, (chainTree 0).atPath q = some m → m.label ≠ 0 →
      ∃ F : FocusData, tab₁ q = some F ∧ F.Legal ∧ F.pos.1 = m ∧
        (F.label : Ordinal) = m.label)
    (hdata₂ : ∀ q m, (chainTree 1).atPath q = some m → m.label ≠ 0 →
      ∃ F : FocusData, tab₂ q = some F ∧ F.Legal ∧ F.pos.1 = m ∧
        (F.label : Ordinal) = m.label)
    (hdata₃ : ∀ q m, (chainTree 2).atPath q = some m → m.label ≠ 0 →
      ∃ F : FocusData, tab₃ q = some F ∧ F.Legal ∧ F.pos.1 = m ∧
        (F.label : Ordinal) = m.label)
    (i : Fin 3) :
    ¬ ∃ G', IterState.Step
      ((ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2) fund hfund
        (chainTree_memW fund 0) (chainTree_memW fund 1) (chainTree_memW fund 2)
        tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).trees i) G' := by
  rcases fin_three_eq i with rfl | rfl | rfl
  · exact no_step_of_initial_chainTree hfund 0 hdata₁
  · exact no_step_of_initial_chainTree hfund 1 hdata₂
  · exact no_step_of_initial_chainTree hfund 2 hdata₃

/-- No leaf step is possible from any tree of the initial chain-triple
state. -/
theorem no_leafStep_of_initial_chainTriple {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    {tab₁ tab₂ tab₃ : DataTable}
    (hdata₁ : ∀ q m, (chainTree 0).atPath q = some m → m.label ≠ 0 →
      ∃ F : FocusData, tab₁ q = some F ∧ F.Legal ∧ F.pos.1 = m ∧
        (F.label : Ordinal) = m.label)
    (hdata₂ : ∀ q m, (chainTree 1).atPath q = some m → m.label ≠ 0 →
      ∃ F : FocusData, tab₂ q = some F ∧ F.Legal ∧ F.pos.1 = m ∧
        (F.label : Ordinal) = m.label)
    (hdata₃ : ∀ q m, (chainTree 2).atPath q = some m → m.label ≠ 0 →
      ∃ F : FocusData, tab₃ q = some F ∧ F.Legal ∧ F.pos.1 = m ∧
        (F.label : Ordinal) = m.label)
    (i : Fin 3) :
    ¬ ∃ G', IterState.LeafStep
      ((ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2) fund hfund
        (chainTree_memW fund 0) (chainTree_memW fund 1) (chainTree_memW fund 2)
        tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).trees i) G' := by
  rcases fin_three_eq i with rfl | rfl | rfl
  · exact no_leafStep_of_initial_chainTree hfund 0 hdata₁
  · exact no_leafStep_of_initial_chainTree hfund 1 hdata₂
  · exact no_leafStep_of_initial_chainTree hfund 2 hdata₃

/-- No balanced round exists from the initial chain-triple state: its
first step would have to be a focus or leaf step of one of the three
trees, and neither is possible there. -/
theorem no_balancedRound_of_initial_chainTriple
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    {tab₁ tab₂ tab₃ : DataTable}
    (hdata₁ : ∀ q m, (chainTree 0).atPath q = some m → m.label ≠ 0 →
      ∃ F : FocusData, tab₁ q = some F ∧ F.Legal ∧ F.pos.1 = m ∧
        (F.label : Ordinal) = m.label)
    (hdata₂ : ∀ q m, (chainTree 1).atPath q = some m → m.label ≠ 0 →
      ∃ F : FocusData, tab₂ q = some F ∧ F.Legal ∧ F.pos.1 = m ∧
        (F.label : Ordinal) = m.label)
    (hdata₃ : ∀ q m, (chainTree 2).atPath q = some m → m.label ≠ 0 →
      ∃ F : FocusData, tab₃ q = some F ∧ F.Legal ∧ F.pos.1 = m ∧
        (F.label : Ordinal) = m.label)
    (T : SigmaGenTable) :
    ¬ ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.BalancedRound T T'
        (ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2) fund hfund
          (chainTree_memW fund 0) (chainTree_memW fund 1) (chainTree_memW fund 2)
          tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃) G' := by
  rintro ⟨T', G', t₁, t₂, t₃, T₁, T₂, G₁, G₂, -, -, -, hstep₁, -, -⟩
  rcases hstep₁ with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hstep, rfl⟩
  · obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := hfocus
    exact no_step_of_initial_chainTriple hfund hdata₁ hdata₂ hdata₃ t₁ ⟨_, hstep⟩
  · exact no_leafStep_of_initial_chainTriple hfund hdata₁ hdata₂ hdata₃ t₁ ⟨_, hstep⟩

/-- The balanced-round oracle is false at the initial chain-triple
state — so `exists_balancedChain_to_complete` cannot be discharged
for the chain triple. The initial state is invariant
(`initial_threeInv`) and unfinished (tree `0` still carries the
obligation `(3, 1)`), so the oracle would have to supply a round
there; none exists. -/
theorem chainTriple_oracle_false {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    {tab₁ tab₂ tab₃ : DataTable}
    (hdata₁ : ∀ q m, (chainTree 0).atPath q = some m → m.label ≠ 0 →
      ∃ F : FocusData, tab₁ q = some F ∧ F.Legal ∧ F.pos.1 = m ∧
        (F.label : Ordinal) = m.label)
    (hdata₂ : ∀ q m, (chainTree 1).atPath q = some m → m.label ≠ 0 →
      ∃ F : FocusData, tab₂ q = some F ∧ F.Legal ∧ F.pos.1 = m ∧
        (F.label : Ordinal) = m.label)
    (hdata₃ : ∀ q m, (chainTree 2).atPath q = some m → m.label ≠ 0 →
      ∃ F : FocusData, tab₃ q = some F ∧ F.Legal ∧ F.pos.1 = m ∧
        (F.label : Ordinal) = m.label) :
    ¬ ∀ (T : SigmaGenTable) (G : ThreeIterState), G.ThreeInv → ¬ G.Complete →
      ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.BalancedRound T T' G G' ∧ G'.ThreeInv := by
  intro horacle
  have hG₀ : (ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2) fund
      hfund (chainTree_memW fund 0) (chainTree_memW fund 1) (chainTree_memW fund 2)
      tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).ThreeInv :=
    ThreeIterState.initial_threeInv (chainTree 0) (chainTree 1) (chainTree 2) fund
      hfund (chainTree_memW fund 0) (chainTree_memW fund 1) (chainTree_memW fund 2)
      tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃
  have hnc : ¬ (ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2) fund
      hfund (chainTree_memW fund 0) (chainTree_memW fund 1) (chainTree_memW fund 2)
      tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).Complete := by
    intro hcomp
    have hunf : PlayState.Unfinished
        (((ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2)
          fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
          (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).trees 0).play) := by
      refine ⟨(3, 1), ?_, by decide⟩
      show (3, (1 : ℕ)) ∈ ({(3, 1)} : Multiset (Ordinal.{0} × ℕ))
      exact Multiset.mem_singleton_self _
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  obtain ⟨T', G', hround, -⟩ :=
    horacle ⟨fun _ => (false, 0), fun _ => none⟩ _ hG₀ hnc
  exact no_balancedRound_of_initial_chainTriple hfund hdata₁ hdata₂ hdata₃
    ⟨fun _ => (false, 0), fun _ => none⟩ ⟨T', G', hround⟩

end ThreeTreeOracle

section SchedTriple

/- Brick 7 part 6 step 8: the scheduled-tree variant triple. The chain
triple cannot serve as the iteration's ambient trees (the balanced-round
oracle is false there, `chainTriple_oracle_false`: no room), so the
triple is replaced by three scheduled-tree variants — the design ruling
of 2026-12-07 06:31 (main Muse, Lewis: "you decide which could work").
The variants share the schedule shape `schedTree k (0 :: replicate (k+2) 0)`:
exact coverage holds by length, the level-two successor count is `k + 2`
(hence `WLT` order `2 < 3 < 4` at the level-two successor count), and
every variant has block type `1` (a single top-level group), hence the
three are pairwise good by `goodPair_of_blk_eq`. The reading, the equal
initial Φ's, and room at the initial designated node all transfer from
the chain triple. What does NOT transfer naively is the oracle: the
σ-generation table's data and the tree's own table datum must agree on
the label cards, so a σ whose first answers carry positive bounds
breaks the first step (`no_stepFocusTableAt_of_schedTab_initial`), and
the ∀-σ oracle is false at the scheduled initial state
(`schedTriple_oracle_false`). The discharge therefore needs
bound-respecting σ (answers' bounds fitting the schedule's table
bounds) and the label-sharing construction, with σ-matched tree tabs —
a design decision, see `PROGRESS.md`. -/

/-- A `W₂` node with fewer level-one groups is `WLT`-smaller: clause 3
of Schipperus's order compares successor counts first. -/
theorem wlt_levelTwo_of_length_lt {g₁ g₂ : List (List ℕ)}
    (h : g₁.length < g₂.length) :
    WLT (levelTwo g₁ : WTree.{0}) (levelTwo g₂ : WTree.{0}) := by
  show WLT (WTree.node (((1 : ℕ) : Ordinal.{0}) + 1) none (g₁.map levelOne))
    (WTree.node (((1 : ℕ) : Ordinal.{0}) + 1) none (g₂.map levelOne))
  rw [wlt_succ_iff]
  left
  simp only [List.length_map]
  exact h

/-- A `W₃` node with one group compares by its single `W₂` child. -/
theorem wlt_levelThree_singleton {g₁ g₂ : List (List ℕ)}
    (h : WLT (levelTwo g₁ : WTree.{0}) (levelTwo g₂ : WTree.{0})) :
    WLT (levelThree [g₁] : WTree.{0}) (levelThree [g₂] : WTree.{0}) := by
  show WLT (WTree.node (((2 : ℕ) : Ordinal.{0}) + 1) none [levelTwo g₁])
    (WTree.node (((2 : ℕ) : Ordinal.{0}) + 1) none [levelTwo g₂])
  rw [wlt_succ_iff]
  right
  exact ⟨rfl, ListLex.head h⟩

/-- Every scheduled tree has block type `1`: its root has the single
top-level group as its only child. -/
theorem schedTree_blk (B : ℕ) (ss : List ℕ) : Blk (schedTree B ss) = 1 := by
  show (levelThree [schedLeafLists (roomCounts B ss)]).children.length = 1
  simp

/-- Two scheduled trees compare by their first scheduled counts: the
one with the smaller level-two successor count is `WLT`-smaller. -/
theorem schedTree_wlt {B₁ s₁ B₂ s₂ : ℕ} {ss₁' ss₂' : List ℕ}
    (hlen₁ : ss₁'.length = B₁ + s₁ + 2) (hlen₂ : ss₂'.length = B₂ + s₂ + 2)
    (h : B₁ + s₁ + 2 < B₂ + s₂ + 2) :
    WLT (schedTree B₁ (s₁ :: ss₁')) (schedTree B₂ (s₂ :: ss₂')) := by
  show WLT (levelThree [schedLeafLists (roomCounts B₁ (s₁ :: ss₁'))] : WTree.{0})
    (levelThree [schedLeafLists (roomCounts B₂ (s₂ :: ss₂'))] : WTree.{0})
  apply wlt_levelThree_singleton
  apply wlt_levelTwo_of_length_lt
  rw [schedTree_leafLists_length hlen₁, schedTree_leafLists_length hlen₂]
  exact h

/-- Any two scheduled trees form a good pair, by equal block type. -/
theorem schedTree_goodPair (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (B₁ : ℕ) (ss₁ : List ℕ) (B₂ : ℕ) (ss₂ : List ℕ) :
    GoodPair fund (schedTree B₁ ss₁) (schedTree B₂ ss₂) :=
  goodPair_of_blk_eq (by rw [schedTree_blk, schedTree_blk])

/-- The scheduled-tree variant of rank `k`: base bound `k`, first table
bound `0`, all tail table bounds `0`. The level-two successor count is
`k + 2`, so the variants `k = 0, 1, 2` are `WLT`-ordered with distinct
first counts `2, 3, 4` and equal block type `1`. -/
abbrev schedTreeVar (k : ℕ) : WTree.{0} :=
  schedTree k (0 :: List.replicate (k + 2) 0)

/-- The variant's tail has the exact-coverage length. -/
theorem schedTreeVar_len (k : ℕ) :
    (List.replicate (k + 2) 0).length = k + 0 + 2 := by
  simp

/-- A scheduled-tree variant is a genuine `W₃` tree. -/
theorem schedTreeVar_memW (fund : Ordinal.{0} → ℕ → Ordinal.{0}) (k : ℕ) :
    MemW fund 3 (schedTreeVar k) :=
  schedTree_memW (schedTreeVar_len k)

/-- A scheduled-tree variant has block type `1`. -/
theorem schedTreeVar_blk (k : ℕ) : Blk (schedTreeVar k) = 1 :=
  schedTree_blk k _

/-- Scheduled-tree variants are `WLT`-ordered by rank. -/
theorem schedTreeVar_wlt {a b : ℕ} (h : a < b) :
    WLT (schedTreeVar a) (schedTreeVar b) :=
  schedTree_wlt (schedTreeVar_len a) (schedTreeVar_len b) (by omega)

/-- Any two scheduled-tree variants form a good pair. -/
theorem schedTreeVar_goodPair (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    {a b : ℕ} : GoodPair fund (schedTreeVar a) (schedTreeVar b) :=
  goodPair_of_blk_eq (by rw [schedTreeVar_blk, schedTreeVar_blk])

/-- The scheduled-variant triple discharges the tree content of the
extraction, as the chain triple did: `WLT`-ordered with equal `Blk`,
hence pairwise good. -/
theorem threeTreeReading_schedTriple {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {G : ThreeIterState} {σ : ArchitectStrategy}
    (hfund : ∀ i, (G.trees i).fund = fund)
    (hcomplete : G.Complete) (hinv : G.ThreeInv)
    (hfol : ∀ k, GamePlay.Follows σ (G.plays k))
    (htree0 : (G.trees 0).region.tree = schedTreeVar 0)
    (htree1 : (G.trees 1).region.tree = schedTreeVar 1)
    (htree2 : (G.trees 2).region.tree = schedTreeVar 2) :
    ThreeTreeReading fund G σ (G.treeW3 fund hfund 0) (G.treeW3 fund hfund 1)
      (G.treeW3 fund hfund 2) := by
  apply threeTreeReading_of_complete hfund hcomplete hinv hfol
  · rw [htree0, htree1]
    exact schedTreeVar_wlt (by omega)
  · rw [htree1, htree2]
    exact schedTreeVar_wlt (by omega)
  · rw [htree0, htree1]
    exact schedTreeVar_goodPair fund
  · rw [htree0, htree2]
    exact schedTreeVar_goodPair fund
  · rw [htree1, htree2]
    exact schedTreeVar_goodPair fund

/-- The three variants start with equal Φ — the simultaneous-completion
starting point, as for the chain triple: every variant has one root
child, so each initial Φ is the single obligation `(3, 1)`. -/
theorem schedTriple_initial_phi {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    {tab₁ tab₂ tab₃ : DataTable}
    (hdata₁ : ∀ q n, (schedTreeVar 0).atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₁ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₂ : ∀ q n, (schedTreeVar 1).atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₂ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₃ : ∀ q n, (schedTreeVar 2).atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₃ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (i j : Fin 3) :
    ((ThreeIterState.initial (schedTreeVar 0) (schedTreeVar 1) (schedTreeVar 2) fund hfund
      (schedTreeVar_memW fund 0) (schedTreeVar_memW fund 1) (schedTreeVar_memW fund 2)
      tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).trees i).play.phi =
    ((ThreeIterState.initial (schedTreeVar 0) (schedTreeVar 1) (schedTreeVar 2) fund hfund
      (schedTreeVar_memW fund 0) (schedTreeVar_memW fund 1) (schedTreeVar_memW fund 2)
      tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).trees j).play.phi := by
  rw [ThreeIterState.initial_phi, ThreeIterState.initial_phi]
  rcases fin_three_eq i with rfl | rfl | rfl <;>
    rcases fin_three_eq j with rfl | rfl | rfl <;> rfl

/-- Room at the initial state over a scheduled tree: the designated
node is the level-two node `[0]` with `B + s₀ + 2` children, the bound
is `0`, and the scheduled table's datum there has `boundA + boundB =
s₀`, so `0 + s₀ + 0 + 1 < B + s₀ + 2`. -/
theorem schedTree_initial_roomAtDesignated
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {B : ℕ} {s₀ : ℕ} {ss' : List ℕ} (hlen : ss'.length = B + s₀ + 2) :
    (IterState.initial (schedTree B (s₀ :: ss')) fund hfund (schedTree_memW hlen)
      (schedTab B (s₀ :: ss'))
      (fun q nq hat h0 => schedTab_spec hlen hfund hat h0)).RoomAtDesignated := by
  set G := IterState.initial (schedTree B (s₀ :: ss')) fund hfund (schedTree_memW hlen)
      (schedTab B (s₀ :: ss'))
      (fun q nq hat h0 => schedTab_spec hlen hfund hat h0) with hGdef
  intro p F hp hqpos hqdes htab hF nq hat hnq0
  have hcreated : G.build.created = {[]} := rfl
  rw [hcreated, Finset.mem_singleton] at hp
  subst hp
  have hns : G.build.nextSlot [] = 0 := by
    show Nat.find (exists_missing_slot G.build []) = 0
    rw [Nat.find_eq_iff]
    constructor
    · show [0] ∉ ({[]} : Finset (List ℕ))
      decide
    · intro m hm
      omega
  have hq : ([] : List ℕ) ++ [G.build.nextSlot []] = [0] := by
    rw [hns, List.nil_append]
  rw [hq] at htab hat
  have htab0 : G.tab [0] =
      some (schedDatum (levelTwo (schedLeafLists (roomCounts B (s₀ :: ss')))) 2
        ⟨by decide, by decide⟩ s₀) :=
    schedTab_zero (B := B) (ss := s₀ :: ss') (by simp)
  rw [htab0] at htab
  have hF₂ : F = schedDatum (levelTwo (schedLeafLists (roomCounts B (s₀ :: ss')))) 2
      ⟨by decide, by decide⟩ s₀ := (Option.some.inj htab).symm
  have hat0 : G.region.tree.atPath [0] =
      some (levelTwo (schedLeafLists (roomCounts B (s₀ :: ss')))) :=
    schedTree_atPath_zero B (s₀ :: ss')
  rw [hat0] at hat
  have hnode : nq = levelTwo (schedLeafLists (roomCounts B (s₀ :: ss'))) :=
    (Option.some.inj hat).symm
  have hchild : nq.children.length = B + s₀ + 2 := by
    rw [hnode, children_length_levelTwo]
    exact schedTree_leafLists_length hlen
  have hbound : G.strong.bound = 0 := rfl
  rw [hbound, hchild, hF₂, schedDatum_boundA, schedDatum_boundB]
  omega

/-- Room at the initial state over a scheduled-tree variant (the
`[0]` datum has `boundA + boundB = 0` there, since the first table
bound is `0`). -/
theorem schedTreeVar_initial_roomAtDesignated
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund) (k : ℕ) :
    (IterState.initial (schedTreeVar k) fund hfund (schedTreeVar_memW fund k)
      (schedTab k (0 :: List.replicate (k + 2) 0))
      (fun q nq hat h0 => schedTab_spec (schedTreeVar_len k) hfund hat h0)).RoomAtDesignated :=
  schedTree_initial_roomAtDesignated hfund (schedTreeVar_len k)

/-- Room along a scheduled three-tree iteration: if every tree sits on
its own variant schedule (its `SchedInv` at its own index), then every
tree has room at its designated node — the single-tree scheduled-room
lemma, applied per tree. This is the "bound grows with the iteration"
reading of (R-σ) (a)'s room requirement: `SchedInv` carries the bound
below the schedule ceiling at the current index, and
`roomCounts_room_focusData` turns that into room at the designated
node. -/
theorem schedTriple_roomAtDesignated {G : ThreeIterState}
    {j : Fin 3 → ℕ}
    (hsched : ∀ i, (G.trees i).SchedInv (i.val)
      (0 :: List.replicate (i.val + 2) 0) (j i))
    (hj : ∀ i, j i < (0 :: List.replicate (i.val + 2) 0).length)
    (i : Fin 3) :
    (G.trees i).RoomAtDesignated :=
  IterState.schedInv_roomAtDesignated (hj i) (hsched i)

/-- The initial three-tree state over the scheduled-variant triple,
with the scheduled table on every tree. -/
noncomputable abbrev schedTripleInitial (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund) : ThreeIterState :=
  ThreeIterState.initial (schedTreeVar 0) (schedTreeVar 1) (schedTreeVar 2) fund hfund
    (schedTreeVar_memW fund 0) (schedTreeVar_memW fund 1) (schedTreeVar_memW fund 2)
    (schedTab 0 (0 :: List.replicate (0 + 2) 0))
    (schedTab 1 (0 :: List.replicate (1 + 2) 0))
    (schedTab 2 (0 :: List.replicate (2 + 2) 0))
    (fun q nq hat h0 => schedTab_spec (schedTreeVar_len 0) hfund hat h0)
    (fun q nq hat h0 => schedTab_spec (schedTreeVar_len 1) hfund hat h0)
    (fun q nq hat h0 => schedTab_spec (schedTreeVar_len 2) hfund hat h0)

/-- The scheduled initial state satisfies the three-tree invariants. -/
theorem schedTripleInitial_threeInv {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    (schedTripleInitial fund hfund).ThreeInv :=
  ThreeIterState.initial_threeInv (schedTreeVar 0) (schedTreeVar 1) (schedTreeVar 2)
    fund hfund
    (schedTreeVar_memW fund 0) (schedTreeVar_memW fund 1) (schedTreeVar_memW fund 2)
    (schedTab 0 (0 :: List.replicate (0 + 2) 0))
    (schedTab 1 (0 :: List.replicate (1 + 2) 0))
    (schedTab 2 (0 :: List.replicate (2 + 2) 0))
    (fun q nq hat h0 => schedTab_spec (schedTreeVar_len 0) hfund hat h0)
    (fun q nq hat h0 => schedTab_spec (schedTreeVar_len 1) hfund hat h0)
    (fun q nq hat h0 => schedTab_spec (schedTreeVar_len 2) hfund hat h0)

/-- Every pair play of the scheduled initial state is empty. -/
theorem schedTripleInitial_plays_empty {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (k : Fin 3) :
    (schedTripleInitial fund hfund).plays k = [] :=
  ThreeIterState.initial_plays_empty (schedTreeVar 0) (schedTreeVar 1) (schedTreeVar 2)
    fund hfund
    (schedTreeVar_memW fund 0) (schedTreeVar_memW fund 1) (schedTreeVar_memW fund 2)
    (schedTab 0 (0 :: List.replicate (0 + 2) 0))
    (schedTab 1 (0 :: List.replicate (1 + 2) 0))
    (schedTab 2 (0 :: List.replicate (2 + 2) 0))
    (fun q nq hat h0 => schedTab_spec (schedTreeVar_len 0) hfund hat h0)
    (fun q nq hat h0 => schedTab_spec (schedTreeVar_len 1) hfund hat h0)
    (fun q nq hat h0 => schedTab_spec (schedTreeVar_len 2) hfund hat h0) k

/-- The scheduled initial state is unfinished: tree `0` still carries
the obligation `(3, 1)`. -/
theorem schedTripleInitial_unfinished {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ¬ (schedTripleInitial fund hfund).Complete := by
  intro hcomp
  have hunf : PlayState.Unfinished
      (((schedTripleInitial fund hfund).trees 0).play) := by
    refine ⟨(3, 1), ?_, by decide⟩
    show (3, (1 : ℕ)) ∈ ({(3, 1)} : Multiset (Ordinal.{0} × ℕ))
    exact Multiset.mem_singleton_self _
  exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf

/-- Every tree of the scheduled initial state has only the root
created. -/
theorem schedTripleInitial_trees_created {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((schedTripleInitial fund hfund).trees t).build.created = {[]} := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> rfl

/-- Every tree of the scheduled initial state has next slot `0` at the
root. -/
theorem schedTripleInitial_trees_nextSlot {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((schedTripleInitial fund hfund).trees t).build.nextSlot [] = 0 := by
  rcases fin_three_eq t with rfl | rfl | rfl <;>
    · show Nat.find (exists_missing_slot
        ((schedTripleInitial fund hfund).trees _).build []) = 0
      rw [Nat.find_eq_iff]
      constructor
      · show [0] ∉ ({[]} : Finset (List ℕ))
        decide
      · intro m hm
        omega

/-- The table datum at `[0]` of any tree of the scheduled initial
state is the scheduled datum with `d₁ = 0`. -/
theorem schedTripleInitial_trees_tab_zero {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((schedTripleInitial fund hfund).trees t).tab [0] =
      some (schedDatum (levelTwo (schedLeafLists
        (roomCounts t.val (0 :: List.replicate (t.val + 2) 0)))) 2
        ⟨by decide, by decide⟩ 0) := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact schedTab_zero (B := 0) (ss := 0 :: List.replicate (0 + 2) 0) (by simp)
  · exact schedTab_zero (B := 1) (ss := 0 :: List.replicate (1 + 2) 0) (by simp)
  · exact schedTab_zero (B := 2) (ss := 0 :: List.replicate (2 + 2) 0) (by simp)

/-- The node at `[0]` of any tree of the scheduled initial state is
its level-two node. -/
theorem schedTripleInitial_trees_atPath_zero {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((schedTripleInitial fund hfund).trees t).region.tree.atPath [0] =
      some (levelTwo (schedLeafLists
        (roomCounts t.val (0 :: List.replicate (t.val + 2) 0)))) := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> exact schedTree_atPath_zero _ _

/-- No table focus step exists at the scheduled initial state when
σ's first answers carry positive bounds: the generated data would
need `cardA = boundA + 1 > 1`, but the tree's own table datum at the
designated node is the scheduled datum with `boundA = 0`, hence
`cardA = 1` — and the two labels must agree, since a step records its
label in the strong play's nodes. The obstruction is the label cards,
not room (room holds: `schedTreeVar_initial_roomAtDesignated`) and not
the moves: the step only ever reads the datum's label, so the
σ-generated moves can differ from the table's — what must agree are
the bounds. -/
theorem no_stepFocusTableAt_of_schedTab_initial
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    (t : Fin 3) {T : SigmaGenTable}
    (hσ : (T.σ []).1 = true ∧ (T.σ []).2 ≠ 0) :
    ¬ ∃ G', ThreeIterState.StepFocusTableAt T (schedTripleInitial fund hfund) G' t := by
  rintro ⟨G', p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩
  obtain ⟨p₂, F₂, Tp₂, nq₂, Xi₂, Xj₂, hp₂, hqpos₂, hqdes₂, htab₂, hF₂, hat₂, hnq0₂,
    hFpos₂, hTpD₂, hTpL₂, hTpE₂, hrecI₂, hrecJ₂, heq⟩ := hstep
  -- The step's designated position is `[0]`.
  have hcreated := schedTripleInitial_trees_created hfund t
  rw [hcreated, Finset.mem_singleton] at hp₂
  subst hp₂
  have hns := schedTripleInitial_trees_nextSlot hfund t
  have hq : ([] : List ℕ) ++
      [((schedTripleInitial fund hfund).trees t).build.nextSlot []] = [0] := by
    rw [hns, List.nil_append]
  rw [hq] at htab₂
  -- The tree's table datum there is the scheduled datum with `d₁ = 0`.
  rw [schedTripleInitial_trees_tab_zero hfund t] at htab₂
  have hF₂eq : F₂ = schedDatum (levelTwo (schedLeafLists
      (roomCounts t.val (0 :: List.replicate (t.val + 2) 0)))) 2
      ⟨by decide, by decide⟩ 0 := (Option.some.inj htab₂).symm
  have hF₂bA : F₂.boundA = 0 := by rw [hF₂eq, schedDatum_boundA]
  -- The generated data's first bound is σ's first answer, nonzero.
  have hplays0 : (schedTripleInitial fund hfund).plays (treeGamePair t 0) = [] :=
    schedTripleInitial_plays_empty hfund _
  cases htabq : T.tab q with
  | none => simp [SigmaGenTable.genData, htabq] at hgen
  | some F₀ =>
    have hFeq : F = sigmaGenData T.σ (schedTripleInitial fund hfund) t F₀ := by
      rw [SigmaGenTable.genData_of_tab htabq] at hgen
      exact (Option.some.inj hgen).symm
    have hm1 : F.moves₁ = (T.σ []).1 := by
      rw [hFeq, sigmaGenData_moves₁, hplays0]
    have hd1 : F.d₁ = (T.σ []).2 := by
      rw [hFeq, sigmaGenData_d₁, hplays0]
    have hFbA : F.boundA = (T.σ []).2 := by
      show (if F.moves₁ then F.d₁ else if F.gSucc₁ then 1 else 0) = (T.σ []).2
      rw [hm1, hσ.1]
      exact hd1
    have hFbAne : F.boundA ≠ 0 := by rw [hFbA]; exact hσ.2
    -- The two labels agree: a step records its label in the nodes.
    have hnodes := congrArg (fun S : IterState => S.strong.play.nodes) heq
    have hnodes' : ((schedTripleInitial fund hfund).trees t).strong.play.nodes ++
        [(Tp.data.pos.1, Tp.label)] =
        ((schedTripleInitial fund hfund).trees t).strong.play.nodes ++
          [(Tp₂.data.pos.1, Tp₂.label)] := hnodes
    have hpair : (Tp.data.pos.1, Tp.label) = (Tp₂.data.pos.1, Tp₂.label) := by
      have h := (List.append_inj hnodes' rfl).2
      injection h with hpair _
    have hlab : Tp.label = Tp₂.label := (Prod.mk.inj hpair).2
    -- Hence the prescribed cardinalities agree — contradiction.
    have hcard : F.cardA = F₂.cardA := by
      have h1 : Tp.label.Δi.card = F.cardA := by
        have h1' := hT.1
        rwa [hdata] at h1'
      have h2 : Tp₂.label.Δi.card = F₂.cardA := by
        have h2' := hTpL₂.1
        rwa [hTpD₂] at h2'
      rw [← h1, hlab, h2]
    have hFcard : F.cardA = F.boundA + 1 := (FocusData.boundA_add_one F).symm
    have hF₂card : F₂.cardA = 1 := by
      rw [← FocusData.boundA_add_one, hF₂bA]
    have hFbA0 : F.boundA = 0 := by omega
    exact hFbAne hFbA0

/-- No leaf step exists at the scheduled initial state either: the
designated node `[0]` is the level-two node, with `k + 2 ≥ 2` children,
not a leaf. -/
theorem no_leafStep_of_schedTab_initial
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    (t : Fin 3) :
    ¬ ∃ G', IterState.LeafStep ((schedTripleInitial fund hfund).trees t) G' := by
  rintro ⟨G', p, n, nq, hp, hqpos, hqdes, hat, hnq, rfl⟩
  have hcreated := schedTripleInitial_trees_created hfund t
  rw [hcreated, Finset.mem_singleton] at hp
  subst hp
  have hns := schedTripleInitial_trees_nextSlot hfund t
  rw [hns, List.nil_append] at hat
  have hat0 := schedTripleInitial_trees_atPath_zero hfund t
  rw [hat0] at hat
  have hnode : nq = levelTwo (schedLeafLists
      (roomCounts t.val (0 :: List.replicate (t.val + 2) 0))) :=
    (Option.some.inj hat).symm
  have hc0 : nq.children.length = 0 := by simp [hnq]
  have hc1 : nq.children.length = t.val + 2 := by
    rw [hnode, children_length_levelTwo]
    exact schedTree_leafLists_length (schedTreeVar_len t.val)
  rw [hc0] at hc1
  omega

/-- No balanced round exists from the scheduled initial state for a
table whose σ answers its first play with a positive bound: the
round's first step would have to be a focus step (blocked above) or a
leaf step (blocked: the designated node is not a leaf). -/
theorem no_balancedRound_of_schedTab_initial
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hσ : (T.σ []).1 = true ∧ (T.σ []).2 ≠ 0) :
    ¬ ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.BalancedRound T T' (schedTripleInitial fund hfund) G' := by
  rintro ⟨T', G', t₁, t₂, t₃, T₁, T₂, G₁, G₂, -, -, -, hstep₁, -, -⟩
  rcases hstep₁ with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hstep, rfl⟩
  · exact no_stepFocusTableAt_of_schedTab_initial hfund t₁ hσ ⟨G₁, hfocus⟩
  · exact no_leafStep_of_schedTab_initial hfund t₁ ⟨_, hstep⟩

/-- The balanced-round oracle is FALSE at the scheduled initial state
— so `exists_balancedChain_to_complete` cannot be discharged for the
scheduled triple either, at least not in its ∀-σ form: the strategy
answering `(true, 1)` at every play is a counterexample. The
obstruction is no longer room (the scheduled trees have room); it is
the label-card agreement between the σ-generated data and the tree's
own table datum. The oracle discharge needs bound-respecting σ — see
`PROGRESS.md`. -/
theorem schedTriple_oracle_false {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ¬ ∀ (T : SigmaGenTable) (G : ThreeIterState), G.ThreeInv → ¬ G.Complete →
      ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.BalancedRound T T' G G' ∧ G'.ThreeInv := by
  intro horacle
  let T₀ : SigmaGenTable := ⟨fun _ => (true, 1), schedTab 0 (0 :: List.replicate 2 0)⟩
  have hG₀ : (schedTripleInitial fund hfund).ThreeInv :=
    schedTripleInitial_threeInv hfund
  have hnc : ¬ (schedTripleInitial fund hfund).Complete :=
    schedTripleInitial_unfinished hfund
  obtain ⟨T', G', hround, -⟩ := horacle T₀ _ hG₀ hnc
  exact no_balancedRound_of_schedTab_initial (T := T₀) hfund ⟨rfl, by decide⟩
    ⟨T', G', hround⟩

end SchedTriple

section BoundRespecting

/- Brick 7 part 6 step 9: the bound-respecting restatement of the
balanced-round oracle (design ruling (F) of the 2026-12-07 08:xx
marathon round, flagged to Lewis in the morning report, reversible on
his veto). The ∀-σ oracle is FALSE (`schedTriple_oracle_false`), so it
is restated for bound-respecting σ only: a σ that never answers
`(true, d)` with `d > 0` on any play. Three reasons this is the right
restatement: (i) a single-tree step only ever reads a focus datum's
label and focus position (`IterState.step` / `StrongPlay.extend`), so
the σ-generated datum and the tree table datum need only agree on the
bounds, not on the moves; (ii) every scheduled table datum has bounds
`0`, so bound-respecting is exactly the steppable condition, and
`refineSilent` preserves bound-respecting (a leaf refinement only ever
answers `(false, 0)`); (iii) the first round steps the three trees in
increasing order `t = 0, 1, 2`, so the shared bound grows `0 → 1 → 2`
and room `bound + 1 < t + 2` holds at each step. The σ-matched
combined table `schedTripleTab` reads tree `t`'s own scheduled table
at position `t :: q`, so the generated datum's template is the tree's
own datum. -/

/-- A bound-respecting strategy: it never answers a move with a
positive bound. Equivalently, every `(true, d)` answer it gives has
`d = 0`. -/
def ArchitectStrategy.BoundRespecting (σ : ArchitectStrategy) : Prop :=
  ∀ p : GamePlay, (σ p).1 = true → (σ p).2 = 0

/-- Refining a strategy to stay silent at two prefixes preserves
bound-respecting: the refinement only ever answers `(false, 0)` at
the refined prefixes and agrees with σ everywhere else. -/
theorem ArchitectStrategy.boundRespecting_refineSilent {σ : ArchitectStrategy}
    (hσ : σ.BoundRespecting) (p₁ p₂ : GamePlay) :
    (σ.refineSilent p₁ p₂).BoundRespecting := by
  intro p hp
  by_cases h : p = p₁ ∨ p = p₂
  · have h0 : σ.refineSilent p₁ p₂ p = (false, 0) := by
      unfold ArchitectStrategy.refineSilent
      rw [if_pos h]
    rw [h0] at hp
    simp at hp
  · have hne₁ : p ≠ p₁ := fun h₁ => h (Or.inl h₁)
    have hne₂ : p ≠ p₂ := fun h₂ => h (Or.inr h₂)
    rw [ArchitectStrategy.refineSilent_apply_of_ne hne₁ hne₂] at hp ⊢
    exact hσ p hp

/-- The constantly answering `(true, 0)` strategy is bound-respecting. -/
theorem boundRespecting_const_true :
    ArchitectStrategy.BoundRespecting (fun _ : GamePlay => (true, 0)) := by
  intro p _
  rfl

/-- The constantly silent strategy is bound-respecting. -/
theorem boundRespecting_const_false :
    ArchitectStrategy.BoundRespecting (fun _ : GamePlay => (false, 0)) := by
  intro p hp
  simp at hp

/-- A balanced round preserves bound-respecting of the table's σ: the
round's first step either keeps the table (focus step) or refines its
σ to stay silent (leaf step, which preserves bound-respecting), and
the two remaining steps are focus steps that keep the table. -/
theorem ThreeIterState.balancedRound_boundRespecting {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedRound T T' G G')
    (hσ : T.σ.BoundRespecting) : T'.σ.BoundRespecting := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, -, -, -, hstep₁, ⟨hT₂, -⟩, ⟨hT', -⟩⟩ := h
  subst hT₂
  subst hT'
  rcases hstep₁ with ⟨rfl, -⟩ | ⟨p, n, nq, hG, hfresh, hT₁, -, rfl⟩
  · exact hσ
  · rw [hT₁]
    exact ArchitectStrategy.boundRespecting_refineSilent hσ _ _

/-- The designated node of tree `t` of the scheduled triple: the
level-two node at position `[0]`. -/
abbrev schedTripleNode (t : Fin 3) : WTree.{0} :=
  levelTwo (schedLeafLists (roomCounts t.val (0 :: List.replicate (t.val + 2) 0)))

/-- The scheduled table datum at the designated node of tree `t`:
label `2`, first table bound `0`. -/
abbrev schedTripleDatum (t : Fin 3) : FocusData :=
  schedDatum (schedTripleNode t) 2 ⟨by decide, by decide⟩ 0

/-- The σ-matched combined table for the scheduled triple: at position
`t :: q` it reads tree `t`'s own scheduled table at `q`, and `none`
elsewhere. A table step at tree `t` therefore takes its template
datum from tree `t`'s own scheduled table. -/
def schedTripleTab : DataTable
  | t :: q => schedTab t (0 :: List.replicate (t + 2) 0) q
  | _ => none

theorem schedTripleTab_cons (t : ℕ) (q : List ℕ) :
    schedTripleTab (t :: q) = schedTab t (0 :: List.replicate (t + 2) 0) q := rfl

/-- The combined table at a tree's designated position `[t, 0]` is
that tree's scheduled datum there (first table bound `0`). -/
theorem schedTripleTab_zero (t : Fin 3) :
    schedTripleTab [t.val, 0] = some (schedTripleDatum t) := by
  show schedTab t.val (0 :: List.replicate (t.val + 2) 0) [0] = some (schedTripleDatum t)
  rw [schedTab_zero (by simp : 0 < (0 :: List.replicate (t.val + 2) 0).length)]
  rfl

/-- The σ-generation table with the combined table generates, at a
tree's designated position, the σ-generated datum from that tree's own
scheduled datum. -/
theorem SigmaGenTable.genData_schedTripleTab {T : SigmaGenTable}
    (hT : T.tab = schedTripleTab) {G : ThreeIterState} (t : Fin 3) :
    T.genData G t [t.val, 0] =
      some (sigmaGenData T.σ G t (schedTripleDatum t)) := by
  apply SigmaGenTable.genData_of_tab
  rw [hT]
  exact schedTripleTab_zero t

/-- Under a bound-respecting σ, the generated datum's first bound is
`0`: if σ moves there, its answer's `d` is `0` by bound-respecting;
if σ stays silent, the bound is `0` since the template has no
`G`-successor flag. -/
theorem sigmaGenData_boundA_eq_zero_of_boundRespecting {σ : ArchitectStrategy}
    (hσ : σ.BoundRespecting) (G : ThreeIterState) (t : Fin 3) (F₀ : FocusData)
    (hg : F₀.gSucc₁ = false) :
    (sigmaGenData σ G t F₀).boundA = 0 := by
  show (if (sigmaGenData σ G t F₀).moves₁ then (sigmaGenData σ G t F₀).d₁
      else if (sigmaGenData σ G t F₀).gSucc₁ then 1 else 0) = 0
  rw [sigmaGenData_moves₁, sigmaGenData_d₁, sigmaGenData_gSucc₁, hg]
  by_cases hm : (σ (G.plays (treeGamePair t 0))).1 = true
  · rw [if_pos hm]
    exact hσ _ hm
  · rw [if_neg hm]
    rfl

/-- The second game's bound is `0` under a bound-respecting σ, by the
same argument. -/
theorem sigmaGenData_boundB_eq_zero_of_boundRespecting {σ : ArchitectStrategy}
    (hσ : σ.BoundRespecting) (G : ThreeIterState) (t : Fin 3) (F₀ : FocusData)
    (hg : F₀.gSucc₂ = false) :
    (sigmaGenData σ G t F₀).boundB = 0 := by
  show (if (sigmaGenData σ G t F₀).moves₂ then (sigmaGenData σ G t F₀).d₂
      else if (sigmaGenData σ G t F₀).gSucc₂ then 1 else 0) = 0
  rw [sigmaGenData_moves₂, sigmaGenData_d₂, sigmaGenData_gSucc₂, hg]
  by_cases hm : (σ (G.plays (treeGamePair t 1))).1 = true
  · rw [if_pos hm]
    exact hσ _ hm
  · rw [if_neg hm]
    rfl

/-- In a build state whose only created position is the root, with next
slot `0` at the root and positive quota there, the position `[0]` is
designated: it is the only pending position. -/
theorem BuildState.isDesignated_zero_of_initial {B : BuildState}
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hquota : 0 < B.quota []) :
    B.IsDesignated [0] := by
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[], by rw [hcreated]; exact Finset.mem_singleton_self [],
      hquota, by rw [hns, List.nil_append]⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, -, hrq⟩ := hr
    rw [hcreated, Finset.mem_singleton] at hp
    subst hp
    rw [hns, List.nil_append] at hrq
    exact Or.inl hrq.symm

/-- A focus step of the three-tree iteration leaves the build state of
every non-stepping tree untouched (synchronisation only appends rounds
to the plays). -/
theorem ThreeIterState.stepFocus_build_of_ne {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound} {i : Fin 3} (hi : i ≠ t) :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).build = (G.trees i).build := by
  simp only [ThreeIterState.stepFocus, ThreeIterState.stepFocusTrees, hi, if_false,
    IterState.syncTwoRounds]

/-- A focus step of the three-tree iteration leaves the table of every
non-stepping tree untouched. -/
theorem ThreeIterState.stepFocus_tab_of_ne {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound} {i : Fin 3} (hi : i ≠ t) :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).tab = (G.trees i).tab := by
  simp only [ThreeIterState.stepFocus, ThreeIterState.stepFocusTrees, hi, if_false,
    IterState.syncTwoRounds]

/-- Every tree of the scheduled initial state has quota `1` at the
root (the root has one child). -/
theorem schedTripleInitial_trees_quota {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((schedTripleInitial fund hfund).trees t).build.quota [] = 1 := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> rfl

/-- Every tree of the scheduled initial state has bound `0`. -/
theorem schedTripleInitial_trees_bound {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((schedTripleInitial fund hfund).trees t).strong.bound = 0 := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> rfl

/-- Every tree of the scheduled initial state carries the shared
fundamental sequence. -/
theorem schedTripleInitial_trees_fund {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((schedTripleInitial fund hfund).trees t).fund = fund := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> rfl

/-- A table focus step at a scheduled tree's designated node, for any
bound-respecting σ, from any invariant state whose tree `t` still
sits at its scheduled initial position with room: the σ-generated
datum has bounds `0, 0` (bound-respecting against the scheduled
datum's `gSucc` flags), so the successor realisation applies; the
realising step is then re-pointed at the tree's own table datum —
legal and exact, since the two data agree on the bounds — and the two
single-tree steps coincide, because `IterState.step` only reads a
datum's label and focus position. The step's common maximum is the
terminal index `t + 1` of the designated node. -/
theorem stepFocusTableAt_of_schedTreeVar
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = schedTripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[]})
    (hns : (G.trees t).build.nextSlot [] = 0)
    (hquota : 0 < (G.trees t).build.quota [])
    (hdes : (G.trees t).build.IsDesignated [0])
    (htab : (G.trees t).tab [0] = some (schedTripleDatum t))
    (hat : (G.trees t).region.tree.atPath [0] = some (schedTripleNode t))
    (hroom : (G.trees t).strong.bound + 1 < t.val + 2)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = t.val + 1 ∧
      ThreeIterState.StepFocusTableAt T G
        (G.stepFocus t [] (sigmaGenData T.σ G t (schedTripleDatum t)) Tp
          (schedTripleNode t) Xi Xj hG hT) t := by
  have hF₂bA : (schedTripleDatum t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (schedTripleDatum t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (schedTripleDatum t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (schedTripleDatum t).pos.1 = schedTripleNode t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (schedTripleNode t).label = 2 := label_levelTwo _
  have hnq0 : (schedTripleNode t).label ≠ 0 := by
    rw [hnqlab]
    exact two_ne_zero
  have hchild : (schedTripleNode t).children.length = t.val + 2 := by
    show (levelTwo (schedLeafLists (roomCounts t.val
      (0 :: List.replicate (t.val + 2) 0)))).children.length = t.val + 2
    rw [children_length_levelTwo]
    exact schedTree_leafLists_length (schedTreeVar_len t.val)
  set F := sigmaGenData T.σ G t (schedTripleDatum t) with hFdef
  have hgen : T.genData G t [t.val, 0] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_of_tab (by rw [hTtab]; exact schedTripleTab_zero t)
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = schedTripleNode t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (schedTripleDatum t).label :=
    sigmaGenData_label _ _ _ _
  have h21 : (schedTripleNode t).label = (1 : Ordinal.{0}) + 1 := by
    rw [hnqlab]
    norm_cast
  have hmemW : MemW fund ((1 : Ordinal.{0}) + 1) (schedTripleNode t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h21, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (schedTripleNode t).children.length := by
    rw [hFbA, hFbB, hchild]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := schedTripleDatum t } with hTp₂def
  have hTp₂data : Tp₂.data = schedTripleDatum t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (schedTripleDatum t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (schedTripleDatum t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (schedTripleDatum t).Fi = ∅ := rfl
  have hF₂Fj : (schedTripleDatum t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (schedTripleNode t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h21).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (schedTripleNode t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h21).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [] F Tp (schedTripleNode t) Xi Xj =
      (G.trees t).step [] (schedTripleDatum t) Tp₂ (schedTripleNode t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  have hTpMax' : Tp.label.commonMax = t.val + 1 := by
    rw [hTpMax, hchild]
    omega
  refine ⟨Tp, hT, Xi, Xj, hTpMax', ?_⟩
  refine ⟨[], [t.val, 0], F, Tp, schedTripleNode t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[], schedTripleDatum t, Tp₂, schedTripleNode t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    exact Finset.mem_singleton_self []
  · exact hquota
  · rw [hns, List.nil_append]
    exact hdes
  · rw [hns, List.nil_append]
    exact htab
  · exact hF₂legal
  · rw [hns, List.nil_append]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- The first focus step at the scheduled initial state, for any
bound-respecting σ with the σ-matched table: the general step lemma
at the initial state, whose trees still sit at their scheduled
initial positions with bound `0`. -/
theorem stepFocusTableAt_of_boundRespecting_initial
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = schedTripleTab)
    (hσ : T.σ.BoundRespecting) (t : Fin 3) :
    ∃ G', ThreeIterState.StepFocusTableAt T (schedTripleInitial fund hfund) G' t := by
  obtain ⟨Tp, hT, Xi, Xj, -, hstep⟩ :=
    stepFocusTableAt_of_schedTreeVar hfund hTtab hσ
      (schedTripleInitial_threeInv hfund) t
      (schedTripleInitial_trees_created hfund t)
      (schedTripleInitial_trees_nextSlot hfund t)
      (by have hq := schedTripleInitial_trees_quota hfund t; omega)
      (BuildState.isDesignated_zero_of_initial
        (schedTripleInitial_trees_created hfund t)
        (schedTripleInitial_trees_nextSlot hfund t)
        (by have hq := schedTripleInitial_trees_quota hfund t; omega))
      (schedTripleInitial_trees_tab_zero hfund t)
      (schedTripleInitial_trees_atPath_zero hfund t)
      (by have hb := schedTripleInitial_trees_bound hfund t; omega)
      (schedTripleInitial_trees_fund hfund t)
  exact ⟨_, hstep⟩

/-- A leaf step of the three-tree iteration leaves the build state of
every non-stepping tree untouched (synchronisation only appends rounds
to the plays). -/
theorem ThreeIterState.stepLeaf_build_of_ne {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n} {i : Fin 3} (hi : i ≠ t) :
    ((G.stepLeaf t p n nq hG hfresh).trees i).build = (G.trees i).build := by
  simp only [ThreeIterState.stepLeaf, ThreeIterState.stepLeafTrees, hi, if_false,
    IterState.syncTwoRounds]

/-- A focus step of the three-tree iteration leaves the build state of
the stepping tree equal to the single-tree step's build (the
synchronisation only appends rounds to the plays). -/
theorem ThreeIterState.stepFocus_build_of_eq {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound} :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees t).build =
      ((G.trees t).step p F Tp nq Xi Xj).build := by
  simp only [ThreeIterState.stepFocus, ThreeIterState.stepFocusTrees,
    IterState.syncTwoRounds, if_true]

/-- A focus step of the three-tree iteration leaves the ledger of the
stepping tree equal to the single-tree step's ledger (the
synchronisation keeps the entries). -/
theorem ThreeIterState.stepFocus_play_entries_of_eq {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound} :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees t).play.entries =
      ((G.trees t).step p F Tp nq Xi Xj).play.entries := by
  simp only [ThreeIterState.stepFocus, ThreeIterState.stepFocusTrees,
    IterState.syncTwoRounds, if_true]

/-- A focus step of the three-tree iteration leaves the ledger of every
non-stepping tree untouched. -/
theorem ThreeIterState.stepFocus_play_entries_of_ne {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound} {i : Fin 3} (hi : i ≠ t) :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).play.entries =
      (G.trees i).play.entries := by
  simp only [ThreeIterState.stepFocus, ThreeIterState.stepFocusTrees, hi, if_false,
    IterState.syncTwoRounds]

/-- The build component of a single-tree focus step: the designated
position joins the created set with the new node's successor count as
its quota. -/
theorem IterState.step_build (G : IterState) (p : List ℕ) (F : FocusData)
    (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ) :
    (G.step p F Tp nq Xi Xj).build =
      G.build.create p (p ++ [G.build.nextSlot p]) nq.children.length := rfl

/-- After creating the first successor `[0]` of the root (with quota
`2`, the two level-one children of variant `0`'s level-two node), the
next designated position is `[0, 0]`: the root's quota is spent, so
the only pending parent is `[0]`, whose next slot is `0`. -/
theorem BuildState.isDesignated_zero_zero_of_initial {B : BuildState}
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 1) :
    (B.create [] [0] 2).IsDesignated [0, 0] := by
  have hcr : (B.create [] [0] 2).created = {[], [0]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hq0 : (B.create [] [0] 2).quota [] = 0 := by
    have h := BuildState.create_quota_parent (B := B) (p := []) (q := [0]) (qq := 2)
      (by simp)
    rw [hq] at h
    exact h
  have hq1 : (B.create [] [0] 2).quota [0] = 2 := BuildState.create_quota_new
  have hns0 : (B.create [] [0] 2).nextSlot [0] = 0 := by
    show Nat.find (exists_missing_slot (B.create [] [0] 2) [0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [BuildState.create_mem_created, hcreated, Finset.mem_singleton]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0], by rw [hcr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self [0]), by rw [hq1]; decide, by rw [hns0]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    rw [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [hq0] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns0]; rfl)

/-- The node at `[0, 0]` of variant `0` is its first level-one node,
carrying the four fresh leaf values `0, 1, 2, 3`. -/
theorem schedTreeVar_zero_atPath_pair :
    (schedTreeVar 0).atPath [0, 0] = some (levelOne [0, 1, 2, 3]) := by
  rw [schedTree_atPath_pair 0 _ (by decide)]
  rfl

/-- A table step on a tree other than `0` carries tree `0`'s
stuckness forward: the shared bound only grows, tree `0`'s build and
ambient tree are untouched, so the designated `[0, 0]` and its
level-one node survive. -/
theorem tree0_facts_of_tableStepAt_ne {T T₁ : SigmaGenTable} {G G₁ : ThreeIterState}
    {t₁ : Fin 3} (ht₁ : t₁ ≠ 0) (hstep : ThreeIterState.TableStepAt T T₁ G G₁ t₁)
    (hb : 3 ≤ G.bound) (hdes : (G.trees 0).build.IsDesignated [0, 0])
    (hat : (G.trees 0).region.tree.atPath [0, 0] = some (levelOne [0, 1, 2, 3])) :
    3 ≤ G₁.bound ∧ (G₁.trees 0).build.IsDesignated [0, 0] ∧
      (G₁.trees 0).region.tree.atPath [0, 0] = some (levelOne [0, 1, 2, 3]) := by
  rcases hstep with ⟨rfl, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', _hleaf, rfl⟩
  · obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG', hT, hgen, hdata, hstep, rfl⟩ := hfocus
    refine ⟨?_, ?_, ?_⟩
    · have hbb := ThreeIterState.stepFocus_bound G t₁ p F Tp nq Xi Xj hG' hT
      omega
    · rwa [ThreeIterState.stepFocus_build_of_ne (Ne.symm ht₁)]
    · rwa [ThreeIterState.stepFocus_region_tree G t₁ p F Tp nq Xi Xj hG' hT 0]
  · refine ⟨?_, ?_, ?_⟩
    · have hbb := ThreeIterState.stepLeaf_bound G t₁ p n nq hG hfresh
      omega
    · rwa [ThreeIterState.stepLeaf_build_of_ne (Ne.symm ht₁)]
    · rwa [ThreeIterState.stepLeaf_region_tree G t₁ p n nq hG hfresh 0]

/-- No table focus step exists on tree `0` from a state where tree
`0` is stuck at `[0, 0]` with the shared bound at least `3`: the
designated node has four children, but room needs `bound + 1 < 4`. -/
theorem no_stepFocusTableAt_of_tree0_stuck {T : SigmaGenTable} {G : ThreeIterState}
    (hb : 3 ≤ G.bound)
    (hdes : (G.trees 0).build.IsDesignated [0, 0])
    (hat : (G.trees 0).region.tree.atPath [0, 0] = some (levelOne [0, 1, 2, 3])) :
    ¬ ∃ G', ThreeIterState.StepFocusTableAt T G G' 0 := by
  rintro ⟨G', p, q, F, Tp, nq, Xi, Xj, hG', hT, hgen, hdata, hstep, rfl⟩
  obtain ⟨p', F', Tp', nq', Xi', Xj', hp', hqpos', hqdes', htab', hF', hat', hnq0',
    hFpos', hTpD', hTpL', hTpE', hrecI', hrecJ', -⟩ := hstep
  have hpos : p' ++ [(G.trees 0).build.nextSlot p'] = [0, 0] :=
    BuildState.designated_unique hqdes' hdes
  have hat'' : (G.trees 0).region.tree.atPath [0, 0] = some nq' := hpos ▸ hat'
  have hnq : nq' = levelOne [0, 1, 2, 3] := Option.some.inj (hat''.symm.trans hat)
  have hlab : nq'.label = (0 : Ordinal.{0}) + 1 := by
    rw [hnq, label_levelOne, zero_add]
  have hroom := IterState.step_needs_room (F := F') (Xj := Xj') hat' hTpL' hrecI' hlab
  rw [hnq, children_length_levelOne] at hroom
  have hb0 : (G.trees 0).strong.bound = G.bound := ThreeIterState.bound_eq G 0
  rw [hb0] at hroom
  have hlen : [0, 1, 2, 3].length = 4 := rfl
  rw [hlen] at hroom
  omega

/-- No balanced round exists from a state where tree `0` is stuck at
`[0, 0]` with the shared bound at least `3`: every round must step
tree `0` (three distinct trees in `Fin 3`), at its designated
`[0, 0]` — a focus step fails on room (`bound + 1 < 4`), a leaf step
fails because the node is a level-one node, not a leaf — and the
stuckness survives the other trees' steps, so the obstruction applies
whichever position tree `0` takes in the round. -/
theorem no_balancedRound_of_tree0_stuck {T : SigmaGenTable} {G : ThreeIterState}
    (hb : 3 ≤ G.bound)
    (hdes : (G.trees 0).build.IsDesignated [0, 0])
    (hat : (G.trees 0).region.tree.atPath [0, 0] = some (levelOne [0, 1, 2, 3])) :
    ¬ ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.BalancedRound T T' G G' := by
  rintro ⟨T', G', t₁, t₂, t₃, T₁, T₂, G₁, G₂, h₁₂, h₁₃, h₂₃, hstep₁, hstep₂, hstep₃⟩
  have h0 : t₁ = 0 ∨ t₂ = 0 ∨ t₃ = 0 :=
    (by decide : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → a = 0 ∨ b = 0 ∨ c = 0)
      t₁ t₂ t₃ h₁₂ h₁₃ h₂₃
  rcases h0 with rfl | rfl | rfl
  · rcases hstep₁ with ⟨rfl, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hleaf, rfl⟩
    · exact no_stepFocusTableAt_of_tree0_stuck hb hdes hat ⟨_, hfocus⟩
    · obtain ⟨p', n', nq', hp', hqpos', hqdes', hat', hnode, -⟩ := hleaf
      have hpos : p' ++ [(G.trees 0).build.nextSlot p'] = [0, 0] :=
        BuildState.designated_unique hqdes' hdes
      have hat'' : (G.trees 0).region.tree.atPath [0, 0] = some nq' := hpos ▸ hat'
      have hnq : nq' = levelOne [0, 1, 2, 3] := Option.some.inj (hat''.symm.trans hat)
      have hcl : (levelOne [0, 1, 2, 3]).children.length = 4 := rfl
      rw [← hnq, hnode] at hcl
      have hcl0 : (WTree.node 0 (some n') []).children.length = 0 := rfl
      omega
  · obtain ⟨-, hfocus₂⟩ := hstep₂
    obtain ⟨hb₁, hdes₁, hat₁⟩ :=
      tree0_facts_of_tableStepAt_ne h₁₂ hstep₁ hb hdes hat
    exact no_stepFocusTableAt_of_tree0_stuck hb₁ hdes₁ hat₁ ⟨_, hfocus₂⟩
  · obtain ⟨-, hfocus₂⟩ := hstep₂
    obtain ⟨-, hfocus₃⟩ := hstep₃
    obtain ⟨hb₁, hdes₁, hat₁⟩ :=
      tree0_facts_of_tableStepAt_ne h₁₃ hstep₁ hb hdes hat
    obtain ⟨hb₂, hdes₂, hat₂⟩ :=
      tree0_facts_of_tableStepAt_ne h₂₃ (Or.inl ⟨rfl, hfocus₂⟩) hb₁ hdes₁ hat₁
    exact no_stepFocusTableAt_of_tree0_stuck hb₂ hdes₂ hat₂ ⟨_, hfocus₃⟩

/-- The first balanced round at the scheduled initial state, with its
post-round data: the shared bound is `3`, tree `0`'s next designated
position is `[0, 0]` (a level-one node with four children), and the
state is unfinished (tree `0`'s ledger still carries `(2, 2)`). The
round itself is the three focus steps in increasing tree order
`0, 1, 2`, so the shared bound grows `0 → 1 → 2 → 3` and room holds at
each step (`bound + 1 < t + 2`). No leaf step is needed. -/
theorem balancedRound_of_boundRespecting_initial_data
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = schedTripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.BalancedRound T T' (schedTripleInitial fund hfund) G' ∧
      G'.bound = 3 ∧
      (G'.trees 0).build.IsDesignated [0, 0] ∧
      (G'.trees 0).region.tree.atPath [0, 0] = some (levelOne [0, 1, 2, 3]) ∧
      ¬ G'.Complete := by
  have hG₀ : (schedTripleInitial fund hfund).ThreeInv :=
    schedTripleInitial_threeInv hfund
  have hb₀ : (schedTripleInitial fund hfund).bound = 0 :=
    schedTripleInitial_trees_bound hfund 0
  obtain ⟨Tp₀, hT₀, Xi₀, Xj₀, hmax₀, hstep₀⟩ :=
    stepFocusTableAt_of_schedTreeVar hfund hTtab hσ hG₀ 0
      (schedTripleInitial_trees_created hfund 0)
      (schedTripleInitial_trees_nextSlot hfund 0)
      (by have hq := schedTripleInitial_trees_quota hfund 0; omega)
      (BuildState.isDesignated_zero_of_initial
        (schedTripleInitial_trees_created hfund 0)
        (schedTripleInitial_trees_nextSlot hfund 0)
        (by have hq := schedTripleInitial_trees_quota hfund 0; omega))
      (schedTripleInitial_trees_tab_zero hfund 0)
      (schedTripleInitial_trees_atPath_zero hfund 0)
      (by rw [schedTripleInitial_trees_bound hfund 0]; decide)
      (schedTripleInitial_trees_fund hfund 0)
  set G₁ := (schedTripleInitial fund hfund).stepFocus 0 []
      (sigmaGenData T.σ (schedTripleInitial fund hfund) 0 (schedTripleDatum 0)) Tp₀
      (schedTripleNode 0) Xi₀ Xj₀ hG₀ hT₀ with hG₁def
  have hG₁ : G₁.ThreeInv := ThreeIterState.stepFocusTableAt_threeInv hstep₀
  have hb₁ : G₁.bound = 1 := by
    have h := ThreeIterState.stepFocus_bound (schedTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (schedTripleInitial fund hfund) 0 (schedTripleDatum 0)) Tp₀
      (schedTripleNode 0) Xi₀ Xj₀ hG₀ hT₀
    rw [hb₀, hmax₀] at h
    exact h
  have hb1 : (G₁.trees 1).build = ((schedTripleInitial fund hfund).trees 1).build := by
    rw [hG₁def]
    exact ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have ht1 : (G₁.trees 1).tab = ((schedTripleInitial fund hfund).trees 1).tab := by
    rw [hG₁def]
    exact ThreeIterState.stepFocus_tab_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcreated₁ : (G₁.trees 1).build.created = {[]} := by
    rw [hb1]
    exact schedTripleInitial_trees_created hfund 1
  have hns₁ : (G₁.trees 1).build.nextSlot [] = 0 := by
    rw [hb1]
    exact schedTripleInitial_trees_nextSlot hfund 1
  have hquota₁ : 0 < (G₁.trees 1).build.quota [] := by
    rw [hb1]
    have hq := schedTripleInitial_trees_quota hfund 1
    omega
  have hdes₁ : (G₁.trees 1).build.IsDesignated [0] :=
    BuildState.isDesignated_zero_of_initial hcreated₁ hns₁ hquota₁
  have htab₁ : (G₁.trees 1).tab [0] = some (schedTripleDatum 1) := by
    rw [ht1]
    exact schedTripleInitial_trees_tab_zero hfund 1
  have hat₁ : (G₁.trees 1).region.tree.atPath [0] = some (schedTripleNode 1) := by
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_region_tree (schedTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (schedTripleInitial fund hfund) 0 (schedTripleDatum 0)) Tp₀
      (schedTripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 1]
    exact schedTripleInitial_trees_atPath_zero hfund 1
  have hroom₁ : (G₁.trees 1).strong.bound + 1 < (1 : Fin 3).val + 2 := by
    have hbb : (G₁.trees 1).strong.bound = G₁.bound := ThreeIterState.bound_eq G₁ 1
    rw [hbb, hb₁]
    decide
  have hf1 : (G₁.trees 1).fund = fund := by
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_fund (schedTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (schedTripleInitial fund hfund) 0 (schedTripleDatum 0)) Tp₀
      (schedTripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 1]
    exact schedTripleInitial_trees_fund hfund 1
  obtain ⟨Tp₁, hT₁, Xi₁, Xj₁, hmax₁, hstep₁⟩ :=
    stepFocusTableAt_of_schedTreeVar hfund hTtab hσ hG₁ 1
      hcreated₁ hns₁ hquota₁ hdes₁ htab₁ hat₁ hroom₁ hf1
  set G₂ := G₁.stepFocus 1 []
      (sigmaGenData T.σ G₁ 1 (schedTripleDatum 1)) Tp₁
      (schedTripleNode 1) Xi₁ Xj₁ hG₁ hT₁ with hG₂def
  have hG₂ : G₂.ThreeInv := ThreeIterState.stepFocusTableAt_threeInv hstep₁
  have hb₂ : G₂.bound = 2 := by
    have h := ThreeIterState.stepFocus_bound G₁ 1 []
      (sigmaGenData T.σ G₁ 1 (schedTripleDatum 1)) Tp₁
      (schedTripleNode 1) Xi₁ Xj₁ hG₁ hT₁
    rw [hb₁, hmax₁] at h
    exact h
  have hb2 : (G₂.trees 2).build = (G₁.trees 2).build := by
    rw [hG₂def]
    exact ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have ht2 : (G₂.trees 2).tab = (G₁.trees 2).tab := by
    rw [hG₂def]
    exact ThreeIterState.stepFocus_tab_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcreated₂ : (G₂.trees 2).build.created = {[]} := by
    rw [hb2, hG₁def]
    exact schedTripleInitial_trees_created hfund 2
  have hns₂ : (G₂.trees 2).build.nextSlot [] = 0 := by
    rw [hb2, hG₁def]
    exact schedTripleInitial_trees_nextSlot hfund 2
  have hquota₂ : 0 < (G₂.trees 2).build.quota [] := by
    rw [hb2, hG₁def]
    show (0 : ℕ) < ((schedTripleInitial fund hfund).trees 2).build.quota []
    have hq := schedTripleInitial_trees_quota hfund 2
    omega
  have hdes₂ : (G₂.trees 2).build.IsDesignated [0] :=
    BuildState.isDesignated_zero_of_initial hcreated₂ hns₂ hquota₂
  have htab₂ : (G₂.trees 2).tab [0] = some (schedTripleDatum 2) := by
    rw [ht2, hG₁def]
    exact schedTripleInitial_trees_tab_zero hfund 2
  have hat₂ : (G₂.trees 2).region.tree.atPath [0] = some (schedTripleNode 2) := by
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_region_tree G₁ 1 []
      (sigmaGenData T.σ G₁ 1 (schedTripleDatum 1)) Tp₁
      (schedTripleNode 1) Xi₁ Xj₁ hG₁ hT₁ 2]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_region_tree (schedTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (schedTripleInitial fund hfund) 0 (schedTripleDatum 0)) Tp₀
      (schedTripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 2]
    exact schedTripleInitial_trees_atPath_zero hfund 2
  have hroom₂ : (G₂.trees 2).strong.bound + 1 < (2 : Fin 3).val + 2 := by
    have hbb : (G₂.trees 2).strong.bound = G₂.bound := ThreeIterState.bound_eq G₂ 2
    rw [hbb, hb₂]
    decide
  have hf2 : (G₂.trees 2).fund = fund := by
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_fund G₁ 1 []
      (sigmaGenData T.σ G₁ 1 (schedTripleDatum 1)) Tp₁
      (schedTripleNode 1) Xi₁ Xj₁ hG₁ hT₁ 2]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_fund (schedTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (schedTripleInitial fund hfund) 0 (schedTripleDatum 0)) Tp₀
      (schedTripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 2]
    exact schedTripleInitial_trees_fund hfund 2
  obtain ⟨Tp₂, hT₂, Xi₂, Xj₂, hmax₂, hstep₂⟩ :=
    stepFocusTableAt_of_schedTreeVar hfund hTtab hσ hG₂ 2
      hcreated₂ hns₂ hquota₂ hdes₂ htab₂ hat₂ hroom₂ hf2
  set G₃ := G₂.stepFocus 2 []
      (sigmaGenData T.σ G₂ 2 (schedTripleDatum 2)) Tp₂
      (schedTripleNode 2) Xi₂ Xj₂ hG₂ hT₂ with hG₃def
  have hb₃ : G₃.bound = 3 := by
    have h := ThreeIterState.stepFocus_bound G₂ 2 []
        (sigmaGenData T.σ G₂ 2 (schedTripleDatum 2)) Tp₂
        (schedTripleNode 2) Xi₂ Xj₂ hG₂ hT₂
    rw [hb₂, hmax₂] at h
    exact h
  have hchild0 : (schedTripleNode 0).children.length = 2 := by
    show (levelTwo (schedLeafLists (roomCounts 0
      (0 :: List.replicate (0 + 2) 0)))).children.length = 2
    rw [children_length_levelTwo]
    exact schedTree_leafLists_length (schedTreeVar_len 0)
  have hbuild₃ : (G₃.trees 0).build =
      ((schedTripleInitial fund hfund).trees 0).build.create [] [0] 2 := by
    rw [hG₃def]
    rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
      schedTripleInitial_trees_nextSlot hfund 0, List.nil_append, hchild0]
  have hdes₃ : (G₃.trees 0).build.IsDesignated [0, 0] := by
    rw [hbuild₃]
    exact BuildState.isDesignated_zero_zero_of_initial
      (schedTripleInitial_trees_created hfund 0)
      (schedTripleInitial_trees_nextSlot hfund 0)
      (schedTripleInitial_trees_quota hfund 0)
  have hat₃ : (G₃.trees 0).region.tree.atPath [0, 0] =
      some (levelOne [0, 1, 2, 3]) := by
    rw [hG₃def]
    rw [ThreeIterState.stepFocus_region_tree G₂ 2 []
      (sigmaGenData T.σ G₂ 2 (schedTripleDatum 2)) Tp₂
      (schedTripleNode 2) Xi₂ Xj₂ hG₂ hT₂ 0]
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_region_tree G₁ 1 []
      (sigmaGenData T.σ G₁ 1 (schedTripleDatum 1)) Tp₁
      (schedTripleNode 1) Xi₁ Xj₁ hG₁ hT₁ 0]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_region_tree (schedTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (schedTripleInitial fund hfund) 0 (schedTripleDatum 0)) Tp₀
      (schedTripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 0]
    exact schedTreeVar_zero_atPath_pair
  have hent0 : ((schedTripleInitial fund hfund).trees 0).play.entries = [(3, 1)] := rfl
  have hlab0 : ((schedTripleInitial fund hfund).trees 0).region.labelAt [] = 3 := by
    rw [Region.labelAt_of_atPath (WTree.atPath_nil _)]
    exact label_levelThree _
  have hFlab0 : (sigmaGenData T.σ (schedTripleInitial fund hfund) 0
      (schedTripleDatum 0)).label = 2 := by
    rw [sigmaGenData_label]
    rfl
  have hentries₃ : (G₃.trees 0).play.entries = [(2, 2)] := by
    rw [hG₃def]
    rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_play_entries_of_eq]
    show ledgerStep ((schedTripleInitial fund hfund).trees 0).play.entries
        (((schedTripleInitial fund hfund).trees 0).region.labelAt [])
        (((schedTripleInitial fund hfund).trees 0).build.quota [] - 1)
        (schedTripleNode 0).children.length
        ((sigmaGenData T.σ (schedTripleInitial fund hfund) 0
          (schedTripleDatum 0)).label : Ordinal) = [(2, 2)]
    rw [hent0, hlab0, schedTripleInitial_trees_quota hfund 0, hchild0, hFlab0]
    simp [ledgerStep]
  have hunf₃ : ¬ G₃.Complete := by
    intro hcomp
    have hunf : (G₃.trees 0).play.Unfinished :=
      ⟨(2, 2), by rw [hentries₃]; exact List.mem_singleton_self _, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  exact ⟨T, G₃,
    ⟨0, 1, 2, T, T, G₁, G₂, by decide, by decide, by decide,
      Or.inl ⟨rfl, hstep₀⟩, ⟨rfl, hstep₁⟩, ⟨rfl, hstep₂⟩⟩,
    hb₃, hdes₃, hat₃, hunf₃⟩

/-- The first balanced round at the scheduled initial state, for any
bound-respecting σ with the σ-matched table: three focus steps in
increasing tree order `0, 1, 2`, so the shared bound grows `0 → 1 → 2`
and room holds at each step (`bound + 1 < t + 2`). No leaf step is
needed. -/
theorem balancedRound_of_boundRespecting_initial
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = schedTripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.BalancedRound T T' (schedTripleInitial fund hfund) G' := by
  obtain ⟨T', G', hround, -, -, -, -⟩ :=
    balancedRound_of_boundRespecting_initial_data hfund hTtab hσ
  exact ⟨T', G', hround⟩

/-- The bound-respecting balanced-round oracle is FALSE for the
scheduled triple (`schedTriple_oracle_false`'s successor): the first
balanced round lands in an invariant unfinished state from which no
second balanced round exists — tree `0` is stuck at `[0, 0]` with the
shared bound `3`, and a focus step there needs room `3 + 1 < 4` while
the node is no leaf. So the oracle hypothesis of
`exists_balancedChain_to_complete_of_boundRespecting` cannot be
discharged on the scheduled triple, and the completion theorem is
vacuous there: the (R-σ) (a) balanced-round route is blocked, proved,
not merely unproved — the next step is a design decision (see
`PROGRESS.md`). -/
theorem schedTriple_boundRespecting_oracle_false
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = schedTripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.BalancedRound T T' (schedTripleInitial fund hfund) G' ∧
      G'.ThreeInv ∧ ¬ G'.Complete ∧
      ¬ ∃ (T'' : SigmaGenTable) (G'' : ThreeIterState),
        ThreeIterState.BalancedRound T' T'' G' G'' := by
  obtain ⟨T', G', hround, hb₃, hdes₃, hat₃, hunf₃⟩ :=
    balancedRound_of_boundRespecting_initial_data hfund hTtab hσ
  have hb3' : 3 ≤ G'.bound := by omega
  exact ⟨T', G', hround, ThreeIterState.balancedRound_threeInv hround, hunf₃,
    no_balancedRound_of_tree0_stuck hb3' hdes₃ hat₃⟩

/-- The three-tree completion, conditional on a bound-respecting
balanced-round oracle: from any invariant three-tree state there is a
finite balanced chain ending in a complete invariant state. The
well-founded induction on the total Φ is the same as
`exists_balancedChain_to_complete_aux`; only the oracle is restated —
it is asked only of bound-respecting tables, and it returns a
bound-respecting table, so the induction hypothesis applies at every
round. -/
theorem ThreeIterState.exists_balancedChain_to_complete_of_boundRespecting_aux
    (oracle : ∀ (T : SigmaGenTable), T.σ.BoundRespecting → ∀ (G : ThreeIterState),
      G.ThreeInv → ¬ G.Complete →
      ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.BalancedRound T T' G G' ∧ G'.ThreeInv ∧ T'.σ.BoundRespecting)
    (M : Multiset Ordinal.{0}) :
    ∀ (T : SigmaGenTable), T.σ.BoundRespecting → ∀ (G : ThreeIterState),
      G.ThreeInv → G.totalPhi = M →
      ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.BalancedChain T T' G G' ∧ G'.Complete ∧ G'.ThreeInv := by
  refine dm_wellFounded.induction
    (C := fun M => ∀ (T : SigmaGenTable), T.σ.BoundRespecting → ∀ (G : ThreeIterState),
      G.ThreeInv → G.totalPhi = M → ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.BalancedChain T T' G G' ∧ G'.Complete ∧ G'.ThreeInv) M ?_
  intro M ih T hσ G hG hphi
  rcases Classical.em G.Complete with hcomp | hcomp
  · exact ⟨T, G, Relation.ReflTransGen.refl, hcomp, hG⟩
  · obtain ⟨T₂, G₂, hround, hG₂, hσ₂⟩ := oracle T hσ G hG hcomp
    have hdec : Multiset.IsDershowitzMannaLT G₂.totalPhi M := by
      rw [← hphi]
      exact ThreeIterState.balancedRound_totalPhi_decrease hround
    obtain ⟨T', G', hchain, hcomp', hG'⟩ := ih G₂.totalPhi hdec T₂ hσ₂ G₂ hG₂ rfl
    exact ⟨T', G', Relation.ReflTransGen.head hround hchain, hcomp', hG'⟩

/-- The three-tree completion, conditional on a bound-respecting
balanced-round oracle: from any invariant three-tree state there is a
finite balanced chain ending in a complete invariant state. -/
theorem ThreeIterState.exists_balancedChain_to_complete_of_boundRespecting
    (oracle : ∀ (T : SigmaGenTable), T.σ.BoundRespecting → ∀ (G : ThreeIterState),
      G.ThreeInv → ¬ G.Complete →
      ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.BalancedRound T T' G G' ∧ G'.ThreeInv ∧ T'.σ.BoundRespecting)
    (T : SigmaGenTable) (hσ : T.σ.BoundRespecting)
    (G : ThreeIterState) (hG : G.ThreeInv) :
    ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.BalancedChain T T' G G' ∧ G'.Complete ∧ G'.ThreeInv :=
  ThreeIterState.exists_balancedChain_to_complete_of_boundRespecting_aux oracle
    G.totalPhi T hσ G hG rfl

end BoundRespecting

section CountingObstruction

/- The counting obstruction (2026-12-07 10:xx round, brick 7 part 6
step 11): no balanced chain from the scheduled-variant initial state
reaches a complete state, for a counting reason that no numeric
re-basing of the tree family can repair.

A balanced round has exactly three steps, one per tree; the second and
third are focus steps and the first is a focus or a leaf step. So each
round takes at least two focus steps and at most one leaf step. Focus
steps create non-root successor positions: per tree there are `1 + L₀`
of them — `3`, `4`, `5` for the three scheduled variants, `12` in
total — each usable once, so any balanced chain has at most six rounds.
Leaf steps create leaf positions, at most one per round, so at most six
leaves are ever created along a balanced chain. But a complete state
has every leaf created: tree 2's level-one node `[0, 0]` alone has
eight leaf children, all of which must be created (pending empty +
`TreeLinked` + `nextSlot`). So a complete state has at least eight
created leaves — contradiction. Hence the bound-respecting oracle
hypothesis of `exists_balancedChain_to_complete_of_boundRespecting` is
unsatisfiable on the scheduled triple, and the (A) re-basing of the
10:00 ruling (leaf-value offset + width re-basing) is superseded as a
fix for (R-σ)(a): it addresses the room/freshness symptoms, but the
round discipline itself cannot complete on any non-degenerate tree
family. The fix must change the discipline — the natural candidate is
leaf rounds (all three trees leaf-step in one round, with a single
combined σ-refinement at the round-boundary prefixes, preserving the
+2-per-play length accounting) — together with a triple whose trees
exhaust their focuses in the same round (equal level-two successor
counts, WLT carried by the lex order of the leaf lists, equal total
leaf counts so the trees also finish together). -/

/-- The number of created non-root successor positions, summed over the
three ambient trees. -/
noncomputable def ThreeIterState.countFocusCreated (G : ThreeIterState) : ℕ :=
  ∑ i : Fin 3, (G.trees i).build.createdSuccCount (G.trees i).region.tree

/-- The number of created leaf positions of one tree. -/
noncomputable def BuildState.createdLeafCount (B : BuildState) (T : WTree.{0}) : ℕ := by
  classical
  exact (B.created.filter (fun q => ∃ n, T.atPath q = some n ∧ n.label = 0)).card

/-- The number of created leaf positions, summed over the three ambient
trees. -/
noncomputable def ThreeIterState.countLeafCreated (G : ThreeIterState) : ℕ :=
  ∑ i : Fin 3, (G.trees i).build.createdLeafCount (G.trees i).region.tree

/-- Creating a leaf position raises the created-leaf count by one. -/
theorem BuildState.createdLeafCount_create_of_leaf {B : BuildState} {T : WTree.{0}}
    {p q : List ℕ} {qq : ℕ}
    (hqleaf : ∃ n, T.atPath q = some n ∧ n.label = 0) (hqnot : q ∉ B.created) :
    (B.create p q qq).createdLeafCount T = B.createdLeafCount T + 1 := by
  classical
  show ((insert q B.created).filter (fun q => ∃ n, T.atPath q = some n ∧ n.label = 0)).card
      = (B.created.filter (fun q => ∃ n, T.atPath q = some n ∧ n.label = 0)).card + 1
  rw [Finset.filter_insert, if_pos hqleaf, Finset.card_insert_of_notMem]
  rw [Finset.mem_filter]
  exact fun h => hqnot h.1

/-- Creating a non-leaf position leaves the created-leaf count unchanged. -/
theorem BuildState.createdLeafCount_create_of_notLeaf {B : BuildState} {T : WTree.{0}}
    {p q : List ℕ} {qq : ℕ}
    (hqnot : ¬ ∃ n, T.atPath q = some n ∧ n.label = 0) :
    (B.create p q qq).createdLeafCount T = B.createdLeafCount T := by
  classical
  show ((insert q B.created).filter (fun q => ∃ n, T.atPath q = some n ∧ n.label = 0)).card
      = (B.created.filter (fun q => ∃ n, T.atPath q = some n ∧ n.label = 0)).card
  rw [Finset.filter_insert, if_neg hqnot]

/-- A leaf position is never a successor position: its label is `0`,
never a successor ordinal. -/
theorem WTree.not_mem_succPositions_of_leaf {T : WTree.{0}} {q : List ℕ}
    (hq : ∃ n, T.atPath q = some n ∧ n.label = 0) :
    q ∉ T.succPositions := by
  rw [WTree.mem_succPositions]
  rintro ⟨n, hat, β, hβ⟩
  obtain ⟨n', hat', h0⟩ := hq
  rw [hat'] at hat
  obtain rfl : n' = n := Option.some.inj hat
  exact ordinal_zero_ne_add_one (h0.symm.trans hβ)

/-- A successor position is never a leaf position. -/
theorem WTree.not_isLeaf_of_mem_succPositions {T : WTree.{0}} {q : List ℕ}
    (hq : q ∈ T.succPositions) :
    ¬ ∃ n, T.atPath q = some n ∧ n.label = 0 :=
  fun h => WTree.not_mem_succPositions_of_leaf h hq

/-- A focus step creates the designated position: a non-root successor
position not yet created. The step data of the relation and of the
given step function must agree, which follows from the build equality
(the created sets are the `insert` of the two candidate positions). -/
theorem IterState.step_createdPos {G : IterState} {p : List ℕ} {F : FocusData}
    {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    (h : IterState.Step G (G.step p F Tp nq Xi Xj)) :
    (p ++ [G.build.nextSlot p]) ∈ G.region.tree.succPositions ∧
      p ++ [G.build.nextSlot p] ≠ [] ∧
      p ++ [G.build.nextSlot p] ∉ G.build.created := by
  obtain ⟨p₂, F₂, Tp₂, nq₂, Xi₂, Xj₂, hp₂, hq₂, hdes₂, htab₂, hleg₂, hat₂,
    hnq₂, hpos₂, hdata₂, hleg₂', hex₂, hdi₂, hdj₂, hGeq⟩ := h
  have hsucc₂ : p₂ ++ [G.build.nextSlot p₂] ∈ G.region.tree.succPositions := by
    rw [WTree.mem_succPositions]
    exact ⟨nq₂, hat₂,
      WTree.label_ne_zero_isSucc_of_memW_three G.hfund G.htree hat₂ hnq₂⟩
  have hne₂ : p₂ ++ [G.build.nextSlot p₂] ≠ [] := by simp
  have hnot₂ : p₂ ++ [G.build.nextSlot p₂] ∉ G.build.created :=
    G.build.nextSlot_not_mem p₂
  have hbuild : (G.step p F Tp nq Xi Xj).build =
      (G.step p₂ F₂ Tp₂ nq₂ Xi₂ Xj₂).build := congrArg IterState.build hGeq
  rw [IterState.step_build, IterState.step_build] at hbuild
  have hcre : (G.build.create p (p ++ [G.build.nextSlot p]) nq.children.length).created =
      (G.build.create p₂ (p₂ ++ [G.build.nextSlot p₂]) nq₂.children.length).created :=
    congrArg BuildState.created hbuild
  have hmem : p ++ [G.build.nextSlot p] ∈
      (G.build.create p₂ (p₂ ++ [G.build.nextSlot p₂]) nq₂.children.length).created := by
    rw [← hcre]
    exact (BuildState.create_mem_created).mpr (Or.inl rfl)
  rw [BuildState.create_mem_created] at hmem
  rcases hmem with hEq | hmem
  · refine ⟨?_, ?_, ?_⟩
    · rw [hEq]; exact hsucc₂
    · rw [hEq]; exact hne₂
    · rw [hEq]; exact hnot₂
  · exfalso
    have hmem₂ : p₂ ++ [G.build.nextSlot p₂] ∈
        (G.build.create p (p ++ [G.build.nextSlot p]) nq.children.length).created := by
      rw [hcre]
      exact (BuildState.create_mem_created).mpr (Or.inl rfl)
    rw [BuildState.create_mem_created] at hmem₂
    rcases hmem₂ with hEq | hmem₂
    · rw [← hEq] at hmem
      exact hnot₂ hmem
    · exact hnot₂ hmem₂

/-- A leaf step creates the designated position: a leaf position not
yet created. -/
theorem IterState.leafStep_createdPos {G : IterState} {p : List ℕ} {n : ℕ}
    {nq : WTree.{0}}
    (h : IterState.LeafStep G (G.leafStep p n nq)) :
    (∃ n', G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some n' ∧ n'.label = 0) ∧
      p ++ [G.build.nextSlot p] ≠ [] ∧
      p ++ [G.build.nextSlot p] ∉ G.build.created := by
  obtain ⟨p₂, n₂, nq₂, hp₂, hq₂, hdes₂, hat₂, hnq₂, hGeq⟩ := h
  have hleaf₂ : ∃ n', G.region.tree.atPath (p₂ ++ [G.build.nextSlot p₂]) = some n' ∧
      n'.label = 0 :=
    ⟨nq₂, hat₂, by simp [hnq₂]⟩
  have hne₂ : p₂ ++ [G.build.nextSlot p₂] ≠ [] := by simp
  have hnot₂ : p₂ ++ [G.build.nextSlot p₂] ∉ G.build.created :=
    G.build.nextSlot_not_mem p₂
  have hbuild : (G.leafStep p n nq).build = (G.leafStep p₂ n₂ nq₂).build :=
    congrArg IterState.build hGeq
  have hcre : (G.build.create p (p ++ [G.build.nextSlot p]) 0).created =
      (G.build.create p₂ (p₂ ++ [G.build.nextSlot p₂]) 0).created :=
    congrArg BuildState.created hbuild
  have hmem : p ++ [G.build.nextSlot p] ∈
      (G.build.create p₂ (p₂ ++ [G.build.nextSlot p₂]) 0).created := by
    rw [← hcre]
    exact (BuildState.create_mem_created).mpr (Or.inl rfl)
  rw [BuildState.create_mem_created] at hmem
  rcases hmem with hEq | hmem
  · refine ⟨?_, ?_, ?_⟩
    · rw [hEq]; exact hleaf₂
    · rw [hEq]; exact hne₂
    · rw [hEq]; exact hnot₂
  · exfalso
    have hmem₂ : p₂ ++ [G.build.nextSlot p₂] ∈
        (G.build.create p (p ++ [G.build.nextSlot p]) 0).created := by
      rw [hcre]
      exact (BuildState.create_mem_created).mpr (Or.inl rfl)
    rw [BuildState.create_mem_created] at hmem₂
    rcases hmem₂ with hEq | hmem₂
    · rw [← hEq] at hmem
      exact hnot₂ hmem
    · exact hnot₂ hmem₂

/-- A leaf step of the three-tree iteration leaves the build state of
the stepping tree equal to the single-tree leaf step's build (the
synchronisation only appends rounds to the plays). -/
theorem ThreeIterState.stepLeaf_build_of_eq {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n} :
    ((G.stepLeaf t p n nq hG hfresh).trees t).build =
      ((G.trees t).leafStep p n nq).build := by
  simp only [ThreeIterState.stepLeaf, ThreeIterState.stepLeafTrees,
    IterState.syncTwoRounds, if_true]

/-- A single-tree leaf step's build is the create. -/
theorem IterState.leafStep_build (G : IterState) (p : List ℕ) (n : ℕ)
    (nq : WTree.{0}) :
    (G.leafStep p n nq).build =
      G.build.create p (p ++ [G.build.nextSlot p]) 0 := rfl

/-- A three-tree focus step creates one more focus position. -/
theorem ThreeIterState.countFocusCreated_stepFocus {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound}
    (hstep : IterState.Step (G.trees t) ((G.trees t).step p F Tp nq Xi Xj)) :
    (G.stepFocus t p F Tp nq Xi Xj hG hT).countFocusCreated =
      G.countFocusCreated + 1 := by
  obtain ⟨hmem, hne, hnot⟩ := IterState.step_createdPos hstep
  have key : ∀ i : Fin 3,
      ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).build.createdSuccCount
          (((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).region.tree) =
        (G.trees i).build.createdSuccCount (G.trees i).region.tree +
          (if i = t then 1 else 0) := by
    intro i
    by_cases hi : i = t
    · subst hi
      rw [if_pos rfl, ThreeIterState.stepFocus_build_of_eq,
        ThreeIterState.stepFocus_region_tree, IterState.step_build,
        BuildState.createdSuccCount_create hmem hne hnot]
    · rw [if_neg hi, ThreeIterState.stepFocus_build_of_ne hi,
        ThreeIterState.stepFocus_region_tree, add_zero]
  simp only [ThreeIterState.countFocusCreated, Fin.sum_univ_three]
  rw [key 0, key 1, key 2]
  rcases fin_three_eq t with rfl | rfl | rfl <;> simp <;> omega

/-- A three-tree leaf step creates no focus position. -/
theorem ThreeIterState.countFocusCreated_stepLeaf {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n}
    (hstep : IterState.LeafStep (G.trees t) ((G.trees t).leafStep p n nq)) :
    (G.stepLeaf t p n nq hG hfresh).countFocusCreated = G.countFocusCreated := by
  obtain ⟨hleaf, hne, hnot⟩ := IterState.leafStep_createdPos hstep
  have hnotSucc : p ++ [(G.trees t).build.nextSlot p] ∉
      (G.trees t).region.tree.succPositions :=
    WTree.not_mem_succPositions_of_leaf hleaf
  have key : ∀ i : Fin 3,
      ((G.stepLeaf t p n nq hG hfresh).trees i).build.createdSuccCount
          (((G.stepLeaf t p n nq hG hfresh).trees i).region.tree) =
        (G.trees i).build.createdSuccCount (G.trees i).region.tree := by
    intro i
    by_cases hi : i = t
    · subst hi
      rw [ThreeIterState.stepLeaf_build_of_eq, ThreeIterState.stepLeaf_region_tree,
        IterState.leafStep_build,
        BuildState.createdSuccCount_create_of_notSucc hnotSucc]
    · rw [ThreeIterState.stepLeaf_build_of_ne hi, ThreeIterState.stepLeaf_region_tree]
  simp only [ThreeIterState.countFocusCreated, Fin.sum_univ_three]
  rw [key 0, key 1, key 2]

/-- A three-tree focus step creates no leaf position. -/
theorem ThreeIterState.countLeafCreated_stepFocus {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound}
    (hstep : IterState.Step (G.trees t) ((G.trees t).step p F Tp nq Xi Xj)) :
    (G.stepFocus t p F Tp nq Xi Xj hG hT).countLeafCreated =
      G.countLeafCreated := by
  obtain ⟨hmem, hne, hnot⟩ := IterState.step_createdPos hstep
  have hnotLeaf : ¬ ∃ n, (G.trees t).region.tree.atPath
      (p ++ [(G.trees t).build.nextSlot p]) = some n ∧ n.label = 0 :=
    WTree.not_isLeaf_of_mem_succPositions hmem
  have key : ∀ i : Fin 3,
      ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).build.createdLeafCount
          (((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).region.tree) =
        (G.trees i).build.createdLeafCount (G.trees i).region.tree := by
    intro i
    by_cases hi : i = t
    · subst hi
      rw [ThreeIterState.stepFocus_build_of_eq, ThreeIterState.stepFocus_region_tree,
        IterState.step_build,
        BuildState.createdLeafCount_create_of_notLeaf hnotLeaf]
    · rw [ThreeIterState.stepFocus_build_of_ne hi, ThreeIterState.stepFocus_region_tree]
  simp only [ThreeIterState.countLeafCreated, Fin.sum_univ_three]
  rw [key 0, key 1, key 2]

/-- A three-tree leaf step creates one more leaf position. -/
theorem ThreeIterState.countLeafCreated_stepLeaf {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n}
    (hstep : IterState.LeafStep (G.trees t) ((G.trees t).leafStep p n nq)) :
    (G.stepLeaf t p n nq hG hfresh).countLeafCreated =
      G.countLeafCreated + 1 := by
  obtain ⟨hleaf, hne, hnot⟩ := IterState.leafStep_createdPos hstep
  have key : ∀ i : Fin 3,
      ((G.stepLeaf t p n nq hG hfresh).trees i).build.createdLeafCount
          (((G.stepLeaf t p n nq hG hfresh).trees i).region.tree) =
        (G.trees i).build.createdLeafCount (G.trees i).region.tree +
          (if i = t then 1 else 0) := by
    intro i
    by_cases hi : i = t
    · subst hi
      rw [if_pos rfl, ThreeIterState.stepLeaf_build_of_eq,
        ThreeIterState.stepLeaf_region_tree, IterState.leafStep_build,
        BuildState.createdLeafCount_create_of_leaf hleaf hnot]
    · rw [if_neg hi, ThreeIterState.stepLeaf_build_of_ne hi,
        ThreeIterState.stepLeaf_region_tree, add_zero]
  simp only [ThreeIterState.countLeafCreated, Fin.sum_univ_three]
  rw [key 0, key 1, key 2]
  rcases fin_three_eq t with rfl | rfl | rfl <;> simp <;> omega

/-- A tree-indexed focus step creates one more focus position. -/
theorem ThreeIterState.countFocusCreated_stepFocusTableAt {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) :
    G'.countFocusCreated = G.countFocusCreated + 1 := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  exact ThreeIterState.countFocusCreated_stepFocus hstep

/-- A tree-indexed focus step creates no leaf position. -/
theorem ThreeIterState.countLeafCreated_stepFocusTableAt {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) :
    G'.countLeafCreated = G.countLeafCreated := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  exact ThreeIterState.countLeafCreated_stepFocus hstep

/-- A tree-indexed table step creates at most one focus position: the
focus branch creates one, the leaf branch none. -/
theorem ThreeIterState.countFocusCreated_tableStepAt {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) :
    G'.countFocusCreated = G.countFocusCreated ∨
      G'.countFocusCreated = G.countFocusCreated + 1 := by
  rcases h with ⟨rfl, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hleaf, rfl⟩
  · exact Or.inr (ThreeIterState.countFocusCreated_stepFocusTableAt hfocus)
  · exact Or.inl (ThreeIterState.countFocusCreated_stepLeaf hleaf)

/-- A tree-indexed table step creates at most one leaf position: the
focus branch creates none, the leaf branch one. -/
theorem ThreeIterState.countLeafCreated_tableStepAt {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) :
    G'.countLeafCreated = G.countLeafCreated ∨
      G'.countLeafCreated = G.countLeafCreated + 1 := by
  rcases h with ⟨rfl, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hleaf, rfl⟩
  · exact Or.inl (ThreeIterState.countLeafCreated_stepFocusTableAt hfocus)
  · exact Or.inr (ThreeIterState.countLeafCreated_stepLeaf hleaf)

/-- A tree-indexed focus step only grows every tree's created set. -/
theorem ThreeIterState.created_subset_stepFocusTableAt {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) (i : Fin 3) :
    (G.trees i).build.created ⊆ (G'.trees i).build.created := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  by_cases hi : i = t
  · subst hi
    rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build]
    exact Finset.subset_insert _ _
  · rw [ThreeIterState.stepFocus_build_of_ne hi]

/-- A tree-indexed table step only grows every tree's created set. -/
theorem ThreeIterState.created_subset_tableStepAt {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) (i : Fin 3) :
    (G.trees i).build.created ⊆ (G'.trees i).build.created := by
  rcases h with ⟨rfl, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hleaf, rfl⟩
  · exact ThreeIterState.created_subset_stepFocusTableAt hfocus i
  · by_cases hi : i = t
    · subst hi
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build]
      exact Finset.subset_insert _ _
    · rw [ThreeIterState.stepLeaf_build_of_ne hi]

/-- A balanced round only grows every tree's created set. -/
theorem ThreeIterState.created_subset_balancedRound {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedRound T T' G G') (i : Fin 3) :
    (G.trees i).build.created ⊆ (G'.trees i).build.created := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, h₁₂, h₁₃, h₂₃, hstep₁, ⟨rfl, hstep₂⟩,
    ⟨rfl, hstep₃⟩⟩ := h
  exact (ThreeIterState.created_subset_tableStepAt hstep₁ i).trans
    ((ThreeIterState.created_subset_stepFocusTableAt hstep₂ i).trans
      (ThreeIterState.created_subset_stepFocusTableAt hstep₃ i))

/-- A balanced round takes at least two focus steps. -/
theorem ThreeIterState.countFocusCreated_balancedRound {T T' : SigmaGenTable}
    {G G' : ThreeIterState}
    (h : ThreeIterState.BalancedRound T T' G G') :
    G.countFocusCreated + 2 ≤ G'.countFocusCreated := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, h₁₂, h₁₃, h₂₃, hstep₁, ⟨rfl, hstep₂⟩,
    ⟨rfl, hstep₃⟩⟩ := h
  rcases ThreeIterState.countFocusCreated_tableStepAt hstep₁ with h1 | h1 <;>
    rw [ThreeIterState.countFocusCreated_stepFocusTableAt hstep₃,
      ThreeIterState.countFocusCreated_stepFocusTableAt hstep₂, h1] <;> omega

/-- A balanced round takes at most one leaf step. -/
theorem ThreeIterState.countLeafCreated_balancedRound {T T' : SigmaGenTable}
    {G G' : ThreeIterState}
    (h : ThreeIterState.BalancedRound T T' G G') :
    G'.countLeafCreated ≤ G.countLeafCreated + 1 := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, h₁₂, h₁₃, h₂₃, hstep₁, ⟨rfl, hstep₂⟩,
    ⟨rfl, hstep₃⟩⟩ := h
  rcases ThreeIterState.countLeafCreated_tableStepAt hstep₁ with h1 | h1 <;>
    rw [ThreeIterState.countLeafCreated_stepFocusTableAt hstep₃,
      ThreeIterState.countLeafCreated_stepFocusTableAt hstep₂, h1] <;> omega

/-- Along a balanced chain of `n` rounds, the focus count grows by at
least `2n` and the leaf count by at most `n`. Proved on pair variables
so the `ReflTransGen` induction sees a variable index. -/
theorem ThreeIterState.countChain_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.BalancedRoundPair X Y) :
    ∃ n : ℕ, X.2.countFocusCreated + 2 * n ≤ Y.2.countFocusCreated ∧
      Y.2.countLeafCreated ≤ X.2.countLeafCreated + n := by
  induction h with
  | refl => exact ⟨0, by simp, by simp⟩
  | tail hchain hstep ih =>
    obtain ⟨n, hF, hL⟩ := ih
    refine ⟨n + 1, ?_, ?_⟩
    · have h2 := ThreeIterState.countFocusCreated_balancedRound hstep
      omega
    · have h2 := ThreeIterState.countLeafCreated_balancedRound hstep
      omega

/-- Along a balanced chain of `n` rounds, the focus count grows by at
least `2n` and the leaf count by at most `n`. (The pair projections in
the auxiliary lemma are reduced by `rfl` rewriting first: feeding the
auxiliary result straight to `exact` makes the unifier unfold the
count definitions instead of reducing the projections.) -/
theorem ThreeIterState.countChain {T T' : SigmaGenTable} {G G' : ThreeIterState}
    (h : ThreeIterState.BalancedChain T T' G G') :
    ∃ n : ℕ, G.countFocusCreated + 2 * n ≤ G'.countFocusCreated ∧
      G'.countLeafCreated ≤ G.countLeafCreated + n := by
  have h' : Relation.ReflTransGen ThreeIterState.BalancedRoundPair (T, G) (T', G') := h
  obtain ⟨n, hF, hL⟩ := ThreeIterState.countChain_aux h'
  have e1 : (T, G).2 = G := rfl
  have e2 : (T', G').2 = G' := rfl
  rw [e1, e2] at hF hL
  exact ⟨n, hF, hL⟩

/-- The root stays created along a balanced chain. Proved on pair
variables so the `ReflTransGen` induction sees a variable index. -/
theorem ThreeIterState.root_mem_created_of_balancedChain_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.BalancedRoundPair X Y) (i : Fin 3)
    (h0 : [] ∈ (X.2.trees i).build.created) : [] ∈ (Y.2.trees i).build.created := by
  induction h with
  | refl => exact h0
  | tail hchain hstep ih =>
    exact ThreeIterState.created_subset_balancedRound hstep i ih

/-- The root stays created along a balanced chain. -/
theorem ThreeIterState.root_mem_created_of_balancedChain {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedChain T T' G G') (i : Fin 3)
    (h0 : [] ∈ (G.trees i).build.created) : [] ∈ (G'.trees i).build.created :=
  ThreeIterState.root_mem_created_of_balancedChain_aux h i h0

/-- A created set that is just the root contains no non-root successor
position. -/
theorem BuildState.createdSuccCount_of_created_eq_singleton {T : WTree.{0}}
    (B : BuildState) (h : B.created = {[]}) : B.createdSuccCount T = 0 := by
  show ((T.succPositions.filter (fun r => r ≠ [] ∧ r ∈ B.created)).card) = 0
  rw [h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ h
  rw [Finset.mem_singleton] at h
  exact h.1 h.2

/-- A created set that is just the root of a non-leaf tree contains no
leaf position. -/
theorem BuildState.createdLeafCount_of_created_eq_singleton {T : WTree.{0}}
    (B : BuildState) (h : B.created = {[]}) (hT : T.label ≠ 0) :
    B.createdLeafCount T = 0 := by
  classical
  show ((B.created.filter (fun q => ∃ n, T.atPath q = some n ∧ n.label = 0)).card) = 0
  rw [h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q hqmem hpred
  rw [Finset.mem_singleton] at hqmem
  subst hqmem
  obtain ⟨n, hat, h0⟩ := hpred
  rw [WTree.atPath_nil] at hat
  obtain rfl : T = n := Option.some.inj hat
  exact hT h0

/-- The scheduled initial state's trees are the scheduled variants. -/
theorem schedTripleInitial_trees_region_tree {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (i : Fin 3) :
    ((schedTripleInitial fund hfund).trees i).region.tree = schedTreeVar i.val := by
  rcases fin_three_eq i with rfl | rfl | rfl <;> rfl

/-- The scheduled initial state has no created focus position. -/
theorem ThreeIterState.countFocusCreated_schedTripleInitial
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund) :
    (schedTripleInitial fund hfund).countFocusCreated = 0 := by
  simp only [ThreeIterState.countFocusCreated]
  apply Finset.sum_eq_zero
  intro i _
  rcases fin_three_eq i with rfl | rfl | rfl
  · exact BuildState.createdSuccCount_of_created_eq_singleton _
      (schedTripleInitial_trees_created hfund 0)
  · exact BuildState.createdSuccCount_of_created_eq_singleton _
      (schedTripleInitial_trees_created hfund 1)
  · exact BuildState.createdSuccCount_of_created_eq_singleton _
      (schedTripleInitial_trees_created hfund 2)

/-- The scheduled initial state has no created leaf position: each
variant's root label is `3`, never `0`. -/
theorem ThreeIterState.countLeafCreated_schedTripleInitial
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund) :
    (schedTripleInitial fund hfund).countLeafCreated = 0 := by
  simp only [ThreeIterState.countLeafCreated]
  apply Finset.sum_eq_zero
  intro i _
  have hlab : ∀ k : ℕ, (schedTreeVar k).label ≠ 0 := by
    intro k
    show (levelThree [schedLeafLists (roomCounts k (0 :: List.replicate (k + 2) 0))]).label ≠ 0
    rw [label_levelThree]
    exact three_ne_zero
  rcases fin_three_eq i with rfl | rfl | rfl
  · exact BuildState.createdLeafCount_of_created_eq_singleton _
      (schedTripleInitial_trees_created hfund 0) (by
        rw [schedTripleInitial_trees_region_tree hfund 0]
        exact hlab 0)
  · exact BuildState.createdLeafCount_of_created_eq_singleton _
      (schedTripleInitial_trees_created hfund 1) (by
        rw [schedTripleInitial_trees_region_tree hfund 1]
        exact hlab 1)
  · exact BuildState.createdLeafCount_of_created_eq_singleton _
      (schedTripleInitial_trees_created hfund 2) (by
        rw [schedTripleInitial_trees_region_tree hfund 2]
        exact hlab 2)

/-- Tree 2's level-one node `[0, 0]` is the level-one node over the
first leaf list `[0, …, 7]`. -/
theorem schedTreeVar_two_atPath_pair :
    (schedTreeVar 2).atPath [0, 0] = some (levelOne [0, 1, 2, 3, 4, 5, 6, 7]) := by
  rw [schedTree_atPath_pair 2 _ (by decide)]
  rfl

/-- The scheduled variant `k` has exactly `k + 3` non-root successor
positions: the root's child `[0]` and the `k + 2` positions `[0, j]`. -/
theorem schedTreeVar_succPositions_card (k : ℕ) :
    ((schedTreeVar k).succPositions.filter (fun r => r ≠ [])).card = k + 3 := by
  show ((schedTree k (0 :: List.replicate (k + 2) 0)).succPositions.filter
    (fun r => r ≠ [])).card = k + 3
  rw [schedTree_succPositions]
  have hinj : Function.Injective (fun j => [0, j]) := by
    intro a b hab
    simpa using hab
  have hfilter : ((Finset.range (schedLeafLists (roomCounts k (0 :: List.replicate (k + 2) 0))).length).image (fun j => [0, j])).filter (fun r => r ≠ []) =
      (Finset.range (schedLeafLists (roomCounts k (0 :: List.replicate (k + 2) 0))).length).image (fun j => [0, j]) := by
    apply Finset.filter_true_of_mem
    intro r hr
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr
    simp
  have hcard : ((Finset.range (schedLeafLists (roomCounts k (0 :: List.replicate (k + 2) 0))).length).image (fun j => [0, j])).card =
      (schedLeafLists (roomCounts k (0 :: List.replicate (k + 2) 0))).length := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  rw [Finset.filter_insert, if_neg (by simp : ¬ ([] : List ℕ) ≠ []),
    Finset.filter_insert, if_pos (by simp : ([0] : List ℕ) ≠ []),
    Finset.card_insert_of_notMem, hfilter, hcard,
    schedTree_leafLists_length (schedTreeVar_len k)]
  intro hmem
  rw [Finset.mem_filter] at hmem
  obtain ⟨j, -, h⟩ := Finset.mem_image.mp hmem.1
  simp at h

/-- A build state on the scheduled variant `k` has at most `k + 3`
created focus positions. -/
theorem BuildState.createdSuccCount_le_schedTreeVar (B : BuildState) (k : ℕ) :
    B.createdSuccCount (schedTreeVar k) ≤ k + 3 := by
  have hle : B.createdSuccCount (schedTreeVar k) ≤
      ((schedTreeVar k).succPositions.filter (fun r => r ≠ [])).card := by
    show ((schedTreeVar k).succPositions.filter (fun r => r ≠ [] ∧ r ∈ B.created)).card
        ≤ ((schedTreeVar k).succPositions.filter (fun r => r ≠ [])).card
    apply Finset.card_le_card
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, hr.2.1⟩
  exact hle.trans (le_of_eq (schedTreeVar_succPositions_card k))

/-- At most twelve focus positions are ever created along any balanced
chain from the scheduled triple: `3 + 4 + 5`. -/
theorem ThreeIterState.countFocusCreated_le_twelve {G : ThreeIterState}
    (htree : ∀ i, (G.trees i).region.tree = schedTreeVar i.val) :
    G.countFocusCreated ≤ 12 := by
  simp only [ThreeIterState.countFocusCreated, Fin.sum_univ_three]
  have h0 : (G.trees 0).build.createdSuccCount (G.trees 0).region.tree ≤ 3 := by
    rw [htree 0]
    exact BuildState.createdSuccCount_le_schedTreeVar _ 0
  have h1 : (G.trees 1).build.createdSuccCount (G.trees 1).region.tree ≤ 4 := by
    rw [htree 1]
    exact BuildState.createdSuccCount_le_schedTreeVar _ 1
  have h2 : (G.trees 2).build.createdSuccCount (G.trees 2).region.tree ≤ 5 := by
    rw [htree 2]
    exact BuildState.createdSuccCount_le_schedTreeVar _ 2
  omega

/-- In a complete state over the scheduled triple, at least eight leaf
positions of tree 2 are created: pending is empty, so every created
node has quota `0`, and `TreeLinked` plus `nextSlot` force each
successor slot to be created in turn — the root's child `[0]`, then
`[0, 0]`, then all eight leaves `[0, 0, k]`. -/
theorem ThreeIterState.complete_leafCreated_ge_eight {G : ThreeIterState}
    (hG : G.ThreeInv) (hcomp : G.Complete)
    (htree : ∀ i, (G.trees i).region.tree = schedTreeVar i.val)
    (hroot : [] ∈ (G.trees 2).build.created) :
    8 ≤ G.countLeafCreated := by
  classical
  obtain ⟨hWF, hstrong, hSI, hPos, hExact, hLink, hPre, hChild, hData⟩ := hG.1 2
  have htree2 : (G.trees 2).region.tree = schedTreeVar 2 := htree 2
  have htrack : (G.trees 2).play.TracksBuild (G.trees 2).build :=
    PlayState.tracksBuild_of_posEntries hPos
  have hpend : (G.trees 2).build.pending = ∅ :=
    PlayState.no_pending_of_complete_of_tracksBuild _ _ htrack (hcomp 2)
  have hquota : ∀ p ∈ (G.trees 2).build.created, (G.trees 2).build.quota p = 0 := by
    intro p hp
    by_contra hpos
    have hpos' : 0 < (G.trees 2).build.quota p := Nat.pos_of_ne_zero hpos
    have hmem : p ++ [(G.trees 2).build.nextSlot p] ∈ (G.trees 2).build.pending :=
      BuildState.mem_pending.mpr ⟨p, hp, hpos', rfl⟩
    rw [hpend] at hmem
    exact Finset.notMem_empty _ hmem
  have hchild0 : (schedTreeVar 2).children.length = 1 := by
    show (levelThree [schedLeafLists (roomCounts 2 (0 :: List.replicate (2 + 2) 0))]).children.length = 1
    simp [children_length_levelThree]
  have hchild1 : (levelTwo (schedLeafLists (roomCounts 2 (0 :: List.replicate (2 + 2) 0)))).children.length = 4 := by
    rw [children_length_levelTwo, schedTree_leafLists_length (schedTreeVar_len 2)]
  have hq0 : (G.trees 2).build.quota [] = 0 := hquota [] hroot
  obtain ⟨n0, hat0, hlen0⟩ := hLink [] hroot
  rw [htree2, WTree.atPath_nil] at hat0
  obtain rfl : schedTreeVar 2 = n0 := Option.some.inj hat0
  rw [hchild0, hq0] at hlen0
  have hns0 : (G.trees 2).build.nextSlot [] = 1 := by omega
  have hmem0 : [0] ∈ (G.trees 2).build.created := by
    have h := (G.trees 2).build.nextSlot_mem_of_lt (p := [])
      (by omega : (0 : ℕ) < (G.trees 2).build.nextSlot [])
    simpa using h
  have hq1 : (G.trees 2).build.quota [0] = 0 := hquota [0] hmem0
  obtain ⟨n1, hat1, hlen1⟩ := hLink [0] hmem0
  rw [htree2] at hat1
  rw [schedTree_atPath_zero 2 _] at hat1
  obtain rfl : levelTwo (schedLeafLists (roomCounts 2 (0 :: List.replicate (2 + 2) 0))) = n1 :=
    Option.some.inj hat1
  rw [hchild1, hq1] at hlen1
  have hns1 : (G.trees 2).build.nextSlot [0] = 4 := by omega
  have hmem00 : [0, 0] ∈ (G.trees 2).build.created := by
    have h := (G.trees 2).build.nextSlot_mem_of_lt (p := [0])
      (by omega : (0 : ℕ) < (G.trees 2).build.nextSlot [0])
    simpa using h
  have hq2 : (G.trees 2).build.quota [0, 0] = 0 := hquota [0, 0] hmem00
  obtain ⟨n2, hat2, hlen2⟩ := hLink [0, 0] hmem00
  rw [htree2] at hat2
  rw [schedTreeVar_two_atPath_pair] at hat2
  obtain rfl : levelOne [0, 1, 2, 3, 4, 5, 6, 7] = n2 := Option.some.inj hat2
  have hchild2 : (levelOne [0, 1, 2, 3, 4, 5, 6, 7]).children.length = 8 := rfl
  rw [hchild2, hq2] at hlen2
  have hns2 : (G.trees 2).build.nextSlot [0, 0] = 8 := by omega
  have hleaves : ∀ k < 8, [0, 0, k] ∈ (G.trees 2).build.created := by
    intro k hk
    have h := (G.trees 2).build.nextSlot_mem_of_lt (p := [0, 0])
      (by omega : k < (G.trees 2).build.nextSlot [0, 0])
    simpa using h
  have hleafAt : ∀ k < 8, ∃ v, (G.trees 2).region.tree.atPath [0, 0, k] =
      some (WTree.node 0 (some v) []) := by
    intro k hk
    have hat00 : (G.trees 2).region.tree.atPath [0, 0] =
        some (levelOne [0, 1, 2, 3, 4, 5, 6, 7]) := by
      rw [htree2]; exact schedTreeVar_two_atPath_pair
    obtain ⟨n, hn⟩ := WTree.atPath_snoc_some_of_lt hat00 (by
      show k < (levelOne [0, 1, 2, 3, 4, 5, 6, 7]).children.length
      rw [children_length_levelOne]
      exact hk)
    have hmem : n ∈ (levelOne [0, 1, 2, 3, 4, 5, 6, 7]).children :=
      WTree.mem_children_of_atPath_snoc hat00 hn
    rw [children_levelOne] at hmem
    obtain ⟨v, -, hv⟩ := List.mem_map.mp hmem
    exact ⟨v, by rw [hv]; exact hn⟩
  have hsub : (Finset.range 8).image (fun k => [0, 0, k]) ⊆
      (G.trees 2).build.created.filter (fun q =>
        ∃ n, (G.trees 2).region.tree.atPath q = some n ∧ n.label = 0) := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter]
    refine ⟨hleaves k hk, ?_⟩
    obtain ⟨v, hv⟩ := hleafAt k hk
    exact ⟨WTree.node 0 (some v) [], hv, rfl⟩
  have hinj : Function.Injective (fun k => [0, 0, k]) := by
    intro a b hab
    simpa using hab
  have hcard : ((Finset.range 8).image (fun k => [0, 0, k])).card = 8 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hle : 8 ≤ ((G.trees 2).build.created.filter (fun q =>
      ∃ n, (G.trees 2).region.tree.atPath q = some n ∧ n.label = 0)).card :=
    hcard ▸ Finset.card_le_card hsub
  have hge : (G.trees 2).build.createdLeafCount (G.trees 2).region.tree ≥ 8 := by
    show 8 ≤ ((G.trees 2).build.created.filter (fun q =>
      ∃ n, (G.trees 2).region.tree.atPath q = some n ∧ n.label = 0)).card
    exact hle
  simp only [ThreeIterState.countLeafCreated, Fin.sum_univ_three]
  omega

/-- No balanced chain from the scheduled initial state reaches a
complete state — the counting obstruction. The chain would need at
least eight rounds to create tree 2's eight leaves, but at most six
rounds can pass before the twelve focus positions run out. -/
theorem no_balancedChain_to_complete_schedTriple
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund) :
    ∀ (T : SigmaGenTable), ¬ ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.BalancedChain T T' (schedTripleInitial fund hfund) G' ∧
        G'.Complete := by
  rintro T ⟨T', G', hchain, hcomp⟩
  obtain ⟨n, hF, hL⟩ := ThreeIterState.countChain hchain
  have htree : ∀ i, (G'.trees i).region.tree = schedTreeVar i.val := by
    intro i
    rw [ThreeIterState.balancedChain_region_tree hchain i]
    exact schedTripleInitial_trees_region_tree hfund i
  have hroot : [] ∈ (G'.trees 2).build.created :=
    ThreeIterState.root_mem_created_of_balancedChain hchain 2 (by
      rw [schedTripleInitial_trees_created hfund 2]
      exact Finset.mem_singleton_self [])
  have hF0 : (schedTripleInitial fund hfund).countFocusCreated = 0 :=
    ThreeIterState.countFocusCreated_schedTripleInitial hfund
  have hL0 : (schedTripleInitial fund hfund).countLeafCreated = 0 :=
    ThreeIterState.countLeafCreated_schedTripleInitial hfund
  have hFle : G'.countFocusCreated ≤ 12 :=
    ThreeIterState.countFocusCreated_le_twelve htree
  have hGinv : G'.ThreeInv :=
    ThreeIterState.balancedChain_threeInv hchain (schedTripleInitial_threeInv hfund)
  have hge8 : 8 ≤ G'.countLeafCreated :=
    ThreeIterState.complete_leafCreated_ge_eight hGinv hcomp htree hroot
  omega

/-- The bound-respecting oracle is false on the scheduled triple, by
counting: the constantly silent strategy is bound-respecting, so the
conditional theorem would produce a balanced chain to a complete
state, which the counting obstruction forbids. -/
theorem schedTriple_boundRespecting_oracle_false_of_counting
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund) :
    ¬ (∀ (T : SigmaGenTable), T.σ.BoundRespecting → ∀ (G : ThreeIterState),
      G.ThreeInv → ¬ G.Complete →
      ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.BalancedRound T T' G G' ∧ G'.ThreeInv ∧ T'.σ.BoundRespecting) := by
  intro horacle
  obtain ⟨T', G', hchain, hcomp, -⟩ :=
    ThreeIterState.exists_balancedChain_to_complete_of_boundRespecting horacle
      ⟨fun _ => (false, 0), schedTripleTab⟩ boundRespecting_const_false
      (schedTripleInitial fund hfund) (schedTripleInitial_threeInv hfund)
  exact no_balancedChain_to_complete_schedTriple hfund _
    ⟨T', G', hchain, hcomp⟩

end CountingObstruction

section LeafRounds

/- The (A′) leaf-round discipline (2026-12-07 12:xx round, brick 7 part 7
step 2): the counting obstruction (section `CountingObstruction`) kills
the balanced-round discipline as a route to a complete state — each
balanced round takes at least two focus steps and at most one leaf step,
so at most six rounds pass before the twelve focus positions run out,
creating at most six leaves against the eight a complete state needs.
The fix is a second round kind in which all three trees leaf-step in
one round, with a single combined σ-refinement at the round-boundary
prefixes, preserving the +2-per-play length accounting (each pair play
is touched by exactly its two trees' leaf steps, as in a balanced
round). Mixed chains interleave balanced rounds and leaf rounds; the
count-first check is `mixedChainCounted_complete_needs_leafRound`
below: any mixed chain from the scheduled initial state to a complete
state uses at most six balanced rounds and at least one leaf round —
and the numbers (6, 1) are arithmetically feasible (`2 * 6 = 12`
focus positions, `6 + 3 * 1 = 9 ≥ 8` leaves), so the counting
obstruction no longer blocks the route. What the counting does NOT
supply is the steps themselves: whether a leaf round exists from a
given state (designated leaves, freshness, room) is the next phase
(first round + chain compatibility on the scheduled triple), as is the
triple synchronisation (equal level-two successor counts, WLT carried
by the lex order of the leaf lists, equal total leaf counts).

Design notes:
* The refinement cannot be the per-step `refineSilent` of `TableStep`:
  after the first tree's leaf step, one pair play is already one round
  longer, so a second refinement at the (possibly coincident) boundary
  play would break the already-recorded rounds' σ-following in the
  all-silent case — the boundary play is then a strict prefix of the
  extended play. Instead σ is refined ONCE, before any step, at the
  three boundary plays and at every extension of them by one or two
  leaf rounds (`refineSilentLeaf`); at the boundary all plays have
  equal length, so no refined point is a strict prefix of any current
  play and the refinement preserves following by length alone.
* A leaf step appends `leafRound n` with the stepping tree's own
  terminal value `n`, so the one-round extensions are quantified over
  all `n`; the two-round extensions cover the play shared by the first
  two stepping trees, which has two rounds appended before the third
  step. Refining at the two-round extensions is harmless for following
  (they are never strict prefixes of a boundary play) and makes the
  third step's silence uniform — no case analysis on which tree of the
  pair stepped first.
* The leaf round keeps the table's template fixed and only refines
  its σ; the three leaf steps themselves are table-fixed steps
  (`StepLeafAt`). -/

open Classical in
/-- The combined σ-refinement at a round boundary: σ silenced at the
three boundary pair plays and at every extension of them by one or two
leaf rounds. The refinement only ever answers `(false, 0)` at the
refined prefixes and agrees with σ everywhere else. -/
noncomputable def ArchitectStrategy.refineSilentLeaf (σ : ArchitectStrategy)
    (ps : Fin 3 → GamePlay) : ArchitectStrategy :=
  fun p => if (∃ k, p = ps k) ∨ (∃ k n, p = ps k ++ [leafRound n]) ∨
      (∃ k n₁ n₂, p = ps k ++ [leafRound n₁, leafRound n₂])
    then (false, 0) else σ p

/-- The combined refinement is silent at every boundary play. -/
theorem ArchitectStrategy.refineSilentLeaf_apply_boundary {σ : ArchitectStrategy}
    {ps : Fin 3 → GamePlay} (k : Fin 3) :
    σ.refineSilentLeaf ps (ps k) = (false, 0) := by
  unfold ArchitectStrategy.refineSilentLeaf
  rw [if_pos (Or.inl ⟨k, rfl⟩)]

/-- The combined refinement is silent at every one-leaf-round extension
of a boundary play. -/
theorem ArchitectStrategy.refineSilentLeaf_apply_ext {σ : ArchitectStrategy}
    {ps : Fin 3 → GamePlay} (k : Fin 3) (n : ℕ) :
    σ.refineSilentLeaf ps (ps k ++ [leafRound n]) = (false, 0) := by
  unfold ArchitectStrategy.refineSilentLeaf
  rw [if_pos (Or.inr (Or.inl ⟨k, n, rfl⟩))]

/-- The combined refinement is silent at every two-leaf-round extension
of a boundary play. -/
theorem ArchitectStrategy.refineSilentLeaf_apply_ext₂ {σ : ArchitectStrategy}
    {ps : Fin 3 → GamePlay} (k : Fin 3) (n₁ n₂ : ℕ) :
    σ.refineSilentLeaf ps (ps k ++ [leafRound n₁, leafRound n₂]) = (false, 0) := by
  unfold ArchitectStrategy.refineSilentLeaf
  rw [if_pos (Or.inr (Or.inr ⟨k, n₁, n₂, rfl⟩))]

/-- The combined refinement agrees with σ away from the boundary plays
and their one- and two-leaf-round extensions. -/
theorem ArchitectStrategy.refineSilentLeaf_apply_of_ne {σ : ArchitectStrategy}
    {ps : Fin 3 → GamePlay} {p : GamePlay}
    (h₁ : ∀ k, p ≠ ps k)
    (h₂ : ∀ k n, p ≠ ps k ++ [leafRound n])
    (h₃ : ∀ k n₁ n₂, p ≠ ps k ++ [leafRound n₁, leafRound n₂]) :
    σ.refineSilentLeaf ps p = σ p := by
  have hneg : ¬ ((∃ k, p = ps k) ∨ (∃ k n, p = ps k ++ [leafRound n]) ∨
      (∃ k n₁ n₂, p = ps k ++ [leafRound n₁, leafRound n₂])) := by
    rintro (⟨k, hk⟩ | ⟨k, n, hk⟩ | ⟨k, n₁, n₂, hk⟩)
    · exact h₁ k hk
    · exact h₂ k n hk
    · exact h₃ k n₁ n₂ hk
  unfold ArchitectStrategy.refineSilentLeaf
  rw [if_neg hneg]

/-- Refining σ at the boundary plays (and their leaf-round extensions)
preserves following of a play, when every boundary play has the same
length as the play: no refined point is a strict prefix of the play —
a strict prefix is strictly shorter, while the refined points have
length `L`, `L + 1` or `L + 2`. -/
theorem GamePlay.follows_refineSilentLeaf {σ : ArchitectStrategy}
    {ps : Fin 3 → GamePlay} {p : GamePlay}
    (h : GamePlay.Follows σ p)
    (hlen : ∀ k, (ps k).length = p.length) :
    GamePlay.Follows (σ.refineSilentLeaf ps) p := by
  intro i hi
  have htake : (p.take i).length = i := by
    rw [List.length_take]
    exact min_eq_left hi.le
  have hne : σ.refineSilentLeaf ps (p.take i) = σ (p.take i) := by
    apply ArchitectStrategy.refineSilentLeaf_apply_of_ne
    · intro k hk
      have hl := congrArg List.length hk
      rw [htake, hlen k] at hl
      omega
    · intro k n hk
      have hl := congrArg List.length hk
      rw [htake, List.length_append, List.length_singleton, hlen k] at hl
      omega
    · intro k n₁ n₂ hk
      have hl := congrArg List.length hk
      have hlen2 : (ps k ++ [leafRound n₁, leafRound n₂]).length = p.length + 2 := by
        rw [List.length_append, hlen k]
        rfl
      rw [htake, hlen2] at hl
      omega
  rw [hne]
  exact h i hi

/-- The combined refinement preserves bound-respecting: it only ever
answers `(false, 0)` at the refined prefixes and agrees with σ
everywhere else. -/
theorem ArchitectStrategy.boundRespecting_refineSilentLeaf {σ : ArchitectStrategy}
    (hσ : σ.BoundRespecting) (ps : Fin 3 → GamePlay) :
    (σ.refineSilentLeaf ps).BoundRespecting := by
  intro p hp
  by_cases h : (∃ k, p = ps k) ∨ (∃ k n, p = ps k ++ [leafRound n]) ∨
      (∃ k n₁ n₂, p = ps k ++ [leafRound n₁, leafRound n₂])
  · have h0 : σ.refineSilentLeaf ps p = (false, 0) := by
      unfold ArchitectStrategy.refineSilentLeaf
      rw [if_pos h]
    rw [h0] at hp
    simp at hp
  · rw [ArchitectStrategy.refineSilentLeaf_apply_of_ne
      (fun k hk => h (Or.inl ⟨k, hk⟩))
      (fun k n hk => h (Or.inr (Or.inl ⟨k, n, hk⟩)))
      (fun k n₁ n₂ hk => h (Or.inr (Or.inr ⟨k, n₁, n₂, hk⟩)))] at hp ⊢
    exact hσ p hp

/-- One leaf step of the three-tree iteration at a specified tree `t`,
with the table held fixed: the leaf round is silent, so the step needs
no table data — the σ-refinement for the round is made once, at the
round boundary, not per step (see `LeafRound`). -/
def ThreeIterState.StepLeafAt (G G' : ThreeIterState) (t : Fin 3) : Prop :=
  ∃ p n nq, ∃ (hG : G.ThreeInv) (hfresh : G.bound < n),
    IterState.LeafStep (G.trees t) ((G.trees t).leafStep p n nq) ∧
    G' = G.stepLeaf t p n nq hG hfresh

/-- A tree-indexed fixed-table leaf step preserves the three-tree
invariants. -/
theorem ThreeIterState.stepLeafAt_threeInv {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepLeafAt G G' t) : G'.ThreeInv := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  exact ThreeIterState.stepLeaf_threeInv hstep

/-- A tree-indexed fixed-table leaf step keeps the ambient tree of
every tree. -/
theorem ThreeIterState.stepLeafAt_region_tree {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepLeafAt G G' t) (i : Fin 3) :
    (G'.trees i).region.tree = (G.trees i).region.tree := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  exact ThreeIterState.stepLeaf_region_tree G t p n nq hG hfresh i

/-- A tree-indexed fixed-table leaf step keeps the fundamental sequence
of every tree. -/
theorem ThreeIterState.stepLeafAt_fund {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepLeafAt G G' t) (i : Fin 3) :
    (G'.trees i).fund = (G.trees i).fund := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  exact ThreeIterState.stepLeaf_fund G t p n nq hG hfresh i

/-- A tree-indexed fixed-table leaf step appends one round to each of
the two pair plays through `t` and leaves the third play untouched. -/
theorem ThreeIterState.stepLeafAt_plays_length {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepLeafAt G G' t) (k : Fin 3) :
    (G'.plays k).length =
      (G.plays k).length +
        (if k = treeGamePair t 0 ∨ k = treeGamePair t 1 then 1 else 0) := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  rw [ThreeIterState.stepLeaf_plays]
  by_cases hk1 : k = treeGamePair t 0
  · rw [if_pos hk1, if_pos (Or.inl hk1)]
    simp
  · by_cases hk2 : k = treeGamePair t 1
    · rw [if_neg hk1, if_pos hk2, if_pos (Or.inr hk2)]
      simp
    · rw [if_neg hk1, if_neg hk2, if_neg (not_or.mpr ⟨hk1, hk2⟩)]
      simp

/-- A tree-indexed fixed-table leaf step keeps every pair play
σ-following, when σ prescribes the silent move `(false, 0)` on the
two pair prefixes through the stepping tree. -/
theorem ThreeIterState.stepLeafAt_follows {σ : ArchitectStrategy}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepLeafAt G G' t)
    (hfol : ∀ k, GamePlay.Follows σ (G.plays k))
    (hleaf : σ (G.plays (treeGamePair t 0)) = (false, 0) ∧
      σ (G.plays (treeGamePair t 1)) = (false, 0)) :
    ∀ k, GamePlay.Follows σ (G'.plays k) := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  exact ThreeIterState.stepLeaf_follows hfol hleaf

/-- A tree-indexed fixed-table leaf step strictly decreases the total
Φ. -/
theorem ThreeIterState.stepLeafAt_totalPhi_decrease {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepLeafAt G G' t) :
    Multiset.IsDershowitzMannaLT G'.totalPhi G.totalPhi := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  exact ThreeIterState.stepLeaf_totalPhi_decrease hstep

/-- A tree-indexed fixed-table leaf step creates no focus position. -/
theorem ThreeIterState.countFocusCreated_stepLeafAt {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepLeafAt G G' t) :
    G'.countFocusCreated = G.countFocusCreated := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  exact ThreeIterState.countFocusCreated_stepLeaf hstep

/-- A tree-indexed fixed-table leaf step creates one more leaf
position. -/
theorem ThreeIterState.countLeafCreated_stepLeafAt {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepLeafAt G G' t) :
    G'.countLeafCreated = G.countLeafCreated + 1 := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  exact ThreeIterState.countLeafCreated_stepLeaf hstep

/-- A tree-indexed fixed-table leaf step only grows every tree's
created set. -/
theorem ThreeIterState.created_subset_stepLeafAt {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepLeafAt G G' t) (i : Fin 3) :
    (G.trees i).build.created ⊆ (G'.trees i).build.created := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  by_cases hi : i = t
  · subst hi
    rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build]
    exact Finset.subset_insert _ _
  · rw [ThreeIterState.stepLeaf_build_of_ne hi]

/-- After one fixed-table leaf step, each pair play is the old play or
the old play extended by one leaf round. -/
theorem ThreeIterState.stepLeafAt_plays_shape {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepLeafAt G G' t) (k : Fin 3) :
    G'.plays k = G.plays k ∨
      (∃ n, G'.plays k = G.plays k ++ [leafRound n]) := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  rw [ThreeIterState.stepLeaf_plays]
  by_cases hk1 : k = treeGamePair t 0
  · rw [if_pos hk1]
    exact Or.inr ⟨n, rfl⟩
  · by_cases hk2 : k = treeGamePair t 1
    · rw [if_neg hk1, if_pos hk2]
      exact Or.inr ⟨n, rfl⟩
    · rw [if_neg hk1, if_neg hk2]
      exact Or.inl rfl

/-- One leaf round of the three-tree iteration: three fixed-table leaf
steps, one per tree, in any order — with a single combined
σ-refinement made once, at the round-boundary prefixes, before any
step (`refineSilentLeaf`). The table's template is unchanged; only
its σ is refined. This is the (A′) round kind that repairs the
counting obstruction: it creates three leaves and no focus position,
against a balanced round's at most one leaf and at least two focus
steps. -/
def ThreeIterState.LeafRound (T T' : SigmaGenTable) (G G' : ThreeIterState) :
    Prop :=
  ∃ (t₁ t₂ t₃ : Fin 3) (G₁ G₂ : ThreeIterState),
    t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
    T' = ⟨T.σ.refineSilentLeaf (fun k => G.plays k), T.tab⟩ ∧
    ThreeIterState.StepLeafAt G G₁ t₁ ∧
    ThreeIterState.StepLeafAt G₁ G₂ t₂ ∧
    ThreeIterState.StepLeafAt G₂ G' t₃

/-- A leaf round appends exactly two rounds to every pair play: each
play is touched by precisely the two leaf steps of its two trees. -/
theorem ThreeIterState.leafRound_plays_length {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.LeafRound T T' G G')
    (k : Fin 3) :
    (G'.plays k).length = (G.plays k).length + 2 := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, h₁₂, h₁₃, h₂₃, hT', hstep₁, hstep₂, hstep₃⟩ := h
  rw [ThreeIterState.stepLeafAt_plays_length hstep₃,
    ThreeIterState.stepLeafAt_plays_length hstep₂,
    ThreeIterState.stepLeafAt_plays_length hstep₁]
  have hcount := touched_count_eq_two h₁₂ h₁₃ h₂₃ k
  omega

/-- A leaf round preserves the three-tree invariants. -/
theorem ThreeIterState.leafRound_threeInv {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.LeafRound T T' G G') :
    G'.ThreeInv := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, -, -, -, -, hstep₁, hstep₂, hstep₃⟩ := h
  exact ThreeIterState.stepLeafAt_threeInv hstep₃

/-- A leaf round keeps the ambient tree of every tree. -/
theorem ThreeIterState.leafRound_region_tree {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.LeafRound T T' G G') (i : Fin 3) :
    (G'.trees i).region.tree = (G.trees i).region.tree := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, -, -, -, -, hstep₁, hstep₂, hstep₃⟩ := h
  rw [ThreeIterState.stepLeafAt_region_tree hstep₃,
    ThreeIterState.stepLeafAt_region_tree hstep₂,
    ThreeIterState.stepLeafAt_region_tree hstep₁]

/-- A leaf round keeps the fundamental sequence of every tree. -/
theorem ThreeIterState.leafRound_fund {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.LeafRound T T' G G') (i : Fin 3) :
    (G'.trees i).fund = (G.trees i).fund := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, -, -, -, -, hstep₁, hstep₂, hstep₃⟩ := h
  rw [ThreeIterState.stepLeafAt_fund hstep₃,
    ThreeIterState.stepLeafAt_fund hstep₂,
    ThreeIterState.stepLeafAt_fund hstep₁]

/-- A leaf round strictly decreases the total Φ: each of its three
leaf steps does. -/
theorem ThreeIterState.leafRound_totalPhi_decrease {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.LeafRound T T' G G') :
    Multiset.IsDershowitzMannaLT G'.totalPhi G.totalPhi := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, -, -, -, -, hstep₁, hstep₂, hstep₃⟩ := h
  exact (ThreeIterState.stepLeafAt_totalPhi_decrease hstep₃).trans
    ((ThreeIterState.stepLeafAt_totalPhi_decrease hstep₂).trans
      (ThreeIterState.stepLeafAt_totalPhi_decrease hstep₁))

/-- A leaf round preserves bound-respecting: its only σ change is the
combined refinement, which preserves it. -/
theorem ThreeIterState.leafRound_boundRespecting {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.LeafRound T T' G G')
    (hσ : T.σ.BoundRespecting) : T'.σ.BoundRespecting := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, -, -, -, hT', -, -, -⟩ := h
  subst hT'
  exact ArchitectStrategy.boundRespecting_refineSilentLeaf hσ _

/-- A leaf round creates no focus position. -/
theorem ThreeIterState.countFocusCreated_leafRound {T T' : SigmaGenTable}
    {G G' : ThreeIterState}
    (h : ThreeIterState.LeafRound T T' G G') :
    G'.countFocusCreated = G.countFocusCreated := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, -, -, -, -, hstep₁, hstep₂, hstep₃⟩ := h
  rw [ThreeIterState.countFocusCreated_stepLeafAt hstep₃,
    ThreeIterState.countFocusCreated_stepLeafAt hstep₂,
    ThreeIterState.countFocusCreated_stepLeafAt hstep₁]

/-- A leaf round creates exactly three leaf positions, one per tree. -/
theorem ThreeIterState.countLeafCreated_leafRound {T T' : SigmaGenTable}
    {G G' : ThreeIterState}
    (h : ThreeIterState.LeafRound T T' G G') :
    G'.countLeafCreated = G.countLeafCreated + 3 := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, -, -, -, -, hstep₁, hstep₂, hstep₃⟩ := h
  rw [ThreeIterState.countLeafCreated_stepLeafAt hstep₃,
    ThreeIterState.countLeafCreated_stepLeafAt hstep₂,
    ThreeIterState.countLeafCreated_stepLeafAt hstep₁]

/-- A leaf round only grows every tree's created set. -/
theorem ThreeIterState.created_subset_leafRound {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.LeafRound T T' G G') (i : Fin 3) :
    (G.trees i).build.created ⊆ (G'.trees i).build.created := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, -, -, -, -, hstep₁, hstep₂, hstep₃⟩ := h
  exact (ThreeIterState.created_subset_stepLeafAt hstep₁ i).trans
    ((ThreeIterState.created_subset_stepLeafAt hstep₂ i).trans
      (ThreeIterState.created_subset_stepLeafAt hstep₃ i))

/-- A leaf round keeps every pair play following the (refined) table's
σ, when the plays follow the old σ and the round starts with equal
pair-play lengths: the combined refinement is made once at the
boundary, where equal lengths make it following-preserving, and each
of the three leaf steps then finds the refined σ silent at its two
current prefixes — the boundary plays, their one-leaf-round
extensions, or (for the third step) their two-leaf-round extensions. -/
theorem ThreeIterState.leafRound_follows {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.LeafRound T T' G G')
    (hfol : ∀ k, GamePlay.Follows T.σ (G.plays k))
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    ∀ k, GamePlay.Follows T'.σ (G'.plays k) := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, -, -, -, hT', hstep₁, hstep₂, hstep₃⟩ := h
  subst hT'
  -- Step 0: the boundary plays follow the refined σ.
  have hfol0 : ∀ k, GamePlay.Follows
      (T.σ.refineSilentLeaf (fun k => G.plays k)) (G.plays k) := by
    intro k
    exact GamePlay.follows_refineSilentLeaf (hfol k) (fun j => hlen j k)
  -- Silence at the boundary plays.
  have hsil0 : ∀ k, T.σ.refineSilentLeaf (fun k => G.plays k) (G.plays k) =
      (false, 0) := fun k =>
    ArchitectStrategy.refineSilentLeaf_apply_boundary k
  -- Step 1: the first leaf step.
  have hfol1 : ∀ k, GamePlay.Follows
      (T.σ.refineSilentLeaf (fun k => G.plays k)) (G₁.plays k) :=
    ThreeIterState.stepLeafAt_follows hstep₁ hfol0 ⟨hsil0 _, hsil0 _⟩
  -- Silence at the plays after one leaf step: boundary or one
  -- extension.
  have hsil1 : ∀ k, T.σ.refineSilentLeaf (fun k => G.plays k) (G₁.plays k) =
      (false, 0) := by
    intro k
    rcases ThreeIterState.stepLeafAt_plays_shape hstep₁ k with hshape | ⟨n, hshape⟩
    · rw [hshape]
      exact hsil0 k
    · rw [hshape]
      exact ArchitectStrategy.refineSilentLeaf_apply_ext k n
  -- Step 2: the second leaf step.
  have hfol2 : ∀ k, GamePlay.Follows
      (T.σ.refineSilentLeaf (fun k => G.plays k)) (G₂.plays k) :=
    ThreeIterState.stepLeafAt_follows hstep₂ hfol1 ⟨hsil1 _, hsil1 _⟩
  -- Silence at the plays after two leaf steps: boundary, one
  -- extension, or two extensions.
  have hsil2 : ∀ k, T.σ.refineSilentLeaf (fun k => G.plays k) (G₂.plays k) =
      (false, 0) := by
    intro k
    rcases ThreeIterState.stepLeafAt_plays_shape hstep₂ k with h2 | ⟨n₂, h2⟩
    · rcases ThreeIterState.stepLeafAt_plays_shape hstep₁ k with h1 | ⟨n₁, h1⟩
      · rw [h2, h1]
        exact hsil0 k
      · rw [h2, h1]
        exact ArchitectStrategy.refineSilentLeaf_apply_ext k n₁
    · rcases ThreeIterState.stepLeafAt_plays_shape hstep₁ k with h1 | ⟨n₁, h1⟩
      · rw [h2, h1]
        exact ArchitectStrategy.refineSilentLeaf_apply_ext k n₂
      · rw [h2, h1, List.append_assoc]
        show T.σ.refineSilentLeaf (fun k => G.plays k)
            (G.plays k ++ [leafRound n₁, leafRound n₂]) = (false, 0)
        exact ArchitectStrategy.refineSilentLeaf_apply_ext₂ k n₁ n₂
  -- Step 3: the third leaf step.
  exact ThreeIterState.stepLeafAt_follows hstep₃ hfol2 ⟨hsil2 _, hsil2 _⟩

/-- One mixed round of the three-tree iteration: a balanced round or a
leaf round. -/
def ThreeIterState.MixedRound (T T' : SigmaGenTable) (G G' : ThreeIterState) :
    Prop :=
  ThreeIterState.BalancedRound T T' G G' ∨ ThreeIterState.LeafRound T T' G G'

/-- A mixed round appends exactly two rounds to every pair play. -/
theorem ThreeIterState.mixedRound_plays_length {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedRound T T' G G')
    (k : Fin 3) :
    (G'.plays k).length = (G.plays k).length + 2 := by
  rcases h with hbal | hleaf
  · exact ThreeIterState.balancedRound_plays_length hbal k
  · exact ThreeIterState.leafRound_plays_length hleaf k

/-- A mixed round preserves the three-tree invariants. -/
theorem ThreeIterState.mixedRound_threeInv {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedRound T T' G G') :
    G'.ThreeInv := by
  rcases h with hbal | hleaf
  · exact ThreeIterState.balancedRound_threeInv hbal
  · exact ThreeIterState.leafRound_threeInv hleaf

/-- A mixed round keeps the ambient tree of every tree. -/
theorem ThreeIterState.mixedRound_region_tree {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedRound T T' G G') (i : Fin 3) :
    (G'.trees i).region.tree = (G.trees i).region.tree := by
  rcases h with hbal | hleaf
  · exact ThreeIterState.balancedRound_region_tree hbal i
  · exact ThreeIterState.leafRound_region_tree hleaf i

/-- A mixed round keeps the fundamental sequence of every tree. -/
theorem ThreeIterState.mixedRound_fund {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedRound T T' G G') (i : Fin 3) :
    (G'.trees i).fund = (G.trees i).fund := by
  rcases h with hbal | hleaf
  · exact ThreeIterState.balancedRound_fund hbal i
  · exact ThreeIterState.leafRound_fund hleaf i

/-- A mixed round preserves equal pair-play lengths. -/
theorem ThreeIterState.mixedRound_length_eq {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedRound T T' G G')
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    ∀ k₁ k₂ : Fin 3, (G'.plays k₁).length = (G'.plays k₂).length := by
  intro k₁ k₂
  rw [ThreeIterState.mixedRound_plays_length h,
    ThreeIterState.mixedRound_plays_length h, hlen k₁ k₂]

/-- A mixed round ends separated, when it starts with equal pair-play
lengths. -/
theorem ThreeIterState.mixedRound_separated {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedRound T T' G G')
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    G'.Separated :=
  ThreeIterState.prefix_sep_of_plays_length_eq
    (ThreeIterState.mixedRound_length_eq h hlen)

/-- A mixed round keeps every pair play following the (possibly
refined) table's σ, when the plays follow the old σ and the round
starts with equal pair-play lengths: the balanced arm discharges its
separation hypothesis from the equal lengths, the leaf arm takes the
lengths directly. -/
theorem ThreeIterState.mixedRound_follows {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedRound T T' G G')
    (hfol : ∀ k, GamePlay.Follows T.σ (G.plays k))
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    ∀ k, GamePlay.Follows T'.σ (G'.plays k) := by
  rcases h with hbal | hleaf
  · exact ThreeIterState.balancedRound_follows hbal hfol
      (ThreeIterState.prefix_sep_of_plays_length_eq hlen)
  · exact ThreeIterState.leafRound_follows hleaf hfol hlen

/-- A mixed round only grows every tree's created set. -/
theorem ThreeIterState.created_subset_mixedRound {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedRound T T' G G') (i : Fin 3) :
    (G.trees i).build.created ⊆ (G'.trees i).build.created := by
  rcases h with hbal | hleaf
  · exact ThreeIterState.created_subset_balancedRound hbal i
  · exact ThreeIterState.created_subset_leafRound hleaf i

/-- A mixed round strictly decreases the total Φ. -/
theorem ThreeIterState.mixedRound_totalPhi_decrease {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedRound T T' G G') :
    Multiset.IsDershowitzMannaLT G'.totalPhi G.totalPhi := by
  rcases h with hbal | hleaf
  · exact ThreeIterState.balancedRound_totalPhi_decrease hbal
  · exact ThreeIterState.leafRound_totalPhi_decrease hleaf

/-- A mixed round preserves bound-respecting. -/
theorem ThreeIterState.mixedRound_boundRespecting {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedRound T T' G G')
    (hσ : T.σ.BoundRespecting) : T'.σ.BoundRespecting := by
  rcases h with hbal | hleaf
  · exact ThreeIterState.balancedRound_boundRespecting hbal hσ
  · exact ThreeIterState.leafRound_boundRespecting hleaf hσ

/-- The mixed-round relation on table/state pairs, for chaining. -/
abbrev ThreeIterState.MixedRoundPair (X Y : SigmaGenTable × ThreeIterState) :
    Prop :=
  ThreeIterState.MixedRound X.1 Y.1 X.2 Y.2

/-- A mixed chain of the three-tree iteration: a (possibly empty)
sequence of mixed rounds — balanced rounds and leaf rounds — from
`(T, G)` to `(T', G')`. -/
abbrev ThreeIterState.MixedChain (T T' : SigmaGenTable) (G G' : ThreeIterState) :
    Prop :=
  Relation.ReflTransGen ThreeIterState.MixedRoundPair (T, G) (T', G')

/-- A mixed chain preserves the three-tree invariants (the initial
state's invariants are the only input; every step carries its own
`ThreeInv` hypothesis internally). Proved on pair variables so the
`ReflTransGen` induction sees a variable index. -/
theorem ThreeIterState.mixedChain_threeInv_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.MixedRoundPair X Y)
    (hG : X.2.ThreeInv) : Y.2.ThreeInv := by
  induction h with
  | refl => exact hG
  | tail _ hstep _ => exact ThreeIterState.mixedRound_threeInv hstep

theorem ThreeIterState.mixedChain_threeInv {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedChain T T' G G')
    (hG : G.ThreeInv) : G'.ThreeInv :=
  ThreeIterState.mixedChain_threeInv_aux h hG

/-- A mixed chain preserves equal pair-play lengths. Proved on pair
variables so the `ReflTransGen` induction sees a variable index. -/
theorem ThreeIterState.mixedChain_length_eq_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.MixedRoundPair X Y)
    (hlen : ∀ k₁ k₂ : Fin 3, (X.2.plays k₁).length = (X.2.plays k₂).length) :
    ∀ k₁ k₂ : Fin 3, (Y.2.plays k₁).length = (Y.2.plays k₂).length := by
  induction h with
  | refl => exact hlen
  | tail _ hstep ih => exact ThreeIterState.mixedRound_length_eq hstep ih

theorem ThreeIterState.mixedChain_length_eq {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedChain T T' G G')
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    ∀ k₁ k₂ : Fin 3, (G'.plays k₁).length = (G'.plays k₂).length :=
  ThreeIterState.mixedChain_length_eq_aux h hlen

/-- Every round boundary along a mixed chain is separated, when the
chain starts with equal pair-play lengths: equal lengths are
preserved along the chain, and equal lengths give separation. -/
theorem ThreeIterState.mixedChain_separated {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedChain T T' G G')
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    G'.Separated :=
  ThreeIterState.prefix_sep_of_plays_length_eq
    (ThreeIterState.mixedChain_length_eq h hlen)

/-- A mixed chain keeps every pair play following the final table's
σ, when the plays follow the initial σ and the chain starts with
equal pair-play lengths: separation and equal lengths at every round
boundary are supplied by the discipline itself, so no per-state
hypothesis remains. Proved on pair variables so the `ReflTransGen`
induction sees a variable index. -/
theorem ThreeIterState.mixedChain_follows_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.MixedRoundPair X Y)
    (hfol : ∀ k, GamePlay.Follows X.1.σ (X.2.plays k))
    (hlen : ∀ k₁ k₂ : Fin 3, (X.2.plays k₁).length = (X.2.plays k₂).length) :
    ∀ k, GamePlay.Follows Y.1.σ (Y.2.plays k) := by
  induction h with
  | refl => exact hfol
  | tail hchain hstep ih =>
    exact ThreeIterState.mixedRound_follows hstep ih
      (ThreeIterState.mixedChain_length_eq hchain hlen)

theorem ThreeIterState.mixedChain_follows {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedChain T T' G G')
    (hfol : ∀ k, GamePlay.Follows T.σ (G.plays k))
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    ∀ k, GamePlay.Follows T'.σ (G'.plays k) :=
  ThreeIterState.mixedChain_follows_aux h hfol hlen

/-- A mixed chain keeps the ambient tree of every tree. Proved on
pair variables so the `ReflTransGen` induction sees a variable
index. -/
theorem ThreeIterState.mixedChain_region_tree_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.MixedRoundPair X Y) (i : Fin 3) :
    (Y.2.trees i).region.tree = (X.2.trees i).region.tree := by
  induction h with
  | refl => rfl
  | tail hchain hstep ih =>
    exact (ThreeIterState.mixedRound_region_tree hstep i).trans ih

theorem ThreeIterState.mixedChain_region_tree {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedChain T T' G G') (i : Fin 3) :
    (G'.trees i).region.tree = (G.trees i).region.tree :=
  ThreeIterState.mixedChain_region_tree_aux h i

/-- A mixed chain keeps the fundamental sequence of every tree.
Proved on pair variables so the `ReflTransGen` induction sees a
variable index. -/
theorem ThreeIterState.mixedChain_fund_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.MixedRoundPair X Y) (i : Fin 3) :
    (Y.2.trees i).fund = (X.2.trees i).fund := by
  induction h with
  | refl => rfl
  | tail hchain hstep ih =>
    exact (ThreeIterState.mixedRound_fund hstep i).trans ih

theorem ThreeIterState.mixedChain_fund {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedChain T T' G G') (i : Fin 3) :
    (G'.trees i).fund = (G.trees i).fund :=
  ThreeIterState.mixedChain_fund_aux h i

/-- The root stays created along a mixed chain. Proved on pair
variables so the `ReflTransGen` induction sees a variable index. -/
theorem ThreeIterState.root_mem_created_of_mixedChain_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.MixedRoundPair X Y) (i : Fin 3)
    (h0 : [] ∈ (X.2.trees i).build.created) : [] ∈ (Y.2.trees i).build.created := by
  induction h with
  | refl => exact h0
  | tail hchain hstep ih =>
    exact ThreeIterState.created_subset_mixedRound hstep i ih

/-- The root stays created along a mixed chain. -/
theorem ThreeIterState.root_mem_created_of_mixedChain {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedChain T T' G G') (i : Fin 3)
    (h0 : [] ∈ (G.trees i).build.created) : [] ∈ (G'.trees i).build.created :=
  ThreeIterState.root_mem_created_of_mixedChain_aux h i h0

/-- The three-tree completion, conditional on a mixed-round oracle:
from any invariant three-tree state there is a finite mixed chain
ending in a complete invariant state — the total Φ strictly
decreases along every mixed round in the Dershowitz–Manna order, so
the chain terminates. This is the mixed-discipline analogue of
`exists_balancedChain_to_complete`; discharging its oracle is the
remaining work of (R-σ) (a), see the file header. -/
theorem ThreeIterState.exists_mixedChain_to_complete_aux
    (oracle : ∀ (T : SigmaGenTable) (G : ThreeIterState), G.ThreeInv → ¬ G.Complete →
      ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.MixedRound T T' G G' ∧ G'.ThreeInv)
    (M : Multiset Ordinal.{0}) :
    ∀ (T : SigmaGenTable) (G : ThreeIterState), G.ThreeInv → G.totalPhi = M →
      ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.MixedChain T T' G G' ∧ G'.Complete ∧ G'.ThreeInv := by
  refine dm_wellFounded.induction
    (C := fun M => ∀ (T : SigmaGenTable) (G : ThreeIterState), G.ThreeInv →
      G.totalPhi = M → ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.MixedChain T T' G G' ∧ G'.Complete ∧ G'.ThreeInv) M ?_
  intro M ih T G hG hphi
  rcases Classical.em G.Complete with hcomp | hcomp
  · exact ⟨T, G, Relation.ReflTransGen.refl, hcomp, hG⟩
  · obtain ⟨T₂, G₂, hround, hG₂⟩ := oracle T G hG hcomp
    have hdec : Multiset.IsDershowitzMannaLT G₂.totalPhi M := by
      rw [← hphi]
      exact ThreeIterState.mixedRound_totalPhi_decrease hround
    obtain ⟨T', G', hchain, hcomp', hG'⟩ := ih G₂.totalPhi hdec T₂ G₂ hG₂ rfl
    exact ⟨T', G', Relation.ReflTransGen.head hround hchain, hcomp', hG'⟩

/-- The three-tree completion, conditional on a mixed-round oracle:
from any invariant three-tree state there is a finite mixed chain
ending in a complete invariant state. -/
theorem ThreeIterState.exists_mixedChain_to_complete
    (oracle : ∀ (T : SigmaGenTable) (G : ThreeIterState), G.ThreeInv → ¬ G.Complete →
      ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
        ThreeIterState.MixedRound T T' G G' ∧ G'.ThreeInv)
    (T : SigmaGenTable) (G : ThreeIterState) (hG : G.ThreeInv) :
    ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.MixedChain T T' G G' ∧ G'.Complete ∧ G'.ThreeInv :=
  ThreeIterState.exists_mixedChain_to_complete_aux oracle G.totalPhi T G hG rfl

/-- A mixed chain counted by its numbers of balanced rounds (`b`) and
leaf rounds (`l`): the bookkeeping the count-first check needs. -/
inductive ThreeIterState.MixedChainCounted :
    ℕ → ℕ → SigmaGenTable → SigmaGenTable → ThreeIterState → ThreeIterState → Prop where
  | refl (T : SigmaGenTable) (G : ThreeIterState) :
      MixedChainCounted 0 0 T T G G
  | balanced {b l : ℕ} {T T₁ T₂ : SigmaGenTable} {G G₁ G₂ : ThreeIterState} :
      MixedChainCounted b l T T₁ G G₁ → ThreeIterState.BalancedRound T₁ T₂ G₁ G₂ →
        MixedChainCounted (b + 1) l T T₂ G G₂
  | leaf {b l : ℕ} {T T₁ T₂ : SigmaGenTable} {G G₁ G₂ : ThreeIterState} :
      MixedChainCounted b l T T₁ G G₁ → ThreeIterState.LeafRound T₁ T₂ G₁ G₂ →
        MixedChainCounted b (l + 1) T T₂ G G₂

/-- Every counted mixed chain is a mixed chain. -/
theorem ThreeIterState.mixedChainCounted_to_mixedChain {b l : ℕ}
    {T T' : SigmaGenTable} {G G' : ThreeIterState}
    (h : ThreeIterState.MixedChainCounted b l T T' G G') :
    ThreeIterState.MixedChain T T' G G' := by
  induction h with
  | refl T G => exact Relation.ReflTransGen.refl
  | balanced hchain hround ih =>
    exact Relation.ReflTransGen.tail ih (Or.inl hround)
  | leaf hchain hround ih =>
    exact Relation.ReflTransGen.tail ih (Or.inr hround)

/-- Along a counted mixed chain of `b` balanced rounds and `l` leaf
rounds, the focus count grows by at least `2b` and the leaf count by
at most `b + 3l`. -/
theorem ThreeIterState.countMixedChainCounted {b l : ℕ}
    {T T' : SigmaGenTable} {G G' : ThreeIterState}
    (h : ThreeIterState.MixedChainCounted b l T T' G G') :
    G.countFocusCreated + 2 * b ≤ G'.countFocusCreated ∧
      G'.countLeafCreated ≤ G.countLeafCreated + b + 3 * l := by
  induction h with
  | refl T G =>
    exact ⟨by omega, by omega⟩
  | balanced hchain hround ih =>
    obtain ⟨hF, hL⟩ := ih
    have hF2 := ThreeIterState.countFocusCreated_balancedRound hround
    have hL2 := ThreeIterState.countLeafCreated_balancedRound hround
    constructor <;> omega
  | leaf hchain hround ih =>
    obtain ⟨hF, hL⟩ := ih
    have hF2 := ThreeIterState.countFocusCreated_leafRound hround
    have hL2 := ThreeIterState.countLeafCreated_leafRound hround
    constructor <;> omega

/-- The count-first check for (A′): any mixed chain from the scheduled
initial state to a complete state uses at most six balanced rounds and
at least one leaf round. The counting obstruction's arithmetic
(`2n ≤ 12` focus, `n` leaves) is replaced by `2b ≤ 12` focus and
`b + 3l` leaves — with `b ≤ 6` the eight leaves a complete state
needs force `l ≥ 1`. -/
theorem mixedChainCounted_complete_needs_leafRound
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {b l : ℕ} {T T' : SigmaGenTable} {G' : ThreeIterState}
    (h : ThreeIterState.MixedChainCounted b l T T'
      (schedTripleInitial fund hfund) G')
    (hcomp : G'.Complete) :
    b ≤ 6 ∧ 1 ≤ l := by
  obtain ⟨hF, hL⟩ := ThreeIterState.countMixedChainCounted h
  have hchain : ThreeIterState.MixedChain T T' (schedTripleInitial fund hfund) G' :=
    ThreeIterState.mixedChainCounted_to_mixedChain h
  have htree : ∀ i, (G'.trees i).region.tree = schedTreeVar i.val := by
    intro i
    rw [ThreeIterState.mixedChain_region_tree hchain i]
    exact schedTripleInitial_trees_region_tree hfund i
  have hroot : [] ∈ (G'.trees 2).build.created :=
    ThreeIterState.root_mem_created_of_mixedChain hchain 2 (by
      rw [schedTripleInitial_trees_created hfund 2]
      exact Finset.mem_singleton_self [])
  have hF0 : (schedTripleInitial fund hfund).countFocusCreated = 0 :=
    ThreeIterState.countFocusCreated_schedTripleInitial hfund
  have hL0 : (schedTripleInitial fund hfund).countLeafCreated = 0 :=
    ThreeIterState.countLeafCreated_schedTripleInitial hfund
  have hFle : G'.countFocusCreated ≤ 12 :=
    ThreeIterState.countFocusCreated_le_twelve htree
  have hGinv : G'.ThreeInv :=
    ThreeIterState.mixedChain_threeInv hchain (schedTripleInitial_threeInv hfund)
  have hge8 : 8 ≤ G'.countLeafCreated :=
    ThreeIterState.complete_leafCreated_ge_eight hGinv hcomp htree hroot
  rw [hF0] at hF
  rw [hL0] at hL
  constructor <;> omega

/-- The count-first arithmetic is feasible: six balanced rounds and
one leaf round fit the focus budget (`2 * 6 = 12`) and supply enough
leaves (`6 + 3 = 9 ≥ 8`). -/
theorem leafRound_counts_feasible : ∃ b l : ℕ, 2 * b ≤ 12 ∧ 8 ≤ b + 3 * l :=
  ⟨6, 1, by omega, by omega⟩

end LeafRounds

section FirstLeafRound

/- Brick 7 part 7 step 3: the first leaf round on the scheduled triple —
PROVED NOT TO EXIST (2026-12-07 13:xx round, class (b): a genuine
mathematical / design blocker, proved, not asserted). The (A′)
count-first check (`mixedChainCounted_complete_needs_leafRound`) says
a mixed chain to a complete state needs at most six balanced rounds
and at least one leaf round, and (6, 1) is arithmetically feasible —
but the steps themselves do not exist on the scheduled triple. Three
independent obstructions, each proved below:

(1) ROOM — tree `0` is stuck after the first balanced round
(`no_mixedRound_after_first_balanced`): the first round ends with
bound `3` (its three focus steps' common maxima are forced to
`1, 2, 3` by legality plus the successor counts), and tree `0`'s next
designated position is `[0, 0]`, a level-one node with four children.
A focus step there needs room `3 + 1 < 4` (false by exactly one) and
a leaf step needs the node to be terminal (it is not), so no second
round of either kind exists — the mixed chain halts after round one.
The balanced arm is the earlier `no_balancedRound_of_tree0_stuck`;
the leaf arm (`no_leafRound_of_tree0_stuck`, via
`tree0_facts_of_stepLeafAt_ne` and `no_stepLeafAt_of_tree0_stuck`)
is new here, and the two combine into `no_mixedRound_of_tree0_stuck`.

(2) FRESHNESS — the first leaf of every variant carries terminal
value `0` (`schedTreeVar_leaf_zero_zero_zero`, by `rfl`), while a
three-tree leaf step needs `G.bound < n`
(`no_stepLeafAt_of_designated_leaf_zero`, via the leaf-step
terminal-value injectivity `IterState.leafStep_terminal_value`):
`bound < 0` is impossible at any bound, and the bound is `≥ 1` after
any focus step. So even if `[0, 0]` were created with room to spare,
the first leaf step at `[0, 0, 0]` could never fire. This is the
round-3 diagnosis of the 09:xx round, now in Lean.

(3) SYNC — the triple-synchronisation requirements FAIL on the
scheduled triple (`schedTriple_levelTwo_counts`,
`schedTriple_totalLeaves`): the level-two successor counts are
`2, 3, 4` (not equal) and the total leaf counts are `12, 42, 120`
(not equal). The step-count reading (in `PROGRESS.md`, not in Lean):
each mixed round gives each tree exactly one step, and a complete
state has every position of every tree created, so the trees would
need `15, 46, 125` steps respectively to finish together — they
cannot. The full no-mixed-chain counting theorem is the follow-up;
what is proved here is the count data it rests on.

Consequence (design decision owed, see `PROGRESS.md`): the (A′)
discipline cannot run on the scheduled triple as built. The rescue
directions are the (A) numerical re-basing revived as a companion to
(A′) — offset leaf values above the maximum bound AND widen the
first groups so room survives bound `3`, AND equalise the trees'
total position counts — or a new tree family (C). None of these is
self-authorised here: each changes the tree family, so the decision
goes to main Muse / Lewis.

Counting verdict on (A) (2026-12-07 15:xx round, "先算数" under the
14:57 ruling — analysis, not yet in Lean): (A) FAILS, on structural
grounds independent of the re-based parameters, so per the ruling the
line switches to (C) with no second re-basing attempt. Two decisive
obstructions, both grounded in proved lemmas
(`ThreeIterState.stepLeaf_bound`, `ThreeIterState.stepFocus_bound`,
`StepLeafAt`'s `hfresh`, `PosLt = List.Lex`):
(1) VALUE COLLISION — the shared bound forces leaf-step values to
strictly increase along any chain (a leaf step sets the bound to its
own value, a focus step raises it further), so each distinct leaf
value is usable at most once; but (A) keeps one shared leaf-value
offset, so the three trees' leaf values form a single interval of
`N` values while completeness needs `3N` leaf steps. (2) NO GAP —
the designated order is depth-first, so exactly one focus step sits
between consecutive leaf blocks; under a bound-respecting `σ` it
raises the shared bound by exactly `1`, from the last leaf value `v`
to `v + 1`, while the next leaf's value is `v + 1` (a pure shift
preserves consecutive blocks), so its freshness fails exactly. A
per-tree disjoint-offset variant fails too: disjoint intervals allow
at most one leaf round, while the round accounting needs at least
two. What (C) must therefore change: the leaf-value assignment itself
(disjoint, interleaved value sets plus gaps between blocks) and the
focus/leaf pattern alignment — see `PROGRESS.md`.

(C) DESIGN (2026-12-07 16:xx round, "先算数" — analysis + exact
simulation, not yet in Lean): the three 15:xx conditions are
NECESSARY BUT NOT SUFFICIENT. The binding constraint is the ROOM
CEILING, which they do not touch. `roomCounts` ties each leaf count
to its table bound (`L_{j+1} = S_{j+1} + s_{j+1} + 2`), so the room
inequality `bound + s + 1 < L_{j+1}` collapses to `bound ≤ S_{j+1}`
— the PER-TREE running sum — while the shared bound grows ~3x
faster (three trees stepping in parallel, one step each per round:
leaf values must strictly increase in global order, so the bound
after `t` total steps is `≈ O + t`, but `S` grows `≈ 1` per round).
No choice of `(B, ss)` fixes this: the slack `s` cancels out of
the room inequality. (C) therefore needs a FOURTH condition, the
decoupling: table bounds held at `0` (the old triple already had
`ss = 0` everywhere) while leaf counts grow FASTER than 3x per
group, from a NEW count construction (not `roomCounts`). With `s = 0`
a focus step raises the bound by exactly `1`, and with the
closed-form interleaved values `v = O + (global step index)`
(`O = 1` is forced by round-1 room: `O + k < L₀⁽ᵏ⁾ = k + 2`) the
bound after global step `i` is exactly `O + i` from the first leaf
step on, so room at a focus step of global index `i` is exactly
`O + i < C`. Freshness is then automatic (consecutive leaf steps
differ in index by `1 + f`, `f` = focus steps between them), values
are disjoint across trees (`v ≡ 1 + k (mod 3)`), and gaps are `3`
within a group, `6` across a group boundary. CONCRETE SCHEME
(verified by exact round-by-round simulation, script
`~/workspace/goals/erdos592-three-summand-campaign/hidden_files/c_tree_design_20261207.py`,
params in `c_tree_params_20261207.json`): pairing S1, margin 0,
`T = 681` rounds; leaf counts tree 0 `[7, 671]`, tree 1
`[39, 127, 511]`, tree 2 `[7, 31, 127, 511]` (totals `681` each);
boundary rounds `{10, 42, 170}`, each attained by exactly two
trees (3 balanced rounds, 676 leaf rounds, rounds 1–2 all-focus);
`2031` leaf steps, values `7 … 2043`. The simulation checks room
at every focus step and freshness at every leaf step exactly, and
the chain reaches the complete state. NEXT: formalise the (C)
family — new count construction + interleaved leaf lists + zero-bound
tab — and re-prove `MemW` / `Blk` / `WLT` / `GoodPair` / room /
tab-spec for it; the old `schedTriple` definitions stay untouched. -/

/-- A fixed-table leaf step on a tree other than `0` carries tree `0`'s
stuckness forward: the shared bound only grows, tree `0`'s build and
ambient tree are untouched, so the designated `[0, 0]` and its
level-one node survive. Mirror of `tree0_facts_of_tableStepAt_ne`. -/
theorem tree0_facts_of_stepLeafAt_ne {G G₁ : ThreeIterState}
    {t₁ : Fin 3} (ht₁ : t₁ ≠ 0) (hstep : ThreeIterState.StepLeafAt G G₁ t₁)
    (hb : 3 ≤ G.bound) (hdes : (G.trees 0).build.IsDesignated [0, 0])
    (hat : (G.trees 0).region.tree.atPath [0, 0] = some (levelOne [0, 1, 2, 3])) :
    3 ≤ G₁.bound ∧ (G₁.trees 0).build.IsDesignated [0, 0] ∧
      (G₁.trees 0).region.tree.atPath [0, 0] = some (levelOne [0, 1, 2, 3]) := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := hstep
  refine ⟨?_, ?_, ?_⟩
  · have hbb := ThreeIterState.stepLeaf_bound G t₁ p n nq hG hfresh
    omega
  · rwa [ThreeIterState.stepLeaf_build_of_ne (Ne.symm ht₁)]
  · rwa [ThreeIterState.stepLeaf_region_tree G t₁ p n nq hG hfresh 0]

/-- No fixed-table leaf step exists on tree `0` from a state where
tree `0` is stuck at `[0, 0]`: the designated node is a level-one
node with four children, not a terminal node. -/
theorem no_stepLeafAt_of_tree0_stuck {G : ThreeIterState}
    (hdes : (G.trees 0).build.IsDesignated [0, 0])
    (hat : (G.trees 0).region.tree.atPath [0, 0] = some (levelOne [0, 1, 2, 3])) :
    ¬ ∃ G', ThreeIterState.StepLeafAt G G' 0 := by
  rintro ⟨G', p, n, nq, hG, hfresh, hstep, rfl⟩
  obtain ⟨p', n', nq', hp', hqpos', hqdes', hat', hnode, -⟩ := hstep
  have hpos : p' ++ [(G.trees 0).build.nextSlot p'] = [0, 0] :=
    BuildState.designated_unique hqdes' hdes
  have hat'' : (G.trees 0).region.tree.atPath [0, 0] = some nq' := hpos ▸ hat'
  have hnq : nq' = levelOne [0, 1, 2, 3] := Option.some.inj (hat''.symm.trans hat)
  have hcl : (levelOne [0, 1, 2, 3]).children.length = 4 := rfl
  rw [← hnq, hnode] at hcl
  have hcl0 : (WTree.node 0 (some n') []).children.length = 0 := rfl
  omega

/-- No leaf round exists from a state where tree `0` is stuck at
`[0, 0]` with the shared bound at least `3`: every leaf round must
leaf-step tree `0` at its designated `[0, 0]` — a level-one node, not
a leaf — and the stuckness survives the other trees' leaf steps. -/
theorem no_leafRound_of_tree0_stuck {T : SigmaGenTable} {G : ThreeIterState}
    (hb : 3 ≤ G.bound)
    (hdes : (G.trees 0).build.IsDesignated [0, 0])
    (hat : (G.trees 0).region.tree.atPath [0, 0] = some (levelOne [0, 1, 2, 3])) :
    ¬ ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.LeafRound T T' G G' := by
  rintro ⟨T', G', t₁, t₂, t₃, G₁, G₂, h₁₂, h₁₃, h₂₃, hT', hstep₁, hstep₂, hstep₃⟩
  have h0 : t₁ = 0 ∨ t₂ = 0 ∨ t₃ = 0 :=
    (by decide : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → a = 0 ∨ b = 0 ∨ c = 0)
      t₁ t₂ t₃ h₁₂ h₁₃ h₂₃
  rcases h0 with rfl | rfl | rfl
  · exact no_stepLeafAt_of_tree0_stuck hdes hat ⟨_, hstep₁⟩
  · obtain ⟨hb₁, hdes₁, hat₁⟩ :=
      tree0_facts_of_stepLeafAt_ne h₁₂ hstep₁ hb hdes hat
    exact no_stepLeafAt_of_tree0_stuck hdes₁ hat₁ ⟨_, hstep₂⟩
  · obtain ⟨hb₁, hdes₁, hat₁⟩ :=
      tree0_facts_of_stepLeafAt_ne h₁₃ hstep₁ hb hdes hat
    obtain ⟨hb₂, hdes₂, hat₂⟩ :=
      tree0_facts_of_stepLeafAt_ne h₂₃ hstep₂ hb₁ hdes₁ hat₁
    exact no_stepLeafAt_of_tree0_stuck hdes₂ hat₂ ⟨_, hstep₃⟩

/-- No mixed round exists from a state where tree `0` is stuck at
`[0, 0]` with the shared bound at least `3`: the balanced arm is
`no_balancedRound_of_tree0_stuck`, the leaf arm is
`no_leafRound_of_tree0_stuck`. -/
theorem no_mixedRound_of_tree0_stuck {T : SigmaGenTable} {G : ThreeIterState}
    (hb : 3 ≤ G.bound)
    (hdes : (G.trees 0).build.IsDesignated [0, 0])
    (hat : (G.trees 0).region.tree.atPath [0, 0] = some (levelOne [0, 1, 2, 3])) :
    ¬ ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.MixedRound T T' G G' := by
  rintro ⟨T', G', hround⟩
  rcases hround with hbal | hleaf
  · exact no_balancedRound_of_tree0_stuck hb hdes hat ⟨T', G', hbal⟩
  · exact no_leafRound_of_tree0_stuck hb hdes hat ⟨T', G', hleaf⟩

/-- After the first balanced round at the scheduled initial state
(bound-respecting `σ`, scheduled table), no mixed round of either
kind exists: the post-round state has bound `3` and tree `0` stuck
at `[0, 0]`. The mixed chain therefore halts after round one — the
first leaf round does not exist, and neither does any second round. -/
theorem no_mixedRound_after_first_balanced
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = schedTripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.BalancedRound T T' (schedTripleInitial fund hfund) G' ∧
      ¬ ∃ (T'' : SigmaGenTable) (G'' : ThreeIterState),
        ThreeIterState.MixedRound T' T'' G' G'' := by
  obtain ⟨T', G', hround, hb3, hdes, hat, -⟩ :=
    balancedRound_of_boundRespecting_initial_data hfund hTtab hσ
  exact ⟨T', G', hround, no_mixedRound_of_tree0_stuck hb3.ge hdes hat⟩

/-- Two leaf steps from the same single-tree state at the same
designated position carry the same terminal value: the build's
created set fixes the new position, and the region records the leaf
label there. -/
theorem IterState.leafStep_terminal_value {G : IterState}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}} {p' : List ℕ} {n' : ℕ} {nq' : WTree.{0}}
    (h : G.leafStep p n nq = G.leafStep p' n' nq') : n = n' := by
  have hq : p ++ [G.build.nextSlot p] = p' ++ [G.build.nextSlot p'] := by
    have h1 := congrArg (fun S : IterState => S.build.created) h
    simp only [IterState.leafStep, BuildState.create] at h1
    have hnot1 : p ++ [G.build.nextSlot p] ∉ G.build.created :=
      G.build.nextSlot_not_mem p
    have hmem : p ++ [G.build.nextSlot p] ∈
        insert (p' ++ [G.build.nextSlot p']) G.build.created := by
      rw [← h1]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h2 | h2
    · exact h2
    · exact absurd h2 hnot1
  have h2 := congrArg (fun S : IterState => S.region.lab (p ++ [G.build.nextSlot p])) h
  change (Function.update G.region.lab (p ++ [G.build.nextSlot p])
      (some (SimLabel.leafLabel n))) (p ++ [G.build.nextSlot p]) =
    (Function.update G.region.lab (p' ++ [G.build.nextSlot p'])
      (some (SimLabel.leafLabel n'))) (p ++ [G.build.nextSlot p]) at h2
  have e1 : (Function.update G.region.lab (p ++ [G.build.nextSlot p])
      (some (SimLabel.leafLabel n))) (p ++ [G.build.nextSlot p]) =
      some (SimLabel.leafLabel n) := by simp
  have e2 : (Function.update G.region.lab (p' ++ [G.build.nextSlot p'])
      (some (SimLabel.leafLabel n'))) (p ++ [G.build.nextSlot p]) =
      some (SimLabel.leafLabel n') := by
    rw [← hq]; simp
  rw [e1, e2] at h2
  have h3 : SimLabel.leafLabel n = SimLabel.leafLabel n' := Option.some.inj h2
  have h4 : ({n} : Finset ℕ) = {n'} := by
    have h5 := congrArg (fun L : SimLabel => L.Δi) h3
    rwa [SimLabel.leafLabel_i, SimLabel.leafLabel_i] at h5
  exact Finset.singleton_inj.mp h4

/-- No fixed-table leaf step exists on a tree whose designated
position is a leaf of terminal value `0`: the leaf step's freshness
needs `G.bound < 0`. -/
theorem no_stepLeafAt_of_designated_leaf_zero {G : ThreeIterState} {t : Fin 3}
    {q : List ℕ}
    (hdes : (G.trees t).build.IsDesignated q)
    (hat : (G.trees t).region.tree.atPath q = some (WTree.node 0 (some 0) [])) :
    ¬ ∃ G', ThreeIterState.StepLeafAt G G' t := by
  rintro ⟨G', p, n, nq, hG, hfresh, hstep, rfl⟩
  obtain ⟨p', n', nq', hp', hqpos', hqdes', hat', hnode, heq⟩ := hstep
  have hpos : p' ++ [(G.trees t).build.nextSlot p'] = q :=
    BuildState.designated_unique hqdes' hdes
  have hat'' : (G.trees t).region.tree.atPath q = some nq' := hpos ▸ hat'
  have hnq : nq' = WTree.node 0 (some 0) [] := Option.some.inj (hat''.symm.trans hat)
  rw [hnode] at hnq
  have hn0 : n' = 0 := by
    injection hnq with _ h _
    exact Option.some.inj h
  have hnn : n = n' := IterState.leafStep_terminal_value heq
  rw [hnn, hn0] at hfresh
  exact Nat.not_lt_zero _ hfresh

/-- Every scheduled-tree variant's first leaf `[0, 0, 0]` carries
terminal value `0`: the leaf lists start at `0`. -/
theorem schedTreeVar_leaf_zero_zero_zero (t : Fin 3) :
    (schedTreeVar t.val).atPath [0, 0, 0] = some (WTree.node 0 (some 0) []) := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> rfl

/-- The level-two successor count of the scheduled-tree variant `k`
is `k + 2`: the three variants have counts `2, 3, 4`. -/
theorem schedTreeVar_levelTwo_succ_count (k : ℕ) :
    (schedLeafLists (roomCounts k (0 :: List.replicate (k + 2) 0))).length = k + 2 :=
  schedTree_leafLists_length (schedTreeVar_len k)

/-- The three variants' level-two successor counts are `2, 3, 4` —
pairwise distinct, so the synchronisation requirement of equal
level-two successor counts FAILS on the scheduled triple. -/
theorem schedTriple_levelTwo_counts :
    (schedLeafLists (roomCounts 0 (0 :: List.replicate (0 + 2) 0))).length = 2 ∧
    (schedLeafLists (roomCounts 1 (0 :: List.replicate (1 + 2) 0))).length = 3 ∧
    (schedLeafLists (roomCounts 2 (0 :: List.replicate (2 + 2) 0))).length = 4 :=
  ⟨schedTreeVar_levelTwo_succ_count 0, schedTreeVar_levelTwo_succ_count 1,
    schedTreeVar_levelTwo_succ_count 2⟩

/-- The total leaf counts of the three variants are `12, 42, 120`. -/
theorem schedTriple_totalLeaves :
    ((schedLeafLists (roomCounts 0 (0 :: List.replicate (0 + 2) 0))).map
      List.length).sum = 12 ∧
    ((schedLeafLists (roomCounts 1 (0 :: List.replicate (1 + 2) 0))).map
      List.length).sum = 42 ∧
    ((schedLeafLists (roomCounts 2 (0 :: List.replicate (2 + 2) 0))).map
      List.length).sum = 120 :=
  ⟨by decide, by decide, by decide⟩

/-- The synchronisation requirement of equal total leaf counts FAILS
on the scheduled triple: the variants' total leaf counts are `12`
and `42`, hence unequal. (The step-count reading — each mixed round
gives each tree exactly one step, while a complete state needs every
position created, so the trees would need `15, 46, 125` steps to
finish together — is analysis in `PROGRESS.md`; the full
no-mixed-chain counting theorem is the follow-up.) -/
theorem schedTriple_sync_fails :
    ((schedLeafLists (roomCounts 0 (0 :: List.replicate (0 + 2) 0))).map
      List.length).sum ≠
    ((schedLeafLists (roomCounts 1 (0 :: List.replicate (1 + 2) 0))).map
      List.length).sum := by
  rw [schedTriple_totalLeaves.1, schedTriple_totalLeaves.2.1]
  decide

end FirstLeafRound

section NoMixedChain

/-- A child slot below the successor count is a genuine position: if
`p ++ [j]` is a position, the node at `p` exists and `j` is below its
successor count. (The converse is `WTree.atPath_snoc_some_of_lt`.) -/
theorem atPath_snoc_lt_of_ne_none {T : WTree.{u}} {p : List ℕ} {j : ℕ}
    (h : T.atPath (p ++ [j]) ≠ none) :
    ∃ n, T.atPath p = some n ∧ j < n.children.length := by
  induction p generalizing T with
  | nil =>
    simp only [List.nil_append] at h
    rw [WTree.atPath_cons] at h
    have hsome : ((T.children[j]?).bind fun c => c.atPath []).isSome :=
      Option.isSome_iff_ne_none.mpr h
    obtain ⟨c, hc, -⟩ := isSome_bind_iff.mp hsome
    refine ⟨T, WTree.atPath_nil T, ?_⟩
    by_contra hcon
    have hle : T.children.length ≤ j := Nat.le_of_not_lt hcon
    rw [List.getElem?_eq_none_iff.mpr hle] at hc
    simp at hc
  | cons a p ih =>
    rw [List.cons_append, WTree.atPath_cons] at h
    have hsome : ((T.children[a]?).bind fun c => c.atPath (p ++ [j])).isSome :=
      Option.isSome_iff_ne_none.mpr h
    obtain ⟨c, hc, hcs⟩ := isSome_bind_iff.mp hsome
    obtain ⟨n, hn, hlt⟩ := ih (T := c) (Option.isSome_iff_ne_none.mp hcs)
    refine ⟨n, ?_, hlt⟩
    rw [WTree.atPath_cons]
    exact Option.bind_eq_some_iff.mpr ⟨c, hc, hn⟩

/-- In a complete invariant state, every position of every tree is
created: pending is empty, so every created node has quota `0`, and
`TreeLinked` plus `nextSlot` force each successor slot of a created
node to be created in turn. (Generalises
`complete_leafCreated_ge_eight`, which does this for tree 2's first
group only.) -/
theorem complete_all_positions_created {G : ThreeIterState} (hG : G.ThreeInv)
    (hcomp : G.Complete) (i : Fin 3) (hroot : [] ∈ (G.trees i).build.created) :
    ∀ q, (G.trees i).region.tree.atPath q ≠ none →
      q ∈ (G.trees i).build.created := by
  obtain ⟨hWF, hstrong, hSI, hPos, hExact, hLink, hPre, hChild, hData⟩ := hG.1 i
  have htrack : (G.trees i).play.TracksBuild (G.trees i).build :=
    PlayState.tracksBuild_of_posEntries hPos
  have hpend : (G.trees i).build.pending = ∅ :=
    PlayState.no_pending_of_complete_of_tracksBuild _ _ htrack (hcomp i)
  have hquota : ∀ p ∈ (G.trees i).build.created, (G.trees i).build.quota p = 0 := by
    intro p hp
    by_contra hpos
    have hpos' : 0 < (G.trees i).build.quota p := Nat.pos_of_ne_zero hpos
    have hmem : p ++ [(G.trees i).build.nextSlot p] ∈ (G.trees i).build.pending :=
      BuildState.mem_pending.mpr ⟨p, hp, hpos', rfl⟩
    rw [hpend] at hmem
    exact Finset.notMem_empty _ hmem
  intro q
  induction q using List.reverseRecOn with
  | nil => intro _; exact hroot
  | append_singleton p j ih =>
    intro hne
    have hpat : (G.trees i).region.tree.atPath p ≠ none := by
      have h := WTree.atPath_some_of_prefix (T := (G.trees i).region.tree)
        (p := p) (q := p ++ [j]) ⟨[j], rfl⟩ (Option.isSome_iff_ne_none.mpr hne)
      exact Option.isSome_iff_ne_none.mp h
    have hpmem : p ∈ (G.trees i).build.created := ih hpat
    obtain ⟨nnode, hatp, hlen⟩ := hLink p hpmem
    have hq0 : (G.trees i).build.quota p = 0 := hquota p hpmem
    rw [hq0, zero_add] at hlen
    obtain ⟨n', hat', hlt⟩ :=
      atPath_snoc_lt_of_ne_none (T := (G.trees i).region.tree) hne
    have hnn : n' = nnode := Option.some.inj (hat'.symm.trans hatp)
    rw [hnn, hlen] at hlt
    exact (G.trees i).build.nextSlot_mem_of_lt p hlt

/-- Per-tree focus count of a tree-indexed focus step: the acting tree
gains exactly one successor position, the others gain none. -/
theorem ThreeIterState.treeSuccCount_stepFocusTableAt {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) (i : Fin 3) :
    ((G'.trees i).build.createdSuccCount ((G'.trees i).region.tree)) =
      (G.trees i).build.createdSuccCount ((G.trees i).region.tree) +
        (if i = t then 1 else 0) := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  by_cases hi : i = t
  · subst hi
    obtain ⟨hmem, hne, hnot⟩ := IterState.step_createdPos hstep
    rw [if_pos rfl, ThreeIterState.stepFocus_build_of_eq,
      ThreeIterState.stepFocus_region_tree, IterState.step_build,
      BuildState.createdSuccCount_create hmem hne hnot]
  · rw [if_neg hi, ThreeIterState.stepFocus_build_of_ne hi,
      ThreeIterState.stepFocus_region_tree, add_zero]

/-- Per-tree leaf count of a tree-indexed focus step: unchanged for every
tree, since the created position is a successor position, hence not a
leaf position. -/
theorem ThreeIterState.treeLeafCount_stepFocusTableAt {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) (i : Fin 3) :
    ((G'.trees i).build.createdLeafCount ((G'.trees i).region.tree)) =
      (G.trees i).build.createdLeafCount ((G.trees i).region.tree) := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  obtain ⟨hmem, hne, hnot⟩ := IterState.step_createdPos hstep
  have hnotLeaf : ¬ ∃ n, (G.trees t).region.tree.atPath
      (p ++ [(G.trees t).build.nextSlot p]) = some n ∧ n.label = 0 :=
    WTree.not_isLeaf_of_mem_succPositions hmem
  by_cases hi : i = t
  · subst hi
    rw [ThreeIterState.stepFocus_build_of_eq, ThreeIterState.stepFocus_region_tree,
      IterState.step_build, BuildState.createdLeafCount_create_of_notLeaf hnotLeaf]
  · rw [ThreeIterState.stepFocus_build_of_ne hi, ThreeIterState.stepFocus_region_tree]

/-- Per-tree successor count of a tree-indexed leaf step: unchanged for
every tree, since the created position is a leaf position, hence not a
successor position. -/
theorem ThreeIterState.treeSuccCount_stepLeafAt
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepLeafAt G G' t) (i : Fin 3) :
    ((G'.trees i).build.createdSuccCount ((G'.trees i).region.tree)) =
      (G.trees i).build.createdSuccCount ((G.trees i).region.tree) := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  obtain ⟨hleaf, hne, hnot⟩ := IterState.leafStep_createdPos hstep
  have hnotSucc : p ++ [(G.trees t).build.nextSlot p] ∉
      (G.trees t).region.tree.succPositions :=
    WTree.not_mem_succPositions_of_leaf hleaf
  by_cases hi : i = t
  · subst hi
    rw [ThreeIterState.stepLeaf_build_of_eq, ThreeIterState.stepLeaf_region_tree,
      IterState.leafStep_build, BuildState.createdSuccCount_create_of_notSucc hnotSucc]
  · rw [ThreeIterState.stepLeaf_build_of_ne hi, ThreeIterState.stepLeaf_region_tree]

/-- Per-tree leaf count of a tree-indexed leaf step: the acting tree gains
exactly one leaf position, the others gain none. -/
theorem ThreeIterState.treeLeafCount_stepLeafAt
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepLeafAt G G' t) (i : Fin 3) :
    ((G'.trees i).build.createdLeafCount ((G'.trees i).region.tree)) =
      (G.trees i).build.createdLeafCount ((G.trees i).region.tree) +
        (if i = t then 1 else 0) := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  by_cases hi : i = t
  · subst hi
    obtain ⟨hleaf, hne, hnot⟩ := IterState.leafStep_createdPos hstep
    rw [if_pos rfl, ThreeIterState.stepLeaf_build_of_eq,
      ThreeIterState.stepLeaf_region_tree, IterState.leafStep_build,
      BuildState.createdLeafCount_create_of_leaf hleaf hnot]
  · rw [if_neg hi, ThreeIterState.stepLeaf_build_of_ne hi,
      ThreeIterState.stepLeaf_region_tree, add_zero]

/-- Per-tree successor-plus-leaf count of a tree-indexed focus step: the
acting tree gains exactly one, the others gain none. -/
theorem ThreeIterState.treeSuccLeafSum_stepFocusTableAt {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) (i : Fin 3) :
    ((G'.trees i).build.createdSuccCount ((G'.trees i).region.tree) +
      (G'.trees i).build.createdLeafCount ((G'.trees i).region.tree)) =
    ((G.trees i).build.createdSuccCount ((G.trees i).region.tree) +
      (G.trees i).build.createdLeafCount ((G.trees i).region.tree)) +
        (if i = t then 1 else 0) := by
  rw [ThreeIterState.treeSuccCount_stepFocusTableAt h i,
    ThreeIterState.treeLeafCount_stepFocusTableAt h i]
  by_cases hi : i = t
  · rw [if_pos hi]; omega
  · rw [if_neg hi]; omega

/-- Per-tree successor-plus-leaf count of a tree-indexed leaf step. -/
theorem ThreeIterState.treeSuccLeafSum_stepLeafAt
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepLeafAt G G' t) (i : Fin 3) :
    ((G'.trees i).build.createdSuccCount ((G'.trees i).region.tree) +
      (G'.trees i).build.createdLeafCount ((G'.trees i).region.tree)) =
    ((G.trees i).build.createdSuccCount ((G.trees i).region.tree) +
      (G.trees i).build.createdLeafCount ((G.trees i).region.tree)) +
        (if i = t then 1 else 0) := by
  rw [ThreeIterState.treeSuccCount_stepLeafAt h i,
    ThreeIterState.treeLeafCount_stepLeafAt h i]
  by_cases hi : i = t
  · rw [if_pos hi]; omega
  · rw [if_neg hi]; omega

/-- Per-tree successor-plus-leaf count of a tree-indexed table step: the
acting tree gains exactly one in total, whichever branch is taken
(focus: one successor; leaf: one leaf); the others gain none. -/
theorem ThreeIterState.treeSuccLeafSum_tableStepAt {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) (i : Fin 3) :
    ((G'.trees i).build.createdSuccCount ((G'.trees i).region.tree) +
      (G'.trees i).build.createdLeafCount ((G'.trees i).region.tree)) =
    ((G.trees i).build.createdSuccCount ((G.trees i).region.tree) +
      (G.trees i).build.createdLeafCount ((G.trees i).region.tree)) +
        (if i = t then 1 else 0) := by
  rcases h with ⟨rfl, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hleaf, rfl⟩
  · exact ThreeIterState.treeSuccLeafSum_stepFocusTableAt hfocus i
  · exact ThreeIterState.treeSuccLeafSum_stepLeafAt
      ⟨p, n, nq, hG, hfresh, hleaf, rfl⟩ i

/-- Three distinct trees exhaust `Fin 3`: every index is one of them.
Decided over the finite type, in the style of `touched_count_eq_two`. -/
theorem mem_three_distinct {t₁ t₂ t₃ i : Fin 3}
    (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₂₃ : t₂ ≠ t₃) :
    i = t₁ ∨ i = t₂ ∨ i = t₃ := by
  revert t₁ t₂ t₃ i h₁₂ h₁₃ h₂₃
  decide

/-- Per-tree successor-plus-leaf count of a balanced round: every tree
gains exactly one, since the round steps each tree once. -/
theorem ThreeIterState.treeSuccLeafSum_balancedRound {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedRound T T' G G') (i : Fin 3) :
    ((G'.trees i).build.createdSuccCount ((G'.trees i).region.tree) +
      (G'.trees i).build.createdLeafCount ((G'.trees i).region.tree)) =
    ((G.trees i).build.createdSuccCount ((G.trees i).region.tree) +
      (G.trees i).build.createdLeafCount ((G.trees i).region.tree)) + 1 := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, h₁₂, h₁₃, h₂₃, hstep₁, ⟨rfl, hstep₂⟩,
    ⟨rfl, hstep₃⟩⟩ := h
  have hmem : i = t₁ ∨ i = t₂ ∨ i = t₃ := mem_three_distinct h₁₂ h₁₃ h₂₃
  rw [ThreeIterState.treeSuccLeafSum_stepFocusTableAt hstep₃ i,
    ThreeIterState.treeSuccLeafSum_stepFocusTableAt hstep₂ i,
    ThreeIterState.treeSuccLeafSum_tableStepAt hstep₁ i]
  rcases hmem with rfl | rfl | rfl
  · rw [if_pos rfl, if_neg h₁₂, if_neg h₁₃]
  · rw [if_neg h₁₂.symm, if_pos rfl, if_neg h₂₃]
  · rw [if_neg h₁₃.symm, if_neg h₂₃.symm, if_pos rfl]

/-- Per-tree successor-plus-leaf count of a leaf round: every tree gains
exactly one. -/
theorem ThreeIterState.treeSuccLeafSum_leafRound {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.LeafRound T T' G G') (i : Fin 3) :
    ((G'.trees i).build.createdSuccCount ((G'.trees i).region.tree) +
      (G'.trees i).build.createdLeafCount ((G'.trees i).region.tree)) =
    ((G.trees i).build.createdSuccCount ((G.trees i).region.tree) +
      (G.trees i).build.createdLeafCount ((G.trees i).region.tree)) + 1 := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, h₁₂, h₁₃, h₂₃, hT', hstep₁, hstep₂, hstep₃⟩ := h
  have hmem : i = t₁ ∨ i = t₂ ∨ i = t₃ := mem_three_distinct h₁₂ h₁₃ h₂₃
  rw [ThreeIterState.treeSuccLeafSum_stepLeafAt hstep₃ i,
    ThreeIterState.treeSuccLeafSum_stepLeafAt hstep₂ i,
    ThreeIterState.treeSuccLeafSum_stepLeafAt hstep₁ i]
  rcases hmem with rfl | rfl | rfl
  · rw [if_pos rfl, if_neg h₁₂, if_neg h₁₃]
  · rw [if_neg h₁₂.symm, if_pos rfl, if_neg h₂₃]
  · rw [if_neg h₁₃.symm, if_neg h₂₃.symm, if_pos rfl]

/-- Per-tree successor-plus-leaf count of a mixed round: every tree gains
exactly one. -/
theorem ThreeIterState.treeSuccLeafSum_mixedRound {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedRound T T' G G') (i : Fin 3) :
    ((G'.trees i).build.createdSuccCount ((G'.trees i).region.tree) +
      (G'.trees i).build.createdLeafCount ((G'.trees i).region.tree)) =
    ((G.trees i).build.createdSuccCount ((G.trees i).region.tree) +
      (G.trees i).build.createdLeafCount ((G.trees i).region.tree)) + 1 := by
  rcases h with hbal | hleaf
  · exact ThreeIterState.treeSuccLeafSum_balancedRound hbal i
  · exact ThreeIterState.treeSuccLeafSum_leafRound hleaf i

/-- Along a counted mixed chain of `b` balanced rounds and `l` leaf
rounds, every tree's successor-plus-leaf count grows by exactly
`b + l`. -/
theorem ThreeIterState.treeSuccLeafSum_mixedChainCounted {b l : ℕ}
    {T T' : SigmaGenTable} {G G' : ThreeIterState}
    (h : ThreeIterState.MixedChainCounted b l T T' G G') (i : Fin 3) :
    ((G'.trees i).build.createdSuccCount ((G'.trees i).region.tree) +
      (G'.trees i).build.createdLeafCount ((G'.trees i).region.tree)) =
    ((G.trees i).build.createdSuccCount ((G.trees i).region.tree) +
      (G.trees i).build.createdLeafCount ((G.trees i).region.tree)) + (b + l) := by
  induction h with
  | refl T G => simp
  | balanced hchain hround ih =>
    have hstep := ThreeIterState.treeSuccLeafSum_balancedRound hround i
    omega
  | leaf hchain hround ih =>
    have hstep := ThreeIterState.treeSuccLeafSum_leafRound hround i
    omega

/-- Every mixed chain is counted by some numbers of balanced and leaf
rounds. Proved on pair variables so the `ReflTransGen` induction sees
a variable index. -/
theorem ThreeIterState.mixedChain_counted_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.MixedRoundPair X Y) :
    ∃ b l, ThreeIterState.MixedChainCounted b l X.1 Y.1 X.2 Y.2 := by
  induction h with
  | refl => exact ⟨0, 0, ThreeIterState.MixedChainCounted.refl _ _⟩
  | tail hchain hstep ih =>
    obtain ⟨b, l, hcount⟩ := ih
    rcases hstep with hbal | hleaf
    · exact ⟨b + 1, l, ThreeIterState.MixedChainCounted.balanced hcount hbal⟩
    · exact ⟨b, l + 1, ThreeIterState.MixedChainCounted.leaf hcount hleaf⟩

/-- Every mixed chain is counted by some numbers of balanced and leaf
rounds. -/
theorem ThreeIterState.mixedChain_counted {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.MixedChain T T' G G') :
    ∃ b l, ThreeIterState.MixedChainCounted b l T T' G G' :=
  ThreeIterState.mixedChain_counted_aux h

/-- The leaf positions of a scheduled tree with leaf lists `lists`:
`[0, j, k]` for `j` in range and `k` below the `j`-th list's length. -/
def schedLeafPos (lists : List (List ℕ)) : Finset (List ℕ) :=
  ((Finset.range lists.length).sigma
    (fun j => Finset.range (lists.getD j []).length)).image
      (fun p => [0, p.1, p.2])

/-- Membership in the leaf positions, in range form. -/
theorem mem_schedLeafPos {lists : List (List ℕ)} {q : List ℕ} :
    q ∈ schedLeafPos lists ↔
      ∃ j k, j < lists.length ∧ k < (lists.getD j []).length ∧ q = [0, j, k] := by
  simp only [schedLeafPos, Finset.mem_image, Finset.mem_sigma, Finset.mem_range]
  constructor
  · rintro ⟨⟨j, k⟩, ⟨hj, hk⟩, rfl⟩
    exact ⟨j, k, hj, hk, rfl⟩
  · rintro ⟨j, k, hj, hk, rfl⟩
    exact ⟨⟨j, k⟩, ⟨hj, hk⟩, rfl⟩

/-- The total leaf count, as a sum over the lists' lengths. -/
theorem sum_range_getD_length (lists : List (List ℕ)) :
    ∑ j ∈ Finset.range lists.length, (lists.getD j []).length =
      (lists.map List.length).sum := by
  induction lists with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    show (∑ j ∈ Finset.range l.length, (l.getD j []).length) + a.length =
      a.length + (l.map List.length).sum
    rw [ih]; omega

/-- The leaf positions are exactly as numerous as the total leaf count. -/
theorem card_schedLeafPos (lists : List (List ℕ)) :
    (schedLeafPos lists).card = (lists.map List.length).sum := by
  have hinj : Function.Injective (fun p : Σ _ : ℕ, ℕ => [0, p.1, p.2]) := by
    intro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
    have h' : j₁ = j₂ ∧ k₁ = k₂ := by simpa using h
    obtain ⟨rfl, rfl⟩ := h'
    rfl
  rw [schedLeafPos, Finset.card_image_of_injective _ hinj, Finset.card_sigma]
  simp only [Finset.card_range]
  exact sum_range_getD_length lists

/-- A leaf position of the scheduled tree is `[0, j, k]` with `j` and `k`
in range: the root has label `3`, `[0]` has label `2`, `[0, j]` has
label `1`, and positions of length `≥ 4` do not exist. -/
theorem schedTree_isLeaf_pos {B : ℕ} {ss : List ℕ} {q : List ℕ} {n : WTree.{0}}
    (hat : (schedTree B ss).atPath q = some n) (hlabel : n.label = 0) :
    ∃ j k, ∃ hj : j < (schedLeafLists (roomCounts B ss)).length,
      k < ((schedLeafLists (roomCounts B ss))[j]'hj).length ∧ q = [0, j, k] := by
  cases q with
  | nil =>
    rw [WTree.atPath_nil] at hat
    have h3 : (schedTree B ss).label = (2 : Ordinal.{0}) + 1 := by
      show (levelThree [schedLeafLists (roomCounts B ss)]).label =
        (2 : Ordinal.{0}) + 1
      rw [label_levelThree]; norm_cast
    rw [← Option.some.inj hat, h3] at hlabel
    exact (ordinal_zero_ne_add_one hlabel.symm).elim
  | cons a r' =>
    cases r' with
    | nil =>
      have h1 : (levelThree [schedLeafLists (roomCounts B ss)]).atPath [a] =
          some n := hat
      rw [atPath_levelThree] at h1
      cases a with
      | succ a' => simp at h1
      | zero =>
        simp only [List.getElem?_cons_zero, Option.map_some] at h1
        have h2 : (levelTwo (schedLeafLists (roomCounts B ss))).label =
            (1 : Ordinal.{0}) + 1 := by
          rw [label_levelTwo]; norm_cast
        rw [← Option.some.inj h1, h2] at hlabel
        exact (ordinal_zero_ne_add_one hlabel.symm).elim
    | cons b r'' =>
      cases r'' with
      | nil =>
        have h1 : (levelThree [schedLeafLists (roomCounts B ss)]).atPath
            [a, b] = some n := hat
        rw [atPath_levelThree_pair] at h1
        cases a with
        | succ a' => simp at h1
        | zero =>
          simp only [List.getElem?_cons_zero, Option.bind_some] at h1
          obtain ⟨g, hg, hgn⟩ := Option.map_eq_some_iff.mp h1
          have h2 : (levelOne g).label = (0 : Ordinal.{0}) + 1 := by
            rw [label_levelOne]; simp
          rw [← hgn, h2] at hlabel
          exact (ordinal_zero_ne_add_one hlabel.symm).elim
      | cons c r''' =>
        cases r''' with
        | nil =>
          have h1 : (levelThree [schedLeafLists (roomCounts B ss)]).atPath
              [a, b, c] = some n := hat
          rw [atPath_levelThree_triple] at h1
          cases a with
          | succ a' => simp at h1
          | zero =>
            simp only [List.getElem?_cons_zero, Option.bind_some] at h1
            obtain ⟨h', hh1, hh2⟩ := Option.bind_eq_some_iff.mp h1
            obtain ⟨m, hm1, -⟩ := Option.map_eq_some_iff.mp hh2
            have hbnd : b < (schedLeafLists (roomCounts B ss)).length := by
              by_contra hcon
              have hle : (schedLeafLists (roomCounts B ss)).length ≤ b :=
                Nat.le_of_not_lt hcon
              rw [List.getElem?_eq_none_iff.mpr hle] at hh1
              simp at hh1
            have h'eq : h' = (schedLeafLists (roomCounts B ss))[b]'hbnd := by
              have hget := List.getElem?_eq_getElem hbnd
              rw [hh1] at hget
              exact Option.some.inj hget
            have hcnd : c < ((schedLeafLists (roomCounts B ss))[b]'hbnd).length := by
              rw [← h'eq]
              by_contra hcon
              have hle : h'.length ≤ c := Nat.le_of_not_lt hcon
              rw [List.getElem?_eq_none_iff.mpr hle] at hm1
              simp at hm1
            exact ⟨b, c, hbnd, hcnd, rfl⟩
        | cons d rest =>
          have hlong : (schedTree B ss).atPath (a :: b :: c :: d :: rest) =
              none :=
            schedTree_atPath_none_of_long (by simp only [List.length_cons]; omega)
          rw [hlong] at hat
          exact (Option.some_ne_none _ hat.symm).elim

/-- `getD` agrees with `getElem` on in-range indices, at the level of
list lengths. -/
theorem getD_length_eq_getElem_length {lists : List (List ℕ)} {j : ℕ}
    (hj : j < lists.length) :
    (lists.getD j []).length = (lists[j]'hj).length := by
  induction lists generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => rfl
    | succ j' => exact ih (by simpa using hj)

/-- In a complete invariant state on the scheduled variant `k`, the
created successor count is exactly `k + 3` and the created leaf count
is exactly the total leaf count. -/
theorem complete_succLeafCounts {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) {G : ThreeIterState} (hG : G.ThreeInv)
    (hcomp : G.Complete) (i : Fin 3)
    (htree : (G.trees i).region.tree = schedTreeVar i.val)
    (hroot : [] ∈ (G.trees i).build.created) :
    (G.trees i).build.createdSuccCount ((G.trees i).region.tree) = i.val + 3 ∧
    (G.trees i).build.createdLeafCount ((G.trees i).region.tree) =
      ((schedLeafLists (roomCounts i.val
        (0 :: List.replicate (i.val + 2) 0))).map List.length).sum := by
  set lists := schedLeafLists (roomCounts i.val
    (0 :: List.replicate (i.val + 2) 0)) with hlists
  have htree' : (G.trees i).region.tree =
      schedTree i.val (0 :: List.replicate (i.val + 2) 0) := htree
  have hsucc_le : (G.trees i).build.createdSuccCount ((G.trees i).region.tree)
      ≤ i.val + 3 := by
    rw [htree]
    exact BuildState.createdSuccCount_le_schedTreeVar _ _
  have hsucc_ge : i.val + 3 ≤
      (G.trees i).build.createdSuccCount ((G.trees i).region.tree) := by
    have hle : ((schedTreeVar i.val).succPositions.filter
        (fun r => r ≠ [])).card ≤
        (G.trees i).build.createdSuccCount ((G.trees i).region.tree) := by
      rw [htree]
      show ((schedTreeVar i.val).succPositions.filter (fun r => r ≠ [])).card ≤
        ((schedTreeVar i.val).succPositions.filter
          (fun r => r ≠ [] ∧ r ∈ (G.trees i).build.created)).card
      apply Finset.card_le_card
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      refine ⟨hr.1, hr.2, ?_⟩
      have hne : (schedTreeVar i.val).atPath r ≠ none := by
        obtain ⟨n, hat, β, hβ⟩ := (WTree.mem_succPositions).mp hr.1
        rw [hat]; exact Option.some_ne_none _
      have hne' : (G.trees i).region.tree.atPath r ≠ none := by
        rw [htree]; exact hne
      exact complete_all_positions_created hG hcomp i hroot r hne'
    rw [schedTreeVar_succPositions_card] at hle
    exact hle
  have hleaf_le : (G.trees i).build.createdLeafCount ((G.trees i).region.tree) ≤
      (lists.map List.length).sum := by
    rw [← card_schedLeafPos]
    show ((G.trees i).build.created.filter
        (fun q => ∃ n, (G.trees i).region.tree.atPath q = some n ∧
          n.label = 0)).card ≤ (schedLeafPos lists).card
    apply Finset.card_le_card
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨n, hat, hlab⟩ := hq.2
    rw [htree'] at hat
    obtain ⟨j, k, hj, hk, rfl⟩ := schedTree_isLeaf_pos hat hlab
    rw [mem_schedLeafPos]
    refine ⟨j, k, hj, ?_, rfl⟩
    rw [getD_length_eq_getElem_length hj]
    exact hk
  have hleaf_ge : (lists.map List.length).sum ≤
      (G.trees i).build.createdLeafCount ((G.trees i).region.tree) := by
    rw [← card_schedLeafPos]
    show (schedLeafPos lists).card ≤
      ((G.trees i).build.created.filter
        (fun q => ∃ n, (G.trees i).region.tree.atPath q = some n ∧
          n.label = 0)).card
    apply Finset.card_le_card
    intro q hq
    rw [mem_schedLeafPos] at hq
    obtain ⟨j, k, hj, hk, rfl⟩ := hq
    rw [Finset.mem_filter]
    have hk' : k < (lists[j]'hj).length := by
      rw [← getD_length_eq_getElem_length hj]; exact hk
    have hat3 : (schedTree i.val (0 :: List.replicate (i.val + 2) 0)).atPath
        [0, j, k] =
        some (WTree.node 0 (some (((lists)[j]'hj)[k]'hk')) []) :=
      schedTree_atPath_triple i.val _ hj hk'
    refine ⟨?_, ?_⟩
    · have hne : (G.trees i).region.tree.atPath [0, j, k] ≠ none := by
        rw [htree]
        show (schedTree i.val (0 :: List.replicate (i.val + 2) 0)).atPath
          [0, j, k] ≠ none
        rw [hat3]; exact Option.some_ne_none _
      exact complete_all_positions_created hG hcomp i hroot [0, j, k] hne
    · rw [htree]
      show ∃ n, (schedTree i.val (0 :: List.replicate (i.val + 2) 0)).atPath
        [0, j, k] = some n ∧ n.label = 0
      exact ⟨WTree.node 0 (some (((lists)[j]'hj)[k]'hk')) [], by rw [hat3], rfl⟩
  exact ⟨le_antisymm hsucc_le hsucc_ge, le_antisymm hleaf_le hleaf_ge⟩

/-- No mixed chain from the scheduled initial state reaches a complete
state — the counting obstruction. Per tree, successor-plus-leaf grows
by exactly one per round, the initial sum is `0`, and a complete state
needs `15, 46, 125` rounds per tree — impossible. -/
theorem no_mixedChain_to_complete_schedTriple
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund) :
    ∀ (T : SigmaGenTable), ¬ ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.MixedChain T T' (schedTripleInitial fund hfund) G' ∧
        G'.Complete := by
  rintro T ⟨T', G', hchain, hcomp⟩
  obtain ⟨b, l, hcount⟩ := ThreeIterState.mixedChain_counted hchain
  have htree : ∀ i, (G'.trees i).region.tree = schedTreeVar i.val := by
    intro i
    rw [ThreeIterState.mixedChain_region_tree hchain i]
    exact schedTripleInitial_trees_region_tree hfund i
  have hroot : ∀ i, [] ∈ (G'.trees i).build.created := by
    intro i
    exact ThreeIterState.root_mem_created_of_mixedChain hchain i (by
      rw [schedTripleInitial_trees_created hfund i]
      exact Finset.mem_singleton_self [])
  have hGinv : G'.ThreeInv :=
    ThreeIterState.mixedChain_threeInv hchain (schedTripleInitial_threeInv hfund)
  have hsum : ∀ i : Fin 3,
      ((G'.trees i).build.createdSuccCount ((G'.trees i).region.tree) +
        (G'.trees i).build.createdLeafCount ((G'.trees i).region.tree)) =
        b + l := by
    intro i
    have hchain' := ThreeIterState.treeSuccLeafSum_mixedChainCounted hcount i
    have hinit : ((schedTripleInitial fund hfund).trees i).build.createdSuccCount
        (((schedTripleInitial fund hfund).trees i).region.tree) +
      ((schedTripleInitial fund hfund).trees i).build.createdLeafCount
        (((schedTripleInitial fund hfund).trees i).region.tree) = 0 := by
      have hs : ((schedTripleInitial fund hfund).trees i).build.createdSuccCount
          (((schedTripleInitial fund hfund).trees i).region.tree) = 0 :=
        BuildState.createdSuccCount_of_created_eq_singleton _
          (schedTripleInitial_trees_created hfund i)
      have hl : ((schedTripleInitial fund hfund).trees i).build.createdLeafCount
          (((schedTripleInitial fund hfund).trees i).region.tree) = 0 :=
        BuildState.createdLeafCount_of_created_eq_singleton _
          (schedTripleInitial_trees_created hfund i) (by
            rw [schedTripleInitial_trees_region_tree hfund i]
            show (levelThree [schedLeafLists (roomCounts i.val
              (0 :: List.replicate (i.val + 2) 0))]).label ≠ 0
            rw [label_levelThree]
            exact three_ne_zero)
      omega
    rw [hinit] at hchain'
    simpa using hchain'
  obtain ⟨hs0, hl0⟩ := complete_succLeafCounts hfund hGinv hcomp 0 (htree 0) (hroot 0)
  obtain ⟨hs1, hl1⟩ := complete_succLeafCounts hfund hGinv hcomp 1 (htree 1) (hroot 1)
  obtain ⟨hs2, hl2⟩ := complete_succLeafCounts hfund hGinv hcomp 2 (htree 2) (hroot 2)
  have hl0' : (G'.trees 0).build.createdLeafCount ((G'.trees 0).region.tree) = 12 := by
    rw [hl0]; exact schedTriple_totalLeaves.1
  have hl1' : (G'.trees 1).build.createdLeafCount ((G'.trees 1).region.tree) = 42 := by
    rw [hl1]; exact schedTriple_totalLeaves.2.1
  have hl2' : (G'.trees 2).build.createdLeafCount ((G'.trees 2).region.tree) = 120 := by
    rw [hl2]; exact schedTriple_totalLeaves.2.2
  have h15 := hsum 0
  have h46 := hsum 1
  have h125 := hsum 2
  omega

end NoMixedChain

section FundPreservation

/-- A focus step keeps the fundamental sequence. -/
theorem IterState.fund_step (G : IterState) (p : List ℕ) (F : FocusData)
    (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ) :
    (G.step p F Tp nq Xi Xj).fund = G.fund := rfl

/-- A leaf step keeps the fundamental sequence. -/
theorem IterState.fund_leafStep (G : IterState) (p : List ℕ) (n : ℕ)
    (nq : WTree.{0}) :
    (G.leafStep p n nq).fund = G.fund := rfl

/-- Any chain of game steps keeps the fundamental sequence. -/
theorem IterState.fund_eq_of_reflTransGen {G G' : IterState}
    (h : Relation.ReflTransGen IterState.AnyStep G G') :
    G'.fund = G.fund := by
  induction h with
  | refl => rfl
  | tail hchain hstep ih =>
    rcases hstep with hstep | hstep
    · obtain ⟨p, F, Tp, nq, Xi, Xj, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hstep
      rw [IterState.fund_step]
      exact ih
    · obtain ⟨p, n, nq, -, -, -, -, -, rfl⟩ := hstep
      rw [IterState.fund_leafStep]
      exact ih

end FundPreservation

section Interface

/-- A colour-`1` homogeneous triangle of pairwise-good trees: the
conclusion of TSAL-3 (`lem:tsal3`). -/
def Triangle (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (χ : Sym2 (W3Tree fund) → Fin 2) : Prop :=
  ∃ T₁ T₂ T₃ : W3Tree fund,
    WLT T₁.1 T₂.1 ∧ WLT T₂.1 T₃.1 ∧
    GoodPair fund T₁.1 T₂.1 ∧ GoodPair fund T₁.1 T₃.1 ∧ GoodPair fund T₂.1 T₃.1 ∧
    χ s(T₁, T₂) = 1 ∧ χ s(T₁, T₃) = 1 ∧ χ s(T₂, T₃) = 1

/-- The Builder branch (paper step 4): a pairwise-good set of `W₃`
trees of order type `ω ^ (ω ^ 3)` (at `Ordinal.{1}`, the lift of the
ordinal side) that is homogeneous in colour `0`. -/
def BuilderBranch (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund)
    (χ : Sym2 (W3Tree fund) → Fin 2) : Prop :=
  ∃ A : Set (W3Tree fund),
    typeW3 fund hfund A = ω ^ (ω ^ (3 : Ordinal.{1})) ∧
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → χ s(x, y) = 0) ∧
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → GoodPair fund x.1 y.1)

/-- The Erdős–Milner reduction (paper step 6), in the "we can assume,
or we are done" form of the thesis proof of the one-or-two-summand
theorem: either every pair of distinct equal-`Blk` trees has colour
`0`, or there is already a full-order-type `0`-homogeneous set. The
second arm is the already-done case; the first is the assumption
under which the dichotomy is applied. -/
def EMReduction (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund)
    (χ : Sym2 (W3Tree fund) → Fin 2) : Prop :=
  (∀ T S : W3Tree fund, T ≠ S → Blk T.1 = Blk S.1 → χ s(T, S) = 0) ∨
  (∃ A : Set (W3Tree fund),
    typeW3 fund hfund A = ω ^ (ω ^ (3 : Ordinal.{1})) ∧
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → χ s(x, y) = 0)

/-- TSAL-3 (`lem:tsal3`) in conditional form: from a winning Architect
strategy and a reading of a completed scheduled state (supplied by
`IterState.exists_complete_sched_state`, brick 7 part 3), the
colour-`1` triangle. The reading hypothesis is the outstanding gap
(R-σ): the completed state exists; extracting the three trees and
verifying that the three pair projections follow `σ` is not yet
built. -/
theorem tsal3_of_complete_state {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    {B : ℕ} {s₀ : ℕ} {ss' : List ℕ} (hlen : ss'.length = B + s₀ + 2)
    {χ : Sym2 (W3Tree fund) → Fin 2}
    (hwin : ∃ σ, IsWinningArchitect fund σ χ)
    (hread : ∀ G' : IterState, G'.fund = fund →
      Relation.ReflTransGen IterState.AnyStep
        (IterState.initial (schedTree B (s₀ :: ss')) fund hfund
          (schedTree_memW hlen) (schedTab B (s₀ :: ss'))
          (fun _q _n hat h0 => schedTab_spec hlen hfund hat h0)) G' →
      G'.play.Complete → G'.Inv →
      ∃ T₁ T₂ T₃ : W3Tree fund, CompleteStateReading fund G' (Classical.choose hwin) T₁ T₂ T₃) :
    Triangle fund χ := by
  classical
  have hσ : IsWinningArchitect fund (Classical.choose hwin) χ :=
    Classical.choose_spec hwin
  obtain ⟨G', hG'chain, hG'complete, hG'inv, -, -, -⟩ :=
    IterState.exists_complete_sched_state hlen hfund
  have hG'fund : G'.fund = fund :=
    IterState.fund_eq_of_reflTransGen hG'chain
  obtain ⟨T₁, T₂, T₃, hreadT⟩ := hread G' hG'fund hG'chain hG'complete hG'inv
  obtain ⟨h12, h23, hg12, hg13, hg23, hplays⟩ := hreadT
  obtain ⟨hc12, hc13, hc23⟩ :=
    hσ G' hG'fund hG'complete hG'inv T₁ T₂ T₃ ⟨h12, h23, hg12, hg13, hg23, hplays⟩
  exact ⟨T₁, T₂, T₃, h12, h23, hg12, hg13, hg23, hc12, hc13, hc23⟩

/-- The conditional assembly: dichotomy + Builder branch + TSAL-3 +
Erdős–Milner reduction (as explicit hypotheses) give, for one fixed
ordinal colouring, either a `0`-homogeneous set of order type
`ω ^ (ω ^ 3)` or a colour-`1` triangle. -/
theorem gammaThree_of_treeAssembly {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    (hmono : ∀ γ, Order.IsSuccLimit γ → StrictMono (fund γ))
    (hcof : ∀ γ, Order.IsSuccLimit γ → ⨆ k, fund γ k = γ)
    {col : Sym2 (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType → Fin 2}
    (hEM : EMReduction fund hfund (treeColoring fund hfund hmono hcof col))
    (hDich : (∀ T S : W3Tree fund, T ≠ S → Blk T.1 = Blk S.1 →
        treeColoring fund hfund hmono hcof col s(T, S) = 0) →
      (∃ σ, IsWinningArchitect fund σ (treeColoring fund hfund hmono hcof col)) ∨
      BuilderBranch fund hfund (treeColoring fund hfund hmono hcof col))
    (hTSAL3 : (∃ σ, IsWinningArchitect fund σ (treeColoring fund hfund hmono hcof col)) →
      Triangle fund (treeColoring fund hfund hmono hcof col)) :
    (∃ A : Set (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType,
      typeLT A = ω ^ (ω ^ (3 : Ordinal.{0})) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0) ∨
    (∃ x y z : (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      col s(x, y) = 1 ∧ col s(x, z) = 1 ∧ col s(y, z) = 1) := by
  rcases hEM with hEM0 | ⟨A, hA, hhom⟩
  · rcases hDich hEM0 with ⟨σ, hwin⟩ | hbuild
    · obtain ⟨T₁, T₂, T₃, h12, h23, hg12, hg13, hg23, hc12, hc13, hc23⟩ :=
        hTSAL3 ⟨σ, hwin⟩
      exact Or.inr (triangle_of_treeTriangle hfund hmono hcof h12 h23 hc12 hc13 hc23)
    · obtain ⟨A, hA, hhom, -⟩ := hbuild
      exact Or.inl (homogSet_of_treeHomog hfund hmono hcof hA hhom)
  · exact Or.inl (homogSet_of_treeHomog hfund hmono hcof hA hhom)

/-- The `γ = 3` theorem in conditional form: from the Erdős–Milner
reduction, the dichotomy and TSAL-3 — each as an explicit hypothesis
for every ordinal colouring — the statement `Erdos592GammaThree`.
Discharging the three hypotheses is the remaining assembly work. -/
theorem erdos592GammaThree_of_conditional {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    (hmono : ∀ γ, Order.IsSuccLimit γ → StrictMono (fund γ))
    (hcof : ∀ γ, Order.IsSuccLimit γ → ⨆ k, fund γ k = γ)
    (hEM : ∀ col : Sym2 (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType → Fin 2,
      EMReduction fund hfund (treeColoring fund hfund hmono hcof col))
    (hDich : ∀ col : Sym2 (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType → Fin 2,
      (∀ T S : W3Tree fund, T ≠ S → Blk T.1 = Blk S.1 →
        treeColoring fund hfund hmono hcof col s(T, S) = 0) →
      (∃ σ, IsWinningArchitect fund σ (treeColoring fund hfund hmono hcof col)) ∨
      BuilderBranch fund hfund (treeColoring fund hfund hmono hcof col))
    (hTSAL3 : ∀ col : Sym2 (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType → Fin 2,
      (∃ σ, IsWinningArchitect fund σ (treeColoring fund hfund hmono hcof col)) →
      Triangle fund (treeColoring fund hfund hmono hcof col)) :
    Erdos592GammaThree := by
  show PartitionRel (ω ^ (ω ^ (3 : Ordinal.{0})))
  rw [partitionRel_iff_partitionRelColoring]
  intro col
  exact gammaThree_of_treeAssembly hfund hmono hcof (hEM col) (hDich col) (hTSAL3 col)

end Interface

section ThreeTreeTSAL

/-- `σ` is winning for `χ` in the three-tree form: every complete
invariant three-tree state whose three trees can be read off as a
`ThreeTreeReading` yields the colour-`1` triangle. This is the
three-tree reshaping of `IsWinningArchitect` (file header, R-σ (b)):
the single-state form's reading is vacuous on plays
(`completeStateReading_plays_of_chain`) and its tree content cannot
be closed in a σ-tied way at the single-state level, so the winning
notion the dichotomy must produce is this one, over the genuinely
maintained shared plays. -/
def IsWinningArchitectThree (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (σ : ArchitectStrategy) (χ : Sym2 (W3Tree fund) → Fin 2) : Prop :=
  ∀ (G' : ThreeIterState), (∀ i, (G'.trees i).fund = fund) → G'.Complete →
    G'.ThreeInv →
    ∀ T₁ T₂ T₃ : W3Tree fund, ThreeTreeReading fund G' σ T₁ T₂ T₃ →
      χ s(T₁, T₂) = 1 ∧ χ s(T₁, T₃) = 1 ∧ χ s(T₂, T₃) = 1

/-- TSAL-3 (`lem:tsal3`) in three-tree conditional form: from a
completed balanced chain over the chain triple, starting at the
initial three-tree state, whose final table's strategy is winning,
the colour-`1` triangle. The chain's existence is the remaining
hypothesis (R-σ) (a); the reading it yields is discharged by
`threeTreeReading_of_initial_balancedChain`. -/
theorem tsal3_of_threeTreeReading {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    {χ : Sym2 (W3Tree fund) → Fin 2}
    (hchain : ∃ (T T' : SigmaGenTable) (G' : ThreeIterState)
      (tab₁ tab₂ tab₃ : DataTable)
      (hdata₁ : ∀ q n, (chainTree 0).atPath q = some n → n.label ≠ 0 →
        ∃ F : FocusData, tab₁ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
          (F.label : Ordinal) = n.label)
      (hdata₂ : ∀ q n, (chainTree 1).atPath q = some n → n.label ≠ 0 →
        ∃ F : FocusData, tab₂ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
          (F.label : Ordinal) = n.label)
      (hdata₃ : ∀ q n, (chainTree 2).atPath q = some n → n.label ≠ 0 →
        ∃ F : FocusData, tab₃ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
          (F.label : Ordinal) = n.label),
      ThreeIterState.BalancedChain T T'
        (ThreeIterState.initial (chainTree 0) (chainTree 1) (chainTree 2) fund hfund
          (chainTree_memW fund 0) (chainTree_memW fund 1) (chainTree_memW fund 2)
          tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃) G' ∧
      G'.Complete ∧ IsWinningArchitectThree fund T'.σ χ) :
    Triangle fund χ := by
  obtain ⟨T, T', G', tab₁, tab₂, tab₃, hdata₁, hdata₂, hdata₃, hbal, hcomp, hwin⟩ :=
    hchain
  have hfund' : ∀ i, (G'.trees i).fund = fund := fun i =>
    (ThreeIterState.balancedChain_fund hbal i).trans
      (ThreeIterState.initial_trees_fund (chainTree 0) (chainTree 1) (chainTree 2)
        fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
        (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃ i)
  have hinv' : G'.ThreeInv :=
    ThreeIterState.balancedChain_threeInv hbal
      (ThreeIterState.initial_threeInv (chainTree 0) (chainTree 1) (chainTree 2)
        fund hfund (chainTree_memW fund 0) (chainTree_memW fund 1)
        (chainTree_memW fund 2) tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃)
  have hread := threeTreeReading_of_initial_balancedChain hfund
    hdata₁ hdata₂ hdata₃ hbal hcomp
  obtain ⟨hc12, hc13, hc23⟩ := hwin G' hfund' hcomp hinv'
    ⟨chainTree 0, chainTree_memW fund 0⟩ ⟨chainTree 1, chainTree_memW fund 1⟩
    ⟨chainTree 2, chainTree_memW fund 2⟩ hread
  refine ⟨⟨chainTree 0, chainTree_memW fund 0⟩,
    ⟨chainTree 1, chainTree_memW fund 1⟩,
    ⟨chainTree 2, chainTree_memW fund 2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact chainTree_wlt (by omega)
  · exact chainTree_wlt (by omega)
  · exact chainTree_goodPair fund
  · exact chainTree_goodPair fund
  · exact chainTree_goodPair fund
  · exact hc12
  · exact hc13
  · exact hc23

end ThreeTreeTSAL

section CTree

/- Brick 7 part 7 step 4 (2026-12-07 17:xx): the (C) superincreasing-chain
tree family — the static API. Design (see PROGRESS.md, 16:xx round, and
`c_tree_design_20261207.py`): route (A) is dead by the count-first ruling
(leaf values collide, no usable gap), so the line turns to (C).

The (C) design decouples the room ceiling from the leaf counts:
- Table bounds are all `0` (as in the old triple, whose `ss` was already
  all zeros), so a focus step raises the shared bound by exactly `1`
  (`inducedLabel_commonMax = B + boundA + boundB + 1` with `s = 0`).
- Leaf counts grow superincreasingly per group (`L_{j+1} > 3 * D_j + O + …`,
  `D_j` the sum of earlier groups), so room `bound + 1 < C` holds at every
  focus step even though the shared bound grows ~3x faster than any
  single tree's running sum.
- Leaf values use the closed form `v = O + (global step index)`
  `= 7 + 3 * D_j + 3 * j + 3 * i + k` (O = 1, forced by round-1 room:
  `O + k < L₀⁽ᵏ⁾ = k + 2`): values are disjoint across trees
  (`v ≡ 1 + k (mod 3)`), spaced `3` within a group and `6` across a group
  boundary, so freshness is automatic and arbitrarily many leaf rounds
  are possible — killing obstructions 1–3 of the (A) ruling.
- The S1 pairing (margin 0, minimal `T = 681`): leaf-count vectors
  tree 0 `[7, 671]`, tree 1 `[39, 127, 511]`, tree 2 `[7, 31, 127, 511]`;
  boundary rounds `{10, 42, 170}`, each with exactly two focus steps
  (3 balanced rounds, 676 leaf rounds, rounds 1–2 all-focus); 2031 leaf
  steps, values `7 … 2043`. Exactly simulated in Python; the Lean chain
  construction (designated-position DF walk, room, freshness, mixed chain)
  is the next step — this section is the static part only: definitions,
  lengths, `MemW`, `Blk`, `WLT`, `GoodPair`, and the zero-bound table.
  The old `schedTriple` definitions are untouched. -/

/-- The (C) leaf-count vectors (S1 pairing, margin 0): tree `k`'s
level-one groups have these leaf counts, in DF order. -/
def cVec : ℕ → List ℕ
  | 0 => [7, 671]
  | 1 => [39, 127, 511]
  | 2 => [7, 31, 127, 511]
  | _ => []

/-- The (C) leaf lists, group by group: group `j`'s values are
`7 + 3 * D + 3 * j + 3 * i + k` for `i` in `range L`, where `D` is the
sum of earlier groups' counts. `D` and `j` are threaded through the
recursion so the closed form is definitional at every group. -/
def cLeafListsGo (k : ℕ) (D : ℕ) (j : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | L :: Ls =>
    ((List.range L).map (fun i => 7 + 3 * D + 3 * j + 3 * i + k)) ::
      cLeafListsGo k (D + L) (j + 1) Ls

/-- The (C) leaf lists of tree `k`: `cLeafListsGo` from offset `0`,
group `0`, over the tree's count vector. -/
def cLeafLists (k : ℕ) : List (List ℕ) := cLeafListsGo k 0 0 (cVec k)

/-- The (C) tree of rank `k`: the `W₃` tree with one top-level group
whose level-one nodes are the (C) leaf lists. -/
def cTree (k : ℕ) : WTree.{0} := levelThree [cLeafLists k]

/-- The (C) count vectors have length `k + 2` — the level-two
successor counts `2, 3, 4`. -/
theorem cVec_length {k : ℕ} (hk : k < 3) : (cVec k).length = k + 2 := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> rfl

/-- Every entry of a (C) count vector is positive (all are `≥ 7`). -/
theorem cVec_pos {k : ℕ} (hk : k < 3) {L : ℕ} (hL : L ∈ cVec k) : 0 < L := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;>
    simp only [cVec, List.mem_cons, List.not_mem_nil,
      or_false] at hL <;>
    rcases hL with rfl | rfl | rfl | rfl <;> omega

/-- The (C) leaf-list recursion preserves the count list's length. -/
theorem cLeafListsGo_length (k D j : ℕ) (Ls : List ℕ) :
    (cLeafListsGo k D j Ls).length = Ls.length := by
  induction Ls generalizing D j with
  | nil => rfl
  | cons L Ls ih => simp only [cLeafListsGo, List.length_cons, ih]

/-- The (C) leaf lists are as many as the count vector is long. -/
theorem cLeafLists_length (k : ℕ) : (cLeafLists k).length = (cVec k).length :=
  cLeafListsGo_length k 0 0 (cVec k)

/-- The (C) leaf-list recursion preserves the count list, as lengths. -/
theorem cLeafListsGo_lengths (k D j : ℕ) (Ls : List ℕ) :
    (cLeafListsGo k D j Ls).map List.length = Ls := by
  induction Ls generalizing D j with
  | nil => rfl
  | cons L Ls ih =>
    simp only [cLeafListsGo, List.map_cons, List.length_map, List.length_range, ih]

/-- Group `j` of the (C) leaf lists has exactly the `j`-th count's
many leaves. -/
theorem cLeafLists_length_getElem (k : ℕ) {j : ℕ}
    (hj : j < (cLeafLists k).length) :
    ((cLeafLists k)[j]'hj).length =
      (cVec k)[j]'(by rw [← cLeafLists_length]; exact hj) := by
  have hmap : (cLeafLists k).map List.length = cVec k :=
    cLeafListsGo_lengths k 0 0 (cVec k)
  have h1 : ((cLeafLists k).map List.length)[j]? = (cVec k)[j]? := by rw [hmap]
  rw [List.getElem?_eq_getElem (by simpa using hj),
    List.getElem?_eq_getElem (by rw [← cLeafLists_length]; exact hj)] at h1
  have h2 := Option.some.inj h1
  rw [List.getElem_map] at h2
  exact h2

/-- The flattened (C) leaf lists have as many entries as the count
vector sums to. -/
theorem cLeafListsGo_flatten_length (k D j : ℕ) (Ls : List ℕ) :
    (cLeafListsGo k D j Ls).flatten.length = Ls.sum := by
  rw [List.length_flatten, cLeafListsGo_lengths]

/-- The (C) trees have `678 / 677 / 676` leaves respectively. -/
theorem cLeafLists_flatten_length (k : ℕ) :
    (cLeafLists k).flatten.length = (cVec k).sum :=
  cLeafListsGo_flatten_length k 0 0 (cVec k)

/-- The three leaf totals (and hence, with `3 / 4 / 5` focus steps,
the common step total `T = 681`). -/
theorem cVec_sum :
    (cVec 0).sum = 678 ∧ (cVec 1).sum = 677 ∧ (cVec 2).sum = 676 :=
  ⟨rfl, rfl, rfl⟩

/-- Every (C) leaf list is nonempty, when every count is positive. -/
theorem cLeafListsGo_mem_nonempty (k D j : ℕ) (Ls : List ℕ)
    (hpos : ∀ L ∈ Ls, 0 < L) {h : List ℕ}
    (hh : h ∈ cLeafListsGo k D j Ls) : h ≠ [] := by
  induction Ls generalizing D j with
  | nil => simp only [cLeafListsGo, List.not_mem_nil] at hh
  | cons L Ls ih =>
    simp only [cLeafListsGo, List.mem_cons] at hh
    rcases hh with rfl | hh
    · intro hnil
      have hlen : ((List.range L).map
          (fun i => 7 + 3 * D + 3 * j + 3 * i + k)).length = 0 := by
        rw [hnil]; rfl
      rw [List.length_map, List.length_range] at hlen
      have hL : 0 < L := hpos L List.mem_cons_self
      omega
    · exact ih (D + L) (j + 1) (fun M hM => hpos M (List.mem_cons_of_mem _ hM)) hh

/-- Every (C) leaf list is nonempty. -/
theorem cLeafLists_mem_nonempty {k : ℕ} (hk : k < 3) {h : List ℕ}
    (hh : h ∈ cLeafLists k) : h ≠ [] :=
  cLeafListsGo_mem_nonempty k 0 0 (cVec k) (fun _L hL => cVec_pos hk hL) hh

/-- Every value in the flattened (C) leaf lists is at least the
closed-form minimum `7 + 3 * D + 3 * j + k` of its group range. -/
theorem cLeafListsGo_flatten_ge (k D j : ℕ) (Ls : List ℕ) {b : ℕ}
    (hb : b ∈ (cLeafListsGo k D j Ls).flatten) :
    7 + 3 * D + 3 * j + k ≤ b := by
  induction Ls generalizing D j with
  | nil => simp only [cLeafListsGo, List.flatten_nil, List.not_mem_nil] at hb
  | cons L Ls ih =>
    simp only [cLeafListsGo, List.flatten_cons, List.mem_append] at hb
    rcases hb with hb | hb
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
      omega
    · have htail := ih (D := D + L) (j := j + 1) hb
      omega

/-- The flattened (C) leaf lists are strictly increasing: within a
group by the `3 * i` spacing, across groups by the gap of `6`
(the head's largest value is `6` below the tail's smallest). -/
theorem cLeafListsGo_flatten_pairwise (k D j : ℕ) (Ls : List ℕ)
    (hpos : ∀ L ∈ Ls, 0 < L) :
    (cLeafListsGo k D j Ls).flatten.Pairwise (· < ·) := by
  induction Ls generalizing D j with
  | nil => exact List.Pairwise.nil
  | cons L Ls ih =>
    have hL : 0 < L := hpos L List.mem_cons_self
    have hpos' : ∀ M ∈ Ls, 0 < M := fun M hM => hpos M (List.mem_cons_of_mem _ hM)
    have hhead : ((List.range L).map
        (fun i => 7 + 3 * D + 3 * j + 3 * i + k)).Pairwise (· < ·) := by
      refine List.Pairwise.map (fun i => 7 + 3 * D + 3 * j + 3 * i + k) ?_
        (pairwise_range L)
      intro a b hab
      have hab' : a < b := hab
      show 7 + 3 * D + 3 * j + 3 * a + k < 7 + 3 * D + 3 * j + 3 * b + k
      omega
    have htail : (cLeafListsGo k (D + L) (j + 1) Ls).flatten.Pairwise (· < ·) :=
      ih (D + L) (j + 1) hpos'
    have hcross : ∀ a ∈ (List.range L).map
        (fun i => 7 + 3 * D + 3 * j + 3 * i + k),
        ∀ b ∈ (cLeafListsGo k (D + L) (j + 1) Ls).flatten, a < b := by
      intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at hi
      have hbge := cLeafListsGo_flatten_ge k (D + L) (j + 1) Ls hb
      omega
    show ((List.range L).map (fun i => 7 + 3 * D + 3 * j + 3 * i + k) ++
      (cLeafListsGo k (D + L) (j + 1) Ls).flatten).Pairwise (· < ·)
    exact List.pairwise_append.mpr ⟨hhead, htail, hcross⟩

/-- The flattened (C) leaf lists are strictly increasing. -/
theorem cLeafLists_flatten_pairwise {k : ℕ} (hk : k < 3) :
    (cLeafLists k).flatten.Pairwise (· < ·) :=
  cLeafListsGo_flatten_pairwise k 0 0 (cVec k) (fun _L hL => cVec_pos hk hL)

/-- A (C) tree is a genuine `W₃` tree. -/
theorem cTree_memW {fund : Ordinal.{0} → ℕ → Ordinal.{0}} {k : ℕ} (hk : k < 3) :
    MemW fund 3 (cTree k) := by
  apply memW_levelThree
  · intro g hg
    rw [List.mem_singleton] at hg
    subst hg
    refine ⟨?_, ?_⟩
    · have hlen : (cLeafLists k).length = k + 2 := by
        rw [cLeafLists_length, cVec_length hk]
      intro hnil
      rw [hnil, List.length_nil] at hlen
      omega
    · intro h hh
      exact cLeafLists_mem_nonempty hk hh
  · simp
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact cLeafLists_flatten_pairwise hk

/-- Every (C) tree has block type `1`: its root has the single
top-level group as its only child. -/
theorem cTree_blk (k : ℕ) : Blk (cTree k) = 1 := by
  show (levelThree [cLeafLists k]).children.length = 1
  simp

/-- (C) trees are `WLT`-ordered by rank, via the distinct level-two
successor counts `2 < 3 < 4`. -/
theorem cTree_wlt {a b : ℕ} (ha : a < 3) (hb : b < 3) (h : a < b) :
    WLT (cTree a) (cTree b) := by
  show WLT (levelThree [cLeafLists a] : WTree.{0})
    (levelThree [cLeafLists b] : WTree.{0})
  apply wlt_levelThree_singleton
  apply wlt_levelTwo_of_length_lt
  rw [cLeafLists_length, cLeafLists_length, cVec_length ha, cVec_length hb]
  omega

/-- Any two (C) trees form a good pair, by equal block type. -/
theorem cTree_goodPair (fund : Ordinal.{0} → ℕ → Ordinal.{0}) {a b : ℕ} :
    GoodPair fund (cTree a) (cTree b) :=
  goodPair_of_blk_eq (by rw [cTree_blk, cTree_blk])

/-- The (C) table for tree `k`: all bounds `0` — the room decoupling,
the table carries no positive bound anywhere. The root carries the
zero sum (never stepped, but the invariant's table component asks for
a datum at every non-leaf position, root included); `[0]` and
`[0, j]` carry the zero bound at their ranks. -/
def cTab (k : ℕ) : DataTable
  | [] => some (schedDatum (cTree k) 3 ⟨by decide, by decide⟩ 0)
  | [0] => some (schedDatum (levelTwo (cLeafLists k)) 2 ⟨by decide, by decide⟩ 0)
  | [0, j] => ((cLeafLists k)[j]?).map
      (fun ns => schedDatum (levelOne ns) 1 ⟨by decide, by decide⟩ 0)
  | _ => none

theorem cTab_root (k : ℕ) :
    cTab k [] = some (schedDatum (cTree k) 3 ⟨by decide, by decide⟩ 0) := rfl

theorem cTab_zero (k : ℕ) :
    cTab k [0] = some (schedDatum (levelTwo (cLeafLists k)) 2
      ⟨by decide, by decide⟩ 0) := rfl

theorem cTab_pair (k : ℕ) {j : ℕ} (hj : j < (cLeafLists k).length) :
    cTab k [0, j] = some (schedDatum (levelOne ((cLeafLists k)[j]'hj)) 1
      ⟨by decide, by decide⟩ 0) := by
  simp [cTab, List.getElem?_eq_getElem hj]

/-- The level-two node at `[0]` is the (C) leaf-list group. -/
theorem cTree_atPath_zero (k : ℕ) :
    (cTree k).atPath [0] = some (levelTwo (cLeafLists k)) := by
  show (levelThree [cLeafLists k]).atPath [0] = _
  exact atPath_levelThree_of_getElem? (by simp)

/-- The level-one node at `[0, j]` is the `j`-th (C) leaf list. -/
theorem cTree_atPath_pair (k : ℕ) {j : ℕ}
    (hj : j < (cLeafLists k).length) :
    (cTree k).atPath [0, j] = some (levelOne ((cLeafLists k)[j]'hj)) := by
  show (levelThree [cLeafLists k]).atPath [0, j] = _
  exact atPath_levelThree_pair_of_getElem?
    (g := cLeafLists k) (by simp) (List.getElem?_eq_getElem hj)

/-- The leaf at `[0, j, i]` carries the `i`-th terminal value of the
`j`-th (C) leaf list. -/
theorem cTree_atPath_triple (k : ℕ) {j i : ℕ}
    (hj : j < (cLeafLists k).length)
    (hi : i < ((cLeafLists k)[j]'hj).length) :
    (cTree k).atPath [0, j, i] =
      some (WTree.node 0
        (some (((cLeafLists k)[j]'hj)[i]'hi)) []) := by
  show (levelThree [cLeafLists k]).atPath [0, j, i] = _
  exact atPath_levelThree_triple_of_getElem?
    (g := cLeafLists k) (h' := (cLeafLists k)[j]'hj)
    (by simp) (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hi)

/-- No position of length `≥ 4` exists in a (C) tree. -/
theorem cTree_atPath_none_of_long {k : ℕ} {r : List ℕ}
    (h : 4 ≤ r.length) : (cTree k).atPath r = none := by
  obtain ⟨a, b, c, d, rest, rfl⟩ : ∃ a b c d rest, r = a :: b :: c :: d :: rest := by
    cases r with
    | nil => simp at h
    | cons a r1 =>
      cases r1 with
      | nil => simp at h
      | cons b r2 =>
        cases r2 with
        | nil => simp at h
        | cons c r3 =>
          cases r3 with
          | nil => simp at h
          | cons d rest => exact ⟨a, b, c, d, rest, rfl⟩
  show (levelThree [cLeafLists k]).atPath
      (a :: b :: c :: d :: rest) = none
  rw [WTree.atPath_cons, children_levelThree]
  cases a with
  | succ a' => rfl
  | zero =>
    show (levelTwo (cLeafLists k)).atPath
        (b :: c :: d :: rest) = none
    rw [WTree.atPath_cons, children_levelTwo, List.getElem?_map]
    cases hb : (cLeafLists k)[b]? with
    | none => simp
    | some h' =>
      show (levelOne h').atPath (c :: d :: rest) = none
      rw [WTree.atPath_cons, children_levelOne, List.getElem?_map]
      cases hc : h'[c]? with
      | none => simp
      | some m =>
        show (WTree.node 0 (some m) []).atPath (d :: rest) = none
        rw [WTree.atPath_cons]
        rfl

/-- The successor positions of a (C) tree are exactly the root,
the level-two node, and the level-one nodes. -/
theorem cTree_succPositions (k : ℕ) :
    (cTree k).succPositions =
      insert [] (insert [0] ((Finset.range
        (cLeafLists k).length).image (fun j => [0, j]))) := by
  ext r
  rw [WTree.mem_succPositions]
  constructor
  · rintro ⟨n, hat, β, hlabel⟩
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    cases r with
    | nil => exact Or.inl rfl
    | cons a r' =>
      cases r' with
      | nil =>
        have h1 : (levelThree [cLeafLists k]).atPath [a] =
            some n := hat
        rw [atPath_levelThree] at h1
        cases a with
        | zero => exact Or.inr (Or.inl rfl)
        | succ a' => simp at h1
      | cons b r'' =>
        cases r'' with
        | nil =>
          have h1 : (levelThree [cLeafLists k]).atPath
              [a, b] = some n := hat
          rw [atPath_levelThree_pair] at h1
          cases a with
          | succ a' => simp at h1
          | zero =>
            simp only [List.getElem?_cons_zero, Option.bind_some] at h1
            cases hb : (cLeafLists k)[b]? with
            | none => simp [hb] at h1
            | some h' =>
              have hbnd : b < (cLeafLists k).length := by
                by_contra hcon
                have hle : (cLeafLists k).length ≤ b :=
                  Nat.le_of_not_lt hcon
                rw [List.getElem?_eq_none_iff.mpr hle] at hb
                simp at hb
              exact Or.inr (Or.inr ⟨b, hbnd, rfl⟩)
        | cons c r''' =>
          cases r''' with
          | nil =>
            have h1 : (levelThree [cLeafLists k]).atPath
                [a, b, c] = some n := hat
            rw [atPath_levelThree_triple] at h1
            cases a with
            | succ a' => simp at h1
            | zero =>
              simp only [List.getElem?_cons_zero, Option.bind_some] at h1
              obtain ⟨h', -, hh2⟩ := Option.bind_eq_some_iff.mp h1
              obtain ⟨m, -, hm2⟩ := Option.map_eq_some_iff.mp hh2
              rw [← hm2] at hlabel
              change (0 : Ordinal.{0}) = β + 1 at hlabel
              exact absurd hlabel ordinal_zero_ne_add_one
          | cons d rest =>
            have hlong : (cTree k).atPath (a :: b :: c :: d :: rest) =
                none :=
              cTree_atPath_none_of_long (by
                simp only [List.length_cons]; omega)
            rw [hlong] at hat
            exact (Option.some_ne_none _ hat.symm).elim
  · intro hr
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hr
    rcases hr with rfl | rfl | ⟨j', hj'N, rfl⟩
    · exact ⟨cTree k, WTree.atPath_nil _, 2, by
        show (levelThree [cLeafLists k]).label =
          (2 : Ordinal.{0}) + 1
        rw [label_levelThree]
        norm_cast⟩
    · exact ⟨levelTwo (cLeafLists k),
        cTree_atPath_zero k, 1, by
        rw [label_levelTwo]
        norm_cast⟩
    · exact ⟨levelOne ((cLeafLists k)[j']'hj'N),
        cTree_atPath_pair k hj'N, 0, by
        rw [label_levelOne]
        simp⟩

/-- The (C) table meets the invariant's table component at every
non-leaf position of the (C) tree: the datum is legal, its focus
position is the node itself, and its label is the node's label. -/
theorem cTab_spec {k : ℕ} (hk : k < 3)
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {q : List ℕ} {nq : WTree.{0}}
    (hat : (cTree k).atPath q = some nq) (h0 : nq.label ≠ 0) :
    ∃ F, cTab k q = some F ∧ F.Legal ∧ F.pos.1 = nq ∧
      (F.label : Ordinal) = nq.label := by
  have hmemW : MemW fund 3 (cTree k) := cTree_memW hk
  have hsucc : ∃ β, nq.label = β + 1 :=
    WTree.label_ne_zero_isSucc_of_memW_three hfund hmemW hat h0
  have hqmem : q ∈ (cTree k).succPositions :=
    WTree.mem_succPositions.mpr ⟨nq, hat, hsucc⟩
  rw [cTree_succPositions] at hqmem
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hqmem
  rcases hqmem with rfl | rfl | ⟨j, hj, rfl⟩
  · refine ⟨schedDatum (cTree k) 3 ⟨by decide, by decide⟩ 0,
      cTab_root k, schedDatum_legal _ _ _ _, ?_, ?_⟩
    · have hnq : nq = cTree k := by
        rw [WTree.atPath_nil] at hat
        exact (Option.some.inj hat).symm
      rw [schedDatum_pos, hnq]
    · have hnq : nq = cTree k := by
        rw [WTree.atPath_nil] at hat
        exact (Option.some.inj hat).symm
      rw [schedDatum_label, hnq]
      show ((3 : ℕ) : Ordinal.{0}) =
        (levelThree [cLeafLists k]).label
      rw [label_levelThree]
      norm_cast
  · rw [cTab_zero]
    refine ⟨schedDatum (levelTwo (cLeafLists k)) 2
        ⟨by decide, by decide⟩ 0,
      rfl, schedDatum_legal _ _ _ _, ?_, ?_⟩
    · have hnq : nq = levelTwo (cLeafLists k) := by
        rw [cTree_atPath_zero] at hat
        exact (Option.some.inj hat).symm
      rw [schedDatum_pos, hnq]
    · have hnq : nq = levelTwo (cLeafLists k) := by
        rw [cTree_atPath_zero] at hat
        exact (Option.some.inj hat).symm
      rw [schedDatum_label, hnq]
      exact_mod_cast (label_levelTwo _).symm
  · rw [cTab_pair k hj]
    refine ⟨schedDatum
        (levelOne ((cLeafLists k)[j]'hj)) 1
        ⟨by decide, by decide⟩ 0,
      rfl, schedDatum_legal _ _ _ _, ?_, ?_⟩
    · have hnq : nq =
        levelOne ((cLeafLists k)[j]'hj) := by
        rw [cTree_atPath_pair k hj] at hat
        exact (Option.some.inj hat).symm
      rw [schedDatum_pos, hnq]
    · have hnq : nq =
        levelOne ((cLeafLists k)[j]'hj) := by
        rw [cTree_atPath_pair k hj] at hat
        exact (Option.some.inj hat).symm
      rw [schedDatum_label, hnq]
      exact_mod_cast (label_levelOne _).symm

/-- The σ-matched combined table for the (C) triple: at position
`t :: q` it reads tree `t`'s own (C) table at `q`, and `none`
elsewhere. -/
def cTripleTab : DataTable
  | t :: q => cTab t q
  | _ => none

theorem cTripleTab_cons (t : ℕ) (q : List ℕ) :
    cTripleTab (t :: q) = cTab t q := rfl

/-- The designated node of tree `t` of the (C) triple: the
level-two node at position `[0]`. -/
abbrev cTripleNode (t : Fin 3) : WTree.{0} :=
  levelTwo (cLeafLists t.val)

/-- The (C) table datum at the designated node of tree `t`:
label `2`, bound `0`. -/
abbrev cTripleDatum (t : Fin 3) : FocusData :=
  schedDatum (cTripleNode t) 2 ⟨by decide, by decide⟩ 0

/-- The combined table at a tree's designated position `[t, 0]` is
that tree's (C) datum there (bound `0`). -/
theorem cTripleTab_zero (t : Fin 3) :
    cTripleTab [t.val, 0] = some (cTripleDatum t) := by
  show cTab t.val [0] = some (cTripleDatum t)
  rw [cTab_zero]

/-- The initial three-tree state over the (C) triple. -/
noncomputable abbrev cTripleInitial (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund) : ThreeIterState :=
  ThreeIterState.initial (cTree 0) (cTree 1) (cTree 2) fund hfund
    (cTree_memW (by decide)) (cTree_memW (by decide)) (cTree_memW (by decide))
    (cTab 0) (cTab 1) (cTab 2)
    (fun q nq hat h0 => cTab_spec (by decide) hfund hat h0)
    (fun q nq hat h0 => cTab_spec (by decide) hfund hat h0)
    (fun q nq hat h0 => cTab_spec (by decide) hfund hat h0)

/-- The three (C) trees start with equal Φ — the simultaneous-completion
starting point, as for the scheduled triple: every (C) tree has one
root child, so each initial Φ is the single obligation `(3, 1)`. -/
theorem cTriple_initial_phi {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    {tab₁ tab₂ tab₃ : DataTable}
    (hdata₁ : ∀ q n, (cTree 0).atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₁ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₂ : ∀ q n, (cTree 1).atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₂ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₃ : ∀ q n, (cTree 2).atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₃ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (i j : Fin 3) :
    ((ThreeIterState.initial (cTree 0) (cTree 1) (cTree 2) fund hfund
      (cTree_memW (by decide)) (cTree_memW (by decide)) (cTree_memW (by decide))
      tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).trees i).play.phi =
    ((ThreeIterState.initial (cTree 0) (cTree 1) (cTree 2) fund hfund
      (cTree_memW (by decide)) (cTree_memW (by decide)) (cTree_memW (by decide))
      tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃).trees j).play.phi := by
  rw [ThreeIterState.initial_phi, ThreeIterState.initial_phi]
  rcases fin_three_eq i with rfl | rfl | rfl <;>
    rcases fin_three_eq j with rfl | rfl | rfl <;> rfl

/-- The (C) triple discharges the tree content of the extraction, as
the scheduled triple did: `WLT`-ordered with equal `Blk`, hence
pairwise good. -/
theorem threeTreeReading_cTriple {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {G : ThreeIterState} {σ : ArchitectStrategy}
    (hfund : ∀ i, (G.trees i).fund = fund)
    (hcomplete : G.Complete) (hinv : G.ThreeInv)
    (hfol : ∀ k, GamePlay.Follows σ (G.plays k))
    (htree0 : (G.trees 0).region.tree = cTree 0)
    (htree1 : (G.trees 1).region.tree = cTree 1)
    (htree2 : (G.trees 2).region.tree = cTree 2) :
    ThreeTreeReading fund G σ (G.treeW3 fund hfund 0) (G.treeW3 fund hfund 1)
      (G.treeW3 fund hfund 2) := by
  apply threeTreeReading_of_complete hfund hcomplete hinv hfol
  · rw [htree0, htree1]
    exact cTree_wlt (by omega) (by omega) (by omega)
  · rw [htree1, htree2]
    exact cTree_wlt (by omega) (by omega) (by omega)
  · rw [htree0, htree1]
    exact cTree_goodPair fund
  · rw [htree0, htree2]
    exact cTree_goodPair fund
  · rw [htree1, htree2]
    exact cTree_goodPair fund

end CTree

section CChain

/- Brick 7 part 7 step 5 (2026-12-07 18:xx): the (C) chain construction.
The (C) static API is in `CTree`; this section builds the mixed chain
from `cTripleInitial` to a complete state, round by round.

Round structure (see `c_tree_design_20261207.py`, S1 pairing, `T = 681`):
rounds 1–2 are all-focus (three focus steps each), rounds 10, 42, 170
are balanced (two focus steps, one leaf step), every other round is a
leaf round (three leaf steps). The global step index of tree `k`'s
step in round `r` is `3 * (r - 1) + k`; a leaf step's value is
`1 + (global index)`, so from the first leaf step on the shared bound
after global step `i` is exactly `i + 1` — bound evolution as pure
arithmetic, once the steps are built. Room at a focus step of global
index `i` creating a node with `C` children is the exact inequality
`i + 1 < C`; freshness at a leaf step is `i < 1 + i`, automatic.

This section starts with the first two rounds, verified directly
("首两轮直接验"): the (C) initial-state API, the (C) focus-step
lemma (mirror of `stepFocusTableAt_of_schedTreeVar`), and the first
balanced round (bound `0 → 1 → 2 → 3`, tree 0 designated `[0, 0]`).
The step/round index API (`CStep`, `cSteps`, round-kind classification,
room/freshness arithmetic) follows in the same section. -/

/-- The initial three-tree state over the (C) triple satisfies the
three-tree invariants. -/
theorem cTripleInitial_threeInv {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    (cTripleInitial fund hfund).ThreeInv :=
  ThreeIterState.initial_threeInv (cTree 0) (cTree 1) (cTree 2)
    fund hfund
    (cTree_memW (by decide)) (cTree_memW (by decide)) (cTree_memW (by decide))
    (cTab 0) (cTab 1) (cTab 2)
    (fun q nq hat h0 => cTab_spec (by decide) hfund hat h0)
    (fun q nq hat h0 => cTab_spec (by decide) hfund hat h0)
    (fun q nq hat h0 => cTab_spec (by decide) hfund hat h0)

/-- Every tree of the (C) initial state has only the root created. -/
theorem cTripleInitial_trees_created {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((cTripleInitial fund hfund).trees t).build.created = {[]} := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> rfl

/-- Every tree of the (C) initial state has next slot `0` at the
root. -/
theorem cTripleInitial_trees_nextSlot {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((cTripleInitial fund hfund).trees t).build.nextSlot [] = 0 := by
  rcases fin_three_eq t with rfl | rfl | rfl <;>
    · show Nat.find (exists_missing_slot
        ((cTripleInitial fund hfund).trees _).build []) = 0
      rw [Nat.find_eq_iff]
      constructor
      · show [0] ∉ ({[]} : Finset (List ℕ))
        decide
      · intro m hm
        omega

/-- Every tree of the (C) initial state has quota `1` at the root
(the root has one child). -/
theorem cTripleInitial_trees_quota {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((cTripleInitial fund hfund).trees t).build.quota [] = 1 := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> rfl

/-- The table datum at `[0]` of any tree of the (C) initial state is
that tree's (C) datum. -/
theorem cTripleInitial_trees_tab_zero {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((cTripleInitial fund hfund).trees t).tab [0] = some (cTripleDatum t) := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact cTab_zero 0
  · exact cTab_zero 1
  · exact cTab_zero 2

/-- The node at `[0]` of any tree of the (C) initial state is its
level-two node. -/
theorem cTripleInitial_trees_atPath_zero {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((cTripleInitial fund hfund).trees t).region.tree.atPath [0] =
      some (cTripleNode t) := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> exact cTree_atPath_zero _

/-- Every tree of the (C) initial state has bound `0`. -/
theorem cTripleInitial_trees_bound {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((cTripleInitial fund hfund).trees t).strong.bound = 0 := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> rfl

/-- Every tree of the (C) initial state carries the shared
fundamental sequence. -/
theorem cTripleInitial_trees_fund {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((cTripleInitial fund hfund).trees t).fund = fund := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> rfl

/-- The (C) initial state is unfinished: tree `0` still carries the
obligation `(3, 1)`. -/
theorem cTripleInitial_unfinished {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ¬ (cTripleInitial fund hfund).Complete := by
  intro hcomp
  have hunf : PlayState.Unfinished
      (((cTripleInitial fund hfund).trees 0).play) := by
    refine ⟨(3, 1), ?_, by decide⟩
    show (3, (1 : ℕ)) ∈ ({(3, 1)} : Multiset (Ordinal.{0} × ℕ))
    exact Multiset.mem_singleton_self _
  exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf

/-- The node at `[0, 0]` of tree `0` is its first level-one node,
carrying the seven leaf values `7, 10, 13, 16, 19, 22, 25`. -/
theorem cTree_zero_atPath_pair :
    (cTree 0).atPath [0, 0] = some (levelOne [7, 10, 13, 16, 19, 22, 25]) := by
  have hj : (0 : ℕ) < (cLeafLists 0).length := by
    rw [cLeafLists_length, cVec_length (by decide : (0 : ℕ) < 3)]
    decide
  rw [cTree_atPath_pair 0 hj]
  rfl

/-- The σ-generation table with the combined (C) table generates, at a
tree's designated position, the σ-generated datum from that tree's own
(C) datum. -/
theorem SigmaGenTable.genData_cTripleTab {T : SigmaGenTable}
    (hT : T.tab = cTripleTab) {G : ThreeIterState} (t : Fin 3) :
    T.genData G t [t.val, 0] =
      some (sigmaGenData T.σ G t (cTripleDatum t)) := by
  apply SigmaGenTable.genData_of_tab
  rw [hT]
  exact cTripleTab_zero t

/-- A table focus step at a (C) tree's designated node, for any
bound-respecting σ, from any invariant state whose tree `t` still
sits at its (C) initial position with room: the σ-generated datum
has bounds `0, 0` (bound-respecting against the (C) datum's `gSucc`
flags), so the successor realisation applies; the realising step is
then re-pointed at the tree's own table datum — legal and exact,
since the two data agree on the bounds — and the two single-tree
steps coincide, because `IterState.step` only reads a datum's label
and focus position. The step's common maximum is the terminal index
`t + 1` of the designated node. Mirror of
`stepFocusTableAt_of_schedTreeVar`, with the (C) node/datum/table. -/
theorem stepFocusTableAt_of_cTree
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = cTripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[]})
    (hns : (G.trees t).build.nextSlot [] = 0)
    (hquota : 0 < (G.trees t).build.quota [])
    (hdes : (G.trees t).build.IsDesignated [0])
    (htab : (G.trees t).tab [0] = some (cTripleDatum t))
    (hat : (G.trees t).region.tree.atPath [0] = some (cTripleNode t))
    (hroom : (G.trees t).strong.bound + 1 < t.val + 2)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = t.val + 1 ∧
      ThreeIterState.StepFocusTableAt T G
        (G.stepFocus t [] (sigmaGenData T.σ G t (cTripleDatum t)) Tp
          (cTripleNode t) Xi Xj hG hT) t := by
  have hF₂bA : (cTripleDatum t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (cTripleDatum t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (cTripleDatum t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (cTripleDatum t).pos.1 = cTripleNode t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (cTripleNode t).label = 2 := label_levelTwo _
  have hnq0 : (cTripleNode t).label ≠ 0 := by
    rw [hnqlab]
    exact two_ne_zero
  have hchild : (cTripleNode t).children.length = t.val + 2 := by
    show (levelTwo (cLeafLists t.val)).children.length = t.val + 2
    rw [children_length_levelTwo, cLeafLists_length, cVec_length t.isLt]
  set F := sigmaGenData T.σ G t (cTripleDatum t) with hFdef
  have hgen : T.genData G t [t.val, 0] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_of_tab (by rw [hTtab]; exact cTripleTab_zero t)
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = cTripleNode t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (cTripleDatum t).label :=
    sigmaGenData_label _ _ _ _
  have h21 : (cTripleNode t).label = (1 : Ordinal.{0}) + 1 := by
    rw [hnqlab]
    norm_cast
  have hmemW : MemW fund ((1 : Ordinal.{0}) + 1) (cTripleNode t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h21, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (cTripleNode t).children.length := by
    rw [hFbA, hFbB, hchild]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := cTripleDatum t } with hTp₂def
  have hTp₂data : Tp₂.data = cTripleDatum t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (cTripleDatum t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (cTripleDatum t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (cTripleDatum t).Fi = ∅ := rfl
  have hF₂Fj : (cTripleDatum t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (cTripleNode t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h21).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (cTripleNode t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h21).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [] F Tp (cTripleNode t) Xi Xj =
      (G.trees t).step [] (cTripleDatum t) Tp₂ (cTripleNode t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  have hTpMax' : Tp.label.commonMax = t.val + 1 := by
    rw [hTpMax, hchild]
    omega
  refine ⟨Tp, hT, Xi, Xj, hTpMax', ?_⟩
  refine ⟨[], [t.val, 0], F, Tp, cTripleNode t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[], cTripleDatum t, Tp₂, cTripleNode t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    exact Finset.mem_singleton_self []
  · exact hquota
  · rw [hns, List.nil_append]
    exact hdes
  · rw [hns, List.nil_append]
    exact htab
  · exact hF₂legal
  · rw [hns, List.nil_append]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- The first balanced round at the (C) initial state, for any
bound-respecting σ with the σ-matched table: three focus steps in
increasing tree order `0, 1, 2`, so the shared bound grows
`0 → 1 → 2 → 3` and room holds at each step (`bound + 1 < t + 2`).
Tree `0` ends designated at `[0, 0]`, whose node is the first
level-one node `[7, 10, 13, 16, 19, 22, 25]`; the state is unfinished.
Mirror of `balancedRound_of_boundRespecting_initial_data`, with the
(C) node/datum/table. This is round 1 of the (C) chain, verified
directly — the first half of "首两轮直接验". -/
theorem cBalancedRound_one
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = cTripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.BalancedRound T T' (cTripleInitial fund hfund) G' ∧
      G'.bound = 3 ∧
      (G'.trees 0).build.IsDesignated [0, 0] ∧
      (G'.trees 0).region.tree.atPath [0, 0] =
        some (levelOne [7, 10, 13, 16, 19, 22, 25]) ∧
      ¬ G'.Complete := by
  have hG₀ : (cTripleInitial fund hfund).ThreeInv :=
    cTripleInitial_threeInv hfund
  have hb₀ : (cTripleInitial fund hfund).bound = 0 :=
    cTripleInitial_trees_bound hfund 0
  obtain ⟨Tp₀, hT₀, Xi₀, Xj₀, hmax₀, hstep₀⟩ :=
    stepFocusTableAt_of_cTree hfund hTtab hσ hG₀ 0
      (cTripleInitial_trees_created hfund 0)
      (cTripleInitial_trees_nextSlot hfund 0)
      (by have hq := cTripleInitial_trees_quota hfund 0; omega)
      (BuildState.isDesignated_zero_of_initial
        (cTripleInitial_trees_created hfund 0)
        (cTripleInitial_trees_nextSlot hfund 0)
        (by have hq := cTripleInitial_trees_quota hfund 0; omega))
      (cTripleInitial_trees_tab_zero hfund 0)
      (cTripleInitial_trees_atPath_zero hfund 0)
      (by rw [cTripleInitial_trees_bound hfund 0]; decide)
      (cTripleInitial_trees_fund hfund 0)
  set G₁ := (cTripleInitial fund hfund).stepFocus 0 []
      (sigmaGenData T.σ (cTripleInitial fund hfund) 0 (cTripleDatum 0)) Tp₀
      (cTripleNode 0) Xi₀ Xj₀ hG₀ hT₀ with hG₁def
  have hG₁ : G₁.ThreeInv := ThreeIterState.stepFocusTableAt_threeInv hstep₀
  have hb₁ : G₁.bound = 1 := by
    have h := ThreeIterState.stepFocus_bound (cTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (cTripleInitial fund hfund) 0 (cTripleDatum 0)) Tp₀
      (cTripleNode 0) Xi₀ Xj₀ hG₀ hT₀
    rw [hb₀, hmax₀] at h
    exact h
  have hb1 : (G₁.trees 1).build = ((cTripleInitial fund hfund).trees 1).build := by
    rw [hG₁def]
    exact ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have ht1 : (G₁.trees 1).tab = ((cTripleInitial fund hfund).trees 1).tab := by
    rw [hG₁def]
    exact ThreeIterState.stepFocus_tab_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcreated₁ : (G₁.trees 1).build.created = {[]} := by
    rw [hb1]
    exact cTripleInitial_trees_created hfund 1
  have hns₁ : (G₁.trees 1).build.nextSlot [] = 0 := by
    rw [hb1]
    exact cTripleInitial_trees_nextSlot hfund 1
  have hquota₁ : 0 < (G₁.trees 1).build.quota [] := by
    rw [hb1]
    have hq := cTripleInitial_trees_quota hfund 1
    omega
  have hdes₁ : (G₁.trees 1).build.IsDesignated [0] :=
    BuildState.isDesignated_zero_of_initial hcreated₁ hns₁ hquota₁
  have htab₁ : (G₁.trees 1).tab [0] = some (cTripleDatum 1) := by
    rw [ht1]
    exact cTripleInitial_trees_tab_zero hfund 1
  have hat₁ : (G₁.trees 1).region.tree.atPath [0] = some (cTripleNode 1) := by
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_region_tree (cTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (cTripleInitial fund hfund) 0 (cTripleDatum 0)) Tp₀
      (cTripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 1]
    exact cTripleInitial_trees_atPath_zero hfund 1
  have hroom₁ : (G₁.trees 1).strong.bound + 1 < (1 : Fin 3).val + 2 := by
    have hbb : (G₁.trees 1).strong.bound = G₁.bound := ThreeIterState.bound_eq G₁ 1
    rw [hbb, hb₁]
    decide
  have hf1 : (G₁.trees 1).fund = fund := by
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_fund (cTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (cTripleInitial fund hfund) 0 (cTripleDatum 0)) Tp₀
      (cTripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 1]
    exact cTripleInitial_trees_fund hfund 1
  obtain ⟨Tp₁, hT₁, Xi₁, Xj₁, hmax₁, hstep₁⟩ :=
    stepFocusTableAt_of_cTree hfund hTtab hσ hG₁ 1
      hcreated₁ hns₁ hquota₁ hdes₁ htab₁ hat₁ hroom₁ hf1
  set G₂ := G₁.stepFocus 1 []
      (sigmaGenData T.σ G₁ 1 (cTripleDatum 1)) Tp₁
      (cTripleNode 1) Xi₁ Xj₁ hG₁ hT₁ with hG₂def
  have hG₂ : G₂.ThreeInv := ThreeIterState.stepFocusTableAt_threeInv hstep₁
  have hb₂ : G₂.bound = 2 := by
    have h := ThreeIterState.stepFocus_bound G₁ 1 []
      (sigmaGenData T.σ G₁ 1 (cTripleDatum 1)) Tp₁
      (cTripleNode 1) Xi₁ Xj₁ hG₁ hT₁
    rw [hb₁, hmax₁] at h
    exact h
  have hb2 : (G₂.trees 2).build = (G₁.trees 2).build := by
    rw [hG₂def]
    exact ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have ht2 : (G₂.trees 2).tab = (G₁.trees 2).tab := by
    rw [hG₂def]
    exact ThreeIterState.stepFocus_tab_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcreated₂ : (G₂.trees 2).build.created = {[]} := by
    rw [hb2, hG₁def]
    exact cTripleInitial_trees_created hfund 2
  have hns₂ : (G₂.trees 2).build.nextSlot [] = 0 := by
    rw [hb2, hG₁def]
    exact cTripleInitial_trees_nextSlot hfund 2
  have hquota₂ : 0 < (G₂.trees 2).build.quota [] := by
    rw [hb2, hG₁def]
    show (0 : ℕ) < ((cTripleInitial fund hfund).trees 2).build.quota []
    have hq := cTripleInitial_trees_quota hfund 2
    omega
  have hdes₂ : (G₂.trees 2).build.IsDesignated [0] :=
    BuildState.isDesignated_zero_of_initial hcreated₂ hns₂ hquota₂
  have htab₂ : (G₂.trees 2).tab [0] = some (cTripleDatum 2) := by
    rw [ht2, hG₁def]
    exact cTripleInitial_trees_tab_zero hfund 2
  have hat₂ : (G₂.trees 2).region.tree.atPath [0] = some (cTripleNode 2) := by
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_region_tree G₁ 1 []
      (sigmaGenData T.σ G₁ 1 (cTripleDatum 1)) Tp₁
      (cTripleNode 1) Xi₁ Xj₁ hG₁ hT₁ 2]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_region_tree (cTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (cTripleInitial fund hfund) 0 (cTripleDatum 0)) Tp₀
      (cTripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 2]
    exact cTripleInitial_trees_atPath_zero hfund 2
  have hroom₂ : (G₂.trees 2).strong.bound + 1 < (2 : Fin 3).val + 2 := by
    have hbb : (G₂.trees 2).strong.bound = G₂.bound := ThreeIterState.bound_eq G₂ 2
    rw [hbb, hb₂]
    decide
  have hf2 : (G₂.trees 2).fund = fund := by
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_fund G₁ 1 []
      (sigmaGenData T.σ G₁ 1 (cTripleDatum 1)) Tp₁
      (cTripleNode 1) Xi₁ Xj₁ hG₁ hT₁ 2]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_fund (cTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (cTripleInitial fund hfund) 0 (cTripleDatum 0)) Tp₀
      (cTripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 2]
    exact cTripleInitial_trees_fund hfund 2
  obtain ⟨Tp₂, hT₂, Xi₂, Xj₂, hmax₂, hstep₂⟩ :=
    stepFocusTableAt_of_cTree hfund hTtab hσ hG₂ 2
      hcreated₂ hns₂ hquota₂ hdes₂ htab₂ hat₂ hroom₂ hf2
  set G₃ := G₂.stepFocus 2 []
      (sigmaGenData T.σ G₂ 2 (cTripleDatum 2)) Tp₂
      (cTripleNode 2) Xi₂ Xj₂ hG₂ hT₂ with hG₃def
  have hb₃ : G₃.bound = 3 := by
    have h := ThreeIterState.stepFocus_bound G₂ 2 []
        (sigmaGenData T.σ G₂ 2 (cTripleDatum 2)) Tp₂
        (cTripleNode 2) Xi₂ Xj₂ hG₂ hT₂
    rw [hb₂, hmax₂] at h
    exact h
  have hchild0 : (cTripleNode 0).children.length = 2 := by
    show (levelTwo (cLeafLists 0)).children.length = 2
    rw [children_length_levelTwo, cLeafLists_length, cVec_length (by decide : (0 : ℕ) < 3)]
  have hbuild₃ : (G₃.trees 0).build =
      ((cTripleInitial fund hfund).trees 0).build.create [] [0] 2 := by
    rw [hG₃def]
    rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
      cTripleInitial_trees_nextSlot hfund 0, List.nil_append, hchild0]
  have hdes₃ : (G₃.trees 0).build.IsDesignated [0, 0] := by
    rw [hbuild₃]
    exact BuildState.isDesignated_zero_zero_of_initial
      (cTripleInitial_trees_created hfund 0)
      (cTripleInitial_trees_nextSlot hfund 0)
      (cTripleInitial_trees_quota hfund 0)
  have hat₃ : (G₃.trees 0).region.tree.atPath [0, 0] =
      some (levelOne [7, 10, 13, 16, 19, 22, 25]) := by
    rw [hG₃def]
    rw [ThreeIterState.stepFocus_region_tree G₂ 2 []
      (sigmaGenData T.σ G₂ 2 (cTripleDatum 2)) Tp₂
      (cTripleNode 2) Xi₂ Xj₂ hG₂ hT₂ 0]
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_region_tree G₁ 1 []
      (sigmaGenData T.σ G₁ 1 (cTripleDatum 1)) Tp₁
      (cTripleNode 1) Xi₁ Xj₁ hG₁ hT₁ 0]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_region_tree (cTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (cTripleInitial fund hfund) 0 (cTripleDatum 0)) Tp₀
      (cTripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 0]
    exact cTree_zero_atPath_pair
  have hent0 : ((cTripleInitial fund hfund).trees 0).play.entries = [(3, 1)] := rfl
  have hlab0 : ((cTripleInitial fund hfund).trees 0).region.labelAt [] = 3 := by
    rw [Region.labelAt_of_atPath (WTree.atPath_nil _)]
    exact label_levelThree _
  have hFlab0 : (sigmaGenData T.σ (cTripleInitial fund hfund) 0
      (cTripleDatum 0)).label = 2 := by
    rw [sigmaGenData_label]
    rfl
  have hentries₃ : (G₃.trees 0).play.entries = [(2, 2)] := by
    rw [hG₃def]
    rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_play_entries_of_eq]
    show ledgerStep ((cTripleInitial fund hfund).trees 0).play.entries
        (((cTripleInitial fund hfund).trees 0).region.labelAt [])
        (((cTripleInitial fund hfund).trees 0).build.quota [] - 1)
        (cTripleNode 0).children.length
        ((sigmaGenData T.σ (cTripleInitial fund hfund) 0
          (cTripleDatum 0)).label : Ordinal) = [(2, 2)]
    rw [hent0, hlab0, cTripleInitial_trees_quota hfund 0, hchild0, hFlab0]
    simp [ledgerStep]
  have hunf₃ : ¬ G₃.Complete := by
    intro hcomp
    have hunf : (G₃.trees 0).play.Unfinished :=
      ⟨(2, 2), by rw [hentries₃]; exact List.mem_singleton_self _, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  exact ⟨T, G₃,
    ⟨0, 1, 2, T, T, G₁, G₂, by decide, by decide, by decide,
      Or.inl ⟨rfl, hstep₀⟩, ⟨rfl, hstep₁⟩, ⟨rfl, hstep₂⟩⟩,
    hb₃, hdes₃, hat₃, hunf₃⟩

/-- A (C) step of one tree: a focus step creating the node at `pos`
with `children` children, or a leaf step creating the terminal node
at `pos` with value `v`. -/
inductive CStep where
  | focus (pos : List ℕ) (children : ℕ)
  | leaf (pos : List ℕ) (value : ℕ)
deriving DecidableEq, Repr

/-- The (C) step list of one tree's groups, group by group: group `j`
contributes its `L` leaf steps (values from the closed form, threaded
`D`/`j` as in `cLeafListsGo`), then — unless it is the last group —
the focus step creating `[0, j+1]` with the next group's count as its
child count. -/
def cStepsGo (k : ℕ) (D : ℕ) (j : ℕ) : List ℕ → List CStep
  | [] => []
  | [L] => (List.range L).map (fun i => CStep.leaf [0, j, i]
      (7 + 3 * D + 3 * j + 3 * i + k))
  | L :: L' :: Ls =>
    ((List.range L).map (fun i => CStep.leaf [0, j, i]
      (7 + 3 * D + 3 * j + 3 * i + k))) ++
      CStep.focus [0, j + 1] L' ::
      cStepsGo k (D + L) (j + 1) (L' :: Ls)

/-- The (C) step list of tree `k`: the two initial focus steps
creating `[0]` (with `k + 2` children) and `[0, 0]` (with the first
group's count as children), then the group steps. -/
def cSteps (k : ℕ) : List CStep :=
  match cVec k with
  | [] => []
  | L :: Ls => CStep.focus [0] ((L :: Ls).length) :: CStep.focus [0, 0] L ::
      cStepsGo k 0 0 (L :: Ls)

/-- The (C) step list is the two initial focus steps followed by the
group steps. -/
theorem cSteps_cons (k : ℕ) (hk : k < 3) :
    cSteps k = CStep.focus [0] (k + 2) ::
      CStep.focus [0, 0] ((cVec k)[0]'(by rw [cVec_length hk]; omega)) ::
      cStepsGo k 0 0 (cVec k) := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> rfl

/-- The (C) group steps are as long as the leaf counts sum to, plus
one boundary focus step per group but the last. -/
theorem cStepsGo_length (k D j : ℕ) (Ls : List ℕ) :
    (cStepsGo k D j Ls).length = Ls.sum + (Ls.length - 1) := by
  induction Ls generalizing D j with
  | nil => rfl
  | cons L Ls ih =>
    cases Ls with
    | nil =>
      show ((List.range L).map (fun i => CStep.leaf [0, j, i]
          (7 + 3 * D + 3 * j + 3 * i + k))).length =
        [L].sum + ([L].length - 1)
      rw [List.length_map, List.length_range]
      simp
    | cons L' Ls' =>
      have hlen' : 0 < (L' :: Ls').length := by simp
      have hih := ih (D + L) (j + 1)
      show (((List.range L).map (fun i => CStep.leaf [0, j, i]
          (7 + 3 * D + 3 * j + 3 * i + k))) ++
          CStep.focus [0, j + 1] L' ::
            cStepsGo k (D + L) (j + 1) (L' :: Ls')).length =
        (L :: L' :: Ls').sum + ((L :: L' :: Ls').length - 1)
      rw [List.length_append, List.length_map, List.length_range,
        List.length_cons, hih]
      simp only [List.sum_cons, List.length_cons]
      omega

/-- Every (C) tree takes exactly `681` steps. -/
theorem cSteps_length (k : ℕ) (hk : k < 3) : (cSteps k).length = 681 := by
  rw [cSteps_cons k hk]
  simp only [List.length_cons, cStepsGo_length]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> simp [cVec, cVec_length]

/-- Every step of a (C) group list is either a leaf step — whose value
is the closed form in the step's *absolute* index `D + j + t` — or a
boundary focus step creating `[0, j']`, at the index forced by the
partial sums. Proved by induction on the group list, generalizing
the accumulators and the index. -/
theorem cStepsGo_step? (k D j : ℕ) (Ls : List ℕ) (t : ℕ)
    (ht : (cStepsGo k D j Ls)[t]? ≠ none) :
    (∃ j' i, (cStepsGo k D j Ls)[t]? =
        some (CStep.leaf [0, j', i] (7 + 3 * (D + j + t) + k))) ∨
    (∃ j' C, j < j' ∧ j' - j < Ls.length ∧
        (cStepsGo k D j Ls)[t]? = some (CStep.focus [0, j'] C) ∧
        t = (Ls.take (j' - j)).sum + (j' - 1 - j)) := by
  induction Ls generalizing D j t with
  | nil => simp [cStepsGo] at ht
  | cons L Ls ih =>
    cases Ls with
    | nil =>
      have htL : t < L := by
        by_contra hcon
        have hle : L ≤ t := by omega
        have hlen : (cStepsGo k D j [L]).length = L := by
          rw [cStepsGo_length]
          simp
        have hnone : (cStepsGo k D j [L])[t]? = none := by
          rw [List.getElem?_eq_none_iff, hlen]
          exact hle
        exact ht hnone
      left
      refine ⟨j, t, ?_⟩
      show ((List.range L).map (fun i => CStep.leaf [0, j, i]
          (7 + 3 * D + 3 * j + 3 * i + k)))[t]? =
        some (CStep.leaf [0, j, t] (7 + 3 * (D + j + t) + k))
      rw [List.getElem?_map, List.getElem?_range htL, Option.map_some]
      have hval : 7 + 3 * D + 3 * j + 3 * t + k = 7 + 3 * (D + j + t) + k := by
        omega
      rw [hval]
    | cons L' Ls' =>
      have hunfold : cStepsGo k D j (L :: L' :: Ls') =
          ((List.range L).map (fun i => CStep.leaf [0, j, i]
            (7 + 3 * D + 3 * j + 3 * i + k))) ++
            CStep.focus [0, j + 1] L' ::
              cStepsGo k (D + L) (j + 1) (L' :: Ls') := rfl
      have hmaplen : ((List.range L).map (fun i => CStep.leaf [0, j, i]
          (7 + 3 * D + 3 * j + 3 * i + k))).length = L := by
        rw [List.length_map, List.length_range]
      rw [hunfold, List.getElem?_append, hmaplen] at ht ⊢
      by_cases htL : t < L
      · rw [if_pos htL] at ht ⊢
        left
        refine ⟨j, t, ?_⟩
        rw [List.getElem?_map, List.getElem?_range htL, Option.map_some]
        have hval : 7 + 3 * D + 3 * j + 3 * t + k = 7 + 3 * (D + j + t) + k := by
          omega
        rw [hval]
      · rw [if_neg htL] at ht ⊢
        rw [List.getElem?_cons] at ht ⊢
        by_cases htE : t - L = 0
        · right
          refine ⟨j + 1, L', by omega, ?_, ?_, ?_⟩
          · have hpos : 0 < (L' :: Ls').length := by simp
            have hlen : (L :: L' :: Ls').length = (L' :: Ls').length + 1 := rfl
            omega
          · rw [if_pos htE]
          · have h2 : j + 1 - 1 - j = 0 := by omega
            have h3 : j + 1 - j = 1 := by omega
            have htake : ((L :: L' :: Ls').take 1).sum = L := by simp
            rw [h2, h3, htake]
            omega
        · rw [if_neg htE] at ht ⊢
          have ht' : (cStepsGo k (D + L) (j + 1) (L' :: Ls'))[t - (L + 1)]? ≠
              none := by
            have h1 : t - L - 1 = t - (L + 1) := by omega
            rw [h1] at ht
            exact ht
          obtain hleaf | hfocus := ih (D + L) (j + 1) (t - (L + 1)) ht'
          · obtain ⟨j', i, hi⟩ := hleaf
            left
            refine ⟨j', i, ?_⟩
            have h1 : t - L - 1 = t - (L + 1) := by omega
            rw [h1, hi]
            have hval : 7 + 3 * ((D + L) + (j + 1) + (t - (L + 1))) + k =
                7 + 3 * (D + j + t) + k := by omega
            rw [hval]
          · obtain ⟨j', C, hj'1, hj'2, hi, heq⟩ := hfocus
            right
            refine ⟨j', C, by omega, ?_, ?_, ?_⟩
            · have hlen : (L :: L' :: Ls').length = (L' :: Ls').length + 1 := rfl
              omega
            · have h1 : t - L - 1 = t - (L + 1) := by omega
              rw [h1, hi]
            · have htake : (L :: L' :: Ls').take (j' - j) =
                  L :: (L' :: Ls').take (j' - (j + 1)) := by
                have h1 : j' - j = (j' - (j + 1)) + 1 := by omega
                rw [h1, List.take_succ_cons]
              rw [htake]
              simp only [List.sum_cons]
              omega

/-- Skipping the two initial focus steps: the `s + 2`-th step of a
tree is the `s`-th group step. -/
theorem cSteps_getElem?_succ_succ (k : ℕ) (hk : k < 3) (s : ℕ) :
    (cSteps k)[s + 2]? = (cStepsGo k 0 0 (cVec k))[s]? := by
  rw [cSteps_cons k hk]
  show (CStep.focus [0] (k + 2) :: CStep.focus [0, 0] _ ::
      cStepsGo k 0 0 (cVec k))[s + 1 + 1]? = _
  rw [List.getElem?_cons_succ, List.getElem?_cons_succ]

/-- The first two steps of a (C) tree are the focus steps creating
`[0]` and `[0, 0]`. -/
theorem cSteps_head (k : ℕ) (hk : k < 3) :
    (cSteps k)[0]? = some (CStep.focus [0] (k + 2)) ∧
    (cSteps k)[1]? = some (CStep.focus [0, 0]
      ((cVec k)[0]'(by rw [cVec_length hk]; omega))) := by
  constructor
  · rw [cSteps_cons k hk]
    exact List.getElem?_cons_zero
  · rw [cSteps_cons k hk, List.getElem?_cons_succ, List.getElem?_cons_zero]

/-- Every step of a (C) tree is either a leaf step — whose value is
`3 * s + 1 + k`, i.e. one plus the global step index — or one of the
two initial focus steps, or a boundary focus step at the index forced
by the partial sums. -/
theorem cSteps_step? (k : ℕ) (hk : k < 3) (s : ℕ)
    (hs : (cSteps k)[s]? ≠ none) :
    (∃ j i, (cSteps k)[s]? = some (CStep.leaf [0, j, i] (3 * s + 1 + k))) ∨
    (s = 0 ∧ (cSteps k)[s]? = some (CStep.focus [0] (k + 2))) ∨
    (s = 1 ∧ ∃ L, (cSteps k)[s]? = some (CStep.focus [0, 0] L)) ∨
    (∃ j' C, 1 ≤ j' ∧ j' < (cVec k).length ∧
        (cSteps k)[s]? = some (CStep.focus [0, j'] C) ∧
        s = ((cVec k).take j').sum + j' + 1) := by
  cases s with
  | zero =>
    exact Or.inr (Or.inl ⟨rfl, (cSteps_head k hk).1⟩)
  | succ s' =>
    cases s' with
    | zero =>
      exact Or.inr (Or.inr (Or.inl
        ⟨rfl, (cVec k)[0]'(by rw [cVec_length hk]; omega),
          (cSteps_head k hk).2⟩))
    | succ s'' =>
      have hs' : (cStepsGo k 0 0 (cVec k))[s'']? ≠ none := by
        rw [← cSteps_getElem?_succ_succ k hk s'']
        exact hs
      obtain hleaf | hfocus := cStepsGo_step? k 0 0 (cVec k) s'' hs'
      · obtain ⟨j', i, hi⟩ := hleaf
        left
        refine ⟨j', i, ?_⟩
        rw [cSteps_getElem?_succ_succ k hk s'', hi]
        have hval : 7 + 3 * (0 + 0 + s'') + k = 3 * (s'' + 2) + 1 + k := by omega
        rw [hval]
      · obtain ⟨j', C, hj'1, hj'2, hi, heq⟩ := hfocus
        right
        right
        right
        refine ⟨j', C, hj'1, hj'2, ?_, ?_⟩
        · rw [cSteps_getElem?_succ_succ k hk s'', hi]
        · have h1 : s'' = ((cVec k).take (j' - 0)).sum + (j' - 1 - 0) := heq
          simp only [Nat.sub_zero] at h1
          omega

/-- The boundary step indices (0-based) of the (C) trees: the focus
steps after the first two, one per interior group boundary. -/
def cBoundarySteps : ℕ → List ℕ
  | 0 => [9]
  | 1 => [41, 169]
  | 2 => [9, 41, 169]
  | _ => []

/-- A step of a (C) tree is a focus step exactly at the two initial
indices and the boundary indices. -/
theorem cSteps_isFocus_iff (k : ℕ) (hk : k < 3) (s : ℕ) (hs : s < 681) :
    (∃ pos C, (cSteps k)[s]? = some (CStep.focus pos C)) ↔
      s = 0 ∨ s = 1 ∨ s ∈ cBoundarySteps k := by
  constructor
  · rintro ⟨pos, C, hC⟩
    have hsne : (cSteps k)[s]? ≠ none := by rw [hC]; simp
    obtain hleaf | h0 | h1 | hbound := cSteps_step? k hk s hsne
    · obtain ⟨j, i, hi⟩ := hleaf
      rw [hi] at hC
      simp at hC
    · exact Or.inl h0.1
    · exact Or.inr (Or.inl h1.1)
    · obtain ⟨j', C', hj'1, hj'2, hi, heq⟩ := hbound
      right
      right
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl
      · have hlen : (cVec 0).length = 2 := cVec_length (by decide)
        have hj' : j' = 1 := by omega
        subst hj'
        have htake : ((cVec 0).take 1).sum = 7 := by decide
        have hs9 : s = 9 := by omega
        show s ∈ [9]
        rw [hs9]
        simp
      · have hlen : (cVec 1).length = 3 := cVec_length (by decide)
        have hj' : j' = 1 ∨ j' = 2 := by omega
        rcases hj' with rfl | rfl
        · have htake : ((cVec 1).take 1).sum = 39 := by decide
          have hs41 : s = 41 := by omega
          show s ∈ [41, 169]
          rw [hs41]
          simp
        · have htake : ((cVec 1).take 2).sum = 166 := by decide
          have hs169 : s = 169 := by omega
          show s ∈ [41, 169]
          rw [hs169]
          simp
      · have hlen : (cVec 2).length = 4 := cVec_length (by decide)
        have hj' : j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
        rcases hj' with rfl | rfl | rfl
        · have htake : ((cVec 2).take 1).sum = 7 := by decide
          have hs9 : s = 9 := by omega
          show s ∈ [9, 41, 169]
          rw [hs9]
          simp
        · have htake : ((cVec 2).take 2).sum = 38 := by decide
          have hs41 : s = 41 := by omega
          show s ∈ [9, 41, 169]
          rw [hs41]
          simp
        · have htake : ((cVec 2).take 3).sum = 165 := by decide
          have hs169 : s = 169 := by omega
          show s ∈ [9, 41, 169]
          rw [hs169]
          simp
  · rintro (rfl | rfl | hmem)
    · exact ⟨[0], k + 2, (cSteps_head k hk).1⟩
    · exact ⟨[0, 0], (cVec k)[0]'(by rw [cVec_length hk]; omega),
        (cSteps_head k hk).2⟩
    · have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl
      · simp only [cBoundarySteps, List.mem_singleton] at hmem
        subst hmem
        exact ⟨[0, 1], 671, by decide⟩
      · simp only [cBoundarySteps, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨[0, 1], 127, by decide⟩
        · exact ⟨[0, 2], 511, by decide⟩
      · simp only [cBoundarySteps, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact ⟨[0, 1], 31, by decide⟩
        · exact ⟨[0, 2], 127, by decide⟩
        · exact ⟨[0, 3], 511, by decide⟩

/-- A leaf step's value is one plus its global step index. -/
theorem cSteps_leaf_value (k : ℕ) (hk : k < 3) (s : ℕ) (hs : s < 681)
    (pos : List ℕ) (v : ℕ) (h : (cSteps k)[s]? = some (CStep.leaf pos v)) :
    v = 3 * s + 1 + k := by
  have hsne : (cSteps k)[s]? ≠ none := by rw [h]; simp
  obtain hleaf | h0 | h1 | hbound := cSteps_step? k hk s hsne
  · obtain ⟨j, i, hi⟩ := hleaf
    rw [hi] at h
    injection (Option.some.inj h) with _ hv
    exact hv.symm
  · obtain ⟨rfl, h0'⟩ := h0
    rw [h0'] at h
    simp at h
  · obtain ⟨rfl, L, h1'⟩ := h1
    rw [h1'] at h
    simp at h
  · obtain ⟨j', C, _hj1, _hj2, hbound', _heq⟩ := hbound
    rw [hbound'] at h
    simp at h

/-- Room at a focus step: the bound before the step is the global
index `3 * s + k`, so room `bound + 1 < C` is the exact inequality
`3 * s + k + 1 < C` — verified here for every focus step of the
(C) trees, by the step's kind. -/
theorem cStep_room (k : ℕ) (hk : k < 3) (s : ℕ) (hs : s < 681)
    (pos : List ℕ) (C : ℕ) (h : (cSteps k)[s]? = some (CStep.focus pos C)) :
    3 * s + k + 1 < C := by
  have hiff := (cSteps_isFocus_iff k hk s hs).mp ⟨pos, C, h⟩
  rcases hiff with rfl | rfl | hmem
  · have h0 := (cSteps_head k hk).1
    rw [h0] at h
    injection (Option.some.inj h) with _ hC
    omega
  · have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · have h1 : (cSteps 0)[1]? = some (CStep.focus [0, 0] 7) := by decide
      rw [h1] at h
      injection (Option.some.inj h) with _ hC
      omega
    · have h1 : (cSteps 1)[1]? = some (CStep.focus [0, 0] 39) := by decide
      rw [h1] at h
      injection (Option.some.inj h) with _ hC
      omega
    · have h1 : (cSteps 2)[1]? = some (CStep.focus [0, 0] 7) := by decide
      rw [h1] at h
      injection (Option.some.inj h) with _ hC
      omega
  · have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · simp only [cBoundarySteps, List.mem_singleton] at hmem
      subst hmem
      have h9 : (cSteps 0)[9]? = some (CStep.focus [0, 1] 671) := by decide
      rw [h9] at h
      injection (Option.some.inj h) with _ hC
      omega
    · simp only [cBoundarySteps, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl
      · have h41 : (cSteps 1)[41]? = some (CStep.focus [0, 1] 127) := by decide
        rw [h41] at h
        injection (Option.some.inj h) with _ hC
        omega
      · have h169 : (cSteps 1)[169]? = some (CStep.focus [0, 2] 511) := by decide
        rw [h169] at h
        injection (Option.some.inj h) with _ hC
        omega
    · simp only [cBoundarySteps, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · have h9 : (cSteps 2)[9]? = some (CStep.focus [0, 1] 31) := by decide
        rw [h9] at h
        injection (Option.some.inj h) with _ hC
        omega
      · have h41 : (cSteps 2)[41]? = some (CStep.focus [0, 2] 127) := by decide
        rw [h41] at h
        injection (Option.some.inj h) with _ hC
        omega
      · have h169 : (cSteps 2)[169]? = some (CStep.focus [0, 3] 511) := by decide
        rw [h169] at h
        injection (Option.some.inj h) with _ hC
        omega

/-- Freshness at a leaf step: the bound before the step is the global
index `3 * s + k`, and the leaf value is one more — so freshness
`bound < v` is automatic. -/
theorem cStep_fresh (k : ℕ) (hk : k < 3) (s : ℕ) (hs : s < 681)
    (pos : List ℕ) (v : ℕ) (h : (cSteps k)[s]? = some (CStep.leaf pos v)) :
    3 * s + k < v := by
  have hv := cSteps_leaf_value k hk s hs pos v h
  omega

/-- Whether tree `k` takes a focus step in round `r` (1-indexed). -/
def cIsFocus (k r : ℕ) : Bool :=
  decide (r = 1 ∨ r = 2 ∨ (r - 1) ∈ cBoundarySteps k)

/-- The Boolean focus test agrees with the step list. -/
theorem cIsFocus_spec (k : ℕ) (hk : k < 3) (r : ℕ) (hr : 1 ≤ r)
    (hr681 : r ≤ 681) :
    cIsFocus k r = true ↔
      ∃ pos C, (cSteps k)[r - 1]? = some (CStep.focus pos C) := by
  have hs : r - 1 < 681 := by omega
  simp only [cIsFocus, decide_eq_true_eq]
  constructor
  · rintro (rfl | rfl | hmem)
    · exact (cSteps_isFocus_iff k hk 0 (by omega)).mpr (Or.inl rfl)
    · exact (cSteps_isFocus_iff k hk 1 (by omega)).mpr (Or.inr (Or.inl rfl))
    · exact (cSteps_isFocus_iff k hk (r - 1) hs).mpr (Or.inr (Or.inr hmem))
  · intro h
    have hiff := (cSteps_isFocus_iff k hk (r - 1) hs).mp h
    rcases hiff with h0 | h1 | hmem
    · left
      omega
    · right
      left
      omega
    · right
      right
      exact hmem

/-- The kind of round `r` (1-indexed) in the (C) chain. -/
inductive CRoundKind where
  | allFocus
  | balanced
  | leaf
deriving DecidableEq, Repr

/-- Round-kind determination from the round number alone. -/
def cRoundKind (r : ℕ) : CRoundKind :=
  if r = 1 ∨ r = 2 then CRoundKind.allFocus
  else if r = 10 ∨ r = 42 ∨ r = 170 then CRoundKind.balanced
  else CRoundKind.leaf

/-- The round-kind determination is exactly the three-way split on
`{1, 2}`, `{10, 42, 170}`, and the rest. -/
theorem cRoundKind_spec (r : ℕ) :
    (cRoundKind r = CRoundKind.allFocus ↔ r = 1 ∨ r = 2) ∧
    (cRoundKind r = CRoundKind.balanced ↔ r = 10 ∨ r = 42 ∨ r = 170) ∧
    (cRoundKind r = CRoundKind.leaf ↔
      ¬(r = 1 ∨ r = 2 ∨ r = 10 ∨ r = 42 ∨ r = 170)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    by_cases h12 : r = 1 ∨ r = 2
    · exact h12
    · exfalso
      unfold cRoundKind at h
      rw [if_neg h12] at h
      by_cases hb : r = 10 ∨ r = 42 ∨ r = 170
      · rw [if_pos hb] at h
        simp at h
      · rw [if_neg hb] at h
        simp at h
  · intro h
    unfold cRoundKind
    rw [if_pos h]
  · intro h
    by_cases h12 : r = 1 ∨ r = 2
    · unfold cRoundKind at h
      rw [if_pos h12] at h
      simp at h
    · unfold cRoundKind at h
      rw [if_neg h12] at h
      by_cases hb : r = 10 ∨ r = 42 ∨ r = 170
      · exact hb
      · rw [if_neg hb] at h
        simp at h
  · intro h
    by_cases h12 : r = 1 ∨ r = 2
    · rcases h12 with rfl | rfl <;> simp at h
    · unfold cRoundKind
      rw [if_neg h12, if_pos h]
  · intro h
    by_cases h12 : r = 1 ∨ r = 2
    · unfold cRoundKind at h
      rw [if_pos h12] at h
      simp at h
    · unfold cRoundKind at h
      rw [if_neg h12] at h
      by_cases hb : r = 10 ∨ r = 42 ∨ r = 170
      · rw [if_pos hb] at h
        simp at h
      · intro hcontra
        rcases hcontra with (rfl | rfl | rfl | rfl | rfl)
        · exact h12 (Or.inl rfl)
        · exact h12 (Or.inr rfl)
        · exact hb (Or.inl rfl)
        · exact hb (Or.inr (Or.inl rfl))
        · exact hb (Or.inr (Or.inr rfl))
  · intro h
    have h12 : ¬ (r = 1 ∨ r = 2) := by
      rintro (rfl | rfl)
      · exact h (Or.inl rfl)
      · exact h (Or.inr (Or.inl rfl))
    have hb : ¬ (r = 10 ∨ r = 42 ∨ r = 170) := by
      rintro (rfl | rfl | rfl)
      · exact h (Or.inr (Or.inr (Or.inl rfl)))
      · exact h (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact h (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    unfold cRoundKind
    rw [if_neg h12, if_neg hb]

/-- The focus pattern of each round kind: all-focus rounds focus every
tree, balanced rounds focus exactly two (the third takes the leaf
step), leaf rounds focus none. -/
theorem cRound_focus_pattern (r : ℕ) (hr : 1 ≤ r) (hr681 : r ≤ 681) :
    (r = 1 ∨ r = 2 → ∀ k < 3, cIsFocus k r = true) ∧
    (r = 10 → cIsFocus 0 r = true ∧ cIsFocus 1 r = false ∧
      cIsFocus 2 r = true) ∧
    (r = 42 → cIsFocus 0 r = false ∧ cIsFocus 1 r = true ∧
      cIsFocus 2 r = true) ∧
    (r = 170 → cIsFocus 0 r = false ∧ cIsFocus 1 r = true ∧
      cIsFocus 2 r = true) ∧
    (¬(r = 1 ∨ r = 2 ∨ r = 10 ∨ r = 42 ∨ r = 170) →
      ∀ k < 3, cIsFocus k r = false) := by
  have key : ∀ k < 3, cIsFocus k r = true ↔
      r = 1 ∨ r = 2 ∨ (r - 1) ∈ cBoundarySteps k := by
    intro k hk
    rw [cIsFocus_spec k hk r hr hr681]
    rw [cSteps_isFocus_iff k hk (r - 1) (by omega)]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr h)
  have htrue : ∀ k < 3, (r = 1 ∨ r = 2 ∨ (r - 1) ∈ cBoundarySteps k) →
      cIsFocus k r = true := by
    intro k hk h
    exact (key k hk).mpr h
  have hfalse : ∀ k < 3, (¬ (r = 1 ∨ r = 2 ∨ (r - 1) ∈ cBoundarySteps k)) →
      cIsFocus k r = false := by
    intro k hk hne
    cases hbool : cIsFocus k r with
    | true =>
      have htrue' := (key k hk).mp (by rw [hbool])
      exact absurd htrue' hne
    | false => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (rfl | rfl) k hk
    · exact htrue k hk (Or.inl rfl)
    · exact htrue k hk (Or.inr (Or.inl rfl))
  · rintro rfl
    refine ⟨htrue 0 (by decide) ?_, hfalse 1 (by decide) ?_,
      htrue 2 (by decide) ?_⟩ <;> decide
  · rintro rfl
    refine ⟨hfalse 0 (by decide) ?_, htrue 1 (by decide) ?_,
      htrue 2 (by decide) ?_⟩ <;> decide
  · rintro rfl
    refine ⟨hfalse 0 (by decide) ?_, htrue 1 (by decide) ?_,
      htrue 2 (by decide) ?_⟩ <;> decide
  · intro hne k hk
    apply hfalse k hk
    intro hmem
    rcases hmem with h1 | h2 | hmem
    · exact hne (Or.inl h1)
    · exact hne (Or.inr (Or.inl h2))
    · have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl <;>
        simp only [cBoundarySteps, List.mem_cons, List.not_mem_nil,
          or_false] at hmem <;> omega

/-- The first balanced round at the (C) initial state, for any
bound-respecting σ with the σ-matched table: three focus steps in
increasing tree order `0, 1, 2`, so the shared bound grows `0 → 1 → 2`.
No leaf step is needed. -/
theorem cBalancedRound_of_boundRespecting_initial
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = cTripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.BalancedRound T T' (cTripleInitial fund hfund) G' := by
  obtain ⟨T', G', hround, -, -, -, -⟩ :=
    cBalancedRound_one hfund hTtab hσ
  exact ⟨T', G', hround⟩

end CChain

section E1Obstruction

/- Brick 7 part 7 step 6 (2026-12-08 12:xx): the (C) E1 refutation.
The 19:xx round proved the single-chain `levelThree` family
structurally impossible and guessed that multi-top-level-group
`levelThree [A, B, ...]` families would escape the first-boundary
argument, because the step order gains extra focus steps `[1]`,
`[1, 0]`, ... That guess is WRONG, and this section proves the
combinatorial core in Lean: the extra focus steps all occur strictly
after group 0 is exhausted, hence strictly after the earliest
first-boundary round, so the earliest first-boundary round is a
singleton-focus round for EVERY `levelThree` triple, single-chain or
multi-group.

The argument (all steps checked against the Lean sources):
- The designated walk is the lex-minimum pending position
  (`BuildState.IsDesignated`), so tree `k`'s steps in group 0 are:
  focus `[0]`, focus `[0, 0]`, the `g₀[k][0]` leaf steps of `[0, 0]`,
  then the focus step `[0, 1]` at step index `2 + g₀[k][0]`.
- Round 2 is three focus steps `[0, 0]` with `C = g₀[k][0]`; room
  (`FocusStep.IsLegal` needs `B < C - 1`, bound after a focus step is
  `C - 1` by `ThreeIterState.stepFocus_bound`) forces the three
  `g₀[k][0]` pairwise distinct — hence the three `[0, 1]` indices are
  pairwise distinct.
- At the earliest `[0, 1]` index `s* = 2 + min g₀[k][0]`, the other
  two trees are still taking group-0 leaf steps (their leaf runs span
  indices `2 .. 1 + g₀[k][0]`), and every other focus step of those
  trees is at index `0`, `1`, or strictly after `s*` — so round
  `s* + 1` has exactly one focus step, hence is neither a leaf round
  nor a balanced round, hence not a `MixedRound`. A mixed chain must
  step every tree once per round, so no mixed chain exists.

This section proves the step-list part: the general multi-group step
list (`e1Steps`, the count-level analogue of `cSteps`), and the
earliest-first-boundary singleton theorem in its three argmin cases
plus the disjunctive wrapper. The hypothesis taken as given is the
pairwise distinctness of the first leaf-counts; discharging it from a
`MixedChain` needs the chain-semantics step (round-2 room, i.e. the
chain's rounds following the step list), which is the remaining gap
toward a full `no_mixedChain_levelThree` theorem — recorded in
PROGRESS.md. -/

/-- The multi-group analogue of `cStepsGo`: the steps contributed by
one top group's leaf lists, in DF order — group `j`'s leaves, then
(unless last) the focus step creating `[m, j+1]`. Leaf values use the
same closed form as `cStepsGo`, with `j` the GLOBAL leaf-list index
and `D` the running sum of all earlier leaf-lists' counts. -/
def e1StepsGroupGo (k : ℕ) (D : ℕ) (j : ℕ) (m : ℕ) : List ℕ → List CStep
  | [] => []
  | [L] => (List.range L).map (fun i => CStep.leaf [m, j, i]
      (7 + 3 * D + 3 * j + 3 * i + k))
  | L :: L' :: Ls =>
    ((List.range L).map (fun i => CStep.leaf [m, j, i]
      (7 + 3 * D + 3 * j + 3 * i + k))) ++
      CStep.focus [m, j + 1] L' ::
      e1StepsGroupGo k (D + L) (j + 1) m (L' :: Ls)

/-- The steps contributed by one top group: the focus step creating
`[m]` (with the group's leaf-list count as children), the focus step
creating `[m, 0]`, then the group's leaf-list steps. Empty groups
contribute nothing (degenerate; the theorems assume nonempty groups). -/
def e1StepsOneGroup (k : ℕ) (D : ℕ) (j : ℕ) (m : ℕ) : List ℕ → List CStep
  | [] => []
  | L :: Ls => CStep.focus [m] (L :: Ls).length ::
      CStep.focus [m, 0] L ::
      e1StepsGroupGo k D j m (L :: Ls)

/-- The steps of a multi-top-level-group tree, top group by top group. -/
def e1StepsGroups (k : ℕ) (D : ℕ) (j : ℕ) (m : ℕ) : List (List ℕ) → List CStep
  | [] => []
  | g :: gs => e1StepsOneGroup k D j m g ++
      e1StepsGroups k (D + g.sum) (j + g.length) (m + 1) gs

/-- The step list of the `levelThree groups` tree of rank `k`, at
count level (each top group is its list of leaf-counts, as in
`cVec`); the leaf values are the closed form of `cStepsGo`. -/
def e1Steps (k : ℕ) (groups : List (List ℕ)) : List CStep :=
  e1StepsGroups k 0 0 0 groups

/-- The group steps are as long as the leaf counts sum to, plus one
boundary focus step per group but the last. -/
theorem e1StepsGroupGo_length (k D j m : ℕ) (Ls : List ℕ) :
    (e1StepsGroupGo k D j m Ls).length = Ls.sum + (Ls.length - 1) := by
  induction Ls generalizing D j with
  | nil => rfl
  | cons L Ls ih =>
    cases Ls with
    | nil =>
      show ((List.range L).map (fun i => CStep.leaf [m, j, i]
          (7 + 3 * D + 3 * j + 3 * i + k))).length =
        [L].sum + ([L].length - 1)
      rw [List.length_map, List.length_range]
      simp
    | cons L' Ls' =>
      have hlen' : 0 < (L' :: Ls').length := by simp
      have hih := ih (D + L) (j + 1)
      show (((List.range L).map (fun i => CStep.leaf [m, j, i]
          (7 + 3 * D + 3 * j + 3 * i + k))) ++
          CStep.focus [m, j + 1] L' ::
            e1StepsGroupGo k (D + L) (j + 1) m (L' :: Ls')).length =
        (L :: L' :: Ls').sum + ((L :: L' :: Ls').length - 1)
      rw [List.length_append, List.length_map, List.length_range,
        List.length_cons, hih]
      simp only [List.sum_cons, List.length_cons]
      omega

/-- A step inside the first group's leaf run is the corresponding
leaf step, with the closed-form value. -/
theorem e1StepsGroupGo_getElem?_leaf (k D j m : ℕ) {L : ℕ} (Ls : List ℕ)
    (t : ℕ) (ht : t < L) :
    (e1StepsGroupGo k D j m (L :: Ls))[t]? =
      some (CStep.leaf [m, j, t] (7 + 3 * (D + j + t) + k)) := by
  cases Ls with
  | nil =>
    show ((List.range L).map (fun i => CStep.leaf [m, j, i]
        (7 + 3 * D + 3 * j + 3 * i + k)))[t]? = _
    rw [List.getElem?_map, List.getElem?_range ht, Option.map_some]
    have hval : 7 + 3 * D + 3 * j + 3 * t + k = 7 + 3 * (D + j + t) + k := by
      omega
    rw [hval]
  | cons L' Ls' =>
    have hunfold : e1StepsGroupGo k D j m (L :: L' :: Ls') =
        ((List.range L).map (fun i => CStep.leaf [m, j, i]
          (7 + 3 * D + 3 * j + 3 * i + k))) ++
          CStep.focus [m, j + 1] L' ::
            e1StepsGroupGo k (D + L) (j + 1) m (L' :: Ls') := rfl
    rw [hunfold, List.getElem?_append]
    have hmaplen : ((List.range L).map (fun i => CStep.leaf [m, j, i]
        (7 + 3 * D + 3 * j + 3 * i + k))).length = L := by
      rw [List.length_map, List.length_range]
    rw [hmaplen, if_pos ht, List.getElem?_map, List.getElem?_range ht,
      Option.map_some]
    have hval : 7 + 3 * D + 3 * j + 3 * t + k = 7 + 3 * (D + j + t) + k := by
      omega
    rw [hval]

/-- At the index just past the first group's leaf run sits the
boundary focus step creating `[m, j+1]`. -/
theorem e1StepsGroupGo_getElem?_boundary (k D j m : ℕ) {L L' : ℕ}
    (Ls : List ℕ) :
    (e1StepsGroupGo k D j m (L :: L' :: Ls))[L]? =
      some (CStep.focus [m, j + 1] L') := by
  have hunfold : e1StepsGroupGo k D j m (L :: L' :: Ls) =
      ((List.range L).map (fun i => CStep.leaf [m, j, i]
        (7 + 3 * D + 3 * j + 3 * i + k))) ++
        CStep.focus [m, j + 1] L' ::
          e1StepsGroupGo k (D + L) (j + 1) m (L' :: Ls) := rfl
  rw [hunfold, List.getElem?_append]
  have hmaplen : ((List.range L).map (fun i => CStep.leaf [m, j, i]
      (7 + 3 * D + 3 * j + 3 * i + k))).length = L := by
    rw [List.length_map, List.length_range]
  rw [hmaplen, if_neg (Nat.lt_irrefl L)]
  simp

/-- The step list of a tree whose first top group is `L₀ :: Ls₀`:
the two initial focus steps, the first group's steps, then the rest. -/
theorem e1Steps_cons {k : ℕ} {L₀ : ℕ} {Ls₀ : List ℕ} {Gs : List (List ℕ)} :
    e1Steps k ((L₀ :: Ls₀) :: Gs) =
      CStep.focus [0] (L₀ :: Ls₀).length ::
      (CStep.focus [0, 0] L₀ ::
      (e1StepsGroupGo k 0 0 0 (L₀ :: Ls₀) ++
      e1StepsGroups k (L₀ :: Ls₀).sum (L₀ :: Ls₀).length 1 Gs)) := by
  simp [e1Steps, e1StepsGroups, e1StepsOneGroup, List.cons_append]

/-- Skipping the two initial focus steps: the `t + 2`-th step of a
tree is the `t`-th step of its first group's steps onward. -/
theorem e1Steps_getElem?_succ_succ {k : ℕ} {L₀ : ℕ} {Ls₀ : List ℕ}
    {Gs : List (List ℕ)} (t : ℕ) :
    (e1Steps k ((L₀ :: Ls₀) :: Gs))[t + 2]? =
      (e1StepsGroupGo k 0 0 0 (L₀ :: Ls₀) ++
        e1StepsGroups k (L₀ :: Ls₀).sum (L₀ :: Ls₀).length 1 Gs)[t]? := by
  rw [e1Steps_cons]
  show (CStep.focus [0] (L₀ :: Ls₀).length :: (CStep.focus [0, 0] L₀ ::
      (e1StepsGroupGo k 0 0 0 (L₀ :: Ls₀) ++
      e1StepsGroups k (L₀ :: Ls₀).sum (L₀ :: Ls₀).length 1 Gs)))[t + 1 + 1]? = _
  rw [List.getElem?_cons_succ, List.getElem?_cons_succ]

/-- The first two steps of a multi-group tree are the focus steps
creating `[0]` and `[0, 0]`. -/
theorem e1Steps_head {k : ℕ} {L₀ : ℕ} {Ls₀ : List ℕ} {Gs : List (List ℕ)} :
    (e1Steps k ((L₀ :: Ls₀) :: Gs))[0]? =
      some (CStep.focus [0] (L₀ :: Ls₀).length) ∧
    (e1Steps k ((L₀ :: Ls₀) :: Gs))[1]? =
      some (CStep.focus [0, 0] L₀) := by
  constructor
  · rw [e1Steps_cons]
    exact List.getElem?_cons_zero
  · rw [e1Steps_cons, List.getElem?_cons_succ, List.getElem?_cons_zero]

/-- A step inside the first leaf run is the corresponding leaf step. -/
theorem e1Steps_getElem?_leaf {k : ℕ} {L₀ : ℕ} {Ls₀ : List ℕ}
    {Gs : List (List ℕ)} {t : ℕ} (ht : t < L₀) :
    (e1Steps k ((L₀ :: Ls₀) :: Gs))[t + 2]? =
      some (CStep.leaf [0, 0, t] (7 + 3 * t + k)) := by
  rw [e1Steps_getElem?_succ_succ, List.getElem?_append]
  have hlen : (e1StepsGroupGo k 0 0 0 (L₀ :: Ls₀)).length =
      (L₀ :: Ls₀).sum + ((L₀ :: Ls₀).length - 1) :=
    e1StepsGroupGo_length k 0 0 0 (L₀ :: Ls₀)
  rw [if_pos (by rw [hlen]; simp only [List.sum_cons, List.length_cons]; omega)]
  rw [e1StepsGroupGo_getElem?_leaf k 0 0 0 Ls₀ t ht]
  have hval : 7 + 3 * (0 + 0 + t) + k = 7 + 3 * t + k := by omega
  rw [hval]

/-- The first boundary focus step `[0, 1]` sits at step index
`L₀ + 2`, just past the first leaf run. -/
theorem e1Steps_getElem?_firstBoundary {k : ℕ} {L₀ L₁ : ℕ} {r₀ : List ℕ}
    {Gs : List (List ℕ)} :
    (e1Steps k ((L₀ :: L₁ :: r₀) :: Gs))[L₀ + 2]? =
      some (CStep.focus [0, 1] L₁) := by
  rw [e1Steps_getElem?_succ_succ, List.getElem?_append]
  have hlen : (e1StepsGroupGo k 0 0 0 (L₀ :: L₁ :: r₀)).length =
      (L₀ :: L₁ :: r₀).sum + ((L₀ :: L₁ :: r₀).length - 1) :=
    e1StepsGroupGo_length k 0 0 0 (L₀ :: L₁ :: r₀)
  rw [if_pos (by rw [hlen]; simp only [List.sum_cons, List.length_cons]; omega)]
  exact e1StepsGroupGo_getElem?_boundary k 0 0 0 r₀

/-- Earliest-first-boundary singleton, tree 0 minimal: at step index
`a₀ + 2` tree 0 takes its first boundary focus step `[0, 1]`, while
trees 1 and 2 are still taking group-0 leaf steps. -/
theorem e1_firstBoundary_singleton_zero
    {a₀ a₁ a₂ L₁₀ L₁₁ L₁₂ : ℕ} {r₀ r₁ r₂ : List ℕ}
    {Gs₀ Gs₁ Gs₂ : List (List ℕ)}
    (h01 : a₀ < a₁) (h02 : a₀ < a₂) :
    (e1Steps 0 ((a₀ :: L₁₀ :: r₀) :: Gs₀))[a₀ + 2]? =
        some (CStep.focus [0, 1] L₁₀) ∧
    (∃ v, (e1Steps 1 ((a₁ :: L₁₁ :: r₁) :: Gs₁))[a₀ + 2]? =
        some (CStep.leaf [0, 0, a₀] v)) ∧
    (∃ v, (e1Steps 2 ((a₂ :: L₁₂ :: r₂) :: Gs₂))[a₀ + 2]? =
        some (CStep.leaf [0, 0, a₀] v)) := by
  refine ⟨e1Steps_getElem?_firstBoundary, ⟨7 + 3 * a₀ + 1, ?_⟩,
    ⟨7 + 3 * a₀ + 2, ?_⟩⟩
  · exact e1Steps_getElem?_leaf h01
  · exact e1Steps_getElem?_leaf h02

/-- Earliest-first-boundary singleton, tree 1 minimal. -/
theorem e1_firstBoundary_singleton_one
    {a₀ a₁ a₂ L₁₀ L₁₁ L₁₂ : ℕ} {r₀ r₁ r₂ : List ℕ}
    {Gs₀ Gs₁ Gs₂ : List (List ℕ)}
    (h10 : a₁ < a₀) (h12 : a₁ < a₂) :
    (∃ v, (e1Steps 0 ((a₀ :: L₁₀ :: r₀) :: Gs₀))[a₁ + 2]? =
        some (CStep.leaf [0, 0, a₁] v)) ∧
    (e1Steps 1 ((a₁ :: L₁₁ :: r₁) :: Gs₁))[a₁ + 2]? =
        some (CStep.focus [0, 1] L₁₁) ∧
    (∃ v, (e1Steps 2 ((a₂ :: L₁₂ :: r₂) :: Gs₂))[a₁ + 2]? =
        some (CStep.leaf [0, 0, a₁] v)) := by
  refine ⟨⟨7 + 3 * a₁ + 0, ?_⟩, e1Steps_getElem?_firstBoundary,
    ⟨7 + 3 * a₁ + 2, ?_⟩⟩
  · exact e1Steps_getElem?_leaf h10
  · exact e1Steps_getElem?_leaf h12

/-- Earliest-first-boundary singleton, tree 2 minimal. -/
theorem e1_firstBoundary_singleton_two
    {a₀ a₁ a₂ L₁₀ L₁₁ L₁₂ : ℕ} {r₀ r₁ r₂ : List ℕ}
    {Gs₀ Gs₁ Gs₂ : List (List ℕ)}
    (h20 : a₂ < a₀) (h21 : a₂ < a₁) :
    (∃ v, (e1Steps 0 ((a₀ :: L₁₀ :: r₀) :: Gs₀))[a₂ + 2]? =
        some (CStep.leaf [0, 0, a₂] v)) ∧
    (∃ v, (e1Steps 1 ((a₁ :: L₁₁ :: r₁) :: Gs₁))[a₂ + 2]? =
        some (CStep.leaf [0, 0, a₂] v)) ∧
    (e1Steps 2 ((a₂ :: L₁₂ :: r₂) :: Gs₂))[a₂ + 2]? =
        some (CStep.focus [0, 1] L₁₂) := by
  refine ⟨⟨7 + 3 * a₂ + 0, ?_⟩, ⟨7 + 3 * a₂ + 1, ?_⟩,
    e1Steps_getElem?_firstBoundary⟩
  · exact e1Steps_getElem?_leaf h20
  · exact e1Steps_getElem?_leaf h21

/-- Earliest-first-boundary singleton, disjunctive form: when the
three first leaf-counts are pairwise distinct, the earliest
first-boundary round has exactly one focus step — whichever tree
holds the minimum first leaf-count takes its `[0, 1]` focus step
there, and the other two trees take leaf steps. -/
theorem e1_firstBoundary_singleton
    {a₀ a₁ a₂ L₁₀ L₁₁ L₁₂ : ℕ} {r₀ r₁ r₂ : List ℕ}
    {Gs₀ Gs₁ Gs₂ : List (List ℕ)}
    (hdist : a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₁ ≠ a₂) :
    ((e1Steps 0 ((a₀ :: L₁₀ :: r₀) :: Gs₀))[a₀ + 2]? =
        some (CStep.focus [0, 1] L₁₀) ∧
      (∃ v, (e1Steps 1 ((a₁ :: L₁₁ :: r₁) :: Gs₁))[a₀ + 2]? =
        some (CStep.leaf [0, 0, a₀] v)) ∧
      (∃ v, (e1Steps 2 ((a₂ :: L₁₂ :: r₂) :: Gs₂))[a₀ + 2]? =
        some (CStep.leaf [0, 0, a₀] v))) ∨
    ((∃ v, (e1Steps 0 ((a₀ :: L₁₀ :: r₀) :: Gs₀))[a₁ + 2]? =
        some (CStep.leaf [0, 0, a₁] v)) ∧
      (e1Steps 1 ((a₁ :: L₁₁ :: r₁) :: Gs₁))[a₁ + 2]? =
        some (CStep.focus [0, 1] L₁₁) ∧
      (∃ v, (e1Steps 2 ((a₂ :: L₁₂ :: r₂) :: Gs₂))[a₁ + 2]? =
        some (CStep.leaf [0, 0, a₁] v))) ∨
    ((∃ v, (e1Steps 0 ((a₀ :: L₁₀ :: r₀) :: Gs₀))[a₂ + 2]? =
        some (CStep.leaf [0, 0, a₂] v)) ∧
      (∃ v, (e1Steps 1 ((a₁ :: L₁₁ :: r₁) :: Gs₁))[a₂ + 2]? =
        some (CStep.leaf [0, 0, a₂] v)) ∧
      (e1Steps 2 ((a₂ :: L₁₂ :: r₂) :: Gs₂))[a₂ + 2]? =
        some (CStep.focus [0, 1] L₁₂)) := by
  rcases lt_trichotomy a₀ a₁ with h01 | h01 | h01
  · rcases lt_trichotomy a₀ a₂ with h02 | h02 | h02
    · exact Or.inl (e1_firstBoundary_singleton_zero h01 h02)
    · exact absurd h02 hdist.2.1
    · exact Or.inr (Or.inr (e1_firstBoundary_singleton_two h02
        (lt_trans h02 h01)))
  · exact absurd h01 hdist.1
  · rcases lt_trichotomy a₁ a₂ with h12 | h12 | h12
    · exact Or.inr (Or.inl (e1_firstBoundary_singleton_one h01 h12))
    · exact absurd h12 hdist.2.2
    · exact Or.inr (Or.inr (e1_firstBoundary_singleton_two
        (lt_trans h12 h01) h12))

end E1Obstruction

section E3BFS

/- Brick 7 part 7 step 7 (2026-12-08 13:xx): the (C) E3 design -- BFS
designated-position order.

DESIGN SEARCH RESULT (Python, `e3_design_check_20261208.py`, this round):
E3 ADMITS a mixed chain. Under the breadth-first designated-position
order (length first, then lex), a `levelThree` family passes the full
simulation (walk + round kinds + room + equal totals + leaf freshness):
2 groups per tree, phase-A values [[2, 7], [3, 6], [4, 5]] (a-sums all
9, so the focus phase ends at step 10 for all three trees), phase-B
values minimal-valid, last-round values chosen to equalise the totals
at T* = 200. Rounds 1-11 are all 3-focus, the rest leaf rounds. The
lex-order first-boundary obstruction does not survive the change of
order: under BFS all `[0, j]` focuses happen in the front-loaded focus
phase, so no 1-focus round ever occurs.

CORRECTED ROOM MODEL (this round; corrects the 12:xx record and the
`E1Obstruction` header's parenthetical, which claimed round-2 room
forces `g₀[0]` pairwise distinct -- that claim is WRONG):
the shared bound before global step `i` is exactly `i`, NOT `C - 1`
after a focus step. Evidence, all Lean-proved: `cBalancedRound_one`
(round 1's bound grows `0 -> 1 -> 2 -> 3` with the focus label's
commonMax `= B + 1`, the induced label); `FocusData.inducedLabel_commonMax`
(`= B + boundA + boundB + 1`, and `boundA = boundB = 0` for the (C)
data, so commonMax `= B + 1`); `cStep_room` (room at a focus step at
per-tree step index `s` is `3 * s + k + 1 < C`); `IterState.step_needs_room`
(`B + 1 < C`). Hence a focus step at global index `i` needs `i + 1 < C`,
and a leaf step at global index `i` needs value `> i` (take `i + 1`).
Room depends only on the ROUND NUMBER, not on accumulated `C`'s. In
particular S1's round 2 (`C = 7, 39, 7`) PASSES (sorted `7, 7, 39`
against bounds `4, 5, 6`), and round-2 room does NOT force `g₀[0]`
pairwise distinct. CONSEQUENCE for `no_mixedChain_levelThree`: the
missing step as stated in the 12:xx record ("`MixedChain` ⇒ `g₀[0]`
pairwise distinct, from round-2 room") is NOT provable -- the full
theorem must be conditional on distinctness (then the first-boundary
singleton gives the 1-focus round), or stated for a different family.
The E1 refutation itself stands: it is about round KINDS, not room.

This section builds the BFS step tables (`bfsSteps`, the analogue of
`e1Steps`/`cSteps` for the BFS walk) and their length API; the round
analysis (no 1-focus round + room for the constructed family) follows. -/

/-- Phase A of the BFS walk: one focus step `[m]` per top group, with
`C` = the group's leaf-list count. -/
def bfsStepsA : ℕ → List (List ℕ) → List CStep
  | _, [] => []
  | m, g :: gs => CStep.focus [m] g.length :: bfsStepsA (m + 1) gs

/-- One group's phase-B steps: focus steps `[m, j]` with `C` = the
leaf-list's leaf count. -/
def bfsStepsBOne (m : ℕ) : ℕ → List ℕ → List CStep
  | _, [] => []
  | j, L :: Ls => CStep.focus [m, j] L :: bfsStepsBOne m (j + 1) Ls

/-- Phase B of the BFS walk: the `[m, j]` focus steps, group by group. -/
def bfsStepsB : ℕ → List (List ℕ) → List CStep
  | _, [] => []
  | m, g :: gs => bfsStepsBOne m 0 g ++ bfsStepsB (m + 1) gs

/-- One group's phase-C steps: the leaf steps `[m, j, i]`, with value
`3 * (F + D + i) + k + 1` where `F` is the total number of focus steps
and `D` the running sum of earlier leaf-lists' counts -- so the value
is one more than the global step index `3 * (F + D + i) + k`. -/
def bfsStepsCOne (k F D : ℕ) (m j : ℕ) : List ℕ → List CStep
  | [] => []
  | L :: Ls =>
    ((List.range L).map (fun i => CStep.leaf [m, j, i]
      (3 * (F + D + i) + k + 1))) ++
      bfsStepsCOne k F (D + L) m (j + 1) Ls

/-- Phase C of the BFS walk: the leaf steps, group by group. -/
def bfsStepsC (k F D : ℕ) : ℕ → List (List ℕ) → List CStep
  | _, [] => []
  | m, g :: gs => bfsStepsCOne k F D m 0 g ++
      bfsStepsC k F (D + g.sum) (m + 1) gs

/-- The BFS step list of the `levelThree groups` tree of rank `k`: all
`[m]` focuses, then all `[m, j]` focuses, then all leaves. `F` is the
total number of focus steps. -/
def bfsSteps (k : ℕ) (groups : List (List ℕ)) : List CStep :=
  let F := groups.length + (groups.map List.length).sum
  bfsStepsA 0 groups ++ bfsStepsB 0 groups ++
    bfsStepsC k F 0 0 groups

/-- Phase A is as long as the number of top groups. -/
theorem bfsStepsA_length (m : ℕ) (groups : List (List ℕ)) :
    (bfsStepsA m groups).length = groups.length := by
  induction groups generalizing m with
  | nil => rfl
  | cons g gs ih =>
    show (CStep.focus [m] g.length :: bfsStepsA (m + 1) gs).length = _
    rw [List.length_cons, ih, List.length_cons]

/-- One group's phase-B steps are as long as its leaf-list count. -/
theorem bfsStepsBOne_length (m j : ℕ) (g : List ℕ) :
    (bfsStepsBOne m j g).length = g.length := by
  induction g generalizing j with
  | nil => rfl
  | cons L Ls ih =>
    show (CStep.focus [m, j] L :: bfsStepsBOne m (j + 1) Ls).length = _
    rw [List.length_cons, ih, List.length_cons]

/-- Phase B is as long as the total leaf-list count. -/
theorem bfsStepsB_length (m : ℕ) (groups : List (List ℕ)) :
    (bfsStepsB m groups).length = (groups.map List.length).sum := by
  induction groups generalizing m with
  | nil => rfl
  | cons g gs ih =>
    show (bfsStepsBOne m 0 g ++ bfsStepsB (m + 1) gs).length = _
    rw [List.length_append, bfsStepsBOne_length, ih]
    simp [List.map_cons, List.sum_cons]

/-- One group's phase-C steps are as long as its leaf count. -/
theorem bfsStepsCOne_length (k F D m j : ℕ) (g : List ℕ) :
    (bfsStepsCOne k F D m j g).length = g.sum := by
  induction g generalizing D j with
  | nil => rfl
  | cons L Ls ih =>
    show (((List.range L).map (fun i => CStep.leaf [m, j, i]
        (3 * (F + D + i) + k + 1))) ++
        bfsStepsCOne k F (D + L) m (j + 1) Ls).length = _
    rw [List.length_append, List.length_map, List.length_range, ih]
    simp [List.sum_cons]

/-- Phase C is as long as the total leaf count. -/
theorem bfsStepsC_length (k F D m : ℕ) (groups : List (List ℕ)) :
    (bfsStepsC k F D m groups).length = (groups.map List.sum).sum := by
  induction groups generalizing D m with
  | nil => rfl
  | cons g gs ih =>
    show (bfsStepsCOne k F D m 0 g ++
        bfsStepsC k F (D + g.sum) (m + 1) gs).length = _
    rw [List.length_append, bfsStepsCOne_length, ih]
    simp [List.map_cons, List.sum_cons]

/-- The BFS step list is as long as groups + leaf-lists + leaves. -/
theorem bfsSteps_length (k : ℕ) (groups : List (List ℕ)) :
    (bfsSteps k groups).length =
      groups.length + (groups.map List.length).sum +
        (groups.map List.sum).sum := by
  show (bfsStepsA 0 groups ++ bfsStepsB 0 groups ++
      bfsStepsC k (groups.length + (groups.map List.length).sum) 0 0
        groups).length = _
  rw [List.length_append, List.length_append, bfsStepsA_length,
    bfsStepsB_length, bfsStepsC_length]

end E3BFS

section E3Rounds

/- Brick 7 part 7 step 8 (2026-12-08 14:xx): the (C) E3 round analysis.

The BFS step tables (`bfsSteps`) are the static walk of the E3 order.
This section proves their index API (which step sits at which per-tree
index, in which phase) and the round analysis of the construction
family from the design search (`e3_design_check_20261208.py` part (C)):

  family: tree 0 `[[10, 11], [15, 19, 20, 24, 28, 29, 33]]`,
          tree 1 `[[8, 12, 16], [17, 21, 25, 26, 30, 34]]`,
          tree 2 `[[9, 13, 14, 18], [22, 23, 27, 31, 32]]`.

Each tree takes 200 steps; the focus phase is 11 steps long (2 top
groups + 9 leaf-lists), so rounds 0-10 are all-focus rounds and rounds
11-199 are all-leaf rounds, with leaf value `3 * r + k + 1` (global
index + 1, fresh by construction). Room in a focus round is checked
against the sorted child counts: in round `r` (0-based) the three
focus steps face bounds `3r, 3r+1, 3r+2` in application order, so with
the focuses applied ascending by `C` the sorted counts must clear
`3r+2, 3r+3, 3r+4` (the simulator's `need`); the design is exactly
tight (slack 1 in every focus round).

Downstream: realising these tables as a `MixedChain` still needs the
(R-σ) `MatchedAt` cooperation (the step tables fix the walk; the
actual steps need σ to answer the scheduled moves) and the
`cStep`-style step lemmas for the BFS order. What is proved here is
the complete static round analysis. -/

/-- A step inside phase A is the focus step creating `[m + t]`. -/
theorem bfsStepsA_getElem?_focus (m : ℕ) (groups : List (List ℕ)) (t : ℕ)
    (ht : t < groups.length) :
    ∃ C, (bfsStepsA m groups)[t]? = some (CStep.focus [m + t] C) := by
  induction groups generalizing m t with
  | nil => simp at ht
  | cons g gs ih =>
    cases t with
    | zero =>
      refine ⟨g.length, ?_⟩
      show (CStep.focus [m] g.length :: bfsStepsA (m + 1) gs)[0]? = _
      exact List.getElem?_cons_zero
    | succ t =>
      have ht' : t < gs.length := by
        simp only [List.length_cons] at ht
        omega
      obtain ⟨C, hC⟩ := ih (m + 1) t ht'
      refine ⟨C, ?_⟩
      show (CStep.focus [m] g.length :: bfsStepsA (m + 1) gs)[t + 1]? = _
      rw [List.getElem?_cons_succ]
      have hpos : m + 1 + t = m + (t + 1) := by omega
      rw [← hpos]
      exact hC

/-- A step inside one group's phase-B run is the focus step creating
`[m, j + t]`. -/
theorem bfsStepsBOne_getElem?_focus (m j : ℕ) (g : List ℕ) (t : ℕ)
    (ht : t < g.length) :
    ∃ C, (bfsStepsBOne m j g)[t]? = some (CStep.focus [m, j + t] C) := by
  induction g generalizing j t with
  | nil => simp at ht
  | cons L Ls ih =>
    cases t with
    | zero =>
      refine ⟨L, ?_⟩
      show (CStep.focus [m, j] L :: bfsStepsBOne m (j + 1) Ls)[0]? = _
      exact List.getElem?_cons_zero
    | succ t =>
      have ht' : t < Ls.length := by
        simp only [List.length_cons] at ht
        omega
      obtain ⟨C, hC⟩ := ih (j + 1) t ht'
      refine ⟨C, ?_⟩
      show (CStep.focus [m, j] L :: bfsStepsBOne m (j + 1) Ls)[t + 1]? = _
      rw [List.getElem?_cons_succ]
      have hpos : j + 1 + t = j + (t + 1) := by omega
      rw [← hpos]
      exact hC

/-- A step inside phase B is a focus step. -/
theorem bfsStepsB_getElem?_focus (m : ℕ) (groups : List (List ℕ)) (t : ℕ)
    (ht : t < (groups.map List.length).sum) :
    ∃ pos C, (bfsStepsB m groups)[t]? = some (CStep.focus pos C) := by
  induction groups generalizing m t with
  | nil => simp at ht
  | cons g gs ih =>
    have hunfold : bfsStepsB m (g :: gs) =
        bfsStepsBOne m 0 g ++ bfsStepsB (m + 1) gs := rfl
    rw [hunfold, List.getElem?_append]
    have hlen1 : (bfsStepsBOne m 0 g).length = g.length :=
      bfsStepsBOne_length m 0 g
    rw [hlen1]
    by_cases htL : t < g.length
    · rw [if_pos htL]
      obtain ⟨C, hC⟩ := bfsStepsBOne_getElem?_focus m 0 g t htL
      exact ⟨_, _, hC⟩
    · rw [if_neg htL]
      have ht' : t - g.length < (gs.map List.length).sum := by
        simp only [List.map_cons, List.sum_cons] at ht
        omega
      obtain ⟨pos, C, hC⟩ := ih (m + 1) (t - g.length) ht'
      exact ⟨pos, C, hC⟩

/-- A step inside one group's phase-C run is the leaf step whose value
is one more than its global index `3 * (F + D + t) + k`. -/
theorem bfsStepsCOne_getElem?_leaf (k F D : ℕ) (m j : ℕ) (g : List ℕ) (t : ℕ)
    (ht : t < g.sum) :
    ∃ pos, (bfsStepsCOne k F D m j g)[t]? =
      some (CStep.leaf pos (3 * (F + D + t) + k + 1)) := by
  induction g generalizing D j t with
  | nil => simp at ht
  | cons L Ls ih =>
    have hunfold : bfsStepsCOne k F D m j (L :: Ls) =
        ((List.range L).map (fun i => CStep.leaf [m, j, i]
          (3 * (F + D + i) + k + 1))) ++
          bfsStepsCOne k F (D + L) m (j + 1) Ls := rfl
    rw [hunfold, List.getElem?_append]
    have hmaplen : ((List.range L).map (fun i => CStep.leaf [m, j, i]
        (3 * (F + D + i) + k + 1))).length = L := by
      rw [List.length_map, List.length_range]
    rw [hmaplen]
    by_cases htL : t < L
    · rw [if_pos htL, List.getElem?_map, List.getElem?_range htL,
        Option.map_some]
      refine ⟨[m, j, t], ?_⟩
      rfl
    · rw [if_neg htL]
      have ht' : t - L < Ls.sum := by
        simp only [List.sum_cons] at ht
        omega
      obtain ⟨pos, hpos⟩ := ih (D + L) (j + 1) (t - L) ht'
      refine ⟨pos, ?_⟩
      have hval : 3 * (F + (D + L) + (t - L)) + k + 1 =
          3 * (F + D + t) + k + 1 := by omega
      rw [hval] at hpos
      exact hpos

/-- A step inside phase C is a leaf step whose value is one more than
its global index `3 * (F + D + t) + k`. -/
theorem bfsStepsC_getElem?_leaf (k F D : ℕ) (m : ℕ) (groups : List (List ℕ))
    (t : ℕ) (ht : t < (groups.map List.sum).sum) :
    ∃ pos, (bfsStepsC k F D m groups)[t]? =
      some (CStep.leaf pos (3 * (F + D + t) + k + 1)) := by
  induction groups generalizing D m t with
  | nil => simp at ht
  | cons g gs ih =>
    have hunfold : bfsStepsC k F D m (g :: gs) =
        bfsStepsCOne k F D m 0 g ++
          bfsStepsC k F (D + g.sum) (m + 1) gs := rfl
    rw [hunfold, List.getElem?_append]
    have hlen1 : (bfsStepsCOne k F D m 0 g).length = g.sum :=
      bfsStepsCOne_length k F D m 0 g
    rw [hlen1]
    by_cases htL : t < g.sum
    · rw [if_pos htL]
      obtain ⟨pos, hpos⟩ := bfsStepsCOne_getElem?_leaf k F D m 0 g t htL
      exact ⟨pos, hpos⟩
    · rw [if_neg htL]
      have ht' : t - g.sum < (gs.map List.sum).sum := by
        simp only [List.map_cons, List.sum_cons] at ht
        omega
      obtain ⟨pos, hpos⟩ := ih (D + g.sum) (m + 1) (t - g.sum) ht'
      refine ⟨pos, ?_⟩
      have hval : 3 * (F + (D + g.sum) + (t - g.sum)) + k + 1 =
          3 * (F + D + t) + k + 1 := by omega
      rw [hval] at hpos
      exact hpos

/-- Every step before the focus phase ends is a focus step. -/
theorem bfsSteps_focus_of_lt (k : ℕ) (groups : List (List ℕ)) (t : ℕ)
    (ht : t < groups.length + (groups.map List.length).sum) :
    ∃ pos C, (bfsSteps k groups)[t]? = some (CStep.focus pos C) := by
  have hunfold : bfsSteps k groups =
      bfsStepsA 0 groups ++ bfsStepsB 0 groups ++
        bfsStepsC k (groups.length + (groups.map List.length).sum) 0 0
          groups := rfl
  rw [hunfold, List.getElem?_append, List.length_append,
    bfsStepsA_length, bfsStepsB_length, if_pos ht, List.getElem?_append,
    bfsStepsA_length]
  by_cases htA : t < groups.length
  · rw [if_pos htA]
    obtain ⟨C, hC⟩ := bfsStepsA_getElem?_focus 0 groups t htA
    exact ⟨_, _, hC⟩
  · rw [if_neg htA]
    have htB : t - groups.length < (groups.map List.length).sum := by omega
    obtain ⟨pos, C, hC⟩ :=
      bfsStepsB_getElem?_focus 0 groups (t - groups.length) htB
    exact ⟨pos, C, hC⟩

/-- Every step from the focus phase end on is a leaf step whose value
is one more than its global index `3 * t + k`. -/
theorem bfsSteps_leaf_of_ge (k : ℕ) (groups : List (List ℕ)) (t : ℕ)
    (htF : groups.length + (groups.map List.length).sum ≤ t)
    (ht : t < groups.length + (groups.map List.length).sum +
      (groups.map List.sum).sum) :
    ∃ pos, (bfsSteps k groups)[t]? = some (CStep.leaf pos (3 * t + k + 1)) := by
  have hunfold : bfsSteps k groups =
      bfsStepsA 0 groups ++ bfsStepsB 0 groups ++
        bfsStepsC k (groups.length + (groups.map List.length).sum) 0 0
          groups := rfl
  rw [hunfold, List.getElem?_append, List.length_append,
    bfsStepsA_length, bfsStepsB_length,
    if_neg (show ¬ t < groups.length + (groups.map List.length).sum from
      by omega)]
  have htC : t - (groups.length + (groups.map List.length).sum) <
      (groups.map List.sum).sum := by omega
  obtain ⟨pos, hpos⟩ := bfsStepsC_getElem?_leaf k
    (groups.length + (groups.map List.length).sum) 0 0 groups
    (t - (groups.length + (groups.map List.length).sum)) htC
  refine ⟨pos, ?_⟩
  have hval : (groups.length + (groups.map List.length).sum) + 0 +
      (t - (groups.length + (groups.map List.length).sum)) = t := by omega
  rw [hval] at hpos
  exact hpos

/-- The E3 construction family (design search part (C)): two groups per
tree; phase-A values are the anti-diagonal `[[2, 7], [3, 6], [4, 5]]`
(a-sums all 9, so the focus phase ends at step 10 for all three
trees); phase-B values are minimal-valid; the last-round values
equalise the totals at 200. -/
def bfsFamGroups : ℕ → List (List ℕ)
  | 0 => [[10, 11], [15, 19, 20, 24, 28, 29, 33]]
  | 1 => [[8, 12, 16], [17, 21, 25, 26, 30, 34]]
  | 2 => [[9, 13, 14, 18], [22, 23, 27, 31, 32]]
  | _ => []

/-- The construction family's focus phase is 11 steps long on every
tree. -/
theorem bfsFam_focusCount (k : ℕ) (hk : k < 3) :
    (bfsFamGroups k).length + ((bfsFamGroups k).map List.length).sum = 11 := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> decide

/-- Every tree of the construction family takes exactly 200 steps. -/
theorem bfsFam_length (k : ℕ) (hk : k < 3) :
    (bfsSteps k (bfsFamGroups k)).length = 200 := by
  rw [bfsSteps_length]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> decide

/-- Rounds 0-10 of the construction family are all-focus rounds. -/
theorem bfsFam_round_focus (r : ℕ) (hr : r < 11) (k : ℕ) (hk : k < 3) :
    ∃ pos C, (bfsSteps k (bfsFamGroups k))[r]? =
      some (CStep.focus pos C) := by
  apply bfsSteps_focus_of_lt
  rw [bfsFam_focusCount k hk]
  exact hr

/-- Rounds 11-199 of the construction family are all-leaf rounds, with
leaf value one more than the global index. -/
theorem bfsFam_round_leaf (r : ℕ) (hr11 : 11 ≤ r) (hr200 : r < 200)
    (k : ℕ) (hk : k < 3) :
    ∃ pos, (bfsSteps k (bfsFamGroups k))[r]? =
      some (CStep.leaf pos (3 * r + k + 1)) := by
  apply bfsSteps_leaf_of_ge
  · rw [bfsFam_focusCount k hk]
    exact hr11
  · have hlen : (bfsSteps k (bfsFamGroups k)).length = 200 :=
      bfsFam_length k hk
    rw [bfsSteps_length] at hlen
    omega

/-- Sorting three child counts ascending (six cases, by hand: the
`List.sort` API would pull in the same case analysis anyway). -/
def sort3 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  if a ≤ b then
    if b ≤ c then (a, b, c)
    else if a ≤ c then (a, c, b) else (c, a, b)
  else
    if a ≤ c then (b, a, c)
    else if b ≤ c then (b, c, a) else (c, b, a)

/-- Room check for round `r` (0-based) of the construction family: the
three trees' `r`-th steps are focus steps whose child counts, sorted
ascending, clear `3r+2, 3r+3, 3r+4` -- the bounds faced when the
focuses are applied in ascending-`C` order. -/
def bfsFamRoundRoomOK (r : ℕ) : Bool :=
  match (bfsSteps 0 (bfsFamGroups 0))[r]?,
      (bfsSteps 1 (bfsFamGroups 1))[r]?,
      (bfsSteps 2 (bfsFamGroups 2))[r]? with
  | some (CStep.focus _ c₀), some (CStep.focus _ c₁),
      some (CStep.focus _ c₂) =>
    let (a, b, c) := sort3 c₀ c₁ c₂
    (3 * r + 2 ≤ a) && (3 * r + 3 ≤ b) && (3 * r + 4 ≤ c)
  | _, _, _ => false

/-- Room holds in every focus round of the construction family
(checked by kernel computation over the concrete tables; the design
is exactly tight, slack 1 in every round). -/
theorem bfsFam_roundRoom (r : ℕ) (hr : r < 11) :
    bfsFamRoundRoomOK r = true := by
  have hall : ∀ r < 11, bfsFamRoundRoomOK r = true := by decide
  exact hall r hr

end E3Rounds

section E3Steps

/- Brick 7 part 7 step 9 (2026-12-08 15:xx): the (C) E3 step lemmas --
the BFS-order analogues of `cStep_room` / `cStep_fresh`.

Room in the BFS order is round-local, not per-tree: in focus round `r`
the three focus steps face the bounds `3r, 3r+1, 3r+2` in application
order, so the steps must be applied in ascending-`C` order -- the
sorted child counts must clear `3r+2, 3r+3, 3r+4` (already proved as
`bfsFam_roundRoom`). A per-tree room statement `3r+k+1 < C` is FALSE
here (round 1, tree 2: `6 < 5` fails in tree order; it passes only
when tree 2 goes first). What is proved here is the sorted room
(`bfsFam_roundRoom_sorted`), the existence of an application order
realising it (`bfsFam_round_order`), and leaf freshness
(`bfsStep_fresh`). -/

/-- The focus child count of tree `k`'s `r`-th step (0 when the step
is not a focus step). -/
def bfsFamFocusC (r k : ℕ) : ℕ :=
  match (bfsSteps k (bfsFamGroups k))[r]? with
  | some (CStep.focus _ C) => C
  | _ => 0

/-- Tree `k`'s `r`-th step (a focus round) is the focus step creating
its designated position, with `bfsFamFocusC r k` children. -/
theorem bfsFamFocusC_spec (r : ℕ) (hr : r < 11) (k : ℕ) (hk : k < 3) :
    ∃ pos, (bfsSteps k (bfsFamGroups k))[r]? =
      some (CStep.focus pos (bfsFamFocusC r k)) := by
  obtain ⟨pos, C, hC⟩ := bfsFam_round_focus r hr k hk
  refine ⟨pos, ?_⟩
  have hCC : bfsFamFocusC r k = C := by
    unfold bfsFamFocusC
    rw [hC]
  rw [hCC]
  exact hC

/-- Room in every focus round, in sorted form: the three focus child
counts, sorted ascending, clear `3r+2, 3r+3, 3r+4` (checked by kernel
computation over the concrete tables, as in `bfsFam_roundRoom`). -/
theorem bfsFam_roundRoom_sorted (r : ℕ) (hr : r < 11) :
    3 * r + 2 ≤
      (sort3 (bfsFamFocusC r 0) (bfsFamFocusC r 1) (bfsFamFocusC r 2)).1 ∧
    3 * r + 3 ≤
      (sort3 (bfsFamFocusC r 0) (bfsFamFocusC r 1) (bfsFamFocusC r 2)).2.1 ∧
    3 * r + 4 ≤
      (sort3 (bfsFamFocusC r 0) (bfsFamFocusC r 1) (bfsFamFocusC r 2)).2.2 := by
  have hall : ∀ r < 11,
      3 * r + 2 ≤
        (sort3 (bfsFamFocusC r 0) (bfsFamFocusC r 1) (bfsFamFocusC r 2)).1 ∧
      3 * r + 3 ≤
        (sort3 (bfsFamFocusC r 0) (bfsFamFocusC r 1) (bfsFamFocusC r 2)).2.1 ∧
      3 * r + 4 ≤
        (sort3 (bfsFamFocusC r 0) (bfsFamFocusC r 1) (bfsFamFocusC r 2)).2.2 := by
    decide
  exact hall r hr

/-- `sort3` on an already-sorted triple. -/
theorem sort3_abc {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    sort3 a b c = (a, b, c) := by
  simp [sort3, h1, h2]

/-- `sort3` with the middle value last. -/
theorem sort3_acb {a b c : ℕ} (h1 : a ≤ b) (h2 : ¬ b ≤ c) (h3 : a ≤ c) :
    sort3 a b c = (a, c, b) := by
  simp [sort3, h1, h2, h3]

/-- `sort3` with the first value last. -/
theorem sort3_cab {a b c : ℕ} (h1 : a ≤ b) (h2 : ¬ b ≤ c) (h3 : ¬ a ≤ c) :
    sort3 a b c = (c, a, b) := by
  simp [sort3, h1, h2, h3]

/-- `sort3` with the second value first. -/
theorem sort3_bac {a b c : ℕ} (h1 : ¬ a ≤ b) (h2 : a ≤ c) :
    sort3 a b c = (b, a, c) := by
  simp [sort3, h1, h2]

/-- `sort3` with the second value first and the third in the middle. -/
theorem sort3_bca {a b c : ℕ} (h1 : ¬ a ≤ b) (h2 : ¬ a ≤ c) (h3 : b ≤ c) :
    sort3 a b c = (b, c, a) := by
  simp [sort3, h1, h2, h3]

/-- `sort3` on a reverse-sorted triple. -/
theorem sort3_cba {a b c : ℕ} (h1 : ¬ a ≤ b) (h2 : ¬ a ≤ c) (h3 : ¬ b ≤ c) :
    sort3 a b c = (c, b, a) := by
  simp [sort3, h1, h2, h3]

/-- In every focus round there is an application order of the three
trees (ascending child count) under which each focus step has room:
the tree applied `j`-th faces bound `3r + j` and needs
`3r + j + 2 ≤ C`. -/
theorem bfsFam_round_order (r : ℕ) (hr : r < 11) :
    ∃ (t₀ t₁ t₂ : Fin 3), t₀ ≠ t₁ ∧ t₀ ≠ t₂ ∧ t₁ ≠ t₂ ∧
      3 * r + 2 ≤ bfsFamFocusC r t₀.val ∧
      3 * r + 3 ≤ bfsFamFocusC r t₁.val ∧
      3 * r + 4 ≤ bfsFamFocusC r t₂.val := by
  obtain ⟨h2, h3, h4⟩ := bfsFam_roundRoom_sorted r hr
  by_cases h01 : bfsFamFocusC r 0 ≤ bfsFamFocusC r 1 <;>
    by_cases h12 : bfsFamFocusC r 1 ≤ bfsFamFocusC r 2 <;>
    by_cases h02 : bfsFamFocusC r 0 ≤ bfsFamFocusC r 2
  · rw [sort3_abc h01 h12] at h2 h3 h4
    exact ⟨0, 1, 2, by decide, by decide, by decide, h2, h3, h4⟩
  · omega
  · rw [sort3_acb h01 h12 h02] at h2 h3 h4
    exact ⟨0, 2, 1, by decide, by decide, by decide, h2, h3, h4⟩
  · rw [sort3_cab h01 h12 h02] at h2 h3 h4
    exact ⟨2, 0, 1, by decide, by decide, by decide, h2, h3, h4⟩
  · rw [sort3_bac h01 h02] at h2 h3 h4
    exact ⟨1, 0, 2, by decide, by decide, by decide, h2, h3, h4⟩
  · rw [sort3_bca h01 h02 h12] at h2 h3 h4
    exact ⟨1, 2, 0, by decide, by decide, by decide, h2, h3, h4⟩
  · omega
  · rw [sort3_cba h01 h02 h12] at h2 h3 h4
    exact ⟨2, 1, 0, by decide, by decide, by decide, h2, h3, h4⟩

/-- Freshness at a leaf step: the bound before the step is the global
index `3 * r + k`, and the leaf value is one more — so freshness
`bound < v` is automatic. -/
theorem bfsStep_fresh (r : ℕ) (hr11 : 11 ≤ r) (hr200 : r < 200)
    (k : ℕ) (hk : k < 3) (pos : List ℕ) (v : ℕ)
    (h : (bfsSteps k (bfsFamGroups k))[r]? = some (CStep.leaf pos v)) :
    3 * r + k < v := by
  obtain ⟨pos', hpos'⟩ := bfsFam_round_leaf r hr11 hr200 k hk
  rw [hpos'] at h
  injection (Option.some.inj h) with _ hv
  omega

end E3Steps

section E3Trees

/- Brick 7 part 7 step 9 (2026-12-08 17:xx): the (C) E3 trees.

The BFS step tables (`bfsSteps`) are the walk; this section builds the
actual `levelThree` trees they walk on. The construction family is
`bfsFamGroups` (two count groups per tree); the leaf VALUES are the
closed form from the step tables: leaf `[m, j, i]` -- the `i`-th leaf
of the `j`-th leaf-list of group `m`, at global leaf index
`t = leafOffset + i` -- carries `3 * (F + t) + k + 1`, where `F = 11`
is the focus-phase length and `leafOffset` counts the leaves in
earlier leaf-lists (group-major order). The value is one more than the
global step index `3 * (F + t) + k` of that leaf step, so it is fresh
by construction (`bfsStep_fresh`).

Downstream: `bfsTripleInitial` (the initial triple state on these
trees) and the round construction (each round's three steps, taken in
the `bfsFam_round_order` application order, form a `MixedRound`). -/

/-- The focus-phase length of tree `k`: groups + leaf-lists. -/
def e3F (k : ℕ) : ℕ :=
  (bfsFamGroups k).length + ((bfsFamGroups k).map List.length).sum

/-- The focus phase is 11 steps long on every tree of the family. -/
theorem e3F_eq (k : ℕ) (hk : k < 3) : e3F k = 11 :=
  bfsFam_focusCount k hk

/-- Leaf offset of leaf-list `(m, j)` in a count vector: leaves in
earlier groups plus leaves in earlier leaf-lists of group `m`. -/
def leafOffset (groups : List (List ℕ)) (m j : ℕ) : ℕ :=
  ((groups.take m).map List.sum).sum + (((groups[m]?).getD []).take j).sum

/-- One group's E3 leaf lists: leaf-list `L` contributes the values
`3 * (F + D + i) + k + 1` for `i ∈ range L`, with `D` the running leaf
count. -/
def e3LeafListsGo (k F D : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | L :: Ls =>
    ((List.range L).map (fun i => 3 * (F + D + i) + k + 1)) ::
      e3LeafListsGo k F (D + L) Ls

/-- The E3 leaf lists of a count vector, group by group, with `D`
threaded across groups. -/
def e3GroupsGo (k F D : ℕ) : List (List ℕ) → List (List (List ℕ))
  | [] => []
  | g :: gs =>
    e3LeafListsGo k F D g :: e3GroupsGo k F (D + g.sum) gs

/-- The E3 leaf lists of tree `k`: the construction family's count
vector with leaf values filled in. -/
def e3Groups (k : ℕ) : List (List (List ℕ)) :=
  e3GroupsGo k (e3F k) 0 (bfsFamGroups k)

/-- The E3 tree of rank `k`. -/
def e3Tree (k : ℕ) : WTree.{0} := levelThree (e3Groups k)

/-- The E3 leaf-list recursion preserves the count list's length. -/
theorem e3LeafListsGo_length (k F D : ℕ) (g : List ℕ) :
    (e3LeafListsGo k F D g).length = g.length := by
  induction g generalizing D with
  | nil => rfl
  | cons L Ls ih => simp only [e3LeafListsGo, List.length_cons, ih]

/-- The E3 leaf-list recursion preserves the count list, as lengths. -/
theorem e3LeafListsGo_lengths (k F D : ℕ) (g : List ℕ) :
    (e3LeafListsGo k F D g).map List.length = g := by
  induction g generalizing D with
  | nil => rfl
  | cons L Ls ih =>
    simp only [e3LeafListsGo, List.map_cons, List.length_map,
      List.length_range, ih]

/-- One group's E3 leaf lists have as many entries as the count
vector sums to. -/
theorem e3LeafListsGo_flatten_length (k F D : ℕ) (g : List ℕ) :
    (e3LeafListsGo k F D g).flatten.length = g.sum := by
  rw [List.length_flatten, e3LeafListsGo_lengths]

/-- Every value in one group's E3 leaf lists is at least the
closed-form minimum `3 * (F + D) + k + 1`. -/
theorem e3LeafListsGo_flatten_ge (k F D : ℕ) (g : List ℕ) {b : ℕ}
    (hb : b ∈ (e3LeafListsGo k F D g).flatten) :
    3 * (F + D) + k + 1 ≤ b := by
  induction g generalizing D with
  | nil => simp only [e3LeafListsGo, List.flatten_nil, List.not_mem_nil] at hb
  | cons L Ls ih =>
    simp only [e3LeafListsGo, List.flatten_cons, List.mem_append] at hb
    rcases hb with hb | hb
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
      omega
    · have htail := ih (D + L) hb
      omega

/-- Every value in one group's E3 leaf lists is below the next
group's minimum `3 * (F + D + g.sum) + k + 1`. -/
theorem e3LeafListsGo_flatten_lt (k F D : ℕ) (g : List ℕ) {a : ℕ}
    (ha : a ∈ (e3LeafListsGo k F D g).flatten) :
    a < 3 * (F + D + g.sum) + k + 1 := by
  induction g generalizing D with
  | nil => simp only [e3LeafListsGo, List.flatten_nil, List.not_mem_nil] at ha
  | cons L Ls ih =>
    simp only [e3LeafListsGo, List.flatten_cons, List.mem_append] at ha
    rw [List.sum_cons]
    rcases ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at hi
      omega
    · have htail := ih (D + L) ha
      omega

/-- One group's E3 leaf lists are strictly increasing when every
count is positive. -/
theorem e3LeafListsGo_flatten_pairwise (k F D : ℕ) (g : List ℕ)
    (hpos : ∀ L ∈ g, 0 < L) :
    (e3LeafListsGo k F D g).flatten.Pairwise (· < ·) := by
  induction g generalizing D with
  | nil => exact List.Pairwise.nil
  | cons L Ls ih =>
    have hL : 0 < L := hpos L List.mem_cons_self
    have hpos' : ∀ M ∈ Ls, 0 < M := fun M hM => hpos M (List.mem_cons_of_mem _ hM)
    have hhead : ((List.range L).map
        (fun i => 3 * (F + D + i) + k + 1)).Pairwise (· < ·) := by
      refine List.Pairwise.map (fun i => 3 * (F + D + i) + k + 1) ?_
        (pairwise_range L)
      intro a b hab
      have hab' : a < b := hab
      show 3 * (F + D + a) + k + 1 < 3 * (F + D + b) + k + 1
      omega
    have htail : (e3LeafListsGo k F (D + L) Ls).flatten.Pairwise (· < ·) :=
      ih (D + L) hpos'
    have hcross : ∀ a ∈ (List.range L).map
        (fun i => 3 * (F + D + i) + k + 1),
        ∀ b ∈ (e3LeafListsGo k F (D + L) Ls).flatten, a < b := by
      intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at hi
      have hbge := e3LeafListsGo_flatten_ge k F (D + L) Ls hb
      omega
    show ((List.range L).map (fun i => 3 * (F + D + i) + k + 1) ++
      (e3LeafListsGo k F (D + L) Ls).flatten).Pairwise (· < ·)
    exact List.pairwise_append.mpr ⟨hhead, htail, hcross⟩

/-- Every E3 leaf list is nonempty, when every count is positive. -/
theorem e3LeafListsGo_mem_nonempty (k F D : ℕ) (g : List ℕ)
    (hpos : ∀ L ∈ g, 0 < L) {h : List ℕ}
    (hh : h ∈ e3LeafListsGo k F D g) : h ≠ [] := by
  induction g generalizing D with
  | nil => simp only [e3LeafListsGo, List.not_mem_nil] at hh
  | cons L Ls ih =>
    simp only [e3LeafListsGo, List.mem_cons] at hh
    rcases hh with rfl | hh
    · intro hnil
      have hlen : ((List.range L).map
          (fun i => 3 * (F + D + i) + k + 1)).length = 0 := by
        rw [hnil]; rfl
      rw [List.length_map, List.length_range] at hlen
      have hL : 0 < L := hpos L List.mem_cons_self
      omega
    · exact ih (D + L) (fun M hM => hpos M (List.mem_cons_of_mem _ hM)) hh

/-- The `j`-th leaf list of one group's E3 leaf lists, with the
running offset made explicit. -/
theorem e3LeafListsGo_getElem? (k F D : ℕ) (g : List ℕ) {j : ℕ}
    (hj : j < g.length) :
    (e3LeafListsGo k F D g)[j]? =
      some ((List.range (g[j]'hj)).map
        (fun i => 3 * (F + (D + (g.take j).sum) + i) + k + 1)) := by
  induction g generalizing D j with
  | nil => simp at hj
  | cons L Ls ih =>
    cases j with
    | zero =>
      show ((List.range L).map (fun i => 3 * (F + D + i) + k + 1) ::
        e3LeafListsGo k F (D + L) Ls)[0]? = _
      rw [List.getElem?_cons_zero]
      rfl
    | succ j =>
      have hj' : j < Ls.length := by
        simp only [List.length_cons] at hj; omega
      have hrec := ih (D + L) hj'
      show ((List.range L).map (fun i => 3 * (F + D + i) + k + 1) ::
        e3LeafListsGo k F (D + L) Ls)[j + 1]? = _
      rw [List.getElem?_cons_succ, hrec, List.getElem_cons_succ]
      have hfun : (fun i => 3 * (F + (D + ((L :: Ls).take (j + 1)).sum) + i) + k + 1)
          = (fun i => 3 * (F + ((D + L) + (Ls.take j).sum) + i) + k + 1) := by
        funext i
        have htake : (L :: Ls).take (j + 1) = L :: Ls.take j := rfl
        rw [htake, List.sum_cons]
        omega
      rw [hfun]

/-- The E3 leaf lists of a count vector have as many groups as the
count vector. -/
theorem e3GroupsGo_length (k F D : ℕ) (gs : List (List ℕ)) :
    (e3GroupsGo k F D gs).length = gs.length := by
  induction gs generalizing D with
  | nil => rfl
  | cons g gs ih => simp only [e3GroupsGo, List.length_cons, ih]

/-- Every value in the E3 leaf lists of a count vector is at least
`3 * (F + D) + k + 1`. -/
theorem e3GroupsGo_flatten_ge (k F D : ℕ) (gs : List (List ℕ)) {b : ℕ}
    (hb : b ∈ (e3GroupsGo k F D gs).flatten.flatten) :
    3 * (F + D) + k + 1 ≤ b := by
  induction gs generalizing D with
  | nil => simp only [e3GroupsGo, List.flatten_nil, List.not_mem_nil] at hb
  | cons g gs ih =>
    simp only [e3GroupsGo, List.flatten_cons, List.flatten_append,
      List.mem_append] at hb
    rcases hb with hb | hb
    · exact e3LeafListsGo_flatten_ge k F D g hb
    · have htail := ih (D + g.sum) hb
      omega

/-- The E3 leaf lists of a count vector are strictly increasing,
when every count is positive. -/
theorem e3GroupsGo_flatten_pairwise (k F D : ℕ) (gs : List (List ℕ))
    (hpos : ∀ g ∈ gs, ∀ L ∈ g, 0 < L) :
    (e3GroupsGo k F D gs).flatten.flatten.Pairwise (· < ·) := by
  induction gs generalizing D with
  | nil => exact List.Pairwise.nil
  | cons g gs ih =>
    have hposg : ∀ L ∈ g, 0 < L := hpos g List.mem_cons_self
    have hpos' : ∀ g' ∈ gs, ∀ L ∈ g', 0 < L :=
      fun g' hg' L hL => hpos g' (List.mem_cons_of_mem _ hg') L hL
    have hhead : (e3LeafListsGo k F D g).flatten.Pairwise (· < ·) :=
      e3LeafListsGo_flatten_pairwise k F D g hposg
    have htail : (e3GroupsGo k F (D + g.sum) gs).flatten.flatten.Pairwise (· < ·) :=
      ih (D + g.sum) hpos'
    have hcross : ∀ a ∈ (e3LeafListsGo k F D g).flatten,
        ∀ b ∈ (e3GroupsGo k F (D + g.sum) gs).flatten.flatten, a < b := by
      intro a ha b hb
      have halt := e3LeafListsGo_flatten_lt k F D g ha
      have hbge := e3GroupsGo_flatten_ge k F (D + g.sum) gs hb
      omega
    have hflat : (e3GroupsGo k F D (g :: gs)).flatten.flatten =
        (e3LeafListsGo k F D g).flatten ++
          (e3GroupsGo k F (D + g.sum) gs).flatten.flatten := by
      have h1 : (e3GroupsGo k F D (g :: gs)).flatten =
          e3LeafListsGo k F D g ++ (e3GroupsGo k F (D + g.sum) gs).flatten := rfl
      rw [h1, List.flatten_append]
    rw [hflat]
    exact List.pairwise_append.mpr ⟨hhead, htail, hcross⟩

/-- The E3 leaf lists of a count vector have as many entries as the
count vector sums to. -/
theorem e3GroupsGo_flatten_length (k F D : ℕ) (gs : List (List ℕ)) :
    (e3GroupsGo k F D gs).flatten.flatten.length = (gs.map List.sum).sum := by
  induction gs generalizing D with
  | nil => rfl
  | cons g gs ih =>
    have h1 : (e3GroupsGo k F D (g :: gs)).flatten =
        e3LeafListsGo k F D g ++ (e3GroupsGo k F (D + g.sum) gs).flatten := rfl
    rw [h1, List.flatten_append, List.length_append,
      e3LeafListsGo_flatten_length, ih]
    simp [List.map_cons, List.sum_cons]

/-- Every group of the E3 leaf lists of a count vector is a nonempty
list of nonempty leaf lists, when every count is positive and every
group is nonempty. -/
theorem e3GroupsGo_mem_nonempty (k F D : ℕ) (gs : List (List ℕ))
    (hpos : ∀ g₀ ∈ gs, ∀ L ∈ g₀, 0 < L)
    (hne : ∀ g₀ ∈ gs, g₀ ≠ []) {g : List (List ℕ)}
    (hg : g ∈ e3GroupsGo k F D gs) : g ≠ [] ∧ ∀ h ∈ g, h ≠ [] := by
  induction gs generalizing D with
  | nil => simp only [e3GroupsGo, List.not_mem_nil] at hg
  | cons g₀ gs ih =>
    simp only [e3GroupsGo, List.mem_cons] at hg
    rcases hg with rfl | hg
    · have hposg : ∀ L ∈ g₀, 0 < L := hpos g₀ List.mem_cons_self
      refine ⟨?_, ?_⟩
      · intro hnil
        have hlen := e3LeafListsGo_length k F D g₀
        rw [hnil, List.length_nil] at hlen
        have hne0 := hne g₀ List.mem_cons_self
        exact hne0 (by simpa using hlen.symm)
      · intro h hh
        exact e3LeafListsGo_mem_nonempty k F D g₀ hposg hh
    · exact ih (D + g₀.sum)
        (fun g' hg' => hpos g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' => hne g' (List.mem_cons_of_mem _ hg')) hg

/-- The `m`-th group of the E3 leaf lists, with the running offset
made explicit. -/
theorem e3GroupsGo_getElem? (k F D : ℕ) (gs : List (List ℕ)) {m : ℕ}
    (hm : m < gs.length) :
    (e3GroupsGo k F D gs)[m]? =
      some (e3LeafListsGo k F (D + ((gs.take m).map List.sum).sum) (gs[m]'hm)) := by
  induction gs generalizing D m with
  | nil => simp at hm
  | cons g gs ih =>
    cases m with
    | zero =>
      show (e3LeafListsGo k F D g :: e3GroupsGo k F (D + g.sum) gs)[0]? = _
      rw [List.getElem?_cons_zero]
      rfl
    | succ m =>
      have hm' : m < gs.length := by
        simp only [List.length_cons] at hm; omega
      have hrec := ih (D + g.sum) hm'
      show (e3LeafListsGo k F D g :: e3GroupsGo k F (D + g.sum) gs)[m + 1]? = _
      rw [List.getElem?_cons_succ, hrec, List.getElem_cons_succ]
      have htake : (g :: gs).take (m + 1) = g :: gs.take m := rfl
      rw [htake, List.map_cons, List.sum_cons]
      have hD : (D + g.sum) + ((gs.take m).map List.sum).sum =
          D + (g.sum + ((gs.take m).map List.sum).sum) := by omega
      rw [hD]

/-- The E3 leaf lists have as many groups as the count vector. -/
theorem e3Groups_length' (k : ℕ) :
    (e3Groups k).length = (bfsFamGroups k).length :=
  e3GroupsGo_length k (e3F k) 0 (bfsFamGroups k)

/-- The E3 leaf lists have two groups on every tree of the family. -/
theorem e3Groups_length (k : ℕ) (hk : k < 3) : (e3Groups k).length = 2 := by
  rw [e3Groups_length' k]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> decide

/-- The E3 leaf lists are nonempty on every tree of the family. -/
theorem e3Groups_nonempty (k : ℕ) (hk : k < 3) : e3Groups k ≠ [] := by
  intro hnil
  have hlen := e3Groups_length k hk
  rw [hnil, List.length_nil] at hlen
  omega

/-- Every count in the construction family is positive. -/
theorem bfsFamGroups_all_pos (k : ℕ) (hk : k < 3) :
    ∀ g₀ ∈ bfsFamGroups k, ∀ L ∈ g₀, 0 < L := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;>
    intro g₀ hg₀ L hL <;>
    simp only [bfsFamGroups, List.mem_cons, List.not_mem_nil, or_false] at hg₀ <;>
    rcases hg₀ with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL <;>
    omega

/-- Every group of the construction family is nonempty. -/
theorem bfsFamGroups_nonempty (k : ℕ) (hk : k < 3) {_g₀ : List ℕ}
    (hg₀ : _g₀ ∈ bfsFamGroups k) : _g₀ ≠ [] := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;>
    simp only [bfsFamGroups, List.mem_cons, List.not_mem_nil, or_false] at hg₀ <;>
    rcases hg₀ with rfl | rfl <;> decide

/-- Every group of the E3 leaf lists is a nonempty list of nonempty
leaf lists. -/
theorem e3Groups_mem_nonempty (k : ℕ) (hk : k < 3) {g : List (List ℕ)}
    (hg : g ∈ e3Groups k) : g ≠ [] ∧ ∀ h ∈ g, h ≠ [] :=
  e3GroupsGo_mem_nonempty k (e3F k) 0 (bfsFamGroups k)
    (fun g₀ hg₀ => bfsFamGroups_all_pos k hk g₀ hg₀)
    (fun _g₀ hg₀ => bfsFamGroups_nonempty k hk hg₀) hg

/-- The E3 leaf lists have as many entries as the count vector
sums to. -/
theorem e3Groups_flatten_length (k : ℕ) :
    (e3Groups k).flatten.flatten.length = ((bfsFamGroups k).map List.sum).sum :=
  e3GroupsGo_flatten_length k (e3F k) 0 (bfsFamGroups k)

/-- The E3 trees are labelled `3`. -/
theorem e3Tree_label (k : ℕ) : (e3Tree k).label = 3 :=
  label_levelThree (e3Groups k)

/-- The E3 trees have two top-level groups. -/
theorem e3Tree_children_length (k : ℕ) (hk : k < 3) :
    (e3Tree k).children.length = 2 := by
  show (levelThree (e3Groups k)).children.length = 2
  rw [children_length_levelThree, e3Groups_length k hk]

/-- The E3 trees have block type `2`. -/
theorem e3Tree_blk (k : ℕ) (hk : k < 3) : Blk (e3Tree k) = 2 :=
  e3Tree_children_length k hk

/-- Any two E3 trees form a good pair, by equal block type. -/
theorem e3Tree_goodPair (fund : Ordinal.{0} → ℕ → Ordinal.{0}) {a b : ℕ}
    (ha : a < 3) (hb : b < 3) : GoodPair fund (e3Tree a) (e3Tree b) :=
  goodPair_of_blk_eq (by rw [e3Tree_blk a ha, e3Tree_blk b hb])

/-- The level-two node at `[m]` is the `m`-th E3 group. -/
theorem e3Tree_atPath_zero (k : ℕ) {m : ℕ}
    (hm : m < (e3Groups k).length) :
    (e3Tree k).atPath [m] = some (levelTwo ((e3Groups k)[m]'hm)) := by
  show (levelThree (e3Groups k)).atPath [m] = _
  exact atPath_levelThree_of_getElem? (List.getElem?_eq_getElem hm)

/-- The level-one node at `[m, j]` is the `j`-th E3 leaf list. -/
theorem e3Tree_atPath_pair (k : ℕ) {m j : ℕ}
    (hm : m < (e3Groups k).length)
    (hj : j < ((e3Groups k)[m]'hm).length) :
    (e3Tree k).atPath [m, j] =
      some (levelOne (((e3Groups k)[m]'hm)[j]'hj)) := by
  show (levelThree (e3Groups k)).atPath [m, j] = _
  exact atPath_levelThree_pair_of_getElem?
    (List.getElem?_eq_getElem hm) (List.getElem?_eq_getElem hj)

/-- The leaf at `[m, j, i]` carries the `i`-th terminal value of the
`j`-th E3 leaf list of group `m`. -/
theorem e3Tree_atPath_triple (k : ℕ) {m j i : ℕ}
    (hm : m < (e3Groups k).length)
    (hj : j < ((e3Groups k)[m]'hm).length)
    (hi : i < (((e3Groups k)[m]'hm)[j]'hj).length) :
    (e3Tree k).atPath [m, j, i] =
      some (WTree.node 0
        (some ((((e3Groups k)[m]'hm)[j]'hj)[i]'hi)) []) := by
  show (levelThree (e3Groups k)).atPath [m, j, i] = _
  exact atPath_levelThree_triple_of_getElem?
    (List.getElem?_eq_getElem hm) (List.getElem?_eq_getElem hj)
    (List.getElem?_eq_getElem hi)

/-- The leaf at `[m, j, i]` carries the closed-form value
`3 * (e3F k + leafOffset (bfsFamGroups k) m j + i) + k + 1`. -/
theorem e3Tree_leaf_value (k : ℕ) {m j i : ℕ}
    (hm : m < (e3Groups k).length)
    (hj : j < ((e3Groups k)[m]'hm).length)
    (hi : i < (((e3Groups k)[m]'hm)[j]'hj).length) :
    (((e3Groups k)[m]'hm)[j]'hj)[i]'hi =
      3 * (e3F k + leafOffset (bfsFamGroups k) m j + i) + k + 1 := by
  have hmlen : m < (bfsFamGroups k).length := by
    rw [← e3Groups_length' k]; exact hm
  have hgm : (e3Groups k)[m]'hm =
      e3LeafListsGo k (e3F k) (((bfsFamGroups k).take m).map List.sum).sum
        ((bfsFamGroups k)[m]'hmlen) := by
    have h1 : (e3Groups k)[m]? =
        some (e3LeafListsGo k (e3F k)
          (0 + (((bfsFamGroups k).take m).map List.sum).sum)
          ((bfsFamGroups k)[m]'hmlen)) :=
      e3GroupsGo_getElem? k (e3F k) 0 (bfsFamGroups k) hmlen
    rw [List.getElem?_eq_getElem hm] at h1
    have hgm0 := Option.some.inj h1
    rw [zero_add] at hgm0
    exact hgm0
  have hjlen : j < ((bfsFamGroups k)[m]'hmlen).length := by
    rw [hgm, e3LeafListsGo_length] at hj
    exact hj
  have hgj : ((e3Groups k)[m]'hm)[j]'hj =
      (List.range (((bfsFamGroups k)[m]'hmlen)[j]'hjlen)).map
        (fun i => 3 * (e3F k + ((((bfsFamGroups k).take m).map List.sum).sum +
          (((bfsFamGroups k)[m]'hmlen).take j).sum) + i) + k + 1) := by
    have h2 : (e3LeafListsGo k (e3F k)
        (((bfsFamGroups k).take m).map List.sum).sum
        ((bfsFamGroups k)[m]'hmlen))[j]? =
        some ((List.range (((bfsFamGroups k)[m]'hmlen)[j]'hjlen)).map
          (fun i => 3 * (e3F k + ((((bfsFamGroups k).take m).map List.sum).sum +
            (((bfsFamGroups k)[m]'hmlen).take j).sum) + i) + k + 1)) :=
      e3LeafListsGo_getElem? k (e3F k)
        (((bfsFamGroups k).take m).map List.sum).sum
        ((bfsFamGroups k)[m]'hmlen) hjlen
    rw [← hgm] at h2
    rw [List.getElem?_eq_getElem hj] at h2
    exact Option.some.inj h2
  have hi' : i < ((bfsFamGroups k)[m]'hmlen)[j]'hjlen := by
    have hlen : (((e3Groups k)[m]'hm)[j]'hj).length =
        ((bfsFamGroups k)[m]'hmlen)[j]'hjlen := by
      rw [hgj, List.length_map, List.length_range]
    rw [hlen] at hi
    exact hi
  have hval : (((e3Groups k)[m]'hm)[j]'hj)[i]'hi =
      3 * (e3F k + ((((bfsFamGroups k).take m).map List.sum).sum +
        (((bfsFamGroups k)[m]'hmlen).take j).sum) + i) + k + 1 := by
    have h2 : (((e3Groups k)[m]'hm)[j]'hj)[i]? =
        some (3 * (e3F k + ((((bfsFamGroups k).take m).map List.sum).sum +
          (((bfsFamGroups k)[m]'hmlen).take j).sum) + i) + k + 1) := by
      have hi'' : i <
          (List.range (((bfsFamGroups k)[m]'hmlen)[j]'hjlen)).length := by
        rw [List.length_range]; exact hi'
      rw [hgj, List.getElem?_map, List.getElem?_eq_getElem hi'',
        List.getElem_range]
      rfl
    rw [List.getElem?_eq_getElem hi] at h2
    exact Option.some.inj h2
  have hgetD : ((bfsFamGroups k)[m]?).getD [] =
      (bfsFamGroups k)[m]'hmlen := by
    simp [List.getElem?_eq_getElem hmlen]
  rw [hval]
  simp only [leafOffset, hgetD]

/-- The E3 trees are genuine `W₃` trees. -/
theorem e3Tree_memW {fund : Ordinal.{0} → ℕ → Ordinal.{0}} {k : ℕ} (hk : k < 3) :
    MemW fund 3 (e3Tree k) := by
  apply memW_levelThree
  · intro g hg
    exact e3Groups_mem_nonempty k hk hg
  · exact e3Groups_nonempty k hk
  · exact e3GroupsGo_flatten_pairwise k (e3F k) 0 (bfsFamGroups k)
      (fun g₀ hg₀ => bfsFamGroups_all_pos k hk g₀ hg₀)

/-- The E3 trees have 189 leaves each (200 steps minus 11 focus steps). -/
theorem e3Tree_leaf_count (k : ℕ) (hk : k < 3) :
    (e3Tree k).terminals.length = 189 := by
  show (levelThree (e3Groups k)).terminals.length = 189
  rw [terminals_levelThree, e3Groups_flatten_length]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> decide

end E3Trees

section E3Initial

/- Brick 7 part 7 step 10 (2026-12-08 18:xx): the (C) E3 initial triple state.

The E3 trees (`e3Tree`, two top-level groups) get the same treatment
the (C) single-group trees got in `CTree`/`CChain`: a per-tree template
table `e3Tab` (all bounds `0` — the room decoupling; the bound is inert
for generated steps since `sigmaGenData` overwrites `d₁`/`d₂` with σ's
answers), the combined table `e3TripleTab` (tree index prefixed, so one
`SigmaGenTable` serves all three trees), and the initial triple state
`bfsTripleInitial` with its API. Downstream: the first focus step
(`stepFocusTableAt_of_e3Tree`, mirror of `stepFocusTableAt_of_cTree`)
and the round construction (each round's three steps, taken in the
`bfsFam_round_order` application order, form a `MixedRound`). -/

/-- The E3 template table for tree `k`: all bounds `0` — the room
decoupling, the table carries no positive bound anywhere. The root
carries the zero sum (never stepped, but the invariant's table
component asks for a datum at every non-leaf position, root included);
`[m]` and `[m, j]` carry the zero bound at their ranks. -/
def e3Tab (k : ℕ) : DataTable
  | [] => some (schedDatum (e3Tree k) 3 ⟨by decide, by decide⟩ 0)
  | [m] => ((e3Groups k)[m]?).map
      (fun g => schedDatum (levelTwo g) 2 ⟨by decide, by decide⟩ 0)
  | [m, j] => ((e3Groups k)[m]?).bind fun g =>
      (g[j]?).map (fun ns => schedDatum (levelOne ns) 1 ⟨by decide, by decide⟩ 0)
  | _ => none

theorem e3Tab_root (k : ℕ) :
    e3Tab k [] = some (schedDatum (e3Tree k) 3 ⟨by decide, by decide⟩ 0) := rfl

theorem e3Tab_single (k : ℕ) {m : ℕ} {g : List (List ℕ)}
    (h : (e3Groups k)[m]? = some g) :
    e3Tab k [m] = some (schedDatum (levelTwo g) 2 ⟨by decide, by decide⟩ 0) := by
  simp [e3Tab, h]

theorem e3Tab_pair (k : ℕ) {m j : ℕ} {g : List (List ℕ)} {ns : List ℕ}
    (h : (e3Groups k)[m]? = some g) (h' : g[j]? = some ns) :
    e3Tab k [m, j] =
      some (schedDatum (levelOne ns) 1 ⟨by decide, by decide⟩ 0) := by
  simp [e3Tab, h, h']

/-- Group `0` of the E3 leaf lists exists on every tree of the family. -/
theorem e3Groups_zero_mem (k : ℕ) (hk : k < 3) :
    (0 : ℕ) < (e3Groups k).length := by
  have h := e3Groups_length k hk
  omega

/-- No position of length `≥ 4` exists in an E3 tree. -/
theorem e3Tree_atPath_none_of_long {k : ℕ} {r : List ℕ}
    (h : 4 ≤ r.length) : (e3Tree k).atPath r = none := by
  obtain ⟨a, b, c, d, rest, rfl⟩ : ∃ a b c d rest, r = a :: b :: c :: d :: rest := by
    cases r with
    | nil => simp at h
    | cons a r1 =>
      cases r1 with
      | nil => simp at h
      | cons b r2 =>
        cases r2 with
        | nil => simp at h
        | cons c r3 =>
          cases r3 with
          | nil => simp at h
          | cons d rest => exact ⟨a, b, c, d, rest, rfl⟩
  show (levelThree (e3Groups k)).atPath
      (a :: b :: c :: d :: rest) = none
  rw [WTree.atPath_cons, children_levelThree, List.getElem?_map]
  cases ha : (e3Groups k)[a]? with
  | none => simp
  | some g =>
    show (levelTwo g).atPath (b :: c :: d :: rest) = none
    rw [WTree.atPath_cons, children_levelTwo, List.getElem?_map]
    cases hb : g[b]? with
    | none => simp
    | some h' =>
      show (levelOne h').atPath (c :: d :: rest) = none
      rw [WTree.atPath_cons, children_levelOne, List.getElem?_map]
      cases hc : h'[c]? with
      | none => simp
      | some m =>
        show (WTree.node 0 (some m) []).atPath (d :: rest) = none
        rw [WTree.atPath_cons]
        rfl

/-- The E3 table meets the invariant's table component at every
non-leaf position of the E3 tree: the datum is legal, its focus
position is the node itself, and its label is the node's label.
Proved by direct case analysis on the position (root / `[m]` /
`[m, j]` / leaf / too long), mirroring `cTab_spec` without the
successor-position characterisation — the E3 successor positions
(two groups) need no `succPositions` lemma of their own here. -/
theorem e3Tab_spec {k : ℕ}
    {q : List ℕ} {nq : WTree.{0}}
    (hat : (e3Tree k).atPath q = some nq) (h0 : nq.label ≠ 0) :
    ∃ F, e3Tab k q = some F ∧ F.Legal ∧ F.pos.1 = nq ∧
      (F.label : Ordinal) = nq.label := by
  cases q with
  | nil =>
    refine ⟨schedDatum (e3Tree k) 3 ⟨by decide, by decide⟩ 0,
      e3Tab_root k, schedDatum_legal _ _ _ _, ?_, ?_⟩
    · have hnq : nq = e3Tree k := by
        rw [WTree.atPath_nil] at hat
        exact (Option.some.inj hat).symm
      rw [schedDatum_pos, hnq]
    · have hnq : nq = e3Tree k := by
        rw [WTree.atPath_nil] at hat
        exact (Option.some.inj hat).symm
      rw [schedDatum_label, hnq, e3Tree_label]
      norm_cast
  | cons m q' =>
    cases q' with
    | nil =>
      have hat' : (levelThree (e3Groups k)).atPath [m] = some nq := hat
      rw [atPath_levelThree] at hat'
      obtain ⟨g, hg, hnq'⟩ := Option.map_eq_some_iff.mp hat'
      have hnq : nq = levelTwo g := hnq'.symm
      refine ⟨schedDatum (levelTwo g) 2 ⟨by decide, by decide⟩ 0,
        e3Tab_single k hg, schedDatum_legal _ _ _ _, ?_, ?_⟩
      · rw [schedDatum_pos, hnq]
      · rw [schedDatum_label, hnq]
        exact_mod_cast (label_levelTwo _).symm
    | cons j q'' =>
      cases q'' with
      | nil =>
        have hat' : (levelThree (e3Groups k)).atPath [m, j] = some nq := hat
        rw [atPath_levelThree_pair] at hat'
        obtain ⟨g, hg, h2⟩ := Option.bind_eq_some_iff.mp hat'
        obtain ⟨ns, hns, hnq'⟩ := Option.map_eq_some_iff.mp h2
        have hnq : nq = levelOne ns := hnq'.symm
        refine ⟨schedDatum (levelOne ns) 1 ⟨by decide, by decide⟩ 0,
          e3Tab_pair k hg hns, schedDatum_legal _ _ _ _, ?_, ?_⟩
        · rw [schedDatum_pos, hnq]
        · rw [schedDatum_label, hnq]
          exact_mod_cast (label_levelOne _).symm
      | cons i q''' =>
        cases q''' with
        | nil =>
          have hat' : (levelThree (e3Groups k)).atPath [m, j, i] = some nq := hat
          rw [atPath_levelThree_triple] at hat'
          obtain ⟨g, hg, h2⟩ := Option.bind_eq_some_iff.mp hat'
          obtain ⟨h', hh', h3⟩ := Option.bind_eq_some_iff.mp h2
          obtain ⟨n, hn, hnq'⟩ := Option.map_eq_some_iff.mp h3
          rw [← hnq'] at h0
          exact (h0 rfl).elim
        | cons d rest =>
          have hlong : (e3Tree k).atPath (m :: j :: i :: d :: rest) = none :=
            e3Tree_atPath_none_of_long (by
              simp only [List.length_cons]; omega)
          rw [hlong] at hat
          exact (Option.some_ne_none _ hat.symm).elim

/-- The σ-matched combined table for the E3 triple: at position
`t :: q` it reads tree `t`'s own E3 table at `q`, and `none`
elsewhere. -/
def e3TripleTab : DataTable
  | t :: q => e3Tab t q
  | _ => none

theorem e3TripleTab_cons (t : ℕ) (q : List ℕ) :
    e3TripleTab (t :: q) = e3Tab t q := rfl

/-- The designated node of tree `t` of the E3 triple: the
level-two node at position `[0]` (group `0`). -/
abbrev e3TripleNode (t : Fin 3) : WTree.{0} :=
  levelTwo ((e3Groups t.val)[0]'(by have h := e3Groups_length t.val t.isLt; omega))

/-- The E3 table datum at the designated node of tree `t`:
label `2`, bound `0`. -/
abbrev e3TripleDatum (t : Fin 3) : FocusData :=
  schedDatum (e3TripleNode t) 2 ⟨by decide, by decide⟩ 0

/-- The combined table at a tree's designated position `[t, 0]` is
that tree's E3 datum there (bound `0`). -/
theorem e3TripleTab_zero (t : Fin 3) :
    e3TripleTab [t.val, 0] = some (e3TripleDatum t) := by
  show e3Tab t.val [0] = some (e3TripleDatum t)
  have h0 : (0 : ℕ) < (e3Groups t.val).length :=
    e3Groups_zero_mem t.val t.isLt
  rw [e3Tab_single t.val (List.getElem?_eq_getElem h0)]

/-- The initial three-tree state over the E3 triple. -/
noncomputable abbrev bfsTripleInitial (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund) : ThreeIterState :=
  ThreeIterState.initial (e3Tree 0) (e3Tree 1) (e3Tree 2) fund hfund
    (e3Tree_memW (by decide)) (e3Tree_memW (by decide)) (e3Tree_memW (by decide))
    (e3Tab 0) (e3Tab 1) (e3Tab 2)
    (fun q nq hat h0 => e3Tab_spec hat h0)
    (fun q nq hat h0 => e3Tab_spec hat h0)
    (fun q nq hat h0 => e3Tab_spec hat h0)

/-- The E3 initial state satisfies the three-tree invariants. -/
theorem bfsTripleInitial_threeInv {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    (bfsTripleInitial fund hfund).ThreeInv :=
  ThreeIterState.initial_threeInv (e3Tree 0) (e3Tree 1) (e3Tree 2)
    fund hfund
    (e3Tree_memW (by decide)) (e3Tree_memW (by decide)) (e3Tree_memW (by decide))
    (e3Tab 0) (e3Tab 1) (e3Tab 2)
    (fun q nq hat h0 => e3Tab_spec hat h0)
    (fun q nq hat h0 => e3Tab_spec hat h0)
    (fun q nq hat h0 => e3Tab_spec hat h0)

/-- Every pair play of the E3 initial state is empty. -/
theorem bfsTripleInitial_plays_empty {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (k : Fin 3) :
    (bfsTripleInitial fund hfund).plays k = [] :=
  ThreeIterState.initial_plays_empty (e3Tree 0) (e3Tree 1) (e3Tree 2)
    fund hfund
    (e3Tree_memW (by decide)) (e3Tree_memW (by decide)) (e3Tree_memW (by decide))
    (e3Tab 0) (e3Tab 1) (e3Tab 2)
    (fun q nq hat h0 => e3Tab_spec hat h0)
    (fun q nq hat h0 => e3Tab_spec hat h0)
    (fun q nq hat h0 => e3Tab_spec hat h0) k

/-- Every tree of the E3 initial state has only the root created. -/
theorem bfsTripleInitial_trees_created {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).build.created = {[]} := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> rfl

/-- Every tree of the E3 initial state has next slot `0` at the
root. -/
theorem bfsTripleInitial_trees_nextSlot {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).build.nextSlot [] = 0 := by
  rcases fin_three_eq t with rfl | rfl | rfl <;>
    · show Nat.find (exists_missing_slot
        ((bfsTripleInitial fund hfund).trees _).build []) = 0
      rw [Nat.find_eq_iff]
      constructor
      · show [0] ∉ ({[]} : Finset (List ℕ))
        decide
      · intro m hm
        omega

/-- Every tree of the E3 initial state has quota `2` at the root
(the root has two children — the two top-level groups). -/
theorem bfsTripleInitial_trees_quota {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).build.quota [] = 2 := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact e3Tree_children_length 0 (by decide)
  · exact e3Tree_children_length 1 (by decide)
  · exact e3Tree_children_length 2 (by decide)

/-- The table datum at `[0]` of any tree of the E3 initial state is
that tree's E3 datum. -/
theorem bfsTripleInitial_trees_tab_zero {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).tab [0] = some (e3TripleDatum t) := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact e3Tab_single 0
      (List.getElem?_eq_getElem (e3Groups_zero_mem 0 (by decide)))
  · exact e3Tab_single 1
      (List.getElem?_eq_getElem (e3Groups_zero_mem 1 (by decide)))
  · exact e3Tab_single 2
      (List.getElem?_eq_getElem (e3Groups_zero_mem 2 (by decide)))

/-- The node at `[0]` of any tree of the E3 initial state is its
level-two node. -/
theorem bfsTripleInitial_trees_atPath_zero {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).region.tree.atPath [0] =
      some (e3TripleNode t) := by
  rcases fin_three_eq t with rfl | rfl | rfl <;>
    exact e3Tree_atPath_zero _ (e3Groups_zero_mem _ (by decide))

/-- Every tree of the E3 initial state has bound `0`. -/
theorem bfsTripleInitial_trees_bound {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).strong.bound = 0 := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> rfl

/-- Every tree of the E3 initial state carries the shared
fundamental sequence. -/
theorem bfsTripleInitial_trees_fund {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).fund = fund := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> rfl

/-- The E3 initial state is unfinished: tree `0` still carries the
obligation `(3, 2)` (two top-level groups to create). -/
theorem bfsTripleInitial_unfinished {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ¬ (bfsTripleInitial fund hfund).Complete := by
  intro hcomp
  have hunf : PlayState.Unfinished
      (((bfsTripleInitial fund hfund).trees 0).play) := by
    refine ⟨(3, 2), ?_, by decide⟩
    have hlen : (e3Tree 0).children.length = 2 :=
      e3Tree_children_length 0 (by decide)
    show (3, (2 : ℕ)) ∈ [(3, (e3Tree 0).children.length)]
    rw [hlen]
    exact List.mem_singleton_self _
  exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf

/-- The σ-generation table with the combined E3 table generates, at a
tree's designated position, the σ-generated datum from that tree's own
E3 datum. -/
theorem SigmaGenTable.genData_e3TripleTab {T : SigmaGenTable}
    (hT : T.tab = e3TripleTab) {G : ThreeIterState} (t : Fin 3) :
    T.genData G t [t.val, 0] =
      some (sigmaGenData T.σ G t (e3TripleDatum t)) := by
  apply SigmaGenTable.genData_of_tab
  rw [hT]
  exact e3TripleTab_zero t

end E3Initial

section E3OneApi

/-! ### E3 `[1]` datum / node API

The second designated node / datum of the E3 triple (group `1`), moved
up before `E3FirstRound`: the round-1 extension (post-round-1 setup
facts for round 2) needs this API, and the `[1]` focus-step lemma
itself stays in `E3SecondRound` below.

The node is `levelTwo` of group `1`, whose leaf-list count is `7 - t`
(trees 0, 1, 2 hold 7, 6, 5), so a `[1]` step's `commonMax` is `6 - t`
and its room is `bound + 1 < 7 - t`. -/

/-- The second designated node of tree `t` of the E3 triple: the
level-two node at position `[1]` (group `1`). -/
abbrev e3TripleNodeOne (t : Fin 3) : WTree.{0} :=
  levelTwo ((e3Groups t.val)[1]'(by have h := e3Groups_length t.val t.isLt; omega))

/-- The E3 table datum at the second designated node of tree `t`:
label `2`, bound `0`. -/
abbrev e3TripleDatumOne (t : Fin 3) : FocusData :=
  schedDatum (e3TripleNodeOne t) 2 ⟨by decide, by decide⟩ 0

/-- Group `1` of the E3 leaf lists exists on every tree of the family. -/
theorem e3Groups_one_mem (k : ℕ) (hk : k < 3) :
    (1 : ℕ) < (e3Groups k).length := by
  have h := e3Groups_length k hk
  omega

/-- Group `1` of tree `k` holds `7 - k` leaf lists. -/
theorem e3Groups_one_length (k : ℕ) (hk : k < 3) :
    ((e3Groups k)[1]'(e3Groups_one_mem k hk)).length = 7 - k := by
  have hfam : (1 : ℕ) < (bfsFamGroups k).length := by
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl <;> decide
  have hget := e3GroupsGo_getElem? k (e3F k) 0 (bfsFamGroups k) (m := 1) hfam
  have hget' : (e3Groups k)[1]? =
      some (e3LeafListsGo k (e3F k) _ ((bfsFamGroups k)[1]'hfam)) := hget
  rw [List.getElem?_eq_getElem (e3Groups_one_mem k hk)] at hget'
  have heq := Option.some.inj hget'
  rw [heq, e3LeafListsGo_length]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> rfl

/-- The combined table at a tree's second designated position `[t, 1]`
is that tree's E3 datum there (bound `0`). -/
theorem e3TripleTab_one (t : Fin 3) :
    e3TripleTab [t.val, 1] = some (e3TripleDatumOne t) := by
  show e3Tab t.val [1] = some (e3TripleDatumOne t)
  have h1 : (1 : ℕ) < (e3Groups t.val).length :=
    e3Groups_one_mem t.val t.isLt
  rw [e3Tab_single t.val (List.getElem?_eq_getElem h1)]

/-- At the second designated position, the table generates the tree's
own E3 datum there. -/
theorem SigmaGenTable.genData_e3TripleTab_one {T : SigmaGenTable}
    (hT : T.tab = e3TripleTab) {G : ThreeIterState} (t : Fin 3) :
    T.genData G t [t.val, 1] =
      some (sigmaGenData T.σ G t (e3TripleDatumOne t)) := by
  apply SigmaGenTable.genData_of_tab
  rw [hT]
  exact e3TripleTab_one t

/-- The second designated node of tree `t` has `7 - t` children. -/
theorem e3TripleNodeOne_children_length (t : Fin 3) :
    (e3TripleNodeOne t).children.length = 7 - t.val := by
  show (levelTwo ((e3Groups t.val)[1]'(e3Groups_one_mem t.val t.isLt))).children.length = 7 - t.val
  rw [children_length_levelTwo]
  exact e3Groups_one_length t.val t.isLt

end E3OneApi

section E3FirstRound

/- Brick 7 part 7 step 11 (2026-12-08 19:xx): the (C) E3 first focus
step + first balanced round.

Round 0 of the E3 family is the three `[0]` focus steps (phase A,
`m = 0`), with child counts `2, 3, 4` -- the group-0 leaf-list counts.
The `bfsFam_round_order` application order for round 0 is tree order
`0, 1, 2` (ascending `C`), so the three steps face bounds `0, 1, 2`
and room is the tight `B + 1 < C` at each step, exactly as in
`cBalancedRound_one`. The step lemma is the mirror of
`stepFocusTableAt_of_cTree`, with the E3 node/datum/table; the round
theorem mirrors `cBalancedRound_one`, with one difference forced by
the two top-level groups: tree `0`'s play entries after the round are
`[(3, 1), (2, 2)]` (the `(3, 2)` obligation drops to `(3, 1)` -- one
group remains -- plus the new `(2, 2)`), not `[(2, 2)]`.

BLOCKER (recorded, not solved here): round 1 cannot continue in BFS
order under the current step machinery. `IterState.Step` requires the
stepped position to be the `PosLt`-designated one, and after round 0
tree `0` is designated at `[0, 0]` (lex-first among the pending
`{[1], [0, 0]}`), while the BFS walk's round-1 step is `[1]`. The
theorem `e3_not_designated_one_after_first_create` states this
precisely: `[1]` is not designated after the first `[0]` step. The
E3 landing still needs its ruling on how the BFS order is threaded
into the (C) step machinery (see PROGRESS.md).

Downstream: the general focus-step lemma at arbitrary designated
positions (rounds 1-10) and the round induction to `MixedChain`,
once the designation question is ruled. -/

/-- Group `0` of the E3 leaf lists has `k + 2` leaf-lists (the
anti-diagonal phase-A values `[[2, 7], [3, 6], [4, 5]]`). -/
theorem e3Groups_zero_length (k : ℕ) (hk : k < 3) :
    ((e3Groups k)[0]'(e3Groups_zero_mem k hk)).length = k + 2 := by
  have hfam : (0 : ℕ) < (bfsFamGroups k).length := by
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl <;> decide
  have hget := e3GroupsGo_getElem? k (e3F k) 0 (bfsFamGroups k) (m := 0) hfam
  simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at hget
  have hget' : (e3Groups k)[0]? =
      some (e3LeafListsGo k (e3F k) 0 ((bfsFamGroups k)[0]'hfam)) := hget
  rw [List.getElem?_eq_getElem (e3Groups_zero_mem k hk)] at hget'
  have heq := Option.some.inj hget'
  rw [heq, e3LeafListsGo_length]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;> rfl

/-- The designated node of tree `t` has `t + 2` children (its group-0
leaf-list count). -/
theorem e3TripleNode_children_length (t : Fin 3) :
    (e3TripleNode t).children.length = t.val + 2 := by
  show (levelTwo ((e3Groups t.val)[0]'(e3Groups_zero_mem t.val t.isLt))).children.length = t.val + 2
  rw [children_length_levelTwo]
  exact e3Groups_zero_length t.val t.isLt

/-- The node at `[0, 0]` of tree `0` is its first level-one node,
carrying the ten leaf values `34, 37, …, 61` (leaf values
`3 * (11 + i) + 1`). -/
theorem e3Tree_zero_atPath_pair :
    (e3Tree 0).atPath [0, 0] =
      some (levelOne [34, 37, 40, 43, 46, 49, 52, 55, 58, 61]) := by
  have hm : (0 : ℕ) < (e3Groups 0).length := e3Groups_zero_mem 0 (by decide)
  have hj : (0 : ℕ) < ((e3Groups 0)[0]'hm).length := by
    have h : ((e3Groups 0)[0]'hm).length = 0 + 2 :=
      e3Groups_zero_length 0 (by decide)
    omega
  have hL : ((e3Groups 0)[0]'hm)[0]'hj =
      [34, 37, 40, 43, 46, 49, 52, 55, 58, 61] := by rfl
  rw [e3Tree_atPath_pair 0 hm hj, hL]

/-- With two top-level groups to create, the position `[0, 0]` is
still designated after the first `[0]` step: the pending positions
are `[1]` (root, one group left) and `[0, 0]` (first child of the
new node), and `[0, 0]` is `PosLt`-first (`0 < 1` at the head).
Mirror of `BuildState.isDesignated_zero_zero_of_initial`, with the
root quota `2` instead of `1`. -/
theorem BuildState.isDesignated_zero_zero_of_initial_two {B : BuildState}
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (B.create [] [0] 2).IsDesignated [0, 0] := by
  have hcr : (B.create [] [0] 2).created = {[], [0]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hq0 : (B.create [] [0] 2).quota [] = 1 := by
    have h := BuildState.create_quota_parent (B := B) (p := []) (q := [0]) (qq := 2)
      (by simp)
    rw [hq] at h
    exact h
  have hq1 : (B.create [] [0] 2).quota [0] = 2 := BuildState.create_quota_new
  have hchild : B.ChildrenInitial := by
    intro p k hmem j _
    rw [hcreated, Finset.mem_singleton] at hmem
    have hlen := congrArg List.length hmem
    simp at hlen
  have hnsR : (B.create [] [0] 2).nextSlot [] = 1 := by
    have h := BuildState.nextSlot_create_parent B (p := []) (qq := 2) hchild
    rw [hns] at h
    exact h
  have hns0 : (B.create [] [0] 2).nextSlot [0] = 0 := by
    show Nat.find (exists_missing_slot (B.create [] [0] 2) [0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [BuildState.create_mem_created, hcreated, Finset.mem_singleton]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0], by rw [hcr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self [0]), by rw [hq1]; decide, by rw [hns0]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    rw [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Or.inr (by rw [hrq, hnsR]; exact List.Lex.rel (by decide))
    · exact Or.inl (by rw [hrq, hns0]; rfl)

/-- After the first `[0]` step on a two-group build state, `[1]` is
not designated: the designated position is `[0, 0]` (unique), so no
table step can be taken at `[1]` from the post-round-0 state. This
is the precise obstruction to continuing the E3 round construction
in BFS order under the current `PosLt` designation -- see the section
header and PROGRESS.md. -/
theorem e3_not_designated_one_after_first_create {B : BuildState}
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ¬ (B.create [] [0] 2).IsDesignated [1] := by
  intro h
  have hdes := BuildState.isDesignated_zero_zero_of_initial_two hcreated hns hq
  have heq := BuildState.designated_unique hdes h
  simp at heq

/-- A table focus step at an E3 tree's designated node, for any
bound-respecting σ, from any invariant state whose tree `t` still
sits at its E3 initial position with room: the σ-generated datum
has bounds `0, 0` (bound-respecting against the E3 datum's `gSucc`
flags), so the successor realisation applies; the realising step is
then re-pointed at the tree's own table datum — legal and exact,
since the two data agree on the bounds — and the two single-tree
steps coincide, because `IterState.step` only reads a datum's label
and focus position. The step's common maximum is the terminal index
`t + 1` of the designated node. Mirror of
`stepFocusTableAt_of_cTree`, with the E3 node/datum/table. -/
theorem stepFocusTableAt_of_e3Tree
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[]})
    (hns : (G.trees t).build.nextSlot [] = 0)
    (hquota : 0 < (G.trees t).build.quota [])
    (hdes : (G.trees t).build.IsDesignated [0])
    (htab : (G.trees t).tab [0] = some (e3TripleDatum t))
    (hat : (G.trees t).region.tree.atPath [0] = some (e3TripleNode t))
    (hroom : (G.trees t).strong.bound + 1 < t.val + 2)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = t.val + 1 ∧
      ThreeIterState.StepFocusTableAt T G
        (G.stepFocus t [] (sigmaGenData T.σ G t (e3TripleDatum t)) Tp
          (e3TripleNode t) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatum t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatum t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatum t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatum t).pos.1 = e3TripleNode t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNode t).label = 2 := label_levelTwo _
  have hnq0 : (e3TripleNode t).label ≠ 0 := by
    rw [hnqlab]
    exact two_ne_zero
  have hchild : (e3TripleNode t).children.length = t.val + 2 :=
    e3TripleNode_children_length t
  set F := sigmaGenData T.σ G t (e3TripleDatum t) with hFdef
  have hgen : T.genData G t [t.val, 0] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab hTtab t
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNode t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatum t).label :=
    sigmaGenData_label _ _ _ _
  have h21 : (e3TripleNode t).label = (1 : Ordinal.{0}) + 1 := by
    rw [hnqlab]
    norm_cast
  have hmemW : MemW fund ((1 : Ordinal.{0}) + 1) (e3TripleNode t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h21, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNode t).children.length := by
    rw [hFbA, hFbB, hchild]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatum t } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatum t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatum t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatum t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatum t).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatum t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNode t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h21).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNode t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h21).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [] F Tp (e3TripleNode t) Xi Xj =
      (G.trees t).step [] (e3TripleDatum t) Tp₂ (e3TripleNode t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  have hTpMax' : Tp.label.commonMax = t.val + 1 := by
    rw [hTpMax, hchild]
    omega
  refine ⟨Tp, hT, Xi, Xj, hTpMax', ?_⟩
  refine ⟨[], [t.val, 0], F, Tp, e3TripleNode t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[], e3TripleDatum t, Tp₂, e3TripleNode t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    exact Finset.mem_singleton_self []
  · exact hquota
  · rw [hns, List.nil_append]
    exact hdes
  · rw [hns, List.nil_append]
    exact htab
  · exact hF₂legal
  · rw [hns, List.nil_append]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- Every tree of the E3 initial state carries its `[1]` datum in the
table: the second top group's datum (label `2`, bound `0`). -/
theorem bfsTripleInitial_trees_tab_one {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).tab [1] = some (e3TripleDatumOne t) := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact e3Tab_single 0
      (List.getElem?_eq_getElem (e3Groups_one_mem 0 (by decide)))
  · exact e3Tab_single 1
      (List.getElem?_eq_getElem (e3Groups_one_mem 1 (by decide)))
  · exact e3Tab_single 2
      (List.getElem?_eq_getElem (e3Groups_one_mem 2 (by decide)))

/-- Every tree of the E3 initial state sits on its `[1]` node: the
second top group, a level-two node. -/
theorem bfsTripleInitial_trees_atPath_one {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).region.tree.atPath [1] =
      some (e3TripleNodeOne t) := by
  rcases fin_three_eq t with rfl | rfl | rfl <;>
    exact e3Tree_atPath_zero _ (e3Groups_one_mem _ (by decide))

/-- A focus step of the three-tree state preserves every tree's table
(proved here, in `Assembly`, because the same-named lemma in
`Dichotomy` sits downstream of this file and is not in scope): the
step itself leaves `tab` untouched and the two-round sync does too,
both definitionally. -/
theorem ThreeIterState.stepFocus_tab_all (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0})
    (Xi Xj : Finset ℕ) (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) (i : Fin 3) :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).tab = (G.trees i).tab := by
  show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).tab = (G.trees i).tab
  by_cases hi : i = t
  · subst hi
    simp only [ThreeIterState.stepFocusTrees, if_true, IterState.syncTwoRounds,
      IterState.step]
  · simp only [ThreeIterState.stepFocusTrees, hi, if_false, IterState.syncTwoRounds]

/-- A leaf step of the three-tree state preserves every tree's table
(local copy, mirroring `ThreeIterState.stepFocus_tab_all` above:
`Dichotomy`'s `stepLeaf_tab` sits downstream and is not in scope). -/
theorem ThreeIterState.stepLeaf_tab_all (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) (i : Fin 3) :
    ((G.stepLeaf t p n nq hG hfresh).trees i).tab = (G.trees i).tab := by
  show (G.stepLeafTrees t p n nq hG hfresh i).tab = (G.trees i).tab
  by_cases hi : i = t
  · subst hi
    simp only [ThreeIterState.stepLeafTrees, if_true, IterState.syncTwoRounds,
      IterState.leafStep]
  · simp only [ThreeIterState.stepLeafTrees, hi, if_false, IterState.syncTwoRounds]

/-- A tree-indexed focus step keeps the table of every tree. -/
theorem ThreeIterState.stepFocusTableAt_tab_all {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) (i : Fin 3) :
    (G'.trees i).tab = (G.trees i).tab := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  exact ThreeIterState.stepFocus_tab_all G t p F Tp nq Xi Xj hG hT i

/-- A tree-indexed table step keeps the table of every tree. -/
theorem ThreeIterState.tableStepAt_tab_all {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) (i : Fin 3) :
    (G'.trees i).tab = (G.trees i).tab := by
  rcases h with ⟨rfl, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hstep, rfl⟩
  · exact ThreeIterState.stepFocusTableAt_tab_all hfocus i
  · exact ThreeIterState.stepLeaf_tab_all G t p n nq hG hfresh i

/-- A balanced round keeps the table of every tree. -/
theorem ThreeIterState.balancedRound_tab {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BalancedRound T T' G G') (i : Fin 3) :
    (G'.trees i).tab = (G.trees i).tab := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, -, -, -, hstep₁, ⟨rfl, hstep₂⟩, ⟨rfl, hstep₃⟩⟩ := h
  rw [ThreeIterState.stepFocusTableAt_tab_all hstep₃,
    ThreeIterState.stepFocusTableAt_tab_all hstep₂,
    ThreeIterState.tableStepAt_tab_all hstep₁]

/-- The first balanced round at the E3 initial state, for any
bound-respecting σ with the σ-matched table: three focus steps in
increasing tree order `0, 1, 2` (the `bfsFam_round_order` application
order for round 0, since the child counts `2, 3, 4` are ascending),
so the shared bound grows `0 → 1 → 2 → 3` and room holds at each step
(`bound + 1 < t + 2`). Tree `0` ends designated at `[0, 0]`, whose
node is the first level-one node `[34, 37, …, 61]`; the state is
unfinished (tree `0`'s entries are `[(3, 1), (2, 2)]`). Mirror of
`cBalancedRound_one`, with the E3 node/datum/table. This is round 1
of the E3 chain, verified directly. -/
theorem bfsBalancedRound_one
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T' : SigmaGenTable) (G' : ThreeIterState),
      ThreeIterState.BalancedRound T T' (bfsTripleInitial fund hfund) G' ∧
      G'.bound = 3 ∧
      (G'.trees 0).build.IsDesignated [0, 0] ∧
      (G'.trees 0).region.tree.atPath [0, 0] =
        some (levelOne [34, 37, 40, 43, 46, 49, 52, 55, 58, 61]) ∧
      ¬ G'.Complete ∧
      (G'.trees 0).play.entries = [(3, 1), (2, 2)] ∧
      ∀ t : Fin 3,
        (G'.trees t).build =
          ((bfsTripleInitial fund hfund).trees t).build.create [] [0] (t.val + 2) ∧
        (G'.trees t).build.created = {[], [0]} ∧
        (G'.trees t).build.nextSlot [] = 1 ∧
        (G'.trees t).build.quota [] = 1 ∧
        (G'.trees t).tab [1] = some (e3TripleDatumOne t) ∧
        (G'.trees t).region.tree.atPath [1] = some (e3TripleNodeOne t) ∧
        (G'.trees t).fund = fund ∧
        (G'.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  have hG₀ : (bfsTripleInitial fund hfund).ThreeInv :=
    bfsTripleInitial_threeInv hfund
  have hb₀ : (bfsTripleInitial fund hfund).bound = 0 :=
    bfsTripleInitial_trees_bound hfund 0
  obtain ⟨Tp₀, hT₀, Xi₀, Xj₀, hmax₀, hstep₀⟩ :=
    stepFocusTableAt_of_e3Tree hfund hTtab hσ hG₀ 0
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (by have hq := bfsTripleInitial_trees_quota hfund 0; omega)
      (BuildState.isDesignated_zero_of_initial
        (bfsTripleInitial_trees_created hfund 0)
        (bfsTripleInitial_trees_nextSlot hfund 0)
        (by have hq := bfsTripleInitial_trees_quota hfund 0; omega))
      (bfsTripleInitial_trees_tab_zero hfund 0)
      (bfsTripleInitial_trees_atPath_zero hfund 0)
      (by rw [bfsTripleInitial_trees_bound hfund 0]; decide)
      (bfsTripleInitial_trees_fund hfund 0)
  set G₁ := (bfsTripleInitial fund hfund).stepFocus 0 []
      (sigmaGenData T.σ (bfsTripleInitial fund hfund) 0 (e3TripleDatum 0)) Tp₀
      (e3TripleNode 0) Xi₀ Xj₀ hG₀ hT₀ with hG₁def
  have hG₁ : G₁.ThreeInv := ThreeIterState.stepFocusTableAt_threeInv hstep₀
  have hb₁ : G₁.bound = 1 := by
    have h := ThreeIterState.stepFocus_bound (bfsTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (bfsTripleInitial fund hfund) 0 (e3TripleDatum 0)) Tp₀
      (e3TripleNode 0) Xi₀ Xj₀ hG₀ hT₀
    rw [hb₀, hmax₀] at h
    exact h
  have hb1 : (G₁.trees 1).build = ((bfsTripleInitial fund hfund).trees 1).build := by
    rw [hG₁def]
    exact ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have ht1 : (G₁.trees 1).tab = ((bfsTripleInitial fund hfund).trees 1).tab := by
    rw [hG₁def]
    exact ThreeIterState.stepFocus_tab_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcreated₁ : (G₁.trees 1).build.created = {[]} := by
    rw [hb1]
    exact bfsTripleInitial_trees_created hfund 1
  have hns₁ : (G₁.trees 1).build.nextSlot [] = 0 := by
    rw [hb1]
    exact bfsTripleInitial_trees_nextSlot hfund 1
  have hquota₁ : 0 < (G₁.trees 1).build.quota [] := by
    rw [hb1]
    have hq := bfsTripleInitial_trees_quota hfund 1
    omega
  have hdes₁ : (G₁.trees 1).build.IsDesignated [0] :=
    BuildState.isDesignated_zero_of_initial hcreated₁ hns₁ hquota₁
  have htab₁ : (G₁.trees 1).tab [0] = some (e3TripleDatum 1) := by
    rw [ht1]
    exact bfsTripleInitial_trees_tab_zero hfund 1
  have hat₁ : (G₁.trees 1).region.tree.atPath [0] = some (e3TripleNode 1) := by
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_region_tree (bfsTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (bfsTripleInitial fund hfund) 0 (e3TripleDatum 0)) Tp₀
      (e3TripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 1]
    exact bfsTripleInitial_trees_atPath_zero hfund 1
  have hroom₁ : (G₁.trees 1).strong.bound + 1 < (1 : Fin 3).val + 2 := by
    have hbb : (G₁.trees 1).strong.bound = G₁.bound := ThreeIterState.bound_eq G₁ 1
    rw [hbb, hb₁]
    decide
  have hf1 : (G₁.trees 1).fund = fund := by
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_fund (bfsTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (bfsTripleInitial fund hfund) 0 (e3TripleDatum 0)) Tp₀
      (e3TripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 1]
    exact bfsTripleInitial_trees_fund hfund 1
  obtain ⟨Tp₁, hT₁, Xi₁, Xj₁, hmax₁, hstep₁⟩ :=
    stepFocusTableAt_of_e3Tree hfund hTtab hσ hG₁ 1
      hcreated₁ hns₁ hquota₁ hdes₁ htab₁ hat₁ hroom₁ hf1
  set G₂ := G₁.stepFocus 1 []
      (sigmaGenData T.σ G₁ 1 (e3TripleDatum 1)) Tp₁
      (e3TripleNode 1) Xi₁ Xj₁ hG₁ hT₁ with hG₂def
  have hG₂ : G₂.ThreeInv := ThreeIterState.stepFocusTableAt_threeInv hstep₁
  have hb₂ : G₂.bound = 2 := by
    have h := ThreeIterState.stepFocus_bound G₁ 1 []
      (sigmaGenData T.σ G₁ 1 (e3TripleDatum 1)) Tp₁
      (e3TripleNode 1) Xi₁ Xj₁ hG₁ hT₁
    rw [hb₁, hmax₁] at h
    exact h
  have hb2 : (G₂.trees 2).build = (G₁.trees 2).build := by
    rw [hG₂def]
    exact ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have ht2 : (G₂.trees 2).tab = (G₁.trees 2).tab := by
    rw [hG₂def]
    exact ThreeIterState.stepFocus_tab_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcreated₂ : (G₂.trees 2).build.created = {[]} := by
    rw [hb2, hG₁def]
    exact bfsTripleInitial_trees_created hfund 2
  have hns₂ : (G₂.trees 2).build.nextSlot [] = 0 := by
    rw [hb2, hG₁def]
    exact bfsTripleInitial_trees_nextSlot hfund 2
  have hquota₂ : 0 < (G₂.trees 2).build.quota [] := by
    rw [hb2, hG₁def]
    show (0 : ℕ) < ((bfsTripleInitial fund hfund).trees 2).build.quota []
    have hq := bfsTripleInitial_trees_quota hfund 2
    omega
  have hdes₂ : (G₂.trees 2).build.IsDesignated [0] :=
    BuildState.isDesignated_zero_of_initial hcreated₂ hns₂ hquota₂
  have htab₂ : (G₂.trees 2).tab [0] = some (e3TripleDatum 2) := by
    rw [ht2, hG₁def]
    exact bfsTripleInitial_trees_tab_zero hfund 2
  have hat₂ : (G₂.trees 2).region.tree.atPath [0] = some (e3TripleNode 2) := by
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_region_tree G₁ 1 []
      (sigmaGenData T.σ G₁ 1 (e3TripleDatum 1)) Tp₁
      (e3TripleNode 1) Xi₁ Xj₁ hG₁ hT₁ 2]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_region_tree (bfsTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (bfsTripleInitial fund hfund) 0 (e3TripleDatum 0)) Tp₀
      (e3TripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 2]
    exact bfsTripleInitial_trees_atPath_zero hfund 2
  have hroom₂ : (G₂.trees 2).strong.bound + 1 < (2 : Fin 3).val + 2 := by
    have hbb : (G₂.trees 2).strong.bound = G₂.bound := ThreeIterState.bound_eq G₂ 2
    rw [hbb, hb₂]
    decide
  have hf2 : (G₂.trees 2).fund = fund := by
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_fund G₁ 1 []
      (sigmaGenData T.σ G₁ 1 (e3TripleDatum 1)) Tp₁
      (e3TripleNode 1) Xi₁ Xj₁ hG₁ hT₁ 2]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_fund (bfsTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (bfsTripleInitial fund hfund) 0 (e3TripleDatum 0)) Tp₀
      (e3TripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 2]
    exact bfsTripleInitial_trees_fund hfund 2
  obtain ⟨Tp₂, hT₂, Xi₂, Xj₂, hmax₂, hstep₂⟩ :=
    stepFocusTableAt_of_e3Tree hfund hTtab hσ hG₂ 2
      hcreated₂ hns₂ hquota₂ hdes₂ htab₂ hat₂ hroom₂ hf2
  set G₃ := G₂.stepFocus 2 []
      (sigmaGenData T.σ G₂ 2 (e3TripleDatum 2)) Tp₂
      (e3TripleNode 2) Xi₂ Xj₂ hG₂ hT₂ with hG₃def
  have hb₃ : G₃.bound = 3 := by
    have h := ThreeIterState.stepFocus_bound G₂ 2 []
        (sigmaGenData T.σ G₂ 2 (e3TripleDatum 2)) Tp₂
        (e3TripleNode 2) Xi₂ Xj₂ hG₂ hT₂
    rw [hb₂, hmax₂] at h
    exact h
  have hchild0 : (e3TripleNode 0).children.length = 2 := by
    simpa using e3TripleNode_children_length (0 : Fin 3)
  have hbuild₃ : (G₃.trees 0).build =
      ((bfsTripleInitial fund hfund).trees 0).build.create [] [0] 2 := by
    rw [hG₃def]
    rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
      bfsTripleInitial_trees_nextSlot hfund 0, List.nil_append, hchild0]
  have hdes₃ : (G₃.trees 0).build.IsDesignated [0, 0] := by
    rw [hbuild₃]
    exact BuildState.isDesignated_zero_zero_of_initial_two
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat₃ : (G₃.trees 0).region.tree.atPath [0, 0] =
      some (levelOne [34, 37, 40, 43, 46, 49, 52, 55, 58, 61]) := by
    rw [hG₃def]
    rw [ThreeIterState.stepFocus_region_tree G₂ 2 []
      (sigmaGenData T.σ G₂ 2 (e3TripleDatum 2)) Tp₂
      (e3TripleNode 2) Xi₂ Xj₂ hG₂ hT₂ 0]
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_region_tree G₁ 1 []
      (sigmaGenData T.σ G₁ 1 (e3TripleDatum 1)) Tp₁
      (e3TripleNode 1) Xi₁ Xj₁ hG₁ hT₁ 0]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_region_tree (bfsTripleInitial fund hfund) 0 []
      (sigmaGenData T.σ (bfsTripleInitial fund hfund) 0 (e3TripleDatum 0)) Tp₀
      (e3TripleNode 0) Xi₀ Xj₀ hG₀ hT₀ 0]
    exact e3Tree_zero_atPath_pair
  have hent0 : ((bfsTripleInitial fund hfund).trees 0).play.entries = [(3, 2)] := rfl
  have hlab0 : ((bfsTripleInitial fund hfund).trees 0).region.labelAt [] = 3 := by
    rw [Region.labelAt_of_atPath (WTree.atPath_nil _)]
    exact label_levelThree _
  have hFlab0 : (sigmaGenData T.σ (bfsTripleInitial fund hfund) 0
      (e3TripleDatum 0)).label = 2 := by
    rw [sigmaGenData_label]
    rfl
  have hentries₃ : (G₃.trees 0).play.entries = [(3, 1), (2, 2)] := by
    rw [hG₃def]
    rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    rw [hG₁def]
    rw [ThreeIterState.stepFocus_play_entries_of_eq]
    show ledgerStep ((bfsTripleInitial fund hfund).trees 0).play.entries
        (((bfsTripleInitial fund hfund).trees 0).region.labelAt [])
        (((bfsTripleInitial fund hfund).trees 0).build.quota [] - 1)
        (e3TripleNode 0).children.length
        ((sigmaGenData T.σ (bfsTripleInitial fund hfund) 0
          (e3TripleDatum 0)).label : Ordinal) = [(3, 1), (2, 2)]
    rw [hent0, hlab0, bfsTripleInitial_trees_quota hfund 0, hchild0, hFlab0]
    simp [ledgerStep]
  have hunf₃ : ¬ G₃.Complete := by
    intro hcomp
    have hunf : (G₃.trees 0).play.Unfinished :=
      ⟨(2, 2), by rw [hentries₃]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  -- Post-round-1 setup facts for round 2 (the `[1]` steps): every
  -- tree's build is its initial build with one `[0]` create, so
  -- created is `{[], [0]}`, the next slot at `[]` is `1`, quota `1`
  -- remains at `[]`, and `[1]` is BFS-designated; the table, the
  -- ambient tree and the fundamental sequence are untouched by the
  -- three focus steps.
  have hchild1 : (e3TripleNode (1 : Fin 3)).children.length = 3 := by
    simpa using e3TripleNode_children_length (1 : Fin 3)
  have hchild2 : (e3TripleNode (2 : Fin 3)).children.length = 4 := by
    simpa using e3TripleNode_children_length (2 : Fin 3)
  have hbuild₃₁ : (G₃.trees 1).build =
      ((bfsTripleInitial fund hfund).trees 1).build.create [] [0] 3 := by
    rw [hG₃def]
    rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    rw [hG₂def]
    rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build, hb1,
      bfsTripleInitial_trees_nextSlot hfund 1, List.nil_append, hchild1]
  have hbuild₃₂ : (G₃.trees 2).build =
      ((bfsTripleInitial fund hfund).trees 2).build.create [] [0] 4 := by
    rw [hG₃def]
    rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build, hb2, hG₁def]
    rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    rw [bfsTripleInitial_trees_nextSlot hfund 2, List.nil_append, hchild2]
  have htabG₃ : ∀ t : Fin 3,
      (G₃.trees t).tab = ((bfsTripleInitial fund hfund).trees t).tab := by
    intro t
    rw [hG₃def, ThreeIterState.stepFocus_tab_all, hG₂def,
      ThreeIterState.stepFocus_tab_all, hG₁def, ThreeIterState.stepFocus_tab_all]
  have htreeG₃ : ∀ t : Fin 3,
      (G₃.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₃def, ThreeIterState.stepFocus_region_tree, hG₂def,
      ThreeIterState.stepFocus_region_tree, hG₁def,
      ThreeIterState.stepFocus_region_tree]
  have hfG₃ : ∀ t : Fin 3,
      (G₃.trees t).fund = ((bfsTripleInitial fund hfund).trees t).fund := by
    intro t
    rw [hG₃def, ThreeIterState.stepFocus_fund, hG₂def,
      ThreeIterState.stepFocus_fund, hG₁def, ThreeIterState.stepFocus_fund]
  have hpost₃ : ∀ t : Fin 3,
      (G₃.trees t).build =
        ((bfsTripleInitial fund hfund).trees t).build.create [] [0] (t.val + 2) ∧
      (G₃.trees t).build.created = {[], [0]} ∧
      (G₃.trees t).build.nextSlot [] = 1 ∧
      (G₃.trees t).build.quota [] = 1 ∧
      (G₃.trees t).tab [1] = some (e3TripleDatumOne t) ∧
      (G₃.trees t).region.tree.atPath [1] = some (e3TripleNodeOne t) ∧
      (G₃.trees t).fund = fund ∧
      (G₃.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    have hbuild : (G₃.trees t).build =
        ((bfsTripleInitial fund hfund).trees t).build.create [] [0] (t.val + 2) := by
      rcases fin_three_eq t with rfl | rfl | rfl
      · exact hbuild₃
      · exact hbuild₃₁
      · exact hbuild₃₂
    have hchild : ((bfsTripleInitial fund hfund).trees t).build.ChildrenInitial := by
      intro p k hmem j _
      rw [bfsTripleInitial_trees_created hfund t, Finset.mem_singleton] at hmem
      have hlen := congrArg List.length hmem
      simp at hlen
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hbuild
    · rw [hbuild]
      ext x
      simp only [BuildState.create_mem_created,
        bfsTripleInitial_trees_created hfund t, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl rfl
    · rw [hbuild]
      have h := BuildState.nextSlot_create_parent
        ((bfsTripleInitial fund hfund).trees t).build (p := []) (qq := t.val + 2)
        hchild
      rw [bfsTripleInitial_trees_nextSlot hfund t] at h
      exact h
    · rw [hbuild]
      have h := BuildState.create_quota_parent
        (B := ((bfsTripleInitial fund hfund).trees t).build) (p := []) (q := [0])
        (qq := t.val + 2) (by simp)
      rw [bfsTripleInitial_trees_quota hfund t] at h
      rw [h]
    · rw [htabG₃ t]
      exact bfsTripleInitial_trees_tab_one hfund t
    · rw [htreeG₃ t]
      exact bfsTripleInitial_trees_atPath_one hfund t
    · rw [hfG₃ t]
      exact bfsTripleInitial_trees_fund hfund t
    · exact htreeG₃ t
  exact ⟨T, G₃,
    ⟨0, 1, 2, T, T, G₁, G₂, by decide, by decide, by decide,
      Or.inl ⟨rfl, hstep₀⟩, ⟨rfl, hstep₁⟩, ⟨rfl, hstep₂⟩⟩,
    hb₃, hdes₃, hat₃, hunf₃, hentries₃, hpost₃⟩

end E3FirstRound

section E3ZeroZeroApi

/-! ### E3 `[0, 0]` datum / node API

The third designated node / datum of the E3 triple (group `0`, first
leaf list), placed after `E3FirstRound`: the round-2 extension
(post-round-2 setup facts for round 3) needs this API, and the
`[0, 0]` focus-step lemma itself stays in `E3ThirdRound` below.

The node is `levelOne` of the first leaf list of group `0`, whose
leaf count is `10, 8, 9` on trees `0, 1, 2` (no closed form in `t`:
the round-3 step lemma states `commonMax` as `children.length - 1`,
and the round-3 proof instantiates the concrete lengths `8, 9, 10`
by kernel computation). -/

/-- The first leaf list of group `0` exists on every tree of the family. -/
theorem e3Groups_zero_zero_mem (k : ℕ) (hk : k < 3) :
    (0 : ℕ) < ((e3Groups k)[0]'(e3Groups_zero_mem k hk)).length := by
  have h := e3Groups_zero_length k hk
  omega

/-- The third designated node of tree `t` of the E3 triple: the
level-one node at position `[0, 0]` (group `0`, first leaf list). -/
abbrev e3TripleNodeZeroZero (t : Fin 3) : WTree.{0} :=
  levelOne (((e3Groups t.val)[0]'(e3Groups_zero_mem t.val t.isLt))[0]'
    (e3Groups_zero_zero_mem t.val t.isLt))

/-- The E3 table datum at the third designated node of tree `t`:
label `1`, bound `0`. -/
abbrev e3TripleDatumZeroZero (t : Fin 3) : FocusData :=
  schedDatum (e3TripleNodeZeroZero t) 1 ⟨by decide, by decide⟩ 0

/-- The combined table at a tree's third designated position
`[t, 0, 0]` is that tree's E3 datum there (bound `0`). -/
theorem e3TripleTab_zero_zero (t : Fin 3) :
    e3TripleTab [t.val, 0, 0] = some (e3TripleDatumZeroZero t) := by
  show e3Tab t.val [0, 0] = some (e3TripleDatumZeroZero t)
  rw [e3Tab_pair t.val
    (List.getElem?_eq_getElem (e3Groups_zero_mem t.val t.isLt))
    (List.getElem?_eq_getElem (e3Groups_zero_zero_mem t.val t.isLt))]

/-- At the third designated position, the table generates the tree's
own E3 datum there. -/
theorem SigmaGenTable.genData_e3TripleTab_zero_zero {T : SigmaGenTable}
    (hT : T.tab = e3TripleTab) {G : ThreeIterState} (t : Fin 3) :
    T.genData G t [t.val, 0, 0] =
      some (sigmaGenData T.σ G t (e3TripleDatumZeroZero t)) := by
  apply SigmaGenTable.genData_of_tab
  rw [hT]
  exact e3TripleTab_zero_zero t

/-- The third designated node of tree `0` has `10` children (the
first leaf list of group `0` holds ten leaf values). -/
theorem e3TripleNodeZeroZero_children_length_zero :
    (e3TripleNodeZeroZero 0).children.length = 10 := by decide

/-- The third designated node of tree `1` has `8` children. -/
theorem e3TripleNodeZeroZero_children_length_one :
    (e3TripleNodeZeroZero 1).children.length = 8 := by decide

/-- The third designated node of tree `2` has `9` children. -/
theorem e3TripleNodeZeroZero_children_length_two :
    (e3TripleNodeZeroZero 2).children.length = 9 := by decide

/-- The third designated node of tree `t` is a level-one node
(label `1`). -/
theorem e3TripleNodeZeroZero_label (t : Fin 3) :
    (e3TripleNodeZeroZero t).label = 1 := label_levelOne _

/-- The level-one node at `[0, 0]` is the first leaf list of group `0`. -/
theorem e3Tree_atPath_zero_zero (k : ℕ) (hk : k < 3) :
    (e3Tree k).atPath [0, 0] = some (e3TripleNodeZeroZero ⟨k, hk⟩) := by
  exact e3Tree_atPath_pair k (e3Groups_zero_mem k hk)
    (e3Groups_zero_zero_mem k hk)

/-- The table datum at `[0, 0]` of any tree of the E3 initial state
is that tree's E3 datum there. -/
theorem bfsTripleInitial_trees_tab_zero_zero {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).tab [0, 0] =
      some (e3TripleDatumZeroZero t) := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact e3Tab_pair 0
      (List.getElem?_eq_getElem (e3Groups_zero_mem 0 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_zero_zero_mem 0 (by decide)))
  · exact e3Tab_pair 1
      (List.getElem?_eq_getElem (e3Groups_zero_mem 1 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_zero_zero_mem 1 (by decide)))
  · exact e3Tab_pair 2
      (List.getElem?_eq_getElem (e3Groups_zero_mem 2 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_zero_zero_mem 2 (by decide)))

/-- Every tree of the E3 initial state sits on its `[0, 0]` node. -/
theorem bfsTripleInitial_trees_atPath_zero_zero {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).region.tree.atPath [0, 0] =
      some (e3TripleNodeZeroZero t) := by
  rcases fin_three_eq t with rfl | rfl | rfl <;>
    exact e3Tree_atPath_zero_zero _ (by decide)

end E3ZeroZeroApi

section E3ZeroOneApi

/-! ### E3 `[0, 1]` datum / node API

The fourth designated node / datum of the E3 triple (group `0`,
second leaf list), placed after `E3ZeroZeroApi`: the round-3
extension (post-round-3 setup facts for round 4) needs this API, and
the `[0, 1]` focus-step lemma itself stays in `E3FourthRound` below.

The node is `levelOne` of the second leaf list of group `0`, whose
leaf count is `11, 12, 13` on trees `0, 1, 2` (no closed form in `t`:
the round-4 step lemma states `commonMax` as `children.length - 1`,
and the round-4 proof instantiates the concrete lengths `11, 12, 13`
by kernel computation). -/

/-- The second leaf list of group `0` exists on every tree of the family. -/
theorem e3Groups_zero_one_mem (k : ℕ) (hk : k < 3) :
    (1 : ℕ) < ((e3Groups k)[0]'(e3Groups_zero_mem k hk)).length := by
  have h := e3Groups_zero_length k hk
  omega

/-- The fourth designated node of tree `t` of the E3 triple: the
level-one node at position `[0, 1]` (group `0`, second leaf list). -/
abbrev e3TripleNodeZeroOne (t : Fin 3) : WTree.{0} :=
  levelOne (((e3Groups t.val)[0]'(e3Groups_zero_mem t.val t.isLt))[1]'
    (e3Groups_zero_one_mem t.val t.isLt))

/-- The E3 table datum at the fourth designated node of tree `t`:
label `1`, bound `0`. -/
abbrev e3TripleDatumZeroOne (t : Fin 3) : FocusData :=
  schedDatum (e3TripleNodeZeroOne t) 1 ⟨by decide, by decide⟩ 0

/-- The combined table at a tree's fourth designated position
`[t, 0, 1]` is that tree's E3 datum there (bound `0`). -/
theorem e3TripleTab_zero_one (t : Fin 3) :
    e3TripleTab [t.val, 0, 1] = some (e3TripleDatumZeroOne t) := by
  show e3Tab t.val [0, 1] = some (e3TripleDatumZeroOne t)
  rw [e3Tab_pair t.val
    (List.getElem?_eq_getElem (e3Groups_zero_mem t.val t.isLt))
    (List.getElem?_eq_getElem (e3Groups_zero_one_mem t.val t.isLt))]

/-- At the fourth designated position, the table generates the tree's
own E3 datum there. -/
theorem SigmaGenTable.genData_e3TripleTab_zero_one {T : SigmaGenTable}
    (hT : T.tab = e3TripleTab) {G : ThreeIterState} (t : Fin 3) :
    T.genData G t [t.val, 0, 1] =
      some (sigmaGenData T.σ G t (e3TripleDatumZeroOne t)) := by
  apply SigmaGenTable.genData_of_tab
  rw [hT]
  exact e3TripleTab_zero_one t

/-- The fourth designated node of tree `0` has `11` children (the
second leaf list of group `0` holds eleven leaf values). -/
theorem e3TripleNodeZeroOne_children_length_zero :
    (e3TripleNodeZeroOne 0).children.length = 11 := by decide

/-- The fourth designated node of tree `1` has `12` children. -/
theorem e3TripleNodeZeroOne_children_length_one :
    (e3TripleNodeZeroOne 1).children.length = 12 := by decide

/-- The fourth designated node of tree `2` has `13` children. -/
theorem e3TripleNodeZeroOne_children_length_two :
    (e3TripleNodeZeroOne 2).children.length = 13 := by decide

/-- The fourth designated node of tree `t` is a level-one node
(label `1`). -/
theorem e3TripleNodeZeroOne_label (t : Fin 3) :
    (e3TripleNodeZeroOne t).label = 1 := label_levelOne _

/-- The level-one node at `[0, 1]` is the second leaf list of group `0`. -/
theorem e3Tree_atPath_zero_one (k : ℕ) (hk : k < 3) :
    (e3Tree k).atPath [0, 1] = some (e3TripleNodeZeroOne ⟨k, hk⟩) := by
  exact e3Tree_atPath_pair k (e3Groups_zero_mem k hk)
    (e3Groups_zero_one_mem k hk)

/-- The table datum at `[0, 1]` of any tree of the E3 initial state
is that tree's E3 datum there. -/
theorem bfsTripleInitial_trees_tab_zero_one {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).tab [0, 1] =
      some (e3TripleDatumZeroOne t) := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact e3Tab_pair 0
      (List.getElem?_eq_getElem (e3Groups_zero_mem 0 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_zero_one_mem 0 (by decide)))
  · exact e3Tab_pair 1
      (List.getElem?_eq_getElem (e3Groups_zero_mem 1 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_zero_one_mem 1 (by decide)))
  · exact e3Tab_pair 2
      (List.getElem?_eq_getElem (e3Groups_zero_mem 2 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_zero_one_mem 2 (by decide)))

/-- Every tree of the E3 initial state sits on its `[0, 1]` node. -/
theorem bfsTripleInitial_trees_atPath_zero_one {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).region.tree.atPath [0, 1] =
      some (e3TripleNodeZeroOne t) := by
  rcases fin_three_eq t with rfl | rfl | rfl <;>
    exact e3Tree_atPath_zero_one _ (by decide)

end E3ZeroOneApi

section E3OneZeroApi

/-! ### E3 `[1, 0]` datum / node API

The fifth designated node / datum of the E3 triple (group `1`,
first leaf list), placed after `E3ZeroOneApi`: the round-5 setup
(the `bfsBalancedRound_four` extension) needs this API, and the
`[1, 0]` focus-step lemma itself stays in `E3FifthRound` below.

The node is `levelOne` of the first leaf list of group `1`, whose
leaf count is `15, 17, 22` on trees `0, 1, 2` (no closed form in `t`:
the round-5 step lemma states `commonMax` as `children.length - 1`,
and the round-5 proof instantiates the concrete lengths `15, 17, 22`
by kernel computation). Group `1` has `7 - k` leaf lists
(`e3Groups_one_length`), so the first leaf list exists on every tree. -/

/-- The first leaf list of group `1` exists on every tree of the family. -/
theorem e3Groups_one_zero_mem (k : ℕ) (hk : k < 3) :
    (0 : ℕ) < ((e3Groups k)[1]'(e3Groups_one_mem k hk)).length := by
  have h := e3Groups_one_length k hk
  omega

/-- The fifth designated node of tree `t` of the E3 triple: the
level-one node at position `[1, 0]` (group `1`, first leaf list). -/
abbrev e3TripleNodeOneZero (t : Fin 3) : WTree.{0} :=
  levelOne (((e3Groups t.val)[1]'(e3Groups_one_mem t.val t.isLt))[0]'
    (e3Groups_one_zero_mem t.val t.isLt))

/-- The E3 table datum at the fifth designated node of tree `t`:
label `1`, bound `0`. -/
abbrev e3TripleDatumOneZero (t : Fin 3) : FocusData :=
  schedDatum (e3TripleNodeOneZero t) 1 ⟨by decide, by decide⟩ 0

/-- The combined table at a tree's fifth designated position
`[t, 1, 0]` is that tree's E3 datum there (bound `0`). -/
theorem e3TripleTab_one_zero (t : Fin 3) :
    e3TripleTab [t.val, 1, 0] = some (e3TripleDatumOneZero t) := by
  show e3Tab t.val [1, 0] = some (e3TripleDatumOneZero t)
  rw [e3Tab_pair t.val
    (List.getElem?_eq_getElem (e3Groups_one_mem t.val t.isLt))
    (List.getElem?_eq_getElem (e3Groups_one_zero_mem t.val t.isLt))]

/-- At the fifth designated position, the table generates the tree's
own E3 datum there. -/
theorem SigmaGenTable.genData_e3TripleTab_one_zero {T : SigmaGenTable}
    (hT : T.tab = e3TripleTab) {G : ThreeIterState} (t : Fin 3) :
    T.genData G t [t.val, 1, 0] =
      some (sigmaGenData T.σ G t (e3TripleDatumOneZero t)) := by
  apply SigmaGenTable.genData_of_tab
  rw [hT]
  exact e3TripleTab_one_zero t

/-- The fifth designated node of tree `0` has `15` children (the
first leaf list of group `1` holds fifteen leaf values). -/
theorem e3TripleNodeOneZero_children_length_zero :
    (e3TripleNodeOneZero 0).children.length = 15 := by decide

/-- The fifth designated node of tree `1` has `17` children. -/
theorem e3TripleNodeOneZero_children_length_one :
    (e3TripleNodeOneZero 1).children.length = 17 := by decide

/-- The fifth designated node of tree `2` has `22` children. -/
theorem e3TripleNodeOneZero_children_length_two :
    (e3TripleNodeOneZero 2).children.length = 22 := by decide

/-- The fifth designated node of tree `t` is a level-one node
(label `1`). -/
theorem e3TripleNodeOneZero_label (t : Fin 3) :
    (e3TripleNodeOneZero t).label = 1 := label_levelOne _

/-- The level-one node at `[1, 0]` is the first leaf list of group `1`. -/
theorem e3Tree_atPath_one_zero (k : ℕ) (hk : k < 3) :
    (e3Tree k).atPath [1, 0] = some (e3TripleNodeOneZero ⟨k, hk⟩) := by
  exact e3Tree_atPath_pair k (e3Groups_one_mem k hk)
    (e3Groups_one_zero_mem k hk)

/-- The table datum at `[1, 0]` of any tree of the E3 initial state
is that tree's E3 datum there. -/
theorem bfsTripleInitial_trees_tab_one_zero {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).tab [1, 0] =
      some (e3TripleDatumOneZero t) := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact e3Tab_pair 0
      (List.getElem?_eq_getElem (e3Groups_one_mem 0 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_one_zero_mem 0 (by decide)))
  · exact e3Tab_pair 1
      (List.getElem?_eq_getElem (e3Groups_one_mem 1 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_one_zero_mem 1 (by decide)))
  · exact e3Tab_pair 2
      (List.getElem?_eq_getElem (e3Groups_one_mem 2 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_one_zero_mem 2 (by decide)))

/-- Every tree of the E3 initial state sits on its `[1, 0]` node. -/
theorem bfsTripleInitial_trees_atPath_one_zero {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).region.tree.atPath [1, 0] =
      some (e3TripleNodeOneZero t) := by
  rcases fin_three_eq t with rfl | rfl | rfl <;>
    exact e3Tree_atPath_one_zero _ (by decide)

end E3OneZeroApi

section E3ZeroTwoApi

/-! ### E3 `[0, 2]` datum / node API

The sixth designated node / datum of the E3 triple (group `0`,
third leaf list), placed after `E3OneZeroApi`: the round-5 setup
(the `bfsBalancedRound_four` extension) needs this API, and the
`[0, 2]` focus-step lemma itself stays in `E3FifthRound` below.

The node is `levelOne` of the third leaf list of group `0`, whose
leaf count is `16` on tree `1` and `14` on tree `2` (no closed form
in `t`). Group `0` has `k + 2` leaf lists (`e3Groups_zero_length`),
so the third leaf list exists only for `k ≥ 1` — tree `0` has no
`[0, 2]` node, and every lemma here carries the hypothesis
`ht : 1 ≤ t.val`. (That is exactly why round 5 splits: tree `0`
designates `[1, 0]` while trees `1` and `2` designate `[0, 2]`.) -/

/-- The third leaf list of group `0` exists when `1 ≤ k`. -/
theorem e3Groups_zero_two_mem (k : ℕ) (hk : k < 3) (hk1 : 1 ≤ k) :
    (2 : ℕ) < ((e3Groups k)[0]'(e3Groups_zero_mem k hk)).length := by
  have h := e3Groups_zero_length k hk
  omega

/-- The sixth designated node of tree `t` of the E3 triple (for
`1 ≤ t.val`): the level-one node at position `[0, 2]` (group `0`,
third leaf list). -/
abbrev e3TripleNodeZeroTwo (t : Fin 3) (ht : 1 ≤ t.val) : WTree.{0} :=
  levelOne (((e3Groups t.val)[0]'(e3Groups_zero_mem t.val t.isLt))[2]'
    (e3Groups_zero_two_mem t.val t.isLt ht))

/-- The E3 table datum at the sixth designated node of tree `t`:
label `1`, bound `0`. -/
abbrev e3TripleDatumZeroTwo (t : Fin 3) (ht : 1 ≤ t.val) : FocusData :=
  schedDatum (e3TripleNodeZeroTwo t ht) 1 ⟨by decide, by decide⟩ 0

/-- The combined table at a tree's sixth designated position
`[t, 0, 2]` is that tree's E3 datum there (bound `0`). -/
theorem e3TripleTab_zero_two (t : Fin 3) (ht : 1 ≤ t.val) :
    e3TripleTab [t.val, 0, 2] = some (e3TripleDatumZeroTwo t ht) := by
  show e3Tab t.val [0, 2] = some (e3TripleDatumZeroTwo t ht)
  rw [e3Tab_pair t.val
    (List.getElem?_eq_getElem (e3Groups_zero_mem t.val t.isLt))
    (List.getElem?_eq_getElem (e3Groups_zero_two_mem t.val t.isLt ht))]

/-- At the sixth designated position, the table generates the tree's
own E3 datum there. -/
theorem SigmaGenTable.genData_e3TripleTab_zero_two {T : SigmaGenTable}
    (hT : T.tab = e3TripleTab) {G : ThreeIterState} (t : Fin 3)
    (ht : 1 ≤ t.val) :
    T.genData G t [t.val, 0, 2] =
      some (sigmaGenData T.σ G t (e3TripleDatumZeroTwo t ht)) := by
  apply SigmaGenTable.genData_of_tab
  rw [hT]
  exact e3TripleTab_zero_two t ht

/-- The sixth designated node of tree `1` has `16` children (the
third leaf list of group `0` holds sixteen leaf values). -/
theorem e3TripleNodeZeroTwo_children_length_one :
    (e3TripleNodeZeroTwo 1 (by decide)).children.length = 16 := by decide

/-- The sixth designated node of tree `2` has `14` children. -/
theorem e3TripleNodeZeroTwo_children_length_two :
    (e3TripleNodeZeroTwo 2 (by decide)).children.length = 14 := by decide

/-- The sixth designated node of tree `t` is a level-one node
(label `1`). -/
theorem e3TripleNodeZeroTwo_label (t : Fin 3) (ht : 1 ≤ t.val) :
    (e3TripleNodeZeroTwo t ht).label = 1 := label_levelOne _

/-- The level-one node at `[0, 2]` is the third leaf list of group `0`. -/
theorem e3Tree_atPath_zero_two (k : ℕ) (hk : k < 3) (hk1 : 1 ≤ k) :
    (e3Tree k).atPath [0, 2] =
      some (e3TripleNodeZeroTwo ⟨k, hk⟩ hk1) := by
  exact e3Tree_atPath_pair k (e3Groups_zero_mem k hk)
    (e3Groups_zero_two_mem k hk hk1)

/-- The table datum at `[0, 2]` of tree `t` of the E3 initial state
is that tree's E3 datum there (for `1 ≤ t.val`). -/
theorem bfsTripleInitial_trees_tab_zero_two {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) (ht : 1 ≤ t.val) :
    ((bfsTripleInitial fund hfund).trees t).tab [0, 2] =
      some (e3TripleDatumZeroTwo t ht) := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact absurd ht (by decide)
  · exact e3Tab_pair 1
      (List.getElem?_eq_getElem (e3Groups_zero_mem 1 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_zero_two_mem 1 (by decide) (by decide)))
  · exact e3Tab_pair 2
      (List.getElem?_eq_getElem (e3Groups_zero_mem 2 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_zero_two_mem 2 (by decide) (by decide)))

/-- Every tree of the E3 initial state with `1 ≤ t.val` sits on its
`[0, 2]` node. -/
theorem bfsTripleInitial_trees_atPath_zero_two {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) (ht : 1 ≤ t.val) :
    ((bfsTripleInitial fund hfund).trees t).region.tree.atPath [0, 2] =
      some (e3TripleNodeZeroTwo t ht) := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact absurd ht (by decide)
  · exact e3Tree_atPath_zero_two _ (by decide) (by decide)
  · exact e3Tree_atPath_zero_two _ (by decide) (by decide)

end E3ZeroTwoApi

section E3OneOneApi

/-! ### E3 `[1, 1]` datum / node API

The seventh designated node / datum of the E3 triple (group `1`,
second leaf list), placed after `E3ZeroTwoApi`: the round-6 setup
needs this API, and the `[1, 1]` focus-step lemma itself stays in
`E3SixthRound` below.

The node is `levelOne` of the second leaf list of group `1`, whose
leaf count is `19, 21, 23` on trees `0, 1, 2` (no closed form in `t`:
the round-6 step lemma states `commonMax` as `children.length - 1`,
and the round-6 proof instantiates the concrete lengths `19, 21, 23`
by kernel computation). Group `1` has `7 - k` leaf lists
(`e3Groups_one_length`), so the second leaf list exists on every tree. -/

/-- The second leaf list of group `1` exists on every tree of the family. -/
theorem e3Groups_one_one_mem (k : ℕ) (hk : k < 3) :
    (1 : ℕ) < ((e3Groups k)[1]'(e3Groups_one_mem k hk)).length := by
  have h := e3Groups_one_length k hk
  omega

/-- The seventh designated node of tree `t` of the E3 triple: the
level-one node at position `[1, 1]` (group `1`, second leaf list). -/
abbrev e3TripleNodeOneOne (t : Fin 3) : WTree.{0} :=
  levelOne (((e3Groups t.val)[1]'(e3Groups_one_mem t.val t.isLt))[1]'
    (e3Groups_one_one_mem t.val t.isLt))

/-- The E3 table datum at the seventh designated node of tree `t`:
label `1`, bound `0`. -/
abbrev e3TripleDatumOneOne (t : Fin 3) : FocusData :=
  schedDatum (e3TripleNodeOneOne t) 1 ⟨by decide, by decide⟩ 0

/-- The combined table at a tree's seventh designated position
`[t, 1, 1]` is that tree's E3 datum there (bound `0`). -/
theorem e3TripleTab_one_one (t : Fin 3) :
    e3TripleTab [t.val, 1, 1] = some (e3TripleDatumOneOne t) := by
  show e3Tab t.val [1, 1] = some (e3TripleDatumOneOne t)
  rw [e3Tab_pair t.val
    (List.getElem?_eq_getElem (e3Groups_one_mem t.val t.isLt))
    (List.getElem?_eq_getElem (e3Groups_one_one_mem t.val t.isLt))]

/-- At the seventh designated position, the table generates the tree's
own E3 datum there. -/
theorem SigmaGenTable.genData_e3TripleTab_one_one {T : SigmaGenTable}
    (hT : T.tab = e3TripleTab) {G : ThreeIterState} (t : Fin 3) :
    T.genData G t [t.val, 1, 1] =
      some (sigmaGenData T.σ G t (e3TripleDatumOneOne t)) := by
  apply SigmaGenTable.genData_of_tab
  rw [hT]
  exact e3TripleTab_one_one t

/-- The seventh designated node of tree `0` has `19` children (the
second leaf list of group `1` holds nineteen leaf values). -/
theorem e3TripleNodeOneOne_children_length_zero :
    (e3TripleNodeOneOne 0).children.length = 19 := by decide

/-- The seventh designated node of tree `1` has `21` children. -/
theorem e3TripleNodeOneOne_children_length_one :
    (e3TripleNodeOneOne 1).children.length = 21 := by decide

/-- The seventh designated node of tree `2` has `23` children. -/
theorem e3TripleNodeOneOne_children_length_two :
    (e3TripleNodeOneOne 2).children.length = 23 := by decide

/-- The seventh designated node of tree `t` is a level-one node
(label `1`). -/
theorem e3TripleNodeOneOne_label (t : Fin 3) :
    (e3TripleNodeOneOne t).label = 1 := label_levelOne _

/-- The level-one node at `[1, 1]` is the second leaf list of group `1`. -/
theorem e3Tree_atPath_one_one (k : ℕ) (hk : k < 3) :
    (e3Tree k).atPath [1, 1] = some (e3TripleNodeOneOne ⟨k, hk⟩) := by
  exact e3Tree_atPath_pair k (e3Groups_one_mem k hk)
    (e3Groups_one_one_mem k hk)

/-- The table datum at `[1, 1]` of any tree of the E3 initial state
is that tree's E3 datum there. -/
theorem bfsTripleInitial_trees_tab_one_one {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).tab [1, 1] =
      some (e3TripleDatumOneOne t) := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact e3Tab_pair 0
      (List.getElem?_eq_getElem (e3Groups_one_mem 0 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_one_one_mem 0 (by decide)))
  · exact e3Tab_pair 1
      (List.getElem?_eq_getElem (e3Groups_one_mem 1 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_one_one_mem 1 (by decide)))
  · exact e3Tab_pair 2
      (List.getElem?_eq_getElem (e3Groups_one_mem 2 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_one_one_mem 2 (by decide)))

/-- Every tree of the E3 initial state sits on its `[1, 1]` node. -/
theorem bfsTripleInitial_trees_atPath_one_one {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).region.tree.atPath [1, 1] =
      some (e3TripleNodeOneOne t) := by
  rcases fin_three_eq t with rfl | rfl | rfl <;>
    exact e3Tree_atPath_one_one _ (by decide)

end E3OneOneApi

section E3ZeroThreeApi

/-! ### E3 `[0, 3]` datum / node API

The eighth designated node / datum of the E3 triple (group `0`,
fourth leaf list), placed after `E3OneOneApi`: the round-6 setup
needs this API, and the `[0, 3]` focus-step lemma itself stays in
`E3SixthRound` below.

The node is `levelOne` of the fourth leaf list of group `0`, whose
leaf count is `18` on tree `2` (no closed form in `t`). Group `0` has
`k + 2` leaf lists (`e3Groups_zero_length`), so the fourth leaf list
exists only for `k ≥ 2` — only tree `2` has a `[0, 3]` node, and every
lemma here carries the hypothesis `ht : 2 ≤ t.val`. (That is exactly
why round 6 splits the way it does: tree `0` designates `[1, 1]`,
tree `1` designates `[1, 0]`, tree `2` designates `[0, 3]`.) -/

/-- The fourth leaf list of group `0` exists when `2 ≤ k`. -/
theorem e3Groups_zero_three_mem (k : ℕ) (hk : k < 3) (hk2 : 2 ≤ k) :
    (3 : ℕ) < ((e3Groups k)[0]'(e3Groups_zero_mem k hk)).length := by
  have h := e3Groups_zero_length k hk
  omega

/-- The eighth designated node of tree `t` of the E3 triple (for
`2 ≤ t.val`): the level-one node at position `[0, 3]` (group `0`,
fourth leaf list). -/
abbrev e3TripleNodeZeroThree (t : Fin 3) (ht : 2 ≤ t.val) : WTree.{0} :=
  levelOne (((e3Groups t.val)[0]'(e3Groups_zero_mem t.val t.isLt))[3]'
    (e3Groups_zero_three_mem t.val t.isLt ht))

/-- The E3 table datum at the eighth designated node of tree `t`:
label `1`, bound `0`. -/
abbrev e3TripleDatumZeroThree (t : Fin 3) (ht : 2 ≤ t.val) : FocusData :=
  schedDatum (e3TripleNodeZeroThree t ht) 1 ⟨by decide, by decide⟩ 0

/-- The combined table at a tree's eighth designated position
`[t, 0, 3]` is that tree's E3 datum there (bound `0`). -/
theorem e3TripleTab_zero_three (t : Fin 3) (ht : 2 ≤ t.val) :
    e3TripleTab [t.val, 0, 3] = some (e3TripleDatumZeroThree t ht) := by
  show e3Tab t.val [0, 3] = some (e3TripleDatumZeroThree t ht)
  rw [e3Tab_pair t.val
    (List.getElem?_eq_getElem (e3Groups_zero_mem t.val t.isLt))
    (List.getElem?_eq_getElem (e3Groups_zero_three_mem t.val t.isLt ht))]

/-- At the eighth designated position, the table generates the tree's
own E3 datum there. -/
theorem SigmaGenTable.genData_e3TripleTab_zero_three {T : SigmaGenTable}
    (hT : T.tab = e3TripleTab) {G : ThreeIterState} (t : Fin 3)
    (ht : 2 ≤ t.val) :
    T.genData G t [t.val, 0, 3] =
      some (sigmaGenData T.σ G t (e3TripleDatumZeroThree t ht)) := by
  apply SigmaGenTable.genData_of_tab
  rw [hT]
  exact e3TripleTab_zero_three t ht

/-- The eighth designated node of tree `2` has `18` children (the
fourth leaf list of group `0` holds eighteen leaf values). -/
theorem e3TripleNodeZeroThree_children_length_two :
    (e3TripleNodeZeroThree 2 (by decide)).children.length = 18 := by decide

/-- The eighth designated node of tree `t` is a level-one node
(label `1`). -/
theorem e3TripleNodeZeroThree_label (t : Fin 3) (ht : 2 ≤ t.val) :
    (e3TripleNodeZeroThree t ht).label = 1 := label_levelOne _

/-- The level-one node at `[0, 3]` is the fourth leaf list of group `0`. -/
theorem e3Tree_atPath_zero_three (k : ℕ) (hk : k < 3) (hk2 : 2 ≤ k) :
    (e3Tree k).atPath [0, 3] =
      some (e3TripleNodeZeroThree ⟨k, hk⟩ hk2) := by
  exact e3Tree_atPath_pair k (e3Groups_zero_mem k hk)
    (e3Groups_zero_three_mem k hk hk2)

/-- The table datum at `[0, 3]` of tree `t` of the E3 initial state
is that tree's E3 datum there (for `2 ≤ t.val`). -/
theorem bfsTripleInitial_trees_tab_zero_three {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) (ht : 2 ≤ t.val) :
    ((bfsTripleInitial fund hfund).trees t).tab [0, 3] =
      some (e3TripleDatumZeroThree t ht) := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)
  · exact e3Tab_pair 2
      (List.getElem?_eq_getElem (e3Groups_zero_mem 2 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_zero_three_mem 2 (by decide) (by decide)))

/-- Every tree of the E3 initial state with `2 ≤ t.val` sits on its
`[0, 3]` node. -/
theorem bfsTripleInitial_trees_atPath_zero_three {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) (ht : 2 ≤ t.val) :
    ((bfsTripleInitial fund hfund).trees t).region.tree.atPath [0, 3] =
      some (e3TripleNodeZeroThree t ht) := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)
  · exact e3Tree_atPath_zero_three _ (by decide) (by decide)

end E3ZeroThreeApi

section E3OneTwoApi

/-! ### E3 `[1, 2]` datum / node API

The ninth designated node / datum of the E3 triple (group `1`,
third leaf list), placed after `E3ZeroThreeApi`: the round-7 setup
needs this API, and the `[1, 2]` focus-step lemma itself stays in
`E3SeventhRound` below.

The node is `levelOne` of the third leaf list of group `1`, whose
leaf count is `20, 25, 27` on trees `0, 1, 2` (no closed form in `t`:
the round-7 step lemma states `commonMax` as `children.length - 1`,
and the round-7 proof instantiates the concrete lengths `20, 25, 27`
by kernel computation). Group `1` has `7 - k` leaf lists
(`e3Groups_one_length`), so the third leaf list exists on every tree. -/

/-- The third leaf list of group `1` exists on every tree of the family. -/
theorem e3Groups_one_two_mem (k : ℕ) (hk : k < 3) :
    (2 : ℕ) < ((e3Groups k)[1]'(e3Groups_one_mem k hk)).length := by
  have h := e3Groups_one_length k hk
  omega

/-- The ninth designated node of tree `t` of the E3 triple: the
level-one node at position `[1, 2]` (group `1`, third leaf list). -/
abbrev e3TripleNodeOneTwo (t : Fin 3) : WTree.{0} :=
  levelOne (((e3Groups t.val)[1]'(e3Groups_one_mem t.val t.isLt))[2]'
    (e3Groups_one_two_mem t.val t.isLt))

/-- The E3 table datum at the ninth designated node of tree `t`:
label `1`, bound `0`. -/
abbrev e3TripleDatumOneTwo (t : Fin 3) : FocusData :=
  schedDatum (e3TripleNodeOneTwo t) 1 ⟨by decide, by decide⟩ 0

/-- The combined table at a tree's ninth designated position
`[t, 1, 2]` is that tree's E3 datum there (bound `0`). -/
theorem e3TripleTab_one_two (t : Fin 3) :
    e3TripleTab [t.val, 1, 2] = some (e3TripleDatumOneTwo t) := by
  show e3Tab t.val [1, 2] = some (e3TripleDatumOneTwo t)
  rw [e3Tab_pair t.val
    (List.getElem?_eq_getElem (e3Groups_one_mem t.val t.isLt))
    (List.getElem?_eq_getElem (e3Groups_one_two_mem t.val t.isLt))]

/-- At the ninth designated position, the table generates the tree's
own E3 datum there. -/
theorem SigmaGenTable.genData_e3TripleTab_one_two {T : SigmaGenTable}
    (hT : T.tab = e3TripleTab) {G : ThreeIterState} (t : Fin 3) :
    T.genData G t [t.val, 1, 2] =
      some (sigmaGenData T.σ G t (e3TripleDatumOneTwo t)) := by
  apply SigmaGenTable.genData_of_tab
  rw [hT]
  exact e3TripleTab_one_two t

/-- The ninth designated node of tree `0` has `20` children (the
third leaf list of group `1` holds twenty leaf values). -/
theorem e3TripleNodeOneTwo_children_length_zero :
    (e3TripleNodeOneTwo 0).children.length = 20 := by decide

/-- The ninth designated node of tree `1` has `25` children. -/
theorem e3TripleNodeOneTwo_children_length_one :
    (e3TripleNodeOneTwo 1).children.length = 25 := by decide

/-- The ninth designated node of tree `2` has `27` children. -/
theorem e3TripleNodeOneTwo_children_length_two :
    (e3TripleNodeOneTwo 2).children.length = 27 := by decide

/-- The ninth designated node of tree `t` is a level-one node
(label `1`). -/
theorem e3TripleNodeOneTwo_label (t : Fin 3) :
    (e3TripleNodeOneTwo t).label = 1 := label_levelOne _

/-- The level-one node at `[1, 2]` is the third leaf list of group `1`. -/
theorem e3Tree_atPath_one_two (k : ℕ) (hk : k < 3) :
    (e3Tree k).atPath [1, 2] = some (e3TripleNodeOneTwo ⟨k, hk⟩) := by
  exact e3Tree_atPath_pair k (e3Groups_one_mem k hk)
    (e3Groups_one_two_mem k hk)

/-- The table datum at `[1, 2]` of any tree of the E3 initial state
is that tree's E3 datum there. -/
theorem bfsTripleInitial_trees_tab_one_two {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).tab [1, 2] =
      some (e3TripleDatumOneTwo t) := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact e3Tab_pair 0
      (List.getElem?_eq_getElem (e3Groups_one_mem 0 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_one_two_mem 0 (by decide)))
  · exact e3Tab_pair 1
      (List.getElem?_eq_getElem (e3Groups_one_mem 1 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_one_two_mem 1 (by decide)))
  · exact e3Tab_pair 2
      (List.getElem?_eq_getElem (e3Groups_one_mem 2 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_one_two_mem 2 (by decide)))

/-- Every tree of the E3 initial state sits on its `[1, 2]` node. -/
theorem bfsTripleInitial_trees_atPath_one_two {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).region.tree.atPath [1, 2] =
      some (e3TripleNodeOneTwo t) := by
  rcases fin_three_eq t with rfl | rfl | rfl <;>
    exact e3Tree_atPath_one_two _ (by decide)

end E3OneTwoApi

section E3OneThreeApi

/-! ### E3 `[1, 3]` datum / node API

The tenth designated node / datum of the E3 triple (group `1`,
fourth leaf list), placed after the previous API section: the round-8 setup
needs this API, and the `[1, 3]` focus-step lemma itself stays in
`E3EighthRound` below.

The node is `levelOne` of the fourth leaf list of group `1`, whose
leaf count is `24, 26, 31` on trees `0, 1, 2` (no closed form in `t`:
the round-8 step lemma states `commonMax` as `children.length - 1`,
and the round-8 proof instantiates the concrete lengths `24, 26, 31`
by kernel computation). Group `1` has `7 - k` leaf lists
(`e3Groups_one_length`), so the fourth leaf list exists on every tree. -/

/-- The fourth leaf list of group `1` exists on every tree of the family. -/
theorem e3Groups_one_three_mem (k : ℕ) (hk : k < 3) :
    (3 : ℕ) < ((e3Groups k)[1]'(e3Groups_one_mem k hk)).length := by
  have h := e3Groups_one_length k hk
  omega

/-- The tenth designated node of tree `t` of the E3 triple: the
level-one node at position `[1, 3]` (group `1`, fourth leaf list). -/
abbrev e3TripleNodeOneThree (t : Fin 3) : WTree.{0} :=
  levelOne (((e3Groups t.val)[1]'(e3Groups_one_mem t.val t.isLt))[3]'
    (e3Groups_one_three_mem t.val t.isLt))

/-- The E3 table datum at the tenth designated node of tree `t`:
label `1`, bound `0`. -/
abbrev e3TripleDatumOneThree (t : Fin 3) : FocusData :=
  schedDatum (e3TripleNodeOneThree t) 1 ⟨by decide, by decide⟩ 0

/-- The combined table at a tree's tenth designated position
`[t, 1, 3]` is that tree's E3 datum there (bound `0`). -/
theorem e3TripleTab_one_three (t : Fin 3) :
    e3TripleTab [t.val, 1, 3] = some (e3TripleDatumOneThree t) := by
  show e3Tab t.val [1, 3] = some (e3TripleDatumOneThree t)
  rw [e3Tab_pair t.val
    (List.getElem?_eq_getElem (e3Groups_one_mem t.val t.isLt))
    (List.getElem?_eq_getElem (e3Groups_one_three_mem t.val t.isLt))]

/-- At the tenth designated position, the table generates the tree's
own E3 datum there. -/
theorem SigmaGenTable.genData_e3TripleTab_one_three {T : SigmaGenTable}
    (hT : T.tab = e3TripleTab) {G : ThreeIterState} (t : Fin 3) :
    T.genData G t [t.val, 1, 3] =
      some (sigmaGenData T.σ G t (e3TripleDatumOneThree t)) := by
  apply SigmaGenTable.genData_of_tab
  rw [hT]
  exact e3TripleTab_one_three t

/-- The tenth designated node of tree `0` has `24` children (the
fourth leaf list of group `1` holds twenty-four leaf values). -/
theorem e3TripleNodeOneThree_children_length_zero :
    (e3TripleNodeOneThree 0).children.length = 24 := by decide

/-- The tenth designated node of tree `1` has `26` children. -/
theorem e3TripleNodeOneThree_children_length_one :
    (e3TripleNodeOneThree 1).children.length = 26 := by decide

/-- The tenth designated node of tree `2` has `31` children. -/
theorem e3TripleNodeOneThree_children_length_two :
    (e3TripleNodeOneThree 2).children.length = 31 := by decide

/-- The tenth designated node of tree `t` is a level-one node
(label `1`). -/
theorem e3TripleNodeOneThree_label (t : Fin 3) :
    (e3TripleNodeOneThree t).label = 1 := label_levelOne _

/-- The level-one node at `[1, 3]` is the fourth leaf list of group `1`. -/
theorem e3Tree_atPath_one_three (k : ℕ) (hk : k < 3) :
    (e3Tree k).atPath [1, 3] = some (e3TripleNodeOneThree ⟨k, hk⟩) := by
  exact e3Tree_atPath_pair k (e3Groups_one_mem k hk)
    (e3Groups_one_three_mem k hk)

/-- The table datum at `[1, 3]` of any tree of the E3 initial state
is that tree's E3 datum there. -/
theorem bfsTripleInitial_trees_tab_one_three {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).tab [1, 3] =
      some (e3TripleDatumOneThree t) := by
  rcases fin_three_eq t with rfl | rfl | rfl
  · exact e3Tab_pair 0
      (List.getElem?_eq_getElem (e3Groups_one_mem 0 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_one_three_mem 0 (by decide)))
  · exact e3Tab_pair 1
      (List.getElem?_eq_getElem (e3Groups_one_mem 1 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_one_three_mem 1 (by decide)))
  · exact e3Tab_pair 2
      (List.getElem?_eq_getElem (e3Groups_one_mem 2 (by decide)))
      (List.getElem?_eq_getElem (e3Groups_one_three_mem 2 (by decide)))

/-- Every tree of the E3 initial state sits on its `[1, 3]` node. -/
theorem bfsTripleInitial_trees_atPath_one_three {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).region.tree.atPath [1, 3] =
      some (e3TripleNodeOneThree t) := by
  rcases fin_three_eq t with rfl | rfl | rfl <;>
    exact e3Tree_atPath_one_three _ (by decide)

end E3OneThreeApi

section E3BfsOrder

/-! ### BFS designated-position order (route (b) infrastructure)

BACKGROUND (19:xx round): the E3 round construction stops at round 1
under the current step machinery: `IterState.Step` requires the stepped
position to be the `PosLt`-designated one, and after round 0 tree `0`
is `PosLt`-designated at `[0, 0]` while the BFS walk's round-1 step is
`[1]` (`e3_not_designated_one_after_first_create`). The ruling on how
the BFS order is threaded into the (C) step machinery -- (a) redefine
`PosLt` (rejected 13:xx), (b) build BFS-designated step/round/chain
machinery inside the (C) section, (c) another route -- is still pending.

MACHINERY-LEVEL CHECK (this round, Python,
`~/workspace/goals/erdos592-three-summand-campaign/hidden_files/e3_bfs_walk_tables_check_20261209.py`):
the Lean step tables `bfsSteps` ARE the BFS-designated walk of
`bfsFamGroups`, step by step -- 200/200 steps per tree, positions,
kinds, focus `C`'s and leaf values `3*s+k+1` all matching the
pending-set simulator's `walk(v, 'bfs')`, and the retrieval's
constructed family is literally `bfsFamGroups`. So route (b) needs NO
redesign of the walk: it is exactly threading BFS designation through
the (C) step/round/chain relations, with the tables as the
already-proved target.

THIS SECTION lays the order + designation API for that threading, all
inside the (C) section: the BFS order `BfsLt` (length first, then
`PosLt`), its order laws, the BFS-designated position
(`BuildState.IsBfsDesignated`, mirror of `BuildState.IsDesignated`),
its existence + uniqueness, and the two concrete designations the E3
rounds need first -- `[0]` at the initial state, and `[1]` after the
first `[0]` step on a two-group build state (the BFS counterpart of
`e3_not_designated_one_after_first_create`: under BFS designation the
round-1 step IS `[1]`, so the 19:xx obstruction dissolves at the
designation level).

`PosLt`, `BuildState.IsDesignated`, `IterState.Step` and every
lex-designated relation are UNTOUCHED. What is still missing for
round 1: BFS analogues of `IterState.Step` / `StepFocusTableAt` /
`BalancedRound` (a BFS step relation that takes `IsBfsDesignated`
where the lex relations take `IsDesignated`), then the round-1 step
lemma at `[1]` mirroring `stepFocusTableAt_of_e3Tree`. -/

/-- The BFS order on positions: shorter first, ties broken by `PosLt`
(length-then-lex). This is the designated-position order of the E3
design retrieval, threaded here as a (C)-local order; `PosLt` itself
is not changed. -/
def BfsLt (p q : List ℕ) : Prop :=
  p.length < q.length ∨ (p.length = q.length ∧ PosLt p q)

theorem bfsLt_irrefl (p : List ℕ) : ¬ BfsLt p p := by
  intro h
  rcases h with h | ⟨h, hpos⟩
  · exact Nat.lt_irrefl _ h
  · exact posLt_irrefl p hpos

theorem bfsLt_trans {a b c : List ℕ} (h₁ : BfsLt a b) (h₂ : BfsLt b c) :
    BfsLt a c := by
  rcases h₁ with h₁ | ⟨h₁len, h₁pos⟩ <;>
    rcases h₂ with h₂ | ⟨h₂len, h₂pos⟩
  · exact Or.inl (Nat.lt_trans h₁ h₂)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨h₁len.trans h₂len, posLt_trans h₁pos h₂pos⟩

theorem bfsLt_trichotomy : ∀ a b : List ℕ,
    BfsLt a b ∨ a = b ∨ BfsLt b a := by
  intro a b
  rcases lt_trichotomy a.length b.length with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases posLt_trichotomy a b with h' | h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h'⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- A nonempty finite set of positions has a BFS-least element. -/
theorem exists_bfsMin {s : Finset (List ℕ)} (hne : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, m = x ∨ BfsLt m x :=
  exists_min_of_trichotomy bfsLt_trichotomy
    (fun h₁ h₂ => bfsLt_trans h₁ h₂) hne

/-- The (C)-local BFS designation: a pending position that is
BFS-first among all pending positions. Mirror of
`BuildState.IsDesignated`, with `BfsLt` in place of `PosLt`. -/
def BuildState.IsBfsDesignated (S : BuildState) (q : List ℕ) : Prop :=
  q ∈ S.pending ∧ ∀ r ∈ S.pending, q = r ∨ BfsLt q r

theorem BuildState.exists_bfsDesignated (S : BuildState)
    (hne : S.pending.Nonempty) :
    ∃ q, S.IsBfsDesignated q := by
  obtain ⟨m, hm, hmin⟩ := exists_bfsMin hne
  exact ⟨m, hm, hmin⟩

theorem BuildState.bfsDesignated_unique {S : BuildState} {q₁ q₂ : List ℕ}
    (h₁ : S.IsBfsDesignated q₁) (h₂ : S.IsBfsDesignated q₂) : q₁ = q₂ := by
  obtain ⟨h₁mem, h₁min⟩ := h₁
  obtain ⟨h₂mem, h₂min⟩ := h₂
  rcases h₁min q₂ h₂mem with h | h
  · exact h
  · rcases h₂min q₁ h₁mem with h' | h'
    · exact h'.symm
    · exact absurd (bfsLt_trans h h') (bfsLt_irrefl q₁)

/-- Mirror of `BuildState.isDesignated_zero_of_initial`: in a build
state whose only created position is the root, with next slot `0` at
the root and positive quota there, the position `[0]` is
BFS-designated too -- it is the only pending position. -/
theorem BuildState.isBfsDesignated_zero_of_initial {B : BuildState}
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hquota : 0 < B.quota []) :
    B.IsBfsDesignated [0] := by
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[], by rw [hcreated]; exact Finset.mem_singleton_self [],
      hquota, by rw [hns, List.nil_append]⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, -, hrq⟩ := hr
    rw [hcreated, Finset.mem_singleton] at hp
    subst hp
    rw [hns, List.nil_append] at hrq
    exact Or.inl hrq.symm

/-- After the first `[0]` step on a two-group build state, `[1]` IS
the BFS-designated position: the pending positions are `[1]` (length
1) and `[0, 0]` (length 2), and length decides. This is the BFS
counterpart of `e3_not_designated_one_after_first_create`, which says
`[1]` is NOT `PosLt`-designated there. Mirror of
`BuildState.isDesignated_zero_zero_of_initial_two`, with the length
comparison replacing the lex comparison at `[0, 0]`. -/
theorem BuildState.isBfsDesignated_one_of_initial_two {B : BuildState}
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (B.create [] [0] 2).IsBfsDesignated [1] := by
  have hcr : (B.create [] [0] 2).created = {[], [0]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hq0 : (B.create [] [0] 2).quota [] = 1 := by
    have h := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := 2) (by simp)
    rw [hq] at h
    exact h
  have hchild : B.ChildrenInitial := by
    intro p k hmem j _
    rw [hcreated, Finset.mem_singleton] at hmem
    have hlen := congrArg List.length hmem
    simp at hlen
  have hnsR : (B.create [] [0] 2).nextSlot [] = 1 := by
    have h := BuildState.nextSlot_create_parent B (p := []) (qq := 2) hchild
    rw [hns] at h
    exact h
  have hns0 : (B.create [] [0] 2).nextSlot [0] = 0 := by
    show Nat.find (exists_missing_slot (B.create [] [0] 2) [0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [BuildState.create_mem_created, hcreated, Finset.mem_singleton]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[], by rw [hcr]; exact Finset.mem_insert_self [] _, by rw [hq0]; decide, by rw [hnsR]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    rw [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Or.inl (by rw [hrq, hnsR]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns0]
      show BfsLt [1] [0, 0]
      exact Or.inl (by decide)

/-- The `[1]`-designation lemma with a general child count: after the
first `[0]` create (of a node with `C` children), `[1]` is the
BFS-designated position of an initially empty build. The mirror of
`BuildState.isBfsDesignated_one_of_initial_two`, whose literal `2`
is the child count of tree `0`'s first node; here `C = t + 2` varies
per tree. Round 2 derives each tree's `[1]` designation from the
post-round-1 build facts through this lemma. -/
theorem BuildState.isBfsDesignated_one_of_initial_two_gen {B : BuildState} (C : ℕ)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (B.create [] [0] C).IsBfsDesignated [1] := by
  have hcr : (B.create [] [0] C).created = {[], [0]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hq0 : (B.create [] [0] C).quota [] = 1 := by
    have h := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := C) (by simp)
    rw [hq] at h
    exact h
  have hchild : B.ChildrenInitial := by
    intro p k hmem j _
    rw [hcreated, Finset.mem_singleton] at hmem
    have hlen := congrArg List.length hmem
    simp at hlen
  have hnsR : (B.create [] [0] C).nextSlot [] = 1 := by
    have h := BuildState.nextSlot_create_parent B (p := []) (qq := C) hchild
    rw [hns] at h
    exact h
  have hns0 : (B.create [] [0] C).nextSlot [0] = 0 := by
    show Nat.find (exists_missing_slot (B.create [] [0] C) [0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [BuildState.create_mem_created, hcreated, Finset.mem_singleton]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[], by rw [hcr]; exact Finset.mem_insert_self [] _, by rw [hq0]; decide, by rw [hnsR]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    rw [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Or.inl (by rw [hrq, hnsR]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns0]
      show BfsLt [1] [0, 0]
      exact Or.inl (by decide)

theorem BuildState.isBfsDesignated_zero_zero_of_two_creates {B : BuildState}
    (C₀ C₁ : ℕ) (hC₀ : 0 < C₀)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((B.create [] [0] C₀).create [] [1] C₁).IsBfsDesignated [0, 0] := by
  have hcr : ((B.create [] [0] C₀).create [] [1] C₁).created =
      {[], [0], [1]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hq0 : ((B.create [] [0] C₀).create [] [1] C₁).quota [] = 0 := by
    have h1 := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := C₀) (by simp)
    have h2 := BuildState.create_quota_parent
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (qq := C₁) (by simp)
    rw [hq] at h1
    rw [h2, h1]
  have hq00 : ((B.create [] [0] C₀).create [] [1] C₁).quota [0] = C₀ := by
    have h1 : (B.create [] [0] C₀).quota [0] = C₀ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (x := [0]) (qq := C₁)
      (by decide) (by decide)
    rw [h2, h1]
  have hchild : B.ChildrenInitial := by
    intro p k hmem j _
    rw [hcreated, Finset.mem_singleton] at hmem
    have hlen := congrArg List.length hmem
    simp at hlen
  have hchild1 : (B.create [] [0] C₀).ChildrenInitial := by
    have h := BuildState.create_childrenInitial B (p := []) (qq := C₀) hchild
    rw [hns] at h
    exact h
  have hnsR : ((B.create [] [0] C₀).create [] [1] C₁).nextSlot [] = 2 := by
    have h1 := BuildState.nextSlot_create_parent B (p := []) (qq := C₀) hchild
    rw [hns] at h1
    simp only [List.nil_append] at h1
    have h2 := BuildState.nextSlot_create_parent (B.create [] [0] C₀)
      (p := []) (qq := C₁) hchild1
    rw [h1] at h2
    exact h2
  have hns0 : ((B.create [] [0] C₀).create [] [1] C₁).nextSlot [0] = 0 := by
    show Nat.find (exists_missing_slot
      ((B.create [] [0] C₀).create [] [1] C₁) [0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns1 : ((B.create [] [0] C₀).create [] [1] C₁).nextSlot [1] = 0 := by
    show Nat.find (exists_missing_slot
      ((B.create [] [0] C₀).create [] [1] C₁) [1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0], by rw [hcr]; simp, by rw [hq00]; exact hC₀, by rw [hns0]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hq0] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns0]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns1]
      exact Or.inr ⟨rfl, List.Lex.rel (by decide)⟩

/-- After three creates — `[0]` (round 1), `[1]` (round 2), `[0, 0]`
(round 3) — the next BFS-designated position is `[0, 1]`: the pending
positions are `[0, 1]` (parent `[0]`, quota `C₀ - 1 > 0`), `[1, 0]`
(parent `[1]`) and `[0, 0, 0]` (parent `[0, 0]`, length `3`); `[0, 1]`
is shortest and lex-first among the length-`2` ones. -/
theorem BuildState.isBfsDesignated_zero_one_of_three_creates {B : BuildState}
    (C₀ C₁ C₂ : ℕ) (hC₀ : 1 < C₀)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).IsBfsDesignated
      [0, 1] := by
  have hcr : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).created = {[], [0], [1], [0, 0]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).quota [] = 0 := by
    have h1 := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := C₀) (by simp)
    have h2 := BuildState.create_quota_parent
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (qq := C₁) (by simp)
    have h3 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := []) (qq := C₂) (by decide) (by decide)
    rw [hq] at h1
    rw [h3, h2, h1]
  have hq0 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).quota [0] = C₀ - 1 := by
    have h1 : (B.create [] [0] C₀).quota [0] = C₀ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (x := [0]) (qq := C₁)
      (by decide) (by decide)
    have h3 := BuildState.create_quota_parent
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (qq := C₂) (by simp)
    rw [h3, h2, h1]
  have hchild : B.ChildrenInitial := by
    intro p k hmem j _
    rw [hcreated, Finset.mem_singleton] at hmem
    have hlen := congrArg List.length hmem
    simp at hlen
  have hchild1 : (B.create [] [0] C₀).ChildrenInitial := by
    have h := BuildState.create_childrenInitial B (p := []) (qq := C₀) hchild
    rw [hns] at h
    exact h
  have hnsR1 : (B.create [] [0] C₀).nextSlot [] = 1 := by
    have h1 := BuildState.nextSlot_create_parent B (p := []) (qq := C₀) hchild
    rw [hns] at h1
    simp only [List.nil_append] at h1
    exact h1
  have hchild2 : ((B.create [] [0] C₀).create [] [1] C₁).ChildrenInitial := by
    have h := BuildState.create_childrenInitial (B.create [] [0] C₀)
      (p := []) (qq := C₁) hchild1
    rw [hnsR1] at h
    exact h
  have hnsR : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).nextSlot [0] = 1 := by
    have h1 := BuildState.nextSlot_create_parent
      ((B.create [] [0] C₀).create [] [1] C₁) (p := [0]) (qq := C₂) hchild2
    have hns0' : ((B.create [] [0] C₀).create [] [1] C₁).nextSlot [0] = 0 := by
      show Nat.find (exists_missing_slot
        ((B.create [] [0] C₀).create [] [1] C₁) [0]) = 0
      rw [Nat.find_eq_iff]
      constructor
      · have hcr2 : ((B.create [] [0] C₀).create [] [1] C₁).created =
          {[], [0], [1]} := by
          ext x
          simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
        rw [hcr2]
        decide
      · intro m hm
        omega
    rw [hns0'] at h1
    exact h1
  have hns1 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).nextSlot [1] = 0 := by
    show Nat.find (exists_missing_slot
      (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂) [1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns00 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0], by rw [hcr]; simp, by rw [hq0]; omega, by rw [hns0]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns0]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns1]
      exact Or.inr ⟨rfl, List.Lex.rel (by decide)⟩
    · refine Or.inr ?_
      rw [hrq, hns00]
      exact Or.inl (by decide)

/-- Every tree of the E3 initial state is BFS-designated at `[0]`. -/
theorem bfsTripleInitial_bfsDesignated_zero {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((bfsTripleInitial fund hfund).trees t).build.IsBfsDesignated [0] :=
  BuildState.isBfsDesignated_zero_of_initial
    (bfsTripleInitial_trees_created hfund t)
    (bfsTripleInitial_trees_nextSlot hfund t)
    (by rw [bfsTripleInitial_trees_quota hfund t]; decide)

/-- After four creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`), with `C₀ = 2` -- so tree `0`'s quota at `[0]` is spent
(`C₀ - 2 = 0`) -- `[1, 0]` is the BFS-designated position: the pending
set is `{[1, 0], [0, 0, 0], [0, 1, 0]}` (`[0]` is not pending since its
quota is `0`, and `[]` is not pending since its quota is `0`), and
`[1, 0]` is shortest, hence BFS-first. This is the round-5 designation
for tree `0` (whose group-`0` third leaf list does not exist). -/
theorem BuildState.isBfsDesignated_one_zero_of_four_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ : ℕ) (hC₀ : C₀ = 2) (hC₁ : 0 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).IsBfsDesignated [1, 0] := by
  have hcr : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).created = {[], [0], [1], [0, 0], [0, 1]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).quota [] = 0 := by
    have h1 := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := C₀) (by simp)
    have h2 := BuildState.create_quota_parent
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (qq := C₁) (by simp)
    have h3 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := []) (qq := C₂) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := []) (qq := C₃) (by decide) (by decide)
    rw [hq] at h1
    rw [h4, h3, h2, h1]
  have hq0 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).quota [0] = C₀ - 2 := by
    have h1 : (B.create [] [0] C₀).quota [0] = C₀ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (x := [0]) (qq := C₁)
      (by decide) (by decide)
    have h3 := BuildState.create_quota_parent
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (qq := C₂) (by simp)
    have h4 := BuildState.create_quota_parent
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (qq := C₃) (by simp)
    omega
  have hq1 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).quota [1] = C₁ := by
    have h1 : ((B.create [] [0] C₀).create [] [1] C₁).quota [1] = C₁ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := [1]) (qq := C₂) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [1]) (qq := C₃) (by decide) (by decide)
    rw [h3, h2, h1]
  have hchild : B.ChildrenInitial := by
    intro p k hmem j _
    rw [hcreated, Finset.mem_singleton] at hmem
    have hlen := congrArg List.length hmem
    simp at hlen
  have hchild1 : (B.create [] [0] C₀).ChildrenInitial := by
    have h := BuildState.create_childrenInitial B (p := []) (qq := C₀) hchild
    rw [hns] at h
    exact h
  have hnsR1 : (B.create [] [0] C₀).nextSlot [] = 1 := by
    have h1 := BuildState.nextSlot_create_parent B (p := []) (qq := C₀) hchild
    rw [hns] at h1
    simp only [List.nil_append] at h1
    exact h1
  have hchild2 : ((B.create [] [0] C₀).create [] [1] C₁).ChildrenInitial := by
    have h := BuildState.create_childrenInitial (B.create [] [0] C₀)
      (p := []) (qq := C₁) hchild1
    rw [hnsR1] at h
    exact h
  have hns0pre : ((B.create [] [0] C₀).create [] [1] C₁).nextSlot [0] = 0 := by
    show Nat.find (exists_missing_slot
      ((B.create [] [0] C₀).create [] [1] C₁) [0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · have hcr2 : ((B.create [] [0] C₀).create [] [1] C₁).created =
        {[], [0], [1]} := by
        ext x
        simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
      rw [hcr2]
      decide
    · intro m hm
      omega
  have hchild3 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).ChildrenInitial := by
    have h := BuildState.create_childrenInitial ((B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (qq := C₂) hchild2
    rw [hns0pre] at h
    exact h
  have hns0mid : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).nextSlot [0] = 1 := by
    have h1 := BuildState.nextSlot_create_parent
      ((B.create [] [0] C₀).create [] [1] C₁) (p := [0]) (qq := C₂) hchild2
    rw [hns0pre] at h1
    exact h1
  have hns0 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).nextSlot [0] = 2 := by
    have h1 := BuildState.nextSlot_create_parent
      (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (qq := C₃) hchild3
    rw [hns0mid] at h1
    exact h1
  have hnsR : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns1 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).nextSlot [1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃) [1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns00 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[1], by rw [hcr]; simp, by rw [hq1]; omega, by rw [hns1]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns1]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns00]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inl (by decide)

/-- After the same four creates, with `2 < C₀` -- so tree `t ≥ 1` still
has quota at `[0]` (`C₀ - 2 > 0`) -- `[0, 2]` is the BFS-designated
position: the pending set is `{[0, 2], [1, 0], [0, 0, 0], [0, 1, 0]}`,
and `[0, 2]` is shortest and lex-first among the length-two pending
positions. This is the round-5 designation for trees `1` and `2`. -/
theorem BuildState.isBfsDesignated_zero_two_of_four_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ : ℕ) (hC₀ : 2 < C₀)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).IsBfsDesignated [0, 2] := by
  have hcr : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).created = {[], [0], [1], [0, 0], [0, 1]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).quota [] = 0 := by
    have h1 := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := C₀) (by simp)
    have h2 := BuildState.create_quota_parent
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (qq := C₁) (by simp)
    have h3 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := []) (qq := C₂) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := []) (qq := C₃) (by decide) (by decide)
    rw [hq] at h1
    rw [h4, h3, h2, h1]
  have hq0 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).quota [0] = C₀ - 2 := by
    have h1 : (B.create [] [0] C₀).quota [0] = C₀ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (x := [0]) (qq := C₁)
      (by decide) (by decide)
    have h3 := BuildState.create_quota_parent
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (qq := C₂) (by simp)
    have h4 := BuildState.create_quota_parent
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (qq := C₃) (by simp)
    omega
  have hq1 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).quota [1] = C₁ := by
    have h1 : ((B.create [] [0] C₀).create [] [1] C₁).quota [1] = C₁ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := [1]) (qq := C₂) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [1]) (qq := C₃) (by decide) (by decide)
    rw [h3, h2, h1]
  have hchild : B.ChildrenInitial := by
    intro p k hmem j _
    rw [hcreated, Finset.mem_singleton] at hmem
    have hlen := congrArg List.length hmem
    simp at hlen
  have hchild1 : (B.create [] [0] C₀).ChildrenInitial := by
    have h := BuildState.create_childrenInitial B (p := []) (qq := C₀) hchild
    rw [hns] at h
    exact h
  have hnsR1 : (B.create [] [0] C₀).nextSlot [] = 1 := by
    have h1 := BuildState.nextSlot_create_parent B (p := []) (qq := C₀) hchild
    rw [hns] at h1
    simp only [List.nil_append] at h1
    exact h1
  have hchild2 : ((B.create [] [0] C₀).create [] [1] C₁).ChildrenInitial := by
    have h := BuildState.create_childrenInitial (B.create [] [0] C₀)
      (p := []) (qq := C₁) hchild1
    rw [hnsR1] at h
    exact h
  have hns0pre : ((B.create [] [0] C₀).create [] [1] C₁).nextSlot [0] = 0 := by
    show Nat.find (exists_missing_slot
      ((B.create [] [0] C₀).create [] [1] C₁) [0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · have hcr2 : ((B.create [] [0] C₀).create [] [1] C₁).created =
        {[], [0], [1]} := by
        ext x
        simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
      rw [hcr2]
      decide
    · intro m hm
      omega
  have hchild3 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).ChildrenInitial := by
    have h := BuildState.create_childrenInitial ((B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (qq := C₂) hchild2
    rw [hns0pre] at h
    exact h
  have hns0mid : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).nextSlot [0] = 1 := by
    have h1 := BuildState.nextSlot_create_parent
      ((B.create [] [0] C₀).create [] [1] C₁) (p := [0]) (qq := C₂) hchild2
    rw [hns0pre] at h1
    exact h1
  have hns0 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).nextSlot [0] = 2 := by
    have h1 := BuildState.nextSlot_create_parent
      (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (qq := C₃) hchild3
    rw [hns0mid] at h1
    exact h1
  have hnsR : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns1 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).nextSlot [1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃) [1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns00 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0], by rw [hcr]; simp, by rw [hq0]; omega, by rw [hns0]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns0]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns1]
      exact Or.inr ⟨rfl, List.Lex.rel (by decide)⟩
    · refine Or.inr ?_
      rw [hrq, hns00]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inl (by decide)

/-- After five creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[1, 0]`), with `C₀ = 2` -- so tree `0`'s
quota at `[0]` is spent (`C₀ - 2 = 0`) -- and `1 < C₁` -- so the quota
at `[1]` survives one create (`C₁ - 1 > 0`) -- `[1, 1]` is the
BFS-designated position: the pending set is `{[1, 1], [0, 0, 0],
[0, 1, 0], [1, 0, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 1]` is
shortest, hence BFS-first. This is the round-6 designation for tree
`0`. -/
theorem BuildState.isBfsDesignated_one_one_of_five_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ : ℕ) (hC₀ : C₀ = 2) (hC₁ : 1 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [1] [1, 0] C₄).IsBfsDesignated [1, 1] := by
  have hcr : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).quota [] = 0 := by
    have h1 := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := C₀) (by simp)
    have h2 := BuildState.create_quota_parent
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (qq := C₁) (by simp)
    have h3 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := []) (qq := C₂) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := []) (qq := C₃) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (x := []) (qq := C₄) (by decide) (by decide)
    rw [hq] at h1
    rw [h5, h4, h3, h2, h1]
  have hq0 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).quota [0] = C₀ - 2 := by
    have h1 : (B.create [] [0] C₀).quota [0] = C₀ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (x := [0]) (qq := C₁)
      (by decide) (by decide)
    have h3 := BuildState.create_quota_parent
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (qq := C₂) (by simp)
    have h4 := BuildState.create_quota_parent
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (qq := C₃) (by simp)
    have h5 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (x := [0]) (qq := C₄) (by decide) (by decide)
    omega
  have hq1 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).quota [1] = C₁ - 1 := by
    have h1 : ((B.create [] [0] C₀).create [] [1] C₁).quota [1] = C₁ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := [1]) (qq := C₂) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [1]) (qq := C₃) (by decide) (by decide)
    have h4 := BuildState.create_quota_parent
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (qq := C₄) (by simp)
    rw [h4, h3, h2, h1]
  have hnsR : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄) [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns1 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).nextSlot [1] = 1 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄) [1]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      simp [hcr]
  have hns00 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[1], by rw [hcr]; simp, by rw [hq1]; omega, by rw [hns1]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns1]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns00]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inl (by decide)

/-- After five creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[0, 2]`), with `C₀ = 3` -- so tree `1`'s
quota at `[0]` is spent (`C₀ - 3 = 0`) -- `[1, 0]` is the
BFS-designated position: the pending set is `{[1, 0], [0, 0, 0],
[0, 1, 0], [0, 2, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 0]` is
shortest, hence BFS-first. This is the round-6 designation for tree
`1`. -/
theorem BuildState.isBfsDesignated_one_zero_of_five_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ : ℕ) (hC₀ : C₀ = 3) (hC₁ : 0 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [0] [0, 2] C₄).IsBfsDesignated [1, 0] := by
  have hcr : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).quota [] = 0 := by
    have h1 := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := C₀) (by simp)
    have h2 := BuildState.create_quota_parent
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (qq := C₁) (by simp)
    have h3 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := []) (qq := C₂) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := []) (qq := C₃) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := []) (qq := C₄) (by decide) (by decide)
    rw [hq] at h1
    rw [h5, h4, h3, h2, h1]
  have hq0 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).quota [0] = C₀ - 3 := by
    have h1 : (B.create [] [0] C₀).quota [0] = C₀ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (x := [0]) (qq := C₁)
      (by decide) (by decide)
    have h3 := BuildState.create_quota_parent
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (qq := C₂) (by simp)
    have h4 := BuildState.create_quota_parent
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (qq := C₃) (by simp)
    have h5 := BuildState.create_quota_parent
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (qq := C₄) (by simp)
    omega
  have hq1 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).quota [1] = C₁ := by
    have h1 : ((B.create [] [0] C₀).create [] [1] C₁).quota [1] = C₁ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := [1]) (qq := C₂) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [1]) (qq := C₃) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [1]) (qq := C₄) (by decide) (by decide)
    rw [h4, h3, h2, h1]
  have hnsR : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄) [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm012 with rfl | rfl | rfl <;> simp [hcr]
  have hns1 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).nextSlot [1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄) [1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns00 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[1], by rw [hcr]; simp, by rw [hq1]; omega, by rw [hns1]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns1]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns00]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns02]
      exact Or.inl (by decide)

/-- After five creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[0, 2]`), with `3 < C₀` -- so tree `2` still
has quota at `[0]` (`C₀ - 3 > 0`) -- `[0, 3]` is the BFS-designated
position: the pending set is `{[0, 3], [1, 0], [0, 0, 0], [0, 1, 0],
[0, 2, 0]}`, and `[0, 3]` is shortest and lex-first among the
length-two pending positions. This is the round-6 designation for
tree `2`. -/
theorem BuildState.isBfsDesignated_zero_three_of_five_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ : ℕ) (hC₀ : 3 < C₀)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [0] [0, 2] C₄).IsBfsDesignated [0, 3] := by
  have hcr : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).quota [] = 0 := by
    have h1 := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := C₀) (by simp)
    have h2 := BuildState.create_quota_parent
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (qq := C₁) (by simp)
    have h3 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := []) (qq := C₂) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := []) (qq := C₃) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := []) (qq := C₄) (by decide) (by decide)
    rw [hq] at h1
    rw [h5, h4, h3, h2, h1]
  have hq0 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).quota [0] = C₀ - 3 := by
    have h1 : (B.create [] [0] C₀).quota [0] = C₀ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (x := [0]) (qq := C₁)
      (by decide) (by decide)
    have h3 := BuildState.create_quota_parent
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (qq := C₂) (by simp)
    have h4 := BuildState.create_quota_parent
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (qq := C₃) (by simp)
    have h5 := BuildState.create_quota_parent
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (qq := C₄) (by simp)
    omega
  have hq1 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).quota [1] = C₁ := by
    have h1 : ((B.create [] [0] C₀).create [] [1] C₁).quota [1] = C₁ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := [1]) (qq := C₂) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [1]) (qq := C₃) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [1]) (qq := C₄) (by decide) (by decide)
    rw [h4, h3, h2, h1]
  have hnsR : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄) [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm012 with rfl | rfl | rfl <;> simp [hcr]
  have hns1 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).nextSlot [1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄) [1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns00 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0], by rw [hcr]; simp, by rw [hq0]; omega, by rw [hns0]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns0]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns1]
      exact Or.inr ⟨rfl, List.Lex.rel (by decide)⟩
    · refine Or.inr ?_
      rw [hrq, hns00]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns02]
      exact Or.inl (by decide)

/-- After six creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[1, 0]`, round 6 `[1, 1]`), with `C₀ = 2` --
so tree `0`'s quota at `[0]` is spent (`C₀ - 2 = 0`) -- `[1, 2]` is the
BFS-designated position: the pending set is `{[1, 2], [0, 0, 0],
[0, 1, 0], [1, 0, 0], [1, 1, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 2]` is
shortest, hence BFS-first. This is the round-7 designation for tree
`0`. -/
theorem BuildState.isBfsDesignated_one_two_of_six_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ : ℕ) (hC₀ : C₀ = 2) (hC₁ : 2 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).IsBfsDesignated [1, 2] := by
  have hcr : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).quota [] = 0 := by
    have h1 := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := C₀) (by simp)
    have h2 := BuildState.create_quota_parent
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (qq := C₁) (by simp)
    have h3 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := []) (qq := C₂) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := []) (qq := C₃) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (x := []) (qq := C₄) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄)
      (p := [1]) (q := [1, 1]) (x := []) (qq := C₅) (by decide) (by decide)
    rw [hq] at h1
    rw [h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).quota [0] = C₀ - 2 := by
    have h1 : (B.create [] [0] C₀).quota [0] = C₀ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (x := [0]) (qq := C₁)
      (by decide) (by decide)
    have h3 := BuildState.create_quota_parent
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (qq := C₂) (by simp)
    have h4 := BuildState.create_quota_parent
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (qq := C₃) (by simp)
    have h5 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (x := [0]) (qq := C₄) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄)
      (p := [1]) (q := [1, 1]) (x := [0]) (qq := C₅) (by decide) (by decide)
    omega
  have hq1 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).quota [1] = C₁ - 2 := by
    have h1 : ((B.create [] [0] C₀).create [] [1] C₁).quota [1] = C₁ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := [1]) (qq := C₂) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [1]) (qq := C₃) (by decide) (by decide)
    have h4 := BuildState.create_quota_parent
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (qq := C₄) (by simp)
    have h5 := BuildState.create_quota_parent
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄)
      (p := [1]) (q := [1, 1]) (qq := C₅) (by simp)
    rw [h5, h4, h3, h2, h1]
    omega
  have hnsR : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅) [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns1 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).nextSlot [1] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅) [1]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns00 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[1], by rw [hcr]; simp, by rw [hq1]; omega, by rw [hns1]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns1]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns00]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inl (by decide)

/-- After six creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[0, 2]`, round 6 `[1, 0]`), with `C₀ = 3` --
so tree `1`'s quota at `[0]` is spent (`C₀ - 3 = 0`) -- `[1, 1]` is the
BFS-designated position: the pending set is `{[1, 1], [0, 0, 0],
[0, 1, 0], [0, 2, 0], [1, 0, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 1]` is
shortest, hence BFS-first. This is the round-7 designation for tree
`1`. -/
theorem BuildState.isBfsDesignated_one_one_of_six_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ : ℕ) (hC₀ : C₀ = 3) (hC₁ : 1 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).IsBfsDesignated [1, 1] := by
  have hcr : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).quota [] = 0 := by
    have h1 := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := C₀) (by simp)
    have h2 := BuildState.create_quota_parent
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (qq := C₁) (by simp)
    have h3 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := []) (qq := C₂) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := []) (qq := C₃) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := []) (qq := C₄) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [1]) (q := [1, 0]) (x := []) (qq := C₅) (by decide) (by decide)
    rw [hq] at h1
    rw [h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).quota [0] = C₀ - 3 := by
    have h1 : (B.create [] [0] C₀).quota [0] = C₀ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (x := [0]) (qq := C₁)
      (by decide) (by decide)
    have h3 := BuildState.create_quota_parent
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (qq := C₂) (by simp)
    have h4 := BuildState.create_quota_parent
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (qq := C₃) (by simp)
    have h5 := BuildState.create_quota_parent
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (qq := C₄) (by simp)
    have h6 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [1]) (q := [1, 0]) (x := [0]) (qq := C₅) (by decide) (by decide)
    omega
  have hq1 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).quota [1] = C₁ - 1 := by
    have h1 : ((B.create [] [0] C₀).create [] [1] C₁).quota [1] = C₁ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := [1]) (qq := C₂) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [1]) (qq := C₃) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [1]) (qq := C₄) (by decide) (by decide)
    have h5 := BuildState.create_quota_parent
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [1]) (q := [1, 0]) (qq := C₅) (by simp)
    rw [h5, h4, h3, h2, h1]
  have hnsR : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅) [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm012 with rfl | rfl | rfl <;> simp [hcr]
  have hns1 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).nextSlot [1] = 1 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅) [1]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      simp [hcr]
  have hns00 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[1], by rw [hcr]; simp, by rw [hq1]; omega, by rw [hns1]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns1]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns00]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns02]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inl (by decide)

/-- After six creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[0, 2]`, round 6 `[0, 3]`), with `C₀ = 4` --
so tree `2`'s quota at `[0]` is spent (`C₀ - 4 = 0`) -- `[1, 0]` is the
BFS-designated position: the pending set is `{[1, 0], [0, 0, 0],
[0, 1, 0], [0, 2, 0], [0, 3, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 0]` is
shortest, hence BFS-first. This is the round-7 designation for tree
`2`. -/
theorem BuildState.isBfsDesignated_one_zero_of_six_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ : ℕ) (hC₀ : C₀ = 4) (hC₁ : 0 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).IsBfsDesignated [1, 0] := by
  have hcr : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).quota [] = 0 := by
    have h1 := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := C₀) (by simp)
    have h2 := BuildState.create_quota_parent
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (qq := C₁) (by simp)
    have h3 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := []) (qq := C₂) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := []) (qq := C₃) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := []) (qq := C₄) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [0]) (q := [0, 3]) (x := []) (qq := C₅) (by decide) (by decide)
    rw [hq] at h1
    rw [h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).quota [0] = C₀ - 4 := by
    have h1 : (B.create [] [0] C₀).quota [0] = C₀ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (x := [0]) (qq := C₁)
      (by decide) (by decide)
    have h3 := BuildState.create_quota_parent
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (qq := C₂) (by simp)
    have h4 := BuildState.create_quota_parent
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (qq := C₃) (by simp)
    have h5 := BuildState.create_quota_parent
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (qq := C₄) (by simp)
    have h6 := BuildState.create_quota_parent
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [0]) (q := [0, 3]) (qq := C₅) (by simp)
    omega
  have hq1 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).quota [1] = C₁ := by
    have h1 : ((B.create [] [0] C₀).create [] [1] C₁).quota [1] = C₁ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := [1]) (qq := C₂) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [1]) (qq := C₃) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [1]) (qq := C₄) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [0]) (q := [0, 3]) (x := [1]) (qq := C₅) (by decide) (by decide)
    rw [h5, h4, h3, h2, h1]
  have hnsR : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅) [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm0123 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm0123 with rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns1 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).nextSlot [1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅) [1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns00 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns03 : ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅) [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[1], by rw [hcr]; simp, by rw [hq1]; omega, by rw [hns1]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns1]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns00]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns02]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns03]
      exact Or.inl (by decide)


/-- After seven creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[1, 0]`, round 6 `[1, 1]`, round 7 `[1, 2]`), with `C₀ = 2` --
so tree `0`'s quota at `[0]` is spent (`C₀ - 2 = 0`) -- `[1, 3]` is the
BFS-designated position: the pending set is `{[1, 3], [0, 0, 0],
[0, 1, 0], [1, 0, 0], [1, 1, 0], [1, 2, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 3]` is
shortest, hence BFS-first. This is the round-8 designation for tree
`0`. -/
theorem BuildState.isBfsDesignated_one_three_of_seven_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ : ℕ) (hC₀ : C₀ = 2) (hC₁ : 3 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).IsBfsDesignated [1, 3] := by
  have hcr : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).quota [] = 0 := by
    have h1 := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := C₀) (by simp)
    have h2 := BuildState.create_quota_parent
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (qq := C₁) (by simp)
    have h3 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := []) (qq := C₂) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := []) (qq := C₃) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (x := []) (qq := C₄) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄)
      (p := [1]) (q := [1, 1]) (x := []) (qq := C₅) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅))
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₆) (by decide) (by decide)
    rw [hq] at h1
    rw [h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).quota [0] = C₀ - 2 := by
    have h1 : (B.create [] [0] C₀).quota [0] = C₀ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (x := [0]) (qq := C₁)
      (by decide) (by decide)
    have h3 := BuildState.create_quota_parent
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (qq := C₂) (by simp)
    have h4 := BuildState.create_quota_parent
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (qq := C₃) (by simp)
    have h5 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (x := [0]) (qq := C₄) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄)
      (p := [1]) (q := [1, 1]) (x := [0]) (qq := C₅) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅))
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₆) (by decide) (by decide)
    omega
  have hq1 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).quota [1] = C₁ - 3 := by
    have h1 : ((B.create [] [0] C₀).create [] [1] C₁).quota [1] = C₁ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := [1]) (qq := C₂) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [1]) (qq := C₃) (by decide) (by decide)
    have h4 := BuildState.create_quota_parent
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (qq := C₄) (by simp)
    have h5 := BuildState.create_quota_parent
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄)
      (p := [1]) (q := [1, 1]) (qq := C₅) (by simp)
    have h6 := BuildState.create_quota_parent
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅))
      (p := [1]) (q := [1, 2]) (qq := C₆) (by simp)
    rw [h6, h5, h4, h3, h2, h1]
    omega
  have hnsR : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆) [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns1 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).nextSlot [1] = 3 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆) [1]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm012 with rfl | rfl | rfl <;> simp [hcr]
  have hns00 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[1], by rw [hcr]; simp, by rw [hq1]; omega, by rw [hns1]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns1]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns00]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inl (by decide)

/-- After seven creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[0, 2]`, round 6 `[1, 0]`, round 7 `[1, 1]`), with `C₀ = 3` --
so tree `1`'s quota at `[0]` is spent (`C₀ - 3 = 0`) -- `[1, 2]` is the
BFS-designated position: the pending set is `{[1, 2], [0, 0, 0],
[0, 1, 0], [0, 2, 0], [1, 0, 0], [1, 1, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 2]` is
shortest, hence BFS-first. This is the round-8 designation for tree
`1`. -/
theorem BuildState.isBfsDesignated_one_two_of_seven_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ : ℕ) (hC₀ : C₀ = 3) (hC₁ : 2 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).IsBfsDesignated [1, 2] := by
  have hcr : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).quota [] = 0 := by
    have h1 := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := C₀) (by simp)
    have h2 := BuildState.create_quota_parent
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (qq := C₁) (by simp)
    have h3 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := []) (qq := C₂) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := []) (qq := C₃) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := []) (qq := C₄) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [1]) (q := [1, 0]) (x := []) (qq := C₅) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅))
      (p := [1]) (q := [1, 1]) (x := []) (qq := C₆) (by decide) (by decide)
    rw [hq] at h1
    rw [h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).quota [0] = C₀ - 3 := by
    have h1 : (B.create [] [0] C₀).quota [0] = C₀ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (x := [0]) (qq := C₁)
      (by decide) (by decide)
    have h3 := BuildState.create_quota_parent
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (qq := C₂) (by simp)
    have h4 := BuildState.create_quota_parent
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (qq := C₃) (by simp)
    have h5 := BuildState.create_quota_parent
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (qq := C₄) (by simp)
    have h6 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [1]) (q := [1, 0]) (x := [0]) (qq := C₅) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅))
      (p := [1]) (q := [1, 1]) (x := [0]) (qq := C₆) (by decide) (by decide)
    omega
  have hq1 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).quota [1] = C₁ - 2 := by
    have h1 : ((B.create [] [0] C₀).create [] [1] C₁).quota [1] = C₁ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := [1]) (qq := C₂) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [1]) (qq := C₃) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [1]) (qq := C₄) (by decide) (by decide)
    have h5 := BuildState.create_quota_parent
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [1]) (q := [1, 0]) (qq := C₅) (by simp)
    have h6 := BuildState.create_quota_parent
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅))
      (p := [1]) (q := [1, 1]) (qq := C₆) (by simp)
    rw [h6, h5, h4, h3, h2, h1]
    omega
  have hnsR : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆) [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm012 with rfl | rfl | rfl <;> simp [hcr]
  have hns1 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).nextSlot [1] = 2 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆) [1]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns00 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[1], by rw [hcr]; simp, by rw [hq1]; omega, by rw [hns1]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns1]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns00]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns02]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inl (by decide)

/-- After seven creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[0, 2]`, round 6 `[0, 3]`, round 7 `[1, 0]`), with `C₀ = 4` --
so tree `2`'s quota at `[0]` is spent (`C₀ - 4 = 0`) -- `[1, 1]` is the
BFS-designated position: the pending set is `{[1, 1], [0, 0, 0],
[0, 1, 0], [0, 2, 0], [0, 3, 0], [1, 0, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 1]` is
shortest, hence BFS-first. This is the round-8 designation for tree
`2`. -/
theorem BuildState.isBfsDesignated_one_one_of_seven_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ : ℕ) (hC₀ : C₀ = 4) (hC₁ : 1 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).IsBfsDesignated [1, 1] := by
  have hcr : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).quota [] = 0 := by
    have h1 := BuildState.create_quota_parent (B := B) (p := []) (q := [0])
      (qq := C₀) (by simp)
    have h2 := BuildState.create_quota_parent
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (qq := C₁) (by simp)
    have h3 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := []) (qq := C₂) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := []) (qq := C₃) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := []) (qq := C₄) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [0]) (q := [0, 3]) (x := []) (qq := C₅) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅))
      (p := [1]) (q := [1, 0]) (x := []) (qq := C₆) (by decide) (by decide)
    rw [hq] at h1
    rw [h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).quota [0] = C₀ - 4 := by
    have h1 : (B.create [] [0] C₀).quota [0] = C₀ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := B.create [] [0] C₀) (p := []) (q := [1]) (x := [0]) (qq := C₁)
      (by decide) (by decide)
    have h3 := BuildState.create_quota_parent
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (qq := C₂) (by simp)
    have h4 := BuildState.create_quota_parent
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (qq := C₃) (by simp)
    have h5 := BuildState.create_quota_parent
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (qq := C₄) (by simp)
    have h6 := BuildState.create_quota_parent
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [0]) (q := [0, 3]) (qq := C₅) (by simp)
    have h7 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅))
      (p := [1]) (q := [1, 0]) (x := [0]) (qq := C₆) (by decide) (by decide)
    omega
  have hq1 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).quota [1] = C₁ - 1 := by
    have h1 : ((B.create [] [0] C₀).create [] [1] C₁).quota [1] = C₁ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (B.create [] [0] C₀).create [] [1] C₁)
      (p := [0]) (q := [0, 0]) (x := [1]) (qq := C₂) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [1]) (qq := C₃) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [1]) (qq := C₄) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [0]) (q := [0, 3]) (x := [1]) (qq := C₅) (by decide) (by decide)
    have h6 := BuildState.create_quota_parent
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅))
      (p := [1]) (q := [1, 0]) (qq := C₆) (by simp)
    rw [h6, h5, h4, h3, h2, h1]
  have hnsR : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆) [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm0123 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm0123 with rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns1 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).nextSlot [1] = 1 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆) [1]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      simp [hcr]
  have hns00 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns03 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆) [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[1], by rw [hcr]; simp, by rw [hq1]; omega, by rw [hns1]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns1]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns00]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns02]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns03]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inl (by decide)

end E3BfsOrder

section E3BfsSteps

/-! ### BFS step / round / chain machinery (route (b))

BACKGROUND (19:xx round): the E3 round construction stops at round 1
under the lex step machinery — `IterState.Step` forces the stepped
position to be the `PosLt` (lex) designated position, while BFS round 2
needs `[1]` (`e3_not_designated_one_after_first_create`).

ROUTE (b) (main Muse's recorded judgement, memory 2026-12-08: build a
separate BFS designated-position mechanism inside the (C) section and
re-prove the preservation lemmas, leaving `PosLt` itself unchanged
globally; Lewis 2026-12-08 "你觉得哪个好就走哪个" delegates the route
choice): this section is that mechanism — exact mirrors of the lex
step / table-step / round / chain relations, with `IsBfsDesignated`
(`BfsLt`: length first, then lex) in place of `IsDesignated`, built on
the `E3BfsOrder` API. `PosLt`, `IsDesignated`, `IterState.Step`,
`StepFocusTableAt`, `BalancedRound`, `LeafRound`, `MixedChain` and all
their lemmas are untouched.

The mirrors are thin by design: the ledger/invariant preservation
(`step_ledgerStep` / `leafStep_ledgerStep`, refactored this round to
drop their unused designation hypotheses — the proofs never consulted
them) and every `follows` / `plays` / `region_tree` / `fund` lemma is
proved at function level, so the BFS versions reuse them unchanged.
Only the designation condition itself is swapped.

DEFERRED to a later round: `bfsStepLeafAt_totalPhi_decrease` /
`bfsLeafRound_totalPhi_decrease` (need BFS `phi`-decrease mirrors),
`bfsStepLeafAt_plays_shape` / `bfsLeafRound_follows` (need the
plays-shape mirror), `bfsMixedRound_follows` / `bfsMixedChain_follows`
(need `bfsLeafRound_follows`), and the counting lemmas for
`BfsMixedChainCounted` (need `treeSuccLeafSum` BFS mirrors). -/

/-- One game step under the BFS designated-position order: the exact
mirror of `IterState.Step`, with `IsBfsDesignated` in place of
`IsDesignated`. -/
def IterState.BfsStep (G G' : IterState) : Prop :=
  ∃ p F Tp nq Xi Xj,
    p ∈ G.build.created ∧ 0 < G.build.quota p ∧
    G.build.IsBfsDesignated (p ++ [G.build.nextSlot p]) ∧
    G.tab (p ++ [G.build.nextSlot p]) = some F ∧ F.Legal ∧
    G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some nq ∧
    nq.label ≠ 0 ∧
    F.pos.1 = nq ∧
    Tp.data = F ∧ Tp.IsLegal G.strong.bound ∧ Tp.Exact G.strong.bound ∧
    (↑Tp.label.Δi : Set ℕ) = deltaLabel G.fund Xi nq ∧
    (↑Tp.label.Δj : Set ℕ) = deltaLabel G.fund Xj nq ∧
    G' = G.step p F Tp nq Xi Xj

/-- One leaf step under the BFS designated-position order: the exact
mirror of `IterState.LeafStep`. -/
def IterState.BfsLeafStep (G G' : IterState) : Prop :=
  ∃ p n nq,
    p ∈ G.build.created ∧ 0 < G.build.quota p ∧
    G.build.IsBfsDesignated (p ++ [G.build.nextSlot p]) ∧
    G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some nq ∧
    nq = WTree.node 0 (some n) [] ∧
    G' = G.leafStep p n nq

/-- A BFS focus step preserves every invariant and takes a ledger step:
the mirror of `IterState.step_of_step`, through the designation-free
`step_ledgerStep`. -/
theorem IterState.step_of_bfsStep {G G₂ : IterState} (hG : G.Inv)
    (hstep : IterState.BfsStep G G₂) :
    PlayState.LedgerStep G.play G₂.play ∧ G₂.Inv := by
  obtain ⟨p, F, Tp, nq, Xi, Xj, hp, hqpos, _hdes, htab, _hF, hat, hnq, _hFpos,
    hTpD, hTpL, hTpE, hrecI, hrecJ, rfl⟩ := hstep
  have hInv := hG
  obtain ⟨-, -, -, -, -, -, -, -, hData⟩ := hInv
  obtain ⟨F', htab', -, -, hFlabel'⟩ := hData _ _ hat hnq
  have hFeq : F' = F := Option.some.inj (htab'.symm.trans htab)
  rw [hFeq] at hFlabel'
  have hTp' : Tp.data = F ∧ Tp.IsLegal G.strong.bound ∧ Tp.Exact G.strong.bound :=
    ⟨hTpD, hTpL, hTpE⟩
  exact IterState.step_ledgerStep hG hp hqpos hat hFlabel' hTp' hrecI hrecJ

/-- A BFS leaf step preserves every invariant and takes a ledger step:
the mirror of `IterState.leafStep_of_leafStep`. -/
theorem IterState.leafStep_of_bfsLeafStep {G G₂ : IterState} (hG : G.Inv)
    (hstep : IterState.BfsLeafStep G G₂) :
    PlayState.LedgerStep G.play G₂.play ∧ G₂.Inv := by
  obtain ⟨p, n, nq, hp, hqpos, _hdes, hat, hnq, rfl⟩ := hstep
  exact IterState.leafStep_ledgerStep hG hp hqpos hat hnq

/-- A BFS focus step of the three-tree iteration preserves the
three-tree invariants: the mirror of `ThreeIterState.stepFocus_threeInv`. -/
theorem ThreeIterState.stepFocus_threeInv_bfs {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound}
    (hstep : IterState.BfsStep (G.trees t) ((G.trees t).step p F Tp nq Xi Xj)) :
    (G.stepFocus t p F Tp nq Xi Xj hG hT).ThreeInv := by
  have hInvT : ((G.trees t).step p F Tp nq Xi Xj).Inv :=
    (IterState.step_of_bfsStep (hG.1 t) hstep).2
  refine ⟨?_, ?_⟩
  · intro i
    show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).Inv
    by_cases hi : i = t
    · subst i
      simp only [ThreeIterState.stepFocusTrees, if_true]
      refine IterState.syncTwoRounds_inv _ _ _ _ _ _ hInvT ?_
      rw [IterState.step_bound, G.hbound t 0, FocusStep.roundI_max',
        FocusStep.roundJ_max', max_self]
    · simp only [ThreeIterState.stepFocusTrees, hi, if_false]
      refine IterState.syncTwoRounds_inv _ _ _ _ _ _ (hG.1 i) ?_
      rw [FocusStep.roundI_max', FocusStep.roundJ_max', max_self, G.hbound i 0]
      exact Nat.le_max_left _ _
  · intro i
    show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).strong.PlayBounded
    by_cases hi : i = t
    · subst i
      simp only [ThreeIterState.stepFocusTrees, if_true]
      exact IterState.syncTwoRounds_playBounded _ _ _ _ _ _
    · simp only [ThreeIterState.stepFocusTrees, hi, if_false]
      exact IterState.syncTwoRounds_playBounded _ _ _ _ _ _

/-- A BFS leaf step of the three-tree iteration preserves the
three-tree invariants: the mirror of `ThreeIterState.stepLeaf_threeInv`. -/
theorem ThreeIterState.stepLeaf_threeInv_bfs {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n}
    (hstep : IterState.BfsLeafStep (G.trees t) ((G.trees t).leafStep p n nq)) :
    (G.stepLeaf t p n nq hG hfresh).ThreeInv := by
  have hInvT : ((G.trees t).leafStep p n nq).Inv :=
    (IterState.leafStep_of_bfsLeafStep (hG.1 t) hstep).2
  refine ⟨?_, ?_⟩
  · intro i
    show (G.stepLeafTrees t p n nq hG hfresh i).Inv
    by_cases hi : i = t
    · subst i
      simp only [ThreeIterState.stepLeafTrees, if_true]
      refine IterState.syncTwoRounds_inv _ _ _ _ _ _ hInvT ?_
      rw [IterState.leafStep_bound, G.hbound t 0, SimLabel.leafLabel_commonMax,
        leafRound_max', max_self]
    · simp only [ThreeIterState.stepLeafTrees, hi, if_false]
      refine IterState.syncTwoRounds_inv _ _ _ _ _ _ (hG.1 i) ?_
      rw [leafRound_max', max_self, G.hbound i 0]
      exact Nat.le_max_left _ _
  · intro i
    show (G.stepLeafTrees t p n nq hG hfresh i).strong.PlayBounded
    by_cases hi : i = t
    · subst i
      simp only [ThreeIterState.stepLeafTrees, if_true]
      exact IterState.syncTwoRounds_playBounded _ _ _ _ _ _
    · simp only [ThreeIterState.stepLeafTrees, hi, if_false]
      exact IterState.syncTwoRounds_playBounded _ _ _ _ _ _

/-- One BFS table-driven focus step at tree `t`: the mirror of
`ThreeIterState.StepFocusTableAt`, with `BfsStep` in place of `Step`. -/
def ThreeIterState.BfsStepFocusTableAt (T : SigmaGenTable) (G G' : ThreeIterState)
    (t : Fin 3) : Prop :=
  ∃ p q F Tp nq Xi Xj, ∃ (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound),
    T.genData G t q = some F ∧ Tp.data = F ∧
    IterState.BfsStep (G.trees t) ((G.trees t).step p F Tp nq Xi Xj) ∧
    G' = G.stepFocus t p F Tp nq Xi Xj hG hT

/-- A BFS tree-indexed focus step preserves the three-tree invariants. -/
theorem ThreeIterState.bfsStepFocusTableAt_threeInv {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.BfsStepFocusTableAt T G G' t) : G'.ThreeInv := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  exact ThreeIterState.stepFocus_threeInv_bfs hstep

/-- A BFS tree-indexed focus step keeps the table of every tree. -/
theorem ThreeIterState.bfsStepFocusTableAt_tab {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.BfsStepFocusTableAt T G G' t) (i : Fin 3) :
    (G'.trees i).tab = (G.trees i).tab := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  exact ThreeIterState.stepFocus_tab_all G t p F Tp nq Xi Xj hG hT i

/-- A BFS tree-indexed focus step keeps every pair play following the
table's σ, with no separation hypothesis: the generated data is
σ-compatible by construction. -/
theorem ThreeIterState.bfsStepFocusTableAt_follows {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.BfsStepFocusTableAt T G G' t)
    (hfol : ∀ k, GamePlay.Follows T.σ (G.plays k)) :
    ∀ k, GamePlay.Follows T.σ (G'.plays k) := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  exact ThreeIterState.stepFocusTable_follows hgen hdata hfol

/-- A BFS tree-indexed focus step appends one round to each of the two
pair plays through `t` and leaves the third play untouched. -/
theorem ThreeIterState.bfsStepFocusTableAt_plays_length {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.BfsStepFocusTableAt T G G' t) (k : Fin 3) :
    (G'.plays k).length =
      (G.plays k).length +
        (if k = treeGamePair t 0 ∨ k = treeGamePair t 1 then 1 else 0) := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  rw [ThreeIterState.stepFocus_plays]
  by_cases hk1 : k = treeGamePair t 0
  · rw [if_pos hk1, if_pos (Or.inl hk1)]
    simp
  · by_cases hk2 : k = treeGamePair t 1
    · rw [if_neg hk1, if_pos hk2, if_pos (Or.inr hk2)]
      simp
    · rw [if_neg hk1, if_neg hk2, if_neg (not_or.mpr ⟨hk1, hk2⟩)]
      simp

/-- One BFS fixed-table leaf step at tree `t`: the mirror of
`ThreeIterState.StepLeafAt`, with `BfsLeafStep` in place of `LeafStep`. -/
def ThreeIterState.BfsStepLeafAt (G G' : ThreeIterState) (t : Fin 3) : Prop :=
  ∃ p n nq, ∃ (hG : G.ThreeInv) (hfresh : G.bound < n),
    IterState.BfsLeafStep (G.trees t) ((G.trees t).leafStep p n nq) ∧
    G' = G.stepLeaf t p n nq hG hfresh

/-- A BFS tree-indexed fixed-table leaf step preserves the three-tree
invariants. -/
theorem ThreeIterState.bfsStepLeafAt_threeInv {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.BfsStepLeafAt G G' t) : G'.ThreeInv := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  exact ThreeIterState.stepLeaf_threeInv_bfs hstep

/-- A BFS tree-indexed fixed-table leaf step keeps the ambient tree of
every tree. -/
theorem ThreeIterState.bfsStepLeafAt_region_tree {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.BfsStepLeafAt G G' t) (i : Fin 3) :
    (G'.trees i).region.tree = (G.trees i).region.tree := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  exact ThreeIterState.stepLeaf_region_tree G t p n nq hG hfresh i

/-- A BFS tree-indexed fixed-table leaf step keeps the fundamental sequence
of every tree. -/
theorem ThreeIterState.bfsStepLeafAt_fund {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.BfsStepLeafAt G G' t) (i : Fin 3) :
    (G'.trees i).fund = (G.trees i).fund := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  exact ThreeIterState.stepLeaf_fund G t p n nq hG hfresh i

/-- A BFS tree-indexed fixed-table leaf step appends one round to each
of the two pair plays through `t` and leaves the third play untouched. -/
theorem ThreeIterState.bfsStepLeafAt_plays_length {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.BfsStepLeafAt G G' t) (k : Fin 3) :
    (G'.plays k).length =
      (G.plays k).length +
        (if k = treeGamePair t 0 ∨ k = treeGamePair t 1 then 1 else 0) := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  rw [ThreeIterState.stepLeaf_plays]
  by_cases hk1 : k = treeGamePair t 0
  · rw [if_pos hk1, if_pos (Or.inl hk1)]
    simp
  · by_cases hk2 : k = treeGamePair t 1
    · rw [if_neg hk1, if_pos hk2, if_pos (Or.inr hk2)]
      simp
    · rw [if_neg hk1, if_neg hk2, if_neg (not_or.mpr ⟨hk1, hk2⟩)]
      simp

/-- A BFS tree-indexed fixed-table leaf step keeps every pair play
σ-following, when σ prescribes the silent move `(false, 0)` on the
two pair prefixes through the stepping tree. -/
theorem ThreeIterState.bfsStepLeafAt_follows {σ : ArchitectStrategy}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.BfsStepLeafAt G G' t)
    (hfol : ∀ k, GamePlay.Follows σ (G.plays k))
    (hleaf : σ (G.plays (treeGamePair t 0)) = (false, 0) ∧
      σ (G.plays (treeGamePair t 1)) = (false, 0)) :
    ∀ k, GamePlay.Follows σ (G'.plays k) := by
  obtain ⟨p, n, nq, hG, hfresh, hstep, rfl⟩ := h
  exact ThreeIterState.stepLeaf_follows hfol hleaf

/-- One BFS table step of the three-tree iteration at a specified tree
`t`: the mirror of `ThreeIterState.TableStepAt` — a focus step keeps
the table, a leaf step refines its σ to stay silent at the two pair
prefixes through `t`. -/
def ThreeIterState.BfsTableStepAt (T T' : SigmaGenTable) (G G' : ThreeIterState)
    (t : Fin 3) : Prop :=
  (T' = T ∧ ThreeIterState.BfsStepFocusTableAt T G G' t) ∨
  ∃ p n nq, ∃ (hG : G.ThreeInv) (hfresh : G.bound < n),
    T' = ⟨T.σ.refineSilent (G.plays (treeGamePair t 0))
      (G.plays (treeGamePair t 1)), T.tab⟩ ∧
    IterState.BfsLeafStep (G.trees t) ((G.trees t).leafStep p n nq) ∧
    G' = G.stepLeaf t p n nq hG hfresh

/-- A BFS tree-indexed table step preserves the three-tree invariants. -/
theorem ThreeIterState.bfsTableStepAt_threeInv {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.BfsTableStepAt T T' G G' t) : G'.ThreeInv := by
  rcases h with ⟨rfl, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hstep, rfl⟩
  · exact ThreeIterState.bfsStepFocusTableAt_threeInv hfocus
  · exact ThreeIterState.stepLeaf_threeInv_bfs hstep

/-- A BFS tree-indexed table step keeps every pair play following the
(possibly refined) table's σ, when the plays follow the old σ and
the state is separated. -/
theorem ThreeIterState.bfsTableStepAt_follows {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.BfsTableStepAt T T' G G' t)
    (hfol : ∀ k, GamePlay.Follows T.σ (G.plays k)) (hsep : G.Separated) :
    ∀ k, GamePlay.Follows T'.σ (G'.plays k) := by
  rcases h with ⟨rfl, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hstep, rfl⟩
  · exact ThreeIterState.bfsStepFocusTableAt_follows hfocus hfol
  · subst hT'
    exact ThreeIterState.stepLeafRefined_follows hfol (hsep t)

/-- A BFS tree-indexed table step keeps the table of every tree. -/
theorem ThreeIterState.bfsTableStepAt_tab {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.BfsTableStepAt T T' G G' t) (i : Fin 3) :
    (G'.trees i).tab = (G.trees i).tab := by
  rcases h with ⟨rfl, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hstep, rfl⟩
  · exact ThreeIterState.bfsStepFocusTableAt_tab hfocus i
  · exact ThreeIterState.stepLeaf_tab_all G t p n nq hG hfresh i

/-- A BFS tree-indexed table step appends one round to each of the two
pair plays through `t` and leaves the third play untouched, whether the
step is a focus step or a leaf step. -/
theorem ThreeIterState.bfsTableStepAt_plays_length {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.BfsTableStepAt T T' G G' t) (k : Fin 3) :
    (G'.plays k).length =
      (G.plays k).length +
        (if k = treeGamePair t 0 ∨ k = treeGamePair t 1 then 1 else 0) := by
  rcases h with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, -, hstep, rfl⟩
  · exact ThreeIterState.bfsStepFocusTableAt_plays_length hfocus k
  · rw [ThreeIterState.stepLeaf_plays]
    by_cases hk1 : k = treeGamePair t 0
    · rw [if_pos hk1, if_pos (Or.inl hk1)]
      simp
    · by_cases hk2 : k = treeGamePair t 1
      · rw [if_neg hk1, if_pos hk2, if_pos (Or.inr hk2)]
        simp
      · rw [if_neg hk1, if_neg hk2, if_neg (not_or.mpr ⟨hk1, hk2⟩)]
        simp

/-- One BFS balanced round of the three-tree iteration: three BFS table
steps, one per tree, in any order — the mirror of
`ThreeIterState.BalancedRound`, with at most one leaf step, and if
there is one, it is the FIRST step of the round. -/
def ThreeIterState.BfsBalancedRound (T T' : SigmaGenTable) (G G' : ThreeIterState) :
    Prop :=
  ∃ (t₁ t₂ t₃ : Fin 3) (T₁ T₂ : SigmaGenTable) (G₁ G₂ : ThreeIterState),
    t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
    ThreeIterState.BfsTableStepAt T T₁ G G₁ t₁ ∧
    (T₂ = T₁ ∧ ThreeIterState.BfsStepFocusTableAt T₁ G₁ G₂ t₂) ∧
    (T' = T₂ ∧ ThreeIterState.BfsStepFocusTableAt T₂ G₂ G' t₃)

/-- A BFS balanced round appends exactly two rounds to every pair play:
each play is touched by precisely the two steps of its two trees. -/
theorem ThreeIterState.bfsBalancedRound_plays_length {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsBalancedRound T T' G G')
    (k : Fin 3) :
    (G'.plays k).length = (G.plays k).length + 2 := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, h₁₂, h₁₃, h₂₃, hstep₁, ⟨rfl, hstep₂⟩,
    ⟨rfl, hstep₃⟩⟩ := h
  rw [ThreeIterState.bfsStepFocusTableAt_plays_length hstep₃,
    ThreeIterState.bfsStepFocusTableAt_plays_length hstep₂,
    ThreeIterState.bfsTableStepAt_plays_length hstep₁]
  have hcount := touched_count_eq_two h₁₂ h₁₃ h₂₃ k
  omega

/-- A BFS balanced round preserves the three-tree invariants. -/
theorem ThreeIterState.bfsBalancedRound_threeInv {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsBalancedRound T T' G G') :
    G'.ThreeInv := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, -, -, -, hstep₁, ⟨rfl, hstep₂⟩,
    ⟨rfl, hstep₃⟩⟩ := h
  exact ThreeIterState.bfsStepFocusTableAt_threeInv hstep₃

/-- A BFS balanced round preserves equal pair-play lengths. -/
theorem ThreeIterState.bfsBalancedRound_length_eq {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsBalancedRound T T' G G')
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    ∀ k₁ k₂ : Fin 3, (G'.plays k₁).length = (G'.plays k₂).length := by
  intro k₁ k₂
  rw [ThreeIterState.bfsBalancedRound_plays_length h,
    ThreeIterState.bfsBalancedRound_plays_length h, hlen k₁ k₂]

/-- A BFS balanced round ends separated, when it starts with equal
pair-play lengths: equal lengths are preserved, and equal lengths
give separation. -/
theorem ThreeIterState.bfsBalancedRound_separated {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsBalancedRound T T' G G')
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    G'.Separated :=
  ThreeIterState.prefix_sep_of_plays_length_eq
    (ThreeIterState.bfsBalancedRound_length_eq h hlen)

/-- A BFS balanced round keeps every pair play following the (possibly
refined) table's σ, when the plays follow the old σ and the round
starts separated. -/
theorem ThreeIterState.bfsBalancedRound_follows {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsBalancedRound T T' G G')
    (hfol : ∀ k, GamePlay.Follows T.σ (G.plays k)) (hsep : G.Separated) :
    ∀ k, GamePlay.Follows T'.σ (G'.plays k) := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, -, -, -, hstep₁, ⟨rfl, hstep₂⟩,
    ⟨rfl, hstep₃⟩⟩ := h
  exact ThreeIterState.bfsStepFocusTableAt_follows hstep₃
    (ThreeIterState.bfsStepFocusTableAt_follows hstep₂
      (ThreeIterState.bfsTableStepAt_follows hstep₁ hfol hsep))

/-- A BFS balanced round keeps the table of every tree. -/
theorem ThreeIterState.bfsBalancedRound_tab {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsBalancedRound T T' G G') (i : Fin 3) :
    (G'.trees i).tab = (G.trees i).tab := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, -, -, -, hstep₁, ⟨rfl, hstep₂⟩, ⟨rfl, hstep₃⟩⟩ := h
  rw [ThreeIterState.bfsStepFocusTableAt_tab hstep₃,
    ThreeIterState.bfsStepFocusTableAt_tab hstep₂,
    ThreeIterState.bfsTableStepAt_tab hstep₁]

/-- One BFS leaf round of the three-tree iteration: the mirror of
`ThreeIterState.LeafRound`, with `BfsStepLeafAt` in place of
`StepLeafAt`. -/
def ThreeIterState.BfsLeafRound (T T' : SigmaGenTable) (G G' : ThreeIterState) :
    Prop :=
  ∃ (t₁ t₂ t₃ : Fin 3) (G₁ G₂ : ThreeIterState),
    t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
    T' = ⟨T.σ.refineSilentLeaf (fun k => G.plays k), T.tab⟩ ∧
    ThreeIterState.BfsStepLeafAt G G₁ t₁ ∧
    ThreeIterState.BfsStepLeafAt G₁ G₂ t₂ ∧
    ThreeIterState.BfsStepLeafAt G₂ G' t₃

/-- A BFS leaf round appends exactly two rounds to every pair play: each
play is touched by precisely the two leaf steps of its two trees. -/
theorem ThreeIterState.bfsLeafRound_plays_length {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsLeafRound T T' G G')
    (k : Fin 3) :
    (G'.plays k).length = (G.plays k).length + 2 := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, h₁₂, h₁₃, h₂₃, hT', hstep₁, hstep₂, hstep₃⟩ := h
  rw [ThreeIterState.bfsStepLeafAt_plays_length hstep₃,
    ThreeIterState.bfsStepLeafAt_plays_length hstep₂,
    ThreeIterState.bfsStepLeafAt_plays_length hstep₁]
  have hcount := touched_count_eq_two h₁₂ h₁₃ h₂₃ k
  omega

/-- A BFS leaf round preserves the three-tree invariants. -/
theorem ThreeIterState.bfsLeafRound_threeInv {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsLeafRound T T' G G') :
    G'.ThreeInv := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, -, -, -, -, hstep₁, hstep₂, hstep₃⟩ := h
  exact ThreeIterState.bfsStepLeafAt_threeInv hstep₃

/-- A BFS leaf round keeps the ambient tree of every tree. -/
theorem ThreeIterState.bfsLeafRound_region_tree {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsLeafRound T T' G G') (i : Fin 3) :
    (G'.trees i).region.tree = (G.trees i).region.tree := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, -, -, -, -, hstep₁, hstep₂, hstep₃⟩ := h
  rw [ThreeIterState.bfsStepLeafAt_region_tree hstep₃,
    ThreeIterState.bfsStepLeafAt_region_tree hstep₂,
    ThreeIterState.bfsStepLeafAt_region_tree hstep₁]

/-- A BFS leaf round keeps the fundamental sequence of every tree. -/
theorem ThreeIterState.bfsLeafRound_fund {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsLeafRound T T' G G') (i : Fin 3) :
    (G'.trees i).fund = (G.trees i).fund := by
  obtain ⟨t₁, t₂, t₃, G₁, G₂, -, -, -, -, hstep₁, hstep₂, hstep₃⟩ := h
  rw [ThreeIterState.bfsStepLeafAt_fund hstep₃,
    ThreeIterState.bfsStepLeafAt_fund hstep₂,
    ThreeIterState.bfsStepLeafAt_fund hstep₁]

/-- One BFS mixed round of the three-tree iteration: a BFS balanced
round or a BFS leaf round. -/
def ThreeIterState.BfsMixedRound (T T' : SigmaGenTable) (G G' : ThreeIterState) :
    Prop :=
  ThreeIterState.BfsBalancedRound T T' G G' ∨ ThreeIterState.BfsLeafRound T T' G G'

/-- A BFS mixed round appends exactly two rounds to every pair play. -/
theorem ThreeIterState.bfsMixedRound_plays_length {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsMixedRound T T' G G')
    (k : Fin 3) :
    (G'.plays k).length = (G.plays k).length + 2 := by
  rcases h with hbal | hleaf
  · exact ThreeIterState.bfsBalancedRound_plays_length hbal k
  · exact ThreeIterState.bfsLeafRound_plays_length hleaf k

/-- A BFS mixed round preserves the three-tree invariants. -/
theorem ThreeIterState.bfsMixedRound_threeInv {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsMixedRound T T' G G') :
    G'.ThreeInv := by
  rcases h with hbal | hleaf
  · exact ThreeIterState.bfsBalancedRound_threeInv hbal
  · exact ThreeIterState.bfsLeafRound_threeInv hleaf

/-- A BFS mixed round preserves equal pair-play lengths. -/
theorem ThreeIterState.bfsMixedRound_length_eq {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsMixedRound T T' G G')
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    ∀ k₁ k₂ : Fin 3, (G'.plays k₁).length = (G'.plays k₂).length := by
  intro k₁ k₂
  rw [ThreeIterState.bfsMixedRound_plays_length h,
    ThreeIterState.bfsMixedRound_plays_length h, hlen k₁ k₂]

/-- A BFS mixed round ends separated, when it starts with equal
pair-play lengths. -/
theorem ThreeIterState.bfsMixedRound_separated {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsMixedRound T T' G G')
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    G'.Separated :=
  ThreeIterState.prefix_sep_of_plays_length_eq
    (ThreeIterState.bfsMixedRound_length_eq h hlen)

/-- The BFS mixed-round relation on table/state pairs, for chaining. -/
abbrev ThreeIterState.BfsMixedRoundPair (X Y : SigmaGenTable × ThreeIterState) :
    Prop :=
  ThreeIterState.BfsMixedRound X.1 Y.1 X.2 Y.2

/-- A BFS mixed chain of the three-tree iteration: a (possibly empty)
sequence of BFS mixed rounds. The (C) E3 family is realised as such a
chain — 11 BFS balanced rounds followed by 189 BFS leaf rounds — and
the assembly consumes it through the counted form below. -/
abbrev ThreeIterState.BfsMixedChain (T T' : SigmaGenTable) (G G' : ThreeIterState) :
    Prop :=
  Relation.ReflTransGen ThreeIterState.BfsMixedRoundPair (T, G) (T', G')

/-- A BFS mixed chain preserves the three-tree invariants (the initial
state's invariants are the only input; every step carries its own
`ThreeInv` hypothesis internally). Proved on pair variables so the
`ReflTransGen` induction sees a variable index. -/
theorem ThreeIterState.bfsMixedChain_threeInv_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.BfsMixedRoundPair X Y)
    (hG : X.2.ThreeInv) : Y.2.ThreeInv := by
  induction h with
  | refl => exact hG
  | tail _ hstep _ => exact ThreeIterState.bfsMixedRound_threeInv hstep

theorem ThreeIterState.bfsMixedChain_threeInv {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsMixedChain T T' G G')
    (hG : G.ThreeInv) : G'.ThreeInv :=
  ThreeIterState.bfsMixedChain_threeInv_aux h hG

/-- A BFS mixed chain preserves equal pair-play lengths. Proved on pair
variables so the `ReflTransGen` induction sees a variable index. -/
theorem ThreeIterState.bfsMixedChain_length_eq_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.BfsMixedRoundPair X Y)
    (hlen : ∀ k₁ k₂ : Fin 3, (X.2.plays k₁).length = (X.2.plays k₂).length) :
    ∀ k₁ k₂ : Fin 3, (Y.2.plays k₁).length = (Y.2.plays k₂).length := by
  induction h with
  | refl => exact hlen
  | tail _ hstep ih => exact ThreeIterState.bfsMixedRound_length_eq hstep ih

theorem ThreeIterState.bfsMixedChain_length_eq {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsMixedChain T T' G G')
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    ∀ k₁ k₂ : Fin 3, (G'.plays k₁).length = (G'.plays k₂).length :=
  ThreeIterState.bfsMixedChain_length_eq_aux h hlen

/-- Every round boundary along a BFS mixed chain is separated, when the
chain starts with equal pair-play lengths. -/
theorem ThreeIterState.bfsMixedChain_separated {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsMixedChain T T' G G')
    (hlen : ∀ k₁ k₂ : Fin 3, (G.plays k₁).length = (G.plays k₂).length) :
    G'.Separated :=
  ThreeIterState.prefix_sep_of_plays_length_eq
    (ThreeIterState.bfsMixedChain_length_eq h hlen)

/-- A counted BFS mixed chain: `b` BFS balanced rounds and `l` BFS leaf
rounds. The E3 target count is `b = 11`, `l = 189`. -/
inductive ThreeIterState.BfsMixedChainCounted :
    ℕ → ℕ → SigmaGenTable → SigmaGenTable → ThreeIterState → ThreeIterState → Prop where
  | refl (T : SigmaGenTable) (G : ThreeIterState) :
      BfsMixedChainCounted 0 0 T T G G
  | balanced {b l : ℕ} {T T₁ T₂ : SigmaGenTable} {G G₁ G₂ : ThreeIterState} :
      BfsMixedChainCounted b l T T₁ G G₁ → ThreeIterState.BfsBalancedRound T₁ T₂ G₁ G₂ →
        BfsMixedChainCounted (b + 1) l T T₂ G G₂
  | leaf {b l : ℕ} {T T₁ T₂ : SigmaGenTable} {G G₁ G₂ : ThreeIterState} :
      BfsMixedChainCounted b l T T₁ G G₁ → ThreeIterState.BfsLeafRound T₁ T₂ G₁ G₂ →
        BfsMixedChainCounted b (l + 1) T T₂ G G₂

/-- Every counted BFS mixed chain is a BFS mixed chain. -/
theorem ThreeIterState.bfsMixedChainCounted_to_bfsMixedChain {b l : ℕ}
    {T T' : SigmaGenTable} {G G' : ThreeIterState}
    (h : ThreeIterState.BfsMixedChainCounted b l T T' G G') :
    ThreeIterState.BfsMixedChain T T' G G' := by
  induction h with
  | refl T G => exact Relation.ReflTransGen.refl
  | balanced hchain hround ih =>
    exact Relation.ReflTransGen.tail ih (Or.inl hround)
  | leaf hchain hround ih =>
    exact Relation.ReflTransGen.tail ih (Or.inr hround)

/-- Every BFS mixed chain is counted by some numbers of BFS balanced
and BFS leaf rounds. Proved on pair variables so the `ReflTransGen`
induction sees a variable index. -/
theorem ThreeIterState.bfsMixedChain_counted_aux
    {X Y : SigmaGenTable × ThreeIterState}
    (h : Relation.ReflTransGen ThreeIterState.BfsMixedRoundPair X Y) :
    ∃ b l, ThreeIterState.BfsMixedChainCounted b l X.1 Y.1 X.2 Y.2 := by
  induction h with
  | refl => exact ⟨0, 0, ThreeIterState.BfsMixedChainCounted.refl _ _⟩
  | tail hchain hstep ih =>
    obtain ⟨b, l, hcount⟩ := ih
    rcases hstep with hbal | hleaf
    · exact ⟨b + 1, l, ThreeIterState.BfsMixedChainCounted.balanced hcount hbal⟩
    · exact ⟨b, l + 1, ThreeIterState.BfsMixedChainCounted.leaf hcount hleaf⟩

/-- Every BFS mixed chain is counted by some numbers of BFS balanced
and BFS leaf rounds. -/
theorem ThreeIterState.bfsMixedChain_counted {T T' : SigmaGenTable}
    {G G' : ThreeIterState} (h : ThreeIterState.BfsMixedChain T T' G G') :
    ∃ b l, ThreeIterState.BfsMixedChainCounted b l T T' G G' :=
  ThreeIterState.bfsMixedChain_counted_aux h

end E3BfsSteps

section E3SecondRound

/-! The `[1]` focus-step lemma; the `[1]` API it uses lives in
`E3OneApi` above (needed earlier, by the round-1 extension). -/


/-- The focus step at `[1]` after round 1: the mirror of
`stepFocusTableAt_of_e3Tree` for the second top group, under BFS
designation. The state `G` is the post-round-1 state (created
`{[], [0]}`, next slot `1`, quota positive at `[]`); room is
`bound + 1 < 7 - t`, which holds at each tree's turn in round 2 when
the steps are applied in `bfsFam_round_order` order (tree 2, then 1,
then 0, with bounds 3, 4, 5 against `C = 5, 6, 7`). -/
theorem bfsStepFocusTableAt_of_e3Tree_one
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0]})
    (hns : (G.trees t).build.nextSlot [] = 1)
    (hquota : 0 < (G.trees t).build.quota [])
    (hdes : (G.trees t).build.IsBfsDesignated [1])
    (htab : (G.trees t).tab [1] = some (e3TripleDatumOne t))
    (hat : (G.trees t).region.tree.atPath [1] = some (e3TripleNodeOne t))
    (hroom : (G.trees t).strong.bound + 1 < 7 - t.val)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = 6 - t.val ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [] (sigmaGenData T.σ G t (e3TripleDatumOne t)) Tp
          (e3TripleNodeOne t) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumOne t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumOne t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumOne t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumOne t).pos.1 = e3TripleNodeOne t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeOne t).label = 2 := label_levelTwo _
  have hnq0 : (e3TripleNodeOne t).label ≠ 0 := by
    rw [hnqlab]
    exact two_ne_zero
  have hchild : (e3TripleNodeOne t).children.length = 7 - t.val :=
    e3TripleNodeOne_children_length t
  set F := sigmaGenData T.σ G t (e3TripleDatumOne t) with hFdef
  have hgen : T.genData G t [t.val, 1] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_one hTtab t
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeOne t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumOne t).label :=
    sigmaGenData_label _ _ _ _
  have h21 : (e3TripleNodeOne t).label = (1 : Ordinal.{0}) + 1 := by
    rw [hnqlab]
    norm_cast
  have hmemW : MemW fund ((1 : Ordinal.{0}) + 1) (e3TripleNodeOne t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h21, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeOne t).children.length := by
    rw [hFbA, hFbB, hchild]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumOne t } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumOne t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumOne t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumOne t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumOne t).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumOne t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeOne t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h21).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeOne t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h21).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [] F Tp (e3TripleNodeOne t) Xi Xj =
      (G.trees t).step [] (e3TripleDatumOne t) Tp₂ (e3TripleNodeOne t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  have hTpMax' : Tp.label.commonMax = 6 - t.val := by
    rw [hTpMax, hchild]
    omega
  refine ⟨Tp, hT, Xi, Xj, hTpMax', ?_⟩
  refine ⟨[], [t.val, 1], F, Tp, e3TripleNodeOne t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[], e3TripleDatumOne t, Tp₂, e3TripleNodeOne t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    exact Finset.mem_insert_self [] _
  · exact hquota
  · rw [hns, List.nil_append]
    exact hdes
  · rw [hns, List.nil_append]
    exact htab
  · exact hF₂legal
  · rw [hns, List.nil_append]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- The second balanced round at the E3 initial state, for any
bound-respecting σ with the σ-matched table: the three `[1]` focus
steps, in `bfsFam_round_order` application order for round 1 — tree
`2`, then `1`, then `0` (child counts `5, 6, 7` ascending) — so the
shared bound grows `3 → 4 → 5 → 6` and room holds at each step
(`bound + 1 < 7 - t`). The state is unfinished (tree `0`'s entries
are `[(2, 2), (2, 7)]`). This is round 2 of the E3 chain, verified
directly from round 1's extended conclusion. -/
theorem bfsBalancedRound_two
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      G₆.bound = 6 ∧
      (G₆.trees 0).play.entries = [(2, 2), (2, 7)] ∧
      ¬ G₆.Complete ∧
      ∀ t : Fin 3,
        (G₆.trees t).build =
          (((bfsTripleInitial fund hfund).trees t).build.create [] [0] (t.val + 2)).create
            [] [1] (7 - t.val) ∧
        (G₆.trees t).build.created = {[], [0], [1]} ∧
        (G₆.trees t).build.nextSlot [] = 2 ∧
        (G₆.trees t).build.quota [] = 0 ∧
        (G₆.trees t).build.nextSlot [0] = 0 ∧
        0 < (G₆.trees t).build.quota [0] ∧
        (G₆.trees t).tab [0, 0] = some (e3TripleDatumZeroZero t) ∧
        (G₆.trees t).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero t) ∧
        (G₆.trees t).fund = fund ∧
        (G₆.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  obtain ⟨T₁, G₃, hround₁, hb₃, hdes₃, hat₃, hunf₃, hent₃, hpost₃⟩ :=
    bfsBalancedRound_one hfund hTtab hσ
  have hround₁' := hround₁
  -- The table after round 1 is the original table (up to σ-refinement
  -- in the leaf case, which cannot occur at the initial state): read
  -- it off the round-1 witness.
  obtain ⟨t₁, t₂, t₃, U₁, U₂, G₁, G₂, -, -, -, hstep₁, hstep₂, hstep₃⟩ := hround₁
  have hU₂ : U₂ = U₁ := hstep₂.1
  have hT₁ : T₁ = U₂ := hstep₃.1
  rcases hstep₁ with ⟨hU₁T, hfocus₁⟩ | hleaf₁
  · have hT₁tab : T₁.tab = e3TripleTab := by
      rw [hT₁, hU₂, hU₁T]
      exact hTtab
    have hT₁σ : T₁.σ.BoundRespecting := by
      rw [hT₁, hU₂, hU₁T]
      exact hσ
    -- The table after round 1 is the original table, read off the
    -- round-1 witness step by step (there is no `balancedRound_tab`
    -- helper, and the leaf case of the first step is already
    -- discharged in this branch).
    have htabG₃ : ∀ i : Fin 3,
        (G₃.trees i).tab = ((bfsTripleInitial fund hfund).trees i).tab := by
      intro i
      obtain ⟨p₁, q₁, F₁, Tq₁, nq₁, Yi₁, Yj₁, hG₁', hT₁', -, -, -, hG₁def⟩ :=
        hfocus₁
      obtain ⟨p₂, q₂, F₂, Tq₂, nq₂, Yi₂, Yj₂, hG₂', hT₂', -, -, -, hG₂def⟩ :=
        hstep₂.2
      obtain ⟨p₃, q₃, F₃, Tq₃, nq₃, Yi₃, Yj₃, hG₃', hT₃', -, -, -, hG₃def⟩ :=
        hstep₃.2
      rw [hG₃def, ThreeIterState.stepFocus_tab_all, hG₂def,
        ThreeIterState.stepFocus_tab_all, hG₁def, ThreeIterState.stepFocus_tab_all]
    have htreeG₃ : ∀ i : Fin 3,
        (G₃.trees i).region.tree =
          ((bfsTripleInitial fund hfund).trees i).region.tree :=
      fun i => ThreeIterState.balancedRound_region_tree hround₁' i
    have hfG₃ : ∀ i : Fin 3,
        (G₃.trees i).fund = ((bfsTripleInitial fund hfund).trees i).fund :=
      fun i => ThreeIterState.balancedRound_fund hround₁' i
    have hG₃ : G₃.ThreeInv := ThreeIterState.balancedRound_threeInv hround₁'
    -- Step 1: tree 2 at `[1]` (bound 3, room `4 < 5`, `commonMax 4`).
    obtain ⟨hb₂, hcr₂, hns₂, hq₂, htab₂, hat₂, hf₂, htree₂⟩ := hpost₃ 2
    have hdes₂ : (G₃.trees 2).build.IsBfsDesignated [1] := by
      rw [hb₂]
      exact BuildState.isBfsDesignated_one_of_initial_two_gen _
        (bfsTripleInitial_trees_created hfund 2)
        (bfsTripleInitial_trees_nextSlot hfund 2)
        (bfsTripleInitial_trees_quota hfund 2)
    have hquota₂ : 0 < (G₃.trees 2).build.quota [] := by
      rw [hq₂]
      decide
    have hroom₂ : (G₃.trees 2).strong.bound + 1 < 7 - (2 : Fin 3).val := by
      have hbb : (G₃.trees 2).strong.bound = G₃.bound :=
        ThreeIterState.bound_eq G₃ 2
      rw [hbb, hb₃]
      decide
    obtain ⟨Tp₂, hT₂, Xi₂, Xj₂, hmax₂, hfs₂⟩ :=
      bfsStepFocusTableAt_of_e3Tree_one hfund hT₁tab hT₁σ hG₃ 2
        hcr₂ hns₂ hquota₂ hdes₂ htab₂ hat₂ hroom₂ hf₂
    set G₄ := G₃.stepFocus 2 []
        (sigmaGenData T₁.σ G₃ 2 (e3TripleDatumOne 2)) Tp₂
        (e3TripleNodeOne 2) Xi₂ Xj₂ hG₃ hT₂ with hG₄def
    have hG₄ : G₄.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₂
    have hb₄ : G₄.bound = 4 := by
      have h := ThreeIterState.stepFocus_bound G₃ 2 []
        (sigmaGenData T₁.σ G₃ 2 (e3TripleDatumOne 2)) Tp₂
        (e3TripleNodeOne 2) Xi₂ Xj₂ hG₃ hT₂
      rw [hb₃, hmax₂] at h
      exact h
    -- Step 2: tree 1 at `[1]` (bound 4, room `5 < 6`, `commonMax 5`).
    obtain ⟨hb₁, hcr₁, hns₁, hq₁, htab₁, hat₁, hf₁, htree₁⟩ := hpost₃ 1
    have hb₄₁ : (G₄.trees 1).build = (G₃.trees 1).build := by
      rw [hG₄def]
      exact ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 2)
    have hcr₄₁ : (G₄.trees 1).build.created = {[], [0]} := by
      rw [hb₄₁]
      exact hcr₁
    have hns₄₁ : (G₄.trees 1).build.nextSlot [] = 1 := by
      rw [hb₄₁]
      exact hns₁
    have hquota₄₁ : 0 < (G₄.trees 1).build.quota [] := by
      rw [hb₄₁, hq₁]
      decide
    have hdes₄₁ : (G₄.trees 1).build.IsBfsDesignated [1] := by
      rw [hb₄₁, hb₁]
      exact BuildState.isBfsDesignated_one_of_initial_two_gen _
        (bfsTripleInitial_trees_created hfund 1)
        (bfsTripleInitial_trees_nextSlot hfund 1)
        (bfsTripleInitial_trees_quota hfund 1)
    have htab₄₁ : (G₄.trees 1).tab [1] = some (e3TripleDatumOne 1) := by
      have htab : (G₄.trees 1).tab = (G₃.trees 1).tab := by
        rw [hG₄def]
        exact ThreeIterState.stepFocus_tab_all G₃ 2 []
          (sigmaGenData T₁.σ G₃ 2 (e3TripleDatumOne 2)) Tp₂
          (e3TripleNodeOne 2) Xi₂ Xj₂ hG₃ hT₂ 1
      rw [htab]
      exact htab₁
    have hat₄₁ : (G₄.trees 1).region.tree.atPath [1] =
        some (e3TripleNodeOne 1) := by
      have htree : (G₄.trees 1).region.tree = (G₃.trees 1).region.tree := by
        rw [hG₄def]
        exact ThreeIterState.stepFocus_region_tree G₃ 2 []
          (sigmaGenData T₁.σ G₃ 2 (e3TripleDatumOne 2)) Tp₂
          (e3TripleNodeOne 2) Xi₂ Xj₂ hG₃ hT₂ 1
      rw [htree]
      exact hat₁
    have hf₄₁ : (G₄.trees 1).fund = fund := by
      have hf : (G₄.trees 1).fund = (G₃.trees 1).fund := by
        rw [hG₄def]
        exact ThreeIterState.stepFocus_fund G₃ 2 []
          (sigmaGenData T₁.σ G₃ 2 (e3TripleDatumOne 2)) Tp₂
          (e3TripleNodeOne 2) Xi₂ Xj₂ hG₃ hT₂ 1
      rw [hf]
      exact hf₁
    have hroom₄₁ : (G₄.trees 1).strong.bound + 1 < 7 - (1 : Fin 3).val := by
      have hbb : (G₄.trees 1).strong.bound = G₄.bound :=
        ThreeIterState.bound_eq G₄ 1
      rw [hbb, hb₄]
      decide
    obtain ⟨Tp₁, hT₁, Xi₁, Xj₁, hmax₁, hfs₁⟩ :=
      bfsStepFocusTableAt_of_e3Tree_one hfund hT₁tab hT₁σ hG₄ 1
        hcr₄₁ hns₄₁ hquota₄₁ hdes₄₁ htab₄₁ hat₄₁ hroom₄₁ hf₄₁
    set G₅ := G₄.stepFocus 1 []
        (sigmaGenData T₁.σ G₄ 1 (e3TripleDatumOne 1)) Tp₁
        (e3TripleNodeOne 1) Xi₁ Xj₁ hG₄ hT₁ with hG₅def
    have hG₅ : G₅.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₁
    have hb₅ : G₅.bound = 5 := by
      have h := ThreeIterState.stepFocus_bound G₄ 1 []
        (sigmaGenData T₁.σ G₄ 1 (e3TripleDatumOne 1)) Tp₁
        (e3TripleNodeOne 1) Xi₁ Xj₁ hG₄ hT₁
      rw [hb₄, hmax₁] at h
      exact h
    -- Step 3: tree 0 at `[1]` (bound 5, room `6 < 7`, `commonMax 6`).
    obtain ⟨hb₀, hcr₀, hns₀, hq₀, htab₀, hat₀, hf₀, htree₀⟩ := hpost₃ 0
    have hb₅₀ : (G₅.trees 0).build = (G₃.trees 0).build := by
      rw [hG₅def]
      rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      rw [hG₄def]
      rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have hcr₅₀ : (G₅.trees 0).build.created = {[], [0]} := by
      rw [hb₅₀]
      exact hcr₀
    have hns₅₀ : (G₅.trees 0).build.nextSlot [] = 1 := by
      rw [hb₅₀]
      exact hns₀
    have hquota₅₀ : 0 < (G₅.trees 0).build.quota [] := by
      rw [hb₅₀, hq₀]
      decide
    have hdes₅₀ : (G₅.trees 0).build.IsBfsDesignated [1] := by
      rw [hb₅₀, hb₀]
      exact BuildState.isBfsDesignated_one_of_initial_two_gen _
        (bfsTripleInitial_trees_created hfund 0)
        (bfsTripleInitial_trees_nextSlot hfund 0)
        (bfsTripleInitial_trees_quota hfund 0)
    have htab₅₀ : (G₅.trees 0).tab [1] = some (e3TripleDatumOne 0) := by
      have htab : (G₅.trees 0).tab = (G₃.trees 0).tab := by
        rw [hG₅def]
        rw [ThreeIterState.stepFocus_tab_all G₄ 1 []
          (sigmaGenData T₁.σ G₄ 1 (e3TripleDatumOne 1)) Tp₁
          (e3TripleNodeOne 1) Xi₁ Xj₁ hG₄ hT₁ 0]
        rw [hG₄def]
        rw [ThreeIterState.stepFocus_tab_all G₃ 2 []
          (sigmaGenData T₁.σ G₃ 2 (e3TripleDatumOne 2)) Tp₂
          (e3TripleNodeOne 2) Xi₂ Xj₂ hG₃ hT₂ 0]
      rw [htab]
      exact htab₀
    have hat₅₀ : (G₅.trees 0).region.tree.atPath [1] =
        some (e3TripleNodeOne 0) := by
      have htree : (G₅.trees 0).region.tree = (G₃.trees 0).region.tree := by
        rw [hG₅def]
        rw [ThreeIterState.stepFocus_region_tree G₄ 1 []
          (sigmaGenData T₁.σ G₄ 1 (e3TripleDatumOne 1)) Tp₁
          (e3TripleNodeOne 1) Xi₁ Xj₁ hG₄ hT₁ 0]
        rw [hG₄def]
        rw [ThreeIterState.stepFocus_region_tree G₃ 2 []
          (sigmaGenData T₁.σ G₃ 2 (e3TripleDatumOne 2)) Tp₂
          (e3TripleNodeOne 2) Xi₂ Xj₂ hG₃ hT₂ 0]
      rw [htree]
      exact hat₀
    have hf₅₀ : (G₅.trees 0).fund = fund := by
      have hf : (G₅.trees 0).fund = (G₃.trees 0).fund := by
        rw [hG₅def]
        rw [ThreeIterState.stepFocus_fund G₄ 1 []
          (sigmaGenData T₁.σ G₄ 1 (e3TripleDatumOne 1)) Tp₁
          (e3TripleNodeOne 1) Xi₁ Xj₁ hG₄ hT₁ 0]
        rw [hG₄def]
        rw [ThreeIterState.stepFocus_fund G₃ 2 []
          (sigmaGenData T₁.σ G₃ 2 (e3TripleDatumOne 2)) Tp₂
          (e3TripleNodeOne 2) Xi₂ Xj₂ hG₃ hT₂ 0]
      rw [hf]
      exact hf₀
    have hroom₅₀ : (G₅.trees 0).strong.bound + 1 < 7 - (0 : Fin 3).val := by
      have hbb : (G₅.trees 0).strong.bound = G₅.bound :=
        ThreeIterState.bound_eq G₅ 0
      rw [hbb, hb₅]
      decide
    obtain ⟨Tp₀, hT₀, Xi₀, Xj₀, hmax₀, hfs₀⟩ :=
      bfsStepFocusTableAt_of_e3Tree_one hfund hT₁tab hT₁σ hG₅ 0
        hcr₅₀ hns₅₀ hquota₅₀ hdes₅₀ htab₅₀ hat₅₀ hroom₅₀ hf₅₀
    set G₆ := G₅.stepFocus 0 []
        (sigmaGenData T₁.σ G₅ 0 (e3TripleDatumOne 0)) Tp₀
        (e3TripleNodeOne 0) Xi₀ Xj₀ hG₅ hT₀ with hG₆def
    have hb₆ : G₆.bound = 6 := by
      have h := ThreeIterState.stepFocus_bound G₅ 0 []
        (sigmaGenData T₁.σ G₅ 0 (e3TripleDatumOne 0)) Tp₀
        (e3TripleNodeOne 0) Xi₀ Xj₀ hG₅ hT₀
      rw [hb₅, hmax₀] at h
      exact h
    -- Tree 0's entries after round 2: the round-1 step left
    -- `[(3, 1), (2, 2)]`; the round-2 step at `[1]` erases `(3, 1)`
    -- (quota `1 - 1 = 0`, so it leaves no `(3, 0)`) and books `(2, 7)`.
    have hent₅ : (G₅.trees 0).play.entries = [(3, 1), (2, 2)] := by
      rw [hG₅def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      rw [hG₄def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      exact hent₃
    have hlab₅ : (G₅.trees 0).region.labelAt [] = 3 := by
      have htree : (G₅.trees 0).region.tree =
          ((bfsTripleInitial fund hfund).trees 0).region.tree := by
        rw [hG₅def, ThreeIterState.stepFocus_region_tree, hG₄def,
          ThreeIterState.stepFocus_region_tree]
        exact htree₀
      rw [Region.labelAt_of_atPath (WTree.atPath_nil _), htree]
      exact label_levelThree _
    have hq₅₀ : (G₅.trees 0).build.quota [] = 1 := by
      rw [hb₅₀]
      exact hq₀
    have hentries₆ : (G₆.trees 0).play.entries = [(2, 2), (2, 7)] := by
      rw [hG₆def]
      rw [ThreeIterState.stepFocus_play_entries_of_eq]
      show ledgerStep (G₅.trees 0).play.entries
          ((G₅.trees 0).region.labelAt [])
          ((G₅.trees 0).build.quota [] - 1)
          (e3TripleNodeOne 0).children.length
          ((sigmaGenData T₁.σ G₅ 0 (e3TripleDatumOne 0)).label : Ordinal) =
        [(2, 2), (2, 7)]
      rw [hent₅, hlab₅, hq₅₀]
      have hchild : (e3TripleNodeOne (0 : Fin 3)).children.length = 7 := by
        simpa using e3TripleNodeOne_children_length (0 : Fin 3)
      have hFlab : (sigmaGenData T₁.σ G₅ 0 (e3TripleDatumOne 0)).label = 2 := by
        rw [sigmaGenData_label]
        rfl
      rw [hchild, hFlab]
      simp [ledgerStep]
    have hunf₆ : ¬ G₆.Complete := by
      intro hcomp
      have hunf : (G₆.trees 0).play.Unfinished :=
        ⟨(2, 2), by rw [hentries₆]; simp, by decide⟩
      exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
    -- Post-round-2 setup facts for round 3: each tree's build is its
    -- initial build with a `[0]` create (round 1) and a `[1]` create
    -- (round 2), so created is `{[], [0], [1]}`, the next slot at `[]`
    -- is `2`, quota `0` remains at `[]`, and `[0, 0]` is the next
    -- table / tree fact; the table, the ambient tree and the
    -- fundamental sequence are untouched by the six focus steps.
    have htabG₆ : ∀ t : Fin 3,
        (G₆.trees t).tab = ((bfsTripleInitial fund hfund).trees t).tab := by
      intro t
      rw [hG₆def, ThreeIterState.stepFocus_tab_all, hG₅def,
        ThreeIterState.stepFocus_tab_all, hG₄def, ThreeIterState.stepFocus_tab_all,
        htabG₃ t]
    have htreeG₆ : ∀ t : Fin 3,
        (G₆.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      rw [hG₆def, ThreeIterState.stepFocus_region_tree, hG₅def,
        ThreeIterState.stepFocus_region_tree, hG₄def,
        ThreeIterState.stepFocus_region_tree, htreeG₃ t]
    have hfG₆ : ∀ t : Fin 3,
        (G₆.trees t).fund = ((bfsTripleInitial fund hfund).trees t).fund := by
      intro t
      rw [hG₆def, ThreeIterState.stepFocus_fund, hG₅def,
        ThreeIterState.stepFocus_fund, hG₄def, ThreeIterState.stepFocus_fund,
        hfG₃ t]
    have hpost₆ : ∀ t : Fin 3,
        (G₆.trees t).build =
          (((bfsTripleInitial fund hfund).trees t).build.create [] [0] (t.val + 2)).create
            [] [1] (7 - t.val) ∧
        (G₆.trees t).build.created = {[], [0], [1]} ∧
        (G₆.trees t).build.nextSlot [] = 2 ∧
        (G₆.trees t).build.quota [] = 0 ∧
        (G₆.trees t).build.nextSlot [0] = 0 ∧
        0 < (G₆.trees t).build.quota [0] ∧
        (G₆.trees t).tab [0, 0] = some (e3TripleDatumZeroZero t) ∧
        (G₆.trees t).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero t) ∧
        (G₆.trees t).fund = fund ∧
        (G₆.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      have hb₆₂ : (G₆.trees 2).build =
          (((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
            ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val) := by
        have h1 : (G₆.trees 2).build = (G₄.trees 2).build := by
          rw [hG₆def]
          rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
          rw [hG₅def]
          rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
        have h2 : (G₄.trees 2).build =
            (G₃.trees 2).build.create [] [1] (7 - (2 : Fin 3).val) := by
          rw [hG₄def]
          rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
            hns₂, List.nil_append, e3TripleNodeOne_children_length]
        rw [h1, h2, hb₂]
      have hb₆₁ : (G₆.trees 1).build =
          (((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
            ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val) := by
        have h1 : (G₆.trees 1).build = (G₅.trees 1).build := by
          rw [hG₆def]
          rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
        have h2 : (G₅.trees 1).build =
            (G₃.trees 1).build.create [] [1] (7 - (1 : Fin 3).val) := by
          rw [hG₅def]
          rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
            hns₄₁, List.nil_append, e3TripleNodeOne_children_length, hb₄₁]
        rw [h1, h2, hb₁]
      have hb₆₀ : (G₆.trees 0).build =
          (((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
            ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val) := by
        have h2 : (G₆.trees 0).build =
            (G₅.trees 0).build.create [] [1] (7 - (0 : Fin 3).val) := by
          rw [hG₆def]
          rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
            hns₅₀, List.nil_append, e3TripleNodeOne_children_length]
        have h1 : (G₅.trees 0).build = (G₃.trees 0).build := by
          rw [hG₅def]
          rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
          rw [hG₄def]
          rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
        rw [h2, h1, hb₀]
      have hbuild₆ : (G₆.trees t).build =
          (((bfsTripleInitial fund hfund).trees t).build.create [] [0] (t.val + 2)).create
            [] [1] (7 - t.val) := by
        rcases fin_three_eq t with rfl | rfl | rfl
        · exact hb₆₀
        · exact hb₆₁
        · exact hb₆₂
      have hchild : ((bfsTripleInitial fund hfund).trees t).build.ChildrenInitial := by
        intro p k hmem j _
        rw [bfsTripleInitial_trees_created hfund t, Finset.mem_singleton] at hmem
        have hlen := congrArg List.length hmem
        simp at hlen
      have hcr₆ : (G₆.trees t).build.created = {[], [0], [1]} := by
        rw [hbuild₆]
        ext x
        simp only [BuildState.create_mem_created,
          bfsTripleInitial_trees_created hfund t, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
      have hnsR₆ : (G₆.trees t).build.nextSlot [] = 2 := by
        rw [hbuild₆]
        have h1 := BuildState.nextSlot_create_parent
          ((bfsTripleInitial fund hfund).trees t).build (p := []) (qq := t.val + 2)
          hchild
        rw [bfsTripleInitial_trees_nextSlot hfund t] at h1
        simp only [List.nil_append] at h1
        have hchild1 : (((bfsTripleInitial fund hfund).trees t).build.create [] [0]
            (t.val + 2)).ChildrenInitial := by
          have h := BuildState.create_childrenInitial
            ((bfsTripleInitial fund hfund).trees t).build (p := []) (qq := t.val + 2)
            hchild
          rw [bfsTripleInitial_trees_nextSlot hfund t] at h
          exact h
        have h2 := BuildState.nextSlot_create_parent
          (((bfsTripleInitial fund hfund).trees t).build.create [] [0] (t.val + 2))
          (p := []) (qq := 7 - t.val) hchild1
        rw [h1] at h2
        exact h2
      have hqR₆ : (G₆.trees t).build.quota [] = 0 := by
        rw [hbuild₆]
        have h1 := BuildState.create_quota_parent
          (B := ((bfsTripleInitial fund hfund).trees t).build) (p := []) (q := [0])
          (qq := t.val + 2) (by simp)
        have h2 := BuildState.create_quota_parent
          (B := ((bfsTripleInitial fund hfund).trees t).build.create [] [0] (t.val + 2))
          (p := []) (q := [1]) (qq := 7 - t.val) (by simp)
        rw [bfsTripleInitial_trees_quota hfund t] at h1
        rw [h2, h1]
      have hns0₆ : (G₆.trees t).build.nextSlot [0] = 0 := by
        show Nat.find (exists_missing_slot (G₆.trees t).build [0]) = 0
        rw [Nat.find_eq_iff]
        constructor
        · rw [hcr₆]
          decide
        · intro m hm
          omega
      have hq0₆ : 0 < (G₆.trees t).build.quota [0] := by
        rw [hbuild₆]
        have h1 : (((bfsTripleInitial fund hfund).trees t).build.create [] [0]
            (t.val + 2)).quota [0] = t.val + 2 := BuildState.create_quota_new
        have h2 := BuildState.create_quota_other
          (B := ((bfsTripleInitial fund hfund).trees t).build.create [] [0] (t.val + 2))
          (p := []) (q := [1]) (x := [0]) (qq := 7 - t.val) (by decide) (by decide)
        rw [h2, h1]
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hbuild₆
      · exact hcr₆
      · exact hnsR₆
      · exact hqR₆
      · exact hns0₆
      · exact hq0₆
      · rw [htabG₆ t]
        exact bfsTripleInitial_trees_tab_zero_zero hfund t
      · rw [htreeG₆ t]
        exact bfsTripleInitial_trees_atPath_zero_zero hfund t
      · rw [hfG₆ t]
        exact bfsTripleInitial_trees_fund hfund t
      · exact htreeG₆ t
    exact ⟨T₁, T₁, G₃, G₆, hround₁',
      ⟨2, 1, 0, T₁, T₁, G₄, G₅, by decide, by decide, by decide,
        Or.inl ⟨rfl, hfs₂⟩, ⟨rfl, hfs₁⟩, ⟨rfl, hfs₀⟩⟩,
      hb₆, hentries₆, hunf₆, hpost₆⟩
  · -- Round 1's first step cannot be a leaf step: at the initial
    -- state the designated position `[0]` holds a level-two node
    -- (label `2`), not a leaf node (label `0`).
    obtain ⟨p, n, nq, hG, hfresh, hT', hleaf, -⟩ := hleaf₁
    obtain ⟨p₂, n₂, nq₂, hp₂, hq₂, hdes₂, hat₂, hnq₂, -⟩ := hleaf
    have hp0 : p₂ = [] := by
      have hc := bfsTripleInitial_trees_created hfund t₁
      rw [hc, Finset.mem_singleton] at hp₂
      exact hp₂
    have hns0 : ((bfsTripleInitial fund hfund).trees t₁).build.nextSlot [] = 0 :=
      bfsTripleInitial_trees_nextSlot hfund t₁
    rw [hp0, hns0, List.nil_append] at hat₂
    have hat0 := bfsTripleInitial_trees_atPath_zero hfund t₁
    have heq : nq₂ = e3TripleNode t₁ := Option.some.inj (hat₂.symm.trans hat0)
    have hlab : (e3TripleNode t₁).label = 0 := by
      rw [← heq]
      exact congrArg WTree.label hnq₂
    have hlab2 : (e3TripleNode t₁).label = 2 := label_levelTwo _
    rw [hlab] at hlab2
    exact absurd hlab2 two_ne_zero.symm

end E3SecondRound

section E3ThirdRound

/-! The `[0, 0]` focus-step lemma; the `[0, 0]` API it uses lives in
`E3ZeroZeroApi` above (needed earlier, by the round-2 extension). -/

/-- The focus step at `[0, 0]` after round 2: the mirror of
`bfsStepFocusTableAt_of_e3Tree_one` for the first leaf list of group
`0`, under BFS designation. The state `G` is the post-round-2 state
(created `{[], [0], [1]}`, next slot `0` at `[0]`, quota positive at
`[0]`); room is `bound + 1 < (e3TripleNodeZeroZero t).children.length`
(`10, 8, 9` on trees `0, 1, 2`), which holds at each tree's turn in
round 3 when the steps are applied in `bfsFam_round_order` order
(tree 1, then 2, then 0, with bounds 6, 7, 8 against `C = 8, 9, 10`). -/
theorem bfsStepFocusTableAt_of_e3Tree_zero_zero
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1]})
    (hns : (G.trees t).build.nextSlot [0] = 0)
    (hquota : 0 < (G.trees t).build.quota [0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0])
    (htab : (G.trees t).tab [0, 0] = some (e3TripleDatumZeroZero t))
    (hat : (G.trees t).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero t))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeZeroZero t).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeZeroZero t).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [0] (sigmaGenData T.σ G t (e3TripleDatumZeroZero t)) Tp
          (e3TripleNodeZeroZero t) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumZeroZero t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumZeroZero t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumZeroZero t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumZeroZero t).pos.1 = e3TripleNodeZeroZero t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeZeroZero t).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeZeroZero t).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumZeroZero t) with hFdef
  have hgen : T.genData G t [t.val, 0, 0] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_zero_zero hTtab t
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeZeroZero t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumZeroZero t).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeZeroZero t).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeZeroZero t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeZeroZero t).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumZeroZero t } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumZeroZero t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumZeroZero t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumZeroZero t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumZeroZero t).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumZeroZero t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeZeroZero t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeZeroZero t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [0] F Tp (e3TripleNodeZeroZero t) Xi Xj =
      (G.trees t).step [0] (e3TripleDatumZeroZero t) Tp₂
        (e3TripleNodeZeroZero t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[0], [t.val, 0, 0], F, Tp, e3TripleNodeZeroZero t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[0], e3TripleDatumZeroZero t, Tp₂, e3TripleNodeZeroZero t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- The third balanced round at the E3 initial state, for any
bound-respecting σ with the σ-matched table: the three `[0, 0]` focus
steps, in `bfsFam_round_order` application order for round 2 — tree
`1`, then `2`, then `0` (child counts `8, 9, 10` ascending) — so the
shared bound grows `6 → 7 → 8 → 9` and room holds at each step
(`bound + 1 < 8, 9, 10`). The state is unfinished (tree `0`'s entries
are `[(2, 7), (2, 1), (1, 10)]`). This is round 3 of the E3 chain,
verified directly from round 2's extended conclusion. The conclusion
also carries the post-round-3 setup facts for round 4 (each tree's
build after the three creates, the created set, next slots and quotas,
and the `[0, 1]` table / tree facts). -/
theorem bfsBalancedRound_three
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      G₉.bound = 9 ∧
      (G₉.trees 0).play.entries = [(2, 7), (2, 1), (1, 10)] ∧
      ¬ G₉.Complete ∧
      ∀ t : Fin 3,
        (G₉.trees t).build =
          ((((bfsTripleInitial fund hfund).trees t).build.create [] [0] (t.val + 2)).create
            [] [1] (7 - t.val)).create [0] [0, 0]
            (e3TripleNodeZeroZero t).children.length ∧
        (G₉.trees t).build.created = {[], [0], [1], [0, 0]} ∧
        (G₉.trees t).build.nextSlot [] = 2 ∧
        (G₉.trees t).build.quota [] = 0 ∧
        (G₉.trees t).build.nextSlot [0] = 1 ∧
        0 < (G₉.trees t).build.quota [0] ∧
        (G₉.trees t).tab [0, 1] = some (e3TripleDatumZeroOne t) ∧
        (G₉.trees t).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne t) ∧
        (G₉.trees t).fund = fund ∧
        (G₉.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  obtain ⟨T₁, T₂, G₃, G₆, hround₁, hround₂, hb₆, hent₆, _, hpost₆⟩ :=
    bfsBalancedRound_two hfund hTtab hσ
  have hround₂' := hround₂
  have hround₁' := hround₁
  -- The table after round 1 is the original table (up to σ-refinement
  -- in the leaf case, which cannot occur at the initial state): read
  -- it off the round-1 witness.
  obtain ⟨t₁, _, _, U₁, U₂, _, _, _, _, _, hstep₁, hstep₂, hstep₃⟩ := hround₁
  have hU₂ : U₂ = U₁ := hstep₂.1
  have hT₁ : T₁ = U₂ := hstep₃.1
  rcases hstep₁ with ⟨hU₁T, -⟩ | hleaf₁
  · have hT₁tab : T₁.tab = e3TripleTab := by
      rw [hT₁, hU₂, hU₁T]
      exact hTtab
    have hT₁σ : T₁.σ.BoundRespecting := by
      rw [hT₁, hU₂, hU₁T]
      exact hσ
    have hG₆ : G₆.ThreeInv := ThreeIterState.bfsBalancedRound_threeInv hround₂'
    -- Step 1: tree 1 at `[0, 0]` (bound 6, room `7 < 8`, `commonMax 7`).
    obtain ⟨hb₁, hcr₁, hnsR₁, hqR₁, hns₁, hq₁, htab₁, hat₁, hf₁, htree₁⟩ :=
      hpost₆ 1
    have hdes₁ : (G₆.trees 1).build.IsBfsDesignated [0, 0] := by
      rw [hb₁]
      exact BuildState.isBfsDesignated_zero_zero_of_two_creates
        ((1 : Fin 3).val + 2) (7 - (1 : Fin 3).val) (by decide)
        (bfsTripleInitial_trees_created hfund 1)
        (bfsTripleInitial_trees_nextSlot hfund 1)
        (bfsTripleInitial_trees_quota hfund 1)
    have hroom₁ : (G₆.trees 1).strong.bound + 1 <
        (e3TripleNodeZeroZero 1).children.length := by
      have hbb : (G₆.trees 1).strong.bound = G₆.bound :=
        ThreeIterState.bound_eq G₆ 1
      rw [hbb, hb₆, e3TripleNodeZeroZero_children_length_one]
      decide
    obtain ⟨Tp₁, hTs₁, Xi₁, Xj₁, hmax₁, hfs₁⟩ :=
      bfsStepFocusTableAt_of_e3Tree_zero_zero hfund hT₁tab hT₁σ hG₆ 1
        hcr₁ hns₁ hq₁ hdes₁ htab₁ hat₁ hroom₁ hf₁
    set G₇ := G₆.stepFocus 1 [0]
        (sigmaGenData T₁.σ G₆ 1 (e3TripleDatumZeroZero 1)) Tp₁
        (e3TripleNodeZeroZero 1) Xi₁ Xj₁ hG₆ hTs₁ with hG₇def
    have hG₇ : G₇.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₁
    have hb₇ : G₇.bound = 7 := by
      have h := ThreeIterState.stepFocus_bound G₆ 1 [0]
        (sigmaGenData T₁.σ G₆ 1 (e3TripleDatumZeroZero 1)) Tp₁
        (e3TripleNodeZeroZero 1) Xi₁ Xj₁ hG₆ hTs₁
      rw [hb₆, hmax₁, e3TripleNodeZeroZero_children_length_one] at h
      exact h
    -- Step 2: tree 2 at `[0, 0]` (bound 7, room `8 < 9`, `commonMax 8`).
    obtain ⟨hb₂, hcr₂, hnsR₂, hqR₂, hns₂, hq₂, htab₂, hat₂, hf₂, htree₂⟩ :=
      hpost₆ 2
    have hb₇₂ : (G₇.trees 2).build = (G₆.trees 2).build := by
      rw [hG₇def]
      exact ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
    have hcr₇₂ : (G₇.trees 2).build.created = {[], [0], [1]} := by
      rw [hb₇₂]
      exact hcr₂
    have hns₇₂ : (G₇.trees 2).build.nextSlot [0] = 0 := by
      rw [hb₇₂]
      exact hns₂
    have hq₇₂ : 0 < (G₇.trees 2).build.quota [0] := by
      rw [hb₇₂]
      exact hq₂
    have hdes₇₂ : (G₇.trees 2).build.IsBfsDesignated [0, 0] := by
      rw [hb₇₂, hb₂]
      exact BuildState.isBfsDesignated_zero_zero_of_two_creates
        ((2 : Fin 3).val + 2) (7 - (2 : Fin 3).val) (by decide)
        (bfsTripleInitial_trees_created hfund 2)
        (bfsTripleInitial_trees_nextSlot hfund 2)
        (bfsTripleInitial_trees_quota hfund 2)
    have htab₇₂ : (G₇.trees 2).tab [0, 0] = some (e3TripleDatumZeroZero 2) := by
      have htab : (G₇.trees 2).tab = (G₆.trees 2).tab := by
        rw [hG₇def]
        exact ThreeIterState.stepFocus_tab_all G₆ 1 [0]
          (sigmaGenData T₁.σ G₆ 1 (e3TripleDatumZeroZero 1)) Tp₁
          (e3TripleNodeZeroZero 1) Xi₁ Xj₁ hG₆ hTs₁ 2
      rw [htab]
      exact htab₂
    have hat₇₂ : (G₇.trees 2).region.tree.atPath [0, 0] =
        some (e3TripleNodeZeroZero 2) := by
      have htree : (G₇.trees 2).region.tree = (G₆.trees 2).region.tree := by
        rw [hG₇def]
        exact ThreeIterState.stepFocus_region_tree G₆ 1 [0]
          (sigmaGenData T₁.σ G₆ 1 (e3TripleDatumZeroZero 1)) Tp₁
          (e3TripleNodeZeroZero 1) Xi₁ Xj₁ hG₆ hTs₁ 2
      rw [htree]
      exact hat₂
    have hf₇₂ : (G₇.trees 2).fund = fund := by
      have hf : (G₇.trees 2).fund = (G₆.trees 2).fund := by
        rw [hG₇def]
        exact ThreeIterState.stepFocus_fund G₆ 1 [0]
          (sigmaGenData T₁.σ G₆ 1 (e3TripleDatumZeroZero 1)) Tp₁
          (e3TripleNodeZeroZero 1) Xi₁ Xj₁ hG₆ hTs₁ 2
      rw [hf]
      exact hf₂
    have hroom₇₂ : (G₇.trees 2).strong.bound + 1 <
        (e3TripleNodeZeroZero 2).children.length := by
      have hbb : (G₇.trees 2).strong.bound = G₇.bound :=
        ThreeIterState.bound_eq G₇ 2
      rw [hbb, hb₇, e3TripleNodeZeroZero_children_length_two]
      decide
    obtain ⟨Tp₂, hTs₂, Xi₂, Xj₂, hmax₂, hfs₂⟩ :=
      bfsStepFocusTableAt_of_e3Tree_zero_zero hfund hT₁tab hT₁σ hG₇ 2
        hcr₇₂ hns₇₂ hq₇₂ hdes₇₂ htab₇₂ hat₇₂ hroom₇₂ hf₇₂
    set G₈ := G₇.stepFocus 2 [0]
        (sigmaGenData T₁.σ G₇ 2 (e3TripleDatumZeroZero 2)) Tp₂
        (e3TripleNodeZeroZero 2) Xi₂ Xj₂ hG₇ hTs₂ with hG₈def
    have hG₈ : G₈.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₂
    have hb₈ : G₈.bound = 8 := by
      have h := ThreeIterState.stepFocus_bound G₇ 2 [0]
        (sigmaGenData T₁.σ G₇ 2 (e3TripleDatumZeroZero 2)) Tp₂
        (e3TripleNodeZeroZero 2) Xi₂ Xj₂ hG₇ hTs₂
      rw [hb₇, hmax₂, e3TripleNodeZeroZero_children_length_two] at h
      exact h
    -- Step 3: tree 0 at `[0, 0]` (bound 8, room `9 < 10`, `commonMax 9`).
    obtain ⟨hb₀, hcr₀, hnsR₀, hqR₀, hns₀, hq₀, htab₀, hat₀, hf₀, htree₀⟩ :=
      hpost₆ 0
    have hb₈₀ : (G₈.trees 0).build = (G₆.trees 0).build := by
      rw [hG₈def]
      rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      rw [hG₇def]
      rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have hcr₈₀ : (G₈.trees 0).build.created = {[], [0], [1]} := by
      rw [hb₈₀]
      exact hcr₀
    have hns₈₀ : (G₈.trees 0).build.nextSlot [0] = 0 := by
      rw [hb₈₀]
      exact hns₀
    have hq₈₀ : 0 < (G₈.trees 0).build.quota [0] := by
      rw [hb₈₀]
      exact hq₀
    have hdes₈₀ : (G₈.trees 0).build.IsBfsDesignated [0, 0] := by
      rw [hb₈₀, hb₀]
      exact BuildState.isBfsDesignated_zero_zero_of_two_creates
        ((0 : Fin 3).val + 2) (7 - (0 : Fin 3).val) (by decide)
        (bfsTripleInitial_trees_created hfund 0)
        (bfsTripleInitial_trees_nextSlot hfund 0)
        (bfsTripleInitial_trees_quota hfund 0)
    have htab₈₀ : (G₈.trees 0).tab [0, 0] = some (e3TripleDatumZeroZero 0) := by
      have htab : (G₈.trees 0).tab = (G₆.trees 0).tab := by
        rw [hG₈def]
        rw [ThreeIterState.stepFocus_tab_all G₇ 2 [0]
          (sigmaGenData T₁.σ G₇ 2 (e3TripleDatumZeroZero 2)) Tp₂
          (e3TripleNodeZeroZero 2) Xi₂ Xj₂ hG₇ hTs₂ 0]
        rw [hG₇def]
        rw [ThreeIterState.stepFocus_tab_all G₆ 1 [0]
          (sigmaGenData T₁.σ G₆ 1 (e3TripleDatumZeroZero 1)) Tp₁
          (e3TripleNodeZeroZero 1) Xi₁ Xj₁ hG₆ hTs₁ 0]
      rw [htab]
      exact htab₀
    have hat₈₀ : (G₈.trees 0).region.tree.atPath [0, 0] =
        some (e3TripleNodeZeroZero 0) := by
      have htree : (G₈.trees 0).region.tree = (G₆.trees 0).region.tree := by
        rw [hG₈def]
        rw [ThreeIterState.stepFocus_region_tree G₇ 2 [0]
          (sigmaGenData T₁.σ G₇ 2 (e3TripleDatumZeroZero 2)) Tp₂
          (e3TripleNodeZeroZero 2) Xi₂ Xj₂ hG₇ hTs₂ 0]
        rw [hG₇def]
        rw [ThreeIterState.stepFocus_region_tree G₆ 1 [0]
          (sigmaGenData T₁.σ G₆ 1 (e3TripleDatumZeroZero 1)) Tp₁
          (e3TripleNodeZeroZero 1) Xi₁ Xj₁ hG₆ hTs₁ 0]
      rw [htree]
      exact hat₀
    have hf₈₀ : (G₈.trees 0).fund = fund := by
      have hf : (G₈.trees 0).fund = (G₆.trees 0).fund := by
        rw [hG₈def]
        rw [ThreeIterState.stepFocus_fund G₇ 2 [0]
          (sigmaGenData T₁.σ G₇ 2 (e3TripleDatumZeroZero 2)) Tp₂
          (e3TripleNodeZeroZero 2) Xi₂ Xj₂ hG₇ hTs₂ 0]
        rw [hG₇def]
        rw [ThreeIterState.stepFocus_fund G₆ 1 [0]
          (sigmaGenData T₁.σ G₆ 1 (e3TripleDatumZeroZero 1)) Tp₁
          (e3TripleNodeZeroZero 1) Xi₁ Xj₁ hG₆ hTs₁ 0]
      rw [hf]
      exact hf₀
    have hroom₈₀ : (G₈.trees 0).strong.bound + 1 <
        (e3TripleNodeZeroZero 0).children.length := by
      have hbb : (G₈.trees 0).strong.bound = G₈.bound :=
        ThreeIterState.bound_eq G₈ 0
      rw [hbb, hb₈, e3TripleNodeZeroZero_children_length_zero]
      decide
    obtain ⟨Tp₀, hTs₀, Xi₀, Xj₀, hmax₀, hfs₀⟩ :=
      bfsStepFocusTableAt_of_e3Tree_zero_zero hfund hT₁tab hT₁σ hG₈ 0
        hcr₈₀ hns₈₀ hq₈₀ hdes₈₀ htab₈₀ hat₈₀ hroom₈₀ hf₈₀
    set G₉ := G₈.stepFocus 0 [0]
        (sigmaGenData T₁.σ G₈ 0 (e3TripleDatumZeroZero 0)) Tp₀
        (e3TripleNodeZeroZero 0) Xi₀ Xj₀ hG₈ hTs₀ with hG₉def
    have hb₉ : G₉.bound = 9 := by
      have h := ThreeIterState.stepFocus_bound G₈ 0 [0]
        (sigmaGenData T₁.σ G₈ 0 (e3TripleDatumZeroZero 0)) Tp₀
        (e3TripleNodeZeroZero 0) Xi₀ Xj₀ hG₈ hTs₀
      rw [hb₈, hmax₀, e3TripleNodeZeroZero_children_length_zero] at h
      exact h
    -- Tree 0's entries after round 3: the round-2 step left
    -- `[(2, 2), (2, 7)]`; the round-3 step at `[0, 0]` (label `2` at
    -- `[0]`, `quota [0] = 2`) erases `(2, 2)` and books `(2, 1)` and
    -- `(1, 10)`.
    have hent₈ : (G₈.trees 0).play.entries = [(2, 2), (2, 7)] := by
      rw [hG₈def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      rw [hG₇def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      exact hent₆
    have hlab₈ : (G₈.trees 0).region.labelAt [0] = 2 := by
      have htree : (G₈.trees 0).region.tree =
          ((bfsTripleInitial fund hfund).trees 0).region.tree := by
        rw [hG₈def, ThreeIterState.stepFocus_region_tree, hG₇def,
          ThreeIterState.stepFocus_region_tree]
        exact htree₀
      have hat : (G₈.trees 0).region.tree.atPath [0] = some (e3TripleNode 0) := by
        rw [htree]
        exact bfsTripleInitial_trees_atPath_zero hfund 0
      rw [Region.labelAt_of_atPath hat]
      exact label_levelTwo _
    have hqval₈₀ : (G₈.trees 0).build.quota [0] = 2 := by
      have h1 : (((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).quota [0] = (0 : Fin 3).val + 2 :=
        BuildState.create_quota_new
      have h2 := BuildState.create_quota_other
        (B := ((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2))
        (p := []) (q := [1]) (x := [0]) (qq := 7 - (0 : Fin 3).val)
        (by decide) (by decide)
      rw [hb₈₀, hb₀, h2, h1]
      decide
    have hentries₉ : (G₉.trees 0).play.entries = [(2, 7), (2, 1), (1, 10)] := by
      rw [hG₉def]
      rw [ThreeIterState.stepFocus_play_entries_of_eq]
      show ledgerStep (G₈.trees 0).play.entries
          ((G₈.trees 0).region.labelAt [0])
          ((G₈.trees 0).build.quota [0] - 1)
          (e3TripleNodeZeroZero 0).children.length
          ((sigmaGenData T₁.σ G₈ 0 (e3TripleDatumZeroZero 0)).label : Ordinal) =
        [(2, 7), (2, 1), (1, 10)]
      rw [hent₈, hlab₈, hqval₈₀]
      have hchild : (e3TripleNodeZeroZero (0 : Fin 3)).children.length = 10 := by
        simpa using e3TripleNodeZeroZero_children_length_zero
      have hFlab : (sigmaGenData T₁.σ G₈ 0 (e3TripleDatumZeroZero 0)).label = 1 := by
        rw [sigmaGenData_label]
        rfl
      rw [hchild, hFlab]
      simp [ledgerStep]
    have hunf₉ : ¬ G₉.Complete := by
      intro hcomp
      have hunf : (G₉.trees 0).play.Unfinished :=
        ⟨(2, 7), by rw [hentries₉]; simp, by decide⟩
      exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
    -- Post-round-3 setup facts for round 4: each tree's build is its
    -- initial build with a `[0]` create (round 1), a `[1]` create
    -- (round 2) and a `[0, 0]` create (round 3), so created is
    -- `{[], [0], [1], [0, 0]}`, the next slot at `[]` is `2`, quota
    -- `0` remains at `[]`, the next slot at `[0]` is `1` with positive
    -- quota, and `[0, 1]` is the next table / tree fact; the table,
    -- the ambient tree and the fundamental sequence are untouched by
    -- the nine focus steps.
    have htabG₉ : ∀ t : Fin 3,
        (G₉.trees t).tab = ((bfsTripleInitial fund hfund).trees t).tab := by
      intro t
      rw [hG₉def, ThreeIterState.stepFocus_tab_all, hG₈def,
        ThreeIterState.stepFocus_tab_all, hG₇def, ThreeIterState.stepFocus_tab_all,
        ThreeIterState.bfsBalancedRound_tab hround₂',
        ThreeIterState.balancedRound_tab hround₁']
    have htreeG₉ : ∀ t : Fin 3,
        (G₉.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      obtain ⟨_, _, _, _, _, _, _, _, _, htree₆⟩ := hpost₆ t
      rw [hG₉def, ThreeIterState.stepFocus_region_tree, hG₈def,
        ThreeIterState.stepFocus_region_tree, hG₇def,
        ThreeIterState.stepFocus_region_tree, htree₆]
    have hfG₉ : ∀ t : Fin 3,
        (G₉.trees t).fund = ((bfsTripleInitial fund hfund).trees t).fund := by
      intro t
      obtain ⟨_, _, _, _, _, _, _, _, hf₆, _⟩ := hpost₆ t
      rw [hG₉def, ThreeIterState.stepFocus_fund, hG₈def,
        ThreeIterState.stepFocus_fund, hG₇def,
        ThreeIterState.stepFocus_fund, bfsTripleInitial_trees_fund hfund t]
      exact hf₆
    have hpost₉ : ∀ t : Fin 3,
        (G₉.trees t).build =
          ((((bfsTripleInitial fund hfund).trees t).build.create [] [0] (t.val + 2)).create
            [] [1] (7 - t.val)).create [0] [0, 0]
            (e3TripleNodeZeroZero t).children.length ∧
        (G₉.trees t).build.created = {[], [0], [1], [0, 0]} ∧
        (G₉.trees t).build.nextSlot [] = 2 ∧
        (G₉.trees t).build.quota [] = 0 ∧
        (G₉.trees t).build.nextSlot [0] = 1 ∧
        0 < (G₉.trees t).build.quota [0] ∧
        (G₉.trees t).tab [0, 1] = some (e3TripleDatumZeroOne t) ∧
        (G₉.trees t).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne t) ∧
        (G₉.trees t).fund = fund ∧
        (G₉.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      obtain ⟨hb₆, hcr₆, hnsR₆, hqR₆, hns0₆, hq0₆, htab₆, hat₆, hf₆, htree₆⟩ :=
        hpost₆ t
      have hb₉₂ : (G₉.trees 2).build =
          ((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
            ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create
            [0] [0, 0] (e3TripleNodeZeroZero 2).children.length := by
        have h1 : (G₉.trees 2).build = (G₈.trees 2).build := by
          rw [hG₉def]
          rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
        have h2 : (G₈.trees 2).build =
            (G₇.trees 2).build.create [0] [0, 0]
              (e3TripleNodeZeroZero 2).children.length := by
          rw [hG₈def]
          rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
            hns₇₂, List.cons_append, List.nil_append]
        have h3 : (G₇.trees 2).build = (G₆.trees 2).build := by
          rw [hG₇def]
          rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
        rw [h1, h2, h3, hb₂]
      have hb₉₁ : (G₉.trees 1).build =
          ((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
            ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create
            [0] [0, 0] (e3TripleNodeZeroZero 1).children.length := by
        have h1 : (G₉.trees 1).build = (G₈.trees 1).build := by
          rw [hG₉def]
          rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
        have h2 : (G₈.trees 1).build = (G₇.trees 1).build := by
          rw [hG₈def]
          rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
        have h3 : (G₇.trees 1).build =
            (G₆.trees 1).build.create [0] [0, 0]
              (e3TripleNodeZeroZero 1).children.length := by
          rw [hG₇def]
          rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
            hns₁, List.cons_append, List.nil_append]
        rw [h1, h2, h3, hb₁]
      have hb₉₀ : (G₉.trees 0).build =
          ((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
            ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create
            [0] [0, 0] (e3TripleNodeZeroZero 0).children.length := by
        have h1 : (G₉.trees 0).build =
            (G₈.trees 0).build.create [0] [0, 0]
              (e3TripleNodeZeroZero 0).children.length := by
          rw [hG₉def]
          rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
            hns₈₀, List.cons_append, List.nil_append]
        have h2 : (G₈.trees 0).build = (G₆.trees 0).build := by
          rw [hG₈def]
          rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
          rw [hG₇def]
          rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
        rw [h1, h2, hb₀]
      have hbuild₉ : (G₉.trees t).build =
          ((((bfsTripleInitial fund hfund).trees t).build.create [] [0] (t.val + 2)).create
            [] [1] (7 - t.val)).create [0] [0, 0]
            (e3TripleNodeZeroZero t).children.length := by
        rcases fin_three_eq t with rfl | rfl | rfl
        · exact hb₉₀
        · exact hb₉₁
        · exact hb₉₂
      have hcr₉ : (G₉.trees t).build.created = {[], [0], [1], [0, 0]} := by
        rw [hbuild₉]
        ext x
        simp only [BuildState.create_mem_created,
          bfsTripleInitial_trees_created hfund t, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
      have hnsR₉ : (G₉.trees t).build.nextSlot [] = 2 := by
        show Nat.find (exists_missing_slot (G₉.trees t).build []) = 2
        rw [Nat.find_eq_iff]
        constructor
        · rw [hcr₉]
          decide
        · intro m hm
          have hm01 : m = 0 ∨ m = 1 := by omega
          rcases hm01 with rfl | rfl <;> simp [hcr₉]
      have hqR₉ : (G₉.trees t).build.quota [] = 0 := by
        rw [hbuild₉]
        have h2 := BuildState.create_quota_other
          (B := (((bfsTripleInitial fund hfund).trees t).build.create [] [0]
            (t.val + 2)).create [] [1] (7 - t.val))
          (p := [0]) (q := [0, 0]) (x := []) (qq := (e3TripleNodeZeroZero t).children.length)
          (by decide) (by decide)
        rw [h2, ← hb₆]
        exact hqR₆
      have hns0₉ : (G₉.trees t).build.nextSlot [0] = 1 := by
        show Nat.find (exists_missing_slot (G₉.trees t).build [0]) = 1
        rw [Nat.find_eq_iff]
        constructor
        · rw [hcr₉]
          decide
        · intro m hm
          have hm0 : m = 0 := by omega
          subst hm0
          simp [hcr₉]
      have hqval₆ : (G₆.trees t).build.quota [0] = t.val + 2 := by
        have h1 : (((bfsTripleInitial fund hfund).trees t).build.create [] [0]
            (t.val + 2)).quota [0] = t.val + 2 :=
          BuildState.create_quota_new
        have h2 := BuildState.create_quota_other
          (B := ((bfsTripleInitial fund hfund).trees t).build.create [] [0] (t.val + 2))
          (p := []) (q := [1]) (x := [0]) (qq := 7 - t.val) (by decide) (by decide)
        rw [hb₆, h2, h1]
      have hq0₉ : 0 < (G₉.trees t).build.quota [0] := by
        rw [hbuild₉]
        have h1 := BuildState.create_quota_parent
          (B := (((bfsTripleInitial fund hfund).trees t).build.create [] [0]
            (t.val + 2)).create [] [1] (7 - t.val))
          (p := [0]) (q := [0, 0]) (qq := (e3TripleNodeZeroZero t).children.length)
          (by simp)
        rw [h1, ← hb₆, hqval₆]
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hbuild₉
      · exact hcr₉
      · exact hnsR₉
      · exact hqR₉
      · exact hns0₉
      · exact hq0₉
      · rw [htabG₉ t]
        exact bfsTripleInitial_trees_tab_zero_one hfund t
      · rw [htreeG₉ t]
        exact bfsTripleInitial_trees_atPath_zero_one hfund t
      · rw [hfG₉ t]
        exact bfsTripleInitial_trees_fund hfund t
      · exact htreeG₉ t
    exact ⟨T₁, T₂, G₃, G₆, G₉, hround₁', hround₂,
      ⟨1, 2, 0, T₁, T₁, G₇, G₈, by decide, by decide, by decide,
        Or.inl ⟨rfl, hfs₁⟩, ⟨rfl, hfs₂⟩, ⟨rfl, hfs₀⟩⟩,
      hb₉, hentries₉, hunf₉, hpost₉⟩
  · -- Round 1's first step cannot be a leaf step: at the initial
    -- state the designated position `[0]` holds a level-two node
    -- (label `2`), not a leaf node (label `0`).
    obtain ⟨p, n, nq, hG, hfresh, hT', hleaf, -⟩ := hleaf₁
    obtain ⟨p₂, n₂, nq₂, hp₂, hq₂, hdes₂, hat₂, hnq₂, -⟩ := hleaf
    have hp0 : p₂ = [] := by
      have hc := bfsTripleInitial_trees_created hfund t₁
      rw [hc, Finset.mem_singleton] at hp₂
      exact hp₂
    have hns0 : ((bfsTripleInitial fund hfund).trees t₁).build.nextSlot [] = 0 :=
      bfsTripleInitial_trees_nextSlot hfund t₁
    rw [hp0, hns0, List.nil_append] at hat₂
    have hat0 := bfsTripleInitial_trees_atPath_zero hfund t₁
    have heq : nq₂ = e3TripleNode t₁ := Option.some.inj (hat₂.symm.trans hat0)
    have hlab : (e3TripleNode t₁).label = 0 := by
      rw [← heq]
      exact congrArg WTree.label hnq₂
    have hlab2 : (e3TripleNode t₁).label = 2 := label_levelTwo _
    rw [hlab] at hlab2
    exact absurd hlab2 two_ne_zero.symm

end E3ThirdRound

section E3FourthRound

/-! The `[0, 1]` focus-step lemma; the `[0, 1]` API it uses lives in
`E3ZeroOneApi` above (needed earlier, by the round-3 extension). -/

/-- The focus step at `[0, 1]` after round 3: the mirror of
`bfsStepFocusTableAt_of_e3Tree_zero_zero` for the second leaf list of
group `0`, under BFS designation. The state `G` is the post-round-3
state (created `{[], [0], [1], [0, 0]}`, next slot `1` at `[0]`,
quota positive at `[0]`); room is
`bound + 1 < (e3TripleNodeZeroOne t).children.length` (`11, 12, 13`
on trees `0, 1, 2`), which holds at each tree's turn in round 4 when
the steps are applied in `bfsFam_round_order` order (tree 0, then 1,
then 2, with bounds 9, 10, 11 against `C = 11, 12, 13`). -/
theorem bfsStepFocusTableAt_of_e3Tree_zero_one
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0]})
    (hns : (G.trees t).build.nextSlot [0] = 1)
    (hquota : 0 < (G.trees t).build.quota [0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1])
    (htab : (G.trees t).tab [0, 1] = some (e3TripleDatumZeroOne t))
    (hat : (G.trees t).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne t))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeZeroOne t).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeZeroOne t).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [0] (sigmaGenData T.σ G t (e3TripleDatumZeroOne t)) Tp
          (e3TripleNodeZeroOne t) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumZeroOne t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumZeroOne t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumZeroOne t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumZeroOne t).pos.1 = e3TripleNodeZeroOne t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeZeroOne t).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeZeroOne t).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumZeroOne t) with hFdef
  have hgen : T.genData G t [t.val, 0, 1] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_zero_one hTtab t
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeZeroOne t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumZeroOne t).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeZeroOne t).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeZeroOne t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeZeroOne t).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumZeroOne t } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumZeroOne t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumZeroOne t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumZeroOne t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumZeroOne t).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumZeroOne t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeZeroOne t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeZeroOne t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [0] F Tp (e3TripleNodeZeroOne t) Xi Xj =
      (G.trees t).step [0] (e3TripleDatumZeroOne t) Tp₂
        (e3TripleNodeZeroOne t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[0], [t.val, 0, 1], F, Tp, e3TripleNodeZeroOne t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[0], e3TripleDatumZeroOne t, Tp₂, e3TripleNodeZeroOne t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- Round 4 of the E3 BFS family: three focus steps at `[0, 1]`
(tree `0`, then `1`, then `2`, with `C = 11, 12, 13` and bounds
`9, 10, 11`, room tight at each turn), taking the shared bound from
`9` to `12`. Tree `0`'s entries become `[(2, 7), (1, 10), (1, 11)]`:
the round-4 step at `[0, 1]` (label `2` at `[0]`, `quota [0] = 1`)
erases `(2, 1)` and books `(1, 11)` (the `r = 0` case of
`ledgerStep`, so no `(2, 0)` entry is kept). The post-round-4
setup facts are stated for round 5: each tree's build is its
initial build with a `[0]` create (round 1), a `[1]` create
(round 2), a `[0, 0]` create (round 3) and a `[0, 1]` create
(round 4); created is `{[], [0], [1], [0, 0], [0, 1]}`, the next
slot at `[]` is `2` with quota `0`, the next slot at `[0]` is `2`
with quota `t.val`, and the next slot at `[1]` is `0` with quota
`7 - t.val` (so tree `0`'s next designated position is `[1, 0]`
while trees `1` and `2` designate `[0, 2]`). The `[1, 0]` /
`[0, 2]` table and tree facts are added by a later extension,
once their APIs exist. -/
theorem bfsBalancedRound_four
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      G₁₂.bound = 12 ∧
      (G₁₂.trees 0).play.entries = [(2, 7), (1, 10), (1, 11)] ∧
      ¬ G₁₂.Complete ∧
      (G₁₂.trees 1).tab [0, 2] = some (e3TripleDatumZeroTwo 1 (by decide)) ∧
      (G₁₂.trees 1).region.tree.atPath [0, 2] =
        some (e3TripleNodeZeroTwo 1 (by decide)) ∧
      (G₁₂.trees 2).tab [0, 2] = some (e3TripleDatumZeroTwo 2 (by decide)) ∧
      (G₁₂.trees 2).region.tree.atPath [0, 2] =
        some (e3TripleNodeZeroTwo 2 (by decide)) ∧
      ∀ t : Fin 3,
        (G₁₂.trees t).build =
          (((((bfsTripleInitial fund hfund).trees t).build.create [] [0]
            (t.val + 2)).create [] [1] (7 - t.val)).create [0] [0, 0]
            (e3TripleNodeZeroZero t).children.length).create [0] [0, 1]
            (e3TripleNodeZeroOne t).children.length ∧
        (G₁₂.trees t).build.created = {[], [0], [1], [0, 0], [0, 1]} ∧
        (G₁₂.trees t).build.nextSlot [] = 2 ∧
        (G₁₂.trees t).build.quota [] = 0 ∧
        (G₁₂.trees t).build.nextSlot [0] = 2 ∧
        (G₁₂.trees t).build.quota [0] = t.val ∧
        (G₁₂.trees t).build.nextSlot [1] = 0 ∧
        (G₁₂.trees t).build.quota [1] = 7 - t.val ∧
        (G₁₂.trees t).tab [1, 0] = some (e3TripleDatumOneZero t) ∧
        (G₁₂.trees t).region.tree.atPath [1, 0] = some (e3TripleNodeOneZero t) ∧
        (G₁₂.trees t).fund = fund ∧
        (G₁₂.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  obtain ⟨T₁, T₂, G₃, G₆, G₉, hround₁, hround₂, hround₃, hb₉, hent₉, _,
      hpost₉⟩ := bfsBalancedRound_three hfund hTtab hσ
  have hround₃' := hround₃
  have hround₂' := hround₂
  have hround₁' := hround₁
  -- The quota at `[0]` after round 3: `t.val + 2` from the round-1
  -- create, minus one for the round-3 `[0, 0]` create.
  have hqval₉ : ∀ t : Fin 3, (G₉.trees t).build.quota [0] = t.val + 1 := by
    intro t
    obtain ⟨hb₉t, _, _, _, _, _, _, _, _, _⟩ := hpost₉ t
    rw [hb₉t]
    have h1 : (((bfsTripleInitial fund hfund).trees t).build.create [] [0]
        (t.val + 2)).quota [0] = t.val + 2 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((bfsTripleInitial fund hfund).trees t).build.create [] [0] (t.val + 2))
      (p := []) (q := [1]) (x := [0]) (qq := 7 - t.val) (by decide) (by decide)
    have h3 := BuildState.create_quota_parent
      (B := (((bfsTripleInitial fund hfund).trees t).build.create [] [0]
        (t.val + 2)).create [] [1] (7 - t.val))
      (p := [0]) (q := [0, 0]) (qq := (e3TripleNodeZeroZero t).children.length)
      (by simp)
    rw [h3, h2, h1]
    omega
  obtain ⟨t₁, _, _, U₁, U₂, _, _, _, _, _, hstep₁, hstep₂, hstep₃⟩ := hround₁
  have hU₂ : U₂ = U₁ := hstep₂.1
  have hT₁ : T₁ = U₂ := hstep₃.1
  rcases hstep₁ with ⟨hU₁T, -⟩ | hleaf₁
  · have hT₁tab : T₁.tab = e3TripleTab := by
      rw [hT₁, hU₂, hU₁T]
      exact hTtab
    have hT₁σ : T₁.σ.BoundRespecting := by
      rw [hT₁, hU₂, hU₁T]
      exact hσ
    have hG₉ : G₉.ThreeInv := ThreeIterState.bfsBalancedRound_threeInv hround₃'
    -- Step 1: tree 0 at `[0, 1]` (bound 9, room `10 < 11`, `commonMax 10`).
    obtain ⟨hb₀, hcr₀, hnsR₀, hqR₀, hns₀, hq₀, htab₀, hat₀, hf₀, htree₀⟩ :=
      hpost₉ 0
    have hdes₀ : (G₉.trees 0).build.IsBfsDesignated [0, 1] := by
      rw [hb₀]
      exact BuildState.isBfsDesignated_zero_one_of_three_creates
        ((0 : Fin 3).val + 2) (7 - (0 : Fin 3).val)
        (e3TripleNodeZeroZero 0).children.length (by decide)
        (bfsTripleInitial_trees_created hfund 0)
        (bfsTripleInitial_trees_nextSlot hfund 0)
        (bfsTripleInitial_trees_quota hfund 0)
    have hroom₀ : (G₉.trees 0).strong.bound + 1 <
        (e3TripleNodeZeroOne 0).children.length := by
      have hbb : (G₉.trees 0).strong.bound = G₉.bound :=
        ThreeIterState.bound_eq G₉ 0
      rw [hbb, hb₉, e3TripleNodeZeroOne_children_length_zero]
      decide
    obtain ⟨Tp₀, hTs₀, Xi₀, Xj₀, hmax₀, hfs₀⟩ :=
      bfsStepFocusTableAt_of_e3Tree_zero_one hfund hT₁tab hT₁σ hG₉ 0
        hcr₀ hns₀ hq₀ hdes₀ htab₀ hat₀ hroom₀ hf₀
    set G₁₀ := G₉.stepFocus 0 [0]
        (sigmaGenData T₁.σ G₉ 0 (e3TripleDatumZeroOne 0)) Tp₀
        (e3TripleNodeZeroOne 0) Xi₀ Xj₀ hG₉ hTs₀ with hG₁₀def
    have hG₁₀ : G₁₀.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₀
    have hb₁₀ : G₁₀.bound = 10 := by
      have h := ThreeIterState.stepFocus_bound G₉ 0 [0]
        (sigmaGenData T₁.σ G₉ 0 (e3TripleDatumZeroOne 0)) Tp₀
        (e3TripleNodeZeroOne 0) Xi₀ Xj₀ hG₉ hTs₀
      rw [hb₉, hmax₀, e3TripleNodeZeroOne_children_length_zero] at h
      exact h
    -- Tree 0's entries after its round-4 step: the round-3 entries
    -- `[(2, 7), (2, 1), (1, 10)]`; the step at `[0, 1]` (label `2`
    -- at `[0]`, `quota [0] = 1`) erases `(2, 1)` and books `(1, 11)`.
    have hlab₉ : (G₉.trees 0).region.labelAt [0] = 2 := by
      have hat : (G₉.trees 0).region.tree.atPath [0] = some (e3TripleNode 0) := by
        rw [htree₀]
        exact bfsTripleInitial_trees_atPath_zero hfund 0
      rw [Region.labelAt_of_atPath hat]
      exact label_levelTwo _
    have hqval₉₀ : (G₉.trees 0).build.quota [0] = 1 := by
      have h := hqval₉ 0
      simpa using h
    have hent₁₀ : (G₁₀.trees 0).play.entries = [(2, 7), (1, 10), (1, 11)] := by
      rw [hG₁₀def]
      rw [ThreeIterState.stepFocus_play_entries_of_eq]
      show ledgerStep (G₉.trees 0).play.entries
          ((G₉.trees 0).region.labelAt [0])
          ((G₉.trees 0).build.quota [0] - 1)
          (e3TripleNodeZeroOne 0).children.length
          ((sigmaGenData T₁.σ G₉ 0 (e3TripleDatumZeroOne 0)).label : Ordinal) =
        [(2, 7), (1, 10), (1, 11)]
      rw [hent₉, hlab₉, hqval₉₀]
      have hchild : (e3TripleNodeZeroOne (0 : Fin 3)).children.length = 11 := by
        simpa using e3TripleNodeZeroOne_children_length_zero
      have hFlab : (sigmaGenData T₁.σ G₉ 0 (e3TripleDatumZeroOne 0)).label = 1 := by
        rw [sigmaGenData_label]
        rfl
      rw [hchild, hFlab]
      simp [ledgerStep]
    -- Step 2: tree 1 at `[0, 1]` (bound 10, room `11 < 12`, `commonMax 11`).
    obtain ⟨hb₁, hcr₁, hnsR₁, hqR₁, hns₁, hq₁, htab₁, hat₁, hf₁, htree₁⟩ :=
      hpost₉ 1
    have hb₁₀₁ : (G₁₀.trees 1).build = (G₉.trees 1).build := by
      rw [hG₁₀def]
      exact ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
    have hcr₁₀₁ : (G₁₀.trees 1).build.created = {[], [0], [1], [0, 0]} := by
      rw [hb₁₀₁]
      exact hcr₁
    have hns₁₀₁ : (G₁₀.trees 1).build.nextSlot [0] = 1 := by
      rw [hb₁₀₁]
      exact hns₁
    have hq₁₀₁ : 0 < (G₁₀.trees 1).build.quota [0] := by
      rw [hb₁₀₁]
      exact hq₁
    have hdes₁₀₁ : (G₁₀.trees 1).build.IsBfsDesignated [0, 1] := by
      rw [hb₁₀₁, hb₁]
      exact BuildState.isBfsDesignated_zero_one_of_three_creates
        ((1 : Fin 3).val + 2) (7 - (1 : Fin 3).val)
        (e3TripleNodeZeroZero 1).children.length (by decide)
        (bfsTripleInitial_trees_created hfund 1)
        (bfsTripleInitial_trees_nextSlot hfund 1)
        (bfsTripleInitial_trees_quota hfund 1)
    have htab₁₀₁ : (G₁₀.trees 1).tab [0, 1] = some (e3TripleDatumZeroOne 1) := by
      have htab : (G₁₀.trees 1).tab = (G₉.trees 1).tab := by
        rw [hG₁₀def]
        exact ThreeIterState.stepFocus_tab_all G₉ 0 [0]
          (sigmaGenData T₁.σ G₉ 0 (e3TripleDatumZeroOne 0)) Tp₀
          (e3TripleNodeZeroOne 0) Xi₀ Xj₀ hG₉ hTs₀ 1
      rw [htab]
      exact htab₁
    have hat₁₀₁ : (G₁₀.trees 1).region.tree.atPath [0, 1] =
        some (e3TripleNodeZeroOne 1) := by
      have htree : (G₁₀.trees 1).region.tree = (G₉.trees 1).region.tree := by
        rw [hG₁₀def]
        exact ThreeIterState.stepFocus_region_tree G₉ 0 [0]
          (sigmaGenData T₁.σ G₉ 0 (e3TripleDatumZeroOne 0)) Tp₀
          (e3TripleNodeZeroOne 0) Xi₀ Xj₀ hG₉ hTs₀ 1
      rw [htree]
      exact hat₁
    have hf₁₀₁ : (G₁₀.trees 1).fund = fund := by
      have hf : (G₁₀.trees 1).fund = (G₉.trees 1).fund := by
        rw [hG₁₀def]
        exact ThreeIterState.stepFocus_fund G₉ 0 [0]
          (sigmaGenData T₁.σ G₉ 0 (e3TripleDatumZeroOne 0)) Tp₀
          (e3TripleNodeZeroOne 0) Xi₀ Xj₀ hG₉ hTs₀ 1
      rw [hf]
      exact hf₁
    have hroom₁₀₁ : (G₁₀.trees 1).strong.bound + 1 <
        (e3TripleNodeZeroOne 1).children.length := by
      have hbb : (G₁₀.trees 1).strong.bound = G₁₀.bound :=
        ThreeIterState.bound_eq G₁₀ 1
      rw [hbb, hb₁₀, e3TripleNodeZeroOne_children_length_one]
      decide
    obtain ⟨Tp₁, hTs₁, Xi₁, Xj₁, hmax₁, hfs₁⟩ :=
      bfsStepFocusTableAt_of_e3Tree_zero_one hfund hT₁tab hT₁σ hG₁₀ 1
        hcr₁₀₁ hns₁₀₁ hq₁₀₁ hdes₁₀₁ htab₁₀₁ hat₁₀₁ hroom₁₀₁ hf₁₀₁
    set G₁₁ := G₁₀.stepFocus 1 [0]
        (sigmaGenData T₁.σ G₁₀ 1 (e3TripleDatumZeroOne 1)) Tp₁
        (e3TripleNodeZeroOne 1) Xi₁ Xj₁ hG₁₀ hTs₁ with hG₁₁def
    have hG₁₁ : G₁₁.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₁
    have hb₁₁ : G₁₁.bound = 11 := by
      have h := ThreeIterState.stepFocus_bound G₁₀ 1 [0]
        (sigmaGenData T₁.σ G₁₀ 1 (e3TripleDatumZeroOne 1)) Tp₁
        (e3TripleNodeZeroOne 1) Xi₁ Xj₁ hG₁₀ hTs₁
      rw [hb₁₀, hmax₁, e3TripleNodeZeroOne_children_length_one] at h
      exact h
    have hent₁₁ : (G₁₁.trees 0).play.entries = [(2, 7), (1, 10), (1, 11)] := by
      rw [hG₁₁def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      exact hent₁₀
    -- Step 3: tree 2 at `[0, 1]` (bound 11, room `12 < 13`, `commonMax 12`).
    obtain ⟨hb₂, hcr₂, hnsR₂, hqR₂, hns₂, hq₂, htab₂, hat₂, hf₂, htree₂⟩ :=
      hpost₉ 2
    have hb₁₁₂ : (G₁₁.trees 2).build = (G₉.trees 2).build := by
      rw [hG₁₁def]
      rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      rw [hG₁₀def]
      rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have hcr₁₁₂ : (G₁₁.trees 2).build.created = {[], [0], [1], [0, 0]} := by
      rw [hb₁₁₂]
      exact hcr₂
    have hns₁₁₂ : (G₁₁.trees 2).build.nextSlot [0] = 1 := by
      rw [hb₁₁₂]
      exact hns₂
    have hq₁₁₂ : 0 < (G₁₁.trees 2).build.quota [0] := by
      rw [hb₁₁₂]
      exact hq₂
    have hdes₁₁₂ : (G₁₁.trees 2).build.IsBfsDesignated [0, 1] := by
      rw [hb₁₁₂, hb₂]
      exact BuildState.isBfsDesignated_zero_one_of_three_creates
        ((2 : Fin 3).val + 2) (7 - (2 : Fin 3).val)
        (e3TripleNodeZeroZero 2).children.length (by decide)
        (bfsTripleInitial_trees_created hfund 2)
        (bfsTripleInitial_trees_nextSlot hfund 2)
        (bfsTripleInitial_trees_quota hfund 2)
    have htab₁₁₂ : (G₁₁.trees 2).tab [0, 1] = some (e3TripleDatumZeroOne 2) := by
      have htab : (G₁₁.trees 2).tab = (G₉.trees 2).tab := by
        rw [hG₁₁def]
        rw [ThreeIterState.stepFocus_tab_all G₁₀ 1 [0]
          (sigmaGenData T₁.σ G₁₀ 1 (e3TripleDatumZeroOne 1)) Tp₁
          (e3TripleNodeZeroOne 1) Xi₁ Xj₁ hG₁₀ hTs₁ 2]
        rw [hG₁₀def]
        rw [ThreeIterState.stepFocus_tab_all G₉ 0 [0]
          (sigmaGenData T₁.σ G₉ 0 (e3TripleDatumZeroOne 0)) Tp₀
          (e3TripleNodeZeroOne 0) Xi₀ Xj₀ hG₉ hTs₀ 2]
      rw [htab]
      exact htab₂
    have hat₁₁₂ : (G₁₁.trees 2).region.tree.atPath [0, 1] =
        some (e3TripleNodeZeroOne 2) := by
      have htree : (G₁₁.trees 2).region.tree = (G₉.trees 2).region.tree := by
        rw [hG₁₁def]
        rw [ThreeIterState.stepFocus_region_tree G₁₀ 1 [0]
          (sigmaGenData T₁.σ G₁₀ 1 (e3TripleDatumZeroOne 1)) Tp₁
          (e3TripleNodeZeroOne 1) Xi₁ Xj₁ hG₁₀ hTs₁ 2]
        rw [hG₁₀def]
        rw [ThreeIterState.stepFocus_region_tree G₉ 0 [0]
          (sigmaGenData T₁.σ G₉ 0 (e3TripleDatumZeroOne 0)) Tp₀
          (e3TripleNodeZeroOne 0) Xi₀ Xj₀ hG₉ hTs₀ 2]
      rw [htree]
      exact hat₂
    have hf₁₁₂ : (G₁₁.trees 2).fund = fund := by
      have hf : (G₁₁.trees 2).fund = (G₉.trees 2).fund := by
        rw [hG₁₁def]
        rw [ThreeIterState.stepFocus_fund G₁₀ 1 [0]
          (sigmaGenData T₁.σ G₁₀ 1 (e3TripleDatumZeroOne 1)) Tp₁
          (e3TripleNodeZeroOne 1) Xi₁ Xj₁ hG₁₀ hTs₁ 2]
        rw [hG₁₀def]
        rw [ThreeIterState.stepFocus_fund G₉ 0 [0]
          (sigmaGenData T₁.σ G₉ 0 (e3TripleDatumZeroOne 0)) Tp₀
          (e3TripleNodeZeroOne 0) Xi₀ Xj₀ hG₉ hTs₀ 2]
      rw [hf]
      exact hf₂
    have hroom₁₁₂ : (G₁₁.trees 2).strong.bound + 1 <
        (e3TripleNodeZeroOne 2).children.length := by
      have hbb : (G₁₁.trees 2).strong.bound = G₁₁.bound :=
        ThreeIterState.bound_eq G₁₁ 2
      rw [hbb, hb₁₁, e3TripleNodeZeroOne_children_length_two]
      decide
    obtain ⟨Tp₂, hTs₂, Xi₂, Xj₂, hmax₂, hfs₂⟩ :=
      bfsStepFocusTableAt_of_e3Tree_zero_one hfund hT₁tab hT₁σ hG₁₁ 2
        hcr₁₁₂ hns₁₁₂ hq₁₁₂ hdes₁₁₂ htab₁₁₂ hat₁₁₂ hroom₁₁₂ hf₁₁₂
    set G₁₂ := G₁₁.stepFocus 2 [0]
        (sigmaGenData T₁.σ G₁₁ 2 (e3TripleDatumZeroOne 2)) Tp₂
        (e3TripleNodeZeroOne 2) Xi₂ Xj₂ hG₁₁ hTs₂ with hG₁₂def
    have hb₁₂ : G₁₂.bound = 12 := by
      have h := ThreeIterState.stepFocus_bound G₁₁ 2 [0]
        (sigmaGenData T₁.σ G₁₁ 2 (e3TripleDatumZeroOne 2)) Tp₂
        (e3TripleNodeZeroOne 2) Xi₂ Xj₂ hG₁₁ hTs₂
      rw [hb₁₁, hmax₂, e3TripleNodeZeroOne_children_length_two] at h
      exact h
    have hentries₁₂ : (G₁₂.trees 0).play.entries = [(2, 7), (1, 10), (1, 11)] := by
      rw [hG₁₂def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      rw [hG₁₁def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      exact hent₁₀
    have hunf₁₂ : ¬ G₁₂.Complete := by
      intro hcomp
      have hunf : (G₁₂.trees 0).play.Unfinished :=
        ⟨(2, 7), by rw [hentries₁₂]; simp, by decide⟩
      exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
    -- Post-round-4 setup facts for round 5.
    have htabG₁₂ : ∀ t : Fin 3,
        (G₁₂.trees t).tab = ((bfsTripleInitial fund hfund).trees t).tab := by
      intro t
      rw [hG₁₂def, ThreeIterState.stepFocus_tab_all, hG₁₁def,
        ThreeIterState.stepFocus_tab_all, hG₁₀def,
        ThreeIterState.stepFocus_tab_all,
        ThreeIterState.bfsBalancedRound_tab hround₃',
        ThreeIterState.bfsBalancedRound_tab hround₂',
        ThreeIterState.balancedRound_tab hround₁']
    have htreeG₁₂ : ∀ t : Fin 3,
        (G₁₂.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      obtain ⟨_, _, _, _, _, _, _, _, _, htree₉⟩ := hpost₉ t
      rw [hG₁₂def, ThreeIterState.stepFocus_region_tree, hG₁₁def,
        ThreeIterState.stepFocus_region_tree, hG₁₀def,
        ThreeIterState.stepFocus_region_tree, htree₉]
    have hfG₁₂ : ∀ t : Fin 3,
        (G₁₂.trees t).fund = ((bfsTripleInitial fund hfund).trees t).fund := by
      intro t
      obtain ⟨_, _, _, _, _, _, _, _, hf₉, _⟩ := hpost₉ t
      rw [hG₁₂def, ThreeIterState.stepFocus_fund, hG₁₁def,
        ThreeIterState.stepFocus_fund, hG₁₀def,
        ThreeIterState.stepFocus_fund, bfsTripleInitial_trees_fund hfund t]
      exact hf₉
    have hpost₁₂ : ∀ t : Fin 3,
        (G₁₂.trees t).build =
          (((((bfsTripleInitial fund hfund).trees t).build.create [] [0]
            (t.val + 2)).create [] [1] (7 - t.val)).create [0] [0, 0]
            (e3TripleNodeZeroZero t).children.length).create [0] [0, 1]
            (e3TripleNodeZeroOne t).children.length ∧
        (G₁₂.trees t).build.created = {[], [0], [1], [0, 0], [0, 1]} ∧
        (G₁₂.trees t).build.nextSlot [] = 2 ∧
        (G₁₂.trees t).build.quota [] = 0 ∧
        (G₁₂.trees t).build.nextSlot [0] = 2 ∧
        (G₁₂.trees t).build.quota [0] = t.val ∧
        (G₁₂.trees t).build.nextSlot [1] = 0 ∧
        (G₁₂.trees t).build.quota [1] = 7 - t.val ∧
        (G₁₂.trees t).tab [1, 0] = some (e3TripleDatumOneZero t) ∧
        (G₁₂.trees t).region.tree.atPath [1, 0] = some (e3TripleNodeOneZero t) ∧
        (G₁₂.trees t).fund = fund ∧
        (G₁₂.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      obtain ⟨hb₉t, hcr₉t, hnsR₉t, hqR₉t, hns0₉t, hq0₉t, htab₉t, hat₉t, hf₉t,
        htree₉t⟩ := hpost₉ t
      have hb₁₂₂ : (G₁₂.trees 2).build =
          (((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
            ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create
            [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
            (e3TripleNodeZeroOne 2).children.length := by
        have h1 : (G₁₂.trees 2).build =
            (G₁₁.trees 2).build.create [0] [0, 1]
              (e3TripleNodeZeroOne 2).children.length := by
          rw [hG₁₂def]
          rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
            hns₁₁₂, List.cons_append, List.nil_append]
        have h2 : (G₁₁.trees 2).build = (G₉.trees 2).build := hb₁₁₂
        rw [h1, h2, hb₂]
      have hb₁₂₁ : (G₁₂.trees 1).build =
          (((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
            ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create
            [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
            (e3TripleNodeZeroOne 1).children.length := by
        have h1 : (G₁₂.trees 1).build = (G₁₁.trees 1).build := by
          rw [hG₁₂def]
          rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
        have h2 : (G₁₁.trees 1).build =
            (G₁₀.trees 1).build.create [0] [0, 1]
              (e3TripleNodeZeroOne 1).children.length := by
          rw [hG₁₁def]
          rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
            hns₁₀₁, List.cons_append, List.nil_append]
        have h3 : (G₁₀.trees 1).build = (G₉.trees 1).build := hb₁₀₁
        rw [h1, h2, h3, hb₁]
      have hb₁₂₀ : (G₁₂.trees 0).build =
          (((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
            ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create
            [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
            (e3TripleNodeZeroOne 0).children.length := by
        have h1 : (G₁₂.trees 0).build = (G₁₁.trees 0).build := by
          rw [hG₁₂def]
          rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
        have h2 : (G₁₁.trees 0).build = (G₁₀.trees 0).build := by
          rw [hG₁₁def]
          rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
        have h3 : (G₁₀.trees 0).build =
            (G₉.trees 0).build.create [0] [0, 1]
              (e3TripleNodeZeroOne 0).children.length := by
          rw [hG₁₀def]
          rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
            hns₀, List.cons_append, List.nil_append]
        rw [h1, h2, h3, hb₀]
      have hbuild₁₂ : (G₁₂.trees t).build =
          (((((bfsTripleInitial fund hfund).trees t).build.create [] [0]
            (t.val + 2)).create [] [1] (7 - t.val)).create [0] [0, 0]
            (e3TripleNodeZeroZero t).children.length).create [0] [0, 1]
            (e3TripleNodeZeroOne t).children.length := by
        rcases fin_three_eq t with rfl | rfl | rfl
        · exact hb₁₂₀
        · exact hb₁₂₁
        · exact hb₁₂₂
      have hcr₁₂ : (G₁₂.trees t).build.created = {[], [0], [1], [0, 0], [0, 1]} := by
        rw [hbuild₁₂]
        ext x
        simp only [BuildState.create_mem_created,
          bfsTripleInitial_trees_created hfund t, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
      have hnsR₁₂ : (G₁₂.trees t).build.nextSlot [] = 2 := by
        show Nat.find (exists_missing_slot (G₁₂.trees t).build []) = 2
        rw [Nat.find_eq_iff]
        constructor
        · rw [hcr₁₂]
          decide
        · intro m hm
          have hm01 : m = 0 ∨ m = 1 := by omega
          rcases hm01 with rfl | rfl <;> simp [hcr₁₂]
      have hqR₁₂ : (G₁₂.trees t).build.quota [] = 0 := by
        rw [hbuild₁₂]
        have h2 := BuildState.create_quota_other
          (B := ((((bfsTripleInitial fund hfund).trees t).build.create [] [0]
            (t.val + 2)).create [] [1] (7 - t.val)).create [0] [0, 0]
            (e3TripleNodeZeroZero t).children.length)
          (p := [0]) (q := [0, 1]) (x := []) (qq := (e3TripleNodeZeroOne t).children.length)
          (by decide) (by decide)
        rw [h2, ← hb₉t]
        exact hqR₉t
      have hns0₁₂ : (G₁₂.trees t).build.nextSlot [0] = 2 := by
        show Nat.find (exists_missing_slot (G₁₂.trees t).build [0]) = 2
        rw [Nat.find_eq_iff]
        constructor
        · rw [hcr₁₂]
          decide
        · intro m hm
          have hm01 : m = 0 ∨ m = 1 := by omega
          rcases hm01 with rfl | rfl <;> simp [hcr₁₂]
      have hq0₁₂ : (G₁₂.trees t).build.quota [0] = t.val := by
        rw [hbuild₁₂]
        have h1 := BuildState.create_quota_parent
          (B := ((((bfsTripleInitial fund hfund).trees t).build.create [] [0]
            (t.val + 2)).create [] [1] (7 - t.val)).create [0] [0, 0]
            (e3TripleNodeZeroZero t).children.length)
          (p := [0]) (q := [0, 1]) (qq := (e3TripleNodeZeroOne t).children.length)
          (by simp)
        rw [h1, ← hb₉t, hqval₉ t]
        omega
      have hns1₁₂ : (G₁₂.trees t).build.nextSlot [1] = 0 := by
        show Nat.find (exists_missing_slot (G₁₂.trees t).build [1]) = 0
        rw [Nat.find_eq_iff]
        constructor
        · rw [hcr₁₂]
          decide
        · intro m hm
          omega
      have hq1₁₂ : (G₁₂.trees t).build.quota [1] = 7 - t.val := by
        rw [hbuild₁₂]
        have h1 := BuildState.create_quota_other
          (B := (((bfsTripleInitial fund hfund).trees t).build.create [] [0]
            (t.val + 2)).create [] [1] (7 - t.val))
          (p := [0]) (q := [0, 0]) (x := [1]) (qq := (e3TripleNodeZeroZero t).children.length)
          (by decide) (by decide)
        have h2 := BuildState.create_quota_other
          (B := ((((bfsTripleInitial fund hfund).trees t).build.create [] [0]
            (t.val + 2)).create [] [1] (7 - t.val)).create [0] [0, 0]
            (e3TripleNodeZeroZero t).children.length)
          (p := [0]) (q := [0, 1]) (x := [1]) (qq := (e3TripleNodeZeroOne t).children.length)
          (by decide) (by decide)
        have h3 : ((((bfsTripleInitial fund hfund).trees t).build.create [] [0]
            (t.val + 2)).create [] [1] (7 - t.val)).quota [1] = 7 - t.val :=
          BuildState.create_quota_new
        rw [h2, h1, h3]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hbuild₁₂
      · exact hcr₁₂
      · exact hnsR₁₂
      · exact hqR₁₂
      · exact hns0₁₂
      · exact hq0₁₂
      · exact hns1₁₂
      · exact hq1₁₂
      · rw [htabG₁₂ t]
        exact bfsTripleInitial_trees_tab_one_zero hfund t
      · rw [htreeG₁₂ t]
        exact bfsTripleInitial_trees_atPath_one_zero hfund t
      · rw [hfG₁₂ t]
        exact bfsTripleInitial_trees_fund hfund t
      · exact htreeG₁₂ t
    have htab₀₂₁ : (G₁₂.trees 1).tab [0, 2] =
        some (e3TripleDatumZeroTwo 1 (by decide)) := by
      rw [htabG₁₂ 1]
      exact bfsTripleInitial_trees_tab_zero_two hfund 1 (by decide)
    have hat₀₂₁ : (G₁₂.trees 1).region.tree.atPath [0, 2] =
        some (e3TripleNodeZeroTwo 1 (by decide)) := by
      rw [htreeG₁₂ 1]
      exact bfsTripleInitial_trees_atPath_zero_two hfund 1 (by decide)
    have htab₀₂₂ : (G₁₂.trees 2).tab [0, 2] =
        some (e3TripleDatumZeroTwo 2 (by decide)) := by
      rw [htabG₁₂ 2]
      exact bfsTripleInitial_trees_tab_zero_two hfund 2 (by decide)
    have hat₀₂₂ : (G₁₂.trees 2).region.tree.atPath [0, 2] =
        some (e3TripleNodeZeroTwo 2 (by decide)) := by
      rw [htreeG₁₂ 2]
      exact bfsTripleInitial_trees_atPath_zero_two hfund 2 (by decide)
    exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, hround₁', hround₂, hround₃,
      ⟨0, 1, 2, T₁, T₁, G₁₀, G₁₁, by decide, by decide, by decide,
        Or.inl ⟨rfl, hfs₀⟩, ⟨rfl, hfs₁⟩, ⟨rfl, hfs₂⟩⟩,
      hb₁₂, hentries₁₂, hunf₁₂, htab₀₂₁, hat₀₂₁, htab₀₂₂, hat₀₂₂, hpost₁₂⟩
  · -- Round 1's first step cannot be a leaf step: at the initial
    -- state the designated position `[0]` holds a level-two node
    -- (label `2`), not a leaf node (label `0`).
    obtain ⟨p, n, nq, hG, hfresh, hT', hleaf, -⟩ := hleaf₁
    obtain ⟨p₂, n₂, nq₂, hp₂, hq₂, hdes₂, hat₂, hnq₂, -⟩ := hleaf
    have hp0 : p₂ = [] := by
      have hc := bfsTripleInitial_trees_created hfund t₁
      rw [hc, Finset.mem_singleton] at hp₂
      exact hp₂
    have hns0 : ((bfsTripleInitial fund hfund).trees t₁).build.nextSlot [] = 0 :=
      bfsTripleInitial_trees_nextSlot hfund t₁
    rw [hp0, hns0, List.nil_append] at hat₂
    have hat0 := bfsTripleInitial_trees_atPath_zero hfund t₁
    have heq : nq₂ = e3TripleNode t₁ := Option.some.inj (hat₂.symm.trans hat0)
    have hlab : (e3TripleNode t₁).label = 0 := by
      rw [← heq]
      exact congrArg WTree.label hnq₂
    have hlab2 : (e3TripleNode t₁).label = 2 := label_levelTwo _
    rw [hlab] at hlab2
    exact absurd hlab2 two_ne_zero.symm

end E3FourthRound

section E3FifthRound

/-! The `[1, 0]` and `[0, 2]` focus-step lemmas; the APIs they use live
in `E3OneZeroApi` / `E3ZeroTwoApi` above (needed earlier, by the round-4
extension). Round 5 splits: tree `0` designates `[1, 0]` (its group-`0`
third leaf list does not exist) while trees `1` and `2` designate
`[0, 2]`; the steps are applied in `bfsFam_round_order` order
(tree 2, then 0, then 1, with `C = 14, 15, 16` and bounds 12, 13, 14). -/

/-- The focus step at `[1, 0]` after round 4: the mirror of
`bfsStepFocusTableAt_of_e3Tree_zero_one` for the first leaf list of
group `1`, under BFS designation. The state `G` is the post-round-4
state (created `{[], [0], [1], [0, 0], [0, 1]}`, next slot `0` at `[1]`,
quota positive at `[1]`); room is
`bound + 1 < (e3TripleNodeOneZero t).children.length` (`15, 17, 22`
on trees `0, 1, 2`), which holds at tree `0`'s turn in round 5
(bound 13 against `C = 15`). -/
theorem bfsStepFocusTableAt_of_e3Tree_one_zero
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1]})
    (hns : (G.trees t).build.nextSlot [1] = 0)
    (hquota : 0 < (G.trees t).build.quota [1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 0])
    (htab : (G.trees t).tab [1, 0] = some (e3TripleDatumOneZero t))
    (hat : (G.trees t).region.tree.atPath [1, 0] = some (e3TripleNodeOneZero t))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeOneZero t).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeOneZero t).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [1] (sigmaGenData T.σ G t (e3TripleDatumOneZero t)) Tp
          (e3TripleNodeOneZero t) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumOneZero t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumOneZero t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumOneZero t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumOneZero t).pos.1 = e3TripleNodeOneZero t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeOneZero t).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeOneZero t).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumOneZero t) with hFdef
  have hgen : T.genData G t [t.val, 1, 0] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_one_zero hTtab t
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeOneZero t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumOneZero t).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeOneZero t).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeOneZero t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeOneZero t).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumOneZero t } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumOneZero t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumOneZero t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumOneZero t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumOneZero t).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumOneZero t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeOneZero t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeOneZero t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [1] F Tp (e3TripleNodeOneZero t) Xi Xj =
      (G.trees t).step [1] (e3TripleDatumOneZero t) Tp₂
        (e3TripleNodeOneZero t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[1], [t.val, 1, 0], F, Tp, e3TripleNodeOneZero t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[1], e3TripleDatumOneZero t, Tp₂, e3TripleNodeOneZero t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- The focus step at `[0, 2]` after round 4: the mirror of
`bfsStepFocusTableAt_of_e3Tree_zero_one` for the third leaf list of
group `0`, under BFS designation. The state `G` is the post-round-4
state (created `{[], [0], [1], [0, 0], [0, 1]}`, next slot `2` at `[0]`,
quota positive at `[0]`); room is
`bound + 1 < (e3TripleNodeZeroTwo t ht).children.length` (`16, 14` on
trees `1, 2`), which holds at trees `2` and `1`'s turns in round 5
(bounds 12, 14 against `C = 14, 16`). The hypothesis `ht : 1 ≤ t.val`
is needed because tree `0` has no `[0, 2]` node. -/
theorem bfsStepFocusTableAt_of_e3Tree_zero_two
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3) (ht : 1 ≤ t.val)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1]})
    (hns : (G.trees t).build.nextSlot [0] = 2)
    (hquota : 0 < (G.trees t).build.quota [0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 2])
    (htab : (G.trees t).tab [0, 2] = some (e3TripleDatumZeroTwo t ht))
    (hat : (G.trees t).region.tree.atPath [0, 2] = some (e3TripleNodeZeroTwo t ht))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeZeroTwo t ht).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeZeroTwo t ht).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [0] (sigmaGenData T.σ G t (e3TripleDatumZeroTwo t ht)) Tp
          (e3TripleNodeZeroTwo t ht) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumZeroTwo t ht).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumZeroTwo t ht).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumZeroTwo t ht).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumZeroTwo t ht).pos.1 = e3TripleNodeZeroTwo t ht :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeZeroTwo t ht).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeZeroTwo t ht).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumZeroTwo t ht) with hFdef
  have hgen : T.genData G t [t.val, 0, 2] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_zero_two hTtab t ht
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeZeroTwo t ht := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumZeroTwo t ht).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeZeroTwo t ht).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeZeroTwo t ht) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeZeroTwo t ht).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumZeroTwo t ht } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumZeroTwo t ht := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumZeroTwo t ht).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumZeroTwo t ht).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumZeroTwo t ht).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumZeroTwo t ht).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeZeroTwo t ht) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeZeroTwo t ht) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [0] F Tp (e3TripleNodeZeroTwo t ht) Xi Xj =
      (G.trees t).step [0] (e3TripleDatumZeroTwo t ht) Tp₂
        (e3TripleNodeZeroTwo t ht) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[0], [t.val, 0, 2], F, Tp, e3TripleNodeZeroTwo t ht, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[0], e3TripleDatumZeroTwo t ht, Tp₂, e3TripleNodeZeroTwo t ht, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- Round 5 of the E3 BFS family: three focus steps, split by tree --
tree `2` at `[0, 2]` (bound 12, room `13 < 14`), tree `0` at `[1, 0]`
(bound 13, room `14 < 15`), tree `1` at `[0, 2]` (bound 14, room
`15 < 16`) -- taking the shared bound from `12` to `15`. Tree `0`'s
entries become `[(1, 10), (1, 11), (2, 6), (1, 15)]`: the round-5 step
at `[1, 0]` (label `2` at `[1]`, `quota [1] = 7`) erases `(2, 7)` and
books `(2, 6)` and `(1, 15)`. The post-round-5 setup facts are stated
for round 6: each tree's build is its initial build with a `[0]`
create (round 1), a `[1]` create (round 2), a `[0, 0]` create
(round 3), a `[0, 1]` create (round 4) and its round-5 create
(`[1, 0]` on tree `0`, `[0, 2]` on trees `1` and `2`); tree `0` has
next slot `1` at `[1]` with quota `6`, trees `1` and `2` have next
slot `3` at `[0]` with quota `0` and `1` respectively (so tree `0`'s
next designated position is `[1, 1]`, tree `1`'s is `[1, 0]` and
tree `2`'s is `[0, 3]`). -/
theorem bfsBalancedRound_five
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      G₁₅.bound = 15 ∧
      (G₁₅.trees 0).play.entries = [(1, 10), (1, 11), (2, 6), (1, 15)] ∧
      ¬ G₁₅.Complete ∧
      (G₁₅.trees 1).tab [0, 2] = some (e3TripleDatumZeroTwo 1 (by decide)) ∧
      (G₁₅.trees 1).region.tree.atPath [0, 2] =
        some (e3TripleNodeZeroTwo 1 (by decide)) ∧
      (G₁₅.trees 2).tab [0, 2] = some (e3TripleDatumZeroTwo 2 (by decide)) ∧
      (G₁₅.trees 2).region.tree.atPath [0, 2] =
        some (e3TripleNodeZeroTwo 2 (by decide)) ∧
      (G₁₅.trees 0).build =
        ((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length ∧
      (G₁₅.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0]} ∧
      (G₁₅.trees 0).build.nextSlot [] = 2 ∧
      (G₁₅.trees 0).build.quota [] = 0 ∧
      (G₁₅.trees 0).build.nextSlot [0] = 2 ∧
      (G₁₅.trees 0).build.quota [0] = 0 ∧
      (G₁₅.trees 0).build.nextSlot [1] = 1 ∧
      (G₁₅.trees 0).build.quota [1] = 6 ∧
      (G₁₅.trees 1).build =
        ((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length ∧
      (G₁₅.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2]} ∧
      (G₁₅.trees 1).build.nextSlot [] = 2 ∧
      (G₁₅.trees 1).build.quota [] = 0 ∧
      (G₁₅.trees 1).build.nextSlot [0] = 3 ∧
      (G₁₅.trees 1).build.quota [0] = 0 ∧
      (G₁₅.trees 1).build.nextSlot [1] = 0 ∧
      (G₁₅.trees 1).build.quota [1] = 6 ∧
      (G₁₅.trees 2).build =
        ((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length ∧
      (G₁₅.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2]} ∧
      (G₁₅.trees 2).build.nextSlot [] = 2 ∧
      (G₁₅.trees 2).build.quota [] = 0 ∧
      (G₁₅.trees 2).build.nextSlot [0] = 3 ∧
      (G₁₅.trees 2).build.quota [0] = 1 ∧
      (G₁₅.trees 2).build.nextSlot [1] = 0 ∧
      (G₁₅.trees 2).build.quota [1] = 5 ∧
      ∀ t : Fin 3,
        (G₁₅.trees t).tab [1, 0] = some (e3TripleDatumOneZero t) ∧
        (G₁₅.trees t).region.tree.atPath [1, 0] = some (e3TripleNodeOneZero t) ∧
        (G₁₅.trees t).fund = fund ∧
        (G₁₅.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, hround₁, hround₂, hround₃, hround₄, hb₁₂,
      hent₁₂, _, htab₀₂₁, hat₀₂₁, htab₀₂₂, hat₀₂₂, hpost₁₂⟩ :=
    bfsBalancedRound_four hfund hTtab hσ
  have hround₄' := hround₄
  have hround₃' := hround₃
  have hround₂' := hround₂
  have hround₁' := hround₁
  obtain ⟨t₁, _, _, U₁, U₂, _, _, _, _, _, hstep₁, hstep₂, hstep₃⟩ := hround₁
  have hU₂ : U₂ = U₁ := hstep₂.1
  have hT₁ : T₁ = U₂ := hstep₃.1
  rcases hstep₁ with ⟨hU₁T, -⟩ | hleaf₁
  · have hT₁tab : T₁.tab = e3TripleTab := by
      rw [hT₁, hU₂, hU₁T]
      exact hTtab
    have hT₁σ : T₁.σ.BoundRespecting := by
      rw [hT₁, hU₂, hU₁T]
      exact hσ
    have hG₁₂ : G₁₂.ThreeInv := ThreeIterState.bfsBalancedRound_threeInv hround₄'
    -- Step 1: tree 2 at `[0, 2]` (bound 12, room `13 < 14`, `commonMax 13`).
    obtain ⟨hb₂, hcr₂, hnsR₂, hqR₂, hns0₂, hq0₂, hns1₂, hq1₂, htab₂, hat₂, hf₂, htree₂⟩ :=
      hpost₁₂ 2
    have hq₂ : 0 < (G₁₂.trees 2).build.quota [0] := by
      rw [hq0₂]
      decide
    have hdes₂ : (G₁₂.trees 2).build.IsBfsDesignated [0, 2] := by
      rw [hb₂]
      exact BuildState.isBfsDesignated_zero_two_of_four_creates
        ((2 : Fin 3).val + 2) (7 - (2 : Fin 3).val)
        (e3TripleNodeZeroZero 2).children.length
        (e3TripleNodeZeroOne 2).children.length (by decide)
        (bfsTripleInitial_trees_created hfund 2)
        (bfsTripleInitial_trees_nextSlot hfund 2)
        (bfsTripleInitial_trees_quota hfund 2)
    have hroom₂ : (G₁₂.trees 2).strong.bound + 1 <
        (e3TripleNodeZeroTwo 2 (by decide)).children.length := by
      have hbb : (G₁₂.trees 2).strong.bound = G₁₂.bound :=
        ThreeIterState.bound_eq G₁₂ 2
      rw [hbb, hb₁₂, e3TripleNodeZeroTwo_children_length_two]
      decide
    obtain ⟨Tp₂, hTs₂, Xi₂, Xj₂, hmax₂, hfs₂⟩ :=
      bfsStepFocusTableAt_of_e3Tree_zero_two hfund hT₁tab hT₁σ hG₁₂ 2 (by decide)
        hcr₂ hns0₂ hq₂ hdes₂ htab₀₂₂ hat₀₂₂ hroom₂ hf₂
    set G₁₃ := G₁₂.stepFocus 2 [0]
        (sigmaGenData T₁.σ G₁₂ 2 (e3TripleDatumZeroTwo 2 (by decide))) Tp₂
        (e3TripleNodeZeroTwo 2 (by decide)) Xi₂ Xj₂ hG₁₂ hTs₂ with hG₁₃def
    have hG₁₃ : G₁₃.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₂
    have hb₁₃ : G₁₃.bound = 13 := by
      have h := ThreeIterState.stepFocus_bound G₁₂ 2 [0]
        (sigmaGenData T₁.σ G₁₂ 2 (e3TripleDatumZeroTwo 2 (by decide))) Tp₂
        (e3TripleNodeZeroTwo 2 (by decide)) Xi₂ Xj₂ hG₁₂ hTs₂
      rw [hb₁₂, hmax₂, e3TripleNodeZeroTwo_children_length_two] at h
      exact h
    have hent₁₃ : (G₁₃.trees 0).play.entries = [(2, 7), (1, 10), (1, 11)] := by
      rw [hG₁₃def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      exact hent₁₂
    -- Step 2: tree 0 at `[1, 0]` (bound 13, room `14 < 15`, `commonMax 14`).
    obtain ⟨hb₀, hcr₀, hnsR₀, hqR₀, hns0₀, hq0₀, hns1₀, hq1₀, htab₀, hat₀, hf₀, htree₀⟩ :=
      hpost₁₂ 0
    have hb₁₃₀ : (G₁₃.trees 0).build = (G₁₂.trees 0).build := by
      rw [hG₁₃def]
      exact ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)
    have hcr₁₃₀ : (G₁₃.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1]} := by
      rw [hb₁₃₀]
      exact hcr₀
    have hns₁₃₀ : (G₁₃.trees 0).build.nextSlot [1] = 0 := by
      rw [hb₁₃₀]
      exact hns1₀
    have hq₁₃₀ : 0 < (G₁₃.trees 0).build.quota [1] := by
      rw [hb₁₃₀]
      omega
    have hdes₁₃₀ : (G₁₃.trees 0).build.IsBfsDesignated [1, 0] := by
      rw [hb₁₃₀, hb₀]
      exact BuildState.isBfsDesignated_one_zero_of_four_creates
        ((0 : Fin 3).val + 2) (7 - (0 : Fin 3).val)
        (e3TripleNodeZeroZero 0).children.length
        (e3TripleNodeZeroOne 0).children.length (by decide) (by decide)
        (bfsTripleInitial_trees_created hfund 0)
        (bfsTripleInitial_trees_nextSlot hfund 0)
        (bfsTripleInitial_trees_quota hfund 0)
    have htree₁₃₀ : (G₁₃.trees 0).region.tree = (G₁₂.trees 0).region.tree := by
      rw [hG₁₃def]
      exact ThreeIterState.stepFocus_region_tree G₁₂ 2 [0]
        (sigmaGenData T₁.σ G₁₂ 2 (e3TripleDatumZeroTwo 2 (by decide))) Tp₂
        (e3TripleNodeZeroTwo 2 (by decide)) Xi₂ Xj₂ hG₁₂ hTs₂ 0
    have htab₁₃₀ : (G₁₃.trees 0).tab [1, 0] = some (e3TripleDatumOneZero 0) := by
      have htab : (G₁₃.trees 0).tab = (G₁₂.trees 0).tab := by
        rw [hG₁₃def]
        exact ThreeIterState.stepFocus_tab_all G₁₂ 2 [0]
          (sigmaGenData T₁.σ G₁₂ 2 (e3TripleDatumZeroTwo 2 (by decide))) Tp₂
          (e3TripleNodeZeroTwo 2 (by decide)) Xi₂ Xj₂ hG₁₂ hTs₂ 0
      rw [htab]
      exact htab₀
    have hat₁₃₀ : (G₁₃.trees 0).region.tree.atPath [1, 0] =
        some (e3TripleNodeOneZero 0) := by
      rw [htree₁₃₀]
      exact hat₀
    have hf₁₃₀ : (G₁₃.trees 0).fund = fund := by
      have hf : (G₁₃.trees 0).fund = (G₁₂.trees 0).fund := by
        rw [hG₁₃def]
        exact ThreeIterState.stepFocus_fund G₁₂ 2 [0]
          (sigmaGenData T₁.σ G₁₂ 2 (e3TripleDatumZeroTwo 2 (by decide))) Tp₂
          (e3TripleNodeZeroTwo 2 (by decide)) Xi₂ Xj₂ hG₁₂ hTs₂ 0
      rw [hf]
      exact hf₀
    have hroom₁₃₀ : (G₁₃.trees 0).strong.bound + 1 <
        (e3TripleNodeOneZero 0).children.length := by
      have hbb : (G₁₃.trees 0).strong.bound = G₁₃.bound :=
        ThreeIterState.bound_eq G₁₃ 0
      rw [hbb, hb₁₃, e3TripleNodeOneZero_children_length_zero]
      decide
    obtain ⟨Tp₀, hTs₀, Xi₀, Xj₀, hmax₀, hfs₀⟩ :=
      bfsStepFocusTableAt_of_e3Tree_one_zero hfund hT₁tab hT₁σ hG₁₃ 0
        hcr₁₃₀ hns₁₃₀ hq₁₃₀ hdes₁₃₀ htab₁₃₀ hat₁₃₀ hroom₁₃₀ hf₁₃₀
    set G₁₄ := G₁₃.stepFocus 0 [1]
        (sigmaGenData T₁.σ G₁₃ 0 (e3TripleDatumOneZero 0)) Tp₀
        (e3TripleNodeOneZero 0) Xi₀ Xj₀ hG₁₃ hTs₀ with hG₁₄def
    have hG₁₄ : G₁₄.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₀
    have hb₁₄ : G₁₄.bound = 14 := by
      have h := ThreeIterState.stepFocus_bound G₁₃ 0 [1]
        (sigmaGenData T₁.σ G₁₃ 0 (e3TripleDatumOneZero 0)) Tp₀
        (e3TripleNodeOneZero 0) Xi₀ Xj₀ hG₁₃ hTs₀
      rw [hb₁₃, hmax₀, e3TripleNodeOneZero_children_length_zero] at h
      exact h
    have hlab₁₃ : (G₁₃.trees 0).region.labelAt [1] = 2 := by
      have hat : (G₁₃.trees 0).region.tree.atPath [1] = some (e3TripleNodeOne 0) := by
        rw [htree₁₃₀, htree₀]
        exact bfsTripleInitial_trees_atPath_one hfund 0
      rw [Region.labelAt_of_atPath hat]
      exact label_levelTwo _
    have hqval₁₃ : (G₁₃.trees 0).build.quota [1] = 7 := by
      rw [hb₁₃₀]
      omega
    have hent₁₄ : (G₁₄.trees 0).play.entries = [(1, 10), (1, 11), (2, 6), (1, 15)] := by
      rw [hG₁₄def]
      rw [ThreeIterState.stepFocus_play_entries_of_eq]
      show ledgerStep (G₁₃.trees 0).play.entries
          ((G₁₃.trees 0).region.labelAt [1])
          ((G₁₃.trees 0).build.quota [1] - 1)
          (e3TripleNodeOneZero 0).children.length
          ((sigmaGenData T₁.σ G₁₃ 0 (e3TripleDatumOneZero 0)).label : Ordinal) =
        [(1, 10), (1, 11), (2, 6), (1, 15)]
      rw [hent₁₃, hlab₁₃, hqval₁₃]
      have hchild : (e3TripleNodeOneZero (0 : Fin 3)).children.length = 15 := by
        simpa using e3TripleNodeOneZero_children_length_zero
      have hFlab : (sigmaGenData T₁.σ G₁₃ 0 (e3TripleDatumOneZero 0)).label = 1 := by
        rw [sigmaGenData_label]
        rfl
      rw [hchild, hFlab]
      simp [ledgerStep]
    -- Step 3: tree 1 at `[0, 2]` (bound 14, room `15 < 16`, `commonMax 15`).
    obtain ⟨hb₁, hcr₁, hnsR₁, hqR₁, hns0₁, hq0₁, hns1₁, hq1₁, htab₁, hat₁, hf₁, htree₁⟩ :=
      hpost₁₂ 1
    have hb₁₄₁ : (G₁₄.trees 1).build = (G₁₂.trees 1).build := by
      rw [hG₁₄def]
      rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      rw [hG₁₃def]
      rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have hcr₁₄₁ : (G₁₄.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1]} := by
      rw [hb₁₄₁]
      exact hcr₁
    have hns₁₄₁ : (G₁₄.trees 1).build.nextSlot [0] = 2 := by
      rw [hb₁₄₁]
      exact hns0₁
    have hq₁₄₁ : 0 < (G₁₄.trees 1).build.quota [0] := by
      rw [hb₁₄₁]
      omega
    have hdes₁₄₁ : (G₁₄.trees 1).build.IsBfsDesignated [0, 2] := by
      rw [hb₁₄₁, hb₁]
      exact BuildState.isBfsDesignated_zero_two_of_four_creates
        ((1 : Fin 3).val + 2) (7 - (1 : Fin 3).val)
        (e3TripleNodeZeroZero 1).children.length
        (e3TripleNodeZeroOne 1).children.length (by decide)
        (bfsTripleInitial_trees_created hfund 1)
        (bfsTripleInitial_trees_nextSlot hfund 1)
        (bfsTripleInitial_trees_quota hfund 1)
    have htab₁₄₁ : (G₁₄.trees 1).tab [0, 2] = some (e3TripleDatumZeroTwo 1 (by decide)) := by
      have htab : (G₁₄.trees 1).tab = (G₁₂.trees 1).tab := by
        rw [hG₁₄def]
        rw [ThreeIterState.stepFocus_tab_all G₁₃ 0 [1]
          (sigmaGenData T₁.σ G₁₃ 0 (e3TripleDatumOneZero 0)) Tp₀
          (e3TripleNodeOneZero 0) Xi₀ Xj₀ hG₁₃ hTs₀ 1]
        rw [hG₁₃def]
        rw [ThreeIterState.stepFocus_tab_all G₁₂ 2 [0]
          (sigmaGenData T₁.σ G₁₂ 2 (e3TripleDatumZeroTwo 2 (by decide))) Tp₂
          (e3TripleNodeZeroTwo 2 (by decide)) Xi₂ Xj₂ hG₁₂ hTs₂ 1]
      rw [htab]
      exact htab₀₂₁
    have hat₁₄₁ : (G₁₄.trees 1).region.tree.atPath [0, 2] =
        some (e3TripleNodeZeroTwo 1 (by decide)) := by
      have htree : (G₁₄.trees 1).region.tree = (G₁₂.trees 1).region.tree := by
        rw [hG₁₄def]
        rw [ThreeIterState.stepFocus_region_tree G₁₃ 0 [1]
          (sigmaGenData T₁.σ G₁₃ 0 (e3TripleDatumOneZero 0)) Tp₀
          (e3TripleNodeOneZero 0) Xi₀ Xj₀ hG₁₃ hTs₀ 1]
        rw [hG₁₃def]
        rw [ThreeIterState.stepFocus_region_tree G₁₂ 2 [0]
          (sigmaGenData T₁.σ G₁₂ 2 (e3TripleDatumZeroTwo 2 (by decide))) Tp₂
          (e3TripleNodeZeroTwo 2 (by decide)) Xi₂ Xj₂ hG₁₂ hTs₂ 1]
      rw [htree]
      exact hat₀₂₁
    have hf₁₄₁ : (G₁₄.trees 1).fund = fund := by
      have hf : (G₁₄.trees 1).fund = (G₁₂.trees 1).fund := by
        rw [hG₁₄def]
        rw [ThreeIterState.stepFocus_fund G₁₃ 0 [1]
          (sigmaGenData T₁.σ G₁₃ 0 (e3TripleDatumOneZero 0)) Tp₀
          (e3TripleNodeOneZero 0) Xi₀ Xj₀ hG₁₃ hTs₀ 1]
        rw [hG₁₃def]
        rw [ThreeIterState.stepFocus_fund G₁₂ 2 [0]
          (sigmaGenData T₁.σ G₁₂ 2 (e3TripleDatumZeroTwo 2 (by decide))) Tp₂
          (e3TripleNodeZeroTwo 2 (by decide)) Xi₂ Xj₂ hG₁₂ hTs₂ 1]
      rw [hf]
      exact hf₁
    have hroom₁₄₁ : (G₁₄.trees 1).strong.bound + 1 <
        (e3TripleNodeZeroTwo 1 (by decide)).children.length := by
      have hbb : (G₁₄.trees 1).strong.bound = G₁₄.bound :=
        ThreeIterState.bound_eq G₁₄ 1
      rw [hbb, hb₁₄, e3TripleNodeZeroTwo_children_length_one]
      decide
    obtain ⟨Tp₁, hTs₁, Xi₁, Xj₁, hmax₁, hfs₁⟩ :=
      bfsStepFocusTableAt_of_e3Tree_zero_two hfund hT₁tab hT₁σ hG₁₄ 1 (by decide)
        hcr₁₄₁ hns₁₄₁ hq₁₄₁ hdes₁₄₁ htab₁₄₁ hat₁₄₁ hroom₁₄₁ hf₁₄₁
    set G₁₅ := G₁₄.stepFocus 1 [0]
        (sigmaGenData T₁.σ G₁₄ 1 (e3TripleDatumZeroTwo 1 (by decide))) Tp₁
        (e3TripleNodeZeroTwo 1 (by decide)) Xi₁ Xj₁ hG₁₄ hTs₁ with hG₁₅def
    have hb₁₅ : G₁₅.bound = 15 := by
      have h := ThreeIterState.stepFocus_bound G₁₄ 1 [0]
        (sigmaGenData T₁.σ G₁₄ 1 (e3TripleDatumZeroTwo 1 (by decide))) Tp₁
        (e3TripleNodeZeroTwo 1 (by decide)) Xi₁ Xj₁ hG₁₄ hTs₁
      rw [hb₁₄, hmax₁, e3TripleNodeZeroTwo_children_length_one] at h
      exact h
    have hentries₁₅ : (G₁₅.trees 0).play.entries = [(1, 10), (1, 11), (2, 6), (1, 15)] := by
      rw [hG₁₅def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      exact hent₁₄
    have hunf₁₅ : ¬ G₁₅.Complete := by
      intro hcomp
      have hunf : (G₁₅.trees 0).play.Unfinished :=
        ⟨(2, 6), by rw [hentries₁₅]; simp, by decide⟩
      exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
    -- Post-round-5 preservation facts.
    have htabG₁₅ : ∀ t : Fin 3,
        (G₁₅.trees t).tab = ((bfsTripleInitial fund hfund).trees t).tab := by
      intro t
      rw [hG₁₅def, ThreeIterState.stepFocus_tab_all, hG₁₄def,
        ThreeIterState.stepFocus_tab_all, hG₁₃def,
        ThreeIterState.stepFocus_tab_all,
        ThreeIterState.bfsBalancedRound_tab hround₄',
        ThreeIterState.bfsBalancedRound_tab hround₃',
        ThreeIterState.bfsBalancedRound_tab hround₂',
        ThreeIterState.balancedRound_tab hround₁']
    have htreeG₁₅ : ∀ t : Fin 3,
        (G₁₅.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htree₁₂⟩ := hpost₁₂ t
      rw [hG₁₅def, ThreeIterState.stepFocus_region_tree, hG₁₄def,
        ThreeIterState.stepFocus_region_tree, hG₁₃def,
        ThreeIterState.stepFocus_region_tree, htree₁₂]
    have hfG₁₅ : ∀ t : Fin 3,
        (G₁₅.trees t).fund = ((bfsTripleInitial fund hfund).trees t).fund := by
      intro t
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hf₁₂, _⟩ := hpost₁₂ t
      rw [hG₁₅def, ThreeIterState.stepFocus_fund, hG₁₄def,
        ThreeIterState.stepFocus_fund, hG₁₃def,
        ThreeIterState.stepFocus_fund, bfsTripleInitial_trees_fund hfund t]
      exact hf₁₂
    have hpost₁₅ : ∀ t : Fin 3,
        (G₁₅.trees t).tab [1, 0] = some (e3TripleDatumOneZero t) ∧
        (G₁₅.trees t).region.tree.atPath [1, 0] = some (e3TripleNodeOneZero t) ∧
        (G₁₅.trees t).fund = fund ∧
        (G₁₅.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [htabG₁₅ t]
        exact bfsTripleInitial_trees_tab_one_zero hfund t
      · rw [htreeG₁₅ t]
        exact bfsTripleInitial_trees_atPath_one_zero hfund t
      · rw [hfG₁₅ t]
        exact bfsTripleInitial_trees_fund hfund t
      · exact htreeG₁₅ t
    have htab₀₂₁' : (G₁₅.trees 1).tab [0, 2] =
        some (e3TripleDatumZeroTwo 1 (by decide)) := by
      rw [htabG₁₅ 1]
      exact bfsTripleInitial_trees_tab_zero_two hfund 1 (by decide)
    have hat₀₂₁' : (G₁₅.trees 1).region.tree.atPath [0, 2] =
        some (e3TripleNodeZeroTwo 1 (by decide)) := by
      rw [htreeG₁₅ 1]
      exact bfsTripleInitial_trees_atPath_zero_two hfund 1 (by decide)
    have htab₀₂₂' : (G₁₅.trees 2).tab [0, 2] =
        some (e3TripleDatumZeroTwo 2 (by decide)) := by
      rw [htabG₁₅ 2]
      exact bfsTripleInitial_trees_tab_zero_two hfund 2 (by decide)
    have hat₀₂₂' : (G₁₅.trees 2).region.tree.atPath [0, 2] =
        some (e3TripleNodeZeroTwo 2 (by decide)) := by
      rw [htreeG₁₅ 2]
      exact bfsTripleInitial_trees_atPath_zero_two hfund 2 (by decide)
    -- Post-round-5 build facts, tree 0 (round-5 create at `[1, 0]`).
    have hb₁₅₀ : (G₁₅.trees 0).build =
        ((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length := by
      have h1 : (G₁₅.trees 0).build = (G₁₄.trees 0).build := by
        rw [hG₁₅def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      have h2 : (G₁₄.trees 0).build =
          (G₁₃.trees 0).build.create [1] [1, 0]
            (e3TripleNodeOneZero 0).children.length := by
        rw [hG₁₄def]
        rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
          hns₁₃₀, List.cons_append, List.nil_append]
      have h3 : (G₁₃.trees 0).build = (G₁₂.trees 0).build := by
        rw [hG₁₃def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      rw [h1, h2, h3, hb₀]
    have hcr₁₅₀ : (G₁₅.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0]} := by
      rw [hb₁₅₀]
      ext x
      simp only [BuildState.create_mem_created,
        bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    have hnsR₁₅₀ : (G₁₅.trees 0).build.nextSlot [] = 2 := by
      show Nat.find (exists_missing_slot (G₁₅.trees 0).build []) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₅₀]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₁₅₀]
    have hqR₁₅₀ : (G₁₅.trees 0).build.quota [] = 0 := by
      rw [hb₁₅₀]
      have h2 := BuildState.create_quota_other
        (B := ((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length))
        (p := [1]) (q := [1, 0]) (x := []) (qq := (e3TripleNodeOneZero 0).children.length)
        (by decide) (by decide)
      rw [h2, ← hb₀]
      exact hqR₀
    have hns0₁₅₀ : (G₁₅.trees 0).build.nextSlot [0] = 2 := by
      show Nat.find (exists_missing_slot (G₁₅.trees 0).build [0]) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₅₀]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₁₅₀]
    have hq0₁₅₀ : (G₁₅.trees 0).build.quota [0] = 0 := by
      rw [hb₁₅₀]
      have h1 := BuildState.create_quota_other
        (B := ((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length))
        (p := [1]) (q := [1, 0]) (x := [0]) (qq := (e3TripleNodeOneZero 0).children.length)
        (by decide) (by decide)
      rw [h1, ← hb₀]
      omega
    have hns1₁₅₀ : (G₁₅.trees 0).build.nextSlot [1] = 1 := by
      show Nat.find (exists_missing_slot (G₁₅.trees 0).build [1]) = 1
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₅₀]
        decide
      · intro m hm
        have hm0 : m = 0 := by omega
        subst hm0
        simp [hcr₁₅₀]
    have hq1₁₅₀ : (G₁₅.trees 0).build.quota [1] = 6 := by
      rw [hb₁₅₀]
      have h1 := BuildState.create_quota_parent
        (B := ((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length))
        (p := [1]) (q := [1, 0]) (qq := (e3TripleNodeOneZero 0).children.length)
        (by simp)
      rw [h1, ← hb₀]
      omega
    -- Post-round-5 build facts, tree 1 (round-5 create at `[0, 2]`).
    have hb₁₅₁ : (G₁₅.trees 1).build =
        ((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length := by
      have h1 : (G₁₅.trees 1).build =
          (G₁₄.trees 1).build.create [0] [0, 2]
            (e3TripleNodeZeroTwo 1 (by decide)).children.length := by
        rw [hG₁₅def]
        rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
          hns₁₄₁, List.cons_append, List.nil_append]
      have h2 : (G₁₄.trees 1).build = (G₁₂.trees 1).build := by
        rw [hG₁₄def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
        rw [hG₁₃def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      rw [h1, h2, hb₁]
    have hcr₁₅₁ : (G₁₅.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2]} := by
      rw [hb₁₅₁]
      ext x
      simp only [BuildState.create_mem_created,
        bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    have hnsR₁₅₁ : (G₁₅.trees 1).build.nextSlot [] = 2 := by
      show Nat.find (exists_missing_slot (G₁₅.trees 1).build []) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₅₁]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₁₅₁]
    have hqR₁₅₁ : (G₁₅.trees 1).build.quota [] = 0 := by
      rw [hb₁₅₁]
      have h2 := BuildState.create_quota_other
        (B := ((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length))
        (p := [0]) (q := [0, 2]) (x := []) (qq := (e3TripleNodeZeroTwo 1 (by decide)).children.length)
        (by decide) (by decide)
      rw [h2, ← hb₁]
      exact hqR₁
    have hns0₁₅₁ : (G₁₅.trees 1).build.nextSlot [0] = 3 := by
      show Nat.find (exists_missing_slot (G₁₅.trees 1).build [0]) = 3
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₅₁]
        decide
      · intro m hm
        have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases hm012 with rfl | rfl | rfl <;> simp [hcr₁₅₁]
    have hq0₁₅₁ : (G₁₅.trees 1).build.quota [0] = 0 := by
      rw [hb₁₅₁]
      have h1 := BuildState.create_quota_parent
        (B := ((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length))
        (p := [0]) (q := [0, 2]) (qq := (e3TripleNodeZeroTwo 1 (by decide)).children.length)
        (by simp)
      rw [h1, ← hb₁]
      omega
    have hns1₁₅₁ : (G₁₅.trees 1).build.nextSlot [1] = 0 := by
      show Nat.find (exists_missing_slot (G₁₅.trees 1).build [1]) = 0
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₅₁]
        decide
      · intro m hm
        omega
    have hq1₁₅₁ : (G₁₅.trees 1).build.quota [1] = 6 := by
      rw [hb₁₅₁]
      have h1 := BuildState.create_quota_other
        (B := ((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length))
        (p := [0]) (q := [0, 2]) (x := [1]) (qq := (e3TripleNodeZeroTwo 1 (by decide)).children.length)
        (by decide) (by decide)
      rw [h1, ← hb₁]
      omega
    -- Post-round-5 build facts, tree 2 (round-5 create at `[0, 2]`).
    have hb₁₅₂ : (G₁₅.trees 2).build =
        ((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length := by
      have h1 : (G₁₅.trees 2).build = (G₁₄.trees 2).build := by
        rw [hG₁₅def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      have h2 : (G₁₄.trees 2).build = (G₁₃.trees 2).build := by
        rw [hG₁₄def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      have h3 : (G₁₃.trees 2).build =
          (G₁₂.trees 2).build.create [0] [0, 2]
            (e3TripleNodeZeroTwo 2 (by decide)).children.length := by
        rw [hG₁₃def]
        rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
          hns0₂, List.cons_append, List.nil_append]
      rw [h1, h2, h3, hb₂]
    have hcr₁₅₂ : (G₁₅.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2]} := by
      rw [hb₁₅₂]
      ext x
      simp only [BuildState.create_mem_created,
        bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    have hnsR₁₅₂ : (G₁₅.trees 2).build.nextSlot [] = 2 := by
      show Nat.find (exists_missing_slot (G₁₅.trees 2).build []) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₅₂]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₁₅₂]
    have hqR₁₅₂ : (G₁₅.trees 2).build.quota [] = 0 := by
      rw [hb₁₅₂]
      have h2 := BuildState.create_quota_other
        (B := ((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length))
        (p := [0]) (q := [0, 2]) (x := []) (qq := (e3TripleNodeZeroTwo 2 (by decide)).children.length)
        (by decide) (by decide)
      rw [h2, ← hb₂]
      exact hqR₂
    have hns0₁₅₂ : (G₁₅.trees 2).build.nextSlot [0] = 3 := by
      show Nat.find (exists_missing_slot (G₁₅.trees 2).build [0]) = 3
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₅₂]
        decide
      · intro m hm
        have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases hm012 with rfl | rfl | rfl <;> simp [hcr₁₅₂]
    have hq0₁₅₂ : (G₁₅.trees 2).build.quota [0] = 1 := by
      rw [hb₁₅₂]
      have h1 := BuildState.create_quota_parent
        (B := ((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length))
        (p := [0]) (q := [0, 2]) (qq := (e3TripleNodeZeroTwo 2 (by decide)).children.length)
        (by simp)
      rw [h1, ← hb₂]
      omega
    have hns1₁₅₂ : (G₁₅.trees 2).build.nextSlot [1] = 0 := by
      show Nat.find (exists_missing_slot (G₁₅.trees 2).build [1]) = 0
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₅₂]
        decide
      · intro m hm
        omega
    have hq1₁₅₂ : (G₁₅.trees 2).build.quota [1] = 5 := by
      rw [hb₁₅₂]
      have h1 := BuildState.create_quota_other
        (B := ((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length))
        (p := [0]) (q := [0, 2]) (x := [1]) (qq := (e3TripleNodeZeroTwo 2 (by decide)).children.length)
        (by decide) (by decide)
      rw [h1, ← hb₂]
      omega
    exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, hround₁', hround₂, hround₃,
      hround₄, ⟨2, 0, 1, T₁, T₁, G₁₃, G₁₄, by decide, by decide, by decide,
        Or.inl ⟨rfl, hfs₂⟩, ⟨rfl, hfs₀⟩, ⟨rfl, hfs₁⟩⟩,
      hb₁₅, hentries₁₅, hunf₁₅, htab₀₂₁', hat₀₂₁', htab₀₂₂', hat₀₂₂',
      hb₁₅₀, hcr₁₅₀, hnsR₁₅₀, hqR₁₅₀, hns0₁₅₀, hq0₁₅₀, hns1₁₅₀, hq1₁₅₀,
      hb₁₅₁, hcr₁₅₁, hnsR₁₅₁, hqR₁₅₁, hns0₁₅₁, hq0₁₅₁, hns1₁₅₁, hq1₁₅₁,
      hb₁₅₂, hcr₁₅₂, hnsR₁₅₂, hqR₁₅₂, hns0₁₅₂, hq0₁₅₂, hns1₁₅₂, hq1₁₅₂,
      hpost₁₅⟩
  · -- Round 1's first step cannot be a leaf step: at the initial
    -- state the designated position `[0]` holds a level-two node
    -- (label `2`), not a leaf node (label `0`).
    obtain ⟨p, n, nq, hG, hfresh, hT', hleaf, -⟩ := hleaf₁
    obtain ⟨p₂, n₂, nq₂, hp₂, hq₂, hdes₂, hat₂, hnq₂, -⟩ := hleaf
    have hp0 : p₂ = [] := by
      have hc := bfsTripleInitial_trees_created hfund t₁
      rw [hc, Finset.mem_singleton] at hp₂
      exact hp₂
    have hns0 : ((bfsTripleInitial fund hfund).trees t₁).build.nextSlot [] = 0 :=
      bfsTripleInitial_trees_nextSlot hfund t₁
    rw [hp0, hns0, List.nil_append] at hat₂
    have hat0 := bfsTripleInitial_trees_atPath_zero hfund t₁
    have heq : nq₂ = e3TripleNode t₁ := Option.some.inj (hat₂.symm.trans hat0)
    have hlab : (e3TripleNode t₁).label = 0 := by
      rw [← heq]
      exact congrArg WTree.label hnq₂
    have hlab2 : (e3TripleNode t₁).label = 2 := label_levelTwo _
    rw [hlab] at hlab2
    exact absurd hlab2 two_ne_zero.symm

end E3FifthRound

section E3SixthRound

/-! The `[1, 1]`, `[1, 0]` (five-create) and `[0, 3]` focus-step lemmas; the APIs they use live
in `E3OneOneApi` / `E3ZeroThreeApi` above (and `E3OneZeroApi` for `[1, 0]`). Round 6 splits three
ways: tree `0` designates `[1, 1]`, tree `1` designates `[1, 0]`, tree `2` designates `[0, 3]`;
the steps are applied in `bfsFam_round_order` order (tree 1, then 2, then 0, with `C = 17, 18, 19`
and bounds 15, 16, 17). -/

/-- The focus step at `[1, 1]` after round 5: the mirror of
`bfsStepFocusTableAt_of_e3Tree_one_zero` for the second leaf list of
group `1`, under BFS designation. The state `G` is the post-round-5
state (created `{[], [0], [1], [0, 0], [0, 1], [1, 0]}`, next slot `1` at `[1]`,
quota positive at `[1]`); room is
`bound + 1 < (e3TripleNodeOneOne t).children.length` (`19, 21, 23`
on trees `0, 1, 2`), which holds at tree `0`'s turn in round 6
(bound 17 against `C = 19`). -/
theorem bfsStepFocusTableAt_of_e3Tree_one_one
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0]})
    (hns : (G.trees t).build.nextSlot [1] = 1)
    (hquota : 0 < (G.trees t).build.quota [1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 1])
    (htab : (G.trees t).tab [1, 1] = some (e3TripleDatumOneOne t))
    (hat : (G.trees t).region.tree.atPath [1, 1] = some (e3TripleNodeOneOne t))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeOneOne t).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeOneOne t).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [1] (sigmaGenData T.σ G t (e3TripleDatumOneOne t)) Tp
          (e3TripleNodeOneOne t) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumOneOne t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumOneOne t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumOneOne t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumOneOne t).pos.1 = e3TripleNodeOneOne t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeOneOne t).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeOneOne t).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumOneOne t) with hFdef
  have hgen : T.genData G t [t.val, 1, 1] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_one_one hTtab t
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeOneOne t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumOneOne t).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeOneOne t).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeOneOne t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeOneOne t).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumOneOne t } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumOneOne t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumOneOne t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumOneOne t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumOneOne t).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumOneOne t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeOneOne t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeOneOne t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [1] F Tp (e3TripleNodeOneOne t) Xi Xj =
      (G.trees t).step [1] (e3TripleDatumOneOne t) Tp₂
        (e3TripleNodeOneOne t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[1], [t.val, 1, 1], F, Tp, e3TripleNodeOneOne t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[1], e3TripleDatumOneOne t, Tp₂, e3TripleNodeOneOne t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- The focus step at `[1, 0]` after round 5, for tree `1`: the
five-create version of `bfsStepFocusTableAt_of_e3Tree_one_zero` (the
four-create version does not apply: tree `1`'s created set after
round 5 is `{[], [0], [1], [0, 0], [0, 1], [0, 2]}`). The state `G`
is the post-round-5 state (next slot `0` at `[1]`, quota positive at
`[1]`); room is `bound + 1 < (e3TripleNodeOneZero t).children.length`
(`15, 17, 22` on trees `0, 1, 2`), which holds at tree `1`'s turn in
round 6 (bound 15 against `C = 17`). -/
theorem bfsStepFocusTableAt_of_e3Tree_one_zero_five
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2]})
    (hns : (G.trees t).build.nextSlot [1] = 0)
    (hquota : 0 < (G.trees t).build.quota [1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 0])
    (htab : (G.trees t).tab [1, 0] = some (e3TripleDatumOneZero t))
    (hat : (G.trees t).region.tree.atPath [1, 0] = some (e3TripleNodeOneZero t))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeOneZero t).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeOneZero t).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [1] (sigmaGenData T.σ G t (e3TripleDatumOneZero t)) Tp
          (e3TripleNodeOneZero t) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumOneZero t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumOneZero t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumOneZero t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumOneZero t).pos.1 = e3TripleNodeOneZero t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeOneZero t).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeOneZero t).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumOneZero t) with hFdef
  have hgen : T.genData G t [t.val, 1, 0] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_one_zero hTtab t
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeOneZero t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumOneZero t).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeOneZero t).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeOneZero t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeOneZero t).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumOneZero t } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumOneZero t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumOneZero t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumOneZero t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumOneZero t).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumOneZero t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeOneZero t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeOneZero t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [1] F Tp (e3TripleNodeOneZero t) Xi Xj =
      (G.trees t).step [1] (e3TripleDatumOneZero t) Tp₂
        (e3TripleNodeOneZero t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[1], [t.val, 1, 0], F, Tp, e3TripleNodeOneZero t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[1], e3TripleDatumOneZero t, Tp₂, e3TripleNodeOneZero t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- The focus step at `[0, 3]` after round 5: the mirror of
`bfsStepFocusTableAt_of_e3Tree_zero_two` for the fourth leaf list of
group `0`, under BFS designation. The state `G` is the post-round-5
state (created `{[], [0], [1], [0, 0], [0, 1], [0, 2]}`, next slot `3` at `[0]`,
quota positive at `[0]`); room is
`bound + 1 < (e3TripleNodeZeroThree t ht).children.length` (`18` on
tree `2`), which holds at tree `2`'s turn in round 6 (bound 16 against
`C = 18`). The hypothesis `ht : 2 ≤ t.val` is needed because only
tree `2` has a `[0, 3]` node. -/
theorem bfsStepFocusTableAt_of_e3Tree_zero_three
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3) (ht : 2 ≤ t.val)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2]})
    (hns : (G.trees t).build.nextSlot [0] = 3)
    (hquota : 0 < (G.trees t).build.quota [0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 3])
    (htab : (G.trees t).tab [0, 3] = some (e3TripleDatumZeroThree t ht))
    (hat : (G.trees t).region.tree.atPath [0, 3] = some (e3TripleNodeZeroThree t ht))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeZeroThree t ht).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeZeroThree t ht).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [0] (sigmaGenData T.σ G t (e3TripleDatumZeroThree t ht)) Tp
          (e3TripleNodeZeroThree t ht) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumZeroThree t ht).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumZeroThree t ht).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumZeroThree t ht).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumZeroThree t ht).pos.1 = e3TripleNodeZeroThree t ht :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeZeroThree t ht).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeZeroThree t ht).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumZeroThree t ht) with hFdef
  have hgen : T.genData G t [t.val, 0, 3] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_zero_three hTtab t ht
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeZeroThree t ht := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumZeroThree t ht).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeZeroThree t ht).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeZeroThree t ht) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeZeroThree t ht).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumZeroThree t ht } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumZeroThree t ht := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumZeroThree t ht).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumZeroThree t ht).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumZeroThree t ht).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumZeroThree t ht).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeZeroThree t ht) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeZeroThree t ht) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [0] F Tp (e3TripleNodeZeroThree t ht) Xi Xj =
      (G.trees t).step [0] (e3TripleDatumZeroThree t ht) Tp₂
        (e3TripleNodeZeroThree t ht) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[0], [t.val, 0, 3], F, Tp, e3TripleNodeZeroThree t ht, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[0], e3TripleDatumZeroThree t ht, Tp₂, e3TripleNodeZeroThree t ht, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- Round 6 of the E3 BFS family: three focus steps, split by tree --
tree `1` at `[1, 0]` (bound 15, room `16 < 17`), tree `2` at `[0, 3]`
(bound 16, room `17 < 18`), tree `0` at `[1, 1]` (bound 17, room
`18 < 19`) -- taking the shared bound from `15` to `18`. Tree `0`'s
entries become `[(1, 10), (1, 11), (1, 15), (2, 5), (1, 19)]`: the round-6 step
at `[1, 1]` (label `2` at `[1]`, `quota [1] = 6`) erases `(2, 6)` and
books `(2, 5)` and `(1, 19)`. The post-round-6 setup facts are stated
for round 7: each tree's build is its initial build with a `[0]`
create (round 1), a `[1]` create (round 2), a `[0, 0]` create
(round 3), a `[0, 1]` create (round 4), its round-5 create
(`[1, 0]` on tree `0`, `[0, 2]` on trees `1` and `2`) and its round-6
create (`[1, 1]` on tree `0`, `[1, 0]` on tree `1`, `[0, 3]` on
tree `2`); tree `0` has next slot `2` at `[1]` with quota `5`, tree `1`
has next slot `1` at `[1]` with quota `5`, tree `2` has next slot `4`
at `[0]` with quota `0` (so tree `0`'s next designated position is
`[1, 2]`, tree `1`'s is `[1, 1]` and tree `2`'s is `[1, 0]`). -/
theorem bfsBalancedRound_six
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      G₁₈.bound = 18 ∧
      (G₁₈.trees 0).play.entries = [(1, 10), (1, 11), (1, 15), (2, 5), (1, 19)] ∧
      ¬ G₁₈.Complete ∧
      (G₁₈.trees 2).tab [0, 3] = some (e3TripleDatumZeroThree 2 (by decide)) ∧
      (G₁₈.trees 2).region.tree.atPath [0, 3] =
        some (e3TripleNodeZeroThree 2 (by decide)) ∧
      (G₁₈.trees 0).build =
        (((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 0).children.length ∧
      (G₁₈.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]} ∧
      (G₁₈.trees 0).build.nextSlot [] = 2 ∧
      (G₁₈.trees 0).build.quota [] = 0 ∧
      (G₁₈.trees 0).build.nextSlot [0] = 2 ∧
      (G₁₈.trees 0).build.quota [0] = 0 ∧
      (G₁₈.trees 0).build.nextSlot [1] = 2 ∧
      (G₁₈.trees 0).build.quota [1] = 5 ∧
      (G₁₈.trees 1).build =
        (((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 1).children.length ∧
      (G₁₈.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0]} ∧
      (G₁₈.trees 1).build.nextSlot [] = 2 ∧
      (G₁₈.trees 1).build.quota [] = 0 ∧
      (G₁₈.trees 1).build.nextSlot [0] = 3 ∧
      (G₁₈.trees 1).build.quota [0] = 0 ∧
      (G₁₈.trees 1).build.nextSlot [1] = 1 ∧
      (G₁₈.trees 1).build.quota [1] = 5 ∧
      (G₁₈.trees 2).build =
        (((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3]
          (e3TripleNodeZeroThree 2 (by decide)).children.length ∧
      (G₁₈.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3]} ∧
      (G₁₈.trees 2).build.nextSlot [] = 2 ∧
      (G₁₈.trees 2).build.quota [] = 0 ∧
      (G₁₈.trees 2).build.nextSlot [0] = 4 ∧
      (G₁₈.trees 2).build.quota [0] = 0 ∧
      (G₁₈.trees 2).build.nextSlot [1] = 0 ∧
      (G₁₈.trees 2).build.quota [1] = 5 ∧
      ∀ t : Fin 3,
        (G₁₈.trees t).tab [1, 1] = some (e3TripleDatumOneOne t) ∧
        (G₁₈.trees t).region.tree.atPath [1, 1] = some (e3TripleNodeOneOne t) ∧
        (G₁₈.trees t).fund = fund ∧
        (G₁₈.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, hround₁, hround₂, hround₃, hround₄, hround₅,
      hb₁₅, hent₁₅, _, _, _, _, _, hb₁₅₀, hcr₁₅₀, hnsR₁₅₀, hqR₁₅₀, hns0₁₅₀, hq0₁₅₀,
      hns1₁₅₀, hq1₁₅₀, hb₁₅₁, hcr₁₅₁, hnsR₁₅₁, hqR₁₅₁, hns0₁₅₁, hq0₁₅₁, hns1₁₅₁,
      hq1₁₅₁, hb₁₅₂, hcr₁₅₂, hnsR₁₅₂, hqR₁₅₂, hns0₁₅₂, hq0₁₅₂, hns1₁₅₂, hq1₁₅₂,
      hpost₁₅⟩ :=
    bfsBalancedRound_five hfund hTtab hσ
  have hround₅' := hround₅
  have hround₄' := hround₄
  have hround₃' := hround₃
  have hround₂' := hround₂
  have hround₁' := hround₁
  obtain ⟨t₁, _, _, U₁, U₂, _, _, _, _, _, hstep₁, hstep₂, hstep₃⟩ := hround₁
  have hU₂ : U₂ = U₁ := hstep₂.1
  have hT₁ : T₁ = U₂ := hstep₃.1
  rcases hstep₁ with ⟨hU₁T, -⟩ | hleaf₁
  · have hT₁tab : T₁.tab = e3TripleTab := by
      rw [hT₁, hU₂, hU₁T]
      exact hTtab
    have hT₁σ : T₁.σ.BoundRespecting := by
      rw [hT₁, hU₂, hU₁T]
      exact hσ
    have hG₁₅ : G₁₅.ThreeInv := ThreeIterState.bfsBalancedRound_threeInv hround₅'
    -- Post-round-5 preservation helpers (needed by steps 2 and 3, whose
    -- positions are not in round 5's conclusion).
    have htabG₁₅ : ∀ t : Fin 3,
        (G₁₅.trees t).tab = ((bfsTripleInitial fund hfund).trees t).tab := by
      intro t
      rw [ThreeIterState.bfsBalancedRound_tab hround₅',
        ThreeIterState.bfsBalancedRound_tab hround₄',
        ThreeIterState.bfsBalancedRound_tab hround₃',
        ThreeIterState.bfsBalancedRound_tab hround₂',
        ThreeIterState.balancedRound_tab hround₁']
    have htreeG₁₅ : ∀ t : Fin 3,
        (G₁₅.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      exact (hpost₁₅ t).2.2.2
    have hfG₁₅ : ∀ t : Fin 3,
        (G₁₅.trees t).fund = ((bfsTripleInitial fund hfund).trees t).fund := by
      intro t
      rw [(hpost₁₅ t).2.2.1]
      exact (bfsTripleInitial_trees_fund hfund t).symm
    -- Step 1: tree 1 at `[1, 0]` (bound 15, room `16 < 17`, `commonMax 16`).
    obtain ⟨htab₁, hat₁, hf₁, htree₁⟩ := hpost₁₅ 1
    have hq₁ : 0 < (G₁₅.trees 1).build.quota [1] := by
      rw [hq1₁₅₁]
      decide
    have hdes₁ : (G₁₅.trees 1).build.IsBfsDesignated [1, 0] := by
      rw [hb₁₅₁]
      exact BuildState.isBfsDesignated_one_zero_of_five_creates
        ((1 : Fin 3).val + 2) (7 - (1 : Fin 3).val)
        (e3TripleNodeZeroZero 1).children.length
        (e3TripleNodeZeroOne 1).children.length
        (e3TripleNodeZeroTwo 1 (by decide)).children.length (by decide) (by decide)
        (bfsTripleInitial_trees_created hfund 1)
        (bfsTripleInitial_trees_nextSlot hfund 1)
        (bfsTripleInitial_trees_quota hfund 1)
    have hroom₁ : (G₁₅.trees 1).strong.bound + 1 <
        (e3TripleNodeOneZero 1).children.length := by
      have hbb : (G₁₅.trees 1).strong.bound = G₁₅.bound :=
        ThreeIterState.bound_eq G₁₅ 1
      rw [hbb, hb₁₅, e3TripleNodeOneZero_children_length_one]
      decide
    obtain ⟨Tp₁, hTs₁, Xi₁, Xj₁, hmax₁, hfs₁⟩ :=
      bfsStepFocusTableAt_of_e3Tree_one_zero_five hfund hT₁tab hT₁σ hG₁₅ 1
        hcr₁₅₁ hns1₁₅₁ hq₁ hdes₁ htab₁ hat₁ hroom₁ hf₁
    set G₁₆ := G₁₅.stepFocus 1 [1]
        (sigmaGenData T₁.σ G₁₅ 1 (e3TripleDatumOneZero 1)) Tp₁
        (e3TripleNodeOneZero 1) Xi₁ Xj₁ hG₁₅ hTs₁ with hG₁₆def
    have hG₁₆ : G₁₆.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₁
    have hb₁₆ : G₁₆.bound = 16 := by
      have h := ThreeIterState.stepFocus_bound G₁₅ 1 [1]
        (sigmaGenData T₁.σ G₁₅ 1 (e3TripleDatumOneZero 1)) Tp₁
        (e3TripleNodeOneZero 1) Xi₁ Xj₁ hG₁₅ hTs₁
      rw [hb₁₅, hmax₁, e3TripleNodeOneZero_children_length_one] at h
      exact h
    have hent₁₆ : (G₁₆.trees 0).play.entries = [(1, 10), (1, 11), (2, 6), (1, 15)] := by
      rw [hG₁₆def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      exact hent₁₅
    -- Step 2: tree 2 at `[0, 3]` (bound 16, room `17 < 18`, `commonMax 17`).
    have hb₁₆₂ : (G₁₆.trees 2).build = (G₁₅.trees 2).build := by
      rw [hG₁₆def]
      exact ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
    have hcr₁₆₂ : (G₁₆.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2]} := by
      rw [hb₁₆₂]
      exact hcr₁₅₂
    have hns₁₆₂ : (G₁₆.trees 2).build.nextSlot [0] = 3 := by
      rw [hb₁₆₂]
      exact hns0₁₅₂
    have hq₂ : 0 < (G₁₆.trees 2).build.quota [0] := by
      rw [hb₁₆₂]
      omega
    have hdes₂ : (G₁₆.trees 2).build.IsBfsDesignated [0, 3] := by
      rw [hb₁₆₂, hb₁₅₂]
      exact BuildState.isBfsDesignated_zero_three_of_five_creates
        ((2 : Fin 3).val + 2) (7 - (2 : Fin 3).val)
        (e3TripleNodeZeroZero 2).children.length
        (e3TripleNodeZeroOne 2).children.length
        (e3TripleNodeZeroTwo 2 (by decide)).children.length (by decide)
        (bfsTripleInitial_trees_created hfund 2)
        (bfsTripleInitial_trees_nextSlot hfund 2)
        (bfsTripleInitial_trees_quota hfund 2)
    have htab₁₆₂ : (G₁₆.trees 2).tab [0, 3] =
        some (e3TripleDatumZeroThree 2 (by decide)) := by
      have htab : (G₁₆.trees 2).tab = (G₁₅.trees 2).tab := by
        rw [hG₁₆def]
        exact ThreeIterState.stepFocus_tab_all G₁₅ 1 [1]
          (sigmaGenData T₁.σ G₁₅ 1 (e3TripleDatumOneZero 1)) Tp₁
          (e3TripleNodeOneZero 1) Xi₁ Xj₁ hG₁₅ hTs₁ 2
      rw [htab, htabG₁₅ 2]
      exact bfsTripleInitial_trees_tab_zero_three hfund 2 (by decide)
    have hat₁₆₂ : (G₁₆.trees 2).region.tree.atPath [0, 3] =
        some (e3TripleNodeZeroThree 2 (by decide)) := by
      have htree : (G₁₆.trees 2).region.tree = (G₁₅.trees 2).region.tree := by
        rw [hG₁₆def]
        exact ThreeIterState.stepFocus_region_tree G₁₅ 1 [1]
          (sigmaGenData T₁.σ G₁₅ 1 (e3TripleDatumOneZero 1)) Tp₁
          (e3TripleNodeOneZero 1) Xi₁ Xj₁ hG₁₅ hTs₁ 2
      rw [htree, htreeG₁₅ 2]
      exact bfsTripleInitial_trees_atPath_zero_three hfund 2 (by decide)
    have hf₁₆₂ : (G₁₆.trees 2).fund = fund := by
      have hf : (G₁₆.trees 2).fund = (G₁₅.trees 2).fund := by
        rw [hG₁₆def]
        exact ThreeIterState.stepFocus_fund G₁₅ 1 [1]
          (sigmaGenData T₁.σ G₁₅ 1 (e3TripleDatumOneZero 1)) Tp₁
          (e3TripleNodeOneZero 1) Xi₁ Xj₁ hG₁₅ hTs₁ 2
      rw [hf, hfG₁₅ 2]
      exact bfsTripleInitial_trees_fund hfund 2
    have hroom₂ : (G₁₆.trees 2).strong.bound + 1 <
        (e3TripleNodeZeroThree 2 (by decide)).children.length := by
      have hbb : (G₁₆.trees 2).strong.bound = G₁₆.bound :=
        ThreeIterState.bound_eq G₁₆ 2
      rw [hbb, hb₁₆, e3TripleNodeZeroThree_children_length_two]
      decide
    obtain ⟨Tp₂, hTs₂, Xi₂, Xj₂, hmax₂, hfs₂⟩ :=
      bfsStepFocusTableAt_of_e3Tree_zero_three hfund hT₁tab hT₁σ hG₁₆ 2 (by decide)
        hcr₁₆₂ hns₁₆₂ hq₂ hdes₂ htab₁₆₂ hat₁₆₂ hroom₂ hf₁₆₂
    set G₁₇ := G₁₆.stepFocus 2 [0]
        (sigmaGenData T₁.σ G₁₆ 2 (e3TripleDatumZeroThree 2 (by decide))) Tp₂
        (e3TripleNodeZeroThree 2 (by decide)) Xi₂ Xj₂ hG₁₆ hTs₂ with hG₁₇def
    have hG₁₇ : G₁₇.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₂
    have hb₁₇ : G₁₇.bound = 17 := by
      have h := ThreeIterState.stepFocus_bound G₁₆ 2 [0]
        (sigmaGenData T₁.σ G₁₆ 2 (e3TripleDatumZeroThree 2 (by decide))) Tp₂
        (e3TripleNodeZeroThree 2 (by decide)) Xi₂ Xj₂ hG₁₆ hTs₂
      rw [hb₁₆, hmax₂, e3TripleNodeZeroThree_children_length_two] at h
      exact h
    have hent₁₇ : (G₁₇.trees 0).play.entries = [(1, 10), (1, 11), (2, 6), (1, 15)] := by
      rw [hG₁₇def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      exact hent₁₆
    -- Step 3: tree 0 at `[1, 1]` (bound 17, room `18 < 19`, `commonMax 18`).
    have hb₁₇₀ : (G₁₇.trees 0).build = (G₁₅.trees 0).build := by
      rw [hG₁₇def]
      rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      rw [hG₁₆def]
      rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have hcr₁₇₀ : (G₁₇.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0]} := by
      rw [hb₁₇₀]
      exact hcr₁₅₀
    have hns₁₇₀ : (G₁₇.trees 0).build.nextSlot [1] = 1 := by
      rw [hb₁₇₀]
      exact hns1₁₅₀
    have hq₀ : 0 < (G₁₇.trees 0).build.quota [1] := by
      rw [hb₁₇₀]
      omega
    have hdes₀ : (G₁₇.trees 0).build.IsBfsDesignated [1, 1] := by
      rw [hb₁₇₀, hb₁₅₀]
      exact BuildState.isBfsDesignated_one_one_of_five_creates
        ((0 : Fin 3).val + 2) (7 - (0 : Fin 3).val)
        (e3TripleNodeZeroZero 0).children.length
        (e3TripleNodeZeroOne 0).children.length
        (e3TripleNodeOneZero 0).children.length (by decide) (by decide)
        (bfsTripleInitial_trees_created hfund 0)
        (bfsTripleInitial_trees_nextSlot hfund 0)
        (bfsTripleInitial_trees_quota hfund 0)
    have htab₁₇₀ : (G₁₇.trees 0).tab [1, 1] = some (e3TripleDatumOneOne 0) := by
      have htab : (G₁₇.trees 0).tab = (G₁₅.trees 0).tab := by
        rw [hG₁₇def]
        rw [ThreeIterState.stepFocus_tab_all G₁₆ 2 [0]
          (sigmaGenData T₁.σ G₁₆ 2 (e3TripleDatumZeroThree 2 (by decide))) Tp₂
          (e3TripleNodeZeroThree 2 (by decide)) Xi₂ Xj₂ hG₁₆ hTs₂ 0]
        rw [hG₁₆def]
        rw [ThreeIterState.stepFocus_tab_all G₁₅ 1 [1]
          (sigmaGenData T₁.σ G₁₅ 1 (e3TripleDatumOneZero 1)) Tp₁
          (e3TripleNodeOneZero 1) Xi₁ Xj₁ hG₁₅ hTs₁ 0]
      rw [htab, htabG₁₅ 0]
      exact bfsTripleInitial_trees_tab_one_one hfund 0
    have htree₁₇₀ : (G₁₇.trees 0).region.tree = (G₁₅.trees 0).region.tree := by
      rw [hG₁₇def]
      rw [ThreeIterState.stepFocus_region_tree G₁₆ 2 [0]
        (sigmaGenData T₁.σ G₁₆ 2 (e3TripleDatumZeroThree 2 (by decide))) Tp₂
        (e3TripleNodeZeroThree 2 (by decide)) Xi₂ Xj₂ hG₁₆ hTs₂ 0]
      rw [hG₁₆def]
      rw [ThreeIterState.stepFocus_region_tree G₁₅ 1 [1]
        (sigmaGenData T₁.σ G₁₅ 1 (e3TripleDatumOneZero 1)) Tp₁
        (e3TripleNodeOneZero 1) Xi₁ Xj₁ hG₁₅ hTs₁ 0]
    have hat₁₇₀ : (G₁₇.trees 0).region.tree.atPath [1, 1] =
        some (e3TripleNodeOneOne 0) := by
      rw [htree₁₇₀, htreeG₁₅ 0]
      exact bfsTripleInitial_trees_atPath_one_one hfund 0
    have hf₁₇₀ : (G₁₇.trees 0).fund = fund := by
      have hf : (G₁₇.trees 0).fund = (G₁₅.trees 0).fund := by
        rw [hG₁₇def]
        rw [ThreeIterState.stepFocus_fund G₁₆ 2 [0]
          (sigmaGenData T₁.σ G₁₆ 2 (e3TripleDatumZeroThree 2 (by decide))) Tp₂
          (e3TripleNodeZeroThree 2 (by decide)) Xi₂ Xj₂ hG₁₆ hTs₂ 0]
        rw [hG₁₆def]
        rw [ThreeIterState.stepFocus_fund G₁₅ 1 [1]
          (sigmaGenData T₁.σ G₁₅ 1 (e3TripleDatumOneZero 1)) Tp₁
          (e3TripleNodeOneZero 1) Xi₁ Xj₁ hG₁₅ hTs₁ 0]
      rw [hf, hfG₁₅ 0]
      exact bfsTripleInitial_trees_fund hfund 0
    have hroom₀ : (G₁₇.trees 0).strong.bound + 1 <
        (e3TripleNodeOneOne 0).children.length := by
      have hbb : (G₁₇.trees 0).strong.bound = G₁₇.bound :=
        ThreeIterState.bound_eq G₁₇ 0
      rw [hbb, hb₁₇, e3TripleNodeOneOne_children_length_zero]
      decide
    obtain ⟨Tp₀, hTs₀, Xi₀, Xj₀, hmax₀, hfs₀⟩ :=
      bfsStepFocusTableAt_of_e3Tree_one_one hfund hT₁tab hT₁σ hG₁₇ 0
        hcr₁₇₀ hns₁₇₀ hq₀ hdes₀ htab₁₇₀ hat₁₇₀ hroom₀ hf₁₇₀
    set G₁₈ := G₁₇.stepFocus 0 [1]
        (sigmaGenData T₁.σ G₁₇ 0 (e3TripleDatumOneOne 0)) Tp₀
        (e3TripleNodeOneOne 0) Xi₀ Xj₀ hG₁₇ hTs₀ with hG₁₈def
    have hb₁₈ : G₁₈.bound = 18 := by
      have h := ThreeIterState.stepFocus_bound G₁₇ 0 [1]
        (sigmaGenData T₁.σ G₁₇ 0 (e3TripleDatumOneOne 0)) Tp₀
        (e3TripleNodeOneOne 0) Xi₀ Xj₀ hG₁₇ hTs₀
      rw [hb₁₇, hmax₀, e3TripleNodeOneOne_children_length_zero] at h
      exact h
    have hlab₁₇ : (G₁₇.trees 0).region.labelAt [1] = 2 := by
      have hat : (G₁₇.trees 0).region.tree.atPath [1] = some (e3TripleNodeOne 0) := by
        rw [htree₁₇₀, htreeG₁₅ 0]
        exact bfsTripleInitial_trees_atPath_one hfund 0
      rw [Region.labelAt_of_atPath hat]
      exact label_levelTwo _
    have hqval₁₇ : (G₁₇.trees 0).build.quota [1] = 6 := by
      rw [hb₁₇₀]
      omega
    have hent₁₈ : (G₁₈.trees 0).play.entries =
        [(1, 10), (1, 11), (1, 15), (2, 5), (1, 19)] := by
      rw [hG₁₈def]
      rw [ThreeIterState.stepFocus_play_entries_of_eq]
      show ledgerStep (G₁₇.trees 0).play.entries
          ((G₁₇.trees 0).region.labelAt [1])
          ((G₁₇.trees 0).build.quota [1] - 1)
          (e3TripleNodeOneOne 0).children.length
          ((sigmaGenData T₁.σ G₁₇ 0 (e3TripleDatumOneOne 0)).label : Ordinal) =
        [(1, 10), (1, 11), (1, 15), (2, 5), (1, 19)]
      rw [hent₁₇, hlab₁₇, hqval₁₇]
      have hchild : (e3TripleNodeOneOne (0 : Fin 3)).children.length = 19 := by
        simpa using e3TripleNodeOneOne_children_length_zero
      have hFlab : (sigmaGenData T₁.σ G₁₇ 0 (e3TripleDatumOneOne 0)).label = 1 := by
        rw [sigmaGenData_label]
        rfl
      rw [hchild, hFlab]
      simp [ledgerStep]
    have hentries₁₈ : (G₁₈.trees 0).play.entries =
        [(1, 10), (1, 11), (1, 15), (2, 5), (1, 19)] := by
      exact hent₁₈
    have hunf₁₈ : ¬ G₁₈.Complete := by
      intro hcomp
      have hunf : (G₁₈.trees 0).play.Unfinished :=
        ⟨(2, 5), by rw [hentries₁₈]; simp, by decide⟩
      exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
    -- Post-round-6 preservation facts.
    have htabG₁₈ : ∀ t : Fin 3,
        (G₁₈.trees t).tab = ((bfsTripleInitial fund hfund).trees t).tab := by
      intro t
      rw [hG₁₈def, ThreeIterState.stepFocus_tab_all, hG₁₇def,
        ThreeIterState.stepFocus_tab_all, hG₁₆def,
        ThreeIterState.stepFocus_tab_all, htabG₁₅ t]
    have htreeG₁₈ : ∀ t : Fin 3,
        (G₁₈.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      obtain ⟨_, _, _, htree₁₅⟩ := hpost₁₅ t
      rw [hG₁₈def, ThreeIterState.stepFocus_region_tree, hG₁₇def,
        ThreeIterState.stepFocus_region_tree, hG₁₆def,
        ThreeIterState.stepFocus_region_tree, htree₁₅]
    have hfG₁₈ : ∀ t : Fin 3,
        (G₁₈.trees t).fund = ((bfsTripleInitial fund hfund).trees t).fund := by
      intro t
      obtain ⟨_, _, hf₁₅, _⟩ := hpost₁₅ t
      rw [hG₁₈def, ThreeIterState.stepFocus_fund, hG₁₇def,
        ThreeIterState.stepFocus_fund, hG₁₆def,
        ThreeIterState.stepFocus_fund, bfsTripleInitial_trees_fund hfund t]
      exact hf₁₅
    have hpost₁₈ : ∀ t : Fin 3,
        (G₁₈.trees t).tab [1, 1] = some (e3TripleDatumOneOne t) ∧
        (G₁₈.trees t).region.tree.atPath [1, 1] = some (e3TripleNodeOneOne t) ∧
        (G₁₈.trees t).fund = fund ∧
        (G₁₈.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [htabG₁₈ t]
        exact bfsTripleInitial_trees_tab_one_one hfund t
      · rw [htreeG₁₈ t]
        exact bfsTripleInitial_trees_atPath_one_one hfund t
      · rw [hfG₁₈ t]
        exact bfsTripleInitial_trees_fund hfund t
      · exact htreeG₁₈ t
    have htab₀₃₂' : (G₁₈.trees 2).tab [0, 3] =
        some (e3TripleDatumZeroThree 2 (by decide)) := by
      rw [htabG₁₈ 2]
      exact bfsTripleInitial_trees_tab_zero_three hfund 2 (by decide)
    have hat₀₃₂' : (G₁₈.trees 2).region.tree.atPath [0, 3] =
        some (e3TripleNodeZeroThree 2 (by decide)) := by
      rw [htreeG₁₈ 2]
      exact bfsTripleInitial_trees_atPath_zero_three hfund 2 (by decide)
    -- Post-round-6 build facts, tree 0 (round-6 create at `[1, 1]`).
    have hb₁₈₀ : (G₁₈.trees 0).build =
        (((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 0).children.length := by
      have h1 : (G₁₈.trees 0).build =
          (G₁₇.trees 0).build.create [1] [1, 1]
            (e3TripleNodeOneOne 0).children.length := by
        rw [hG₁₈def]
        rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
          hns₁₇₀, List.cons_append, List.nil_append]
      have h2 : (G₁₇.trees 0).build = (G₁₅.trees 0).build := by
        rw [hG₁₇def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
        rw [hG₁₆def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      rw [h1, h2, hb₁₅₀]
    have hcr₁₈₀ : (G₁₈.trees 0).build.created =
        {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]} := by
      rw [hb₁₈₀]
      ext x
      simp only [BuildState.create_mem_created,
        bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    have hnsR₁₈₀ : (G₁₈.trees 0).build.nextSlot [] = 2 := by
      show Nat.find (exists_missing_slot (G₁₈.trees 0).build []) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₈₀]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₁₈₀]
    have hqR₁₈₀ : (G₁₈.trees 0).build.quota [] = 0 := by
      rw [hb₁₈₀]
      have h2 := BuildState.create_quota_other
        (B := (((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length))
        (p := [1]) (q := [1, 1]) (x := []) (qq := (e3TripleNodeOneOne 0).children.length)
        (by decide) (by decide)
      rw [h2, ← hb₁₅₀]
      exact hqR₁₅₀
    have hns0₁₈₀ : (G₁₈.trees 0).build.nextSlot [0] = 2 := by
      show Nat.find (exists_missing_slot (G₁₈.trees 0).build [0]) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₈₀]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₁₈₀]
    have hq0₁₈₀ : (G₁₈.trees 0).build.quota [0] = 0 := by
      rw [hb₁₈₀]
      have h1 := BuildState.create_quota_other
        (B := (((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length))
        (p := [1]) (q := [1, 1]) (x := [0]) (qq := (e3TripleNodeOneOne 0).children.length)
        (by decide) (by decide)
      rw [h1, ← hb₁₅₀]
      omega
    have hns1₁₈₀ : (G₁₈.trees 0).build.nextSlot [1] = 2 := by
      show Nat.find (exists_missing_slot (G₁₈.trees 0).build [1]) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₈₀]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₁₈₀]
    have hq1₁₈₀ : (G₁₈.trees 0).build.quota [1] = 5 := by
      rw [hb₁₈₀]
      have h1 := BuildState.create_quota_parent
        (B := (((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length))
        (p := [1]) (q := [1, 1]) (qq := (e3TripleNodeOneOne 0).children.length)
        (by simp)
      rw [h1, ← hb₁₅₀]
      omega
    -- Post-round-6 build facts, tree 1 (round-6 create at `[1, 0]`).
    have hb₁₈₁ : (G₁₈.trees 1).build =
        (((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 1).children.length := by
      have h1 : (G₁₈.trees 1).build = (G₁₇.trees 1).build := by
        rw [hG₁₈def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      have h2 : (G₁₇.trees 1).build = (G₁₆.trees 1).build := by
        rw [hG₁₇def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      have h3 : (G₁₆.trees 1).build =
          (G₁₅.trees 1).build.create [1] [1, 0]
            (e3TripleNodeOneZero 1).children.length := by
        rw [hG₁₆def]
        rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
          hns1₁₅₁, List.cons_append, List.nil_append]
      rw [h1, h2, h3, hb₁₅₁]
    have hcr₁₈₁ : (G₁₈.trees 1).build.created =
        {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0]} := by
      rw [hb₁₈₁]
      ext x
      simp only [BuildState.create_mem_created,
        bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    have hnsR₁₈₁ : (G₁₈.trees 1).build.nextSlot [] = 2 := by
      show Nat.find (exists_missing_slot (G₁₈.trees 1).build []) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₈₁]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₁₈₁]
    have hqR₁₈₁ : (G₁₈.trees 1).build.quota [] = 0 := by
      rw [hb₁₈₁]
      have h2 := BuildState.create_quota_other
        (B := (((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length))
        (p := [1]) (q := [1, 0]) (x := []) (qq := (e3TripleNodeOneZero 1).children.length)
        (by decide) (by decide)
      rw [h2, ← hb₁₅₁]
      exact hqR₁₅₁
    have hns0₁₈₁ : (G₁₈.trees 1).build.nextSlot [0] = 3 := by
      show Nat.find (exists_missing_slot (G₁₈.trees 1).build [0]) = 3
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₈₁]
        decide
      · intro m hm
        have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases hm012 with rfl | rfl | rfl <;> simp [hcr₁₈₁]
    have hq0₁₈₁ : (G₁₈.trees 1).build.quota [0] = 0 := by
      rw [hb₁₈₁]
      have h1 := BuildState.create_quota_other
        (B := (((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length))
        (p := [1]) (q := [1, 0]) (x := [0]) (qq := (e3TripleNodeOneZero 1).children.length)
        (by decide) (by decide)
      rw [h1, ← hb₁₅₁]
      omega
    have hns1₁₈₁ : (G₁₈.trees 1).build.nextSlot [1] = 1 := by
      show Nat.find (exists_missing_slot (G₁₈.trees 1).build [1]) = 1
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₈₁]
        decide
      · intro m hm
        have hm0 : m = 0 := by omega
        subst hm0
        simp [hcr₁₈₁]
    have hq1₁₈₁ : (G₁₈.trees 1).build.quota [1] = 5 := by
      rw [hb₁₈₁]
      have h1 := BuildState.create_quota_parent
        (B := (((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length))
        (p := [1]) (q := [1, 0]) (qq := (e3TripleNodeOneZero 1).children.length)
        (by simp)
      rw [h1, ← hb₁₅₁]
      omega
    -- Post-round-6 build facts, tree 2 (round-6 create at `[0, 3]`).
    have hb₁₈₂ : (G₁₈.trees 2).build =
        (((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3]
          (e3TripleNodeZeroThree 2 (by decide)).children.length := by
      have h1 : (G₁₈.trees 2).build = (G₁₇.trees 2).build := by
        rw [hG₁₈def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      have h2 : (G₁₇.trees 2).build =
          (G₁₆.trees 2).build.create [0] [0, 3]
            (e3TripleNodeZeroThree 2 (by decide)).children.length := by
        rw [hG₁₇def]
        rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
          hns₁₆₂, List.cons_append, List.nil_append]
      have h3 : (G₁₆.trees 2).build = (G₁₅.trees 2).build := by
        rw [hG₁₆def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      rw [h1, h2, h3, hb₁₅₂]
    have hcr₁₈₂ : (G₁₈.trees 2).build.created =
        {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3]} := by
      rw [hb₁₈₂]
      ext x
      simp only [BuildState.create_mem_created,
        bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    have hnsR₁₈₂ : (G₁₈.trees 2).build.nextSlot [] = 2 := by
      show Nat.find (exists_missing_slot (G₁₈.trees 2).build []) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₈₂]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₁₈₂]
    have hqR₁₈₂ : (G₁₈.trees 2).build.quota [] = 0 := by
      rw [hb₁₈₂]
      have h2 := BuildState.create_quota_other
        (B := (((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length))
        (p := [0]) (q := [0, 3]) (x := []) (qq := (e3TripleNodeZeroThree 2 (by decide)).children.length)
        (by decide) (by decide)
      rw [h2, ← hb₁₅₂]
      exact hqR₁₅₂
    have hns0₁₈₂ : (G₁₈.trees 2).build.nextSlot [0] = 4 := by
      show Nat.find (exists_missing_slot (G₁₈.trees 2).build [0]) = 4
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₈₂]
        decide
      · intro m hm
        have hm0123 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hm0123 with rfl | rfl | rfl | rfl <;> simp [hcr₁₈₂]
    have hq0₁₈₂ : (G₁₈.trees 2).build.quota [0] = 0 := by
      rw [hb₁₈₂]
      have h1 := BuildState.create_quota_parent
        (B := (((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length))
        (p := [0]) (q := [0, 3]) (qq := (e3TripleNodeZeroThree 2 (by decide)).children.length)
        (by simp)
      rw [h1, ← hb₁₅₂]
      omega
    have hns1₁₈₂ : (G₁₈.trees 2).build.nextSlot [1] = 0 := by
      show Nat.find (exists_missing_slot (G₁₈.trees 2).build [1]) = 0
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₁₈₂]
        decide
      · intro m hm
        omega
    have hq1₁₈₂ : (G₁₈.trees 2).build.quota [1] = 5 := by
      rw [hb₁₈₂]
      have h1 := BuildState.create_quota_other
        (B := (((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length))
        (p := [0]) (q := [0, 3]) (x := [1]) (qq := (e3TripleNodeZeroThree 2 (by decide)).children.length)
        (by decide) (by decide)
      rw [h1, ← hb₁₅₂]
      omega
    exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, hround₁', hround₂, hround₃,
      hround₄, hround₅, ⟨1, 2, 0, T₁, T₁, G₁₆, G₁₇, by decide, by decide, by decide,
        Or.inl ⟨rfl, hfs₁⟩, ⟨rfl, hfs₂⟩, ⟨rfl, hfs₀⟩⟩,
      hb₁₈, hentries₁₈, hunf₁₈, htab₀₃₂', hat₀₃₂',
      hb₁₈₀, hcr₁₈₀, hnsR₁₈₀, hqR₁₈₀, hns0₁₈₀, hq0₁₈₀, hns1₁₈₀, hq1₁₈₀,
      hb₁₈₁, hcr₁₈₁, hnsR₁₈₁, hqR₁₈₁, hns0₁₈₁, hq0₁₈₁, hns1₁₈₁, hq1₁₈₁,
      hb₁₈₂, hcr₁₈₂, hnsR₁₈₂, hqR₁₈₂, hns0₁₈₂, hq0₁₈₂, hns1₁₈₂, hq1₁₈₂,
      hpost₁₈⟩
  · -- Round 1's first step cannot be a leaf step: at the initial
    -- state the designated position `[0]` holds a level-two node
    -- (label `2`), not a leaf node (label `0`).
    obtain ⟨p, n, nq, hG, hfresh, hT', hleaf, -⟩ := hleaf₁
    obtain ⟨p₂, n₂, nq₂, hp₂, hq₂, hdes₂, hat₂, hnq₂, -⟩ := hleaf
    have hp0 : p₂ = [] := by
      have hc := bfsTripleInitial_trees_created hfund t₁
      rw [hc, Finset.mem_singleton] at hp₂
      exact hp₂
    have hns0 : ((bfsTripleInitial fund hfund).trees t₁).build.nextSlot [] = 0 :=
      bfsTripleInitial_trees_nextSlot hfund t₁
    rw [hp0, hns0, List.nil_append] at hat₂
    have hat0 := bfsTripleInitial_trees_atPath_zero hfund t₁
    have heq : nq₂ = e3TripleNode t₁ := Option.some.inj (hat₂.symm.trans hat0)
    have hlab : (e3TripleNode t₁).label = 0 := by
      rw [← heq]
      exact congrArg WTree.label hnq₂
    have hlab2 : (e3TripleNode t₁).label = 2 := label_levelTwo _
    rw [hlab] at hlab2
    exact absurd hlab2 two_ne_zero.symm

end E3SixthRound

section E3SeventhRound

/-! The `[1, 2]`, `[1, 1]` (six-create) and `[1, 0]` (six-create) focus-step lemmas; the APIs they use live
in `E3OneTwoApi` / `E3OneOneApi` above (and `E3OneZeroApi` for `[1, 0]`). Round 7 splits three
ways: tree `0` designates `[1, 2]`, tree `1` designates `[1, 1]`, tree `2` designates `[1, 0]`;
the steps are applied in `bfsFam_round_order` order (tree 0, then 1, then 2, with `C = 20, 21, 22`
and bounds 18, 19, 20). -/

/-- The focus step at `[1, 2]` after round 6: the mirror of
`bfsStepFocusTableAt_of_e3Tree_one_one` for the third leaf list of
group `1`, under BFS designation. The state `G` is the post-round-6
state (created `{[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]}`, next slot `2` at `[1]`,
quota positive at `[1]`); room is
`bound + 1 < (e3TripleNodeOneTwo t).children.length` (`20, 25, 27`
on trees `0, 1, 2`), which holds at tree `0`'s turn in round 7
(bound 18 against `C = 20`). -/
theorem bfsStepFocusTableAt_of_e3Tree_one_two
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]})
    (hns : (G.trees t).build.nextSlot [1] = 2)
    (hquota : 0 < (G.trees t).build.quota [1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 2])
    (htab : (G.trees t).tab [1, 2] = some (e3TripleDatumOneTwo t))
    (hat : (G.trees t).region.tree.atPath [1, 2] = some (e3TripleNodeOneTwo t))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeOneTwo t).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeOneTwo t).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [1] (sigmaGenData T.σ G t (e3TripleDatumOneTwo t)) Tp
          (e3TripleNodeOneTwo t) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumOneTwo t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumOneTwo t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumOneTwo t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumOneTwo t).pos.1 = e3TripleNodeOneTwo t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeOneTwo t).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeOneTwo t).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumOneTwo t) with hFdef
  have hgen : T.genData G t [t.val, 1, 2] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_one_two hTtab t
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeOneTwo t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumOneTwo t).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeOneTwo t).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeOneTwo t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeOneTwo t).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumOneTwo t } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumOneTwo t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumOneTwo t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumOneTwo t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumOneTwo t).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumOneTwo t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeOneTwo t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeOneTwo t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [1] F Tp (e3TripleNodeOneTwo t) Xi Xj =
      (G.trees t).step [1] (e3TripleDatumOneTwo t) Tp₂
        (e3TripleNodeOneTwo t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[1], [t.val, 1, 2], F, Tp, e3TripleNodeOneTwo t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[1], e3TripleDatumOneTwo t, Tp₂, e3TripleNodeOneTwo t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- The focus step at `[1, 1]` after round 6: the six-create version of
`bfsStepFocusTableAt_of_e3Tree_one_one` for the second leaf list of
group `1`, under BFS designation. The state `G` is the post-round-6
state (created `{[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0]}`, next slot `1` at `[1]`,
quota positive at `[1]`); room is
`bound + 1 < (e3TripleNodeOneOne t).children.length` (`19, 21, 23`
on trees `0, 1, 2`), which holds at tree `1`'s turn in round 7
(bound 19 against `C = 21`). -/
theorem bfsStepFocusTableAt_of_e3Tree_one_one_six
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0]})
    (hns : (G.trees t).build.nextSlot [1] = 1)
    (hquota : 0 < (G.trees t).build.quota [1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 1])
    (htab : (G.trees t).tab [1, 1] = some (e3TripleDatumOneOne t))
    (hat : (G.trees t).region.tree.atPath [1, 1] = some (e3TripleNodeOneOne t))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeOneOne t).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeOneOne t).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [1] (sigmaGenData T.σ G t (e3TripleDatumOneOne t)) Tp
          (e3TripleNodeOneOne t) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumOneOne t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumOneOne t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumOneOne t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumOneOne t).pos.1 = e3TripleNodeOneOne t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeOneOne t).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeOneOne t).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumOneOne t) with hFdef
  have hgen : T.genData G t [t.val, 1, 1] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_one_one hTtab t
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeOneOne t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumOneOne t).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeOneOne t).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeOneOne t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeOneOne t).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumOneOne t } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumOneOne t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumOneOne t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumOneOne t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumOneOne t).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumOneOne t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeOneOne t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeOneOne t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [1] F Tp (e3TripleNodeOneOne t) Xi Xj =
      (G.trees t).step [1] (e3TripleDatumOneOne t) Tp₂
        (e3TripleNodeOneOne t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[1], [t.val, 1, 1], F, Tp, e3TripleNodeOneOne t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[1], e3TripleDatumOneOne t, Tp₂, e3TripleNodeOneOne t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- The focus step at `[1, 0]` after round 6: the six-create version of
`bfsStepFocusTableAt_of_e3Tree_one_zero_five` for the first leaf list of
group `1`, under BFS designation. The state `G` is the post-round-6
state (created `{[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3]}`, next slot `0` at `[1]`,
quota positive at `[1]`); room is
`bound + 1 < (e3TripleNodeOneZero t).children.length` (`15, 17, 22`
on trees `0, 1, 2`), which holds at tree `2`'s turn in round 7
(bound 20 against `C = 22`). -/
theorem bfsStepFocusTableAt_of_e3Tree_one_zero_six
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3]})
    (hns : (G.trees t).build.nextSlot [1] = 0)
    (hquota : 0 < (G.trees t).build.quota [1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 0])
    (htab : (G.trees t).tab [1, 0] = some (e3TripleDatumOneZero t))
    (hat : (G.trees t).region.tree.atPath [1, 0] = some (e3TripleNodeOneZero t))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeOneZero t).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeOneZero t).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [1] (sigmaGenData T.σ G t (e3TripleDatumOneZero t)) Tp
          (e3TripleNodeOneZero t) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumOneZero t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumOneZero t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumOneZero t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumOneZero t).pos.1 = e3TripleNodeOneZero t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeOneZero t).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeOneZero t).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumOneZero t) with hFdef
  have hgen : T.genData G t [t.val, 1, 0] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_one_zero hTtab t
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeOneZero t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumOneZero t).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeOneZero t).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeOneZero t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeOneZero t).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumOneZero t } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumOneZero t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumOneZero t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumOneZero t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumOneZero t).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumOneZero t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeOneZero t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeOneZero t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [1] F Tp (e3TripleNodeOneZero t) Xi Xj =
      (G.trees t).step [1] (e3TripleDatumOneZero t) Tp₂
        (e3TripleNodeOneZero t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[1], [t.val, 1, 0], F, Tp, e3TripleNodeOneZero t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[1], e3TripleDatumOneZero t, Tp₂, e3TripleNodeOneZero t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq


theorem bfsBalancedRound_seven
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      G₂₁.bound = 21 ∧
      (G₂₁.trees 0).play.entries = [(1, 10), (1, 11), (1, 15), (1, 19), (2, 4), (1, 20)] ∧
      ¬ G₂₁.Complete ∧
      (G₂₁.trees 0).build =
        ((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 0).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 0).children.length ∧
      (G₂₁.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2]} ∧
      (G₂₁.trees 0).build.nextSlot [] = 2 ∧
      (G₂₁.trees 0).build.quota [] = 0 ∧
      (G₂₁.trees 0).build.nextSlot [0] = 2 ∧
      (G₂₁.trees 0).build.quota [0] = 0 ∧
      (G₂₁.trees 0).build.nextSlot [1] = 3 ∧
      (G₂₁.trees 0).build.quota [1] = 4 ∧
      (G₂₁.trees 1).build =
        ((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 1).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 1).children.length ∧
      (G₂₁.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1]} ∧
      (G₂₁.trees 1).build.nextSlot [] = 2 ∧
      (G₂₁.trees 1).build.quota [] = 0 ∧
      (G₂₁.trees 1).build.nextSlot [0] = 3 ∧
      (G₂₁.trees 1).build.quota [0] = 0 ∧
      (G₂₁.trees 1).build.nextSlot [1] = 2 ∧
      (G₂₁.trees 1).build.quota [1] = 4 ∧
      (G₂₁.trees 2).build =
        ((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3]
          (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 2).children.length ∧
      (G₂₁.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0]} ∧
      (G₂₁.trees 2).build.nextSlot [] = 2 ∧
      (G₂₁.trees 2).build.quota [] = 0 ∧
      (G₂₁.trees 2).build.nextSlot [0] = 4 ∧
      (G₂₁.trees 2).build.quota [0] = 0 ∧
      (G₂₁.trees 2).build.nextSlot [1] = 1 ∧
      (G₂₁.trees 2).build.quota [1] = 4 ∧
      ∀ t : Fin 3,
        (G₂₁.trees t).tab [1, 2] = some (e3TripleDatumOneTwo t) ∧
        (G₂₁.trees t).region.tree.atPath [1, 2] = some (e3TripleNodeOneTwo t) ∧
        (G₂₁.trees t).fund = fund ∧
        (G₂₁.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, hround₁, hround₂, hround₃, hround₄, hround₅,
      hround₆, hb₁₈, hent₁₈, _, _, _, hb₁₈₀, hcr₁₈₀, hnsR₁₈₀, hqR₁₈₀, hns0₁₈₀, hq0₁₈₀,
      hns1₁₈₀, hq1₁₈₀, hb₁₈₁, hcr₁₈₁, hnsR₁₈₁, hqR₁₈₁, hns0₁₈₁, hq0₁₈₁, hns1₁₈₁,
      hq1₁₈₁, hb₁₈₂, hcr₁₈₂, hnsR₁₈₂, hqR₁₈₂, hns0₁₈₂, hq0₁₈₂, hns1₁₈₂, hq1₁₈₂,
      hpost₁₈⟩ :=
    bfsBalancedRound_six hfund hTtab hσ
  have hround₆' := hround₆
  have hround₅' := hround₅
  have hround₄' := hround₄
  have hround₃' := hround₃
  have hround₂' := hround₂
  have hround₁' := hround₁
  obtain ⟨t₁, _, _, U₁, U₂, _, _, _, _, _, hstep₁, hstep₂, hstep₃⟩ := hround₁
  have hU₂ : U₂ = U₁ := hstep₂.1
  have hT₁ : T₁ = U₂ := hstep₃.1
  rcases hstep₁ with ⟨hU₁T, -⟩ | hleaf₁
  · have hT₁tab : T₁.tab = e3TripleTab := by
      rw [hT₁, hU₂, hU₁T]
      exact hTtab
    have hT₁σ : T₁.σ.BoundRespecting := by
      rw [hT₁, hU₂, hU₁T]
      exact hσ
    have hG₁₈ : G₁₈.ThreeInv := ThreeIterState.bfsBalancedRound_threeInv hround₆'
    -- Post-round-6 preservation helpers (needed by steps 1 and 3, whose
    -- positions are not in round 6's conclusion).
    have htabG₁₈ : ∀ t : Fin 3,
        (G₁₈.trees t).tab = ((bfsTripleInitial fund hfund).trees t).tab := by
      intro t
      rw [ThreeIterState.bfsBalancedRound_tab hround₆',
        ThreeIterState.bfsBalancedRound_tab hround₅',
        ThreeIterState.bfsBalancedRound_tab hround₄',
        ThreeIterState.bfsBalancedRound_tab hround₃',
        ThreeIterState.bfsBalancedRound_tab hround₂',
        ThreeIterState.balancedRound_tab hround₁']
    have htreeG₁₈ : ∀ t : Fin 3,
        (G₁₈.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      exact (hpost₁₈ t).2.2.2
    have hfG₁₈ : ∀ t : Fin 3,
        (G₁₈.trees t).fund = ((bfsTripleInitial fund hfund).trees t).fund := by
      intro t
      rw [(hpost₁₈ t).2.2.1]
      exact (bfsTripleInitial_trees_fund hfund t).symm
    -- Step 1: tree 0 at `[1, 2]` (bound 18, room `19 < 20`, `commonMax 19`).
    have hq₀ : 0 < (G₁₈.trees 0).build.quota [1] := by
      rw [hq1₁₈₀]
      decide
    have hdes₀ : (G₁₈.trees 0).build.IsBfsDesignated [1, 2] := by
      rw [hb₁₈₀]
      exact BuildState.isBfsDesignated_one_two_of_six_creates
        ((0 : Fin 3).val + 2) (7 - (0 : Fin 3).val)
        (e3TripleNodeZeroZero 0).children.length
        (e3TripleNodeZeroOne 0).children.length
        (e3TripleNodeOneZero 0).children.length
        (e3TripleNodeOneOne 0).children.length (by decide) (by decide)
        (bfsTripleInitial_trees_created hfund 0)
        (bfsTripleInitial_trees_nextSlot hfund 0)
        (bfsTripleInitial_trees_quota hfund 0)
    have htab₀ : (G₁₈.trees 0).tab [1, 2] = some (e3TripleDatumOneTwo 0) := by
      rw [htabG₁₈ 0]
      exact bfsTripleInitial_trees_tab_one_two hfund 0
    have hat₀ : (G₁₈.trees 0).region.tree.atPath [1, 2] =
        some (e3TripleNodeOneTwo 0) := by
      rw [htreeG₁₈ 0]
      exact bfsTripleInitial_trees_atPath_one_two hfund 0
    have hf₀ : (G₁₈.trees 0).fund = fund := by
      rw [hfG₁₈ 0]
      exact bfsTripleInitial_trees_fund hfund 0
    have hroom₀ : (G₁₈.trees 0).strong.bound + 1 <
        (e3TripleNodeOneTwo 0).children.length := by
      have hbb : (G₁₈.trees 0).strong.bound = G₁₈.bound :=
        ThreeIterState.bound_eq G₁₈ 0
      rw [hbb, hb₁₈, e3TripleNodeOneTwo_children_length_zero]
      decide
    obtain ⟨Tp₀, hTs₀, Xi₀, Xj₀, hmax₀, hfs₀⟩ :=
      bfsStepFocusTableAt_of_e3Tree_one_two hfund hT₁tab hT₁σ hG₁₈ 0
        hcr₁₈₀ hns1₁₈₀ hq₀ hdes₀ htab₀ hat₀ hroom₀ hf₀
    set G₁₉ := G₁₈.stepFocus 0 [1]
        (sigmaGenData T₁.σ G₁₈ 0 (e3TripleDatumOneTwo 0)) Tp₀
        (e3TripleNodeOneTwo 0) Xi₀ Xj₀ hG₁₈ hTs₀ with hG₁₉def
    have hG₁₉ : G₁₉.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₀
    have hb₁₉ : G₁₉.bound = 19 := by
      have h := ThreeIterState.stepFocus_bound G₁₈ 0 [1]
        (sigmaGenData T₁.σ G₁₈ 0 (e3TripleDatumOneTwo 0)) Tp₀
        (e3TripleNodeOneTwo 0) Xi₀ Xj₀ hG₁₈ hTs₀
      rw [hb₁₈, hmax₀, e3TripleNodeOneTwo_children_length_zero] at h
      exact h
    have hlab₁₈ : (G₁₈.trees 0).region.labelAt [1] = 2 := by
      have hat : (G₁₈.trees 0).region.tree.atPath [1] = some (e3TripleNodeOne 0) := by
        rw [htreeG₁₈ 0]
        exact bfsTripleInitial_trees_atPath_one hfund 0
      rw [Region.labelAt_of_atPath hat]
      exact label_levelTwo _
    have hqval₁₈ : (G₁₈.trees 0).build.quota [1] = 5 := hq1₁₈₀
    have hent₁₉ : (G₁₉.trees 0).play.entries =
        [(1, 10), (1, 11), (1, 15), (1, 19), (2, 4), (1, 20)] := by
      rw [hG₁₉def]
      rw [ThreeIterState.stepFocus_play_entries_of_eq]
      show ledgerStep (G₁₈.trees 0).play.entries
          ((G₁₈.trees 0).region.labelAt [1])
          ((G₁₈.trees 0).build.quota [1] - 1)
          (e3TripleNodeOneTwo 0).children.length
          ((sigmaGenData T₁.σ G₁₈ 0 (e3TripleDatumOneTwo 0)).label : Ordinal) =
        [(1, 10), (1, 11), (1, 15), (1, 19), (2, 4), (1, 20)]
      rw [hent₁₈, hlab₁₈, hqval₁₈]
      have hchild : (e3TripleNodeOneTwo (0 : Fin 3)).children.length = 20 := by
        simpa using e3TripleNodeOneTwo_children_length_zero
      have hFlab : (sigmaGenData T₁.σ G₁₈ 0 (e3TripleDatumOneTwo 0)).label = 1 := by
        rw [sigmaGenData_label]
        rfl
      rw [hchild, hFlab]
      simp [ledgerStep]
    have hentries₁₉ : (G₁₉.trees 0).play.entries =
        [(1, 10), (1, 11), (1, 15), (1, 19), (2, 4), (1, 20)] := by
      exact hent₁₉
    -- Step 2: tree 1 at `[1, 1]` (bound 19, room `20 < 21`, `commonMax 20`).
    obtain ⟨htab₁, hat₁, hf₁, htree₁⟩ := hpost₁₈ 1
    have hb₁₉₁ : (G₁₉.trees 1).build = (G₁₈.trees 1).build := by
      rw [hG₁₉def]
      exact ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
    have hcr₁₉₁ : (G₁₉.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0]} := by
      rw [hb₁₉₁]
      exact hcr₁₈₁
    have hns₁₉₁ : (G₁₉.trees 1).build.nextSlot [1] = 1 := by
      rw [hb₁₉₁]
      exact hns1₁₈₁
    have hq₁ : 0 < (G₁₉.trees 1).build.quota [1] := by
      rw [hb₁₉₁]
      omega
    have hdes₁ : (G₁₉.trees 1).build.IsBfsDesignated [1, 1] := by
      rw [hb₁₉₁, hb₁₈₁]
      exact BuildState.isBfsDesignated_one_one_of_six_creates
        ((1 : Fin 3).val + 2) (7 - (1 : Fin 3).val)
        (e3TripleNodeZeroZero 1).children.length
        (e3TripleNodeZeroOne 1).children.length
        (e3TripleNodeZeroTwo 1 (by decide)).children.length
        (e3TripleNodeOneZero 1).children.length (by decide) (by decide)
        (bfsTripleInitial_trees_created hfund 1)
        (bfsTripleInitial_trees_nextSlot hfund 1)
        (bfsTripleInitial_trees_quota hfund 1)
    have htab₁₉₁ : (G₁₉.trees 1).tab [1, 1] = some (e3TripleDatumOneOne 1) := by
      have htab : (G₁₉.trees 1).tab = (G₁₈.trees 1).tab := by
        rw [hG₁₉def]
        exact ThreeIterState.stepFocus_tab_all G₁₈ 0 [1]
          (sigmaGenData T₁.σ G₁₈ 0 (e3TripleDatumOneTwo 0)) Tp₀
          (e3TripleNodeOneTwo 0) Xi₀ Xj₀ hG₁₈ hTs₀ 1
      rw [htab]
      exact htab₁
    have hat₁₉₁ : (G₁₉.trees 1).region.tree.atPath [1, 1] =
        some (e3TripleNodeOneOne 1) := by
      have htree : (G₁₉.trees 1).region.tree = (G₁₈.trees 1).region.tree := by
        rw [hG₁₉def]
        exact ThreeIterState.stepFocus_region_tree G₁₈ 0 [1]
          (sigmaGenData T₁.σ G₁₈ 0 (e3TripleDatumOneTwo 0)) Tp₀
          (e3TripleNodeOneTwo 0) Xi₀ Xj₀ hG₁₈ hTs₀ 1
      rw [htree]
      exact hat₁
    have hf₁₉₁ : (G₁₉.trees 1).fund = fund := by
      have hf : (G₁₉.trees 1).fund = (G₁₈.trees 1).fund := by
        rw [hG₁₉def]
        exact ThreeIterState.stepFocus_fund G₁₈ 0 [1]
          (sigmaGenData T₁.σ G₁₈ 0 (e3TripleDatumOneTwo 0)) Tp₀
          (e3TripleNodeOneTwo 0) Xi₀ Xj₀ hG₁₈ hTs₀ 1
      rw [hf]
      exact hf₁
    have hroom₁ : (G₁₉.trees 1).strong.bound + 1 <
        (e3TripleNodeOneOne 1).children.length := by
      have hbb : (G₁₉.trees 1).strong.bound = G₁₉.bound :=
        ThreeIterState.bound_eq G₁₉ 1
      rw [hbb, hb₁₉, e3TripleNodeOneOne_children_length_one]
      decide
    obtain ⟨Tp₁, hTs₁, Xi₁, Xj₁, hmax₁, hfs₁⟩ :=
      bfsStepFocusTableAt_of_e3Tree_one_one_six hfund hT₁tab hT₁σ hG₁₉ 1
        hcr₁₉₁ hns₁₉₁ hq₁ hdes₁ htab₁₉₁ hat₁₉₁ hroom₁ hf₁₉₁
    set G₂₀ := G₁₉.stepFocus 1 [1]
        (sigmaGenData T₁.σ G₁₉ 1 (e3TripleDatumOneOne 1)) Tp₁
        (e3TripleNodeOneOne 1) Xi₁ Xj₁ hG₁₉ hTs₁ with hG₂₀def
    have hG₂₀ : G₂₀.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₁
    have hb₂₀ : G₂₀.bound = 20 := by
      have h := ThreeIterState.stepFocus_bound G₁₉ 1 [1]
        (sigmaGenData T₁.σ G₁₉ 1 (e3TripleDatumOneOne 1)) Tp₁
        (e3TripleNodeOneOne 1) Xi₁ Xj₁ hG₁₉ hTs₁
      rw [hb₁₉, hmax₁, e3TripleNodeOneOne_children_length_one] at h
      exact h
    have hent₂₀ : (G₂₀.trees 0).play.entries =
        [(1, 10), (1, 11), (1, 15), (1, 19), (2, 4), (1, 20)] := by
      rw [hG₂₀def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      exact hent₁₉
    -- Step 3: tree 2 at `[1, 0]` (bound 20, room `21 < 22`, `commonMax 21`).
    have hb₂₀₂ : (G₂₀.trees 2).build = (G₁₈.trees 2).build := by
      rw [hG₂₀def]
      rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      rw [hG₁₉def]
      rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have hcr₂₀₂ : (G₂₀.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3]} := by
      rw [hb₂₀₂]
      exact hcr₁₈₂
    have hns₂₀₂ : (G₂₀.trees 2).build.nextSlot [1] = 0 := by
      rw [hb₂₀₂]
      exact hns1₁₈₂
    have hq₂ : 0 < (G₂₀.trees 2).build.quota [1] := by
      rw [hb₂₀₂]
      omega
    have hdes₂ : (G₂₀.trees 2).build.IsBfsDesignated [1, 0] := by
      rw [hb₂₀₂, hb₁₈₂]
      exact BuildState.isBfsDesignated_one_zero_of_six_creates
        ((2 : Fin 3).val + 2) (7 - (2 : Fin 3).val)
        (e3TripleNodeZeroZero 2).children.length
        (e3TripleNodeZeroOne 2).children.length
        (e3TripleNodeZeroTwo 2 (by decide)).children.length
        (e3TripleNodeZeroThree 2 (by decide)).children.length (by decide) (by decide)
        (bfsTripleInitial_trees_created hfund 2)
        (bfsTripleInitial_trees_nextSlot hfund 2)
        (bfsTripleInitial_trees_quota hfund 2)
    have htab₂₀₂ : (G₂₀.trees 2).tab [1, 0] = some (e3TripleDatumOneZero 2) := by
      have htab : (G₂₀.trees 2).tab = (G₁₈.trees 2).tab := by
        rw [hG₂₀def]
        rw [ThreeIterState.stepFocus_tab_all G₁₉ 1 [1]
          (sigmaGenData T₁.σ G₁₉ 1 (e3TripleDatumOneOne 1)) Tp₁
          (e3TripleNodeOneOne 1) Xi₁ Xj₁ hG₁₉ hTs₁ 2]
        rw [hG₁₉def]
        rw [ThreeIterState.stepFocus_tab_all G₁₈ 0 [1]
          (sigmaGenData T₁.σ G₁₈ 0 (e3TripleDatumOneTwo 0)) Tp₀
          (e3TripleNodeOneTwo 0) Xi₀ Xj₀ hG₁₈ hTs₀ 2]
      rw [htab, htabG₁₈ 2]
      exact bfsTripleInitial_trees_tab_one_zero hfund 2
    have htree₂₀₂ : (G₂₀.trees 2).region.tree = (G₁₈.trees 2).region.tree := by
      rw [hG₂₀def]
      rw [ThreeIterState.stepFocus_region_tree G₁₉ 1 [1]
        (sigmaGenData T₁.σ G₁₉ 1 (e3TripleDatumOneOne 1)) Tp₁
        (e3TripleNodeOneOne 1) Xi₁ Xj₁ hG₁₉ hTs₁ 2]
      rw [hG₁₉def]
      rw [ThreeIterState.stepFocus_region_tree G₁₈ 0 [1]
        (sigmaGenData T₁.σ G₁₈ 0 (e3TripleDatumOneTwo 0)) Tp₀
        (e3TripleNodeOneTwo 0) Xi₀ Xj₀ hG₁₈ hTs₀ 2]
    have hat₂₀₂ : (G₂₀.trees 2).region.tree.atPath [1, 0] =
        some (e3TripleNodeOneZero 2) := by
      rw [htree₂₀₂, htreeG₁₈ 2]
      exact bfsTripleInitial_trees_atPath_one_zero hfund 2
    have hf₂₀₂ : (G₂₀.trees 2).fund = fund := by
      have hf : (G₂₀.trees 2).fund = (G₁₈.trees 2).fund := by
        rw [hG₂₀def]
        rw [ThreeIterState.stepFocus_fund G₁₉ 1 [1]
          (sigmaGenData T₁.σ G₁₉ 1 (e3TripleDatumOneOne 1)) Tp₁
          (e3TripleNodeOneOne 1) Xi₁ Xj₁ hG₁₉ hTs₁ 2]
        rw [hG₁₉def]
        rw [ThreeIterState.stepFocus_fund G₁₈ 0 [1]
          (sigmaGenData T₁.σ G₁₈ 0 (e3TripleDatumOneTwo 0)) Tp₀
          (e3TripleNodeOneTwo 0) Xi₀ Xj₀ hG₁₈ hTs₀ 2]
      rw [hf, hfG₁₈ 2]
      exact bfsTripleInitial_trees_fund hfund 2
    have hroom₂ : (G₂₀.trees 2).strong.bound + 1 <
        (e3TripleNodeOneZero 2).children.length := by
      have hbb : (G₂₀.trees 2).strong.bound = G₂₀.bound :=
        ThreeIterState.bound_eq G₂₀ 2
      rw [hbb, hb₂₀, e3TripleNodeOneZero_children_length_two]
      decide
    obtain ⟨Tp₂, hTs₂, Xi₂, Xj₂, hmax₂, hfs₂⟩ :=
      bfsStepFocusTableAt_of_e3Tree_one_zero_six hfund hT₁tab hT₁σ hG₂₀ 2
        hcr₂₀₂ hns₂₀₂ hq₂ hdes₂ htab₂₀₂ hat₂₀₂ hroom₂ hf₂₀₂
    set G₂₁ := G₂₀.stepFocus 2 [1]
        (sigmaGenData T₁.σ G₂₀ 2 (e3TripleDatumOneZero 2)) Tp₂
        (e3TripleNodeOneZero 2) Xi₂ Xj₂ hG₂₀ hTs₂ with hG₂₁def
    have hG₂₁ : G₂₁.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₂
    have hb₂₁ : G₂₁.bound = 21 := by
      have h := ThreeIterState.stepFocus_bound G₂₀ 2 [1]
        (sigmaGenData T₁.σ G₂₀ 2 (e3TripleDatumOneZero 2)) Tp₂
        (e3TripleNodeOneZero 2) Xi₂ Xj₂ hG₂₀ hTs₂
      rw [hb₂₀, hmax₂, e3TripleNodeOneZero_children_length_two] at h
      exact h
    have hent₂₁ : (G₂₁.trees 0).play.entries =
        [(1, 10), (1, 11), (1, 15), (1, 19), (2, 4), (1, 20)] := by
      rw [hG₂₁def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      exact hent₂₀
    have hentries₂₁ : (G₂₁.trees 0).play.entries =
        [(1, 10), (1, 11), (1, 15), (1, 19), (2, 4), (1, 20)] := by
      exact hent₂₁
    -- Post-round-7 preservation facts.
    have htabG₂₁ : ∀ t : Fin 3,
        (G₂₁.trees t).tab = ((bfsTripleInitial fund hfund).trees t).tab := by
      intro t
      rw [hG₂₁def, ThreeIterState.stepFocus_tab_all, hG₂₀def,
        ThreeIterState.stepFocus_tab_all, hG₁₉def,
        ThreeIterState.stepFocus_tab_all, htabG₁₈ t]
    have htreeG₂₁ : ∀ t : Fin 3,
        (G₂₁.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      obtain ⟨_, _, _, htree₁₈⟩ := hpost₁₈ t
      rw [hG₂₁def, ThreeIterState.stepFocus_region_tree, hG₂₀def,
        ThreeIterState.stepFocus_region_tree, hG₁₉def,
        ThreeIterState.stepFocus_region_tree, htree₁₈]
    have hfG₂₁ : ∀ t : Fin 3,
        (G₂₁.trees t).fund = ((bfsTripleInitial fund hfund).trees t).fund := by
      intro t
      obtain ⟨_, _, hf₁₈, _⟩ := hpost₁₈ t
      rw [hG₂₁def, ThreeIterState.stepFocus_fund, hG₂₀def,
        ThreeIterState.stepFocus_fund, hG₁₉def,
        ThreeIterState.stepFocus_fund, bfsTripleInitial_trees_fund hfund t]
      exact hf₁₈
    have hpost₂₁ : ∀ t : Fin 3,
        (G₂₁.trees t).tab [1, 2] = some (e3TripleDatumOneTwo t) ∧
        (G₂₁.trees t).region.tree.atPath [1, 2] = some (e3TripleNodeOneTwo t) ∧
        (G₂₁.trees t).fund = fund ∧
        (G₂₁.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [htabG₂₁ t]
        exact bfsTripleInitial_trees_tab_one_two hfund t
      · rw [htreeG₂₁ t]
        exact bfsTripleInitial_trees_atPath_one_two hfund t
      · rw [hfG₂₁ t]
        exact bfsTripleInitial_trees_fund hfund t
      · exact htreeG₂₁ t
    have hunf₂₁ : ¬ G₂₁.Complete := by
      intro hcomp
      have hunf : (G₂₁.trees 0).play.Unfinished :=
        ⟨(2, 4), by rw [hentries₂₁]; simp, by decide⟩
      exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
    -- Post-round-7 build facts, tree 0 (round-7 create at `[1, 2]`).
    have hb₂₁₀ : (G₂₁.trees 0).build =
        ((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 0).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 0).children.length := by
      have h1 : (G₂₁.trees 0).build = (G₂₀.trees 0).build := by
        rw [hG₂₁def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      have h2 : (G₂₀.trees 0).build = (G₁₉.trees 0).build := by
        rw [hG₂₀def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      have h3 : (G₁₉.trees 0).build =
          (G₁₈.trees 0).build.create [1] [1, 2]
            (e3TripleNodeOneTwo 0).children.length := by
        rw [hG₁₉def]
        rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
          hns1₁₈₀, List.cons_append, List.nil_append]
      rw [h1, h2, h3, hb₁₈₀]
    have hcr₂₁₀ : (G₂₁.trees 0).build.created =
        {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2]} := by
      rw [hb₂₁₀]
      ext x
      simp only [BuildState.create_mem_created,
        bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    have hnsR₂₁₀ : (G₂₁.trees 0).build.nextSlot [] = 2 := by
      show Nat.find (exists_missing_slot (G₂₁.trees 0).build []) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₂₁₀]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₂₁₀]
    have hqR₂₁₀ : (G₂₁.trees 0).build.quota [] = 0 := by
      rw [hb₂₁₀]
      have h2 := BuildState.create_quota_other
        (B := ((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 0).children.length))
        (p := [1]) (q := [1, 2]) (x := []) (qq := (e3TripleNodeOneTwo 0).children.length)
        (by decide) (by decide)
      rw [h2, ← hb₁₈₀]
      exact hqR₁₈₀
    have hns0₂₁₀ : (G₂₁.trees 0).build.nextSlot [0] = 2 := by
      show Nat.find (exists_missing_slot (G₂₁.trees 0).build [0]) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₂₁₀]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₂₁₀]
    have hq0₂₁₀ : (G₂₁.trees 0).build.quota [0] = 0 := by
      rw [hb₂₁₀]
      have h1 := BuildState.create_quota_other
        (B := ((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 0).children.length))
        (p := [1]) (q := [1, 2]) (x := [0]) (qq := (e3TripleNodeOneTwo 0).children.length)
        (by decide) (by decide)
      rw [h1, ← hb₁₈₀]
      omega
    have hns1₂₁₀ : (G₂₁.trees 0).build.nextSlot [1] = 3 := by
      show Nat.find (exists_missing_slot (G₂₁.trees 0).build [1]) = 3
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₂₁₀]
        decide
      · intro m hm
        have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases hm012 with rfl | rfl | rfl <;> simp [hcr₂₁₀]
    have hq1₂₁₀ : (G₂₁.trees 0).build.quota [1] = 4 := by
      rw [hb₂₁₀]
      have h1 := BuildState.create_quota_parent
        (B := ((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 0).children.length))
        (p := [1]) (q := [1, 2]) (qq := (e3TripleNodeOneTwo 0).children.length)
        (by simp)
      rw [h1, ← hb₁₈₀]
      omega
    -- Post-round-7 build facts, tree 1 (round-7 create at `[1, 1]`).
    have hb₂₁₁ : (G₂₁.trees 1).build =
        ((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 1).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 1).children.length := by
      have h1 : (G₂₁.trees 1).build = (G₂₀.trees 1).build := by
        rw [hG₂₁def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      have h2 : (G₂₀.trees 1).build =
          (G₁₉.trees 1).build.create [1] [1, 1]
            (e3TripleNodeOneOne 1).children.length := by
        rw [hG₂₀def]
        rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
          hns₁₉₁, List.cons_append, List.nil_append]
      have h3 : (G₁₉.trees 1).build = (G₁₈.trees 1).build := by
        rw [hG₁₉def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      rw [h1, h2, h3, hb₁₈₁]
    have hcr₂₁₁ : (G₂₁.trees 1).build.created =
        {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1]} := by
      rw [hb₂₁₁]
      ext x
      simp only [BuildState.create_mem_created,
        bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    have hnsR₂₁₁ : (G₂₁.trees 1).build.nextSlot [] = 2 := by
      show Nat.find (exists_missing_slot (G₂₁.trees 1).build []) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₂₁₁]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₂₁₁]
    have hqR₂₁₁ : (G₂₁.trees 1).build.quota [] = 0 := by
      rw [hb₂₁₁]
      have h2 := BuildState.create_quota_other
        (B := ((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 1).children.length))
        (p := [1]) (q := [1, 1]) (x := []) (qq := (e3TripleNodeOneOne 1).children.length)
        (by decide) (by decide)
      rw [h2, ← hb₁₈₁]
      exact hqR₁₈₁
    have hns0₂₁₁ : (G₂₁.trees 1).build.nextSlot [0] = 3 := by
      show Nat.find (exists_missing_slot (G₂₁.trees 1).build [0]) = 3
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₂₁₁]
        decide
      · intro m hm
        have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases hm012 with rfl | rfl | rfl <;> simp [hcr₂₁₁]
    have hq0₂₁₁ : (G₂₁.trees 1).build.quota [0] = 0 := by
      rw [hb₂₁₁]
      have h1 := BuildState.create_quota_other
        (B := ((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 1).children.length))
        (p := [1]) (q := [1, 1]) (x := [0]) (qq := (e3TripleNodeOneOne 1).children.length)
        (by decide) (by decide)
      rw [h1, ← hb₁₈₁]
      omega
    have hns1₂₁₁ : (G₂₁.trees 1).build.nextSlot [1] = 2 := by
      show Nat.find (exists_missing_slot (G₂₁.trees 1).build [1]) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₂₁₁]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₂₁₁]
    have hq1₂₁₁ : (G₂₁.trees 1).build.quota [1] = 4 := by
      rw [hb₂₁₁]
      have h1 := BuildState.create_quota_parent
        (B := ((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 1).children.length))
        (p := [1]) (q := [1, 1]) (qq := (e3TripleNodeOneOne 1).children.length)
        (by simp)
      rw [h1, ← hb₁₈₁]
      omega
    -- Post-round-7 build facts, tree 2 (round-7 create at `[1, 0]`).
    have hb₂₁₂ : (G₂₁.trees 2).build =
        ((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3]
          (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 2).children.length := by
      have h1 : (G₂₁.trees 2).build =
          (G₂₀.trees 2).build.create [1] [1, 0]
            (e3TripleNodeOneZero 2).children.length := by
        rw [hG₂₁def]
        rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
          hns₂₀₂, List.cons_append, List.nil_append]
      have h2 : (G₂₀.trees 2).build = (G₁₈.trees 2).build := by
        rw [hG₂₀def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
        rw [hG₁₉def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      rw [h1, h2, hb₁₈₂]
    have hcr₂₁₂ : (G₂₁.trees 2).build.created =
        {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0]} := by
      rw [hb₂₁₂]
      ext x
      simp only [BuildState.create_mem_created,
        bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    have hnsR₂₁₂ : (G₂₁.trees 2).build.nextSlot [] = 2 := by
      show Nat.find (exists_missing_slot (G₂₁.trees 2).build []) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₂₁₂]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₂₁₂]
    have hqR₂₁₂ : (G₂₁.trees 2).build.quota [] = 0 := by
      rw [hb₂₁₂]
      have h2 := BuildState.create_quota_other
        (B := ((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3]
          (e3TripleNodeZeroThree 2 (by decide)).children.length))
        (p := [1]) (q := [1, 0]) (x := []) (qq := (e3TripleNodeOneZero 2).children.length)
        (by decide) (by decide)
      rw [h2, ← hb₁₈₂]
      exact hqR₁₈₂
    have hns0₂₁₂ : (G₂₁.trees 2).build.nextSlot [0] = 4 := by
      show Nat.find (exists_missing_slot (G₂₁.trees 2).build [0]) = 4
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₂₁₂]
        decide
      · intro m hm
        have hm0123 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hm0123 with rfl | rfl | rfl | rfl <;> simp [hcr₂₁₂]
    have hq0₂₁₂ : (G₂₁.trees 2).build.quota [0] = 0 := by
      rw [hb₂₁₂]
      have h1 := BuildState.create_quota_other
        (B := ((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3]
          (e3TripleNodeZeroThree 2 (by decide)).children.length))
        (p := [1]) (q := [1, 0]) (x := [0]) (qq := (e3TripleNodeOneZero 2).children.length)
        (by decide) (by decide)
      rw [h1, ← hb₁₈₂]
      omega
    have hns1₂₁₂ : (G₂₁.trees 2).build.nextSlot [1] = 1 := by
      show Nat.find (exists_missing_slot (G₂₁.trees 2).build [1]) = 1
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₂₁₂]
        decide
      · intro m hm
        have hm0 : m = 0 := by omega
        subst hm0
        simp [hcr₂₁₂]
    have hq1₂₁₂ : (G₂₁.trees 2).build.quota [1] = 4 := by
      rw [hb₂₁₂]
      have h1 := BuildState.create_quota_parent
        (B := ((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3]
          (e3TripleNodeZeroThree 2 (by decide)).children.length))
        (p := [1]) (q := [1, 0]) (qq := (e3TripleNodeOneZero 2).children.length)
        (by simp)
      rw [h1, ← hb₁₈₂]
      omega
    exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, hround₁', hround₂, hround₃,
      hround₄, hround₅, hround₆, ⟨0, 1, 2, T₁, T₁, G₁₉, G₂₀, by decide, by decide, by decide,
        Or.inl ⟨rfl, hfs₀⟩, ⟨rfl, hfs₁⟩, ⟨rfl, hfs₂⟩⟩,
      hb₂₁, hentries₂₁, hunf₂₁,
      hb₂₁₀, hcr₂₁₀, hnsR₂₁₀, hqR₂₁₀, hns0₂₁₀, hq0₂₁₀, hns1₂₁₀, hq1₂₁₀,
      hb₂₁₁, hcr₂₁₁, hnsR₂₁₁, hqR₂₁₁, hns0₂₁₁, hq0₂₁₁, hns1₂₁₁, hq1₂₁₁,
      hb₂₁₂, hcr₂₁₂, hnsR₂₁₂, hqR₂₁₂, hns0₂₁₂, hq0₂₁₂, hns1₂₁₂, hq1₂₁₂,
      hpost₂₁⟩
  · -- Round 1's first step cannot be a leaf step: at the initial
    -- state the designated position `[0]` holds a level-two node
    -- (label `2`), not a leaf node (label `0`).
    obtain ⟨p, n, nq, hG, hfresh, hT', hleaf, -⟩ := hleaf₁
    obtain ⟨p₂, n₂, nq₂, hp₂, hq₂, hdes₂, hat₂, hnq₂, -⟩ := hleaf
    have hp0 : p₂ = [] := by
      have hc := bfsTripleInitial_trees_created hfund t₁
      rw [hc, Finset.mem_singleton] at hp₂
      exact hp₂
    have hns0 : ((bfsTripleInitial fund hfund).trees t₁).build.nextSlot [] = 0 :=
      bfsTripleInitial_trees_nextSlot hfund t₁
    rw [hp0, hns0, List.nil_append] at hat₂
    have hat0 := bfsTripleInitial_trees_atPath_zero hfund t₁
    have heq : nq₂ = e3TripleNode t₁ := Option.some.inj (hat₂.symm.trans hat0)
    have hlab : (e3TripleNode t₁).label = 0 := by
      rw [← heq]
      exact congrArg WTree.label hnq₂
    have hlab2 : (e3TripleNode t₁).label = 2 := label_levelTwo _
    rw [hlab] at hlab2
    exact absurd hlab2 two_ne_zero.symm

end E3SeventhRound
section E3EighthRound

/-! The `[1, 3]`, `[1, 2]` (seven-create) and `[1, 1]` (seven-create) focus-step lemmas; the APIs they use live
in `E3OneThreeApi` / `E3OneTwoApi` above (and `E3OneOneApi` for `[1, 1]`). Round 8 splits three
ways: tree `0` designates `[1, 3]`, tree `1` designates `[1, 2]`, tree `2` designates `[1, 1]`;
the steps are applied in `bfsFam_round_order` order (tree 2, then 0, then 1, with `C = 23, 24, 25`
and bounds 21, 22, 23). -/


/-- The focus step at `[1, 3]` after round 7: the mirror of
`bfsStepFocusTableAt_of_e3Tree_one_two` for the fourth leaf list of
group `1`, under BFS designation. The state `G` is the post-round-7
state (created `{[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2]}`, next slot `3` at `[1]`,
quota positive at `[1]`); room is
`bound + 1 < (e3TripleNodeOneThree t).children.length` (`24, 26, 31`
on trees `0, 1, 2`), which holds at tree `0`'s turn in round 8
(bound 22 against `C = 24`). -/
theorem bfsStepFocusTableAt_of_e3Tree_one_three
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2]})
    (hns : (G.trees t).build.nextSlot [1] = 3)
    (hquota : 0 < (G.trees t).build.quota [1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 3])
    (htab : (G.trees t).tab [1, 3] = some (e3TripleDatumOneThree t))
    (hat : (G.trees t).region.tree.atPath [1, 3] = some (e3TripleNodeOneThree t))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeOneThree t).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeOneThree t).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [1] (sigmaGenData T.σ G t (e3TripleDatumOneThree t)) Tp
          (e3TripleNodeOneThree t) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumOneThree t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumOneThree t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumOneThree t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumOneThree t).pos.1 = e3TripleNodeOneThree t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeOneThree t).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeOneThree t).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumOneThree t) with hFdef
  have hgen : T.genData G t [t.val, 1, 3] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_one_three hTtab t
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeOneThree t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumOneThree t).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeOneThree t).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeOneThree t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeOneThree t).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumOneThree t } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumOneThree t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumOneThree t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumOneThree t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumOneThree t).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumOneThree t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeOneThree t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeOneThree t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [1] F Tp (e3TripleNodeOneThree t) Xi Xj =
      (G.trees t).step [1] (e3TripleDatumOneThree t) Tp₂
        (e3TripleNodeOneThree t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[1], [t.val, 1, 3], F, Tp, e3TripleNodeOneThree t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[1], e3TripleDatumOneThree t, Tp₂, e3TripleNodeOneThree t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- The focus step at `[1, 2]` after round 7: the seven-create version of
`bfsStepFocusTableAt_of_e3Tree_one_two` for the third leaf list of
group `1`, under BFS designation. The state `G` is the post-round-7
state (created `{[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1]}`, next slot `2` at `[1]`,
quota positive at `[1]`); room is
`bound + 1 < (e3TripleNodeOneTwo t).children.length` (`20, 25, 27`
on trees `0, 1, 2`), which holds at tree `1`'s turn in round 8
(bound 23 against `C = 25`). -/
theorem bfsStepFocusTableAt_of_e3Tree_one_two_seven
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1]})
    (hns : (G.trees t).build.nextSlot [1] = 2)
    (hquota : 0 < (G.trees t).build.quota [1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 2])
    (htab : (G.trees t).tab [1, 2] = some (e3TripleDatumOneTwo t))
    (hat : (G.trees t).region.tree.atPath [1, 2] = some (e3TripleNodeOneTwo t))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeOneTwo t).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeOneTwo t).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [1] (sigmaGenData T.σ G t (e3TripleDatumOneTwo t)) Tp
          (e3TripleNodeOneTwo t) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumOneTwo t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumOneTwo t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumOneTwo t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumOneTwo t).pos.1 = e3TripleNodeOneTwo t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeOneTwo t).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeOneTwo t).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumOneTwo t) with hFdef
  have hgen : T.genData G t [t.val, 1, 2] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_one_two hTtab t
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeOneTwo t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumOneTwo t).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeOneTwo t).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeOneTwo t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeOneTwo t).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumOneTwo t } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumOneTwo t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumOneTwo t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumOneTwo t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumOneTwo t).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumOneTwo t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeOneTwo t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeOneTwo t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [1] F Tp (e3TripleNodeOneTwo t) Xi Xj =
      (G.trees t).step [1] (e3TripleDatumOneTwo t) Tp₂
        (e3TripleNodeOneTwo t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[1], [t.val, 1, 2], F, Tp, e3TripleNodeOneTwo t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[1], e3TripleDatumOneTwo t, Tp₂, e3TripleNodeOneTwo t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- The focus step at `[1, 1]` after round 7: the seven-create version of
`bfsStepFocusTableAt_of_e3Tree_one_one_six` for the second leaf list of
group `1`, under BFS designation. The state `G` is the post-round-7
state (created `{[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0]}`, next slot `1` at `[1]`,
quota positive at `[1]`); room is
`bound + 1 < (e3TripleNodeOneOne t).children.length` (`19, 21, 23`
on trees `0, 1, 2`), which holds at tree `2`'s turn in round 8
(bound 21 against `C = 23`). -/
theorem bfsStepFocusTableAt_of_e3Tree_one_one_seven
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0]})
    (hns : (G.trees t).build.nextSlot [1] = 1)
    (hquota : 0 < (G.trees t).build.quota [1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 1])
    (htab : (G.trees t).tab [1, 1] = some (e3TripleDatumOneOne t))
    (hat : (G.trees t).region.tree.atPath [1, 1] = some (e3TripleNodeOneOne t))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeOneOne t).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeOneOne t).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [1] (sigmaGenData T.σ G t (e3TripleDatumOneOne t)) Tp
          (e3TripleNodeOneOne t) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumOneOne t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumOneOne t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumOneOne t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumOneOne t).pos.1 = e3TripleNodeOneOne t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeOneOne t).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeOneOne t).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumOneOne t) with hFdef
  have hgen : T.genData G t [t.val, 1, 1] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_one_one hTtab t
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeOneOne t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumOneOne t).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeOneOne t).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeOneOne t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeOneOne t).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumOneOne t } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumOneOne t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumOneOne t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumOneOne t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumOneOne t).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumOneOne t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeOneOne t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeOneOne t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [1] F Tp (e3TripleNodeOneOne t) Xi Xj =
      (G.trees t).step [1] (e3TripleDatumOneOne t) Tp₂
        (e3TripleNodeOneOne t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[1], [t.val, 1, 1], F, Tp, e3TripleNodeOneOne t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[1], e3TripleDatumOneOne t, Tp₂, e3TripleNodeOneOne t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

end E3EighthRound


end Erdos592
