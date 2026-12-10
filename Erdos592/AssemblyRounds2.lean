/-
Erdos592/AssemblyRounds2.lean — E3 leaf rounds 28+ (stages C/D).

Split out on 2026-12-11 (round 28, stages C/D): `AssemblyRounds.lean`
reached 15,197 lines with round 28's step lemmas and round theorem
appended, and the VM build was OOM-killed (6 GB cell ceiling). The split
is purely organisational — no statement changes, no new declarations
beyond the round-28 lemmas/theorem that land here, no reordering.
Contents: `E3TwentyEighthRound` and later leaf-round sections (stage C
step lemmas + stage D round theorems). Rounds 11–27 stay in
`Erdos592/AssemblyRounds.lean`; stage A (API) in
`Erdos592/Assembly.lean`; stage B (designation) in the
`AssemblyBfsOrderLeaf*` modules.
-/

import Erdos592.Assembly
import Erdos592.AssemblyBfsOrder
import Erdos592.AssemblyBfsOrderLeaf
import Erdos592.AssemblyBfsOrderLeaf2
import Erdos592.AssemblyBfsOrderLeaf3
import Erdos592.AssemblyBfsOrderLeaf4
import Erdos592.AssemblyBfsOrderLeaf5
import Erdos592.AssemblyBfsOrderLeaf6
import Erdos592.AssemblySteps
import Erdos592.AssemblyRounds

open Ordinal Erdos592

namespace Erdos592

section E3TwentyEighthRound

/-- The leaf step at `[0, 1, 6]` on tree `0` after round 27: the seventeenth leaf step of the E3 family (round 28, `r = 27`), value `3 * 27 + 0 + 1 = 82`, parent `[0, 1]` created with positive quota and BFS-designated next slot `6`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_six_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 6)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 6])
    (hat : (G.trees t).region.tree.atPath [0, 1, 6] =
      some (WTree.node 0 (some (3 * 27 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 27 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 27 + t.val + 1)
        (WTree.node 0 (some (3 * 27 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 27 + t.val + 1,
    WTree.node 0 (some (3 * 27 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 27 + t.val + 1,
      WTree.node 0 (some (3 * 27 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 8]` on tree `1` after round 27: the seventeenth leaf step of the E3 family (round 28, `r = 27`), value `3 * 27 + 1 + 1 = 83`, parent `[0, 1]` created with positive quota and BFS-designated next slot `8`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_eight_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 8)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 8])
    (hat : (G.trees t).region.tree.atPath [0, 1, 8] =
      some (WTree.node 0 (some (3 * 27 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 27 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 27 + t.val + 1)
        (WTree.node 0 (some (3 * 27 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 27 + t.val + 1,
    WTree.node 0 (some (3 * 27 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 27 + t.val + 1,
      WTree.node 0 (some (3 * 27 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 7]` on tree `2` after round 27: the seventeenth leaf step of the E3 family (round 28, `r = 27`), value `3 * 27 + 2 + 1 = 84`, parent `[0, 1]` created with positive quota and BFS-designated next slot `7`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_seven_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 7)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 7])
    (hat : (G.trees t).region.tree.atPath [0, 1, 7] =
      some (WTree.node 0 (some (3 * 27 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 27 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 27 + t.val + 1)
        (WTree.node 0 (some (3 * 27 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 27 + t.val + 1,
    WTree.node 0 (some (3 * 27 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 27 + t.val + 1,
      WTree.node 0 (some (3 * 27 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 1600000 in
/-- Round 28: the seventeenth leaf round (`r = 27`). After the sixteenth leaf round (`bfsLeafRound_twenty_seven`), tree `0`
steps at `[0, 1, 6]` (its `[0, 1]` quota is down to 4), tree `1` at `[0, 1, 8]`, and tree `2` at `[0, 1, 7]`, in order `0, 1, 2` (values `82, 83, 84`; bounds
`81 < 82`, `82 < 83`, `83 < 84`), ending at bound `84`. The conclusion
carries the per-tree build equations (twenty-eight creates), the updated
nextSlot/quota at `[0, 0]` and `[0, 1]`, and the fund + region-tree
preservation block for the next round. -/
theorem bfsLeafRound_twenty_eight
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ G₆₃ G₆₆ G₆₉ G₇₂ G₇₅ G₇₈ G₈₁ G₈₄ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₈.plays k), T₁.tab⟩ G₄₈ G₅₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₁.plays k), T₁.tab⟩ G₅₁ G₅₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₄.plays k), T₁.tab⟩ G₅₄ G₅₇ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₇.plays k), T₁.tab⟩ G₅₇ G₆₀ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₀.plays k), T₁.tab⟩ G₆₀ G₆₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₃.plays k), T₁.tab⟩ G₆₃ G₆₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₆.plays k), T₁.tab⟩ G₆₆ G₆₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₉.plays k), T₁.tab⟩ G₆₉ G₇₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₂.plays k), T₁.tab⟩ G₇₂ G₇₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₅.plays k), T₁.tab⟩ G₇₅ G₇₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₈.plays k), T₁.tab⟩ G₇₈ G₈₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₈₁.plays k), T₁.tab⟩ G₈₁ G₈₄ ∧
      G₈₄.bound = 84 ∧
      (G₈₄.trees 0).play.entries = [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 4), (0, 0)] ∧
      ¬ G₈₄.Complete ∧
      (G₈₄.trees 0).build =
        (((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0 ∧
      (G₈₄.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6]} ∧
      (G₈₄.trees 0).build.nextSlot [] = 2 ∧
      (G₈₄.trees 0).build.quota [] = 0 ∧
      (G₈₄.trees 0).build.nextSlot [0] = 2 ∧
      (G₈₄.trees 0).build.quota [0] = 0 ∧
      (G₈₄.trees 0).build.nextSlot [1] = 7 ∧
      (G₈₄.trees 0).build.quota [1] = 0 ∧
      (G₈₄.trees 0).build.nextSlot [0, 0] = 10 ∧
      (G₈₄.trees 0).build.quota [0, 0] = 0 ∧
      (G₈₄.trees 0).build.nextSlot [0, 1] = 7 ∧
      (G₈₄.trees 0).build.quota [0, 1] = 4 ∧
      (G₈₄.trees 1).build =
        (((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0 ∧
      (G₈₄.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8]} ∧
      (G₈₄.trees 1).build.nextSlot [] = 2 ∧
      (G₈₄.trees 1).build.quota [] = 0 ∧
      (G₈₄.trees 1).build.nextSlot [0] = 3 ∧
      (G₈₄.trees 1).build.quota [0] = 0 ∧
      (G₈₄.trees 1).build.nextSlot [1] = 6 ∧
      (G₈₄.trees 1).build.quota [1] = 0 ∧
      (G₈₄.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₈₄.trees 1).build.quota [0, 0] = 0 ∧
      (G₈₄.trees 1).build.nextSlot [0, 1] = 9 ∧
      (G₈₄.trees 1).build.quota [0, 1] = 3 ∧
      (G₈₄.trees 2).build =
        (((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0 ∧
      (G₈₄.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7]} ∧
      (G₈₄.trees 2).build.nextSlot [] = 2 ∧
      (G₈₄.trees 2).build.quota [] = 0 ∧
      (G₈₄.trees 2).build.nextSlot [0] = 4 ∧
      (G₈₄.trees 2).build.quota [0] = 0 ∧
      (G₈₄.trees 2).build.nextSlot [1] = 5 ∧
      (G₈₄.trees 2).build.quota [1] = 0 ∧
      (G₈₄.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₈₄.trees 2).build.quota [0, 0] = 0 ∧
      (G₈₄.trees 2).build.nextSlot [0, 1] = 8 ∧
      (G₈₄.trees 2).build.quota [0, 1] = 5 ∧
      ∀ (t : Fin 3),
        (G₈₄.trees t).fund = fund ∧
        (G₈₄.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 27 gives the focus phase plus the first sixteen leaf rounds; the seventeenth leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆, hround₂₇,
      hb₈₁, hent₈₁, _, hb₈₁₀, hcr₈₁₀, hnsR₈₁₀, hqR₈₁₀, hns0₈₁₀, hq0₈₁₀, hns1₈₁₀, hq1₈₁₀, hns00₈₁₀, hq00₈₁₀, hns01₈₁₀, hq01₈₁₀,
      hb₈₁₁, hcr₈₁₁, hnsR₈₁₁, hqR₈₁₁, hns0₈₁₁, hq0₈₁₁, hns1₈₁₁, hq1₈₁₁, hns00₈₁₁, hq00₈₁₁, hns01₈₁₁, hq01₈₁₁,
      hb₈₁₂, hcr₈₁₂, hnsR₈₁₂, hqR₈₁₂, hns0₈₁₂, hq0₈₁₂, hns1₈₁₂, hq1₈₁₂, hns00₈₁₂, hq00₈₁₂, hns01₈₁₂, hq01₈₁₂,
      hpost₈₁⟩ :=
    bfsLeafRound_twenty_seven hfund hTtab hσ
  have hG₈₁ : G₈₁.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₂₇
  have htreeG₈₁ : ∀ t : Fin 3,
      (G₈₁.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₈₁ t).2
  -- Step 1: tree 0 at `[0, 1, 6]` (bound 81, value 82).
  have hlab01_0 : (G₈₁.trees 0).region.labelAt [0, 1] = 1 := by
    have hat : (G₈₁.trees 0).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 0) := by
      rw [htreeG₈₁ 0]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₈₁.trees 0).build.quota [0, 1] := by
    rw [hq01₈₁₀]
    decide
  have hdes_0 : (G₈₁.trees 0).build.IsBfsDesignated [0, 1, 6] := by
    rw [hb₈₁₀]
    exact BuildState.isBfsDesignated_zero_one_six_of_twenty_seven_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat01_0 : (G₈₁.trees 0).region.tree.atPath [0, 1, 6] =
      some (WTree.node 0 (some (3 * 27 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₈₁ 0]
    exact bfsTripleInitial_trees_atPath_zero_one_six_t0 hfund
  have hfresh_0 : G₈₁.bound < 3 * 27 + (0 : Fin 3).val + 1 := by
    rw [hb₈₁]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_one_six_t0
    hG₈₁ 0 hcr₈₁₀ hns01₈₁₀ hq_0 hdes_0 hat01_0 hfresh_0
  set G₈₂ := G₈₁.stepLeaf 0 [0, 1] (3 * 27 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 27 + (0 : Fin 3).val + 1)) []) hG₈₁ hfresh_0 with hG₈₂def
  have hG₈₂ : G₈₂.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₈₂ : G₈₂.bound = 82 := by
    have h := ThreeIterState.stepLeaf_bound G₈₁ 0 [0, 1] (3 * 27 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 27 + (0 : Fin 3).val + 1)) []) hG₈₁ hfresh_0
    rw [hb₈₁] at h
    exact h
  have hent₈₂ : (G₈₂.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 4), (0, 0)] := by
    rw [hG₈₂def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₈₁.trees 0).play.entries
        ((G₈₁.trees 0).region.labelAt [0, 1])
        ((G₈₁.trees 0).build.quota [0, 1] - 1) 0 0 =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 4), (0, 0)]
    rw [hent₈₁, hlab01_0, hq01₈₁₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₈₂₁ : (G₈₂.trees 1).build = (G₈₁.trees 1).build := by
    rw [hG₈₂def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₈₂₁ : (G₈₂.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7]} := by
    rw [hb₈₂₁]
    exact hcr₈₁₁
  have htreeG₈₂ : ∀ t : Fin 3,
      (G₈₂.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₈₂def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₈₁ t
  -- Tree 1 steps at `[0, 1, 8]`: quota/nextSlot at `[0, 1]` at G82.
  have hq01₈₂₁ : (G₈₂.trees 1).build.quota [0, 1] = 4 := by
    rw [hb₈₂₁]
    exact hq01₈₁₁
  have hns01₈₂₁ : (G₈₂.trees 1).build.nextSlot [0, 1] = 8 := by
    show Nat.find (exists_missing_slot (G₈₂.trees 1).build [0, 1]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₂₁]
  -- Step 2: tree 1 at `[0, 1, 8]` (bound 82, value 83).
  have hlab01_1 : (G₈₂.trees 1).region.labelAt [0, 1] = 1 := by
    have hat : (G₈₂.trees 1).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 1) := by
      rw [htreeG₈₂ 1]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₈₂.trees 1).build.quota [0, 1] := by
    rw [hq01₈₂₁]
    decide
  have hdes_1 : (G₈₂.trees 1).build.IsBfsDesignated [0, 1, 8] := by
    rw [hb₈₂₁, hb₈₁₁]
    exact BuildState.isBfsDesignated_zero_one_eight_of_twenty_seven_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat01_1 : (G₈₂.trees 1).region.tree.atPath [0, 1, 8] =
      some (WTree.node 0 (some (3 * 27 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₈₂ 1]
    exact bfsTripleInitial_trees_atPath_zero_one_eight hfund
  have hfresh_1 : G₈₂.bound < 3 * 27 + (1 : Fin 3).val + 1 := by
    rw [hb₈₂]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_one_eight_t1
    hG₈₂ 1 hcr₈₂₁ hns01₈₂₁ hq_1 hdes_1 hat01_1 hfresh_1
  set G₈₃ := G₈₂.stepLeaf 1 [0, 1] (3 * 27 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 27 + (1 : Fin 3).val + 1)) []) hG₈₂ hfresh_1 with hG₈₃def
  have hG₈₃ : G₈₃.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₈₃ : G₈₃.bound = 83 := by
    have h := ThreeIterState.stepLeaf_bound G₈₂ 1 [0, 1] (3 * 27 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 27 + (1 : Fin 3).val + 1)) []) hG₈₂ hfresh_1
    rw [hb₈₂] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₈₂₂ : (G₈₂.trees 2).build = (G₈₁.trees 2).build := by
    rw [hG₈₂def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₈₃₂ : (G₈₃.trees 2).build = (G₈₂.trees 2).build := by
    rw [hG₈₃def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₈₃₂ : (G₈₃.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6]} := by
    rw [hb₈₃₂, hb₈₂₂]
    exact hcr₈₁₂
  have htreeG₈₃ : ∀ t : Fin 3,
      (G₈₃.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₈₃def, ThreeIterState.stepLeaf_region_tree, hG₈₂def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₈₁ t
  have hq01₈₃₂ : (G₈₃.trees 2).build.quota [0, 1] = 6 := by
    rw [hb₈₃₂, hb₈₂₂]
    exact hq01₈₁₂
  have hns01₈₃₂ : (G₈₃.trees 2).build.nextSlot [0, 1] = 7 := by
    rw [hb₈₃₂, hb₈₂₂]
    exact hns01₈₁₂
  -- Step 3: tree 2 at `[0, 1, 7]` (bound 83, value 84).
  have hlab01_2 : (G₈₃.trees 2).region.labelAt [0, 1] = 1 := by
    have hat : (G₈₃.trees 2).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 2) := by
      rw [htreeG₈₃ 2]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₈₃.trees 2).build.quota [0, 1] := by
    rw [hq01₈₃₂]
    decide
  have hdes_2 : (G₈₃.trees 2).build.IsBfsDesignated [0, 1, 7] := by
    rw [hb₈₃₂, hb₈₂₂, hb₈₁₂]
    exact BuildState.isBfsDesignated_zero_one_seven_of_twenty_seven_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat01_2 : (G₈₃.trees 2).region.tree.atPath [0, 1, 7] =
      some (WTree.node 0 (some (3 * 27 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₈₃ 2]
    exact bfsTripleInitial_trees_atPath_zero_one_seven_t2 hfund
  have hfresh_2 : G₈₃.bound < 3 * 27 + (2 : Fin 3).val + 1 := by
    rw [hb₈₃]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_one_seven_t2
    hG₈₃ 2 hcr₈₃₂ hns01₈₃₂ hq_2 hdes_2 hat01_2 hfresh_2
  set G₈₄ := G₈₃.stepLeaf 2 [0, 1] (3 * 27 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 27 + (2 : Fin 3).val + 1)) []) hG₈₃ hfresh_2 with hG₈₄def
  have hG₈₄ : G₈₄.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₈₄ : G₈₄.bound = 84 := by
    have h := ThreeIterState.stepLeaf_bound G₈₃ 2 [0, 1] (3 * 27 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 27 + (2 : Fin 3).val + 1)) []) hG₈₃ hfresh_2
    rw [hb₈₃] at h
    exact h
  -- Post-round-28 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₈₄ : (G₈₄.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 4), (0, 0)] := by
    rw [hG₈₄def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₈₃def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₈₂
  have hunf₈₄ : ¬ G₈₄.Complete := by
    intro hcomp
    have hunf : (G₈₄.trees 0).play.Unfinished :=
      ⟨(1, 4), by rw [hentries₈₄]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₈₄ : ∀ t : Fin 3,
      (G₈₄.trees t).fund = fund ∧
      (G₈₄.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₈₄def, ThreeIterState.stepLeaf_fund, hG₈₃def,
        ThreeIterState.stepLeaf_fund, hG₈₂def, ThreeIterState.stepLeaf_fund]
      exact (hpost₈₁ t).1
    · rw [hG₈₄def, ThreeIterState.stepLeaf_region_tree, hG₈₃def,
        ThreeIterState.stepLeaf_region_tree, hG₈₂def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₈₁ t).2
  -- Post-round-27 build facts, tree 0 (round-27 leaf create at `[0, 1, 6]`).
  have hb₈₄₀ : (G₈₄.trees 0).build =
      (((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0 := by
    have h1 : (G₈₄.trees 0).build = (G₈₃.trees 0).build := by
      rw [hG₈₄def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₈₃.trees 0).build = (G₈₂.trees 0).build := by
      rw [hG₈₃def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₈₂.trees 0).build =
        (G₈₁.trees 0).build.create [0, 1] [0, 1, 6] 0 := by
      rw [hG₈₂def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₈₁₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₈₁₀]
  have hcr₈₄₀ : (G₈₄.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6]} := by
    rw [hb₈₄₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₈₄₀ : (G₈₄.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₈₄₀]
  have hqR₈₄₀ : (G₈₄.trees 0).build.quota [] = 0 := by
    rw [hb₈₄₀, ← hb₈₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₈₁.trees 0).build) (p := [0, 1]) (q := [0, 1, 6]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₈₁₀
  have hns0₈₄₀ : (G₈₄.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₈₄₀]
  have hq0₈₄₀ : (G₈₄.trees 0).build.quota [0] = 0 := by
    rw [hb₈₄₀, ← hb₈₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₈₁.trees 0).build) (p := [0, 1]) (q := [0, 1, 6]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₈₁₀
  have hns1₈₄₀ : (G₈₄.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₄₀]
  have hq1₈₄₀ : (G₈₄.trees 0).build.quota [1] = 0 := by
    rw [hb₈₄₀, ← hb₈₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₈₁.trees 0).build) (p := [0, 1]) (q := [0, 1, 6]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₈₁₀
  have hns00₈₄₀ : (G₈₄.trees 0).build.nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 0).build [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₄₀]
  have hq00₈₄₀ : (G₈₄.trees 0).build.quota [0, 0] = 0 := by
    rw [hb₈₄₀, ← hb₈₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₈₁.trees 0).build) (p := [0, 1]) (q := [0, 1, 6]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₈₁₀
  have hns01₈₄₀ : (G₈₄.trees 0).build.nextSlot [0, 1] = 7 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 0).build [0, 1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₄₀]
  have hq01₈₄₀ : (G₈₄.trees 0).build.quota [0, 1] = 4 := by
    rw [hb₈₄₀, ← hb₈₁₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₈₁.trees 0).build) (p := [0, 1]) (q := [0, 1, 6]) (qq := 0)
      (by decide)
    rw [h1, hq01₈₁₀]
  -- Post-round-27 build facts, tree 1 (round-27 leaf create at `[0, 1, 8]`).
  have hb₈₄₁ : (G₈₄.trees 1).build =
      (((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0 := by
    have h1 : (G₈₄.trees 1).build = (G₈₃.trees 1).build := by
      rw [hG₈₄def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₈₂.trees 1).build = (G₈₁.trees 1).build := by
      rw [hG₈₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₈₃.trees 1).build =
        (G₈₂.trees 1).build.create [0, 1] [0, 1, 8] 0 := by
      rw [hG₈₃def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₈₂₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₈₁₁]
  have hcr₈₄₁ : (G₈₄.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8]} := by
    rw [hb₈₄₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₈₄₁ : (G₈₄.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₈₄₁]
  have hqR₈₄₁ : (G₈₄.trees 1).build.quota [] = 0 := by
    rw [hb₈₄₁, ← hb₈₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₈₁.trees 1).build) (p := [0, 1]) (q := [0, 1, 8]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₈₁₁
  have hns0₈₄₁ : (G₈₄.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₈₄₁]
  have hq0₈₄₁ : (G₈₄.trees 1).build.quota [0] = 0 := by
    rw [hb₈₄₁, ← hb₈₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₈₁.trees 1).build) (p := [0, 1]) (q := [0, 1, 8]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₈₁₁
  have hns1₈₄₁ : (G₈₄.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₄₁]
  have hq1₈₄₁ : (G₈₄.trees 1).build.quota [1] = 0 := by
    rw [hb₈₄₁, ← hb₈₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₈₁.trees 1).build) (p := [0, 1]) (q := [0, 1, 8]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₈₁₁
  have hns00₈₄₁ : (G₈₄.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₄₁]
  have hq00₈₄₁ : (G₈₄.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₈₄₁, ← hb₈₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₈₁.trees 1).build) (p := [0, 1]) (q := [0, 1, 8]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₈₁₁
  have hns01₈₄₁ : (G₈₄.trees 1).build.nextSlot [0, 1] = 9 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 1).build [0, 1]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₄₁]
  have hq01₈₄₁ : (G₈₄.trees 1).build.quota [0, 1] = 3 := by
    rw [hb₈₄₁, ← hb₈₁₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₈₁.trees 1).build) (p := [0, 1]) (q := [0, 1, 8]) (qq := 0)
      (by decide)
    rw [h1, hq01₈₁₁]
  -- Post-round-27 build facts, tree 2 (round-27 leaf create at `[0, 1, 7]`).
  have hb₈₄₂ : (G₈₄.trees 2).build =
      (((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0 := by
    have h2 : (G₈₃.trees 2).build = (G₈₂.trees 2).build := by
      rw [hG₈₃def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₈₂.trees 2).build = (G₈₁.trees 2).build := by
      rw [hG₈₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₈₄.trees 2).build =
        (G₈₃.trees 2).build.create [0, 1] [0, 1, 7] 0 := by
      rw [hG₈₄def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₈₃₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₈₁₂]
  have hcr₈₄₂ : (G₈₄.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7]} := by
    rw [hb₈₄₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₈₄₂ : (G₈₄.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₈₄₂]
  have hqR₈₄₂ : (G₈₄.trees 2).build.quota [] = 0 := by
    rw [hb₈₄₂, ← hb₈₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₈₁.trees 2).build) (p := [0, 1]) (q := [0, 1, 7]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₈₁₂
  have hns0₈₄₂ : (G₈₄.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₈₄₂]
  have hq0₈₄₂ : (G₈₄.trees 2).build.quota [0] = 0 := by
    rw [hb₈₄₂, ← hb₈₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₈₁.trees 2).build) (p := [0, 1]) (q := [0, 1, 7]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₈₁₂
  have hns1₈₄₂ : (G₈₄.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₄₂]
  have hq1₈₄₂ : (G₈₄.trees 2).build.quota [1] = 0 := by
    rw [hb₈₄₂, ← hb₈₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₈₁.trees 2).build) (p := [0, 1]) (q := [0, 1, 7]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₈₁₂
  have hns00₈₄₂ : (G₈₄.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₄₂]
  have hq00₈₄₂ : (G₈₄.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₈₄₂, ← hb₈₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₈₁.trees 2).build) (p := [0, 1]) (q := [0, 1, 7]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₈₁₂
  have hns01₈₄₂ : (G₈₄.trees 2).build.nextSlot [0, 1] = 8 := by
    show Nat.find (exists_missing_slot (G₈₄.trees 2).build [0, 1]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₄₂]
  have hq01₈₄₂ : (G₈₄.trees 2).build.quota [0, 1] = 5 := by
    rw [hb₈₄₂, ← hb₈₁₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₈₁.trees 2).build) (p := [0, 1]) (q := [0, 1, 7]) (qq := 0)
      (by decide)
    rw [h1, hq01₈₁₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁, G₈₄,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆, hround₂₇,
    ⟨0, 1, 2, G₈₂, G₈₃, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₈₄, hentries₈₄, hunf₈₄,
    hb₈₄₀, hcr₈₄₀, hnsR₈₄₀, hqR₈₄₀, hns0₈₄₀, hq0₈₄₀, hns1₈₄₀, hq1₈₄₀, hns00₈₄₀, hq00₈₄₀, hns01₈₄₀, hq01₈₄₀,
    hb₈₄₁, hcr₈₄₁, hnsR₈₄₁, hqR₈₄₁, hns0₈₄₁, hq0₈₄₁, hns1₈₄₁, hq1₈₄₁, hns00₈₄₁, hq00₈₄₁, hns01₈₄₁, hq01₈₄₁,
    hb₈₄₂, hcr₈₄₂, hnsR₈₄₂, hqR₈₄₂, hns0₈₄₂, hq0₈₄₂, hns1₈₄₂, hq1₈₄₂, hns00₈₄₂, hq00₈₄₂, hns01₈₄₂, hq01₈₄₂,
    hpost₈₄⟩

end E3TwentyEighthRound

section E3TwentyNinthRound

/-- The leaf step at `[0, 1, 7]` on tree `0` after round 28: the eighteenth leaf step of the E3 family (round 29, `r = 28`), value `3 * 28 + 0 + 1 = 85`, parent `[0, 1]` created with positive quota and BFS-designated next slot `7`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_seven_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 7)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 7])
    (hat : (G.trees t).region.tree.atPath [0, 1, 7] =
      some (WTree.node 0 (some (3 * 28 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 28 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 28 + t.val + 1)
        (WTree.node 0 (some (3 * 28 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 28 + t.val + 1,
    WTree.node 0 (some (3 * 28 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 28 + t.val + 1,
      WTree.node 0 (some (3 * 28 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 9]` on tree `1` after round 28: the eighteenth leaf step of the E3 family (round 29, `r = 28`), value `3 * 28 + 1 + 1 = 86`, parent `[0, 1]` created with positive quota and BFS-designated next slot `9`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_nine_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 9)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 9])
    (hat : (G.trees t).region.tree.atPath [0, 1, 9] =
      some (WTree.node 0 (some (3 * 28 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 28 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 28 + t.val + 1)
        (WTree.node 0 (some (3 * 28 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 28 + t.val + 1,
    WTree.node 0 (some (3 * 28 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 28 + t.val + 1,
      WTree.node 0 (some (3 * 28 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 8]` on tree `2` after round 28: the eighteenth leaf step of the E3 family (round 29, `r = 28`), value `3 * 28 + 2 + 1 = 87`, parent `[0, 1]` created with positive quota and BFS-designated next slot `8`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_eight_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 8)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 8])
    (hat : (G.trees t).region.tree.atPath [0, 1, 8] =
      some (WTree.node 0 (some (3 * 28 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 28 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 28 + t.val + 1)
        (WTree.node 0 (some (3 * 28 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 28 + t.val + 1,
    WTree.node 0 (some (3 * 28 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 28 + t.val + 1,
      WTree.node 0 (some (3 * 28 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 1600000 in
/-- Round 29: the eighteenth leaf round (`r = 28`). After the seventeenth leaf round (`bfsLeafRound_twenty_eight`), tree `0`
steps at `[0, 1, 7]` (its `[0, 1]` quota is down to 3), tree `1` at `[0, 1, 9]`, and tree `2` at `[0, 1, 8]`, in order `0, 1, 2` (values `85, 86, 87`; bounds
`84 < 85`, `85 < 86`, `86 < 87`), ending at bound `87`. The conclusion
carries the per-tree build equations (twenty-nine creates), the updated
nextSlot/quota at `[0, 0]` and `[0, 1]`, and the fund + region-tree
preservation block for the next round. -/
theorem bfsLeafRound_twenty_nine
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ G₆₃ G₆₆ G₆₉ G₇₂ G₇₅ G₇₈ G₈₁ G₈₄ G₈₇ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₈.plays k), T₁.tab⟩ G₄₈ G₅₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₁.plays k), T₁.tab⟩ G₅₁ G₅₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₄.plays k), T₁.tab⟩ G₅₄ G₅₇ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₇.plays k), T₁.tab⟩ G₅₇ G₆₀ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₀.plays k), T₁.tab⟩ G₆₀ G₆₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₃.plays k), T₁.tab⟩ G₆₃ G₆₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₆.plays k), T₁.tab⟩ G₆₆ G₆₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₉.plays k), T₁.tab⟩ G₆₉ G₇₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₂.plays k), T₁.tab⟩ G₇₂ G₇₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₅.plays k), T₁.tab⟩ G₇₅ G₇₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₈.plays k), T₁.tab⟩ G₇₈ G₈₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₈₁.plays k), T₁.tab⟩ G₈₁ G₈₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₈₄.plays k), T₁.tab⟩ G₈₄ G₈₇ ∧
      G₈₇.bound = 87 ∧
      (G₈₇.trees 0).play.entries = [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 3), (0, 0)] ∧
      ¬ G₈₇.Complete ∧
      (G₈₇.trees 0).build =
        ((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0 ∧
      (G₈₇.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7]} ∧
      (G₈₇.trees 0).build.nextSlot [] = 2 ∧
      (G₈₇.trees 0).build.quota [] = 0 ∧
      (G₈₇.trees 0).build.nextSlot [0] = 2 ∧
      (G₈₇.trees 0).build.quota [0] = 0 ∧
      (G₈₇.trees 0).build.nextSlot [1] = 7 ∧
      (G₈₇.trees 0).build.quota [1] = 0 ∧
      (G₈₇.trees 0).build.nextSlot [0, 0] = 10 ∧
      (G₈₇.trees 0).build.quota [0, 0] = 0 ∧
      (G₈₇.trees 0).build.nextSlot [0, 1] = 8 ∧
      (G₈₇.trees 0).build.quota [0, 1] = 3 ∧
      (G₈₇.trees 1).build =
        ((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0 ∧
      (G₈₇.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9]} ∧
      (G₈₇.trees 1).build.nextSlot [] = 2 ∧
      (G₈₇.trees 1).build.quota [] = 0 ∧
      (G₈₇.trees 1).build.nextSlot [0] = 3 ∧
      (G₈₇.trees 1).build.quota [0] = 0 ∧
      (G₈₇.trees 1).build.nextSlot [1] = 6 ∧
      (G₈₇.trees 1).build.quota [1] = 0 ∧
      (G₈₇.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₈₇.trees 1).build.quota [0, 0] = 0 ∧
      (G₈₇.trees 1).build.nextSlot [0, 1] = 10 ∧
      (G₈₇.trees 1).build.quota [0, 1] = 2 ∧
      (G₈₇.trees 2).build =
        ((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0 ∧
      (G₈₇.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8]} ∧
      (G₈₇.trees 2).build.nextSlot [] = 2 ∧
      (G₈₇.trees 2).build.quota [] = 0 ∧
      (G₈₇.trees 2).build.nextSlot [0] = 4 ∧
      (G₈₇.trees 2).build.quota [0] = 0 ∧
      (G₈₇.trees 2).build.nextSlot [1] = 5 ∧
      (G₈₇.trees 2).build.quota [1] = 0 ∧
      (G₈₇.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₈₇.trees 2).build.quota [0, 0] = 0 ∧
      (G₈₇.trees 2).build.nextSlot [0, 1] = 9 ∧
      (G₈₇.trees 2).build.quota [0, 1] = 4 ∧
      ∀ (t : Fin 3),
        (G₈₇.trees t).fund = fund ∧
        (G₈₇.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 28 gives the focus phase plus the first seventeen leaf rounds; the eighteenth leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁, G₈₄,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆, hround₂₇, hround₂₈,
      hb₈₄, hent₈₄, _, hb₈₄₀, hcr₈₄₀, hnsR₈₄₀, hqR₈₄₀, hns0₈₄₀, hq0₈₄₀, hns1₈₄₀, hq1₈₄₀, hns00₈₄₀, hq00₈₄₀, hns01₈₄₀, hq01₈₄₀,
      hb₈₄₁, hcr₈₄₁, hnsR₈₄₁, hqR₈₄₁, hns0₈₄₁, hq0₈₄₁, hns1₈₄₁, hq1₈₄₁, hns00₈₄₁, hq00₈₄₁, hns01₈₄₁, hq01₈₄₁,
      hb₈₄₂, hcr₈₄₂, hnsR₈₄₂, hqR₈₄₂, hns0₈₄₂, hq0₈₄₂, hns1₈₄₂, hq1₈₄₂, hns00₈₄₂, hq00₈₄₂, hns01₈₄₂, hq01₈₄₂,
      hpost₈₄⟩ :=
    bfsLeafRound_twenty_eight hfund hTtab hσ
  have hG₈₄ : G₈₄.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₂₈
  have htreeG₈₄ : ∀ t : Fin 3,
      (G₈₄.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₈₄ t).2
  -- Step 1: tree 0 at `[0, 1, 7]` (bound 84, value 85).
  have hlab01_0 : (G₈₄.trees 0).region.labelAt [0, 1] = 1 := by
    have hat : (G₈₄.trees 0).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 0) := by
      rw [htreeG₈₄ 0]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₈₄.trees 0).build.quota [0, 1] := by
    rw [hq01₈₄₀]
    decide
  have hdes_0 : (G₈₄.trees 0).build.IsBfsDesignated [0, 1, 7] := by
    rw [hb₈₄₀]
    exact BuildState.isBfsDesignated_zero_one_seven_of_twenty_eight_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat01_0 : (G₈₄.trees 0).region.tree.atPath [0, 1, 7] =
      some (WTree.node 0 (some (3 * 28 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₈₄ 0]
    exact bfsTripleInitial_trees_atPath_zero_one_seven_t0 hfund
  have hfresh_0 : G₈₄.bound < 3 * 28 + (0 : Fin 3).val + 1 := by
    rw [hb₈₄]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_one_seven_t0
    hG₈₄ 0 hcr₈₄₀ hns01₈₄₀ hq_0 hdes_0 hat01_0 hfresh_0
  set G₈₅ := G₈₄.stepLeaf 0 [0, 1] (3 * 28 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 28 + (0 : Fin 3).val + 1)) []) hG₈₄ hfresh_0 with hG₈₅def
  have hG₈₅ : G₈₅.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₈₅ : G₈₅.bound = 85 := by
    have h := ThreeIterState.stepLeaf_bound G₈₄ 0 [0, 1] (3 * 28 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 28 + (0 : Fin 3).val + 1)) []) hG₈₄ hfresh_0
    rw [hb₈₄] at h
    exact h
  have hent₈₅ : (G₈₅.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 3), (0, 0)] := by
    rw [hG₈₅def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₈₄.trees 0).play.entries
        ((G₈₄.trees 0).region.labelAt [0, 1])
        ((G₈₄.trees 0).build.quota [0, 1] - 1) 0 0 =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 3), (0, 0)]
    rw [hent₈₄, hlab01_0, hq01₈₄₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₈₅₁ : (G₈₅.trees 1).build = (G₈₄.trees 1).build := by
    rw [hG₈₅def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₈₅₁ : (G₈₅.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8]} := by
    rw [hb₈₅₁]
    exact hcr₈₄₁
  have htreeG₈₅ : ∀ t : Fin 3,
      (G₈₅.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₈₅def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₈₄ t
  -- Tree 1 steps at `[0, 1, 9]`: quota/nextSlot at `[0, 1]` at G85.
  have hq01₈₅₁ : (G₈₅.trees 1).build.quota [0, 1] = 3 := by
    rw [hb₈₅₁]
    exact hq01₈₄₁
  have hns01₈₅₁ : (G₈₅.trees 1).build.nextSlot [0, 1] = 9 := by
    show Nat.find (exists_missing_slot (G₈₅.trees 1).build [0, 1]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₅₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₅₁]
  -- Step 2: tree 1 at `[0, 1, 9]` (bound 85, value 86).
  have hlab01_1 : (G₈₅.trees 1).region.labelAt [0, 1] = 1 := by
    have hat : (G₈₅.trees 1).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 1) := by
      rw [htreeG₈₅ 1]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₈₅.trees 1).build.quota [0, 1] := by
    rw [hq01₈₅₁]
    decide
  have hdes_1 : (G₈₅.trees 1).build.IsBfsDesignated [0, 1, 9] := by
    rw [hb₈₅₁, hb₈₄₁]
    exact BuildState.isBfsDesignated_zero_one_nine_of_twenty_eight_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat01_1 : (G₈₅.trees 1).region.tree.atPath [0, 1, 9] =
      some (WTree.node 0 (some (3 * 28 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₈₅ 1]
    exact bfsTripleInitial_trees_atPath_zero_one_nine hfund
  have hfresh_1 : G₈₅.bound < 3 * 28 + (1 : Fin 3).val + 1 := by
    rw [hb₈₅]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_one_nine_t1
    hG₈₅ 1 hcr₈₅₁ hns01₈₅₁ hq_1 hdes_1 hat01_1 hfresh_1
  set G₈₆ := G₈₅.stepLeaf 1 [0, 1] (3 * 28 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 28 + (1 : Fin 3).val + 1)) []) hG₈₅ hfresh_1 with hG₈₆def
  have hG₈₆ : G₈₆.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₈₆ : G₈₆.bound = 86 := by
    have h := ThreeIterState.stepLeaf_bound G₈₅ 1 [0, 1] (3 * 28 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 28 + (1 : Fin 3).val + 1)) []) hG₈₅ hfresh_1
    rw [hb₈₅] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₈₅₂ : (G₈₅.trees 2).build = (G₈₄.trees 2).build := by
    rw [hG₈₅def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₈₆₂ : (G₈₆.trees 2).build = (G₈₅.trees 2).build := by
    rw [hG₈₆def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₈₆₂ : (G₈₆.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7]} := by
    rw [hb₈₆₂, hb₈₅₂]
    exact hcr₈₄₂
  have htreeG₈₆ : ∀ t : Fin 3,
      (G₈₆.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₈₆def, ThreeIterState.stepLeaf_region_tree, hG₈₅def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₈₄ t
  have hq01₈₆₂ : (G₈₆.trees 2).build.quota [0, 1] = 5 := by
    rw [hb₈₆₂, hb₈₅₂]
    exact hq01₈₄₂
  have hns01₈₆₂ : (G₈₆.trees 2).build.nextSlot [0, 1] = 8 := by
    rw [hb₈₆₂, hb₈₅₂]
    exact hns01₈₄₂
  -- Step 3: tree 2 at `[0, 1, 8]` (bound 86, value 87).
  have hlab01_2 : (G₈₆.trees 2).region.labelAt [0, 1] = 1 := by
    have hat : (G₈₆.trees 2).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 2) := by
      rw [htreeG₈₆ 2]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₈₆.trees 2).build.quota [0, 1] := by
    rw [hq01₈₆₂]
    decide
  have hdes_2 : (G₈₆.trees 2).build.IsBfsDesignated [0, 1, 8] := by
    rw [hb₈₆₂, hb₈₅₂, hb₈₄₂]
    exact BuildState.isBfsDesignated_zero_one_eight_of_twenty_eight_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat01_2 : (G₈₆.trees 2).region.tree.atPath [0, 1, 8] =
      some (WTree.node 0 (some (3 * 28 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₈₆ 2]
    exact bfsTripleInitial_trees_atPath_zero_one_eight_t2 hfund
  have hfresh_2 : G₈₆.bound < 3 * 28 + (2 : Fin 3).val + 1 := by
    rw [hb₈₆]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_one_eight_t2
    hG₈₆ 2 hcr₈₆₂ hns01₈₆₂ hq_2 hdes_2 hat01_2 hfresh_2
  set G₈₇ := G₈₆.stepLeaf 2 [0, 1] (3 * 28 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 28 + (2 : Fin 3).val + 1)) []) hG₈₆ hfresh_2 with hG₈₇def
  have hG₈₇ : G₈₇.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₈₇ : G₈₇.bound = 87 := by
    have h := ThreeIterState.stepLeaf_bound G₈₆ 2 [0, 1] (3 * 28 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 28 + (2 : Fin 3).val + 1)) []) hG₈₆ hfresh_2
    rw [hb₈₆] at h
    exact h
  -- Post-round-29 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₈₇ : (G₈₇.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 3), (0, 0)] := by
    rw [hG₈₇def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₈₆def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₈₅
  have hunf₈₇ : ¬ G₈₇.Complete := by
    intro hcomp
    have hunf : (G₈₇.trees 0).play.Unfinished :=
      ⟨(1, 3), by rw [hentries₈₇]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₈₇ : ∀ t : Fin 3,
      (G₈₇.trees t).fund = fund ∧
      (G₈₇.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₈₇def, ThreeIterState.stepLeaf_fund, hG₈₆def,
        ThreeIterState.stepLeaf_fund, hG₈₅def, ThreeIterState.stepLeaf_fund]
      exact (hpost₈₄ t).1
    · rw [hG₈₇def, ThreeIterState.stepLeaf_region_tree, hG₈₆def,
        ThreeIterState.stepLeaf_region_tree, hG₈₅def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₈₄ t).2
  -- Post-round-28 build facts, tree 0 (round-28 leaf create at `[0, 1, 7]`).
  have hb₈₇₀ : (G₈₇.trees 0).build =
      ((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0 := by
    have h1 : (G₈₇.trees 0).build = (G₈₆.trees 0).build := by
      rw [hG₈₇def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₈₆.trees 0).build = (G₈₅.trees 0).build := by
      rw [hG₈₆def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₈₅.trees 0).build =
        (G₈₄.trees 0).build.create [0, 1] [0, 1, 7] 0 := by
      rw [hG₈₅def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₈₄₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₈₄₀]
  have hcr₈₇₀ : (G₈₇.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7]} := by
    rw [hb₈₇₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₈₇₀ : (G₈₇.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₈₇₀]
  have hqR₈₇₀ : (G₈₇.trees 0).build.quota [] = 0 := by
    rw [hb₈₇₀, ← hb₈₄₀]
    have h2 := BuildState.create_quota_other
      (B := (G₈₄.trees 0).build) (p := [0, 1]) (q := [0, 1, 7]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₈₄₀
  have hns0₈₇₀ : (G₈₇.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₈₇₀]
  have hq0₈₇₀ : (G₈₇.trees 0).build.quota [0] = 0 := by
    rw [hb₈₇₀, ← hb₈₄₀]
    have h2 := BuildState.create_quota_other
      (B := (G₈₄.trees 0).build) (p := [0, 1]) (q := [0, 1, 7]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₈₄₀
  have hns1₈₇₀ : (G₈₇.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₇₀]
  have hq1₈₇₀ : (G₈₇.trees 0).build.quota [1] = 0 := by
    rw [hb₈₇₀, ← hb₈₄₀]
    have h2 := BuildState.create_quota_other
      (B := (G₈₄.trees 0).build) (p := [0, 1]) (q := [0, 1, 7]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₈₄₀
  have hns00₈₇₀ : (G₈₇.trees 0).build.nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 0).build [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₇₀]
  have hq00₈₇₀ : (G₈₇.trees 0).build.quota [0, 0] = 0 := by
    rw [hb₈₇₀, ← hb₈₄₀]
    have h2 := BuildState.create_quota_other
      (B := (G₈₄.trees 0).build) (p := [0, 1]) (q := [0, 1, 7]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₈₄₀
  have hns01₈₇₀ : (G₈₇.trees 0).build.nextSlot [0, 1] = 8 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 0).build [0, 1]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₇₀]
  have hq01₈₇₀ : (G₈₇.trees 0).build.quota [0, 1] = 3 := by
    rw [hb₈₇₀, ← hb₈₄₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₈₄.trees 0).build) (p := [0, 1]) (q := [0, 1, 7]) (qq := 0)
      (by decide)
    rw [h1, hq01₈₄₀]
  -- Post-round-28 build facts, tree 1 (round-28 leaf create at `[0, 1, 9]`).
  have hb₈₇₁ : (G₈₇.trees 1).build =
      ((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0 := by
    have h1 : (G₈₇.trees 1).build = (G₈₆.trees 1).build := by
      rw [hG₈₇def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₈₅.trees 1).build = (G₈₄.trees 1).build := by
      rw [hG₈₅def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₈₆.trees 1).build =
        (G₈₅.trees 1).build.create [0, 1] [0, 1, 9] 0 := by
      rw [hG₈₆def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₈₅₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₈₄₁]
  have hcr₈₇₁ : (G₈₇.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9]} := by
    rw [hb₈₇₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₈₇₁ : (G₈₇.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₈₇₁]
  have hqR₈₇₁ : (G₈₇.trees 1).build.quota [] = 0 := by
    rw [hb₈₇₁, ← hb₈₄₁]
    have h2 := BuildState.create_quota_other
      (B := (G₈₄.trees 1).build) (p := [0, 1]) (q := [0, 1, 9]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₈₄₁
  have hns0₈₇₁ : (G₈₇.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₈₇₁]
  have hq0₈₇₁ : (G₈₇.trees 1).build.quota [0] = 0 := by
    rw [hb₈₇₁, ← hb₈₄₁]
    have h2 := BuildState.create_quota_other
      (B := (G₈₄.trees 1).build) (p := [0, 1]) (q := [0, 1, 9]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₈₄₁
  have hns1₈₇₁ : (G₈₇.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₇₁]
  have hq1₈₇₁ : (G₈₇.trees 1).build.quota [1] = 0 := by
    rw [hb₈₇₁, ← hb₈₄₁]
    have h2 := BuildState.create_quota_other
      (B := (G₈₄.trees 1).build) (p := [0, 1]) (q := [0, 1, 9]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₈₄₁
  have hns00₈₇₁ : (G₈₇.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₇₁]
  have hq00₈₇₁ : (G₈₇.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₈₇₁, ← hb₈₄₁]
    have h2 := BuildState.create_quota_other
      (B := (G₈₄.trees 1).build) (p := [0, 1]) (q := [0, 1, 9]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₈₄₁
  have hns01₈₇₁ : (G₈₇.trees 1).build.nextSlot [0, 1] = 10 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 1).build [0, 1]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₇₁]
  have hq01₈₇₁ : (G₈₇.trees 1).build.quota [0, 1] = 2 := by
    rw [hb₈₇₁, ← hb₈₄₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₈₄.trees 1).build) (p := [0, 1]) (q := [0, 1, 9]) (qq := 0)
      (by decide)
    rw [h1, hq01₈₄₁]
  -- Post-round-28 build facts, tree 2 (round-28 leaf create at `[0, 1, 8]`).
  have hb₈₇₂ : (G₈₇.trees 2).build =
      ((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0 := by
    have h2 : (G₈₆.trees 2).build = (G₈₅.trees 2).build := by
      rw [hG₈₆def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₈₅.trees 2).build = (G₈₄.trees 2).build := by
      rw [hG₈₅def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₈₇.trees 2).build =
        (G₈₆.trees 2).build.create [0, 1] [0, 1, 8] 0 := by
      rw [hG₈₇def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₈₆₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₈₄₂]
  have hcr₈₇₂ : (G₈₇.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8]} := by
    rw [hb₈₇₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₈₇₂ : (G₈₇.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₈₇₂]
  have hqR₈₇₂ : (G₈₇.trees 2).build.quota [] = 0 := by
    rw [hb₈₇₂, ← hb₈₄₂]
    have h2 := BuildState.create_quota_other
      (B := (G₈₄.trees 2).build) (p := [0, 1]) (q := [0, 1, 8]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₈₄₂
  have hns0₈₇₂ : (G₈₇.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₈₇₂]
  have hq0₈₇₂ : (G₈₇.trees 2).build.quota [0] = 0 := by
    rw [hb₈₇₂, ← hb₈₄₂]
    have h2 := BuildState.create_quota_other
      (B := (G₈₄.trees 2).build) (p := [0, 1]) (q := [0, 1, 8]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₈₄₂
  have hns1₈₇₂ : (G₈₇.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₇₂]
  have hq1₈₇₂ : (G₈₇.trees 2).build.quota [1] = 0 := by
    rw [hb₈₇₂, ← hb₈₄₂]
    have h2 := BuildState.create_quota_other
      (B := (G₈₄.trees 2).build) (p := [0, 1]) (q := [0, 1, 8]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₈₄₂
  have hns00₈₇₂ : (G₈₇.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₇₂]
  have hq00₈₇₂ : (G₈₇.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₈₇₂, ← hb₈₄₂]
    have h2 := BuildState.create_quota_other
      (B := (G₈₄.trees 2).build) (p := [0, 1]) (q := [0, 1, 8]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₈₄₂
  have hns01₈₇₂ : (G₈₇.trees 2).build.nextSlot [0, 1] = 9 := by
    show Nat.find (exists_missing_slot (G₈₇.trees 2).build [0, 1]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₇₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₇₂]
  have hq01₈₇₂ : (G₈₇.trees 2).build.quota [0, 1] = 4 := by
    rw [hb₈₇₂, ← hb₈₄₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₈₄.trees 2).build) (p := [0, 1]) (q := [0, 1, 8]) (qq := 0)
      (by decide)
    rw [h1, hq01₈₄₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁, G₈₄, G₈₇,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆, hround₂₇, hround₂₈,
    ⟨0, 1, 2, G₈₅, G₈₆, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₈₇, hentries₈₇, hunf₈₇,
    hb₈₇₀, hcr₈₇₀, hnsR₈₇₀, hqR₈₇₀, hns0₈₇₀, hq0₈₇₀, hns1₈₇₀, hq1₈₇₀, hns00₈₇₀, hq00₈₇₀, hns01₈₇₀, hq01₈₇₀,
    hb₈₇₁, hcr₈₇₁, hnsR₈₇₁, hqR₈₇₁, hns0₈₇₁, hq0₈₇₁, hns1₈₇₁, hq1₈₇₁, hns00₈₇₁, hq00₈₇₁, hns01₈₇₁, hq01₈₇₁,
    hb₈₇₂, hcr₈₇₂, hnsR₈₇₂, hqR₈₇₂, hns0₈₇₂, hq0₈₇₂, hns1₈₇₂, hq1₈₇₂, hns00₈₇₂, hq00₈₇₂, hns01₈₇₂, hq01₈₇₂,
    hpost₈₇⟩

end E3TwentyNinthRound

section E3ThirtiethRound

/-- The leaf step at `[0, 1, 8]` on tree `0` after round 29: the nineteenth leaf step of the E3 family (round 30, `r = 29`), value `3 * 29 + 0 + 1 = 88`, parent `[0, 1]` created with positive quota and BFS-designated next slot `8`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_eight_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 8)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 8])
    (hat : (G.trees t).region.tree.atPath [0, 1, 8] =
      some (WTree.node 0 (some (3 * 29 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 29 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 29 + t.val + 1)
        (WTree.node 0 (some (3 * 29 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 29 + t.val + 1,
    WTree.node 0 (some (3 * 29 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 29 + t.val + 1,
      WTree.node 0 (some (3 * 29 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 10]` on tree `1` after round 29: the nineteenth leaf step of the E3 family (round 30, `r = 29`), value `3 * 29 + 1 + 1 = 89`, parent `[0, 1]` created with positive quota and BFS-designated next slot `10`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_ten_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 10)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 10])
    (hat : (G.trees t).region.tree.atPath [0, 1, 10] =
      some (WTree.node 0 (some (3 * 29 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 29 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 29 + t.val + 1)
        (WTree.node 0 (some (3 * 29 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 29 + t.val + 1,
    WTree.node 0 (some (3 * 29 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 29 + t.val + 1,
      WTree.node 0 (some (3 * 29 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 9]` on tree `2` after round 29: the nineteenth leaf step of the E3 family (round 30, `r = 29`), value `3 * 29 + 2 + 1 = 90`, parent `[0, 1]` created with positive quota and BFS-designated next slot `9`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_nine_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 9)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 9])
    (hat : (G.trees t).region.tree.atPath [0, 1, 9] =
      some (WTree.node 0 (some (3 * 29 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 29 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 29 + t.val + 1)
        (WTree.node 0 (some (3 * 29 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 29 + t.val + 1,
    WTree.node 0 (some (3 * 29 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 29 + t.val + 1,
      WTree.node 0 (some (3 * 29 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 1600000 in
/-- Round 30: the nineteenth leaf round (`r = 29`). After the eighteenth leaf round (`bfsLeafRound_twenty_nine`), tree `0`
steps at `[0, 1, 8]` (its `[0, 1]` quota is down to 2), tree `1` at `[0, 1, 10]`, and tree `2` at `[0, 1, 9]`, in order `0, 1, 2` (values `88, 89, 90`; bounds
`87 < 88`, `88 < 89`, `89 < 90`), ending at bound `90`. The conclusion
carries the per-tree build equations (thirty creates), the updated
nextSlot/quota at `[0, 0]` and `[0, 1]`, and the fund + region-tree
preservation block for the next round. -/
theorem bfsLeafRound_thirty
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ G₆₃ G₆₆ G₆₉ G₇₂ G₇₅ G₇₈ G₈₁ G₈₄ G₈₇ G₉₀ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₈.plays k), T₁.tab⟩ G₄₈ G₅₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₁.plays k), T₁.tab⟩ G₅₁ G₅₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₄.plays k), T₁.tab⟩ G₅₄ G₅₇ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₇.plays k), T₁.tab⟩ G₅₇ G₆₀ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₀.plays k), T₁.tab⟩ G₆₀ G₆₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₃.plays k), T₁.tab⟩ G₆₃ G₆₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₆.plays k), T₁.tab⟩ G₆₆ G₆₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₉.plays k), T₁.tab⟩ G₆₉ G₇₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₂.plays k), T₁.tab⟩ G₇₂ G₇₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₅.plays k), T₁.tab⟩ G₇₅ G₇₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₈.plays k), T₁.tab⟩ G₇₈ G₈₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₈₁.plays k), T₁.tab⟩ G₈₁ G₈₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₈₄.plays k), T₁.tab⟩ G₈₄ G₈₇ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₈₇.plays k), T₁.tab⟩ G₈₇ G₉₀ ∧
      G₉₀.bound = 90 ∧
      (G₉₀.trees 0).play.entries = [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 2), (0, 0)] ∧
      ¬ G₉₀.Complete ∧
      (G₉₀.trees 0).build =
        (((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0 ∧
      (G₉₀.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8]} ∧
      (G₉₀.trees 0).build.nextSlot [] = 2 ∧
      (G₉₀.trees 0).build.quota [] = 0 ∧
      (G₉₀.trees 0).build.nextSlot [0] = 2 ∧
      (G₉₀.trees 0).build.quota [0] = 0 ∧
      (G₉₀.trees 0).build.nextSlot [1] = 7 ∧
      (G₉₀.trees 0).build.quota [1] = 0 ∧
      (G₉₀.trees 0).build.nextSlot [0, 0] = 10 ∧
      (G₉₀.trees 0).build.quota [0, 0] = 0 ∧
      (G₉₀.trees 0).build.nextSlot [0, 1] = 9 ∧
      (G₉₀.trees 0).build.quota [0, 1] = 2 ∧
      (G₉₀.trees 1).build =
        (((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0 ∧
      (G₉₀.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10]} ∧
      (G₉₀.trees 1).build.nextSlot [] = 2 ∧
      (G₉₀.trees 1).build.quota [] = 0 ∧
      (G₉₀.trees 1).build.nextSlot [0] = 3 ∧
      (G₉₀.trees 1).build.quota [0] = 0 ∧
      (G₉₀.trees 1).build.nextSlot [1] = 6 ∧
      (G₉₀.trees 1).build.quota [1] = 0 ∧
      (G₉₀.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₉₀.trees 1).build.quota [0, 0] = 0 ∧
      (G₉₀.trees 1).build.nextSlot [0, 1] = 11 ∧
      (G₉₀.trees 1).build.quota [0, 1] = 1 ∧
      (G₉₀.trees 2).build =
        (((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0 ∧
      (G₉₀.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9]} ∧
      (G₉₀.trees 2).build.nextSlot [] = 2 ∧
      (G₉₀.trees 2).build.quota [] = 0 ∧
      (G₉₀.trees 2).build.nextSlot [0] = 4 ∧
      (G₉₀.trees 2).build.quota [0] = 0 ∧
      (G₉₀.trees 2).build.nextSlot [1] = 5 ∧
      (G₉₀.trees 2).build.quota [1] = 0 ∧
      (G₉₀.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₉₀.trees 2).build.quota [0, 0] = 0 ∧
      (G₉₀.trees 2).build.nextSlot [0, 1] = 10 ∧
      (G₉₀.trees 2).build.quota [0, 1] = 3 ∧
      ∀ (t : Fin 3),
        (G₉₀.trees t).fund = fund ∧
        (G₉₀.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 29 gives the focus phase plus the first eighteen leaf rounds; the nineteenth leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁, G₈₄, G₈₇,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆, hround₂₇, hround₂₈, hround₂₉,
      hb₈₇, hent₈₇, _, hb₈₇₀, hcr₈₇₀, hnsR₈₇₀, hqR₈₇₀, hns0₈₇₀, hq0₈₇₀, hns1₈₇₀, hq1₈₇₀, hns00₈₇₀, hq00₈₇₀, hns01₈₇₀, hq01₈₇₀,
      hb₈₇₁, hcr₈₇₁, hnsR₈₇₁, hqR₈₇₁, hns0₈₇₁, hq0₈₇₁, hns1₈₇₁, hq1₈₇₁, hns00₈₇₁, hq00₈₇₁, hns01₈₇₁, hq01₈₇₁,
      hb₈₇₂, hcr₈₇₂, hnsR₈₇₂, hqR₈₇₂, hns0₈₇₂, hq0₈₇₂, hns1₈₇₂, hq1₈₇₂, hns00₈₇₂, hq00₈₇₂, hns01₈₇₂, hq01₈₇₂,
      hpost₈₇⟩ :=
    bfsLeafRound_twenty_nine hfund hTtab hσ
  have hG₈₇ : G₈₇.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₂₉
  have htreeG₈₇ : ∀ t : Fin 3,
      (G₈₇.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₈₇ t).2
  -- Step 1: tree 0 at `[0, 1, 8]` (bound 87, value 88).
  have hlab01_0 : (G₈₇.trees 0).region.labelAt [0, 1] = 1 := by
    have hat : (G₈₇.trees 0).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 0) := by
      rw [htreeG₈₇ 0]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₈₇.trees 0).build.quota [0, 1] := by
    rw [hq01₈₇₀]
    decide
  have hdes_0 : (G₈₇.trees 0).build.IsBfsDesignated [0, 1, 8] := by
    rw [hb₈₇₀]
    exact BuildState.isBfsDesignated_zero_one_eight_of_twenty_nine_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat01_0 : (G₈₇.trees 0).region.tree.atPath [0, 1, 8] =
      some (WTree.node 0 (some (3 * 29 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₈₇ 0]
    exact bfsTripleInitial_trees_atPath_zero_one_eight_t0 hfund
  have hfresh_0 : G₈₇.bound < 3 * 29 + (0 : Fin 3).val + 1 := by
    rw [hb₈₇]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_one_eight_t0
    hG₈₇ 0 hcr₈₇₀ hns01₈₇₀ hq_0 hdes_0 hat01_0 hfresh_0
  set G₈₈ := G₈₇.stepLeaf 0 [0, 1] (3 * 29 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 29 + (0 : Fin 3).val + 1)) []) hG₈₇ hfresh_0 with hG₈₈def
  have hG₈₈ : G₈₈.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₈₈ : G₈₈.bound = 88 := by
    have h := ThreeIterState.stepLeaf_bound G₈₇ 0 [0, 1] (3 * 29 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 29 + (0 : Fin 3).val + 1)) []) hG₈₇ hfresh_0
    rw [hb₈₇] at h
    exact h
  have hent₈₈ : (G₈₈.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 2), (0, 0)] := by
    rw [hG₈₈def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₈₇.trees 0).play.entries
        ((G₈₇.trees 0).region.labelAt [0, 1])
        ((G₈₇.trees 0).build.quota [0, 1] - 1) 0 0 =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 2), (0, 0)]
    rw [hent₈₇, hlab01_0, hq01₈₇₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₈₈₁ : (G₈₈.trees 1).build = (G₈₇.trees 1).build := by
    rw [hG₈₈def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₈₈₁ : (G₈₈.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9]} := by
    rw [hb₈₈₁]
    exact hcr₈₇₁
  have htreeG₈₈ : ∀ t : Fin 3,
      (G₈₈.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₈₈def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₈₇ t
  -- Tree 1 steps at `[0, 1, 10]`: quota/nextSlot at `[0, 1]` at G88.
  have hq01₈₈₁ : (G₈₈.trees 1).build.quota [0, 1] = 2 := by
    rw [hb₈₈₁]
    exact hq01₈₇₁
  have hns01₈₈₁ : (G₈₈.trees 1).build.nextSlot [0, 1] = 10 := by
    show Nat.find (exists_missing_slot (G₈₈.trees 1).build [0, 1]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₈₁]
  -- Step 2: tree 1 at `[0, 1, 10]` (bound 88, value 89).
  have hlab01_1 : (G₈₈.trees 1).region.labelAt [0, 1] = 1 := by
    have hat : (G₈₈.trees 1).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 1) := by
      rw [htreeG₈₈ 1]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₈₈.trees 1).build.quota [0, 1] := by
    rw [hq01₈₈₁]
    decide
  have hdes_1 : (G₈₈.trees 1).build.IsBfsDesignated [0, 1, 10] := by
    rw [hb₈₈₁, hb₈₇₁]
    exact BuildState.isBfsDesignated_zero_one_ten_of_twenty_nine_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat01_1 : (G₈₈.trees 1).region.tree.atPath [0, 1, 10] =
      some (WTree.node 0 (some (3 * 29 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₈₈ 1]
    exact bfsTripleInitial_trees_atPath_zero_one_ten hfund
  have hfresh_1 : G₈₈.bound < 3 * 29 + (1 : Fin 3).val + 1 := by
    rw [hb₈₈]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_one_ten_t1
    hG₈₈ 1 hcr₈₈₁ hns01₈₈₁ hq_1 hdes_1 hat01_1 hfresh_1
  set G₈₉ := G₈₈.stepLeaf 1 [0, 1] (3 * 29 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 29 + (1 : Fin 3).val + 1)) []) hG₈₈ hfresh_1 with hG₈₉def
  have hG₈₉ : G₈₉.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₈₉ : G₈₉.bound = 89 := by
    have h := ThreeIterState.stepLeaf_bound G₈₈ 1 [0, 1] (3 * 29 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 29 + (1 : Fin 3).val + 1)) []) hG₈₈ hfresh_1
    rw [hb₈₈] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₈₈₂ : (G₈₈.trees 2).build = (G₈₇.trees 2).build := by
    rw [hG₈₈def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₈₉₂ : (G₈₉.trees 2).build = (G₈₈.trees 2).build := by
    rw [hG₈₉def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₈₉₂ : (G₈₉.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8]} := by
    rw [hb₈₉₂, hb₈₈₂]
    exact hcr₈₇₂
  have htreeG₈₉ : ∀ t : Fin 3,
      (G₈₉.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₈₉def, ThreeIterState.stepLeaf_region_tree, hG₈₈def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₈₇ t
  have hq01₈₉₂ : (G₈₉.trees 2).build.quota [0, 1] = 4 := by
    rw [hb₈₉₂, hb₈₈₂]
    exact hq01₈₇₂
  have hns01₈₉₂ : (G₈₉.trees 2).build.nextSlot [0, 1] = 9 := by
    rw [hb₈₉₂, hb₈₈₂]
    exact hns01₈₇₂
  -- Step 3: tree 2 at `[0, 1, 9]` (bound 89, value 90).
  have hlab01_2 : (G₈₉.trees 2).region.labelAt [0, 1] = 1 := by
    have hat : (G₈₉.trees 2).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 2) := by
      rw [htreeG₈₉ 2]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₈₉.trees 2).build.quota [0, 1] := by
    rw [hq01₈₉₂]
    decide
  have hdes_2 : (G₈₉.trees 2).build.IsBfsDesignated [0, 1, 9] := by
    rw [hb₈₉₂, hb₈₈₂, hb₈₇₂]
    exact BuildState.isBfsDesignated_zero_one_nine_of_twenty_nine_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat01_2 : (G₈₉.trees 2).region.tree.atPath [0, 1, 9] =
      some (WTree.node 0 (some (3 * 29 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₈₉ 2]
    exact bfsTripleInitial_trees_atPath_zero_one_nine_t2 hfund
  have hfresh_2 : G₈₉.bound < 3 * 29 + (2 : Fin 3).val + 1 := by
    rw [hb₈₉]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_one_nine_t2
    hG₈₉ 2 hcr₈₉₂ hns01₈₉₂ hq_2 hdes_2 hat01_2 hfresh_2
  set G₉₀ := G₈₉.stepLeaf 2 [0, 1] (3 * 29 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 29 + (2 : Fin 3).val + 1)) []) hG₈₉ hfresh_2 with hG₉₀def
  have hG₉₀ : G₉₀.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₉₀ : G₉₀.bound = 90 := by
    have h := ThreeIterState.stepLeaf_bound G₈₉ 2 [0, 1] (3 * 29 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 29 + (2 : Fin 3).val + 1)) []) hG₈₉ hfresh_2
    rw [hb₈₉] at h
    exact h
  -- Post-round-30 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₉₀ : (G₉₀.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 2), (0, 0)] := by
    rw [hG₉₀def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₈₉def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₈₈
  have hunf₉₀ : ¬ G₉₀.Complete := by
    intro hcomp
    have hunf : (G₉₀.trees 0).play.Unfinished :=
      ⟨(1, 2), by rw [hentries₉₀]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₉₀ : ∀ t : Fin 3,
      (G₉₀.trees t).fund = fund ∧
      (G₉₀.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₉₀def, ThreeIterState.stepLeaf_fund, hG₈₉def,
        ThreeIterState.stepLeaf_fund, hG₈₈def, ThreeIterState.stepLeaf_fund]
      exact (hpost₈₇ t).1
    · rw [hG₉₀def, ThreeIterState.stepLeaf_region_tree, hG₈₉def,
        ThreeIterState.stepLeaf_region_tree, hG₈₈def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₈₇ t).2
  -- Post-round-29 build facts, tree 0 (round-29 leaf create at `[0, 1, 8]`).
  have hb₉₀₀ : (G₉₀.trees 0).build =
      (((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0 := by
    have h1 : (G₉₀.trees 0).build = (G₈₉.trees 0).build := by
      rw [hG₉₀def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₈₉.trees 0).build = (G₈₈.trees 0).build := by
      rw [hG₈₉def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₈₈.trees 0).build =
        (G₈₇.trees 0).build.create [0, 1] [0, 1, 8] 0 := by
      rw [hG₈₈def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₈₇₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₈₇₀]
  have hcr₉₀₀ : (G₉₀.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8]} := by
    rw [hb₉₀₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₉₀₀ : (G₉₀.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₉₀₀]
  have hqR₉₀₀ : (G₉₀.trees 0).build.quota [] = 0 := by
    rw [hb₉₀₀, ← hb₈₇₀]
    have h2 := BuildState.create_quota_other
      (B := (G₈₇.trees 0).build) (p := [0, 1]) (q := [0, 1, 8]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₈₇₀
  have hns0₉₀₀ : (G₉₀.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₉₀₀]
  have hq0₉₀₀ : (G₉₀.trees 0).build.quota [0] = 0 := by
    rw [hb₉₀₀, ← hb₈₇₀]
    have h2 := BuildState.create_quota_other
      (B := (G₈₇.trees 0).build) (p := [0, 1]) (q := [0, 1, 8]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₈₇₀
  have hns1₉₀₀ : (G₉₀.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₉₀₀]
  have hq1₉₀₀ : (G₉₀.trees 0).build.quota [1] = 0 := by
    rw [hb₉₀₀, ← hb₈₇₀]
    have h2 := BuildState.create_quota_other
      (B := (G₈₇.trees 0).build) (p := [0, 1]) (q := [0, 1, 8]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₈₇₀
  have hns00₉₀₀ : (G₉₀.trees 0).build.nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 0).build [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₉₀₀]
  have hq00₉₀₀ : (G₉₀.trees 0).build.quota [0, 0] = 0 := by
    rw [hb₉₀₀, ← hb₈₇₀]
    have h2 := BuildState.create_quota_other
      (B := (G₈₇.trees 0).build) (p := [0, 1]) (q := [0, 1, 8]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₈₇₀
  have hns01₉₀₀ : (G₉₀.trees 0).build.nextSlot [0, 1] = 9 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 0).build [0, 1]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₉₀₀]
  have hq01₉₀₀ : (G₉₀.trees 0).build.quota [0, 1] = 2 := by
    rw [hb₉₀₀, ← hb₈₇₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₈₇.trees 0).build) (p := [0, 1]) (q := [0, 1, 8]) (qq := 0)
      (by decide)
    rw [h1, hq01₈₇₀]
  -- Post-round-29 build facts, tree 1 (round-29 leaf create at `[0, 1, 10]`).
  have hb₉₀₁ : (G₉₀.trees 1).build =
      (((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0 := by
    have h1 : (G₉₀.trees 1).build = (G₈₉.trees 1).build := by
      rw [hG₉₀def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₈₈.trees 1).build = (G₈₇.trees 1).build := by
      rw [hG₈₈def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₈₉.trees 1).build =
        (G₈₈.trees 1).build.create [0, 1] [0, 1, 10] 0 := by
      rw [hG₈₉def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₈₈₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₈₇₁]
  have hcr₉₀₁ : (G₉₀.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10]} := by
    rw [hb₉₀₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₉₀₁ : (G₉₀.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₉₀₁]
  have hqR₉₀₁ : (G₉₀.trees 1).build.quota [] = 0 := by
    rw [hb₉₀₁, ← hb₈₇₁]
    have h2 := BuildState.create_quota_other
      (B := (G₈₇.trees 1).build) (p := [0, 1]) (q := [0, 1, 10]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₈₇₁
  have hns0₉₀₁ : (G₉₀.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₉₀₁]
  have hq0₉₀₁ : (G₉₀.trees 1).build.quota [0] = 0 := by
    rw [hb₉₀₁, ← hb₈₇₁]
    have h2 := BuildState.create_quota_other
      (B := (G₈₇.trees 1).build) (p := [0, 1]) (q := [0, 1, 10]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₈₇₁
  have hns1₉₀₁ : (G₉₀.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₉₀₁]
  have hq1₉₀₁ : (G₉₀.trees 1).build.quota [1] = 0 := by
    rw [hb₉₀₁, ← hb₈₇₁]
    have h2 := BuildState.create_quota_other
      (B := (G₈₇.trees 1).build) (p := [0, 1]) (q := [0, 1, 10]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₈₇₁
  have hns00₉₀₁ : (G₉₀.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₉₀₁]
  have hq00₉₀₁ : (G₉₀.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₉₀₁, ← hb₈₇₁]
    have h2 := BuildState.create_quota_other
      (B := (G₈₇.trees 1).build) (p := [0, 1]) (q := [0, 1, 10]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₈₇₁
  have hns01₉₀₁ : (G₉₀.trees 1).build.nextSlot [0, 1] = 11 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 1).build [0, 1]) = 11
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₉₀₁]
  have hq01₉₀₁ : (G₉₀.trees 1).build.quota [0, 1] = 1 := by
    rw [hb₉₀₁, ← hb₈₇₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₈₇.trees 1).build) (p := [0, 1]) (q := [0, 1, 10]) (qq := 0)
      (by decide)
    rw [h1, hq01₈₇₁]
  -- Post-round-29 build facts, tree 2 (round-29 leaf create at `[0, 1, 9]`).
  have hb₉₀₂ : (G₉₀.trees 2).build =
      (((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0 := by
    have h2 : (G₈₉.trees 2).build = (G₈₈.trees 2).build := by
      rw [hG₈₉def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₈₈.trees 2).build = (G₈₇.trees 2).build := by
      rw [hG₈₈def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₉₀.trees 2).build =
        (G₈₉.trees 2).build.create [0, 1] [0, 1, 9] 0 := by
      rw [hG₉₀def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₈₉₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₈₇₂]
  have hcr₉₀₂ : (G₉₀.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9]} := by
    rw [hb₉₀₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₉₀₂ : (G₉₀.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₉₀₂]
  have hqR₉₀₂ : (G₉₀.trees 2).build.quota [] = 0 := by
    rw [hb₉₀₂, ← hb₈₇₂]
    have h2 := BuildState.create_quota_other
      (B := (G₈₇.trees 2).build) (p := [0, 1]) (q := [0, 1, 9]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₈₇₂
  have hns0₉₀₂ : (G₉₀.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₉₀₂]
  have hq0₉₀₂ : (G₉₀.trees 2).build.quota [0] = 0 := by
    rw [hb₉₀₂, ← hb₈₇₂]
    have h2 := BuildState.create_quota_other
      (B := (G₈₇.trees 2).build) (p := [0, 1]) (q := [0, 1, 9]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₈₇₂
  have hns1₉₀₂ : (G₉₀.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₉₀₂]
  have hq1₉₀₂ : (G₉₀.trees 2).build.quota [1] = 0 := by
    rw [hb₉₀₂, ← hb₈₇₂]
    have h2 := BuildState.create_quota_other
      (B := (G₈₇.trees 2).build) (p := [0, 1]) (q := [0, 1, 9]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₈₇₂
  have hns00₉₀₂ : (G₉₀.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₉₀₂]
  have hq00₉₀₂ : (G₉₀.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₉₀₂, ← hb₈₇₂]
    have h2 := BuildState.create_quota_other
      (B := (G₈₇.trees 2).build) (p := [0, 1]) (q := [0, 1, 9]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₈₇₂
  have hns01₉₀₂ : (G₉₀.trees 2).build.nextSlot [0, 1] = 10 := by
    show Nat.find (exists_missing_slot (G₉₀.trees 2).build [0, 1]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₉₀₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₉₀₂]
  have hq01₉₀₂ : (G₉₀.trees 2).build.quota [0, 1] = 3 := by
    rw [hb₉₀₂, ← hb₈₇₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₈₇.trees 2).build) (p := [0, 1]) (q := [0, 1, 9]) (qq := 0)
      (by decide)
    rw [h1, hq01₈₇₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁, G₈₄, G₈₇, G₉₀,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆, hround₂₇, hround₂₈, hround₂₉,
    ⟨0, 1, 2, G₈₈, G₈₉, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₉₀, hentries₉₀, hunf₉₀,
    hb₉₀₀, hcr₉₀₀, hnsR₉₀₀, hqR₉₀₀, hns0₉₀₀, hq0₉₀₀, hns1₉₀₀, hq1₉₀₀, hns00₉₀₀, hq00₉₀₀, hns01₉₀₀, hq01₉₀₀,
    hb₉₀₁, hcr₉₀₁, hnsR₉₀₁, hqR₉₀₁, hns0₉₀₁, hq0₉₀₁, hns1₉₀₁, hq1₉₀₁, hns00₉₀₁, hq00₉₀₁, hns01₉₀₁, hq01₉₀₁,
    hb₉₀₂, hcr₉₀₂, hnsR₉₀₂, hqR₉₀₂, hns0₉₀₂, hq0₉₀₂, hns1₉₀₂, hq1₉₀₂, hns00₉₀₂, hq00₉₀₂, hns01₉₀₂, hq01₉₀₂,
    hpost₉₀⟩

end E3ThirtiethRound


end Erdos592
