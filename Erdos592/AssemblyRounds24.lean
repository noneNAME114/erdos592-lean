/-
Erdos592/AssemblyRounds24.lean — leaf round 54 steps + round
theorem (frozen after this round).
-/

import Erdos592.Assembly
import Erdos592.AssemblyApi54
import Erdos592.AssemblyBfsOrder
import Erdos592.AssemblyBfsOrderLeaf29
import Erdos592.AssemblySteps
import Erdos592.AssemblyRounds23

open Ordinal Erdos592

namespace Erdos592

section E3FiftyFourthRound

/-- The leaf step at `[1, 1, 6]` on tree `0` (round 54, `r = 53`), value `3 * 53 + 0 + 1 = 160`, parent `[1, 1]` next slot `6`. -/
theorem bfsStepLeafAt_of_e3Tree_one_one_six_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7], [1, 0, 8], [1, 0, 9], [1, 0, 10], [1, 0, 11], [1, 0, 12], [1, 0, 13], [1, 0, 14], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 1, 5]})
    (hns : (G.trees t).build.nextSlot [1, 1] = 6)
    (hquota : 0 < (G.trees t).build.quota [1, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 1, 6])
    (hat : (G.trees t).region.tree.atPath [1, 1, 6] =
      some (WTree.node 0 (some (3 * 53 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 53 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [1, 1] (3 * 53 + t.val + 1)
        (WTree.node 0 (some (3 * 53 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[1, 1], 3 * 53 + t.val + 1,
    WTree.node 0 (some (3 * 53 + t.val + 1)) [], hG, hfresh,
    ⟨[1, 1], 3 * 53 + t.val + 1,
      WTree.node 0 (some (3 * 53 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[1, 0, 6]` on tree `1` (round 54, `r = 53`), value `3 * 53 + 1 + 1 = 161`, parent `[1, 0]` next slot `6`. -/
theorem bfsStepLeafAt_of_e3Tree_one_zero_six_t1_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 2, 14], [0, 2, 15], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5]})
    (hns : (G.trees t).build.nextSlot [1, 0] = 6)
    (hquota : 0 < (G.trees t).build.quota [1, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 0, 6])
    (hat : (G.trees t).region.tree.atPath [1, 0, 6] =
      some (WTree.node 0 (some (3 * 53 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 53 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [1, 0] (3 * 53 + t.val + 1)
        (WTree.node 0 (some (3 * 53 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[1, 0], 3 * 53 + t.val + 1,
    WTree.node 0 (some (3 * 53 + t.val + 1)) [], hG, hfresh,
    ⟨[1, 0], 3 * 53 + t.val + 1,
      WTree.node 0 (some (3 * 53 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 3, 6]` on tree `2` (round 54, `r = 53`), value `3 * 53 + 2 + 1 = 162`, parent `[0, 3]` next slot `6`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_three_six_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 3, 0], [0, 3, 1], [0, 3, 2], [0, 3, 3], [0, 3, 4], [0, 3, 5]})
    (hns : (G.trees t).build.nextSlot [0, 3] = 6)
    (hquota : 0 < (G.trees t).build.quota [0, 3])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 3, 6])
    (hat : (G.trees t).region.tree.atPath [0, 3, 6] =
      some (WTree.node 0 (some (3 * 53 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 53 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 3] (3 * 53 + t.val + 1)
        (WTree.node 0 (some (3 * 53 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 3], 3 * 53 + t.val + 1,
    WTree.node 0 (some (3 * 53 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 3], 3 * 53 + t.val + 1,
      WTree.node 0 (some (3 * 53 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 4096 in
/-- Round 47: the 36th leaf round (`r = 46`). After the 35th leaf round (`bfsLeafRound_forty_six`), tree `0`
steps at `[1, 0, 1]`, tree `1` at `[0, 2, 2]`, and tree `2` at `[0, 2, 0]` (parent switch: its `[0, 1]` quota is spent), in order `0, 1, 2` (values `100, 101, 102`; bounds
`99 < 100`, `100 < 101`, `101 < 102`), ending at bound `102`. The conclusion
carries the per-tree build equations (thirty-four creates), the updated
nextSlot/quota at `[0, 0]`, `[0, 1]`, `[0, 2]` and `[1, 0]`, and the fund + region-tree
preservation block for the next round. -/
theorem bfsLeafRound_fifty_four
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ G₆₃ G₆₆ G₆₉ G₇₂ G₇₅ G₇₈ G₈₁ G₈₄ G₈₇ G₉₀ G₉₃ G₉₆ G₉₉ G₁₀₂ G₁₀₅ G₁₀₈ G₁₁₁ G₁₁₄ G₁₁₇ G₁₂₀ G₁₂₃ G₁₂₆ G₁₂₉ G₁₃₂ G₁₃₅ G₁₃₈ G₁₄₁ G₁₄₄ G₁₄₇ G₁₅₀ G₁₅₃ G₁₅₆ G₁₅₉ G₁₆₂ : ThreeIterState),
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
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₉₀.plays k), T₁.tab⟩ G₉₀ G₉₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₉₃.plays k), T₁.tab⟩ G₉₃ G₉₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₉₆.plays k), T₁.tab⟩ G₉₆ G₉₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₉₉.plays k), T₁.tab⟩ G₉₉ G₁₀₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₀₂.plays k), T₁.tab⟩ G₁₀₂ G₁₀₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₀₅.plays k), T₁.tab⟩ G₁₀₅ G₁₀₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₀₈.plays k), T₁.tab⟩ G₁₀₈ G₁₁₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₁₁.plays k), T₁.tab⟩ G₁₁₁ G₁₁₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₁₄.plays k), T₁.tab⟩ G₁₁₄ G₁₁₇ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₁₇.plays k), T₁.tab⟩ G₁₁₇ G₁₂₀ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₂₀.plays k), T₁.tab⟩ G₁₂₀ G₁₂₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₂₃.plays k), T₁.tab⟩ G₁₂₃ G₁₂₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₂₆.plays k), T₁.tab⟩ G₁₂₆ G₁₂₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₂₉.plays k), T₁.tab⟩ G₁₂₉ G₁₃₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₃₂.plays k), T₁.tab⟩ G₁₃₂ G₁₃₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₃₅.plays k), T₁.tab⟩ G₁₃₅ G₁₃₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₃₈.plays k), T₁.tab⟩ G₁₃₈ G₁₄₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₄₁.plays k), T₁.tab⟩ G₁₄₁ G₁₄₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₄₄.plays k), T₁.tab⟩ G₁₄₄ G₁₄₇ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₄₇.plays k), T₁.tab⟩ G₁₄₇ G₁₅₀ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₅₀.plays k), T₁.tab⟩ G₁₅₀ G₁₅₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₅₃.plays k), T₁.tab⟩ G₁₅₃ G₁₅₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₅₆.plays k), T₁.tab⟩ G₁₅₆ G₁₅₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₅₉.plays k), T₁.tab⟩ G₁₅₉ G₁₆₂ ∧
      G₁₆₂.bound = 162 ∧
      (G₁₆₂.trees 0).play.entries = [(1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 12), (0, 0)] ∧
      ¬ G₁₆₂.Complete ∧
      (G₁₆₂.trees 0).build =
        (((((((((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0).create [1, 0] [1, 0, 7] 0).create [1, 0] [1, 0, 8] 0).create [1, 0] [1, 0, 9] 0).create [1, 0] [1, 0, 10] 0).create [1, 0] [1, 0, 11] 0).create [1, 0] [1, 0, 12] 0).create [1, 0] [1, 0, 13] 0).create [1, 0] [1, 0, 14] 0).create [1, 1] [1, 1, 0] 0).create [1, 1] [1, 1, 1] 0).create [1, 1] [1, 1, 2] 0).create [1, 1] [1, 1, 3] 0).create [1, 1] [1, 1, 4] 0).create [1, 1] [1, 1, 5] 0).create [1, 1] [1, 1, 6] 0 ∧
      (G₁₆₂.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7], [1, 0, 8], [1, 0, 9], [1, 0, 10], [1, 0, 11], [1, 0, 12], [1, 0, 13], [1, 0, 14], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 1, 5], [1, 1, 6]} ∧
      (G₁₆₂.trees 0).build.nextSlot [] = 2 ∧
      (G₁₆₂.trees 0).build.quota [] = 0 ∧
      (G₁₆₂.trees 0).build.nextSlot [0] = 2 ∧
      (G₁₆₂.trees 0).build.quota [0] = 0 ∧
      (G₁₆₂.trees 0).build.nextSlot [1] = 7 ∧
      (G₁₆₂.trees 0).build.quota [1] = 0 ∧
      (G₁₆₂.trees 0).build.nextSlot [0, 0] = 10 ∧
      (G₁₆₂.trees 0).build.quota [0, 0] = 0 ∧
      (G₁₆₂.trees 0).build.nextSlot [0, 1] = 11 ∧
      (G₁₆₂.trees 0).build.quota [0, 1] = 0 ∧
      (G₁₆₂.trees 0).build.nextSlot [0, 2] = 0 ∧
      (G₁₆₂.trees 0).build.quota [0, 2] = 0 ∧
      (G₁₆₂.trees 0).build.nextSlot [1, 0] = 15 ∧
      (G₁₆₂.trees 0).build.quota [1, 0] = 0 ∧
      (G₁₆₂.trees 0).build.nextSlot [0, 3] = 0 ∧
      (G₁₆₂.trees 0).build.quota [0, 3] = 0 ∧
      (G₁₆₂.trees 0).build.nextSlot [1, 1] = 7 ∧
      (G₁₆₂.trees 0).build.quota [1, 1] = 12 ∧
      (G₁₆₂.trees 1).build =
        (((((((((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 2] [0, 2, 14] 0).create [0, 2] [0, 2, 15] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0 ∧
      (G₁₆₂.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 2, 14], [0, 2, 15], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6]} ∧
      (G₁₆₂.trees 1).build.nextSlot [] = 2 ∧
      (G₁₆₂.trees 1).build.quota [] = 0 ∧
      (G₁₆₂.trees 1).build.nextSlot [0] = 3 ∧
      (G₁₆₂.trees 1).build.quota [0] = 0 ∧
      (G₁₆₂.trees 1).build.nextSlot [1] = 6 ∧
      (G₁₆₂.trees 1).build.quota [1] = 0 ∧
      (G₁₆₂.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₁₆₂.trees 1).build.quota [0, 0] = 0 ∧
      (G₁₆₂.trees 1).build.nextSlot [0, 1] = 12 ∧
      (G₁₆₂.trees 1).build.quota [0, 1] = 0 ∧
      (G₁₆₂.trees 1).build.nextSlot [0, 2] = 16 ∧
      (G₁₆₂.trees 1).build.quota [0, 2] = 0 ∧
      (G₁₆₂.trees 1).build.nextSlot [1, 0] = 7 ∧
      (G₁₆₂.trees 1).build.quota [1, 0] = 10 ∧
      (G₁₆₂.trees 1).build.nextSlot [0, 3] = 0 ∧
      (G₁₆₂.trees 1).build.quota [0, 3] = 0 ∧
      (G₁₆₂.trees 1).build.nextSlot [1, 1] = 0 ∧
      (G₁₆₂.trees 1).build.quota [1, 1] = 21 ∧
      (G₁₆₂.trees 2).build =
        (((((((((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 1] [0, 1, 12] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 3] [0, 3, 0] 0).create [0, 3] [0, 3, 1] 0).create [0, 3] [0, 3, 2] 0).create [0, 3] [0, 3, 3] 0).create [0, 3] [0, 3, 4] 0).create [0, 3] [0, 3, 5] 0).create [0, 3] [0, 3, 6] 0 ∧
      (G₁₆₂.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 3, 0], [0, 3, 1], [0, 3, 2], [0, 3, 3], [0, 3, 4], [0, 3, 5], [0, 3, 6]} ∧
      (G₁₆₂.trees 2).build.nextSlot [] = 2 ∧
      (G₁₆₂.trees 2).build.quota [] = 0 ∧
      (G₁₆₂.trees 2).build.nextSlot [0] = 4 ∧
      (G₁₆₂.trees 2).build.quota [0] = 0 ∧
      (G₁₆₂.trees 2).build.nextSlot [1] = 5 ∧
      (G₁₆₂.trees 2).build.quota [1] = 0 ∧
      (G₁₆₂.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₁₆₂.trees 2).build.quota [0, 0] = 0 ∧
      (G₁₆₂.trees 2).build.nextSlot [0, 1] = 13 ∧
      (G₁₆₂.trees 2).build.quota [0, 1] = 0 ∧
      (G₁₆₂.trees 2).build.nextSlot [0, 2] = 14 ∧
      (G₁₆₂.trees 2).build.quota [0, 2] = 0 ∧
      (G₁₆₂.trees 2).build.nextSlot [1, 0] = 0 ∧
      (G₁₆₂.trees 2).build.quota [1, 0] = 22 ∧
      (G₁₆₂.trees 2).build.nextSlot [0, 3] = 7 ∧
      (G₁₆₂.trees 2).build.quota [0, 3] = 11 ∧
      (G₁₆₂.trees 2).build.nextSlot [1, 1] = 0 ∧
      (G₁₆₂.trees 2).build.quota [1, 1] = 23 ∧
      ∀ (t : Fin 3),
        (G₁₆₂.trees t).fund = fund ∧
        (G₁₆₂.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 53 gives the focus phase plus the first 42 leaf rounds; the 43th leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁, G₈₄, G₈₇, G₉₀, G₉₃, G₉₆, G₉₉, G₁₀₂, G₁₀₅, G₁₀₈, G₁₁₁, G₁₁₄, G₁₁₇, G₁₂₀, G₁₂₃, G₁₂₆, G₁₂₉, G₁₃₂, G₁₃₅, G₁₃₈, G₁₄₁, G₁₄₄, G₁₄₇, G₁₅₀, G₁₅₃, G₁₅₆, G₁₅₉,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆, hround₂₇, hround₂₈, hround₂₉, hround₃₀, hround₃₁, hround₃₂, hround₃₃, hround₃₄, hround₃₅, hround₃₆, hround₃₇, hround₃₈, hround₃₉, hround₄₀, hround₄₁, hround₄₂, hround₄₃, hround₄₄, hround₄₅, hround₄₆, hround₄₇, hround₄₈, hround₄₉, hround₅₀, hround₅₁, hround₅₂, hround₅₃,
      hb₁₅₉, hent₁₅₉, _, hb₁₅₉₀, hcr₁₅₉₀, hnsR₁₅₉₀, hqR₁₅₉₀, hns0₁₅₉₀, hq0₁₅₉₀, hns1₁₅₉₀, hq1₁₅₉₀, hns00₁₅₉₀, hq00₁₅₉₀, hns01₁₅₉₀, hq01₁₅₉₀, hns02₁₅₉₀, hq02₁₅₉₀, hns10₁₅₉₀, hq10₁₅₉₀, hns03₁₅₉₀, hq03₁₅₉₀, hns11₁₅₉₀, hq11₁₅₉₀,
      hb₁₅₉₁, hcr₁₅₉₁, hnsR₁₅₉₁, hqR₁₅₉₁, hns0₁₅₉₁, hq0₁₅₉₁, hns1₁₅₉₁, hq1₁₅₉₁, hns00₁₅₉₁, hq00₁₅₉₁, hns01₁₅₉₁, hq01₁₅₉₁, hns02₁₅₉₁, hq02₁₅₉₁, hns10₁₅₉₁, hq10₁₅₉₁, hns03₁₅₉₁, hq03₁₅₉₁, hns11₁₅₉₁, hq11₁₅₉₁,
      hb₁₅₉₂, hcr₁₅₉₂, hnsR₁₅₉₂, hqR₁₅₉₂, hns0₁₅₉₂, hq0₁₅₉₂, hns1₁₅₉₂, hq1₁₅₉₂, hns00₁₅₉₂, hq00₁₅₉₂, hns01₁₅₉₂, hq01₁₅₉₂, hns02₁₅₉₂, hq02₁₅₉₂, hns10₁₅₉₂, hq10₁₅₉₂, hns03₁₅₉₂, hq03₁₅₉₂, hns11₁₅₉₂, hq11₁₅₉₂,
      hpost₁₅₉⟩ :=
    bfsLeafRound_fifty_three hfund hTtab hσ
  have hG₁₅₉ : G₁₅₉.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₅₃
  have htreeG₁₅₉ : ∀ t : Fin 3,
      (G₁₅₉.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₁₅₉ t).2
  -- Step 1: tree 0 at `[1, 1, 6]` (bound 159, value 160).
  have hlab11_0 : (G₁₅₉.trees 0).region.labelAt [1, 1] = 1 := by
    have hat : (G₁₅₉.trees 0).region.tree.atPath [1, 1] = some (e3TripleNodeOneOne 0) := by
      rw [htreeG₁₅₉ 0]
      exact bfsTripleInitial_trees_atPath_one_one hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₁₅₉.trees 0).build.quota [1, 1] := by
    rw [hq11₁₅₉₀]
    decide
  have hdes_0 : (G₁₅₉.trees 0).build.IsBfsDesignated [1, 1, 6] := by
    rw [hb₁₅₉₀]
    exact BuildState.isBfsDesignated_one_one_six_of_fifty_three_creates_t0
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
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat11_0 : (G₁₅₉.trees 0).region.tree.atPath [1, 1, 6] =
      some (WTree.node 0 (some (3 * 53 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₁₅₉ 0]
    exact bfsTripleInitial_trees_atPath_one_one_six hfund
  have hfresh_0 : G₁₅₉.bound < 3 * 53 + (0 : Fin 3).val + 1 := by
    rw [hb₁₅₉]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_one_one_six_t0
    hG₁₅₉ 0 hcr₁₅₉₀ hns11₁₅₉₀ hq_0 hdes_0 hat11_0 hfresh_0
  set G₁₆₀ := G₁₅₉.stepLeaf 0 [1, 1] (3 * 53 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 53 + (0 : Fin 3).val + 1)) []) hG₁₅₉ hfresh_0 with hG₁₆₀def
  have hG₁₆₀ : G₁₆₀.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₁₆₀ : G₁₆₀.bound = 160 := by
    have h := ThreeIterState.stepLeaf_bound G₁₅₉ 0 [1, 1] (3 * 53 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 53 + (0 : Fin 3).val + 1)) []) hG₁₅₉ hfresh_0
    rw [hb₁₅₉] at h
    exact h
  have hent₁₆₀ : (G₁₆₀.trees 0).play.entries =
      [(1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 12), (0, 0)] := by
    rw [hG₁₆₀def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₁₅₉.trees 0).play.entries
        ((G₁₅₉.trees 0).region.labelAt [1, 1])
        ((G₁₅₉.trees 0).build.quota [1, 1] - 1) 0 0 =
      [(1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 12), (0, 0)]
    rw [hent₁₅₉, hlab11_0, hq11₁₅₉₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₁₆₀₁ : (G₁₆₀.trees 1).build = (G₁₅₉.trees 1).build := by
    rw [hG₁₆₀def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₁₆₀₁ : (G₁₆₀.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 2, 14], [0, 2, 15], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5]} := by
    rw [hb₁₆₀₁]
    exact hcr₁₅₉₁
  have htreeG₁₆₀ : ∀ t : Fin 3,
      (G₁₆₀.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₁₆₀def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₁₅₉ t
  -- Tree 1 steps at `[1, 0, 6]`: quota/nextSlot at `[1, 0]`.
  have hq10₁₆₀₁ : (G₁₆₀.trees 1).build.quota [1, 0] = 11 := by
    rw [hb₁₆₀₁]
    exact hq10₁₅₉₁
  have hns10₁₆₀₁ : (G₁₆₀.trees 1).build.nextSlot [1, 0] = 6 := by
    rw [hb₁₆₀₁]
    exact hns10₁₅₉₁
  -- Step 2: tree 1 at `[1, 0, 6]` (bound 160, value 161).
  have hlab10_1 : (G₁₆₀.trees 1).region.labelAt [1, 0] = 1 := by
    have hat : (G₁₆₀.trees 1).region.tree.atPath [1, 0] = some (e3TripleNodeOneZero 1) := by
      rw [htreeG₁₆₀ 1]
      exact bfsTripleInitial_trees_atPath_one_zero hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₁₆₀.trees 1).build.quota [1, 0] := by
    rw [hq10₁₆₀₁]
    decide
  have hdes_1 : (G₁₆₀.trees 1).build.IsBfsDesignated [1, 0, 6] := by
    rw [hb₁₆₀₁, hb₁₅₉₁]
    exact BuildState.isBfsDesignated_one_zero_six_of_fifty_three_creates_t1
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
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat10_1 : (G₁₆₀.trees 1).region.tree.atPath [1, 0, 6] =
      some (WTree.node 0 (some (3 * 53 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₁₆₀ 1]
    exact bfsTripleInitial_trees_atPath_one_zero_six_t1 hfund
  have hfresh_1 : G₁₆₀.bound < 3 * 53 + (1 : Fin 3).val + 1 := by
    rw [hb₁₆₀]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_one_zero_six_t1_t1
    hG₁₆₀ 1 hcr₁₆₀₁ hns10₁₆₀₁ hq_1 hdes_1 hat10_1 hfresh_1
  set G₁₆₁ := G₁₆₀.stepLeaf 1 [1, 0] (3 * 53 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 53 + (1 : Fin 3).val + 1)) []) hG₁₆₀ hfresh_1 with hG₁₆₁def
  have hG₁₆₁ : G₁₆₁.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₁₆₁ : G₁₆₁.bound = 161 := by
    have h := ThreeIterState.stepLeaf_bound G₁₆₀ 1 [1, 0] (3 * 53 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 53 + (1 : Fin 3).val + 1)) []) hG₁₆₀ hfresh_1
    rw [hb₁₆₀] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₁₆₀₂ : (G₁₆₀.trees 2).build = (G₁₅₉.trees 2).build := by
    rw [hG₁₆₀def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₁₆₁₂ : (G₁₆₁.trees 2).build = (G₁₆₀.trees 2).build := by
    rw [hG₁₆₁def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₁₆₁₂ : (G₁₆₁.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 3, 0], [0, 3, 1], [0, 3, 2], [0, 3, 3], [0, 3, 4], [0, 3, 5]} := by
    rw [hb₁₆₁₂, hb₁₆₀₂]
    exact hcr₁₅₉₂
  have htreeG₁₆₁ : ∀ t : Fin 3,
      (G₁₆₁.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₁₆₁def, ThreeIterState.stepLeaf_region_tree, hG₁₆₀def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₁₅₉ t
  have hq03₁₆₁₂ : (G₁₆₁.trees 2).build.quota [0, 3] = 12 := by
    rw [hb₁₆₁₂, hb₁₆₀₂]
    exact hq03₁₅₉₂
  have hns03₁₆₁₂ : (G₁₆₁.trees 2).build.nextSlot [0, 3] = 6 := by
    rw [hb₁₆₁₂, hb₁₆₀₂]
    exact hns03₁₅₉₂
  -- Step 3: tree 2 at `[0, 3, 6]` (bound 161, value 162).
  have hlab03_2 : (G₁₆₁.trees 2).region.labelAt [0, 3] = 1 := by
    have hat : (G₁₆₁.trees 2).region.tree.atPath [0, 3] = some (e3TripleNodeZeroThree 2 (by decide)) := by
      rw [htreeG₁₆₁ 2]
      exact bfsTripleInitial_trees_atPath_zero_three hfund 2 (by decide)
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₁₆₁.trees 2).build.quota [0, 3] := by
    rw [hq03₁₆₁₂]
    decide
  have hdes_2 : (G₁₆₁.trees 2).build.IsBfsDesignated [0, 3, 6] := by
    rw [hb₁₆₁₂, hb₁₆₀₂, hb₁₅₉₂]
    exact BuildState.isBfsDesignated_zero_three_six_of_fifty_three_creates_t2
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
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat03_2 : (G₁₆₁.trees 2).region.tree.atPath [0, 3, 6] =
      some (WTree.node 0 (some (3 * 53 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₁₆₁ 2]
    exact bfsTripleInitial_trees_atPath_zero_three_six hfund
  have hfresh_2 : G₁₆₁.bound < 3 * 53 + (2 : Fin 3).val + 1 := by
    rw [hb₁₆₁]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_three_six_t2
    hG₁₆₁ 2 hcr₁₆₁₂ hns03₁₆₁₂ hq_2 hdes_2 hat03_2 hfresh_2
  set G₁₆₂ := G₁₆₁.stepLeaf 2 [0, 3] (3 * 53 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 53 + (2 : Fin 3).val + 1)) []) hG₁₆₁ hfresh_2 with hG₁₆₂def
  have hG₁₆₂ : G₁₆₂.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₁₆₂ : G₁₆₂.bound = 162 := by
    have h := ThreeIterState.stepLeaf_bound G₁₆₁ 2 [0, 3] (3 * 53 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 53 + (2 : Fin 3).val + 1)) []) hG₁₆₁ hfresh_2
    rw [hb₁₆₁] at h
    exact h
  -- Post-round-54 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₁₆₂ : (G₁₆₂.trees 0).play.entries =
      [(1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 12), (0, 0)] := by
    rw [hG₁₆₂def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₁₆₁def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₁₆₀
  have hunf₁₆₂ : ¬ G₁₆₂.Complete := by
    intro hcomp
    have hunf : (G₁₆₂.trees 0).play.Unfinished :=
      ⟨(1, 20), by rw [hentries₁₆₂]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₁₆₂ : ∀ t : Fin 3,
      (G₁₆₂.trees t).fund = fund ∧
      (G₁₆₂.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₁₆₂def, ThreeIterState.stepLeaf_fund, hG₁₆₁def,
        ThreeIterState.stepLeaf_fund, hG₁₆₀def, ThreeIterState.stepLeaf_fund]
      exact (hpost₁₅₉ t).1
    · rw [hG₁₆₂def, ThreeIterState.stepLeaf_region_tree, hG₁₆₁def,
        ThreeIterState.stepLeaf_region_tree, hG₁₆₀def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₁₅₉ t).2
  -- Post-round-54 build facts, tree 0 (round-54 leaf create at `[1, 1, 6]`).
  have hb₁₆₂₀ : (G₁₆₂.trees 0).build =
      (((((((((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0).create [1, 0] [1, 0, 7] 0).create [1, 0] [1, 0, 8] 0).create [1, 0] [1, 0, 9] 0).create [1, 0] [1, 0, 10] 0).create [1, 0] [1, 0, 11] 0).create [1, 0] [1, 0, 12] 0).create [1, 0] [1, 0, 13] 0).create [1, 0] [1, 0, 14] 0).create [1, 1] [1, 1, 0] 0).create [1, 1] [1, 1, 1] 0).create [1, 1] [1, 1, 2] 0).create [1, 1] [1, 1, 3] 0).create [1, 1] [1, 1, 4] 0).create [1, 1] [1, 1, 5] 0).create [1, 1] [1, 1, 6] 0 := by
    have h1 : (G₁₆₂.trees 0).build = (G₁₆₁.trees 0).build := by
      rw [hG₁₆₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₁₆₁.trees 0).build = (G₁₆₀.trees 0).build := by
      rw [hG₁₆₁def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₁₆₀.trees 0).build =
        (G₁₅₉.trees 0).build.create [1, 1] [1, 1, 6] 0 := by
      rw [hG₁₆₀def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns11₁₅₉₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₁₅₉₀]
  have hcr₁₆₂₀ : (G₁₆₂.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7], [1, 0, 8], [1, 0, 9], [1, 0, 10], [1, 0, 11], [1, 0, 12], [1, 0, 13], [1, 0, 14], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 1, 5], [1, 1, 6]} := by
    rw [hb₁₆₂₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))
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
  have hnsR₁₆₂₀ : (G₁₆₂.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₆₂₀]
  have hqR₁₆₂₀ : (G₁₆₂.trees 0).build.quota [] = 0 := by
    rw [hb₁₆₂₀, ← hb₁₅₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 0).build) (p := [1, 1]) (q := [1, 1, 6]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₁₅₉₀
  have hns0₁₆₂₀ : (G₁₆₂.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₆₂₀]
  have hq0₁₆₂₀ : (G₁₆₂.trees 0).build.quota [0] = 0 := by
    rw [hb₁₆₂₀, ← hb₁₅₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 0).build) (p := [1, 1]) (q := [1, 1, 6]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₁₅₉₀
  have hns1₁₆₂₀ : (G₁₆₂.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₀]
  have hq1₁₆₂₀ : (G₁₆₂.trees 0).build.quota [1] = 0 := by
    rw [hb₁₆₂₀, ← hb₁₅₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 0).build) (p := [1, 1]) (q := [1, 1, 6]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₁₅₉₀
  have hns00₁₆₂₀ : (G₁₆₂.trees 0).build.nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 0).build [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₀]
  have hq00₁₆₂₀ : (G₁₆₂.trees 0).build.quota [0, 0] = 0 := by
    rw [hb₁₆₂₀, ← hb₁₅₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 0).build) (p := [1, 1]) (q := [1, 1, 6]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₁₅₉₀
  have hns01₁₆₂₀ : (G₁₆₂.trees 0).build.nextSlot [0, 1] = 11 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 0).build [0, 1]) = 11
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₀]
  have hq01₁₆₂₀ : (G₁₆₂.trees 0).build.quota [0, 1] = 0 := by
    rw [hb₁₆₂₀, ← hb₁₅₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 0).build) (p := [1, 1]) (q := [1, 1, 6]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₁₅₉₀
  have hns02₁₆₂₀ : (G₁₆₂.trees 0).build.nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 0).build [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₀]
      decide
    · intro m hm
      omega
  have hq02₁₆₂₀ : (G₁₆₂.trees 0).build.quota [0, 2] = 0 := by
    rw [hb₁₆₂₀, ← hb₁₅₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 0).build) (p := [1, 1]) (q := [1, 1, 6]) (x := [0, 2]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq02₁₅₉₀
  have hns10₁₆₂₀ : (G₁₆₂.trees 0).build.nextSlot [1, 0] = 15 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 0).build [1, 0]) = 15
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₀]
  have hq10₁₆₂₀ : (G₁₆₂.trees 0).build.quota [1, 0] = 0 := by
    rw [hb₁₆₂₀, ← hb₁₅₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 0).build) (p := [1, 1]) (q := [1, 1, 6]) (x := [1, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq10₁₅₉₀
  have hns03₁₆₂₀ : (G₁₆₂.trees 0).build.nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 0).build [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₀]
      decide
    · intro m hm
      omega
  have hq03₁₆₂₀ : (G₁₆₂.trees 0).build.quota [0, 3] = 0 := by
    rw [hb₁₆₂₀, ← hb₁₅₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 0).build) (p := [1, 1]) (q := [1, 1, 6]) (x := [0, 3]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq03₁₅₉₀
  have hns11₁₆₂₀ : (G₁₆₂.trees 0).build.nextSlot [1, 1] = 7 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 0).build [1, 1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₀]
  have hq11₁₆₂₀ : (G₁₆₂.trees 0).build.quota [1, 1] = 12 := by
    rw [hb₁₆₂₀, ← hb₁₅₉₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₁₅₉.trees 0).build) (p := [1, 1]) (q := [1, 1, 6]) (qq := 0)
      (by decide)
    rw [h1, hq11₁₅₉₀]
  -- Post-round-54 build facts, tree 1 (round-54 leaf create at `[1, 0, 6]`).
  have hb₁₆₂₁ : (G₁₆₂.trees 1).build =
      (((((((((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 2] [0, 2, 14] 0).create [0, 2] [0, 2, 15] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0 := by
    have h1 : (G₁₆₂.trees 1).build = (G₁₆₁.trees 1).build := by
      rw [hG₁₆₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₁₆₀.trees 1).build = (G₁₅₉.trees 1).build := by
      rw [hG₁₆₀def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₁₆₁.trees 1).build =
        (G₁₆₀.trees 1).build.create [1, 0] [1, 0, 6] 0 := by
      rw [hG₁₆₁def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns10₁₆₀₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₁₅₉₁]
  have hcr₁₆₂₁ : (G₁₆₂.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 2, 14], [0, 2, 15], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6]} := by
    rw [hb₁₆₂₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))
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
  have hnsR₁₆₂₁ : (G₁₆₂.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₆₂₁]
  have hqR₁₆₂₁ : (G₁₆₂.trees 1).build.quota [] = 0 := by
    rw [hb₁₆₂₁, ← hb₁₅₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 1).build) (p := [1, 0]) (q := [1, 0, 6]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₁₅₉₁
  have hns0₁₆₂₁ : (G₁₆₂.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₁₆₂₁]
  have hq0₁₆₂₁ : (G₁₆₂.trees 1).build.quota [0] = 0 := by
    rw [hb₁₆₂₁, ← hb₁₅₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 1).build) (p := [1, 0]) (q := [1, 0, 6]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₁₅₉₁
  have hns1₁₆₂₁ : (G₁₆₂.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₁]
  have hq1₁₆₂₁ : (G₁₆₂.trees 1).build.quota [1] = 0 := by
    rw [hb₁₆₂₁, ← hb₁₅₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 1).build) (p := [1, 0]) (q := [1, 0, 6]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₁₅₉₁
  have hns00₁₆₂₁ : (G₁₆₂.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₁]
  have hq00₁₆₂₁ : (G₁₆₂.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₁₆₂₁, ← hb₁₅₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 1).build) (p := [1, 0]) (q := [1, 0, 6]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₁₅₉₁
  have hns01₁₆₂₁ : (G₁₆₂.trees 1).build.nextSlot [0, 1] = 12 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 1).build [0, 1]) = 12
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₁]
  have hq01₁₆₂₁ : (G₁₆₂.trees 1).build.quota [0, 1] = 0 := by
    rw [hb₁₆₂₁, ← hb₁₅₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 1).build) (p := [1, 0]) (q := [1, 0, 6]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₁₅₉₁
  have hns02₁₆₂₁ : (G₁₆₂.trees 1).build.nextSlot [0, 2] = 16 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 1).build [0, 2]) = 16
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₁]
  have hq02₁₆₂₁ : (G₁₆₂.trees 1).build.quota [0, 2] = 0 := by
    rw [hb₁₆₂₁, ← hb₁₅₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 1).build) (p := [1, 0]) (q := [1, 0, 6]) (x := [0, 2]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq02₁₅₉₁
  have hns10₁₆₂₁ : (G₁₆₂.trees 1).build.nextSlot [1, 0] = 7 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 1).build [1, 0]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₁]
  have hq10₁₆₂₁ : (G₁₆₂.trees 1).build.quota [1, 0] = 10 := by
    rw [hb₁₆₂₁, ← hb₁₅₉₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₁₅₉.trees 1).build) (p := [1, 0]) (q := [1, 0, 6]) (qq := 0)
      (by decide)
    rw [h1, hq10₁₅₉₁]
  have hns03₁₆₂₁ : (G₁₆₂.trees 1).build.nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 1).build [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₁]
      decide
    · intro m hm
      omega
  have hq03₁₆₂₁ : (G₁₆₂.trees 1).build.quota [0, 3] = 0 := by
    rw [hb₁₆₂₁, ← hb₁₅₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 1).build) (p := [1, 0]) (q := [1, 0, 6]) (x := [0, 3]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq03₁₅₉₁
  have hns11₁₆₂₁ : (G₁₆₂.trees 1).build.nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 1).build [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₁]
      decide
    · intro m hm
      omega
  have hq11₁₆₂₁ : (G₁₆₂.trees 1).build.quota [1, 1] = 21 := by
    rw [hb₁₆₂₁, ← hb₁₅₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 1).build) (p := [1, 0]) (q := [1, 0, 6]) (x := [1, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq11₁₅₉₁
  -- Post-round-54 build facts, tree 2 (round-54 leaf create at `[0, 3, 6]`).
  have hb₁₆₂₂ : (G₁₆₂.trees 2).build =
      (((((((((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 1] [0, 1, 12] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 3] [0, 3, 0] 0).create [0, 3] [0, 3, 1] 0).create [0, 3] [0, 3, 2] 0).create [0, 3] [0, 3, 3] 0).create [0, 3] [0, 3, 4] 0).create [0, 3] [0, 3, 5] 0).create [0, 3] [0, 3, 6] 0 := by
    have h2 : (G₁₆₁.trees 2).build = (G₁₆₀.trees 2).build := by
      rw [hG₁₆₁def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₁₆₀.trees 2).build = (G₁₅₉.trees 2).build := by
      rw [hG₁₆₀def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₁₆₂.trees 2).build =
        (G₁₆₁.trees 2).build.create [0, 3] [0, 3, 6] 0 := by
      rw [hG₁₆₂def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns03₁₆₁₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₁₅₉₂]
  have hcr₁₆₂₂ : (G₁₆₂.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 3, 0], [0, 3, 1], [0, 3, 2], [0, 3, 3], [0, 3, 4], [0, 3, 5], [0, 3, 6]} := by
    rw [hb₁₆₂₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))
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
  have hnsR₁₆₂₂ : (G₁₆₂.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₆₂₂]
  have hqR₁₆₂₂ : (G₁₆₂.trees 2).build.quota [] = 0 := by
    rw [hb₁₆₂₂, ← hb₁₅₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 2).build) (p := [0, 3]) (q := [0, 3, 6]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₁₅₉₂
  have hns0₁₆₂₂ : (G₁₆₂.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₂]
  have hq0₁₆₂₂ : (G₁₆₂.trees 2).build.quota [0] = 0 := by
    rw [hb₁₆₂₂, ← hb₁₅₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 2).build) (p := [0, 3]) (q := [0, 3, 6]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₁₅₉₂
  have hns1₁₆₂₂ : (G₁₆₂.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₂]
  have hq1₁₆₂₂ : (G₁₆₂.trees 2).build.quota [1] = 0 := by
    rw [hb₁₆₂₂, ← hb₁₅₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 2).build) (p := [0, 3]) (q := [0, 3, 6]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₁₅₉₂
  have hns00₁₆₂₂ : (G₁₆₂.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₂]
  have hq00₁₆₂₂ : (G₁₆₂.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₁₆₂₂, ← hb₁₅₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 2).build) (p := [0, 3]) (q := [0, 3, 6]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₁₅₉₂
  have hns01₁₆₂₂ : (G₁₆₂.trees 2).build.nextSlot [0, 1] = 13 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 2).build [0, 1]) = 13
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₂]
  have hq01₁₆₂₂ : (G₁₆₂.trees 2).build.quota [0, 1] = 0 := by
    rw [hb₁₆₂₂, ← hb₁₅₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 2).build) (p := [0, 3]) (q := [0, 3, 6]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₁₅₉₂
  have hns02₁₆₂₂ : (G₁₆₂.trees 2).build.nextSlot [0, 2] = 14 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 2).build [0, 2]) = 14
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₂]
  have hq02₁₆₂₂ : (G₁₆₂.trees 2).build.quota [0, 2] = 0 := by
    rw [hb₁₆₂₂, ← hb₁₅₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 2).build) (p := [0, 3]) (q := [0, 3, 6]) (x := [0, 2]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq02₁₅₉₂
  have hns10₁₆₂₂ : (G₁₆₂.trees 2).build.nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 2).build [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₂]
      decide
    · intro m hm
      omega
  have hq10₁₆₂₂ : (G₁₆₂.trees 2).build.quota [1, 0] = 22 := by
    rw [hb₁₆₂₂, ← hb₁₅₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 2).build) (p := [0, 3]) (q := [0, 3, 6]) (x := [1, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq10₁₅₉₂
  have hns03₁₆₂₂ : (G₁₆₂.trees 2).build.nextSlot [0, 3] = 7 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 2).build [0, 3]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₂₂]
  have hq03₁₆₂₂ : (G₁₆₂.trees 2).build.quota [0, 3] = 11 := by
    rw [hb₁₆₂₂, ← hb₁₅₉₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₁₅₉.trees 2).build) (p := [0, 3]) (q := [0, 3, 6]) (qq := 0)
      (by decide)
    rw [h1, hq03₁₅₉₂]
  have hns11₁₆₂₂ : (G₁₆₂.trees 2).build.nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot (G₁₆₂.trees 2).build [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₂₂]
      decide
    · intro m hm
      omega
  have hq11₁₆₂₂ : (G₁₆₂.trees 2).build.quota [1, 1] = 23 := by
    rw [hb₁₆₂₂, ← hb₁₅₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₅₉.trees 2).build) (p := [0, 3]) (q := [0, 3, 6]) (x := [1, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq11₁₅₉₂
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁, G₈₄, G₈₇, G₉₀, G₉₃, G₉₆, G₉₉, G₁₀₂, G₁₀₅, G₁₀₈, G₁₁₁, G₁₁₄, G₁₁₇, G₁₂₀, G₁₂₃, G₁₂₆, G₁₂₉, G₁₃₂, G₁₃₅, G₁₃₈, G₁₄₁, G₁₄₄, G₁₄₇, G₁₅₀, G₁₅₃, G₁₅₆, G₁₅₉, G₁₆₂,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆, hround₂₇, hround₂₈, hround₂₉, hround₃₀, hround₃₁, hround₃₂, hround₃₃, hround₃₄, hround₃₅, hround₃₆, hround₃₇, hround₃₈, hround₃₉, hround₄₀, hround₄₁, hround₄₂, hround₄₃, hround₄₄, hround₄₅, hround₄₆, hround₄₇, hround₄₈, hround₄₉, hround₅₀, hround₅₁, hround₅₂, hround₅₃,
    ⟨0, 1, 2, G₁₆₀, G₁₆₁, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₁₆₂, hentries₁₆₂, hunf₁₆₂,
    hb₁₆₂₀, hcr₁₆₂₀, hnsR₁₆₂₀, hqR₁₆₂₀, hns0₁₆₂₀, hq0₁₆₂₀, hns1₁₆₂₀, hq1₁₆₂₀, hns00₁₆₂₀, hq00₁₆₂₀, hns01₁₆₂₀, hq01₁₆₂₀, hns02₁₆₂₀, hq02₁₆₂₀, hns10₁₆₂₀, hq10₁₆₂₀, hns03₁₆₂₀, hq03₁₆₂₀, hns11₁₆₂₀, hq11₁₆₂₀,
    hb₁₆₂₁, hcr₁₆₂₁, hnsR₁₆₂₁, hqR₁₆₂₁, hns0₁₆₂₁, hq0₁₆₂₁, hns1₁₆₂₁, hq1₁₆₂₁, hns00₁₆₂₁, hq00₁₆₂₁, hns01₁₆₂₁, hq01₁₆₂₁, hns02₁₆₂₁, hq02₁₆₂₁, hns10₁₆₂₁, hq10₁₆₂₁, hns03₁₆₂₁, hq03₁₆₂₁, hns11₁₆₂₁, hq11₁₆₂₁,
    hb₁₆₂₂, hcr₁₆₂₂, hnsR₁₆₂₂, hqR₁₆₂₂, hns0₁₆₂₂, hq0₁₆₂₂, hns1₁₆₂₂, hq1₁₆₂₂, hns00₁₆₂₂, hq00₁₆₂₂, hns01₁₆₂₂, hq01₁₆₂₂, hns02₁₆₂₂, hq02₁₆₂₂, hns10₁₆₂₂, hq10₁₆₂₂, hns03₁₆₂₂, hq03₁₆₂₂, hns11₁₆₂₂, hq11₁₆₂₂,
    hpost₁₆₂⟩

end E3FiftyFourthRound

end Erdos592
