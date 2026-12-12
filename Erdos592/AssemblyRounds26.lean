/-
Erdos592/AssemblyRounds26.lean — leaf round 56 steps + round
theorem (frozen after this round).
-/

import Erdos592.Assembly
import Erdos592.AssemblyApi56
import Erdos592.AssemblyBfsOrder
import Erdos592.AssemblyBfsOrderLeaf31
import Erdos592.AssemblySteps
import Erdos592.AssemblyRounds25

open Ordinal Erdos592

namespace Erdos592

section E3FiftySixthRound

/-- The leaf step at `[1, 1, 8]` on tree `0` (round 56, `r = 55`), value `3 * 55 + 0 + 1 = 166`, parent `[1, 1]` next slot `8`. -/
theorem bfsStepLeafAt_of_e3Tree_one_one_eight_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7], [1, 0, 8], [1, 0, 9], [1, 0, 10], [1, 0, 11], [1, 0, 12], [1, 0, 13], [1, 0, 14], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 1, 5], [1, 1, 6], [1, 1, 7]})
    (hns : (G.trees t).build.nextSlot [1, 1] = 8)
    (hquota : 0 < (G.trees t).build.quota [1, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 1, 8])
    (hat : (G.trees t).region.tree.atPath [1, 1, 8] =
      some (WTree.node 0 (some (3 * 55 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 55 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [1, 1] (3 * 55 + t.val + 1)
        (WTree.node 0 (some (3 * 55 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[1, 1], 3 * 55 + t.val + 1,
    WTree.node 0 (some (3 * 55 + t.val + 1)) [], hG, hfresh,
    ⟨[1, 1], 3 * 55 + t.val + 1,
      WTree.node 0 (some (3 * 55 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[1, 0, 8]` on tree `1` (round 56, `r = 55`), value `3 * 55 + 1 + 1 = 167`, parent `[1, 0]` next slot `8`. -/
theorem bfsStepLeafAt_of_e3Tree_one_zero_eight_t1_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 2, 14], [0, 2, 15], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7]})
    (hns : (G.trees t).build.nextSlot [1, 0] = 8)
    (hquota : 0 < (G.trees t).build.quota [1, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 0, 8])
    (hat : (G.trees t).region.tree.atPath [1, 0, 8] =
      some (WTree.node 0 (some (3 * 55 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 55 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [1, 0] (3 * 55 + t.val + 1)
        (WTree.node 0 (some (3 * 55 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[1, 0], 3 * 55 + t.val + 1,
    WTree.node 0 (some (3 * 55 + t.val + 1)) [], hG, hfresh,
    ⟨[1, 0], 3 * 55 + t.val + 1,
      WTree.node 0 (some (3 * 55 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 3, 8]` on tree `2` (round 56, `r = 55`), value `3 * 55 + 2 + 1 = 168`, parent `[0, 3]` next slot `8`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_three_eight_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 3, 0], [0, 3, 1], [0, 3, 2], [0, 3, 3], [0, 3, 4], [0, 3, 5], [0, 3, 6], [0, 3, 7]})
    (hns : (G.trees t).build.nextSlot [0, 3] = 8)
    (hquota : 0 < (G.trees t).build.quota [0, 3])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 3, 8])
    (hat : (G.trees t).region.tree.atPath [0, 3, 8] =
      some (WTree.node 0 (some (3 * 55 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 55 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 3] (3 * 55 + t.val + 1)
        (WTree.node 0 (some (3 * 55 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 3], 3 * 55 + t.val + 1,
    WTree.node 0 (some (3 * 55 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 3], 3 * 55 + t.val + 1,
      WTree.node 0 (some (3 * 55 + t.val + 1)) [],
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
theorem bfsLeafRound_fifty_six
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ G₆₃ G₆₆ G₆₉ G₇₂ G₇₅ G₇₈ G₈₁ G₈₄ G₈₇ G₉₀ G₉₃ G₉₆ G₉₉ G₁₀₂ G₁₀₅ G₁₀₈ G₁₁₁ G₁₁₄ G₁₁₇ G₁₂₀ G₁₂₃ G₁₂₆ G₁₂₉ G₁₃₂ G₁₃₅ G₁₃₈ G₁₄₁ G₁₄₄ G₁₄₇ G₁₅₀ G₁₅₃ G₁₅₆ G₁₅₉ G₁₆₂ G₁₆₅ G₁₆₈ : ThreeIterState),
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
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₆₂.plays k), T₁.tab⟩ G₁₆₂ G₁₆₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₁₆₅.plays k), T₁.tab⟩ G₁₆₅ G₁₆₈ ∧
      G₁₆₈.bound = 168 ∧
      (G₁₆₈.trees 0).play.entries = [(1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 10), (0, 0)] ∧
      ¬ G₁₆₈.Complete ∧
      (G₁₆₈.trees 0).build =
        (((((((((((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0).create [1, 0] [1, 0, 7] 0).create [1, 0] [1, 0, 8] 0).create [1, 0] [1, 0, 9] 0).create [1, 0] [1, 0, 10] 0).create [1, 0] [1, 0, 11] 0).create [1, 0] [1, 0, 12] 0).create [1, 0] [1, 0, 13] 0).create [1, 0] [1, 0, 14] 0).create [1, 1] [1, 1, 0] 0).create [1, 1] [1, 1, 1] 0).create [1, 1] [1, 1, 2] 0).create [1, 1] [1, 1, 3] 0).create [1, 1] [1, 1, 4] 0).create [1, 1] [1, 1, 5] 0).create [1, 1] [1, 1, 6] 0).create [1, 1] [1, 1, 7] 0).create [1, 1] [1, 1, 8] 0 ∧
      (G₁₆₈.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7], [1, 0, 8], [1, 0, 9], [1, 0, 10], [1, 0, 11], [1, 0, 12], [1, 0, 13], [1, 0, 14], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 1, 5], [1, 1, 6], [1, 1, 7], [1, 1, 8]} ∧
      (G₁₆₈.trees 0).build.nextSlot [] = 2 ∧
      (G₁₆₈.trees 0).build.quota [] = 0 ∧
      (G₁₆₈.trees 0).build.nextSlot [0] = 2 ∧
      (G₁₆₈.trees 0).build.quota [0] = 0 ∧
      (G₁₆₈.trees 0).build.nextSlot [1] = 7 ∧
      (G₁₆₈.trees 0).build.quota [1] = 0 ∧
      (G₁₆₈.trees 0).build.nextSlot [0, 0] = 10 ∧
      (G₁₆₈.trees 0).build.quota [0, 0] = 0 ∧
      (G₁₆₈.trees 0).build.nextSlot [0, 1] = 11 ∧
      (G₁₆₈.trees 0).build.quota [0, 1] = 0 ∧
      (G₁₆₈.trees 0).build.nextSlot [0, 2] = 0 ∧
      (G₁₆₈.trees 0).build.quota [0, 2] = 0 ∧
      (G₁₆₈.trees 0).build.nextSlot [1, 0] = 15 ∧
      (G₁₆₈.trees 0).build.quota [1, 0] = 0 ∧
      (G₁₆₈.trees 0).build.nextSlot [0, 3] = 0 ∧
      (G₁₆₈.trees 0).build.quota [0, 3] = 0 ∧
      (G₁₆₈.trees 0).build.nextSlot [1, 1] = 9 ∧
      (G₁₆₈.trees 0).build.quota [1, 1] = 10 ∧
      (G₁₆₈.trees 1).build =
        (((((((((((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 2] [0, 2, 14] 0).create [0, 2] [0, 2, 15] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0).create [1, 0] [1, 0, 7] 0).create [1, 0] [1, 0, 8] 0 ∧
      (G₁₆₈.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 2, 14], [0, 2, 15], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7], [1, 0, 8]} ∧
      (G₁₆₈.trees 1).build.nextSlot [] = 2 ∧
      (G₁₆₈.trees 1).build.quota [] = 0 ∧
      (G₁₆₈.trees 1).build.nextSlot [0] = 3 ∧
      (G₁₆₈.trees 1).build.quota [0] = 0 ∧
      (G₁₆₈.trees 1).build.nextSlot [1] = 6 ∧
      (G₁₆₈.trees 1).build.quota [1] = 0 ∧
      (G₁₆₈.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₁₆₈.trees 1).build.quota [0, 0] = 0 ∧
      (G₁₆₈.trees 1).build.nextSlot [0, 1] = 12 ∧
      (G₁₆₈.trees 1).build.quota [0, 1] = 0 ∧
      (G₁₆₈.trees 1).build.nextSlot [0, 2] = 16 ∧
      (G₁₆₈.trees 1).build.quota [0, 2] = 0 ∧
      (G₁₆₈.trees 1).build.nextSlot [1, 0] = 9 ∧
      (G₁₆₈.trees 1).build.quota [1, 0] = 8 ∧
      (G₁₆₈.trees 1).build.nextSlot [0, 3] = 0 ∧
      (G₁₆₈.trees 1).build.quota [0, 3] = 0 ∧
      (G₁₆₈.trees 1).build.nextSlot [1, 1] = 0 ∧
      (G₁₆₈.trees 1).build.quota [1, 1] = 21 ∧
      (G₁₆₈.trees 2).build =
        (((((((((((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 1] [0, 1, 12] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 3] [0, 3, 0] 0).create [0, 3] [0, 3, 1] 0).create [0, 3] [0, 3, 2] 0).create [0, 3] [0, 3, 3] 0).create [0, 3] [0, 3, 4] 0).create [0, 3] [0, 3, 5] 0).create [0, 3] [0, 3, 6] 0).create [0, 3] [0, 3, 7] 0).create [0, 3] [0, 3, 8] 0 ∧
      (G₁₆₈.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 3, 0], [0, 3, 1], [0, 3, 2], [0, 3, 3], [0, 3, 4], [0, 3, 5], [0, 3, 6], [0, 3, 7], [0, 3, 8]} ∧
      (G₁₆₈.trees 2).build.nextSlot [] = 2 ∧
      (G₁₆₈.trees 2).build.quota [] = 0 ∧
      (G₁₆₈.trees 2).build.nextSlot [0] = 4 ∧
      (G₁₆₈.trees 2).build.quota [0] = 0 ∧
      (G₁₆₈.trees 2).build.nextSlot [1] = 5 ∧
      (G₁₆₈.trees 2).build.quota [1] = 0 ∧
      (G₁₆₈.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₁₆₈.trees 2).build.quota [0, 0] = 0 ∧
      (G₁₆₈.trees 2).build.nextSlot [0, 1] = 13 ∧
      (G₁₆₈.trees 2).build.quota [0, 1] = 0 ∧
      (G₁₆₈.trees 2).build.nextSlot [0, 2] = 14 ∧
      (G₁₆₈.trees 2).build.quota [0, 2] = 0 ∧
      (G₁₆₈.trees 2).build.nextSlot [1, 0] = 0 ∧
      (G₁₆₈.trees 2).build.quota [1, 0] = 22 ∧
      (G₁₆₈.trees 2).build.nextSlot [0, 3] = 9 ∧
      (G₁₆₈.trees 2).build.quota [0, 3] = 9 ∧
      (G₁₆₈.trees 2).build.nextSlot [1, 1] = 0 ∧
      (G₁₆₈.trees 2).build.quota [1, 1] = 23 ∧
      ∀ (t : Fin 3),
        (G₁₆₈.trees t).fund = fund ∧
        (G₁₆₈.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 55 gives the focus phase plus the first 44 leaf rounds; the 45th leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁, G₈₄, G₈₇, G₉₀, G₉₃, G₉₆, G₉₉, G₁₀₂, G₁₀₅, G₁₀₈, G₁₁₁, G₁₁₄, G₁₁₇, G₁₂₀, G₁₂₃, G₁₂₆, G₁₂₉, G₁₃₂, G₁₃₅, G₁₃₈, G₁₄₁, G₁₄₄, G₁₄₇, G₁₅₀, G₁₅₃, G₁₅₆, G₁₅₉, G₁₆₂, G₁₆₅,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆, hround₂₇, hround₂₈, hround₂₉, hround₃₀, hround₃₁, hround₃₂, hround₃₃, hround₃₄, hround₃₅, hround₃₆, hround₃₇, hround₃₈, hround₃₉, hround₄₀, hround₄₁, hround₄₂, hround₄₃, hround₄₄, hround₄₅, hround₄₆, hround₄₇, hround₄₈, hround₄₉, hround₅₀, hround₅₁, hround₅₂, hround₅₃, hround₅₄, hround₅₅,
      hb₁₆₅, hent₁₆₅, _, hb₁₆₅₀, hcr₁₆₅₀, hnsR₁₆₅₀, hqR₁₆₅₀, hns0₁₆₅₀, hq0₁₆₅₀, hns1₁₆₅₀, hq1₁₆₅₀, hns00₁₆₅₀, hq00₁₆₅₀, hns01₁₆₅₀, hq01₁₆₅₀, hns02₁₆₅₀, hq02₁₆₅₀, hns10₁₆₅₀, hq10₁₆₅₀, hns03₁₆₅₀, hq03₁₆₅₀, hns11₁₆₅₀, hq11₁₆₅₀,
      hb₁₆₅₁, hcr₁₆₅₁, hnsR₁₆₅₁, hqR₁₆₅₁, hns0₁₆₅₁, hq0₁₆₅₁, hns1₁₆₅₁, hq1₁₆₅₁, hns00₁₆₅₁, hq00₁₆₅₁, hns01₁₆₅₁, hq01₁₆₅₁, hns02₁₆₅₁, hq02₁₆₅₁, hns10₁₆₅₁, hq10₁₆₅₁, hns03₁₆₅₁, hq03₁₆₅₁, hns11₁₆₅₁, hq11₁₆₅₁,
      hb₁₆₅₂, hcr₁₆₅₂, hnsR₁₆₅₂, hqR₁₆₅₂, hns0₁₆₅₂, hq0₁₆₅₂, hns1₁₆₅₂, hq1₁₆₅₂, hns00₁₆₅₂, hq00₁₆₅₂, hns01₁₆₅₂, hq01₁₆₅₂, hns02₁₆₅₂, hq02₁₆₅₂, hns10₁₆₅₂, hq10₁₆₅₂, hns03₁₆₅₂, hq03₁₆₅₂, hns11₁₆₅₂, hq11₁₆₅₂,
      hpost₁₆₅⟩ :=
    bfsLeafRound_fifty_five hfund hTtab hσ
  have hG₁₆₅ : G₁₆₅.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₅₅
  have htreeG₁₆₅ : ∀ t : Fin 3,
      (G₁₆₅.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₁₆₅ t).2
  -- Step 1: tree 0 at `[1, 1, 8]` (bound 165, value 166).
  have hlab11_0 : (G₁₆₅.trees 0).region.labelAt [1, 1] = 1 := by
    have hat : (G₁₆₅.trees 0).region.tree.atPath [1, 1] = some (e3TripleNodeOneOne 0) := by
      rw [htreeG₁₆₅ 0]
      exact bfsTripleInitial_trees_atPath_one_one hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₁₆₅.trees 0).build.quota [1, 1] := by
    rw [hq11₁₆₅₀]
    decide
  have hdes_0 : (G₁₆₅.trees 0).build.IsBfsDesignated [1, 1, 8] := by
    rw [hb₁₆₅₀]
    exact BuildState.isBfsDesignated_one_one_eight_of_fifty_five_creates_t0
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
  have hat11_0 : (G₁₆₅.trees 0).region.tree.atPath [1, 1, 8] =
      some (WTree.node 0 (some (3 * 55 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₁₆₅ 0]
    exact bfsTripleInitial_trees_atPath_one_one_eight hfund
  have hfresh_0 : G₁₆₅.bound < 3 * 55 + (0 : Fin 3).val + 1 := by
    rw [hb₁₆₅]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_one_one_eight_t0
    hG₁₆₅ 0 hcr₁₆₅₀ hns11₁₆₅₀ hq_0 hdes_0 hat11_0 hfresh_0
  set G₁₆₆ := G₁₆₅.stepLeaf 0 [1, 1] (3 * 55 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 55 + (0 : Fin 3).val + 1)) []) hG₁₆₅ hfresh_0 with hG₁₆₆def
  have hG₁₆₆ : G₁₆₆.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₁₆₆ : G₁₆₆.bound = 166 := by
    have h := ThreeIterState.stepLeaf_bound G₁₆₅ 0 [1, 1] (3 * 55 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 55 + (0 : Fin 3).val + 1)) []) hG₁₆₅ hfresh_0
    rw [hb₁₆₅] at h
    exact h
  have hent₁₆₆ : (G₁₆₆.trees 0).play.entries =
      [(1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 10), (0, 0)] := by
    rw [hG₁₆₆def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₁₆₅.trees 0).play.entries
        ((G₁₆₅.trees 0).region.labelAt [1, 1])
        ((G₁₆₅.trees 0).build.quota [1, 1] - 1) 0 0 =
      [(1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 10), (0, 0)]
    rw [hent₁₆₅, hlab11_0, hq11₁₆₅₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₁₆₆₁ : (G₁₆₆.trees 1).build = (G₁₆₅.trees 1).build := by
    rw [hG₁₆₆def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₁₆₆₁ : (G₁₆₆.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 2, 14], [0, 2, 15], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7]} := by
    rw [hb₁₆₆₁]
    exact hcr₁₆₅₁
  have htreeG₁₆₆ : ∀ t : Fin 3,
      (G₁₆₆.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₁₆₆def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₁₆₅ t
  -- Tree 1 steps at `[1, 0, 8]`: quota/nextSlot at `[1, 0]`.
  have hq10₁₆₆₁ : (G₁₆₆.trees 1).build.quota [1, 0] = 9 := by
    rw [hb₁₆₆₁]
    exact hq10₁₆₅₁
  have hns10₁₆₆₁ : (G₁₆₆.trees 1).build.nextSlot [1, 0] = 8 := by
    rw [hb₁₆₆₁]
    exact hns10₁₆₅₁
  -- Step 2: tree 1 at `[1, 0, 8]` (bound 166, value 167).
  have hlab10_1 : (G₁₆₆.trees 1).region.labelAt [1, 0] = 1 := by
    have hat : (G₁₆₆.trees 1).region.tree.atPath [1, 0] = some (e3TripleNodeOneZero 1) := by
      rw [htreeG₁₆₆ 1]
      exact bfsTripleInitial_trees_atPath_one_zero hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₁₆₆.trees 1).build.quota [1, 0] := by
    rw [hq10₁₆₆₁]
    decide
  have hdes_1 : (G₁₆₆.trees 1).build.IsBfsDesignated [1, 0, 8] := by
    rw [hb₁₆₆₁, hb₁₆₅₁]
    exact BuildState.isBfsDesignated_one_zero_eight_of_fifty_five_creates_t1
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
  have hat10_1 : (G₁₆₆.trees 1).region.tree.atPath [1, 0, 8] =
      some (WTree.node 0 (some (3 * 55 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₁₆₆ 1]
    exact bfsTripleInitial_trees_atPath_one_zero_eight_t1 hfund
  have hfresh_1 : G₁₆₆.bound < 3 * 55 + (1 : Fin 3).val + 1 := by
    rw [hb₁₆₆]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_one_zero_eight_t1_t1
    hG₁₆₆ 1 hcr₁₆₆₁ hns10₁₆₆₁ hq_1 hdes_1 hat10_1 hfresh_1
  set G₁₆₇ := G₁₆₆.stepLeaf 1 [1, 0] (3 * 55 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 55 + (1 : Fin 3).val + 1)) []) hG₁₆₆ hfresh_1 with hG₁₆₇def
  have hG₁₆₇ : G₁₆₇.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₁₆₇ : G₁₆₇.bound = 167 := by
    have h := ThreeIterState.stepLeaf_bound G₁₆₆ 1 [1, 0] (3 * 55 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 55 + (1 : Fin 3).val + 1)) []) hG₁₆₆ hfresh_1
    rw [hb₁₆₆] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₁₆₆₂ : (G₁₆₆.trees 2).build = (G₁₆₅.trees 2).build := by
    rw [hG₁₆₆def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₁₆₇₂ : (G₁₆₇.trees 2).build = (G₁₆₆.trees 2).build := by
    rw [hG₁₆₇def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₁₆₇₂ : (G₁₆₇.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 3, 0], [0, 3, 1], [0, 3, 2], [0, 3, 3], [0, 3, 4], [0, 3, 5], [0, 3, 6], [0, 3, 7]} := by
    rw [hb₁₆₇₂, hb₁₆₆₂]
    exact hcr₁₆₅₂
  have htreeG₁₆₇ : ∀ t : Fin 3,
      (G₁₆₇.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₁₆₇def, ThreeIterState.stepLeaf_region_tree, hG₁₆₆def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₁₆₅ t
  have hq03₁₆₇₂ : (G₁₆₇.trees 2).build.quota [0, 3] = 10 := by
    rw [hb₁₆₇₂, hb₁₆₆₂]
    exact hq03₁₆₅₂
  have hns03₁₆₇₂ : (G₁₆₇.trees 2).build.nextSlot [0, 3] = 8 := by
    rw [hb₁₆₇₂, hb₁₆₆₂]
    exact hns03₁₆₅₂
  -- Step 3: tree 2 at `[0, 3, 8]` (bound 167, value 168).
  have hlab03_2 : (G₁₆₇.trees 2).region.labelAt [0, 3] = 1 := by
    have hat : (G₁₆₇.trees 2).region.tree.atPath [0, 3] = some (e3TripleNodeZeroThree 2 (by decide)) := by
      rw [htreeG₁₆₇ 2]
      exact bfsTripleInitial_trees_atPath_zero_three hfund 2 (by decide)
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₁₆₇.trees 2).build.quota [0, 3] := by
    rw [hq03₁₆₇₂]
    decide
  have hdes_2 : (G₁₆₇.trees 2).build.IsBfsDesignated [0, 3, 8] := by
    rw [hb₁₆₇₂, hb₁₆₆₂, hb₁₆₅₂]
    exact BuildState.isBfsDesignated_zero_three_eight_of_fifty_five_creates_t2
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
  have hat03_2 : (G₁₆₇.trees 2).region.tree.atPath [0, 3, 8] =
      some (WTree.node 0 (some (3 * 55 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₁₆₇ 2]
    exact bfsTripleInitial_trees_atPath_zero_three_eight hfund
  have hfresh_2 : G₁₆₇.bound < 3 * 55 + (2 : Fin 3).val + 1 := by
    rw [hb₁₆₇]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_three_eight_t2
    hG₁₆₇ 2 hcr₁₆₇₂ hns03₁₆₇₂ hq_2 hdes_2 hat03_2 hfresh_2
  set G₁₆₈ := G₁₆₇.stepLeaf 2 [0, 3] (3 * 55 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 55 + (2 : Fin 3).val + 1)) []) hG₁₆₇ hfresh_2 with hG₁₆₈def
  have hG₁₆₈ : G₁₆₈.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₁₆₈ : G₁₆₈.bound = 168 := by
    have h := ThreeIterState.stepLeaf_bound G₁₆₇ 2 [0, 3] (3 * 55 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 55 + (2 : Fin 3).val + 1)) []) hG₁₆₇ hfresh_2
    rw [hb₁₆₇] at h
    exact h
  -- Post-round-56 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₁₆₈ : (G₁₆₈.trees 0).play.entries =
      [(1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 10), (0, 0)] := by
    rw [hG₁₆₈def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₁₆₇def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₁₆₆
  have hunf₁₆₈ : ¬ G₁₆₈.Complete := by
    intro hcomp
    have hunf : (G₁₆₈.trees 0).play.Unfinished :=
      ⟨(1, 20), by rw [hentries₁₆₈]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₁₆₈ : ∀ t : Fin 3,
      (G₁₆₈.trees t).fund = fund ∧
      (G₁₆₈.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₁₆₈def, ThreeIterState.stepLeaf_fund, hG₁₆₇def,
        ThreeIterState.stepLeaf_fund, hG₁₆₆def, ThreeIterState.stepLeaf_fund]
      exact (hpost₁₆₅ t).1
    · rw [hG₁₆₈def, ThreeIterState.stepLeaf_region_tree, hG₁₆₇def,
        ThreeIterState.stepLeaf_region_tree, hG₁₆₆def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₁₆₅ t).2
  -- Post-round-56 build facts, tree 0 (round-56 leaf create at `[1, 1, 8]`).
  have hb₁₆₈₀ : (G₁₆₈.trees 0).build =
      (((((((((((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0).create [1, 0] [1, 0, 7] 0).create [1, 0] [1, 0, 8] 0).create [1, 0] [1, 0, 9] 0).create [1, 0] [1, 0, 10] 0).create [1, 0] [1, 0, 11] 0).create [1, 0] [1, 0, 12] 0).create [1, 0] [1, 0, 13] 0).create [1, 0] [1, 0, 14] 0).create [1, 1] [1, 1, 0] 0).create [1, 1] [1, 1, 1] 0).create [1, 1] [1, 1, 2] 0).create [1, 1] [1, 1, 3] 0).create [1, 1] [1, 1, 4] 0).create [1, 1] [1, 1, 5] 0).create [1, 1] [1, 1, 6] 0).create [1, 1] [1, 1, 7] 0).create [1, 1] [1, 1, 8] 0 := by
    have h1 : (G₁₆₈.trees 0).build = (G₁₆₇.trees 0).build := by
      rw [hG₁₆₈def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₁₆₇.trees 0).build = (G₁₆₆.trees 0).build := by
      rw [hG₁₆₇def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₁₆₆.trees 0).build =
        (G₁₆₅.trees 0).build.create [1, 1] [1, 1, 8] 0 := by
      rw [hG₁₆₆def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns11₁₆₅₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₁₆₅₀]
  have hcr₁₆₈₀ : (G₁₆₈.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7], [1, 0, 8], [1, 0, 9], [1, 0, 10], [1, 0, 11], [1, 0, 12], [1, 0, 13], [1, 0, 14], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 1, 5], [1, 1, 6], [1, 1, 7], [1, 1, 8]} := by
    rw [hb₁₆₈₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))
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
  have hnsR₁₆₈₀ : (G₁₆₈.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₆₈₀]
  have hqR₁₆₈₀ : (G₁₆₈.trees 0).build.quota [] = 0 := by
    rw [hb₁₆₈₀, ← hb₁₆₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 0).build) (p := [1, 1]) (q := [1, 1, 8]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₁₆₅₀
  have hns0₁₆₈₀ : (G₁₆₈.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₆₈₀]
  have hq0₁₆₈₀ : (G₁₆₈.trees 0).build.quota [0] = 0 := by
    rw [hb₁₆₈₀, ← hb₁₆₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 0).build) (p := [1, 1]) (q := [1, 1, 8]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₁₆₅₀
  have hns1₁₆₈₀ : (G₁₆₈.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₀]
  have hq1₁₆₈₀ : (G₁₆₈.trees 0).build.quota [1] = 0 := by
    rw [hb₁₆₈₀, ← hb₁₆₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 0).build) (p := [1, 1]) (q := [1, 1, 8]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₁₆₅₀
  have hns00₁₆₈₀ : (G₁₆₈.trees 0).build.nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 0).build [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₀]
  have hq00₁₆₈₀ : (G₁₆₈.trees 0).build.quota [0, 0] = 0 := by
    rw [hb₁₆₈₀, ← hb₁₆₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 0).build) (p := [1, 1]) (q := [1, 1, 8]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₁₆₅₀
  have hns01₁₆₈₀ : (G₁₆₈.trees 0).build.nextSlot [0, 1] = 11 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 0).build [0, 1]) = 11
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₀]
  have hq01₁₆₈₀ : (G₁₆₈.trees 0).build.quota [0, 1] = 0 := by
    rw [hb₁₆₈₀, ← hb₁₆₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 0).build) (p := [1, 1]) (q := [1, 1, 8]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₁₆₅₀
  have hns02₁₆₈₀ : (G₁₆₈.trees 0).build.nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 0).build [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₀]
      decide
    · intro m hm
      omega
  have hq02₁₆₈₀ : (G₁₆₈.trees 0).build.quota [0, 2] = 0 := by
    rw [hb₁₆₈₀, ← hb₁₆₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 0).build) (p := [1, 1]) (q := [1, 1, 8]) (x := [0, 2]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq02₁₆₅₀
  have hns10₁₆₈₀ : (G₁₆₈.trees 0).build.nextSlot [1, 0] = 15 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 0).build [1, 0]) = 15
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₀]
  have hq10₁₆₈₀ : (G₁₆₈.trees 0).build.quota [1, 0] = 0 := by
    rw [hb₁₆₈₀, ← hb₁₆₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 0).build) (p := [1, 1]) (q := [1, 1, 8]) (x := [1, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq10₁₆₅₀
  have hns03₁₆₈₀ : (G₁₆₈.trees 0).build.nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 0).build [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₀]
      decide
    · intro m hm
      omega
  have hq03₁₆₈₀ : (G₁₆₈.trees 0).build.quota [0, 3] = 0 := by
    rw [hb₁₆₈₀, ← hb₁₆₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 0).build) (p := [1, 1]) (q := [1, 1, 8]) (x := [0, 3]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq03₁₆₅₀
  have hns11₁₆₈₀ : (G₁₆₈.trees 0).build.nextSlot [1, 1] = 9 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 0).build [1, 1]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₀]
  have hq11₁₆₈₀ : (G₁₆₈.trees 0).build.quota [1, 1] = 10 := by
    rw [hb₁₆₈₀, ← hb₁₆₅₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₁₆₅.trees 0).build) (p := [1, 1]) (q := [1, 1, 8]) (qq := 0)
      (by decide)
    rw [h1, hq11₁₆₅₀]
  -- Post-round-56 build facts, tree 1 (round-56 leaf create at `[1, 0, 8]`).
  have hb₁₆₈₁ : (G₁₆₈.trees 1).build =
      (((((((((((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 2] [0, 2, 14] 0).create [0, 2] [0, 2, 15] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0).create [1, 0] [1, 0, 7] 0).create [1, 0] [1, 0, 8] 0 := by
    have h1 : (G₁₆₈.trees 1).build = (G₁₆₇.trees 1).build := by
      rw [hG₁₆₈def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₁₆₆.trees 1).build = (G₁₆₅.trees 1).build := by
      rw [hG₁₆₆def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₁₆₇.trees 1).build =
        (G₁₆₆.trees 1).build.create [1, 0] [1, 0, 8] 0 := by
      rw [hG₁₆₇def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns10₁₆₆₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₁₆₅₁]
  have hcr₁₆₈₁ : (G₁₆₈.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 2, 14], [0, 2, 15], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7], [1, 0, 8]} := by
    rw [hb₁₆₈₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))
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
  have hnsR₁₆₈₁ : (G₁₆₈.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₆₈₁]
  have hqR₁₆₈₁ : (G₁₆₈.trees 1).build.quota [] = 0 := by
    rw [hb₁₆₈₁, ← hb₁₆₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 1).build) (p := [1, 0]) (q := [1, 0, 8]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₁₆₅₁
  have hns0₁₆₈₁ : (G₁₆₈.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₁₆₈₁]
  have hq0₁₆₈₁ : (G₁₆₈.trees 1).build.quota [0] = 0 := by
    rw [hb₁₆₈₁, ← hb₁₆₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 1).build) (p := [1, 0]) (q := [1, 0, 8]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₁₆₅₁
  have hns1₁₆₈₁ : (G₁₆₈.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₁]
  have hq1₁₆₈₁ : (G₁₆₈.trees 1).build.quota [1] = 0 := by
    rw [hb₁₆₈₁, ← hb₁₆₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 1).build) (p := [1, 0]) (q := [1, 0, 8]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₁₆₅₁
  have hns00₁₆₈₁ : (G₁₆₈.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₁]
  have hq00₁₆₈₁ : (G₁₆₈.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₁₆₈₁, ← hb₁₆₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 1).build) (p := [1, 0]) (q := [1, 0, 8]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₁₆₅₁
  have hns01₁₆₈₁ : (G₁₆₈.trees 1).build.nextSlot [0, 1] = 12 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 1).build [0, 1]) = 12
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₁]
  have hq01₁₆₈₁ : (G₁₆₈.trees 1).build.quota [0, 1] = 0 := by
    rw [hb₁₆₈₁, ← hb₁₆₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 1).build) (p := [1, 0]) (q := [1, 0, 8]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₁₆₅₁
  have hns02₁₆₈₁ : (G₁₆₈.trees 1).build.nextSlot [0, 2] = 16 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 1).build [0, 2]) = 16
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₁]
  have hq02₁₆₈₁ : (G₁₆₈.trees 1).build.quota [0, 2] = 0 := by
    rw [hb₁₆₈₁, ← hb₁₆₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 1).build) (p := [1, 0]) (q := [1, 0, 8]) (x := [0, 2]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq02₁₆₅₁
  have hns10₁₆₈₁ : (G₁₆₈.trees 1).build.nextSlot [1, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 1).build [1, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₁]
  have hq10₁₆₈₁ : (G₁₆₈.trees 1).build.quota [1, 0] = 8 := by
    rw [hb₁₆₈₁, ← hb₁₆₅₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₁₆₅.trees 1).build) (p := [1, 0]) (q := [1, 0, 8]) (qq := 0)
      (by decide)
    rw [h1, hq10₁₆₅₁]
  have hns03₁₆₈₁ : (G₁₆₈.trees 1).build.nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 1).build [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₁]
      decide
    · intro m hm
      omega
  have hq03₁₆₈₁ : (G₁₆₈.trees 1).build.quota [0, 3] = 0 := by
    rw [hb₁₆₈₁, ← hb₁₆₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 1).build) (p := [1, 0]) (q := [1, 0, 8]) (x := [0, 3]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq03₁₆₅₁
  have hns11₁₆₈₁ : (G₁₆₈.trees 1).build.nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 1).build [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₁]
      decide
    · intro m hm
      omega
  have hq11₁₆₈₁ : (G₁₆₈.trees 1).build.quota [1, 1] = 21 := by
    rw [hb₁₆₈₁, ← hb₁₆₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 1).build) (p := [1, 0]) (q := [1, 0, 8]) (x := [1, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq11₁₆₅₁
  -- Post-round-56 build facts, tree 2 (round-56 leaf create at `[0, 3, 8]`).
  have hb₁₆₈₂ : (G₁₆₈.trees 2).build =
      (((((((((((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 1] [0, 1, 12] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 3] [0, 3, 0] 0).create [0, 3] [0, 3, 1] 0).create [0, 3] [0, 3, 2] 0).create [0, 3] [0, 3, 3] 0).create [0, 3] [0, 3, 4] 0).create [0, 3] [0, 3, 5] 0).create [0, 3] [0, 3, 6] 0).create [0, 3] [0, 3, 7] 0).create [0, 3] [0, 3, 8] 0 := by
    have h2 : (G₁₆₇.trees 2).build = (G₁₆₆.trees 2).build := by
      rw [hG₁₆₇def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₁₆₆.trees 2).build = (G₁₆₅.trees 2).build := by
      rw [hG₁₆₆def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₁₆₈.trees 2).build =
        (G₁₆₇.trees 2).build.create [0, 3] [0, 3, 8] 0 := by
      rw [hG₁₆₈def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns03₁₆₇₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₁₆₅₂]
  have hcr₁₆₈₂ : (G₁₆₈.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 3, 0], [0, 3, 1], [0, 3, 2], [0, 3, 3], [0, 3, 4], [0, 3, 5], [0, 3, 6], [0, 3, 7], [0, 3, 8]} := by
    rw [hb₁₆₈₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))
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
  have hnsR₁₆₈₂ : (G₁₆₈.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₆₈₂]
  have hqR₁₆₈₂ : (G₁₆₈.trees 2).build.quota [] = 0 := by
    rw [hb₁₆₈₂, ← hb₁₆₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 2).build) (p := [0, 3]) (q := [0, 3, 8]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₁₆₅₂
  have hns0₁₆₈₂ : (G₁₆₈.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₂]
  have hq0₁₆₈₂ : (G₁₆₈.trees 2).build.quota [0] = 0 := by
    rw [hb₁₆₈₂, ← hb₁₆₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 2).build) (p := [0, 3]) (q := [0, 3, 8]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₁₆₅₂
  have hns1₁₆₈₂ : (G₁₆₈.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₂]
  have hq1₁₆₈₂ : (G₁₆₈.trees 2).build.quota [1] = 0 := by
    rw [hb₁₆₈₂, ← hb₁₆₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 2).build) (p := [0, 3]) (q := [0, 3, 8]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₁₆₅₂
  have hns00₁₆₈₂ : (G₁₆₈.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₂]
  have hq00₁₆₈₂ : (G₁₆₈.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₁₆₈₂, ← hb₁₆₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 2).build) (p := [0, 3]) (q := [0, 3, 8]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₁₆₅₂
  have hns01₁₆₈₂ : (G₁₆₈.trees 2).build.nextSlot [0, 1] = 13 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 2).build [0, 1]) = 13
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₂]
  have hq01₁₆₈₂ : (G₁₆₈.trees 2).build.quota [0, 1] = 0 := by
    rw [hb₁₆₈₂, ← hb₁₆₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 2).build) (p := [0, 3]) (q := [0, 3, 8]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₁₆₅₂
  have hns02₁₆₈₂ : (G₁₆₈.trees 2).build.nextSlot [0, 2] = 14 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 2).build [0, 2]) = 14
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₂]
  have hq02₁₆₈₂ : (G₁₆₈.trees 2).build.quota [0, 2] = 0 := by
    rw [hb₁₆₈₂, ← hb₁₆₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 2).build) (p := [0, 3]) (q := [0, 3, 8]) (x := [0, 2]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq02₁₆₅₂
  have hns10₁₆₈₂ : (G₁₆₈.trees 2).build.nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 2).build [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₂]
      decide
    · intro m hm
      omega
  have hq10₁₆₈₂ : (G₁₆₈.trees 2).build.quota [1, 0] = 22 := by
    rw [hb₁₆₈₂, ← hb₁₆₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 2).build) (p := [0, 3]) (q := [0, 3, 8]) (x := [1, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq10₁₆₅₂
  have hns03₁₆₈₂ : (G₁₆₈.trees 2).build.nextSlot [0, 3] = 9 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 2).build [0, 3]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₆₈₂]
  have hq03₁₆₈₂ : (G₁₆₈.trees 2).build.quota [0, 3] = 9 := by
    rw [hb₁₆₈₂, ← hb₁₆₅₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₁₆₅.trees 2).build) (p := [0, 3]) (q := [0, 3, 8]) (qq := 0)
      (by decide)
    rw [h1, hq03₁₆₅₂]
  have hns11₁₆₈₂ : (G₁₆₈.trees 2).build.nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot (G₁₆₈.trees 2).build [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₆₈₂]
      decide
    · intro m hm
      omega
  have hq11₁₆₈₂ : (G₁₆₈.trees 2).build.quota [1, 1] = 23 := by
    rw [hb₁₆₈₂, ← hb₁₆₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₆₅.trees 2).build) (p := [0, 3]) (q := [0, 3, 8]) (x := [1, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq11₁₆₅₂
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁, G₈₄, G₈₇, G₉₀, G₉₃, G₉₆, G₉₉, G₁₀₂, G₁₀₅, G₁₀₈, G₁₁₁, G₁₁₄, G₁₁₇, G₁₂₀, G₁₂₃, G₁₂₆, G₁₂₉, G₁₃₂, G₁₃₅, G₁₃₈, G₁₄₁, G₁₄₄, G₁₄₇, G₁₅₀, G₁₅₃, G₁₅₆, G₁₅₉, G₁₆₂, G₁₆₅, G₁₆₈,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆, hround₂₇, hround₂₈, hround₂₉, hround₃₀, hround₃₁, hround₃₂, hround₃₃, hround₃₄, hround₃₅, hround₃₆, hround₃₇, hround₃₈, hround₃₉, hround₄₀, hround₄₁, hround₄₂, hround₄₃, hround₄₄, hround₄₅, hround₄₆, hround₄₇, hround₄₈, hround₄₉, hround₅₀, hround₅₁, hround₅₂, hround₅₃, hround₅₄, hround₅₅,
    ⟨0, 1, 2, G₁₆₆, G₁₆₇, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₁₆₈, hentries₁₆₈, hunf₁₆₈,
    hb₁₆₈₀, hcr₁₆₈₀, hnsR₁₆₈₀, hqR₁₆₈₀, hns0₁₆₈₀, hq0₁₆₈₀, hns1₁₆₈₀, hq1₁₆₈₀, hns00₁₆₈₀, hq00₁₆₈₀, hns01₁₆₈₀, hq01₁₆₈₀, hns02₁₆₈₀, hq02₁₆₈₀, hns10₁₆₈₀, hq10₁₆₈₀, hns03₁₆₈₀, hq03₁₆₈₀, hns11₁₆₈₀, hq11₁₆₈₀,
    hb₁₆₈₁, hcr₁₆₈₁, hnsR₁₆₈₁, hqR₁₆₈₁, hns0₁₆₈₁, hq0₁₆₈₁, hns1₁₆₈₁, hq1₁₆₈₁, hns00₁₆₈₁, hq00₁₆₈₁, hns01₁₆₈₁, hq01₁₆₈₁, hns02₁₆₈₁, hq02₁₆₈₁, hns10₁₆₈₁, hq10₁₆₈₁, hns03₁₆₈₁, hq03₁₆₈₁, hns11₁₆₈₁, hq11₁₆₈₁,
    hb₁₆₈₂, hcr₁₆₈₂, hnsR₁₆₈₂, hqR₁₆₈₂, hns0₁₆₈₂, hq0₁₆₈₂, hns1₁₆₈₂, hq1₁₆₈₂, hns00₁₆₈₂, hq00₁₆₈₂, hns01₁₆₈₂, hq01₁₆₈₂, hns02₁₆₈₂, hq02₁₆₈₂, hns10₁₆₈₂, hq10₁₆₈₂, hns03₁₆₈₂, hq03₁₆₈₂, hns11₁₆₈₂, hq11₁₆₈₂,
    hpost₁₆₈⟩

end E3FiftySixthRound

end Erdos592
