/-
Erdos592/AssemblyRounds18.lean — leaf round 48 steps + round
theorem (frozen after this round).
-/

import Erdos592.Assembly
import Erdos592.AssemblyApi48
import Erdos592.AssemblyBfsOrder
import Erdos592.AssemblyBfsOrderLeaf23
import Erdos592.AssemblySteps
import Erdos592.AssemblyRounds17

open Ordinal Erdos592

namespace Erdos592

section E3FortyEighthRound

/-- The leaf step at `[1, 1, 0]` on tree `0` (round 48, `r = 47`), value `3 * 47 + 0 + 1 = 142`, parent `[1, 1]` next slot `0`. -/
theorem bfsStepLeafAt_of_e3Tree_one_one_zero_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7], [1, 0, 8], [1, 0, 9], [1, 0, 10], [1, 0, 11], [1, 0, 12], [1, 0, 13], [1, 0, 14]})
    (hns : (G.trees t).build.nextSlot [1, 1] = 0)
    (hquota : 0 < (G.trees t).build.quota [1, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 1, 0])
    (hat : (G.trees t).region.tree.atPath [1, 1, 0] =
      some (WTree.node 0 (some (3 * 47 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 47 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [1, 1] (3 * 47 + t.val + 1)
        (WTree.node 0 (some (3 * 47 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[1, 1], 3 * 47 + t.val + 1,
    WTree.node 0 (some (3 * 47 + t.val + 1)) [], hG, hfresh,
    ⟨[1, 1], 3 * 47 + t.val + 1,
      WTree.node 0 (some (3 * 47 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[1, 0, 0]` on tree `1` (round 48, `r = 47`), value `3 * 47 + 1 + 1 = 143`, parent `[1, 0]` next slot `0`. -/
theorem bfsStepLeafAt_of_e3Tree_one_zero_zero_t1_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 2, 14], [0, 2, 15]})
    (hns : (G.trees t).build.nextSlot [1, 0] = 0)
    (hquota : 0 < (G.trees t).build.quota [1, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 0, 0])
    (hat : (G.trees t).region.tree.atPath [1, 0, 0] =
      some (WTree.node 0 (some (3 * 47 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 47 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [1, 0] (3 * 47 + t.val + 1)
        (WTree.node 0 (some (3 * 47 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[1, 0], 3 * 47 + t.val + 1,
    WTree.node 0 (some (3 * 47 + t.val + 1)) [], hG, hfresh,
    ⟨[1, 0], 3 * 47 + t.val + 1,
      WTree.node 0 (some (3 * 47 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 3, 0]` on tree `2` (round 48, `r = 47`), value `3 * 47 + 2 + 1 = 144`, parent `[0, 3]` next slot `0`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_three_zero_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13]})
    (hns : (G.trees t).build.nextSlot [0, 3] = 0)
    (hquota : 0 < (G.trees t).build.quota [0, 3])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 3, 0])
    (hat : (G.trees t).region.tree.atPath [0, 3, 0] =
      some (WTree.node 0 (some (3 * 47 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 47 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 3] (3 * 47 + t.val + 1)
        (WTree.node 0 (some (3 * 47 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 3], 3 * 47 + t.val + 1,
    WTree.node 0 (some (3 * 47 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 3], 3 * 47 + t.val + 1,
      WTree.node 0 (some (3 * 47 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 4096 in
/-- Round 47: the 36th leaf round (`r = 46`). After the 35th leaf round (`bfsLeafRound_forty_six`), tree `0`
steps at `[1, 0, 1]`, tree `1` at `[0, 2, 2]`, and tree `2` at `[0, 2, 0]` (parent switch: its `[0, 1]` quota is spent), in order `0, 1, 2` (values `100, 101, 102`; bounds
`99 < 100`, `100 < 101`, `101 < 102`), ending at bound `102`. The conclusion
carries the per-tree build equations (thirty-four creates), the updated
nextSlot/quota at `[0, 0]`, `[0, 1]`, `[0, 2]` and `[1, 0]`, and the fund + region-tree
preservation block for the next round. -/
theorem bfsLeafRound_forty_eight
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ G₆₃ G₆₆ G₆₉ G₇₂ G₇₅ G₇₈ G₈₁ G₈₄ G₈₇ G₉₀ G₉₃ G₉₆ G₉₉ G₁₀₂ G₁₀₅ G₁₀₈ G₁₁₁ G₁₁₄ G₁₁₇ G₁₂₀ G₁₂₃ G₁₂₆ G₁₂₉ G₁₃₂ G₁₃₅ G₁₃₈ G₁₄₁ G₁₄₄ : ThreeIterState),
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
      G₁₄₄.bound = 144 ∧
      (G₁₄₄.trees 0).play.entries = [(1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 18), (0, 0)] ∧
      ¬ G₁₄₄.Complete ∧
      (G₁₄₄.trees 0).build =
        (((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0).create [1, 0] [1, 0, 7] 0).create [1, 0] [1, 0, 8] 0).create [1, 0] [1, 0, 9] 0).create [1, 0] [1, 0, 10] 0).create [1, 0] [1, 0, 11] 0).create [1, 0] [1, 0, 12] 0).create [1, 0] [1, 0, 13] 0).create [1, 0] [1, 0, 14] 0).create [1, 1] [1, 1, 0] 0 ∧
      (G₁₄₄.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7], [1, 0, 8], [1, 0, 9], [1, 0, 10], [1, 0, 11], [1, 0, 12], [1, 0, 13], [1, 0, 14], [1, 1, 0]} ∧
      (G₁₄₄.trees 0).build.nextSlot [] = 2 ∧
      (G₁₄₄.trees 0).build.quota [] = 0 ∧
      (G₁₄₄.trees 0).build.nextSlot [0] = 2 ∧
      (G₁₄₄.trees 0).build.quota [0] = 0 ∧
      (G₁₄₄.trees 0).build.nextSlot [1] = 7 ∧
      (G₁₄₄.trees 0).build.quota [1] = 0 ∧
      (G₁₄₄.trees 0).build.nextSlot [0, 0] = 10 ∧
      (G₁₄₄.trees 0).build.quota [0, 0] = 0 ∧
      (G₁₄₄.trees 0).build.nextSlot [0, 1] = 11 ∧
      (G₁₄₄.trees 0).build.quota [0, 1] = 0 ∧
      (G₁₄₄.trees 0).build.nextSlot [0, 2] = 0 ∧
      (G₁₄₄.trees 0).build.quota [0, 2] = 0 ∧
      (G₁₄₄.trees 0).build.nextSlot [1, 0] = 15 ∧
      (G₁₄₄.trees 0).build.quota [1, 0] = 0 ∧
      (G₁₄₄.trees 0).build.nextSlot [0, 3] = 0 ∧
      (G₁₄₄.trees 0).build.quota [0, 3] = 0 ∧
      (G₁₄₄.trees 0).build.nextSlot [1, 1] = 1 ∧
      (G₁₄₄.trees 0).build.quota [1, 1] = 18 ∧
      (G₁₄₄.trees 1).build =
        (((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 2] [0, 2, 14] 0).create [0, 2] [0, 2, 15] 0).create [1, 0] [1, 0, 0] 0 ∧
      (G₁₄₄.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 2, 14], [0, 2, 15], [1, 0, 0]} ∧
      (G₁₄₄.trees 1).build.nextSlot [] = 2 ∧
      (G₁₄₄.trees 1).build.quota [] = 0 ∧
      (G₁₄₄.trees 1).build.nextSlot [0] = 3 ∧
      (G₁₄₄.trees 1).build.quota [0] = 0 ∧
      (G₁₄₄.trees 1).build.nextSlot [1] = 6 ∧
      (G₁₄₄.trees 1).build.quota [1] = 0 ∧
      (G₁₄₄.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₁₄₄.trees 1).build.quota [0, 0] = 0 ∧
      (G₁₄₄.trees 1).build.nextSlot [0, 1] = 12 ∧
      (G₁₄₄.trees 1).build.quota [0, 1] = 0 ∧
      (G₁₄₄.trees 1).build.nextSlot [0, 2] = 16 ∧
      (G₁₄₄.trees 1).build.quota [0, 2] = 0 ∧
      (G₁₄₄.trees 1).build.nextSlot [1, 0] = 1 ∧
      (G₁₄₄.trees 1).build.quota [1, 0] = 16 ∧
      (G₁₄₄.trees 1).build.nextSlot [0, 3] = 0 ∧
      (G₁₄₄.trees 1).build.quota [0, 3] = 0 ∧
      (G₁₄₄.trees 1).build.nextSlot [1, 1] = 0 ∧
      (G₁₄₄.trees 1).build.quota [1, 1] = 21 ∧
      (G₁₄₄.trees 2).build =
        (((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 1] [0, 1, 12] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 3] [0, 3, 0] 0 ∧
      (G₁₄₄.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 3, 0]} ∧
      (G₁₄₄.trees 2).build.nextSlot [] = 2 ∧
      (G₁₄₄.trees 2).build.quota [] = 0 ∧
      (G₁₄₄.trees 2).build.nextSlot [0] = 4 ∧
      (G₁₄₄.trees 2).build.quota [0] = 0 ∧
      (G₁₄₄.trees 2).build.nextSlot [1] = 5 ∧
      (G₁₄₄.trees 2).build.quota [1] = 0 ∧
      (G₁₄₄.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₁₄₄.trees 2).build.quota [0, 0] = 0 ∧
      (G₁₄₄.trees 2).build.nextSlot [0, 1] = 13 ∧
      (G₁₄₄.trees 2).build.quota [0, 1] = 0 ∧
      (G₁₄₄.trees 2).build.nextSlot [0, 2] = 14 ∧
      (G₁₄₄.trees 2).build.quota [0, 2] = 0 ∧
      (G₁₄₄.trees 2).build.nextSlot [1, 0] = 0 ∧
      (G₁₄₄.trees 2).build.quota [1, 0] = 22 ∧
      (G₁₄₄.trees 2).build.nextSlot [0, 3] = 1 ∧
      (G₁₄₄.trees 2).build.quota [0, 3] = 17 ∧
      (G₁₄₄.trees 2).build.nextSlot [1, 1] = 0 ∧
      (G₁₄₄.trees 2).build.quota [1, 1] = 23 ∧
      ∀ (t : Fin 3),
        (G₁₄₄.trees t).fund = fund ∧
        (G₁₄₄.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 47 gives the focus phase plus the first 36 leaf rounds; the 37th leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁, G₈₄, G₈₇, G₉₀, G₉₃, G₉₆, G₉₉, G₁₀₂, G₁₀₅, G₁₀₈, G₁₁₁, G₁₁₄, G₁₁₇, G₁₂₀, G₁₂₃, G₁₂₆, G₁₂₉, G₁₃₂, G₁₃₅, G₁₃₈, G₁₄₁,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆, hround₂₇, hround₂₈, hround₂₉, hround₃₀, hround₃₁, hround₃₂, hround₃₃, hround₃₄, hround₃₅, hround₃₆, hround₃₇, hround₃₈, hround₃₉, hround₄₀, hround₄₁, hround₄₂, hround₄₃, hround₄₄, hround₄₅, hround₄₆, hround₄₇,
      hb₁₄₁, hent₁₄₁, _, hb₁₄₁₀, hcr₁₄₁₀, hnsR₁₄₁₀, hqR₁₄₁₀, hns0₁₄₁₀, hq0₁₄₁₀, hns1₁₄₁₀, hq1₁₄₁₀, hns00₁₄₁₀, hq00₁₄₁₀, hns01₁₄₁₀, hq01₁₄₁₀, hns02₁₄₁₀, hq02₁₄₁₀, hns10₁₄₁₀, hq10₁₄₁₀,
      hb₁₄₁₁, hcr₁₄₁₁, hnsR₁₄₁₁, hqR₁₄₁₁, hns0₁₄₁₁, hq0₁₄₁₁, hns1₁₄₁₁, hq1₁₄₁₁, hns00₁₄₁₁, hq00₁₄₁₁, hns01₁₄₁₁, hq01₁₄₁₁, hns02₁₄₁₁, hq02₁₄₁₁, hns10₁₄₁₁, hq10₁₄₁₁,
      hb₁₄₁₂, hcr₁₄₁₂, hnsR₁₄₁₂, hqR₁₄₁₂, hns0₁₄₁₂, hq0₁₄₁₂, hns1₁₄₁₂, hq1₁₄₁₂, hns00₁₄₁₂, hq00₁₄₁₂, hns01₁₄₁₂, hq01₁₄₁₂, hns02₁₄₁₂, hq02₁₄₁₂, hns10₁₄₁₂, hq10₁₄₁₂,
      hpost₁₄₁⟩ :=
    bfsLeafRound_forty_seven hfund hTtab hσ
  have hG₁₄₁ : G₁₄₁.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₄₇
  have htreeG₁₄₁ : ∀ t : Fin 3,
      (G₁₄₁.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₁₄₁ t).2
  have hq11₁₄₁₀ : (G₁₄₁.trees 0).build.quota [1, 1] = 19 := by
    rw [hb₁₄₁₀]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other,
      e3TripleNodeOneOne_children_length_zero]
  have hq11₁₄₁₁ : (G₁₄₁.trees 1).build.quota [1, 1] = 21 := by
    rw [hb₁₄₁₁]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other,
      e3TripleNodeOneOne_children_length_one]
  have hq11₁₄₁₂ : (G₁₄₁.trees 2).build.quota [1, 1] = 23 := by
    rw [hb₁₄₁₂]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other,
      e3TripleNodeOneOne_children_length_two]
  have hq03₁₄₁₀ : (G₁₄₁.trees 0).build.quota [0, 3] = 0 := by
    rw [hb₁₄₁₀]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other]
    simp [bfsTripleInitial, ThreeIterState.initial, IterState.initial]
  have hq03₁₄₁₁ : (G₁₄₁.trees 1).build.quota [0, 3] = 0 := by
    rw [hb₁₄₁₁]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other]
    simp [bfsTripleInitial, ThreeIterState.initial, IterState.initial]
  have hq03₁₄₁₂ : (G₁₄₁.trees 2).build.quota [0, 3] = 18 := by
    rw [hb₁₄₁₂]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other,
      e3TripleNodeZeroThree_children_length_two]
  have hns11₁₄₁₀ : (G₁₄₁.trees 0).build.nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot (G₁₄₁.trees 0).build [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₁₀]
      decide
    · intro m hm
      omega
  -- Step 1: tree 0 at `[1, 1, 0]` (bound 141, value 142).
  have hlab11_0 : (G₁₄₁.trees 0).region.labelAt [1, 1] = 1 := by
    have hat : (G₁₄₁.trees 0).region.tree.atPath [1, 1] = some (e3TripleNodeOneOne 0) := by
      rw [htreeG₁₄₁ 0]
      exact bfsTripleInitial_trees_atPath_one_one hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₁₄₁.trees 0).build.quota [1, 1] := by
    rw [hq11₁₄₁₀]
    decide
  have hdes_0 : (G₁₄₁.trees 0).build.IsBfsDesignated [1, 1, 0] := by
    rw [hb₁₄₁₀]
    exact BuildState.isBfsDesignated_one_one_zero_of_forty_seven_creates_t0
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
  have hat11_0 : (G₁₄₁.trees 0).region.tree.atPath [1, 1, 0] =
      some (WTree.node 0 (some (3 * 47 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₁₄₁ 0]
    exact bfsTripleInitial_trees_atPath_one_one_zero hfund
  have hfresh_0 : G₁₄₁.bound < 3 * 47 + (0 : Fin 3).val + 1 := by
    rw [hb₁₄₁]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_one_one_zero_t0
    hG₁₄₁ 0 hcr₁₄₁₀ hns11₁₄₁₀ hq_0 hdes_0 hat11_0 hfresh_0
  set G₁₄₂ := G₁₄₁.stepLeaf 0 [1, 1] (3 * 47 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 47 + (0 : Fin 3).val + 1)) []) hG₁₄₁ hfresh_0 with hG₁₄₂def
  have hG₁₄₂ : G₁₄₂.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₁₄₂ : G₁₄₂.bound = 142 := by
    have h := ThreeIterState.stepLeaf_bound G₁₄₁ 0 [1, 1] (3 * 47 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 47 + (0 : Fin 3).val + 1)) []) hG₁₄₁ hfresh_0
    rw [hb₁₄₁] at h
    exact h
  have hent₁₄₂ : (G₁₄₂.trees 0).play.entries =
      [(1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 18), (0, 0)] := by
    rw [hG₁₄₂def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₁₄₁.trees 0).play.entries
        ((G₁₄₁.trees 0).region.labelAt [1, 1])
        ((G₁₄₁.trees 0).build.quota [1, 1] - 1) 0 0 =
      [(1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 18), (0, 0)]
    rw [hent₁₄₁, hlab11_0, hq11₁₄₁₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₁₄₂₁ : (G₁₄₂.trees 1).build = (G₁₄₁.trees 1).build := by
    rw [hG₁₄₂def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₁₄₂₁ : (G₁₄₂.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 2, 14], [0, 2, 15]} := by
    rw [hb₁₄₂₁]
    exact hcr₁₄₁₁
  have htreeG₁₄₂ : ∀ t : Fin 3,
      (G₁₄₂.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₁₄₂def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₁₄₁ t
  -- Tree 1 steps at `[1, 0, 0]`: quota/nextSlot at `[1, 0]`.
  have hq10₁₄₂₁ : (G₁₄₂.trees 1).build.quota [1, 0] = 17 := by
    rw [hb₁₄₂₁]
    exact hq10₁₄₁₁
  have hns10₁₄₂₁ : (G₁₄₂.trees 1).build.nextSlot [1, 0] = 0 := by
    rw [hb₁₄₂₁]
    exact hns10₁₄₁₁
  -- Step 2: tree 1 at `[1, 0, 0]` (bound 142, value 143).
  have hlab10_1 : (G₁₄₂.trees 1).region.labelAt [1, 0] = 1 := by
    have hat : (G₁₄₂.trees 1).region.tree.atPath [1, 0] = some (e3TripleNodeOneZero 1) := by
      rw [htreeG₁₄₂ 1]
      exact bfsTripleInitial_trees_atPath_one_zero hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₁₄₂.trees 1).build.quota [1, 0] := by
    rw [hq10₁₄₂₁]
    decide
  have hdes_1 : (G₁₄₂.trees 1).build.IsBfsDesignated [1, 0, 0] := by
    rw [hb₁₄₂₁, hb₁₄₁₁]
    exact BuildState.isBfsDesignated_one_zero_zero_of_forty_seven_creates_t1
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
  have hat10_1 : (G₁₄₂.trees 1).region.tree.atPath [1, 0, 0] =
      some (WTree.node 0 (some (3 * 47 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₁₄₂ 1]
    exact bfsTripleInitial_trees_atPath_one_zero_zero_t1 hfund
  have hfresh_1 : G₁₄₂.bound < 3 * 47 + (1 : Fin 3).val + 1 := by
    rw [hb₁₄₂]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_one_zero_zero_t1_t1
    hG₁₄₂ 1 hcr₁₄₂₁ hns10₁₄₂₁ hq_1 hdes_1 hat10_1 hfresh_1
  set G₁₄₃ := G₁₄₂.stepLeaf 1 [1, 0] (3 * 47 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 47 + (1 : Fin 3).val + 1)) []) hG₁₄₂ hfresh_1 with hG₁₄₃def
  have hG₁₄₃ : G₁₄₃.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₁₄₃ : G₁₄₃.bound = 143 := by
    have h := ThreeIterState.stepLeaf_bound G₁₄₂ 1 [1, 0] (3 * 47 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 47 + (1 : Fin 3).val + 1)) []) hG₁₄₂ hfresh_1
    rw [hb₁₄₂] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₁₄₂₂ : (G₁₄₂.trees 2).build = (G₁₄₁.trees 2).build := by
    rw [hG₁₄₂def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₁₄₃₂ : (G₁₄₃.trees 2).build = (G₁₄₂.trees 2).build := by
    rw [hG₁₄₃def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₁₄₃₂ : (G₁₄₃.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13]} := by
    rw [hb₁₄₃₂, hb₁₄₂₂]
    exact hcr₁₄₁₂
  have htreeG₁₄₃ : ∀ t : Fin 3,
      (G₁₄₃.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₁₄₃def, ThreeIterState.stepLeaf_region_tree, hG₁₄₂def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₁₄₁ t
  have hq03₁₄₃₂ : (G₁₄₃.trees 2).build.quota [0, 3] = 18 := by
    rw [hb₁₄₃₂, hb₁₄₂₂]
    exact hq03₁₄₁₂
  have hns03₁₄₃₂ : (G₁₄₃.trees 2).build.nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot (G₁₄₃.trees 2).build [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₃₂]
      decide
    · intro m hm
      omega
  -- Step 3: tree 2 at `[0, 3, 0]` (bound 143, value 144).
  have hlab03_2 : (G₁₄₃.trees 2).region.labelAt [0, 3] = 1 := by
    have hat : (G₁₄₃.trees 2).region.tree.atPath [0, 3] = some (e3TripleNodeZeroThree 2 (by decide)) := by
      rw [htreeG₁₄₃ 2]
      exact bfsTripleInitial_trees_atPath_zero_three hfund 2 (by decide)
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₁₄₃.trees 2).build.quota [0, 3] := by
    rw [hq03₁₄₃₂]
    decide
  have hdes_2 : (G₁₄₃.trees 2).build.IsBfsDesignated [0, 3, 0] := by
    rw [hb₁₄₃₂, hb₁₄₂₂, hb₁₄₁₂]
    exact BuildState.isBfsDesignated_zero_three_zero_of_forty_seven_creates_t2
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
  have hat03_2 : (G₁₄₃.trees 2).region.tree.atPath [0, 3, 0] =
      some (WTree.node 0 (some (3 * 47 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₁₄₃ 2]
    exact bfsTripleInitial_trees_atPath_zero_three_zero hfund
  have hfresh_2 : G₁₄₃.bound < 3 * 47 + (2 : Fin 3).val + 1 := by
    rw [hb₁₄₃]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_three_zero_t2
    hG₁₄₃ 2 hcr₁₄₃₂ hns03₁₄₃₂ hq_2 hdes_2 hat03_2 hfresh_2
  set G₁₄₄ := G₁₄₃.stepLeaf 2 [0, 3] (3 * 47 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 47 + (2 : Fin 3).val + 1)) []) hG₁₄₃ hfresh_2 with hG₁₄₄def
  have hG₁₄₄ : G₁₄₄.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₁₄₄ : G₁₄₄.bound = 144 := by
    have h := ThreeIterState.stepLeaf_bound G₁₄₃ 2 [0, 3] (3 * 47 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 47 + (2 : Fin 3).val + 1)) []) hG₁₄₃ hfresh_2
    rw [hb₁₄₃] at h
    exact h
  -- Post-round-48 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₁₄₄ : (G₁₄₄.trees 0).play.entries =
      [(1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 18), (0, 0)] := by
    rw [hG₁₄₄def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₁₄₃def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₁₄₂
  have hunf₁₄₄ : ¬ G₁₄₄.Complete := by
    intro hcomp
    have hunf : (G₁₄₄.trees 0).play.Unfinished :=
      ⟨(1, 20), by rw [hentries₁₄₄]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₁₄₄ : ∀ t : Fin 3,
      (G₁₄₄.trees t).fund = fund ∧
      (G₁₄₄.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₁₄₄def, ThreeIterState.stepLeaf_fund, hG₁₄₃def,
        ThreeIterState.stepLeaf_fund, hG₁₄₂def, ThreeIterState.stepLeaf_fund]
      exact (hpost₁₄₁ t).1
    · rw [hG₁₄₄def, ThreeIterState.stepLeaf_region_tree, hG₁₄₃def,
        ThreeIterState.stepLeaf_region_tree, hG₁₄₂def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₁₄₁ t).2
  -- Post-round-48 build facts, tree 0 (round-48 leaf create at `[1, 1, 0]`).
  have hb₁₄₄₀ : (G₁₄₄.trees 0).build =
      (((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0).create [1, 0] [1, 0, 7] 0).create [1, 0] [1, 0, 8] 0).create [1, 0] [1, 0, 9] 0).create [1, 0] [1, 0, 10] 0).create [1, 0] [1, 0, 11] 0).create [1, 0] [1, 0, 12] 0).create [1, 0] [1, 0, 13] 0).create [1, 0] [1, 0, 14] 0).create [1, 1] [1, 1, 0] 0 := by
    have h1 : (G₁₄₄.trees 0).build = (G₁₄₃.trees 0).build := by
      rw [hG₁₄₄def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₁₄₃.trees 0).build = (G₁₄₂.trees 0).build := by
      rw [hG₁₄₃def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₁₄₂.trees 0).build =
        (G₁₄₁.trees 0).build.create [1, 1] [1, 1, 0] 0 := by
      rw [hG₁₄₂def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns11₁₄₁₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₁₄₁₀]
  have hcr₁₄₄₀ : (G₁₄₄.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7], [1, 0, 8], [1, 0, 9], [1, 0, 10], [1, 0, 11], [1, 0, 12], [1, 0, 13], [1, 0, 14], [1, 1, 0]} := by
    rw [hb₁₄₄₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))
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
  have hnsR₁₄₄₀ : (G₁₄₄.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₄₄₀]
  have hqR₁₄₄₀ : (G₁₄₄.trees 0).build.quota [] = 0 := by
    rw [hb₁₄₄₀, ← hb₁₄₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 0).build) (p := [1, 1]) (q := [1, 1, 0]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₁₄₁₀
  have hns0₁₄₄₀ : (G₁₄₄.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₄₄₀]
  have hq0₁₄₄₀ : (G₁₄₄.trees 0).build.quota [0] = 0 := by
    rw [hb₁₄₄₀, ← hb₁₄₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 0).build) (p := [1, 1]) (q := [1, 1, 0]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₁₄₁₀
  have hns1₁₄₄₀ : (G₁₄₄.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₄₄₀]
  have hq1₁₄₄₀ : (G₁₄₄.trees 0).build.quota [1] = 0 := by
    rw [hb₁₄₄₀, ← hb₁₄₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 0).build) (p := [1, 1]) (q := [1, 1, 0]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₁₄₁₀
  have hns00₁₄₄₀ : (G₁₄₄.trees 0).build.nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 0).build [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₄₄₀]
  have hq00₁₄₄₀ : (G₁₄₄.trees 0).build.quota [0, 0] = 0 := by
    rw [hb₁₄₄₀, ← hb₁₄₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 0).build) (p := [1, 1]) (q := [1, 1, 0]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₁₄₁₀
  have hns01₁₄₄₀ : (G₁₄₄.trees 0).build.nextSlot [0, 1] = 11 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 0).build [0, 1]) = 11
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₄₄₀]
  have hq01₁₄₄₀ : (G₁₄₄.trees 0).build.quota [0, 1] = 0 := by
    rw [hb₁₄₄₀, ← hb₁₄₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 0).build) (p := [1, 1]) (q := [1, 1, 0]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₁₄₁₀
  have hns02₁₄₄₀ : (G₁₄₄.trees 0).build.nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 0).build [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₀]
      decide
    · intro m hm
      omega
  have hq02₁₄₄₀ : (G₁₄₄.trees 0).build.quota [0, 2] = 0 := by
    rw [hb₁₄₄₀, ← hb₁₄₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 0).build) (p := [1, 1]) (q := [1, 1, 0]) (x := [0, 2]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq02₁₄₁₀
  have hns10₁₄₄₀ : (G₁₄₄.trees 0).build.nextSlot [1, 0] = 15 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 0).build [1, 0]) = 15
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₄₄₀]
  have hq10₁₄₄₀ : (G₁₄₄.trees 0).build.quota [1, 0] = 0 := by
    rw [hb₁₄₄₀, ← hb₁₄₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 0).build) (p := [1, 1]) (q := [1, 1, 0]) (x := [1, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq10₁₄₁₀
  have hns03₁₄₄₀ : (G₁₄₄.trees 0).build.nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 0).build [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₀]
      decide
    · intro m hm
      omega
  have hq03₁₄₄₀ : (G₁₄₄.trees 0).build.quota [0, 3] = 0 := by
    rw [hb₁₄₄₀, ← hb₁₄₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 0).build) (p := [1, 1]) (q := [1, 1, 0]) (x := [0, 3]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq03₁₄₁₀
  have hns11₁₄₄₀ : (G₁₄₄.trees 0).build.nextSlot [1, 1] = 1 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 0).build [1, 1]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₀]
      decide
    · intro m hm
      have hm : m = 0 := by omega
      rcases hm with rfl <;> simp [hcr₁₄₄₀]
  have hq11₁₄₄₀ : (G₁₄₄.trees 0).build.quota [1, 1] = 18 := by
    rw [hb₁₄₄₀, ← hb₁₄₁₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₁₄₁.trees 0).build) (p := [1, 1]) (q := [1, 1, 0]) (qq := 0)
      (by decide)
    rw [h1, hq11₁₄₁₀]
  -- Post-round-48 build facts, tree 1 (round-48 leaf create at `[1, 0, 0]`).
  have hb₁₄₄₁ : (G₁₄₄.trees 1).build =
      (((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 2] [0, 2, 14] 0).create [0, 2] [0, 2, 15] 0).create [1, 0] [1, 0, 0] 0 := by
    have h1 : (G₁₄₄.trees 1).build = (G₁₄₃.trees 1).build := by
      rw [hG₁₄₄def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₁₄₂.trees 1).build = (G₁₄₁.trees 1).build := by
      rw [hG₁₄₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₁₄₃.trees 1).build =
        (G₁₄₂.trees 1).build.create [1, 0] [1, 0, 0] 0 := by
      rw [hG₁₄₃def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns10₁₄₂₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₁₄₁₁]
  have hcr₁₄₄₁ : (G₁₄₄.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 2, 14], [0, 2, 15], [1, 0, 0]} := by
    rw [hb₁₄₄₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))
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
  have hnsR₁₄₄₁ : (G₁₄₄.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₄₄₁]
  have hqR₁₄₄₁ : (G₁₄₄.trees 1).build.quota [] = 0 := by
    rw [hb₁₄₄₁, ← hb₁₄₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 1).build) (p := [1, 0]) (q := [1, 0, 0]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₁₄₁₁
  have hns0₁₄₄₁ : (G₁₄₄.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₁₄₄₁]
  have hq0₁₄₄₁ : (G₁₄₄.trees 1).build.quota [0] = 0 := by
    rw [hb₁₄₄₁, ← hb₁₄₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 1).build) (p := [1, 0]) (q := [1, 0, 0]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₁₄₁₁
  have hns1₁₄₄₁ : (G₁₄₄.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₄₄₁]
  have hq1₁₄₄₁ : (G₁₄₄.trees 1).build.quota [1] = 0 := by
    rw [hb₁₄₄₁, ← hb₁₄₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 1).build) (p := [1, 0]) (q := [1, 0, 0]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₁₄₁₁
  have hns00₁₄₄₁ : (G₁₄₄.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₄₄₁]
  have hq00₁₄₄₁ : (G₁₄₄.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₁₄₄₁, ← hb₁₄₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 1).build) (p := [1, 0]) (q := [1, 0, 0]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₁₄₁₁
  have hns01₁₄₄₁ : (G₁₄₄.trees 1).build.nextSlot [0, 1] = 12 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 1).build [0, 1]) = 12
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₄₄₁]
  have hq01₁₄₄₁ : (G₁₄₄.trees 1).build.quota [0, 1] = 0 := by
    rw [hb₁₄₄₁, ← hb₁₄₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 1).build) (p := [1, 0]) (q := [1, 0, 0]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₁₄₁₁
  have hns02₁₄₄₁ : (G₁₄₄.trees 1).build.nextSlot [0, 2] = 16 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 1).build [0, 2]) = 16
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₄₄₁]
  have hq02₁₄₄₁ : (G₁₄₄.trees 1).build.quota [0, 2] = 0 := by
    rw [hb₁₄₄₁, ← hb₁₄₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 1).build) (p := [1, 0]) (q := [1, 0, 0]) (x := [0, 2]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq02₁₄₁₁
  have hns10₁₄₄₁ : (G₁₄₄.trees 1).build.nextSlot [1, 0] = 1 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 1).build [1, 0]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₁]
      decide
    · intro m hm
      have hm : m = 0 := by omega
      rcases hm with rfl <;> simp [hcr₁₄₄₁]
  have hq10₁₄₄₁ : (G₁₄₄.trees 1).build.quota [1, 0] = 16 := by
    rw [hb₁₄₄₁, ← hb₁₄₁₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₁₄₁.trees 1).build) (p := [1, 0]) (q := [1, 0, 0]) (qq := 0)
      (by decide)
    rw [h1, hq10₁₄₁₁]
  have hns03₁₄₄₁ : (G₁₄₄.trees 1).build.nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 1).build [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₁]
      decide
    · intro m hm
      omega
  have hq03₁₄₄₁ : (G₁₄₄.trees 1).build.quota [0, 3] = 0 := by
    rw [hb₁₄₄₁, ← hb₁₄₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 1).build) (p := [1, 0]) (q := [1, 0, 0]) (x := [0, 3]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq03₁₄₁₁
  have hns11₁₄₄₁ : (G₁₄₄.trees 1).build.nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 1).build [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₁]
      decide
    · intro m hm
      omega
  have hq11₁₄₄₁ : (G₁₄₄.trees 1).build.quota [1, 1] = 21 := by
    rw [hb₁₄₄₁, ← hb₁₄₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 1).build) (p := [1, 0]) (q := [1, 0, 0]) (x := [1, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq11₁₄₁₁
  -- Post-round-48 build facts, tree 2 (round-48 leaf create at `[0, 3, 0]`).
  have hb₁₄₄₂ : (G₁₄₄.trees 2).build =
      (((((((((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 1] [0, 1, 12] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 3] [0, 3, 0] 0 := by
    have h2 : (G₁₄₃.trees 2).build = (G₁₄₂.trees 2).build := by
      rw [hG₁₄₃def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₁₄₂.trees 2).build = (G₁₄₁.trees 2).build := by
      rw [hG₁₄₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₁₄₄.trees 2).build =
        (G₁₄₃.trees 2).build.create [0, 3] [0, 3, 0] 0 := by
      rw [hG₁₄₄def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns03₁₄₃₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₁₄₁₂]
  have hcr₁₄₄₂ : (G₁₄₄.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9], [0, 2, 10], [0, 2, 11], [0, 2, 12], [0, 2, 13], [0, 3, 0]} := by
    rw [hb₁₄₄₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))))))))))))))))))))))))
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
  have hnsR₁₄₄₂ : (G₁₄₄.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₄₄₂]
  have hqR₁₄₄₂ : (G₁₄₄.trees 2).build.quota [] = 0 := by
    rw [hb₁₄₄₂, ← hb₁₄₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 2).build) (p := [0, 3]) (q := [0, 3, 0]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₁₄₁₂
  have hns0₁₄₄₂ : (G₁₄₄.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₁₄₄₂]
  have hq0₁₄₄₂ : (G₁₄₄.trees 2).build.quota [0] = 0 := by
    rw [hb₁₄₄₂, ← hb₁₄₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 2).build) (p := [0, 3]) (q := [0, 3, 0]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₁₄₁₂
  have hns1₁₄₄₂ : (G₁₄₄.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₄₄₂]
  have hq1₁₄₄₂ : (G₁₄₄.trees 2).build.quota [1] = 0 := by
    rw [hb₁₄₄₂, ← hb₁₄₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 2).build) (p := [0, 3]) (q := [0, 3, 0]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₁₄₁₂
  have hns00₁₄₄₂ : (G₁₄₄.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₄₄₂]
  have hq00₁₄₄₂ : (G₁₄₄.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₁₄₄₂, ← hb₁₄₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 2).build) (p := [0, 3]) (q := [0, 3, 0]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₁₄₁₂
  have hns01₁₄₄₂ : (G₁₄₄.trees 2).build.nextSlot [0, 1] = 13 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 2).build [0, 1]) = 13
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₄₄₂]
  have hq01₁₄₄₂ : (G₁₄₄.trees 2).build.quota [0, 1] = 0 := by
    rw [hb₁₄₄₂, ← hb₁₄₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 2).build) (p := [0, 3]) (q := [0, 3, 0]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₁₄₁₂
  have hns02₁₄₄₂ : (G₁₄₄.trees 2).build.nextSlot [0, 2] = 14 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 2).build [0, 2]) = 14
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₄₄₂]
  have hq02₁₄₄₂ : (G₁₄₄.trees 2).build.quota [0, 2] = 0 := by
    rw [hb₁₄₄₂, ← hb₁₄₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 2).build) (p := [0, 3]) (q := [0, 3, 0]) (x := [0, 2]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq02₁₄₁₂
  have hns10₁₄₄₂ : (G₁₄₄.trees 2).build.nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 2).build [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₂]
      decide
    · intro m hm
      omega
  have hq10₁₄₄₂ : (G₁₄₄.trees 2).build.quota [1, 0] = 22 := by
    rw [hb₁₄₄₂, ← hb₁₄₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 2).build) (p := [0, 3]) (q := [0, 3, 0]) (x := [1, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq10₁₄₁₂
  have hns03₁₄₄₂ : (G₁₄₄.trees 2).build.nextSlot [0, 3] = 1 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 2).build [0, 3]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₂]
      decide
    · intro m hm
      have hm : m = 0 := by omega
      rcases hm with rfl <;> simp [hcr₁₄₄₂]
  have hq03₁₄₄₂ : (G₁₄₄.trees 2).build.quota [0, 3] = 17 := by
    rw [hb₁₄₄₂, ← hb₁₄₁₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₁₄₁.trees 2).build) (p := [0, 3]) (q := [0, 3, 0]) (qq := 0)
      (by decide)
    rw [h1, hq03₁₄₁₂]
  have hns11₁₄₄₂ : (G₁₄₄.trees 2).build.nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot (G₁₄₄.trees 2).build [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₄₄₂]
      decide
    · intro m hm
      omega
  have hq11₁₄₄₂ : (G₁₄₄.trees 2).build.quota [1, 1] = 23 := by
    rw [hb₁₄₄₂, ← hb₁₄₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₄₁.trees 2).build) (p := [0, 3]) (q := [0, 3, 0]) (x := [1, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq11₁₄₁₂
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁, G₈₄, G₈₇, G₉₀, G₉₃, G₉₆, G₉₉, G₁₀₂, G₁₀₅, G₁₀₈, G₁₁₁, G₁₁₄, G₁₁₇, G₁₂₀, G₁₂₃, G₁₂₆, G₁₂₉, G₁₃₂, G₁₃₅, G₁₃₈, G₁₄₁, G₁₄₄,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆, hround₂₇, hround₂₈, hround₂₉, hround₃₀, hround₃₁, hround₃₂, hround₃₃, hround₃₄, hround₃₅, hround₃₆, hround₃₇, hround₃₈, hround₃₉, hround₄₀, hround₄₁, hround₄₂, hround₄₃, hround₄₄, hround₄₅, hround₄₆, hround₄₇,
    ⟨0, 1, 2, G₁₄₂, G₁₄₃, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₁₄₄, hentries₁₄₄, hunf₁₄₄,
    hb₁₄₄₀, hcr₁₄₄₀, hnsR₁₄₄₀, hqR₁₄₄₀, hns0₁₄₄₀, hq0₁₄₄₀, hns1₁₄₄₀, hq1₁₄₄₀, hns00₁₄₄₀, hq00₁₄₄₀, hns01₁₄₄₀, hq01₁₄₄₀, hns02₁₄₄₀, hq02₁₄₄₀, hns10₁₄₄₀, hq10₁₄₄₀, hns03₁₄₄₀, hq03₁₄₄₀, hns11₁₄₄₀, hq11₁₄₄₀,
    hb₁₄₄₁, hcr₁₄₄₁, hnsR₁₄₄₁, hqR₁₄₄₁, hns0₁₄₄₁, hq0₁₄₄₁, hns1₁₄₄₁, hq1₁₄₄₁, hns00₁₄₄₁, hq00₁₄₄₁, hns01₁₄₄₁, hq01₁₄₄₁, hns02₁₄₄₁, hq02₁₄₄₁, hns10₁₄₄₁, hq10₁₄₄₁, hns03₁₄₄₁, hq03₁₄₄₁, hns11₁₄₄₁, hq11₁₄₄₁,
    hb₁₄₄₂, hcr₁₄₄₂, hnsR₁₄₄₂, hqR₁₄₄₂, hns0₁₄₄₂, hq0₁₄₄₂, hns1₁₄₄₂, hq1₁₄₄₂, hns00₁₄₄₂, hq00₁₄₄₂, hns01₁₄₄₂, hq01₁₄₄₂, hns02₁₄₄₂, hq02₁₄₄₂, hns10₁₄₄₂, hq10₁₄₄₂, hns03₁₄₄₂, hq03₁₄₄₂, hns11₁₄₄₂, hq11₁₄₄₂,
    hpost₁₄₄⟩

end E3FortyEighthRound

end Erdos592
