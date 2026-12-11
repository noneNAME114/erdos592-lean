/-
Erdos592/AssemblyRounds11.lean — leaf round 41 steps + round
theorem (frozen after this round).
-/

import Erdos592.Assembly
import Erdos592.AssemblyApi41
import Erdos592.AssemblyBfsOrder
import Erdos592.AssemblyBfsOrderLeaf16
import Erdos592.AssemblySteps
import Erdos592.AssemblyRounds10

open Ordinal Erdos592

namespace Erdos592

section E3FortyFirstRound

/-- The leaf step at `[1, 0, 8]` on tree `0` (round 41, `r = 40`), value `3 * 40 + 0 + 1 = 121`, parent `[1, 0]` next slot `8`. -/
theorem bfsStepLeafAt_of_e3Tree_one_zero_eight_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7]})
    (hns : (G.trees t).build.nextSlot [1, 0] = 8)
    (hquota : 0 < (G.trees t).build.quota [1, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 0, 8])
    (hat : (G.trees t).region.tree.atPath [1, 0, 8] =
      some (WTree.node 0 (some (3 * 40 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 40 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [1, 0] (3 * 40 + t.val + 1)
        (WTree.node 0 (some (3 * 40 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[1, 0], 3 * 40 + t.val + 1,
    WTree.node 0 (some (3 * 40 + t.val + 1)) [], hG, hfresh,
    ⟨[1, 0], 3 * 40 + t.val + 1,
      WTree.node 0 (some (3 * 40 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 2, 9]` on tree `1` (round 41, `r = 40`), value `3 * 40 + 1 + 1 = 122`, parent `[0, 2]` next slot `9`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_two_nine_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8]})
    (hns : (G.trees t).build.nextSlot [0, 2] = 9)
    (hquota : 0 < (G.trees t).build.quota [0, 2])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 2, 9])
    (hat : (G.trees t).region.tree.atPath [0, 2, 9] =
      some (WTree.node 0 (some (3 * 40 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 40 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 2] (3 * 40 + t.val + 1)
        (WTree.node 0 (some (3 * 40 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 2], 3 * 40 + t.val + 1,
    WTree.node 0 (some (3 * 40 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 2], 3 * 40 + t.val + 1,
      WTree.node 0 (some (3 * 40 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 2, 7]` on tree `2` (round 41, `r = 40`), value `3 * 40 + 2 + 1 = 123`, parent `[0, 2]` next slot `7`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_two_seven_t2_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6]})
    (hns : (G.trees t).build.nextSlot [0, 2] = 7)
    (hquota : 0 < (G.trees t).build.quota [0, 2])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 2, 7])
    (hat : (G.trees t).region.tree.atPath [0, 2, 7] =
      some (WTree.node 0 (some (3 * 40 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 40 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 2] (3 * 40 + t.val + 1)
        (WTree.node 0 (some (3 * 40 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 2], 3 * 40 + t.val + 1,
    WTree.node 0 (some (3 * 40 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 2], 3 * 40 + t.val + 1,
      WTree.node 0 (some (3 * 40 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 6400000 in
/-- Round 41: the 30th leaf round (`r = 40`). After the 29th leaf round (`bfsLeafRound_forty`), tree `0`
steps at `[1, 0, 1]`, tree `1` at `[0, 2, 2]`, and tree `2` at `[0, 2, 0]` (parent switch: its `[0, 1]` quota is spent), in order `0, 1, 2` (values `100, 101, 102`; bounds
`99 < 100`, `100 < 101`, `101 < 102`), ending at bound `102`. The conclusion
carries the per-tree build equations (thirty-four creates), the updated
nextSlot/quota at `[0, 0]`, `[0, 1]`, `[0, 2]` and `[1, 0]`, and the fund + region-tree
preservation block for the next round. -/
theorem bfsLeafRound_forty_one
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ G₆₃ G₆₆ G₆₉ G₇₂ G₇₅ G₇₈ G₈₁ G₈₄ G₈₇ G₉₀ G₉₃ G₉₆ G₉₉ G₁₀₂ G₁₀₅ G₁₀₈ G₁₁₁ G₁₁₄ G₁₁₇ G₁₂₀ G₁₂₃ : ThreeIterState),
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
      G₁₂₃.bound = 123 ∧
      (G₁₂₃.trees 0).play.entries = [(1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 6), (0, 0)] ∧
      ¬ G₁₂₃.Complete ∧
      (G₁₂₃.trees 0).build =
        ((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0).create [1, 0] [1, 0, 7] 0).create [1, 0] [1, 0, 8] 0 ∧
      (G₁₂₃.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7], [1, 0, 8]} ∧
      (G₁₂₃.trees 0).build.nextSlot [] = 2 ∧
      (G₁₂₃.trees 0).build.quota [] = 0 ∧
      (G₁₂₃.trees 0).build.nextSlot [0] = 2 ∧
      (G₁₂₃.trees 0).build.quota [0] = 0 ∧
      (G₁₂₃.trees 0).build.nextSlot [1] = 7 ∧
      (G₁₂₃.trees 0).build.quota [1] = 0 ∧
      (G₁₂₃.trees 0).build.nextSlot [0, 0] = 10 ∧
      (G₁₂₃.trees 0).build.quota [0, 0] = 0 ∧
      (G₁₂₃.trees 0).build.nextSlot [0, 1] = 11 ∧
      (G₁₂₃.trees 0).build.quota [0, 1] = 0 ∧
      (G₁₂₃.trees 0).build.nextSlot [0, 2] = 0 ∧
      (G₁₂₃.trees 0).build.quota [0, 2] = 0 ∧
      (G₁₂₃.trees 0).build.nextSlot [1, 0] = 9 ∧
      (G₁₂₃.trees 0).build.quota [1, 0] = 6 ∧
      (G₁₂₃.trees 1).build =
        ((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0 ∧
      (G₁₂₃.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9]} ∧
      (G₁₂₃.trees 1).build.nextSlot [] = 2 ∧
      (G₁₂₃.trees 1).build.quota [] = 0 ∧
      (G₁₂₃.trees 1).build.nextSlot [0] = 3 ∧
      (G₁₂₃.trees 1).build.quota [0] = 0 ∧
      (G₁₂₃.trees 1).build.nextSlot [1] = 6 ∧
      (G₁₂₃.trees 1).build.quota [1] = 0 ∧
      (G₁₂₃.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₁₂₃.trees 1).build.quota [0, 0] = 0 ∧
      (G₁₂₃.trees 1).build.nextSlot [0, 1] = 12 ∧
      (G₁₂₃.trees 1).build.quota [0, 1] = 0 ∧
      (G₁₂₃.trees 1).build.nextSlot [0, 2] = 10 ∧
      (G₁₂₃.trees 1).build.quota [0, 2] = 6 ∧
      (G₁₂₃.trees 1).build.nextSlot [1, 0] = 0 ∧
      (G₁₂₃.trees 1).build.quota [1, 0] = 17 ∧
      (G₁₂₃.trees 2).build =
        ((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 1] [0, 1, 12] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0 ∧
      (G₁₂₃.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7]} ∧
      (G₁₂₃.trees 2).build.nextSlot [] = 2 ∧
      (G₁₂₃.trees 2).build.quota [] = 0 ∧
      (G₁₂₃.trees 2).build.nextSlot [0] = 4 ∧
      (G₁₂₃.trees 2).build.quota [0] = 0 ∧
      (G₁₂₃.trees 2).build.nextSlot [1] = 5 ∧
      (G₁₂₃.trees 2).build.quota [1] = 0 ∧
      (G₁₂₃.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₁₂₃.trees 2).build.quota [0, 0] = 0 ∧
      (G₁₂₃.trees 2).build.nextSlot [0, 1] = 13 ∧
      (G₁₂₃.trees 2).build.quota [0, 1] = 0 ∧
      (G₁₂₃.trees 2).build.nextSlot [0, 2] = 8 ∧
      (G₁₂₃.trees 2).build.quota [0, 2] = 6 ∧
      (G₁₂₃.trees 2).build.nextSlot [1, 0] = 0 ∧
      (G₁₂₃.trees 2).build.quota [1, 0] = 22 ∧
      ∀ (t : Fin 3),
        (G₁₂₃.trees t).fund = fund ∧
        (G₁₂₃.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 40 gives the focus phase plus the first 29 leaf rounds; the 30th leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁, G₈₄, G₈₇, G₉₀, G₉₃, G₉₆, G₉₉, G₁₀₂, G₁₀₅, G₁₀₈, G₁₁₁, G₁₁₄, G₁₁₇, G₁₂₀,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆, hround₂₇, hround₂₈, hround₂₉, hround₃₀, hround₃₁, hround₃₂, hround₃₃, hround₃₄, hround₃₅, hround₃₆, hround₃₇, hround₃₈, hround₃₉, hround₄₀,
      hb₁₂₀, hent₁₂₀, _, hb₁₂₀₀, hcr₁₂₀₀, hnsR₁₂₀₀, hqR₁₂₀₀, hns0₁₂₀₀, hq0₁₂₀₀, hns1₁₂₀₀, hq1₁₂₀₀, hns00₁₂₀₀, hq00₁₂₀₀, hns01₁₂₀₀, hq01₁₂₀₀, hns02₁₂₀₀, hq02₁₂₀₀, hns10₁₂₀₀, hq10₁₂₀₀,
      hb₁₂₀₁, hcr₁₂₀₁, hnsR₁₂₀₁, hqR₁₂₀₁, hns0₁₂₀₁, hq0₁₂₀₁, hns1₁₂₀₁, hq1₁₂₀₁, hns00₁₂₀₁, hq00₁₂₀₁, hns01₁₂₀₁, hq01₁₂₀₁, hns02₁₂₀₁, hq02₁₂₀₁, hns10₁₂₀₁, hq10₁₂₀₁,
      hb₁₂₀₂, hcr₁₂₀₂, hnsR₁₂₀₂, hqR₁₂₀₂, hns0₁₂₀₂, hq0₁₂₀₂, hns1₁₂₀₂, hq1₁₂₀₂, hns00₁₂₀₂, hq00₁₂₀₂, hns01₁₂₀₂, hq01₁₂₀₂, hns02₁₂₀₂, hq02₁₂₀₂, hns10₁₂₀₂, hq10₁₂₀₂,
      hpost₁₂₀⟩ :=
    bfsLeafRound_forty hfund hTtab hσ
  have hG₁₂₀ : G₁₂₀.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₄₀
  have htreeG₁₂₀ : ∀ t : Fin 3,
      (G₁₂₀.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₁₂₀ t).2
  -- Step 1: tree 0 at `[1, 0, 8]` (bound 120, value 121).
  have hlab10_0 : (G₁₂₀.trees 0).region.labelAt [1, 0] = 1 := by
    have hat : (G₁₂₀.trees 0).region.tree.atPath [1, 0] = some (e3TripleNodeOneZero 0) := by
      rw [htreeG₁₂₀ 0]
      exact bfsTripleInitial_trees_atPath_one_zero hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₁₂₀.trees 0).build.quota [1, 0] := by
    rw [hq10₁₂₀₀]
    decide
  have hdes_0 : (G₁₂₀.trees 0).build.IsBfsDesignated [1, 0, 8] := by
    rw [hb₁₂₀₀]
    exact BuildState.isBfsDesignated_one_zero_eight_of_forty_creates_t0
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
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat10_0 : (G₁₂₀.trees 0).region.tree.atPath [1, 0, 8] =
      some (WTree.node 0 (some (3 * 40 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₁₂₀ 0]
    exact bfsTripleInitial_trees_atPath_one_zero_eight hfund
  have hfresh_0 : G₁₂₀.bound < 3 * 40 + (0 : Fin 3).val + 1 := by
    rw [hb₁₂₀]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_one_zero_eight_t0
    hG₁₂₀ 0 hcr₁₂₀₀ hns10₁₂₀₀ hq_0 hdes_0 hat10_0 hfresh_0
  set G₁₂₁ := G₁₂₀.stepLeaf 0 [1, 0] (3 * 40 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 40 + (0 : Fin 3).val + 1)) []) hG₁₂₀ hfresh_0 with hG₁₂₁def
  have hG₁₂₁ : G₁₂₁.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₁₂₁ : G₁₂₁.bound = 121 := by
    have h := ThreeIterState.stepLeaf_bound G₁₂₀ 0 [1, 0] (3 * 40 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 40 + (0 : Fin 3).val + 1)) []) hG₁₂₀ hfresh_0
    rw [hb₁₂₀] at h
    exact h
  have hent₁₂₁ : (G₁₂₁.trees 0).play.entries =
      [(1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 6), (0, 0)] := by
    rw [hG₁₂₁def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₁₂₀.trees 0).play.entries
        ((G₁₂₀.trees 0).region.labelAt [1, 0])
        ((G₁₂₀.trees 0).build.quota [1, 0] - 1) 0 0 =
      [(1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 6), (0, 0)]
    rw [hent₁₂₀, hlab10_0, hq10₁₂₀₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₁₂₁₁ : (G₁₂₁.trees 1).build = (G₁₂₀.trees 1).build := by
    rw [hG₁₂₁def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₁₂₁₁ : (G₁₂₁.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8]} := by
    rw [hb₁₂₁₁]
    exact hcr₁₂₀₁
  have htreeG₁₂₁ : ∀ t : Fin 3,
      (G₁₂₁.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₁₂₁def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₁₂₀ t
  -- Tree 1 steps at `[0, 2, 9]`: quota/nextSlot at `[0, 2]` at G100.
  have hq02₁₂₁₁ : (G₁₂₁.trees 1).build.quota [0, 2] = 7 := by
    rw [hb₁₂₁₁]
    exact hq02₁₂₀₁
  have hns02₁₂₁₁ : (G₁₂₁.trees 1).build.nextSlot [0, 2] = 9 := by
    rw [hb₁₂₁₁]
    exact hns02₁₂₀₁
  -- Step 2: tree 1 at `[0, 2, 9]` (bound 121, value 122).
  have hlab02_1 : (G₁₂₁.trees 1).region.labelAt [0, 2] = 1 := by
    have hat : (G₁₂₁.trees 1).region.tree.atPath [0, 2] = some (e3TripleNodeZeroTwo 1 (by decide)) := by
      rw [htreeG₁₂₁ 1]
      exact bfsTripleInitial_trees_atPath_zero_two hfund 1 (by decide)
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₁₂₁.trees 1).build.quota [0, 2] := by
    rw [hq02₁₂₁₁]
    decide
  have hdes_1 : (G₁₂₁.trees 1).build.IsBfsDesignated [0, 2, 9] := by
    rw [hb₁₂₁₁, hb₁₂₀₁]
    exact BuildState.isBfsDesignated_zero_two_nine_of_forty_creates_t1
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
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat02_1 : (G₁₂₁.trees 1).region.tree.atPath [0, 2, 9] =
      some (WTree.node 0 (some (3 * 40 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₁₂₁ 1]
    exact bfsTripleInitial_trees_atPath_zero_two_nine hfund
  have hfresh_1 : G₁₂₁.bound < 3 * 40 + (1 : Fin 3).val + 1 := by
    rw [hb₁₂₁]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_two_nine_t1
    hG₁₂₁ 1 hcr₁₂₁₁ hns02₁₂₁₁ hq_1 hdes_1 hat02_1 hfresh_1
  set G₁₂₂ := G₁₂₁.stepLeaf 1 [0, 2] (3 * 40 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 40 + (1 : Fin 3).val + 1)) []) hG₁₂₁ hfresh_1 with hG₁₂₂def
  have hG₁₂₂ : G₁₂₂.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₁₂₂ : G₁₂₂.bound = 122 := by
    have h := ThreeIterState.stepLeaf_bound G₁₂₁ 1 [0, 2] (3 * 40 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 40 + (1 : Fin 3).val + 1)) []) hG₁₂₁ hfresh_1
    rw [hb₁₂₁] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₁₂₁₂ : (G₁₂₁.trees 2).build = (G₁₂₀.trees 2).build := by
    rw [hG₁₂₁def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₁₂₂₂ : (G₁₂₂.trees 2).build = (G₁₂₁.trees 2).build := by
    rw [hG₁₂₂def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₁₂₂₂ : (G₁₂₂.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6]} := by
    rw [hb₁₂₂₂, hb₁₂₁₂]
    exact hcr₁₂₀₂
  have htreeG₁₂₂ : ∀ t : Fin 3,
      (G₁₂₂.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₁₂₂def, ThreeIterState.stepLeaf_region_tree, hG₁₂₁def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₁₂₀ t
  have hq02₁₂₂₂ : (G₁₂₂.trees 2).build.quota [0, 2] = 7 := by
    rw [hb₁₂₂₂, hb₁₂₁₂]
    exact hq02₁₂₀₂
  have hns02₁₂₂₂ : (G₁₂₂.trees 2).build.nextSlot [0, 2] = 7 := by
    rw [hb₁₂₂₂, hb₁₂₁₂]
    exact hns02₁₂₀₂
  -- Step 3: tree 2 at `[0, 2, 7]` (bound 122, value 123).
  have hlab02_2 : (G₁₂₂.trees 2).region.labelAt [0, 2] = 1 := by
    have hat : (G₁₂₂.trees 2).region.tree.atPath [0, 2] = some (e3TripleNodeZeroTwo 2 (by decide)) := by
      rw [htreeG₁₂₂ 2]
      exact bfsTripleInitial_trees_atPath_zero_two hfund 2 (by decide)
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₁₂₂.trees 2).build.quota [0, 2] := by
    rw [hq02₁₂₂₂]
    decide
  have hdes_2 : (G₁₂₂.trees 2).build.IsBfsDesignated [0, 2, 7] := by
    rw [hb₁₂₂₂, hb₁₂₁₂, hb₁₂₀₂]
    exact BuildState.isBfsDesignated_zero_two_seven_of_forty_creates_t2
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
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat02_2 : (G₁₂₂.trees 2).region.tree.atPath [0, 2, 7] =
      some (WTree.node 0 (some (3 * 40 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₁₂₂ 2]
    exact bfsTripleInitial_trees_atPath_zero_two_seven_t2 hfund
  have hfresh_2 : G₁₂₂.bound < 3 * 40 + (2 : Fin 3).val + 1 := by
    rw [hb₁₂₂]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_two_seven_t2_t2
    hG₁₂₂ 2 hcr₁₂₂₂ hns02₁₂₂₂ hq_2 hdes_2 hat02_2 hfresh_2
  set G₁₂₃ := G₁₂₂.stepLeaf 2 [0, 2] (3 * 40 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 40 + (2 : Fin 3).val + 1)) []) hG₁₂₂ hfresh_2 with hG₁₂₃def
  have hG₁₂₃ : G₁₂₃.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₁₂₃ : G₁₂₃.bound = 123 := by
    have h := ThreeIterState.stepLeaf_bound G₁₂₂ 2 [0, 2] (3 * 40 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 40 + (2 : Fin 3).val + 1)) []) hG₁₂₂ hfresh_2
    rw [hb₁₂₂] at h
    exact h
  -- Post-round-41 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₁₂₃ : (G₁₂₃.trees 0).play.entries =
      [(1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 6), (0, 0)] := by
    rw [hG₁₂₃def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₁₂₂def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₁₂₁
  have hunf₁₂₃ : ¬ G₁₂₃.Complete := by
    intro hcomp
    have hunf : (G₁₂₃.trees 0).play.Unfinished :=
      ⟨(1, 19), by rw [hentries₁₂₃]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₁₂₃ : ∀ t : Fin 3,
      (G₁₂₃.trees t).fund = fund ∧
      (G₁₂₃.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₁₂₃def, ThreeIterState.stepLeaf_fund, hG₁₂₂def,
        ThreeIterState.stepLeaf_fund, hG₁₂₁def, ThreeIterState.stepLeaf_fund]
      exact (hpost₁₂₀ t).1
    · rw [hG₁₂₃def, ThreeIterState.stepLeaf_region_tree, hG₁₂₂def,
        ThreeIterState.stepLeaf_region_tree, hG₁₂₁def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₁₂₀ t).2
  -- Post-round-41 build facts, tree 0 (round-41 leaf create at `[1, 0, 8]`).
  have hb₁₂₃₀ : (G₁₂₃.trees 0).build =
      ((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0).create [1, 0] [1, 0, 7] 0).create [1, 0] [1, 0, 8] 0 := by
    have h1 : (G₁₂₃.trees 0).build = (G₁₂₂.trees 0).build := by
      rw [hG₁₂₃def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₁₂₂.trees 0).build = (G₁₂₁.trees 0).build := by
      rw [hG₁₂₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₁₂₁.trees 0).build =
        (G₁₂₀.trees 0).build.create [1, 0] [1, 0, 8] 0 := by
      rw [hG₁₂₁def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns10₁₂₀₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₁₂₀₀]
  have hcr₁₂₃₀ : (G₁₂₃.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 3], [1, 0, 4], [1, 0, 5], [1, 0, 6], [1, 0, 7], [1, 0, 8]} := by
    rw [hb₁₂₃₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))))))))))))))))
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
  have hnsR₁₂₃₀ : (G₁₂₃.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₂₃₀]
  have hqR₁₂₃₀ : (G₁₂₃.trees 0).build.quota [] = 0 := by
    rw [hb₁₂₃₀, ← hb₁₂₀₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 0).build) (p := [1, 0]) (q := [1, 0, 8]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₁₂₀₀
  have hns0₁₂₃₀ : (G₁₂₃.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₂₃₀]
  have hq0₁₂₃₀ : (G₁₂₃.trees 0).build.quota [0] = 0 := by
    rw [hb₁₂₃₀, ← hb₁₂₀₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 0).build) (p := [1, 0]) (q := [1, 0, 8]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₁₂₀₀
  have hns1₁₂₃₀ : (G₁₂₃.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₂₃₀]
  have hq1₁₂₃₀ : (G₁₂₃.trees 0).build.quota [1] = 0 := by
    rw [hb₁₂₃₀, ← hb₁₂₀₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 0).build) (p := [1, 0]) (q := [1, 0, 8]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₁₂₀₀
  have hns00₁₂₃₀ : (G₁₂₃.trees 0).build.nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 0).build [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₂₃₀]
  have hq00₁₂₃₀ : (G₁₂₃.trees 0).build.quota [0, 0] = 0 := by
    rw [hb₁₂₃₀, ← hb₁₂₀₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 0).build) (p := [1, 0]) (q := [1, 0, 8]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₁₂₀₀
  have hns01₁₂₃₀ : (G₁₂₃.trees 0).build.nextSlot [0, 1] = 11 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 0).build [0, 1]) = 11
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₂₃₀]
  have hq01₁₂₃₀ : (G₁₂₃.trees 0).build.quota [0, 1] = 0 := by
    rw [hb₁₂₃₀, ← hb₁₂₀₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 0).build) (p := [1, 0]) (q := [1, 0, 8]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₁₂₀₀
  have hns02₁₂₃₀ : (G₁₂₃.trees 0).build.nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 0).build [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₀]
      decide
    · intro m hm
      omega
  have hq02₁₂₃₀ : (G₁₂₃.trees 0).build.quota [0, 2] = 0 := by
    rw [hb₁₂₃₀, ← hb₁₂₀₀]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 0).build) (p := [1, 0]) (q := [1, 0, 8]) (x := [0, 2]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq02₁₂₀₀
  have hns10₁₂₃₀ : (G₁₂₃.trees 0).build.nextSlot [1, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 0).build [1, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₂₃₀]
  have hq10₁₂₃₀ : (G₁₂₃.trees 0).build.quota [1, 0] = 6 := by
    rw [hb₁₂₃₀, ← hb₁₂₀₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₁₂₀.trees 0).build) (p := [1, 0]) (q := [1, 0, 8]) (qq := 0)
      (by decide)
    rw [h1, hq10₁₂₀₀]
  -- Post-round-41 build facts, tree 1 (round-41 leaf create at `[0, 2, 9]`).
  have hb₁₂₃₁ : (G₁₂₃.trees 1).build =
      ((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0 := by
    have h1 : (G₁₂₃.trees 1).build = (G₁₂₂.trees 1).build := by
      rw [hG₁₂₃def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₁₂₁.trees 1).build = (G₁₂₀.trees 1).build := by
      rw [hG₁₂₁def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₁₂₂.trees 1).build =
        (G₁₂₁.trees 1).build.create [0, 2] [0, 2, 9] 0 := by
      rw [hG₁₂₂def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns02₁₂₁₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₁₂₀₁]
  have hcr₁₂₃₁ : (G₁₂₃.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 2, 9]} := by
    rw [hb₁₂₃₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))))))))))))))))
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
  have hnsR₁₂₃₁ : (G₁₂₃.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₂₃₁]
  have hqR₁₂₃₁ : (G₁₂₃.trees 1).build.quota [] = 0 := by
    rw [hb₁₂₃₁, ← hb₁₂₀₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 1).build) (p := [0, 2]) (q := [0, 2, 9]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₁₂₀₁
  have hns0₁₂₃₁ : (G₁₂₃.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₁₂₃₁]
  have hq0₁₂₃₁ : (G₁₂₃.trees 1).build.quota [0] = 0 := by
    rw [hb₁₂₃₁, ← hb₁₂₀₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 1).build) (p := [0, 2]) (q := [0, 2, 9]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₁₂₀₁
  have hns1₁₂₃₁ : (G₁₂₃.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₂₃₁]
  have hq1₁₂₃₁ : (G₁₂₃.trees 1).build.quota [1] = 0 := by
    rw [hb₁₂₃₁, ← hb₁₂₀₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 1).build) (p := [0, 2]) (q := [0, 2, 9]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₁₂₀₁
  have hns00₁₂₃₁ : (G₁₂₃.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₂₃₁]
  have hq00₁₂₃₁ : (G₁₂₃.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₁₂₃₁, ← hb₁₂₀₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 1).build) (p := [0, 2]) (q := [0, 2, 9]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₁₂₀₁
  have hns01₁₂₃₁ : (G₁₂₃.trees 1).build.nextSlot [0, 1] = 12 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 1).build [0, 1]) = 12
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₂₃₁]
  have hq01₁₂₃₁ : (G₁₂₃.trees 1).build.quota [0, 1] = 0 := by
    rw [hb₁₂₃₁, ← hb₁₂₀₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 1).build) (p := [0, 2]) (q := [0, 2, 9]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₁₂₀₁
  have hns02₁₂₃₁ : (G₁₂₃.trees 1).build.nextSlot [0, 2] = 10 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 1).build [0, 2]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₂₃₁]
  have hq02₁₂₃₁ : (G₁₂₃.trees 1).build.quota [0, 2] = 6 := by
    rw [hb₁₂₃₁, ← hb₁₂₀₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₁₂₀.trees 1).build) (p := [0, 2]) (q := [0, 2, 9]) (qq := 0)
      (by decide)
    rw [h1, hq02₁₂₀₁]
  have hns10₁₂₃₁ : (G₁₂₃.trees 1).build.nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 1).build [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₁]
      decide
    · intro m hm
      omega
  have hq10₁₂₃₁ : (G₁₂₃.trees 1).build.quota [1, 0] = 17 := by
    rw [hb₁₂₃₁, ← hb₁₂₀₁]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 1).build) (p := [0, 2]) (q := [0, 2, 9]) (x := [1, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq10₁₂₀₁
  -- Post-round-41 build facts, tree 2 (round-41 leaf create at `[0, 2, 7]`).
  have hb₁₂₃₂ : (G₁₂₃.trees 2).build =
      ((((((((((((((((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 1] [0, 1, 12] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0 := by
    have h2 : (G₁₂₂.trees 2).build = (G₁₂₁.trees 2).build := by
      rw [hG₁₂₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₁₂₁.trees 2).build = (G₁₂₀.trees 2).build := by
      rw [hG₁₂₁def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₁₂₃.trees 2).build =
        (G₁₂₂.trees 2).build.create [0, 2] [0, 2, 7] 0 := by
      rw [hG₁₂₃def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns02₁₂₂₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₁₂₀₂]
  have hcr₁₂₃₂ : (G₁₂₃.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 12], [0, 2, 0], [0, 2, 1], [0, 2, 2], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7]} := by
    rw [hb₁₂₃₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))))))))))))))))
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
  have hnsR₁₂₃₂ : (G₁₂₃.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₁₂₃₂]
  have hqR₁₂₃₂ : (G₁₂₃.trees 2).build.quota [] = 0 := by
    rw [hb₁₂₃₂, ← hb₁₂₀₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 2).build) (p := [0, 2]) (q := [0, 2, 7]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₁₂₀₂
  have hns0₁₂₃₂ : (G₁₂₃.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₁₂₃₂]
  have hq0₁₂₃₂ : (G₁₂₃.trees 2).build.quota [0] = 0 := by
    rw [hb₁₂₃₂, ← hb₁₂₀₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 2).build) (p := [0, 2]) (q := [0, 2, 7]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₁₂₀₂
  have hns1₁₂₃₂ : (G₁₂₃.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₂₃₂]
  have hq1₁₂₃₂ : (G₁₂₃.trees 2).build.quota [1] = 0 := by
    rw [hb₁₂₃₂, ← hb₁₂₀₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 2).build) (p := [0, 2]) (q := [0, 2, 7]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₁₂₀₂
  have hns00₁₂₃₂ : (G₁₂₃.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₂₃₂]
  have hq00₁₂₃₂ : (G₁₂₃.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₁₂₃₂, ← hb₁₂₀₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 2).build) (p := [0, 2]) (q := [0, 2, 7]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₁₂₀₂
  have hns01₁₂₃₂ : (G₁₂₃.trees 2).build.nextSlot [0, 1] = 13 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 2).build [0, 1]) = 13
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₂₃₂]
  have hq01₁₂₃₂ : (G₁₂₃.trees 2).build.quota [0, 1] = 0 := by
    rw [hb₁₂₃₂, ← hb₁₂₀₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 2).build) (p := [0, 2]) (q := [0, 2, 7]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₁₂₀₂
  have hns02₁₂₃₂ : (G₁₂₃.trees 2).build.nextSlot [0, 2] = 8 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 2).build [0, 2]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₁₂₃₂]
  have hq02₁₂₃₂ : (G₁₂₃.trees 2).build.quota [0, 2] = 6 := by
    rw [hb₁₂₃₂, ← hb₁₂₀₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₁₂₀.trees 2).build) (p := [0, 2]) (q := [0, 2, 7]) (qq := 0)
      (by decide)
    rw [h1, hq02₁₂₀₂]
  have hns10₁₂₃₂ : (G₁₂₃.trees 2).build.nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot (G₁₂₃.trees 2).build [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₁₂₃₂]
      decide
    · intro m hm
      omega
  have hq10₁₂₃₂ : (G₁₂₃.trees 2).build.quota [1, 0] = 22 := by
    rw [hb₁₂₃₂, ← hb₁₂₀₂]
    have h2 := BuildState.create_quota_other
      (B := (G₁₂₀.trees 2).build) (p := [0, 2]) (q := [0, 2, 7]) (x := [1, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq10₁₂₀₂
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁, G₈₄, G₈₇, G₉₀, G₉₃, G₉₆, G₉₉, G₁₀₂, G₁₀₅, G₁₀₈, G₁₁₁, G₁₁₄, G₁₁₇, G₁₂₀, G₁₂₃,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆, hround₂₇, hround₂₈, hround₂₉, hround₃₀, hround₃₁, hround₃₂, hround₃₃, hround₃₄, hround₃₅, hround₃₆, hround₃₇, hround₃₈, hround₃₉, hround₄₀,
    ⟨0, 1, 2, G₁₂₁, G₁₂₂, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₁₂₃, hentries₁₂₃, hunf₁₂₃,
    hb₁₂₃₀, hcr₁₂₃₀, hnsR₁₂₃₀, hqR₁₂₃₀, hns0₁₂₃₀, hq0₁₂₃₀, hns1₁₂₃₀, hq1₁₂₃₀, hns00₁₂₃₀, hq00₁₂₃₀, hns01₁₂₃₀, hq01₁₂₃₀, hns02₁₂₃₀, hq02₁₂₃₀, hns10₁₂₃₀, hq10₁₂₃₀,
    hb₁₂₃₁, hcr₁₂₃₁, hnsR₁₂₃₁, hqR₁₂₃₁, hns0₁₂₃₁, hq0₁₂₃₁, hns1₁₂₃₁, hq1₁₂₃₁, hns00₁₂₃₁, hq00₁₂₃₁, hns01₁₂₃₁, hq01₁₂₃₁, hns02₁₂₃₁, hq02₁₂₃₁, hns10₁₂₃₁, hq10₁₂₃₁,
    hb₁₂₃₂, hcr₁₂₃₂, hnsR₁₂₃₂, hqR₁₂₃₂, hns0₁₂₃₂, hq0₁₂₃₂, hns1₁₂₃₂, hq1₁₂₃₂, hns00₁₂₃₂, hq00₁₂₃₂, hns01₁₂₃₂, hq01₁₂₃₂, hns02₁₂₃₂, hq02₁₂₃₂, hns10₁₂₃₂, hq10₁₂₃₂,
    hpost₁₂₃⟩

end E3FortyFirstRound

end Erdos592
