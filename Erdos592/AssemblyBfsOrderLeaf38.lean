/-
Erdos592/AssemblyBfsOrderLeaf38.lean — BFS designation, leaf round 63
(template proofs; frozen after this round).
-/

import Erdos592.Assembly
import Erdos592.AssemblyBfsOrder
import Erdos592.AssemblyBfsOrderTemplate

open Ordinal Erdos592

namespace Erdos592

section E3BfsOrder

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Round-63 designation for tree `0`: after 62 creates, `[1, 1, 15]` is BFS-designated (parent `[1, 1]`, next slot `15`). Template proof via `BuildState.isBfsDesignated_of_table`. -/
theorem BuildState.isBfsDesignated_one_one_fifteen_of_sixty_two_creates_t0 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 2) (hC₁ : C₁ = 7)
    (hC₂ : C₂ = 10) (hC₃ : C₃ = 11) (hC₄ : C₄ = 15) (hC₅ : 15 < C₅)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0).create [1, 0] [1, 0, 7] 0).create [1, 0] [1, 0, 8] 0).create [1, 0] [1, 0, 9] 0).create [1, 0] [1, 0, 10] 0).create [1, 0] [1, 0, 11] 0).create [1, 0] [1, 0, 12] 0).create [1, 0] [1, 0, 13] 0).create [1, 0] [1, 0, 14] 0).create [1, 1] [1, 1, 0] 0).create [1, 1] [1, 1, 1] 0).create [1, 1] [1, 1, 2] 0).create [1, 1] [1, 1, 3] 0).create [1, 1] [1, 1, 4] 0).create [1, 1] [1, 1, 5] 0).create [1, 1] [1, 1, 6] 0).create [1, 1] [1, 1, 7] 0).create [1, 1] [1, 1, 8] 0).create [1, 1] [1, 1, 9] 0).create [1, 1] [1, 1, 10] 0).create [1, 1] [1, 1, 11] 0).create [1, 1] [1, 1, 12] 0).create [1, 1] [1, 1, 13] 0).create [1, 1] [1, 1, 14] 0).IsBfsDesignated [1, 1, 15] := by
  set S := (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0).create [1, 0] [1, 0, 7] 0).create [1, 0] [1, 0, 8] 0).create [1, 0] [1, 0, 9] 0).create [1, 0] [1, 0, 10] 0).create [1, 0] [1, 0, 11] 0).create [1, 0] [1, 0, 12] 0).create [1, 0] [1, 0, 13] 0).create [1, 0] [1, 0, 14] 0).create [1, 1] [1, 1, 0] 0).create [1, 1] [1, 1, 1] 0).create [1, 1] [1, 1, 2] 0).create [1, 1] [1, 1, 3] 0).create [1, 1] [1, 1, 4] 0).create [1, 1] [1, 1, 5] 0).create [1, 1] [1, 1, 6] 0).create [1, 1] [1, 1, 7] 0).create [1, 1] [1, 1, 8] 0).create [1, 1] [1, 1, 9] 0).create [1, 1] [1, 1, 10] 0).create [1, 1] [1, 1, 11] 0).create [1, 1] [1, 1, 12] 0).create [1, 1] [1, 1, 13] 0).create [1, 1] [1, 1, 14] 0 with hSdef
  have hsub : S.created ⊆ {[1, 1, 14], [1, 1, 13], [1, 1, 12], [1, 1, 11], [1, 1, 10], [1, 1, 9], [1, 1, 8], [1, 1, 7], [1, 1, 6], [1, 1, 5], [1, 1, 4], [1, 1, 3], [1, 1, 2], [1, 1, 1], [1, 1, 0], [1, 0, 14], [1, 0, 13], [1, 0, 12], [1, 0, 11], [1, 0, 10], [1, 0, 9], [1, 0, 8], [1, 0, 7], [1, 0, 6], [1, 0, 5], [1, 0, 4], [1, 0, 3], [1, 0, 2], [1, 0, 1], [1, 0, 0], [0, 1, 10], [0, 1, 9], [0, 1, 8], [0, 1, 7], [0, 1, 6], [0, 1, 5], [0, 1, 4], [0, 1, 3], [0, 1, 2], [0, 1, 1], [0, 1, 0], [0, 0, 9], [0, 0, 8], [0, 0, 7], [0, 0, 6], [0, 0, 5], [0, 0, 4], [0, 0, 3], [0, 0, 2], [0, 0, 1], [0, 0, 0], [1, 6], [1, 5], [1, 4], [1, 3], [1, 2], [1, 1], [1, 0], [0, 1], [0, 0], [1], [0], []} := by
    intro p hp
    rw [hSdef] at hp
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_singleton] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hp
  have hq_R : S.quota [] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0 : S.quota [0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1 : S.quota [1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0 : S.quota [0, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1 : S.quota [0, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0 : S.quota [1, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1 : S.quota [1, 1] = C₅ - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_2 : S.quota [1, 2] = C₆ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_3 : S.quota [1, 3] = C₇ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_4 : S.quota [1, 4] = C₈ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_5 : S.quota [1, 5] = C₉ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_6 : S.quota [1, 6] = C₁₀ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_0 : S.quota [0, 0, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_1 : S.quota [0, 0, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_2 : S.quota [0, 0, 2] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_3 : S.quota [0, 0, 3] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_4 : S.quota [0, 0, 4] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_5 : S.quota [0, 0, 5] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_6 : S.quota [0, 0, 6] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_7 : S.quota [0, 0, 7] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_8 : S.quota [0, 0, 8] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_9 : S.quota [0, 0, 9] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_0 : S.quota [0, 1, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_1 : S.quota [0, 1, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_2 : S.quota [0, 1, 2] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_3 : S.quota [0, 1, 3] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_4 : S.quota [0, 1, 4] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_5 : S.quota [0, 1, 5] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_6 : S.quota [0, 1, 6] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_7 : S.quota [0, 1, 7] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_8 : S.quota [0, 1, 8] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_9 : S.quota [0, 1, 9] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_10 : S.quota [0, 1, 10] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_0 : S.quota [1, 0, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_1 : S.quota [1, 0, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_2 : S.quota [1, 0, 2] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_3 : S.quota [1, 0, 3] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_4 : S.quota [1, 0, 4] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_5 : S.quota [1, 0, 5] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_6 : S.quota [1, 0, 6] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_7 : S.quota [1, 0, 7] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_8 : S.quota [1, 0, 8] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_9 : S.quota [1, 0, 9] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_10 : S.quota [1, 0, 10] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_11 : S.quota [1, 0, 11] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_12 : S.quota [1, 0, 12] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_13 : S.quota [1, 0, 13] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_14 : S.quota [1, 0, 14] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_0 : S.quota [1, 1, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_1 : S.quota [1, 1, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_2 : S.quota [1, 1, 2] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_3 : S.quota [1, 1, 3] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_4 : S.quota [1, 1, 4] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_5 : S.quota [1, 1, 5] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_6 : S.quota [1, 1, 6] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_7 : S.quota [1, 1, 7] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_8 : S.quota [1, 1, 8] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_9 : S.quota [1, 1, 9] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_10 : S.quota [1, 1, 10] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_11 : S.quota [1, 1, 11] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_12 : S.quota [1, 1, 12] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_13 : S.quota [1, 1, 13] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1_14 : S.quota [1, 1, 14] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hns_0_0 : S.nextSlot [0, 0] = 10 :=
    S.nextSlot_eq_of_subset hsub (by
      intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
      rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [hSdef, BuildState.create_mem_created, hcreated]) (by decide)
  have hns_0_1 : S.nextSlot [0, 1] = 11 :=
    S.nextSlot_eq_of_subset hsub (by
      intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
      rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [hSdef, BuildState.create_mem_created, hcreated]) (by decide)
  have hns_1_0 : S.nextSlot [1, 0] = 15 :=
    S.nextSlot_eq_of_subset hsub (by
      intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
      rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [hSdef, BuildState.create_mem_created, hcreated]) (by decide)
  have hns_1_1 : S.nextSlot [1, 1] = 15 :=
    S.nextSlot_eq_of_subset hsub (by
      intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
      rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [hSdef, BuildState.create_mem_created, hcreated]) (by decide)
  have hns_1_2 : S.nextSlot [1, 2] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  have hns_1_3 : S.nextSlot [1, 3] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  have hns_1_4 : S.nextSlot [1, 4] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  have hns_1_5 : S.nextSlot [1, 5] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  have hns_1_6 : S.nextSlot [1, 6] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  refine S.isBfsDesignated_of_table hsub ?_ ?_ hns_1_1 ?_
  · rw [hSdef]
    simp only [BuildState.create_mem_created, Finset.mem_singleton,
      eq_self_iff_true, or_true, true_or]
  · rw [hq_1_1]; omega
  · intro p hpC hqpos
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpC
    rcases hpC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; omega)
      | exact Or.inl (by rw [hns_1_1])
      | (refine Or.inr ?_; rw [hns_0_0]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_0_1]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_0]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_2]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_3]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_4]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_5]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_6]; exact Or.inr ⟨rfl, by decide⟩)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Round-63 designation for tree `1`: after 62 creates, `[1, 0, 15]` is BFS-designated (parent `[1, 0]`, next slot `15`). Template proof via `BuildState.isBfsDesignated_of_table`. -/
theorem BuildState.isBfsDesignated_one_zero_fifteen_of_sixty_two_creates_t1 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 3) (hC₁ : C₁ = 6)
    (hC₂ : C₂ = 8) (hC₃ : C₃ = 12) (hC₄ : C₄ = 16) (hC₅ : 15 < C₅)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 2] [0, 2, 14] 0).create [0, 2] [0, 2, 15] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0).create [1, 0] [1, 0, 7] 0).create [1, 0] [1, 0, 8] 0).create [1, 0] [1, 0, 9] 0).create [1, 0] [1, 0, 10] 0).create [1, 0] [1, 0, 11] 0).create [1, 0] [1, 0, 12] 0).create [1, 0] [1, 0, 13] 0).create [1, 0] [1, 0, 14] 0).IsBfsDesignated [1, 0, 15] := by
  set S := (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 2] [0, 2, 14] 0).create [0, 2] [0, 2, 15] 0).create [1, 0] [1, 0, 0] 0).create [1, 0] [1, 0, 1] 0).create [1, 0] [1, 0, 2] 0).create [1, 0] [1, 0, 3] 0).create [1, 0] [1, 0, 4] 0).create [1, 0] [1, 0, 5] 0).create [1, 0] [1, 0, 6] 0).create [1, 0] [1, 0, 7] 0).create [1, 0] [1, 0, 8] 0).create [1, 0] [1, 0, 9] 0).create [1, 0] [1, 0, 10] 0).create [1, 0] [1, 0, 11] 0).create [1, 0] [1, 0, 12] 0).create [1, 0] [1, 0, 13] 0).create [1, 0] [1, 0, 14] 0 with hSdef
  have hsub : S.created ⊆ {[1, 0, 14], [1, 0, 13], [1, 0, 12], [1, 0, 11], [1, 0, 10], [1, 0, 9], [1, 0, 8], [1, 0, 7], [1, 0, 6], [1, 0, 5], [1, 0, 4], [1, 0, 3], [1, 0, 2], [1, 0, 1], [1, 0, 0], [0, 2, 15], [0, 2, 14], [0, 2, 13], [0, 2, 12], [0, 2, 11], [0, 2, 10], [0, 2, 9], [0, 2, 8], [0, 2, 7], [0, 2, 6], [0, 2, 5], [0, 2, 4], [0, 2, 3], [0, 2, 2], [0, 2, 1], [0, 2, 0], [0, 1, 11], [0, 1, 10], [0, 1, 9], [0, 1, 8], [0, 1, 7], [0, 1, 6], [0, 1, 5], [0, 1, 4], [0, 1, 3], [0, 1, 2], [0, 1, 1], [0, 1, 0], [0, 0, 7], [0, 0, 6], [0, 0, 5], [0, 0, 4], [0, 0, 3], [0, 0, 2], [0, 0, 1], [0, 0, 0], [1, 5], [1, 4], [1, 3], [1, 2], [1, 1], [1, 0], [0, 2], [0, 1], [0, 0], [1], [0], []} := by
    intro p hp
    rw [hSdef] at hp
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_singleton] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hp
  have hq_R : S.quota [] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0 : S.quota [0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1 : S.quota [1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0 : S.quota [0, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1 : S.quota [0, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2 : S.quota [0, 2] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0 : S.quota [1, 0] = C₅ - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1 : S.quota [1, 1] = C₆ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_2 : S.quota [1, 2] = C₇ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_3 : S.quota [1, 3] = C₈ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_4 : S.quota [1, 4] = C₉ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_5 : S.quota [1, 5] = C₁₀ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_0 : S.quota [0, 0, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_1 : S.quota [0, 0, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_2 : S.quota [0, 0, 2] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_3 : S.quota [0, 0, 3] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_4 : S.quota [0, 0, 4] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_5 : S.quota [0, 0, 5] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_6 : S.quota [0, 0, 6] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_7 : S.quota [0, 0, 7] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_0 : S.quota [0, 1, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_1 : S.quota [0, 1, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_2 : S.quota [0, 1, 2] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_3 : S.quota [0, 1, 3] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_4 : S.quota [0, 1, 4] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_5 : S.quota [0, 1, 5] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_6 : S.quota [0, 1, 6] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_7 : S.quota [0, 1, 7] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_8 : S.quota [0, 1, 8] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_9 : S.quota [0, 1, 9] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_10 : S.quota [0, 1, 10] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_11 : S.quota [0, 1, 11] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_0 : S.quota [0, 2, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_1 : S.quota [0, 2, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_2 : S.quota [0, 2, 2] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_3 : S.quota [0, 2, 3] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_4 : S.quota [0, 2, 4] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_5 : S.quota [0, 2, 5] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_6 : S.quota [0, 2, 6] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_7 : S.quota [0, 2, 7] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_8 : S.quota [0, 2, 8] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_9 : S.quota [0, 2, 9] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_10 : S.quota [0, 2, 10] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_11 : S.quota [0, 2, 11] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_12 : S.quota [0, 2, 12] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_13 : S.quota [0, 2, 13] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_14 : S.quota [0, 2, 14] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_15 : S.quota [0, 2, 15] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_0 : S.quota [1, 0, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_1 : S.quota [1, 0, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_2 : S.quota [1, 0, 2] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_3 : S.quota [1, 0, 3] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_4 : S.quota [1, 0, 4] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_5 : S.quota [1, 0, 5] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_6 : S.quota [1, 0, 6] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_7 : S.quota [1, 0, 7] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_8 : S.quota [1, 0, 8] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_9 : S.quota [1, 0, 9] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_10 : S.quota [1, 0, 10] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_11 : S.quota [1, 0, 11] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_12 : S.quota [1, 0, 12] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_13 : S.quota [1, 0, 13] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0_14 : S.quota [1, 0, 14] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hns_0_0 : S.nextSlot [0, 0] = 8 :=
    S.nextSlot_eq_of_subset hsub (by
      intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [hSdef, BuildState.create_mem_created, hcreated]) (by decide)
  have hns_0_1 : S.nextSlot [0, 1] = 12 :=
    S.nextSlot_eq_of_subset hsub (by
      intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
      rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [hSdef, BuildState.create_mem_created, hcreated]) (by decide)
  have hns_0_2 : S.nextSlot [0, 2] = 16 :=
    S.nextSlot_eq_of_subset hsub (by
      intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
      rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [hSdef, BuildState.create_mem_created, hcreated]) (by decide)
  have hns_1_0 : S.nextSlot [1, 0] = 15 :=
    S.nextSlot_eq_of_subset hsub (by
      intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
      rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [hSdef, BuildState.create_mem_created, hcreated]) (by decide)
  have hns_1_1 : S.nextSlot [1, 1] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  have hns_1_2 : S.nextSlot [1, 2] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  have hns_1_3 : S.nextSlot [1, 3] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  have hns_1_4 : S.nextSlot [1, 4] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  have hns_1_5 : S.nextSlot [1, 5] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  refine S.isBfsDesignated_of_table hsub ?_ ?_ hns_1_0 ?_
  · rw [hSdef]
    simp only [BuildState.create_mem_created, Finset.mem_singleton,
      eq_self_iff_true, or_true, true_or]
  · rw [hq_1_0]; omega
  · intro p hpC hqpos
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpC
    rcases hpC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; omega)
      | exact Or.inl (by rw [hns_1_0])
      | (refine Or.inr ?_; rw [hns_0_0]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_0_1]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_0_2]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_1]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_2]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_3]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_4]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_5]; exact Or.inr ⟨rfl, by decide⟩)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Round-63 designation for tree `2`: after 62 creates, `[0, 3, 15]` is BFS-designated (parent `[0, 3]`, next slot `15`). Template proof via `BuildState.isBfsDesignated_of_table`. -/
theorem BuildState.isBfsDesignated_zero_three_fifteen_of_sixty_two_creates_t2 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 4) (hC₁ : C₁ = 5)
    (hC₂ : C₂ = 9) (hC₃ : C₃ = 13) (hC₄ : C₄ = 14) (hC₅ : 15 < C₅)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 1] [0, 1, 12] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 3] [0, 3, 0] 0).create [0, 3] [0, 3, 1] 0).create [0, 3] [0, 3, 2] 0).create [0, 3] [0, 3, 3] 0).create [0, 3] [0, 3, 4] 0).create [0, 3] [0, 3, 5] 0).create [0, 3] [0, 3, 6] 0).create [0, 3] [0, 3, 7] 0).create [0, 3] [0, 3, 8] 0).create [0, 3] [0, 3, 9] 0).create [0, 3] [0, 3, 10] 0).create [0, 3] [0, 3, 11] 0).create [0, 3] [0, 3, 12] 0).create [0, 3] [0, 3, 13] 0).create [0, 3] [0, 3, 14] 0).IsBfsDesignated [0, 3, 15] := by
  set S := (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0).create [0, 1] [0, 1, 8] 0).create [0, 1] [0, 1, 9] 0).create [0, 1] [0, 1, 10] 0).create [0, 1] [0, 1, 11] 0).create [0, 1] [0, 1, 12] 0).create [0, 2] [0, 2, 0] 0).create [0, 2] [0, 2, 1] 0).create [0, 2] [0, 2, 2] 0).create [0, 2] [0, 2, 3] 0).create [0, 2] [0, 2, 4] 0).create [0, 2] [0, 2, 5] 0).create [0, 2] [0, 2, 6] 0).create [0, 2] [0, 2, 7] 0).create [0, 2] [0, 2, 8] 0).create [0, 2] [0, 2, 9] 0).create [0, 2] [0, 2, 10] 0).create [0, 2] [0, 2, 11] 0).create [0, 2] [0, 2, 12] 0).create [0, 2] [0, 2, 13] 0).create [0, 3] [0, 3, 0] 0).create [0, 3] [0, 3, 1] 0).create [0, 3] [0, 3, 2] 0).create [0, 3] [0, 3, 3] 0).create [0, 3] [0, 3, 4] 0).create [0, 3] [0, 3, 5] 0).create [0, 3] [0, 3, 6] 0).create [0, 3] [0, 3, 7] 0).create [0, 3] [0, 3, 8] 0).create [0, 3] [0, 3, 9] 0).create [0, 3] [0, 3, 10] 0).create [0, 3] [0, 3, 11] 0).create [0, 3] [0, 3, 12] 0).create [0, 3] [0, 3, 13] 0).create [0, 3] [0, 3, 14] 0 with hSdef
  have hsub : S.created ⊆ {[0, 3, 14], [0, 3, 13], [0, 3, 12], [0, 3, 11], [0, 3, 10], [0, 3, 9], [0, 3, 8], [0, 3, 7], [0, 3, 6], [0, 3, 5], [0, 3, 4], [0, 3, 3], [0, 3, 2], [0, 3, 1], [0, 3, 0], [0, 2, 13], [0, 2, 12], [0, 2, 11], [0, 2, 10], [0, 2, 9], [0, 2, 8], [0, 2, 7], [0, 2, 6], [0, 2, 5], [0, 2, 4], [0, 2, 3], [0, 2, 2], [0, 2, 1], [0, 2, 0], [0, 1, 12], [0, 1, 11], [0, 1, 10], [0, 1, 9], [0, 1, 8], [0, 1, 7], [0, 1, 6], [0, 1, 5], [0, 1, 4], [0, 1, 3], [0, 1, 2], [0, 1, 1], [0, 1, 0], [0, 0, 8], [0, 0, 7], [0, 0, 6], [0, 0, 5], [0, 0, 4], [0, 0, 3], [0, 0, 2], [0, 0, 1], [0, 0, 0], [1, 4], [1, 3], [1, 2], [1, 1], [1, 0], [0, 3], [0, 2], [0, 1], [0, 0], [1], [0], []} := by
    intro p hp
    rw [hSdef] at hp
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_singleton] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hp
  have hq_R : S.quota [] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0 : S.quota [0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1 : S.quota [1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0 : S.quota [0, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1 : S.quota [0, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2 : S.quota [0, 2] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3 : S.quota [0, 3] = C₅ - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_0 : S.quota [1, 0] = C₆ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_1 : S.quota [1, 1] = C₇ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_2 : S.quota [1, 2] = C₈ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_3 : S.quota [1, 3] = C₉ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_1_4 : S.quota [1, 4] = C₁₀ := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_0 : S.quota [0, 0, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_1 : S.quota [0, 0, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_2 : S.quota [0, 0, 2] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_3 : S.quota [0, 0, 3] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_4 : S.quota [0, 0, 4] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_5 : S.quota [0, 0, 5] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_6 : S.quota [0, 0, 6] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_7 : S.quota [0, 0, 7] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_0_8 : S.quota [0, 0, 8] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_0 : S.quota [0, 1, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_1 : S.quota [0, 1, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_2 : S.quota [0, 1, 2] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_3 : S.quota [0, 1, 3] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_4 : S.quota [0, 1, 4] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_5 : S.quota [0, 1, 5] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_6 : S.quota [0, 1, 6] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_7 : S.quota [0, 1, 7] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_8 : S.quota [0, 1, 8] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_9 : S.quota [0, 1, 9] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_10 : S.quota [0, 1, 10] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_11 : S.quota [0, 1, 11] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_1_12 : S.quota [0, 1, 12] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_0 : S.quota [0, 2, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_1 : S.quota [0, 2, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_2 : S.quota [0, 2, 2] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_3 : S.quota [0, 2, 3] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_4 : S.quota [0, 2, 4] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_5 : S.quota [0, 2, 5] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_6 : S.quota [0, 2, 6] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_7 : S.quota [0, 2, 7] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_8 : S.quota [0, 2, 8] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_9 : S.quota [0, 2, 9] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_10 : S.quota [0, 2, 10] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_11 : S.quota [0, 2, 11] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_12 : S.quota [0, 2, 12] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_2_13 : S.quota [0, 2, 13] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_0 : S.quota [0, 3, 0] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_1 : S.quota [0, 3, 1] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_2 : S.quota [0, 3, 2] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_3 : S.quota [0, 3, 3] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_4 : S.quota [0, 3, 4] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_5 : S.quota [0, 3, 5] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_6 : S.quota [0, 3, 6] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_7 : S.quota [0, 3, 7] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_8 : S.quota [0, 3, 8] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_9 : S.quota [0, 3, 9] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_10 : S.quota [0, 3, 10] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_11 : S.quota [0, 3, 11] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_12 : S.quota [0, 3, 12] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_13 : S.quota [0, 3, 13] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hq_0_3_14 : S.quota [0, 3, 14] = 0 := by
    rw [hSdef]
    simp (config := { decide := true }) only [BuildState.create_quota_parent,
      BuildState.create_quota_new, BuildState.create_quota_other, hC₀, hC₁, hC₂, hC₃, hC₄, hq]
  have hns_0_0 : S.nextSlot [0, 0] = 9 :=
    S.nextSlot_eq_of_subset hsub (by
      intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [hSdef, BuildState.create_mem_created, hcreated]) (by decide)
  have hns_0_1 : S.nextSlot [0, 1] = 13 :=
    S.nextSlot_eq_of_subset hsub (by
      intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
      rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [hSdef, BuildState.create_mem_created, hcreated]) (by decide)
  have hns_0_2 : S.nextSlot [0, 2] = 14 :=
    S.nextSlot_eq_of_subset hsub (by
      intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
      rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [hSdef, BuildState.create_mem_created, hcreated]) (by decide)
  have hns_0_3 : S.nextSlot [0, 3] = 15 :=
    S.nextSlot_eq_of_subset hsub (by
      intro j hj
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
      rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [hSdef, BuildState.create_mem_created, hcreated]) (by decide)
  have hns_1_0 : S.nextSlot [1, 0] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  have hns_1_1 : S.nextSlot [1, 1] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  have hns_1_2 : S.nextSlot [1, 2] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  have hns_1_3 : S.nextSlot [1, 3] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  have hns_1_4 : S.nextSlot [1, 4] = 0 :=
    S.nextSlot_eq_of_subset hsub (fun j hj => by omega) (by decide)
  refine S.isBfsDesignated_of_table hsub ?_ ?_ hns_0_3 ?_
  · rw [hSdef]
    simp only [BuildState.create_mem_created, Finset.mem_singleton,
      eq_self_iff_true, or_true, true_or]
  · rw [hq_0_3]; omega
  · intro p hpC hqpos
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpC
    rcases hpC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; omega)
      | exact Or.inl (by rw [hns_0_3])
      | (refine Or.inr ?_; rw [hns_0_0]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_0_1]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_0_2]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_0]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_1]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_2]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_3]; exact Or.inr ⟨rfl, by decide⟩)
      | (refine Or.inr ?_; rw [hns_1_4]; exact Or.inr ⟨rfl, by decide⟩)

end E3BfsOrder

end Erdos592
