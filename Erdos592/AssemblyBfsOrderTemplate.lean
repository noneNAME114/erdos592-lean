/-
Erdos592/AssemblyBfsOrderTemplate.lean — generic BFS designation
template lemmas (acceleration, Lewis 2026-12-11): designation and
nextSlot computation from an explicit created-set table. New module
(rather than appending to the frozen AssemblyBfsOrder) so upstream
modules stay frozen; Leaf modules from round 34 import this.
Pilot: Leaf8 round-33 t0 statement, 1544 lines -> 199, heartbeats
3.2M cap -> <=40k, axioms standard three.
-/

import Erdos592.AssemblyBfsOrder

open Ordinal Erdos592

namespace Erdos592

section E3BfsOrder


/-- Generic nextSlot computation from an explicit created-set bound:
if every slot below `k` is created and slot `k` is outside the
explicit superset `C` of `S.created`, the next slot is `k`. -/
theorem BuildState.nextSlot_eq_of_subset {S : BuildState}
    {C : Finset (List ℕ)} {p : List ℕ} {k : ℕ}
    (hsub : S.created ⊆ C)
    (hmem : ∀ j < k, p ++ [j] ∈ S.created)
    (hnot : p ++ [k] ∉ C) :
    S.nextSlot p = k := by
  show Nat.find _ = k
  rw [Nat.find_eq_iff]
  exact ⟨fun hmem' => hnot (hsub hmem'),
    fun m hm hnotmem => hnotmem (hmem m hm)⟩

/-- Generic BFS designation from a table: given an explicit superset
`C` of the created set, a created positive-quota parent `p₀` with
next slot `k₀`, and the per-element minimality check over `C`
(discharged instance-side by `rcases` + the quota/nextSlot table),
`p₀ ++ [k₀]` is BFS-designated. -/
theorem BuildState.isBfsDesignated_of_table {S : BuildState}
    {C : Finset (List ℕ)} {p₀ : List ℕ} {k₀ : ℕ}
    (hsub : S.created ⊆ C) (hp₀ : p₀ ∈ S.created)
    (hq₀ : 0 < S.quota p₀) (hns₀ : S.nextSlot p₀ = k₀)
    (hmin : ∀ p ∈ C, 0 < S.quota p →
      p₀ ++ [k₀] = p ++ [S.nextSlot p] ∨
        BfsLt (p₀ ++ [k₀]) (p ++ [S.nextSlot p])) :
    S.IsBfsDesignated (p₀ ++ [k₀]) := by
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨p₀, hp₀, hq₀, by rw [hns₀]⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, rfl⟩ := hr
    exact hmin p (hsub hp) hqpos


end E3BfsOrder

end Erdos592
