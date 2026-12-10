/-
Erdos592/AssemblyBfsOrderLeaf2.lean — BFS designated-position order, leaf rounds 22+.

Split out of `Erdos592/AssemblyBfsOrderLeaf.lean` on 2026-12-10: the Leaf
module (13,093 lines, leaf rounds 18–24) OOM-killed the VM cell on its own
(Lean 137 at ~5.3 GB RSS), so it is split at the round-21/22 boundary.
The split is purely organisational — no statement changes, no new
declarations, no reordering. Contents: `E3BfsOrder` (the
`BuildState.isBfsDesignated_*` lemmas for leaf rounds 22 and later).
Leaf-round stage B (designation) for rounds 22+ lands here; rounds 18–21
stay in `Erdos592/AssemblyBfsOrderLeaf.lean`; earlier designations in
`Erdos592/AssemblyBfsOrder.lean`; stage A (API) in
`Erdos592/Assembly.lean`; stages C/D in `Erdos592/AssemblyRounds.lean`.
-/

import Erdos592.Assembly
import Erdos592.AssemblyBfsOrder

open Ordinal Erdos592

namespace Erdos592

section E3BfsOrder

/-- After twenty-one creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 6]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, ..., `[0, 0] -> [0, 0, 8]` and `[0, 0] -> [0, 0, 9]`), with `C₀ = 2` and `C₁ = 7` -- so tree `0`'s quotas at `[0]` and `[1]` are spent, `quota [0, 0] = C₂ - 10 = 0` (so `[0, 0, 10]` is NOT pending), and `quota [0, 1] = C₃ > 0` with `nextSlot [0, 1] = 0` -- `[0, 1, 0]` is the BFS-designated position: it is lex-first among the remaining next slots (`[0, 2, 0]`, `[1, 0, 0]`, ...). This is the round-22 designation for tree `0`. -/
theorem BuildState.isBfsDesignated_zero_one_zero_of_twenty_one_creates_t0 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 2) (hC₁ : C₁ = 7)
    (hC₂ : C₂ = 10) (hC₃ : 0 < C₃)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).IsBfsDesignated [0, 1, 0] := by
  have hcr : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))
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
  have hqR : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [] = 0 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (x := []) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (x := []) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (x := []) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := []) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := []) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := []) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := []) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := []) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := []) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := []) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := []) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := []) (qq := 0) (by decide) (by decide)
    rw [hq] at h1
    rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0] = C₀ - 2 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (x := [0]) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (x := [0]) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (x := [0]) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0]) (qq := 0) (by decide) (by decide)
    rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [1] = C₁ - 7 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (qq := C₆) (by simp)
    have h7 := BuildState.create_quota_parent
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (qq := C₈) (by simp)
    have h9 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (qq := C₉) (by simp)
    have h10 := BuildState.create_quota_parent
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (qq := C₁₀) (by simp)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [1]) (qq := 0) (by decide) (by decide)
    rw [h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0, 0] = C₂ - 10 := by
    have h1 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).quota [0, 0] = C₂ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [0, 0]) (qq := C₃) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (x := [0, 0]) (qq := C₄) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄)
      (p := [1]) (q := [1, 1]) (x := [0, 0]) (qq := C₅) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (x := [0, 0]) (qq := C₆) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (x := [0, 0]) (qq := C₇) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (x := [0, 0]) (qq := C₈) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (x := [0, 0]) (qq := C₉) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (x := [0, 0]) (qq := C₁₀) (by decide) (by decide)
    have h10 := BuildState.create_quota_parent
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (qq := 0) (by simp)
    have h11 := BuildState.create_quota_parent
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (qq := 0) (by simp)
    have h12 := BuildState.create_quota_parent
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (qq := 0) (by simp)
    have h13 := BuildState.create_quota_parent
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (qq := 0) (by simp)
    have h14 := BuildState.create_quota_parent
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (qq := 0) (by simp)
    have h15 := BuildState.create_quota_parent
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (qq := 0) (by simp)
    have h16 := BuildState.create_quota_parent
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (qq := 0) (by simp)
    have h17 := BuildState.create_quota_parent
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (qq := 0) (by simp)
    have h18 := BuildState.create_quota_parent
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (qq := 0) (by simp)
    have h19 := BuildState.create_quota_parent
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (qq := 0) (by simp)
    rw [h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq01 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0, 1] = C₃ := by
    have h1 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).quota [0, 1] = C₃ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (x := [0, 1]) (qq := C₄) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄)
      (p := [1]) (q := [1, 1]) (x := [0, 1]) (qq := C₅) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (x := [0, 1]) (qq := C₆) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (x := [0, 1]) (qq := C₇) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (x := [0, 1]) (qq := C₈) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (x := [0, 1]) (qq := C₉) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (x := [0, 1]) (qq := C₁₀) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    rw [h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₀ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₁ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₂ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₃ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0, 0, 3] = 0 := by
    have h1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    rw [h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₄ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0, 0, 4] = 0 := by
    have h1 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 4] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    rw [h6, h5, h4, h3, h2]
    exact h1
  have hq00₅ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0, 0, 5] = 0 := by
    have h1 : (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).quota [0, 0, 5] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    rw [h5, h4, h3, h2]
    exact h1
  have hq00₆ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0, 0, 6] = 0 := by
    have h1 : ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).quota [0, 0, 6] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    rw [h4, h3, h2]
    exact h1
  have hq00₇ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0, 0, 7] = 0 := by
    have h1 : (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).quota [0, 0, 7] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq00₈ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0, 0, 8] = 0 := by
    have h1 : ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).quota [0, 0, 8] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 8]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq00₉ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0, 0, 9] = 0 := by
    exact BuildState.create_quota_new
  have hns00 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0) [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns16 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).nextSlot [1, 6] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0) [1, 6]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 1], by rw [hcr]; simp, by rw [hq01]; omega, by rw [hns01]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · rw [hq00, hC₂] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns01]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns14]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns15]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns16]
      exact Or.inr ⟨rfl, by decide⟩
    · rw [hq00₀] at hqpos
      omega
    · rw [hq00₁] at hqpos
      omega
    · rw [hq00₂] at hqpos
      omega
    · rw [hq00₃] at hqpos
      omega
    · rw [hq00₄] at hqpos
      omega
    · rw [hq00₅] at hqpos
      omega
    · rw [hq00₆] at hqpos
      omega
    · rw [hq00₇] at hqpos
      omega
    · rw [hq00₈] at hqpos
      omega
    · rw [hq00₉] at hqpos
      omega

/-- After twenty-one creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 5]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, ..., `[0, 0] -> [0, 0, 7]`, `[0, 1] -> [0, 1, 0]` and `[0, 1] -> [0, 1, 1]`), with `C₀ = 3` and `C₁ = 6` -- so tree `1`'s quotas at `[0]` and `[1]` are spent, `quota [0, 0] = C₂ - 8 = 0` (so `[0, 0, 9]` is NOT pending), and `quota [0, 1] = C₃ - 2 > 0` with `nextSlot [0, 1] = 2` -- `[0, 1, 2]` is the BFS-designated position: it is lex-first among the remaining next slots (`[0, 2, 0]`, `[1, 0, 0]`, ...). This is the round-22 designation for tree `1`. -/
theorem BuildState.isBfsDesignated_zero_one_two_of_twenty_one_creates_t1 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 3) (hC₁ : C₁ = 6)
    (hC₂ : C₂ = 8) (hC₃ : 2 < C₃)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).IsBfsDesignated [0, 1, 2] := by
  have hcr : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))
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
  have hqR : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [] = 0 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (x := []) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (x := []) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (x := []) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := []) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := []) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := []) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := []) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := []) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := []) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := []) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := []) (qq := 0) (by decide) (by decide)
    rw [hq] at h1
    rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0] = C₀ - 3 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (x := [0]) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (x := [0]) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (x := [0]) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [1] = C₁ - 6 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (qq := C₆) (by simp)
    have h7 := BuildState.create_quota_parent
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (qq := C₈) (by simp)
    have h9 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (qq := C₉) (by simp)
    have h10 := BuildState.create_quota_parent
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (qq := C₁₀) (by simp)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    rw [h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0] = C₂ - 8 := by
    have h1 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).quota [0, 0] = C₂ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [0, 0]) (qq := C₃) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [0, 0]) (qq := C₄) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [1]) (q := [1, 0]) (x := [0, 0]) (qq := C₅) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (x := [0, 0]) (qq := C₆) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (x := [0, 0]) (qq := C₇) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (x := [0, 0]) (qq := C₈) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (x := [0, 0]) (qq := C₉) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (x := [0, 0]) (qq := C₁₀) (by decide) (by decide)
    have h10 := BuildState.create_quota_parent
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (qq := 0) (by simp)
    have h11 := BuildState.create_quota_parent
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (qq := 0) (by simp)
    have h12 := BuildState.create_quota_parent
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (qq := 0) (by simp)
    have h13 := BuildState.create_quota_parent
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (qq := 0) (by simp)
    have h14 := BuildState.create_quota_parent
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (qq := 0) (by simp)
    have h15 := BuildState.create_quota_parent
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (qq := 0) (by simp)
    have h16 := BuildState.create_quota_parent
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (qq := 0) (by simp)
    have h17 := BuildState.create_quota_parent
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (qq := 0) (by simp)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    rw [h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq01 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 1] = C₃ - 2 := by
    have h1 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).quota [0, 1] = C₃ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [0, 1]) (qq := C₄) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [1]) (q := [1, 0]) (x := [0, 1]) (qq := C₅) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (x := [0, 1]) (qq := C₆) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (x := [0, 1]) (qq := C₇) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (x := [0, 1]) (qq := C₈) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (x := [0, 1]) (qq := C₉) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (x := [0, 1]) (qq := C₁₀) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_parent
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (qq := 0) (by simp)
    have h18 := BuildState.create_quota_parent
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (qq := 0) (by simp)
    rw [h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00₀ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₁ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₂ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₃ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 3] = 0 := by
    have h1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    rw [h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₄ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 4] = 0 := by
    have h1 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 4] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    rw [h6, h5, h4, h3, h2]
    exact h1
  have hq00₅ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 5] = 0 := by
    have h1 : (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).quota [0, 0, 5] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    rw [h5, h4, h3, h2]
    exact h1
  have hq00₆ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 6] = 0 := by
    have h1 : ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).quota [0, 0, 6] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    rw [h4, h3, h2]
    exact h1
  have hq00₇ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 7] = 0 := by
    have h1 : (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).quota [0, 0, 7] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq01₀ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 1, 0] = 0 := by
    have h1 : ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).quota [0, 1, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 1, 0]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq01₁ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 1, 1] = 0 := by
    exact BuildState.create_quota_new
  have hns00 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [0, 1] = 2 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [0, 1]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp [hcr]
  have hns02 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 1], by rw [hcr]; simp, by rw [hq01]; omega, by rw [hns01]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · rw [hq00, hC₂] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns01]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns02]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns14]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns15]
      exact Or.inr ⟨rfl, by decide⟩
    · rw [hq00₀] at hqpos
      omega
    · rw [hq00₁] at hqpos
      omega
    · rw [hq00₂] at hqpos
      omega
    · rw [hq00₃] at hqpos
      omega
    · rw [hq00₄] at hqpos
      omega
    · rw [hq00₅] at hqpos
      omega
    · rw [hq00₆] at hqpos
      omega
    · rw [hq00₇] at hqpos
      omega
    · rw [hq01₀] at hqpos
      omega
    · rw [hq01₁] at hqpos
      omega

/-- After twenty-one creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 4]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, ..., `[0, 0] -> [0, 0, 7]`, `[0, 0] -> [0, 0, 8]` and `[0, 1] -> [0, 1, 0]`), with `C₀ = 4` and `C₁ = 5` -- so tree `2`'s quotas at `[0]` and `[1]` are spent, `quota [0, 0] = C₂ - 9 = 0` (so `[0, 0, 9]` is NOT pending), and `quota [0, 1] = C₃ - 1 > 0` with `nextSlot [0, 1] = 1` -- `[0, 1, 1]` is the BFS-designated position: it is lex-first among the remaining next slots (`[0, 2, 0]`, `[1, 0, 0]`, ...). This is the round-22 designation for tree `2`. -/
theorem BuildState.isBfsDesignated_zero_one_one_of_twenty_one_creates_t2 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 4) (hC₁ : C₁ = 5)
    (hC₂ : C₂ = 9) (hC₃ : 1 < C₃)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).IsBfsDesignated [0, 1, 1] := by
  have hcr : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))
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
  have hqR : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [] = 0 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (x := []) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (x := []) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := []) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := []) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := []) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := []) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := []) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := []) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := []) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := []) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := []) (qq := 0) (by decide) (by decide)
    rw [hq] at h1
    rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0] = C₀ - 4 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (x := [0]) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (x := [0]) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [1] = C₁ - 5 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (qq := C₆) (by simp)
    have h7 := BuildState.create_quota_parent
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (qq := C₈) (by simp)
    have h9 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (qq := C₉) (by simp)
    have h10 := BuildState.create_quota_parent
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (qq := C₁₀) (by simp)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    rw [h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0] = C₂ - 9 := by
    have h1 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).quota [0, 0] = C₂ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [0, 0]) (qq := C₃) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [0, 0]) (qq := C₄) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [0]) (q := [0, 3]) (x := [0, 0]) (qq := C₅) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (x := [0, 0]) (qq := C₆) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (x := [0, 0]) (qq := C₇) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (x := [0, 0]) (qq := C₈) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (x := [0, 0]) (qq := C₉) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (x := [0, 0]) (qq := C₁₀) (by decide) (by decide)
    have h10 := BuildState.create_quota_parent
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (qq := 0) (by simp)
    have h11 := BuildState.create_quota_parent
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (qq := 0) (by simp)
    have h12 := BuildState.create_quota_parent
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (qq := 0) (by simp)
    have h13 := BuildState.create_quota_parent
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (qq := 0) (by simp)
    have h14 := BuildState.create_quota_parent
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (qq := 0) (by simp)
    have h15 := BuildState.create_quota_parent
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (qq := 0) (by simp)
    have h16 := BuildState.create_quota_parent
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (qq := 0) (by simp)
    have h17 := BuildState.create_quota_parent
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (qq := 0) (by simp)
    have h18 := BuildState.create_quota_parent
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (qq := 0) (by simp)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    rw [h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq01 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0, 1] = C₃ - 1 := by
    have h1 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).quota [0, 1] = C₃ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [0, 1]) (qq := C₄) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [0]) (q := [0, 3]) (x := [0, 1]) (qq := C₅) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (x := [0, 1]) (qq := C₆) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (x := [0, 1]) (qq := C₇) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (x := [0, 1]) (qq := C₈) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (x := [0, 1]) (qq := C₉) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (x := [0, 1]) (qq := C₁₀) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_parent
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (qq := 0) (by simp)
    rw [h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq00₀ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₁ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₂ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₃ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 3] = 0 := by
    have h1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    rw [h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₄ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 4] = 0 := by
    have h1 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 4] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    rw [h6, h5, h4, h3, h2]
    exact h1
  have hq00₅ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 5] = 0 := by
    have h1 : (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).quota [0, 0, 5] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    rw [h5, h4, h3, h2]
    exact h1
  have hq00₆ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 6] = 0 := by
    have h1 : ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).quota [0, 0, 6] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    rw [h4, h3, h2]
    exact h1
  have hq00₇ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 7] = 0 := by
    have h1 : (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).quota [0, 0, 7] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq00₈ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 8] = 0 := by
    have h1 : ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).quota [0, 0, 8] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 8]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq01₀ : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0, 1, 0] = 0 := by
    exact BuildState.create_quota_new
  have hns00 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0) [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).nextSlot [0, 1] = 1 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0) [0, 1]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 by omega) with rfl <;> simp [hcr]
  have hns02 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns03 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0) [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 1], by rw [hcr]; simp, by rw [hq01]; omega, by rw [hns01]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · rw [hq00, hC₂] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns01]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns02]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns03]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns14]
      exact Or.inr ⟨rfl, by decide⟩
    · rw [hq00₀] at hqpos
      omega
    · rw [hq00₁] at hqpos
      omega
    · rw [hq00₂] at hqpos
      omega
    · rw [hq00₃] at hqpos
      omega
    · rw [hq00₄] at hqpos
      omega
    · rw [hq00₅] at hqpos
      omega
    · rw [hq00₆] at hqpos
      omega
    · rw [hq00₇] at hqpos
      omega
    · rw [hq00₈] at hqpos
      omega
    · rw [hq01₀] at hqpos
      omega
set_option maxHeartbeats 800000 in
/-- After twenty-two creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 6]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, ..., `[0, 0] -> [0, 0, 8]`, `[0, 0] -> [0, 0, 9]` and `[0, 1] -> [0, 1, 0]`), with `C₀ = 2` and `C₁ = 7` -- so tree `0`'s quotas at `[0]` and `[1]` are spent, `quota [0, 0] = C₂ - 10 = 0` (so `[0, 0, 10]` is NOT pending), and `quota [0, 1] = C₃ - 1 > 0` with `nextSlot [0, 1] = 1` -- `[0, 1, 1]` is the BFS-designated position: it is lex-first among the remaining next slots (`[0, 2, 0]`, `[1, 0, 0]`, ...). This is the round-23 designation for tree `0`. -/
theorem BuildState.isBfsDesignated_zero_one_one_of_twenty_two_creates_t0 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 2) (hC₁ : C₁ = 7)
    (hC₂ : C₂ = 10) (hC₃ : 1 < C₃)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).IsBfsDesignated [0, 1, 1] := by
  have hcr : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))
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
  have hqR : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [] = 0 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (x := []) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (x := []) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (x := []) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := []) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := []) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := []) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := []) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := []) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := []) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := []) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := []) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := []) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := []) (qq := 0) (by decide) (by decide)
    rw [hq] at h1
    rw [h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0] = C₀ - 2 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (x := [0]) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (x := [0]) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (x := [0]) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    rw [h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [1] = C₁ - 7 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (qq := C₆) (by simp)
    have h7 := BuildState.create_quota_parent
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (qq := C₈) (by simp)
    have h9 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (qq := C₉) (by simp)
    have h10 := BuildState.create_quota_parent
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (qq := C₁₀) (by simp)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0] = C₂ - 10 := by
    have h1 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).quota [0, 0] = C₂ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [0, 0]) (qq := C₃) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (x := [0, 0]) (qq := C₄) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄)
      (p := [1]) (q := [1, 1]) (x := [0, 0]) (qq := C₅) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (x := [0, 0]) (qq := C₆) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (x := [0, 0]) (qq := C₇) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (x := [0, 0]) (qq := C₈) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (x := [0, 0]) (qq := C₉) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (x := [0, 0]) (qq := C₁₀) (by decide) (by decide)
    have h10 := BuildState.create_quota_parent
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (qq := 0) (by simp)
    have h11 := BuildState.create_quota_parent
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (qq := 0) (by simp)
    have h12 := BuildState.create_quota_parent
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (qq := 0) (by simp)
    have h13 := BuildState.create_quota_parent
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (qq := 0) (by simp)
    have h14 := BuildState.create_quota_parent
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (qq := 0) (by simp)
    have h15 := BuildState.create_quota_parent
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (qq := 0) (by simp)
    have h16 := BuildState.create_quota_parent
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (qq := 0) (by simp)
    have h17 := BuildState.create_quota_parent
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (qq := 0) (by simp)
    have h18 := BuildState.create_quota_parent
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (qq := 0) (by simp)
    have h19 := BuildState.create_quota_parent
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (qq := 0) (by simp)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    rw [h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq01 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0, 1] = C₃ - 1 := by
    have h1 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).quota [0, 1] = C₃ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (x := [0, 1]) (qq := C₄) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄)
      (p := [1]) (q := [1, 1]) (x := [0, 1]) (qq := C₅) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (x := [0, 1]) (qq := C₆) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (x := [0, 1]) (qq := C₇) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (x := [0, 1]) (qq := C₈) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (x := [0, 1]) (qq := C₉) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (x := [0, 1]) (qq := C₁₀) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_parent
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (qq := 0) (by simp)
    rw [h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq00₀ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₁ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₂ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₃ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 3] = 0 := by
    have h1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    rw [h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₄ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 4] = 0 := by
    have h1 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 4] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    rw [h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₅ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 5] = 0 := by
    have h1 : (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).quota [0, 0, 5] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    rw [h6, h5, h4, h3, h2]
    exact h1
  have hq00₆ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 6] = 0 := by
    have h1 : ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).quota [0, 0, 6] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    rw [h5, h4, h3, h2]
    exact h1
  have hq00₇ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 7] = 0 := by
    have h1 : (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).quota [0, 0, 7] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    rw [h4, h3, h2]
    exact h1
  have hq00₈ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 8] = 0 := by
    have h1 : ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).quota [0, 0, 8] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 8]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 8]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq00₉ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0, 0, 9] = 0 := by
    have h1 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0, 0, 9] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 9]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq01₀ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0, 1, 0] = 0 := by
    exact BuildState.create_quota_new
  have hns00 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0) [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).nextSlot [0, 1] = 1 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0) [0, 1]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 by omega) with rfl <;> simp [hcr]
  have hns10 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns16 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).nextSlot [1, 6] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0) [1, 6]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 1], by rw [hcr]; simp, by rw [hq01]; omega, by rw [hns01]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · rw [hq00, hC₂] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns01]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns14]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns15]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns16]
      exact Or.inr ⟨rfl, by decide⟩
    · rw [hq00₀] at hqpos
      omega
    · rw [hq00₁] at hqpos
      omega
    · rw [hq00₂] at hqpos
      omega
    · rw [hq00₃] at hqpos
      omega
    · rw [hq00₄] at hqpos
      omega
    · rw [hq00₅] at hqpos
      omega
    · rw [hq00₆] at hqpos
      omega
    · rw [hq00₇] at hqpos
      omega
    · rw [hq00₈] at hqpos
      omega
    · rw [hq00₉] at hqpos
      omega
    · rw [hq01₀] at hqpos
      omega

set_option maxHeartbeats 800000 in
/-- After twenty-two creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 5]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, ..., `[0, 0] -> [0, 0, 7]`, `[0, 1] -> [0, 1, 0]`, `[0, 1] -> [0, 1, 1]` and `[0, 1] -> [0, 1, 2]`), with `C₀ = 3` and `C₁ = 6` -- so tree `1`'s quotas at `[0]` and `[1]` are spent, `quota [0, 0] = C₂ - 8 = 0` (so `[0, 0, 9]` is NOT pending), and `quota [0, 1] = C₃ - 3 > 0` with `nextSlot [0, 1] = 3` -- `[0, 1, 3]` is the BFS-designated position: it is lex-first among the remaining next slots (`[0, 2, 0]`, `[1, 0, 0]`, ...). This is the round-23 designation for tree `1`. -/
theorem BuildState.isBfsDesignated_zero_one_three_of_twenty_two_creates_t1 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 3) (hC₁ : C₁ = 6)
    (hC₂ : C₂ = 8) (hC₃ : 3 < C₃)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).IsBfsDesignated [0, 1, 3] := by
  have hcr : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))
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
  have hqR : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [] = 0 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (x := []) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (x := []) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (x := []) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := []) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := []) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := []) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := []) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := []) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := []) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := []) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := []) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := []) (qq := 0) (by decide) (by decide)
    rw [hq] at h1
    rw [h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0] = C₀ - 3 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (x := [0]) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (x := [0]) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (x := [0]) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0]) (qq := 0) (by decide) (by decide)
    rw [h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [1] = C₁ - 6 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (qq := C₆) (by simp)
    have h7 := BuildState.create_quota_parent
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (qq := C₈) (by simp)
    have h9 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (qq := C₉) (by simp)
    have h10 := BuildState.create_quota_parent
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (qq := C₁₀) (by simp)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [1]) (qq := 0) (by decide) (by decide)
    rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0] = C₂ - 8 := by
    have h1 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).quota [0, 0] = C₂ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [0, 0]) (qq := C₃) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [0, 0]) (qq := C₄) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [1]) (q := [1, 0]) (x := [0, 0]) (qq := C₅) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (x := [0, 0]) (qq := C₆) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (x := [0, 0]) (qq := C₇) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (x := [0, 0]) (qq := C₈) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (x := [0, 0]) (qq := C₉) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (x := [0, 0]) (qq := C₁₀) (by decide) (by decide)
    have h10 := BuildState.create_quota_parent
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (qq := 0) (by simp)
    have h11 := BuildState.create_quota_parent
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (qq := 0) (by simp)
    have h12 := BuildState.create_quota_parent
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (qq := 0) (by simp)
    have h13 := BuildState.create_quota_parent
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (qq := 0) (by simp)
    have h14 := BuildState.create_quota_parent
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (qq := 0) (by simp)
    have h15 := BuildState.create_quota_parent
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (qq := 0) (by simp)
    have h16 := BuildState.create_quota_parent
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (qq := 0) (by simp)
    have h17 := BuildState.create_quota_parent
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (qq := 0) (by simp)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    rw [h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq01 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 1] = C₃ - 3 := by
    have h1 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).quota [0, 1] = C₃ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [0, 1]) (qq := C₄) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [1]) (q := [1, 0]) (x := [0, 1]) (qq := C₅) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (x := [0, 1]) (qq := C₆) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (x := [0, 1]) (qq := C₇) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (x := [0, 1]) (qq := C₈) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (x := [0, 1]) (qq := C₉) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (x := [0, 1]) (qq := C₁₀) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_parent
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (qq := 0) (by simp)
    have h18 := BuildState.create_quota_parent
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (qq := 0) (by simp)
    have h19 := BuildState.create_quota_parent
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (qq := 0) (by simp)
    rw [h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00₀ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₁ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₂ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₃ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 3] = 0 := by
    have h1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    rw [h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₄ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 4] = 0 := by
    have h1 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 4] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    rw [h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₅ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 5] = 0 := by
    have h1 : (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).quota [0, 0, 5] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    rw [h6, h5, h4, h3, h2]
    exact h1
  have hq00₆ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 6] = 0 := by
    have h1 : ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).quota [0, 0, 6] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    rw [h5, h4, h3, h2]
    exact h1
  have hq00₇ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 7] = 0 := by
    have h1 : (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).quota [0, 0, 7] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    rw [h4, h3, h2]
    exact h1
  have hq01₀ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 1, 0] = 0 := by
    have h1 : ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).quota [0, 1, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 1, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 1, 0]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq01₁ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 1, 1] = 0 := by
    have h1 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 1, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 1, 1]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq01₂ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 1, 2] = 0 := by
    exact BuildState.create_quota_new
  have hns00 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [0, 1] = 3 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [0, 1]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> simp [hcr]
  have hns02 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 1], by rw [hcr]; simp, by rw [hq01]; omega, by rw [hns01]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · rw [hq00, hC₂] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns01]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns02]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns14]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns15]
      exact Or.inr ⟨rfl, by decide⟩
    · rw [hq00₀] at hqpos
      omega
    · rw [hq00₁] at hqpos
      omega
    · rw [hq00₂] at hqpos
      omega
    · rw [hq00₃] at hqpos
      omega
    · rw [hq00₄] at hqpos
      omega
    · rw [hq00₅] at hqpos
      omega
    · rw [hq00₆] at hqpos
      omega
    · rw [hq00₇] at hqpos
      omega
    · rw [hq01₀] at hqpos
      omega
    · rw [hq01₁] at hqpos
      omega
    · rw [hq01₂] at hqpos
      omega

set_option maxHeartbeats 800000 in
/-- After twenty-two creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 4]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, ..., `[0, 0] -> [0, 0, 7]`, `[0, 0] -> [0, 0, 8]`, `[0, 1] -> [0, 1, 0]` and `[0, 1] -> [0, 1, 1]`), with `C₀ = 4` and `C₁ = 5` -- so tree `2`'s quotas at `[0]` and `[1]` are spent, `quota [0, 0] = C₂ - 9 = 0` (so `[0, 0, 9]` is NOT pending), and `quota [0, 1] = C₃ - 2 > 0` with `nextSlot [0, 1] = 2` -- `[0, 1, 2]` is the BFS-designated position: it is lex-first among the remaining next slots (`[0, 2, 0]`, `[1, 0, 0]`, ...). This is the round-23 designation for tree `2`. -/
theorem BuildState.isBfsDesignated_zero_one_two_of_twenty_two_creates_t2 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 4) (hC₁ : C₁ = 5)
    (hC₂ : C₂ = 9) (hC₃ : 2 < C₃)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).IsBfsDesignated [0, 1, 2] := by
  have hcr : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))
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
  have hqR : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [] = 0 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (x := []) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (x := []) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := []) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := []) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := []) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := []) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := []) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := []) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := []) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := []) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := []) (qq := 0) (by decide) (by decide)
    rw [hq] at h1
    rw [h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0] = C₀ - 4 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (x := [0]) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (x := [0]) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    rw [h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [1] = C₁ - 5 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (qq := C₆) (by simp)
    have h7 := BuildState.create_quota_parent
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (qq := C₈) (by simp)
    have h9 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (qq := C₉) (by simp)
    have h10 := BuildState.create_quota_parent
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (qq := C₁₀) (by simp)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0] = C₂ - 9 := by
    have h1 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).quota [0, 0] = C₂ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [0, 0]) (qq := C₃) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [0, 0]) (qq := C₄) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [0]) (q := [0, 3]) (x := [0, 0]) (qq := C₅) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (x := [0, 0]) (qq := C₆) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (x := [0, 0]) (qq := C₇) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (x := [0, 0]) (qq := C₈) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (x := [0, 0]) (qq := C₉) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (x := [0, 0]) (qq := C₁₀) (by decide) (by decide)
    have h10 := BuildState.create_quota_parent
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (qq := 0) (by simp)
    have h11 := BuildState.create_quota_parent
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (qq := 0) (by simp)
    have h12 := BuildState.create_quota_parent
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (qq := 0) (by simp)
    have h13 := BuildState.create_quota_parent
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (qq := 0) (by simp)
    have h14 := BuildState.create_quota_parent
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (qq := 0) (by simp)
    have h15 := BuildState.create_quota_parent
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (qq := 0) (by simp)
    have h16 := BuildState.create_quota_parent
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (qq := 0) (by simp)
    have h17 := BuildState.create_quota_parent
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (qq := 0) (by simp)
    have h18 := BuildState.create_quota_parent
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (qq := 0) (by simp)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    rw [h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq01 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 1] = C₃ - 2 := by
    have h1 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).quota [0, 1] = C₃ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [0, 1]) (qq := C₄) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [0]) (q := [0, 3]) (x := [0, 1]) (qq := C₅) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (x := [0, 1]) (qq := C₆) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (x := [0, 1]) (qq := C₇) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (x := [0, 1]) (qq := C₈) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (x := [0, 1]) (qq := C₉) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (x := [0, 1]) (qq := C₁₀) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_parent
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (qq := 0) (by simp)
    have h19 := BuildState.create_quota_parent
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (qq := 0) (by simp)
    rw [h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00₀ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₁ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₂ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₃ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 3] = 0 := by
    have h1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    rw [h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₄ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 4] = 0 := by
    have h1 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 4] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    rw [h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₅ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 5] = 0 := by
    have h1 : (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).quota [0, 0, 5] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    rw [h6, h5, h4, h3, h2]
    exact h1
  have hq00₆ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 6] = 0 := by
    have h1 : ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).quota [0, 0, 6] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    rw [h5, h4, h3, h2]
    exact h1
  have hq00₇ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 7] = 0 := by
    have h1 : (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).quota [0, 0, 7] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    rw [h4, h3, h2]
    exact h1
  have hq00₈ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 8] = 0 := by
    have h1 : ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).quota [0, 0, 8] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 8]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 8]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq01₀ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 1, 0] = 0 := by
    have h1 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0, 1, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 1, 0]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq01₁ : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 1, 1] = 0 := by
    exact BuildState.create_quota_new
  have hns00 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [0, 1] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [0, 1]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp [hcr]
  have hns02 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns03 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 1], by rw [hcr]; simp, by rw [hq01]; omega, by rw [hns01]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · rw [hq00, hC₂] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns01]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns02]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns03]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns14]
      exact Or.inr ⟨rfl, by decide⟩
    · rw [hq00₀] at hqpos
      omega
    · rw [hq00₁] at hqpos
      omega
    · rw [hq00₂] at hqpos
      omega
    · rw [hq00₃] at hqpos
      omega
    · rw [hq00₄] at hqpos
      omega
    · rw [hq00₅] at hqpos
      omega
    · rw [hq00₆] at hqpos
      omega
    · rw [hq00₇] at hqpos
      omega
    · rw [hq00₈] at hqpos
      omega
    · rw [hq01₀] at hqpos
      omega
    · rw [hq01₁] at hqpos
      omega
set_option maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
/-- After twenty-three creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 6]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, ..., `[0, 0] -> [0, 0, 8]`, `[0, 0] -> [0, 0, 9]`, `[0, 1] -> [0, 1, 0]` and `[0, 1] -> [0, 1, 1]`), with `C₀ = 2` and `C₁ = 7` -- so tree `0`'s quotas at `[0]` and `[1]` are spent, `quota [0, 0] = C₂ - 10 = 0` (so `[0, 0, 10]` is NOT pending), and `quota [0, 1] = C₃ - 2 > 0` with `nextSlot [0, 1] = 2` -- `[0, 1, 2]` is the BFS-designated position: it is lex-first among the remaining next slots (`[0, 2, 0]`, `[1, 0, 0]`, ...). This is the round-24 designation for tree `0`. -/
theorem BuildState.isBfsDesignated_zero_one_two_of_twenty_three_creates_t0 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 2) (hC₁ : C₁ = 7)
    (hC₂ : C₂ = 10) (hC₃ : 2 < C₃)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).IsBfsDesignated [0, 1, 2] := by
  have hcr : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))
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
  have hqR : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [] = 0 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (x := []) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (x := []) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (x := []) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := []) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := []) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := []) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := []) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := []) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := []) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := []) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := []) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := []) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h23 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := []) (qq := 0) (by decide) (by decide)
    rw [hq] at h1
    rw [h23, h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0] = C₀ - 2 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (x := [0]) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (x := [0]) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (x := [0]) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h23 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    rw [h23, h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [1] = C₁ - 7 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (qq := C₆) (by simp)
    have h7 := BuildState.create_quota_parent
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (qq := C₈) (by simp)
    have h9 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (qq := C₉) (by simp)
    have h10 := BuildState.create_quota_parent
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (qq := C₁₀) (by simp)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    rw [h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0] = C₂ - 10 := by
    have h1 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).quota [0, 0] = C₂ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [0, 0]) (qq := C₃) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (x := [0, 0]) (qq := C₄) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄)
      (p := [1]) (q := [1, 1]) (x := [0, 0]) (qq := C₅) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (x := [0, 0]) (qq := C₆) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (x := [0, 0]) (qq := C₇) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (x := [0, 0]) (qq := C₈) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (x := [0, 0]) (qq := C₉) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (x := [0, 0]) (qq := C₁₀) (by decide) (by decide)
    have h10 := BuildState.create_quota_parent
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (qq := 0) (by simp)
    have h11 := BuildState.create_quota_parent
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (qq := 0) (by simp)
    have h12 := BuildState.create_quota_parent
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (qq := 0) (by simp)
    have h13 := BuildState.create_quota_parent
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (qq := 0) (by simp)
    have h14 := BuildState.create_quota_parent
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (qq := 0) (by simp)
    have h15 := BuildState.create_quota_parent
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (qq := 0) (by simp)
    have h16 := BuildState.create_quota_parent
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (qq := 0) (by simp)
    have h17 := BuildState.create_quota_parent
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (qq := 0) (by simp)
    have h18 := BuildState.create_quota_parent
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (qq := 0) (by simp)
    have h19 := BuildState.create_quota_parent
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (qq := 0) (by simp)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq01 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 1] = C₃ - 2 := by
    have h1 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).quota [0, 1] = C₃ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [1]) (q := [1, 0]) (x := [0, 1]) (qq := C₄) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄)
      (p := [1]) (q := [1, 1]) (x := [0, 1]) (qq := C₅) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅)
      (p := [1]) (q := [1, 2]) (x := [0, 1]) (qq := C₆) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆)
      (p := [1]) (q := [1, 3]) (x := [0, 1]) (qq := C₇) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇)
      (p := [1]) (q := [1, 4]) (x := [0, 1]) (qq := C₈) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈)
      (p := [1]) (q := [1, 5]) (x := [0, 1]) (qq := C₉) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉)
      (p := [1]) (q := [1, 6]) (x := [0, 1]) (qq := C₁₀) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_parent
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (qq := 0) (by simp)
    have h20 := BuildState.create_quota_parent
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (qq := 0) (by simp)
    rw [h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00₀ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₁ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₂ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₃ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 3] = 0 := by
    have h1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    rw [h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₄ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 4] = 0 := by
    have h1 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 4] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    rw [h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₅ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 5] = 0 := by
    have h1 : (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).quota [0, 0, 5] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    rw [h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₆ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 6] = 0 := by
    have h1 : ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).quota [0, 0, 6] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    rw [h6, h5, h4, h3, h2]
    exact h1
  have hq00₇ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 7] = 0 := by
    have h1 : (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).quota [0, 0, 7] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    rw [h5, h4, h3, h2]
    exact h1
  have hq00₈ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 8] = 0 := by
    have h1 : ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).quota [0, 0, 8] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 0, 8]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 8]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 8]) (qq := 0) (by decide) (by decide)
    rw [h4, h3, h2]
    exact h1
  have hq00₉ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 0, 9] = 0 := by
    have h1 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).quota [0, 0, 9] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 9]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 9]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq01₀ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 1, 0] = 0 := by
    have h1 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).quota [0, 1, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 1, 0]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq01₁ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 1, 1] = 0 := by
    exact BuildState.create_quota_new
  have hns00 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [0, 1] = 2 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [0, 1]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp [hcr]
  have hns10 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns16 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).nextSlot [1, 6] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0) [1, 6]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 1], by rw [hcr]; simp, by rw [hq01]; omega, by rw [hns01]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · rw [hq00, hC₂] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns01]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns14]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns15]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns16]
      exact Or.inr ⟨rfl, by decide⟩
    · rw [hq00₀] at hqpos
      omega
    · rw [hq00₁] at hqpos
      omega
    · rw [hq00₂] at hqpos
      omega
    · rw [hq00₃] at hqpos
      omega
    · rw [hq00₄] at hqpos
      omega
    · rw [hq00₅] at hqpos
      omega
    · rw [hq00₆] at hqpos
      omega
    · rw [hq00₇] at hqpos
      omega
    · rw [hq00₈] at hqpos
      omega
    · rw [hq00₉] at hqpos
      omega
    · rw [hq01₀] at hqpos
      omega
    · rw [hq01₁] at hqpos
      omega

set_option maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
/-- After twenty-three creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 5]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, ..., `[0, 0] -> [0, 0, 7]`, `[0, 1] -> [0, 1, 0]`, `[0, 1] -> [0, 1, 1]`, `[0, 1] -> [0, 1, 2]` and `[0, 1] -> [0, 1, 3]`), with `C₀ = 3` and `C₁ = 6` -- so tree `1`'s quotas at `[0]` and `[1]` are spent, `quota [0, 0] = C₂ - 8 = 0` (so `[0, 0, 8]` is NOT pending), and `quota [0, 1] = C₃ - 4 > 0` with `nextSlot [0, 1] = 4` -- `[0, 1, 4]` is the BFS-designated position: it is lex-first among the remaining next slots (`[0, 2, 0]`, `[1, 0, 0]`, ...). This is the round-24 designation for tree `1`. -/
theorem BuildState.isBfsDesignated_zero_one_four_of_twenty_three_creates_t1 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 3) (hC₁ : C₁ = 6)
    (hC₂ : C₂ = 8) (hC₃ : 4 < C₃)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).IsBfsDesignated [0, 1, 4] := by
  have hcr : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))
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
  have hqR : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [] = 0 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (x := []) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (x := []) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (x := []) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := []) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := []) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := []) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := []) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := []) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := []) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := []) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := []) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := []) (qq := 0) (by decide) (by decide)
    have h23 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := []) (qq := 0) (by decide) (by decide)
    rw [hq] at h1
    rw [h23, h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0] = C₀ - 3 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (x := [0]) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (x := [0]) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (x := [0]) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h23 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := [0]) (qq := 0) (by decide) (by decide)
    rw [h23, h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [1] = C₁ - 6 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (qq := C₆) (by simp)
    have h7 := BuildState.create_quota_parent
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (qq := C₈) (by simp)
    have h9 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (qq := C₉) (by simp)
    have h10 := BuildState.create_quota_parent
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (qq := C₁₀) (by simp)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := [1]) (qq := 0) (by decide) (by decide)
    rw [h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0, 0] = C₂ - 8 := by
    have h1 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).quota [0, 0] = C₂ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [0, 0]) (qq := C₃) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [0, 0]) (qq := C₄) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [1]) (q := [1, 0]) (x := [0, 0]) (qq := C₅) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (x := [0, 0]) (qq := C₆) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (x := [0, 0]) (qq := C₇) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (x := [0, 0]) (qq := C₈) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (x := [0, 0]) (qq := C₉) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (x := [0, 0]) (qq := C₁₀) (by decide) (by decide)
    have h10 := BuildState.create_quota_parent
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (qq := 0) (by simp)
    have h11 := BuildState.create_quota_parent
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (qq := 0) (by simp)
    have h12 := BuildState.create_quota_parent
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (qq := 0) (by simp)
    have h13 := BuildState.create_quota_parent
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (qq := 0) (by simp)
    have h14 := BuildState.create_quota_parent
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (qq := 0) (by simp)
    have h15 := BuildState.create_quota_parent
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (qq := 0) (by simp)
    have h16 := BuildState.create_quota_parent
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (qq := 0) (by simp)
    have h17 := BuildState.create_quota_parent
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (qq := 0) (by simp)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq01 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0, 1] = C₃ - 4 := by
    have h1 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).quota [0, 1] = C₃ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [0, 1]) (qq := C₄) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [1]) (q := [1, 0]) (x := [0, 1]) (qq := C₅) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅)
      (p := [1]) (q := [1, 1]) (x := [0, 1]) (qq := C₆) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆)
      (p := [1]) (q := [1, 2]) (x := [0, 1]) (qq := C₇) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇)
      (p := [1]) (q := [1, 3]) (x := [0, 1]) (qq := C₈) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈)
      (p := [1]) (q := [1, 4]) (x := [0, 1]) (qq := C₉) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉)
      (p := [1]) (q := [1, 5]) (x := [0, 1]) (qq := C₁₀) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_parent
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (qq := 0) (by simp)
    have h18 := BuildState.create_quota_parent
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (qq := 0) (by simp)
    have h19 := BuildState.create_quota_parent
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (qq := 0) (by simp)
    have h20 := BuildState.create_quota_parent
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (qq := 0) (by simp)
    rw [h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00₀ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₁ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₂ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₃ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0, 0, 3] = 0 := by
    have h1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    rw [h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₄ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0, 0, 4] = 0 := by
    have h1 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 4] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    rw [h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₅ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0, 0, 5] = 0 := by
    have h1 : (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).quota [0, 0, 5] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    rw [h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₆ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0, 0, 6] = 0 := by
    have h1 : ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).quota [0, 0, 6] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    rw [h6, h5, h4, h3, h2]
    exact h1
  have hq00₇ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0, 0, 7] = 0 := by
    have h1 : (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).quota [0, 0, 7] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    rw [h5, h4, h3, h2]
    exact h1
  have hq01₀ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0, 1, 0] = 0 := by
    have h1 : ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).quota [0, 1, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 1, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 1, 0]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 1, 0]) (qq := 0) (by decide) (by decide)
    rw [h4, h3, h2]
    exact h1
  have hq01₁ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0, 1, 1] = 0 := by
    have h1 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 1, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 1, 1]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 1, 1]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq01₂ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0, 1, 2] = 0 := by
    have h1 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 1, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0)
      (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 1, 2]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq01₃ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).quota [0, 1, 3] = 0 := by
    exact BuildState.create_quota_new
  have hns00 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0) [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).nextSlot [0, 1] = 4 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0) [0, 1]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns02 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 1], by rw [hcr]; simp, by rw [hq01]; omega, by rw [hns01]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · rw [hq00, hC₂] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns01]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns02]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns14]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns15]
      exact Or.inr ⟨rfl, by decide⟩
    · rw [hq00₀] at hqpos
      omega
    · rw [hq00₁] at hqpos
      omega
    · rw [hq00₂] at hqpos
      omega
    · rw [hq00₃] at hqpos
      omega
    · rw [hq00₄] at hqpos
      omega
    · rw [hq00₅] at hqpos
      omega
    · rw [hq00₆] at hqpos
      omega
    · rw [hq00₇] at hqpos
      omega
    · rw [hq01₀] at hqpos
      omega
    · rw [hq01₁] at hqpos
      omega
    · rw [hq01₂] at hqpos
      omega
    · rw [hq01₃] at hqpos
      omega

set_option maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
/-- After twenty-three creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 4]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, ..., `[0, 0] -> [0, 0, 7]`, `[0, 0] -> [0, 0, 8]`, `[0, 1] -> [0, 1, 0]`, `[0, 1] -> [0, 1, 1]` and `[0, 1] -> [0, 1, 2]`), with `C₀ = 4` and `C₁ = 5` -- so tree `2`'s quotas at `[0]` and `[1]` are spent, `quota [0, 0] = C₂ - 9 = 0` (so `[0, 0, 9]` is NOT pending), and `quota [0, 1] = C₃ - 3 > 0` with `nextSlot [0, 1] = 3` -- `[0, 1, 3]` is the BFS-designated position: it is lex-first among the remaining next slots (`[0, 2, 0]`, `[1, 0, 0]`, ...). This is the round-24 designation for tree `2`. -/
theorem BuildState.isBfsDesignated_zero_one_three_of_twenty_three_creates_t2 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 4) (hC₁ : C₁ = 5)
    (hC₂ : C₂ = 9) (hC₃ : 3 < C₃)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).IsBfsDesignated [0, 1, 3] := by
  have hcr : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))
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
  have hqR : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [] = 0 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (x := []) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (x := []) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := []) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := []) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := []) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := []) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := []) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := []) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := []) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := []) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := []) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := []) (qq := 0) (by decide) (by decide)
    have h23 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := []) (qq := 0) (by decide) (by decide)
    rw [hq] at h1
    rw [h23, h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0] = C₀ - 4 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (x := [0]) (qq := C₆) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₉) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (x := [0]) (qq := C₁₀) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0]) (qq := 0) (by decide) (by decide)
    have h23 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0]) (qq := 0) (by decide) (by decide)
    rw [h23, h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [1] = C₁ - 5 := by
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
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (qq := C₆) (by simp)
    have h7 := BuildState.create_quota_parent
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (qq := C₈) (by simp)
    have h9 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (qq := C₉) (by simp)
    have h10 := BuildState.create_quota_parent
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (qq := C₁₀) (by simp)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h19 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [1]) (qq := 0) (by decide) (by decide)
    have h22 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [1]) (qq := 0) (by decide) (by decide)
    rw [h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0] = C₂ - 9 := by
    have h1 : (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).quota [0, 0] = C₂ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂)
      (p := [0]) (q := [0, 1]) (x := [0, 0]) (qq := C₃) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [0, 0]) (qq := C₄) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [0]) (q := [0, 3]) (x := [0, 0]) (qq := C₅) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (x := [0, 0]) (qq := C₆) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (x := [0, 0]) (qq := C₇) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (x := [0, 0]) (qq := C₈) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (x := [0, 0]) (qq := C₉) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (x := [0, 0]) (qq := C₁₀) (by decide) (by decide)
    have h10 := BuildState.create_quota_parent
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (qq := 0) (by simp)
    have h11 := BuildState.create_quota_parent
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (qq := 0) (by simp)
    have h12 := BuildState.create_quota_parent
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (qq := 0) (by simp)
    have h13 := BuildState.create_quota_parent
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (qq := 0) (by simp)
    have h14 := BuildState.create_quota_parent
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (qq := 0) (by simp)
    have h15 := BuildState.create_quota_parent
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (qq := 0) (by simp)
    have h16 := BuildState.create_quota_parent
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (qq := 0) (by simp)
    have h17 := BuildState.create_quota_parent
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (qq := 0) (by simp)
    have h18 := BuildState.create_quota_parent
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (qq := 0) (by simp)
    have h19 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    have h20 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    have h21 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0]) (qq := 0) (by decide) (by decide)
    rw [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq01 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 1] = C₃ - 3 := by
    have h1 : ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).quota [0, 1] = C₃ :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃)
      (p := [0]) (q := [0, 2]) (x := [0, 1]) (qq := C₄) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄)
      (p := [0]) (q := [0, 3]) (x := [0, 1]) (qq := C₅) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅)
      (p := [1]) (q := [1, 0]) (x := [0, 1]) (qq := C₆) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆)
      (p := [1]) (q := [1, 1]) (x := [0, 1]) (qq := C₇) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇)
      (p := [1]) (q := [1, 2]) (x := [0, 1]) (qq := C₈) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈)
      (p := [1]) (q := [1, 3]) (x := [0, 1]) (qq := C₉) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉)
      (p := [1]) (q := [1, 4]) (x := [0, 1]) (qq := C₁₀) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀)
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h17 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h18 := BuildState.create_quota_parent
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (qq := 0) (by simp)
    have h19 := BuildState.create_quota_parent
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (qq := 0) (by simp)
    have h20 := BuildState.create_quota_parent
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (qq := 0) (by simp)
    rw [h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00₀ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₁ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₂ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₃ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 3] = 0 := by
    have h1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    rw [h9, h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₄ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 4] = 0 := by
    have h1 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 4] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0)
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 4]) (qq := 0) (by decide) (by decide)
    rw [h8, h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₅ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 5] = 0 := by
    have h1 : (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).quota [0, 0, 5] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0)
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 5]) (qq := 0) (by decide) (by decide)
    rw [h7, h6, h5, h4, h3, h2]
    exact h1
  have hq00₆ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 6] = 0 := by
    have h1 : ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).quota [0, 0, 6] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0)
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 6]) (qq := 0) (by decide) (by decide)
    rw [h6, h5, h4, h3, h2]
    exact h1
  have hq00₇ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 7] = 0 := by
    have h1 : (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).quota [0, 0, 7] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0)
      (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 7]) (qq := 0) (by decide) (by decide)
    rw [h5, h4, h3, h2]
    exact h1
  have hq00₈ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 0, 8] = 0 := by
    have h1 : ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).quota [0, 0, 8] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0)
      (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0, 8]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0, 8]) (qq := 0) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0, 8]) (qq := 0) (by decide) (by decide)
    rw [h4, h3, h2]
    exact h1
  have hq01₀ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 1, 0] = 0 := by
    have h1 : (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).quota [0, 1, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0)
      (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 1, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 1, 0]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq01₁ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 1, 1] = 0 := by
    have h1 : ((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).quota [0, 1, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0)
      (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 1, 1]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq01₂ : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).quota [0, 1, 2] = 0 := by
    exact BuildState.create_quota_new
  have hns00 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [0, 1] = 3 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [0, 1]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> simp [hcr]
  have hns02 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns03 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 1], by rw [hcr]; simp, by rw [hq01]; omega, by rw [hns01]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · rw [hq00, hC₂] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns01]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns02]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns03]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns10]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inr ⟨rfl, by decide⟩
    · refine Or.inr ?_
      rw [hrq, hns14]
      exact Or.inr ⟨rfl, by decide⟩
    · rw [hq00₀] at hqpos
      omega
    · rw [hq00₁] at hqpos
      omega
    · rw [hq00₂] at hqpos
      omega
    · rw [hq00₃] at hqpos
      omega
    · rw [hq00₄] at hqpos
      omega
    · rw [hq00₅] at hqpos
      omega
    · rw [hq00₆] at hqpos
      omega
    · rw [hq00₇] at hqpos
      omega
    · rw [hq00₈] at hqpos
      omega
    · rw [hq01₀] at hqpos
      omega
    · rw [hq01₁] at hqpos
      omega
    · rw [hq01₂] at hqpos
      omega

end E3BfsOrder

end Erdos592
