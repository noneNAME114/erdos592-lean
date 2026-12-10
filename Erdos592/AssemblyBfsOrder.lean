/-
Erdos592/AssemblyBfsOrder.lean — BFS designated-position order (route (b) infrastructure).

Split out of `Erdos592/Assembly.lean` on 2026-12-10: Assembly.lean had grown
past the VM's memory ceiling for one `lake build` elaboration (the round-22
Stage B build stalled at ~5.8 GB RSS with CPU collapse, the same signature
as the round-19 Lean 137s). The split is purely organisational — no
statement changes, no new declarations, no reordering. Contents:
`E3BfsOrder` (the `BuildState.isBfsDesignated_*` lemmas, focus + leaf
rounds 12-17). Leaf-round stage B (designation) for rounds <=17 lands here;
rounds 18+ live in `Erdos592/AssemblyBfsOrderLeaf.lean`; stage A (API) stays
in `Erdos592/Assembly.lean`; stages C/D land in `Erdos592/AssemblyRounds.lean`.
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592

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

/-- After eight creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[1, 0]`, round 6 `[1, 1]`, round 7 `[1, 2]`, round 8 `[1, 3]`), with `C₀ = 2` --
so tree `0`'s quota at `[0]` is spent (`C₀ - 2 = 0`) -- `[1, 4]` is the
BFS-designated position: the pending set is `{[1, 4], [0, 0, 0],
[0, 1, 0], [1, 0, 0], [1, 1, 0], [1, 2, 0], [1, 3, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 4]` is
shortest, hence BFS-first. This is the round-9 designation for tree
`0`. -/
theorem BuildState.isBfsDesignated_one_four_of_eight_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ : ℕ) (hC₀ : C₀ = 2) (hC₁ : 4 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).IsBfsDesignated [1, 4] := by
  have hcr : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).quota [] = 0 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆))
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₇) (by decide) (by decide)
    rw [hq] at h1
    rw [h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).quota [0] = C₀ - 2 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆))
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₇) (by decide) (by decide)
    omega
  have hq1 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).quota [1] = C₁ - 4 := by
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
    have h7 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆))
      (p := [1]) (q := [1, 3]) (qq := C₇) (by simp)
    rw [h7, h6, h5, h4, h3, h2, h1]
    omega
  have hnsR : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇) [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns1 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).nextSlot [1] = 4 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇) [1]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm0123 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm0123 with rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns00 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇) [1, 3]) = 0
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
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inl (by decide)
/-- After eight creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[0, 2]`, round 6 `[1, 0]`, round 7 `[1, 1]`, round 8 `[1, 2]`), with `C₀ = 3` --
so tree `1`'s quota at `[0]` is spent (`C₀ - 3 = 0`) -- `[1, 3]` is the
BFS-designated position: the pending set is `{[1, 3], [0, 0, 0],
[0, 1, 0], [0, 2, 0], [1, 0, 0], [1, 1, 0], [1, 2, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 3]` is
shortest, hence BFS-first. This is the round-9 designation for tree
`1`. -/
theorem BuildState.isBfsDesignated_one_three_of_eight_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ : ℕ) (hC₀ : C₀ = 3) (hC₁ : 3 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).IsBfsDesignated [1, 3] := by
  have hcr : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).quota [] = 0 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆))
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₇) (by decide) (by decide)
    rw [hq] at h1
    rw [h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).quota [0] = C₀ - 3 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆))
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₇) (by decide) (by decide)
    omega
  have hq1 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).quota [1] = C₁ - 3 := by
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
    have h7 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆))
      (p := [1]) (q := [1, 2]) (qq := C₇) (by simp)
    rw [h7, h6, h5, h4, h3, h2, h1]
    omega
  have hnsR : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇) [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm012 with rfl | rfl | rfl <;> simp [hcr]
  have hns1 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).nextSlot [1] = 3 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇) [1]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm012 with rfl | rfl | rfl <;> simp [hcr]
  have hns00 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇) [1, 2]) = 0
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
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inl (by decide)
/-- After eight creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[0, 2]`, round 6 `[0, 3]`, round 7 `[1, 0]`, round 8 `[1, 1]`), with `C₀ = 4` --
so tree `2`'s quota at `[0]` is spent (`C₀ - 4 = 0`) -- `[1, 2]` is the
BFS-designated position: the pending set is `{[1, 2], [0, 0, 0],
[0, 1, 0], [0, 2, 0], [0, 3, 0], [1, 0, 0], [1, 1, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 2]` is
shortest, hence BFS-first. This is the round-9 designation for tree
`2`. -/
theorem BuildState.isBfsDesignated_one_two_of_eight_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ : ℕ) (hC₀ : C₀ = 4) (hC₁ : 2 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).IsBfsDesignated [1, 2] := by
  have hcr : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).quota [] = 0 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆))
      (p := [1]) (q := [1, 1]) (x := []) (qq := C₇) (by decide) (by decide)
    rw [hq] at h1
    rw [h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).quota [0] = C₀ - 4 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆))
      (p := [1]) (q := [1, 1]) (x := [0]) (qq := C₇) (by decide) (by decide)
    omega
  have hq1 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).quota [1] = C₁ - 2 := by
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
    have h7 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆))
      (p := [1]) (q := [1, 1]) (qq := C₇) (by simp)
    rw [h7, h6, h5, h4, h3, h2, h1]
    omega
  have hnsR : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇) [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm0123 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm0123 with rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns1 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).nextSlot [1] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇) [1]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns00 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns03 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇) [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇) [1, 1]) = 0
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
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inl (by decide)

/-- After nine creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[1, 0]`, round 6 `[1, 1]`, round 7 `[1, 2]`, round 8 `[1, 3]`, round 9 `[1, 4]`), with `C₀ = 2` --
so tree `0`'s quota at `[0]` is spent (`C₀ - 2 = 0`) -- `[1, 5]` is the
BFS-designated position: the pending set is `{[1, 5], [0, 0, 0],
[0, 1, 0], [1, 0, 0], [1, 1, 0], [1, 2, 0], [1, 3, 0], [1, 4, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 5]` is
shortest, hence BFS-first. This is the round-10 designation for tree
`0`. -/
theorem BuildState.isBfsDesignated_one_five_of_nine_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ : ℕ) (hC₀ : C₀ = 2) (hC₁ : 5 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).IsBfsDesignated [1, 5] := by
  have hcr : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).quota [] = 0 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆))
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇))
      (p := [1]) (q := [1, 4]) (x := []) (qq := C₈) (by decide) (by decide)
    rw [hq] at h1
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).quota [0] = C₀ - 2 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆))
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇))
      (p := [1]) (q := [1, 4]) (x := [0]) (qq := C₈) (by decide) (by decide)
    omega
  have hq1 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).quota [1] = C₁ - 5 := by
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
    have h7 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆))
      (p := [1]) (q := [1, 3]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇))
      (p := [1]) (q := [1, 4]) (qq := C₈) (by simp)
    rw [h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hnsR : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈) [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns1 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈) [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01234 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm01234 with rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns00 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈) [1, 4]) = 0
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
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns14]
      exact Or.inl (by decide)
/-- After nine creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[0, 2]`, round 6 `[1, 0]`, round 7 `[1, 1]`, round 8 `[1, 2]`, round 9 `[1, 3]`), with `C₀ = 3` --
so tree `1`'s quota at `[0]` is spent (`C₀ - 3 = 0`) -- `[1, 4]` is the
BFS-designated position: the pending set is `{[1, 4], [0, 0, 0],
[0, 1, 0], [0, 2, 0], [1, 0, 0], [1, 1, 0], [1, 2, 0], [1, 3, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 4]` is
shortest, hence BFS-first. This is the round-10 designation for tree
`1`. -/
theorem BuildState.isBfsDesignated_one_four_of_nine_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ : ℕ) (hC₀ : C₀ = 3) (hC₁ : 4 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).IsBfsDesignated [1, 4] := by
  have hcr : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).quota [] = 0 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆))
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇))
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₈) (by decide) (by decide)
    rw [hq] at h1
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).quota [0] = C₀ - 3 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆))
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇))
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₈) (by decide) (by decide)
    omega
  have hq1 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).quota [1] = C₁ - 4 := by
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
    have h7 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆))
      (p := [1]) (q := [1, 2]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇))
      (p := [1]) (q := [1, 3]) (qq := C₈) (by simp)
    rw [h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hnsR : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈) [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm012 with rfl | rfl | rfl <;> simp [hcr]
  have hns1 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).nextSlot [1] = 4 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈) [1]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm0123 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm0123 with rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns00 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈) [1, 3]) = 0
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
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inl (by decide)
/-- After nine creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[0, 2]`, round 6 `[0, 3]`, round 7 `[1, 0]`, round 8 `[1, 1]`, round 9 `[1, 2]`), with `C₀ = 4` --
so tree `2`'s quota at `[0]` is spent (`C₀ - 4 = 0`) -- `[1, 3]` is the
BFS-designated position: the pending set is `{[1, 3], [0, 0, 0],
[0, 1, 0], [0, 2, 0], [0, 3, 0], [1, 0, 0], [1, 1, 0], [1, 2, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 3]` is
shortest, hence BFS-first. This is the round-10 designation for tree
`2`. -/
theorem BuildState.isBfsDesignated_one_three_of_nine_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ : ℕ) (hC₀ : C₀ = 4) (hC₁ : 3 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).IsBfsDesignated [1, 3] := by
  have hcr : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hqR : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).quota [] = 0 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆))
      (p := [1]) (q := [1, 1]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇))
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₈) (by decide) (by decide)
    rw [hq] at h1
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).quota [0] = C₀ - 4 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆))
      (p := [1]) (q := [1, 1]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇))
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₈) (by decide) (by decide)
    omega
  have hq1 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).quota [1] = C₁ - 3 := by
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
    have h7 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆))
      (p := [1]) (q := [1, 1]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇))
      (p := [1]) (q := [1, 2]) (qq := C₈) (by simp)
    rw [h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hnsR : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈) [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm0123 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm0123 with rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns1 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).nextSlot [1] = 3 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈) [1]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm012 with rfl | rfl | rfl <;> simp [hcr]
  have hns00 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns03 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈) [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈) [1, 2]) = 0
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
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inl (by decide)
/-- After ten creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[1, 0]`, round 6 `[1, 1]`, round 7 `[1, 2]`, round 8 `[1, 3]`, round 9 `[1, 4]`, round 10 `[1, 5]`), with `C₀ = 2` --
so tree `0`'s quota at `[0]` is spent (`C₀ - 2 = 0`) -- `[1, 6]` is the
BFS-designated position: the pending set is `{[1, 6], [0, 0, 0],
[0, 1, 0], [1, 0, 0], [1, 1, 0], [1, 2, 0], [1, 3, 0], [1, 4, 0], [1, 5, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 6]` is
shortest, hence BFS-first. This is the round-11 designation for tree
`0`. -/
theorem BuildState.isBfsDesignated_one_six_of_ten_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ : ℕ) (hC₀ : C₀ = 2) (hC₁ : 6 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).IsBfsDesignated [1, 6] := by
  have hcr : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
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
  have hqR : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).quota [] = 0 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆))
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇))
      (p := [1]) (q := [1, 4]) (x := []) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈))
      (p := [1]) (q := [1, 5]) (x := []) (qq := C₉) (by decide) (by decide)
    rw [hq] at h1
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).quota [0] = C₀ - 2 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆))
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇))
      (p := [1]) (q := [1, 4]) (x := [0]) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈))
      (p := [1]) (q := [1, 5]) (x := [0]) (qq := C₉) (by decide) (by decide)
    omega
  have hq1 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).quota [1] = C₁ - 6 := by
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
    have h7 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆))
      (p := [1]) (q := [1, 3]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇))
      (p := [1]) (q := [1, 4]) (qq := C₈) (by simp)
    have h9 := BuildState.create_quota_parent
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈))
      (p := [1]) (q := [1, 5]) (qq := C₉) (by simp)
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hnsR : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉) [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns1 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉) [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm012345 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm012345 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns00 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉) [1, 5]) = 0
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
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns14]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns15]
      exact Or.inl (by decide)

/-- After ten creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[0, 2]`, round 6 `[1, 0]`, round 7 `[1, 1]`, round 8 `[1, 2]`, round 9 `[1, 3]`, round 10 `[1, 4]`), with `C₀ = 3` --
so tree `1`'s quota at `[0]` is spent (`C₀ - 3 = 0`) -- `[1, 5]` is the
BFS-designated position: the pending set is `{[1, 5], [0, 0, 0],
[0, 1, 0], [0, 2, 0], [1, 0, 0], [1, 1, 0], [1, 2, 0], [1, 3, 0], [1, 4, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 5]` is
shortest, hence BFS-first. This is the round-11 designation for tree
`1`. -/
theorem BuildState.isBfsDesignated_one_five_of_ten_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ : ℕ) (hC₀ : C₀ = 3) (hC₁ : 5 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).IsBfsDesignated [1, 5] := by
  have hcr : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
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
  have hqR : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).quota [] = 0 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆))
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇))
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈))
      (p := [1]) (q := [1, 4]) (x := []) (qq := C₉) (by decide) (by decide)
    rw [hq] at h1
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).quota [0] = C₀ - 3 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆))
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇))
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈))
      (p := [1]) (q := [1, 4]) (x := [0]) (qq := C₉) (by decide) (by decide)
    omega
  have hq1 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).quota [1] = C₁ - 5 := by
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
    have h7 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆))
      (p := [1]) (q := [1, 2]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇))
      (p := [1]) (q := [1, 3]) (qq := C₈) (by simp)
    have h9 := BuildState.create_quota_parent
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈))
      (p := [1]) (q := [1, 4]) (qq := C₉) (by simp)
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hnsR : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉) [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm012 with rfl | rfl | rfl <;> simp [hcr]
  have hns1 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉) [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01234 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm01234 with rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns00 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉) [1, 4]) = 0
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
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns14]
      exact Or.inl (by decide)

/-- After ten creates (round 1 `[0]`, round 2 `[1]`, round 3 `[0, 0]`,
round 4 `[0, 1]`, round 5 `[0, 2]`, round 6 `[0, 3]`, round 7 `[1, 0]`, round 8 `[1, 1]`, round 9 `[1, 2]`, round 10 `[1, 3]`), with `C₀ = 4` --
so tree `2`'s quota at `[0]` is spent (`C₀ - 4 = 0`) -- `[1, 4]` is the
BFS-designated position: the pending set is `{[1, 4], [0, 0, 0],
[0, 1, 0], [0, 2, 0], [0, 3, 0], [1, 0, 0], [1, 1, 0], [1, 2, 0], [1, 3, 0]}` (`[0]` is not pending since its quota is `0`,
and `[]` is not pending since its quota is `0`), and `[1, 4]` is
shortest, hence BFS-first. This is the round-11 designation for tree
`2`. -/
theorem BuildState.isBfsDesignated_one_four_of_ten_creates {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ : ℕ) (hC₀ : C₀ = 4) (hC₁ : 4 < C₁)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
      C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).IsBfsDesignated [1, 4] := by
  have hcr : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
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
  have hqR : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).quota [] = 0 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆))
      (p := [1]) (q := [1, 1]) (x := []) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇))
      (p := [1]) (q := [1, 2]) (x := []) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈))
      (p := [1]) (q := [1, 3]) (x := []) (qq := C₉) (by decide) (by decide)
    rw [hq] at h1
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).quota [0] = C₀ - 4 := by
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
    have h8 := BuildState.create_quota_other
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆))
      (p := [1]) (q := [1, 1]) (x := [0]) (qq := C₇) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇))
      (p := [1]) (q := [1, 2]) (x := [0]) (qq := C₈) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈))
      (p := [1]) (q := [1, 3]) (x := [0]) (qq := C₉) (by decide) (by decide)
    omega
  have hq1 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).quota [1] = C₁ - 4 := by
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
    have h7 := BuildState.create_quota_parent
      (B := (((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆))
      (p := [1]) (q := [1, 1]) (qq := C₇) (by simp)
    have h8 := BuildState.create_quota_parent
      (B := ((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇))
      (p := [1]) (q := [1, 2]) (qq := C₈) (by simp)
    have h9 := BuildState.create_quota_parent
      (B := (((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈))
      (p := [1]) (q := [1, 3]) (qq := C₉) (by simp)
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hnsR : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉) []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [hcr]
  have hns0 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉) [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm0123 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm0123 with rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns1 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).nextSlot [1] = 4 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉) [1]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm0123 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm0123 with rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns00 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns03 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉) [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0]
      C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1]
        C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉) [1, 3]) = 0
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
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · refine Or.inr ?_
      rw [hrq, hns11]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns12]
      exact Or.inl (by decide)
    · refine Or.inr ?_
      rw [hrq, hns13]
      exact Or.inl (by decide)

/-- After eleven creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 6]`), with `C₀ = 2` and `C₁ = 7` -- so tree `0`'s quotas at `[0]` and `[1]` are spent -- `[0, 0, 0]` is the BFS-designated position: the pending set is the nine next slots under the level-two nodes, all of length 3, and `[0, 0, 0]` is lex-first among them. This is the round-12 designation for tree `0`. -/
theorem BuildState.isBfsDesignated_zero_zero_zero_of_eleven_creates_t0 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 2) (hC₁ : C₁ = 7)
    (hC₂ : 0 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).IsBfsDesignated [0, 0, 0] := by
  have hcr : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))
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
  have hqR : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).quota [0] = C₀ - 2 := by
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
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).quota [1] = C₁ - 7 := by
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
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).quota [0, 0] = C₂ := by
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
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hns00 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns16 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).nextSlot [1, 6] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀) [1, 6]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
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
    · refine Or.inr ?_
      rw [hrq, hns16]
      exact Or.inr ⟨rfl, by decide⟩

/-- After eleven creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 5]`), with `C₀ = 3` and `C₁ = 6` -- so tree `1`'s quotas at `[0]` and `[1]` are spent -- `[0, 0, 0]` is the BFS-designated position: the pending set is the nine next slots under the level-two nodes, all of length 3, and `[0, 0, 0]` is lex-first among them. This is the round-12 designation for tree `1`. -/
theorem BuildState.isBfsDesignated_zero_zero_zero_of_eleven_creates_t1 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 3) (hC₁ : C₁ = 6)
    (hC₂ : 0 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).IsBfsDesignated [0, 0, 0] := by
  have hcr : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))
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
  have hqR : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).quota [0] = C₀ - 3 := by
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
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).quota [1] = C₁ - 6 := by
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
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).quota [0, 0] = C₂ := by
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
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hns00 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inr ⟨rfl, by decide⟩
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

/-- After eleven creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 4]`), with `C₀ = 4` and `C₁ = 5` -- so tree `2`'s quotas at `[0]` and `[1]` are spent -- `[0, 0, 0]` is the BFS-designated position: the pending set is the nine next slots under the level-two nodes, all of length 3, and `[0, 0, 0]` is lex-first among them. This is the round-12 designation for tree `2`. -/
theorem BuildState.isBfsDesignated_zero_zero_zero_of_eleven_creates_t2 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 4) (hC₁ : C₁ = 5)
    (hC₂ : 0 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).IsBfsDesignated [0, 0, 0] := by
  have hcr : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))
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
  have hqR : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).quota [0] = C₀ - 4 := by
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
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).quota [1] = C₁ - 5 := by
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
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).quota [0, 0] = C₂ := by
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
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hns00 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀) [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns01 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns03 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀) [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inr ⟨rfl, by decide⟩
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

/-- After twelve creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 6]`, then the leaf create `[0, 0] -> [0, 0, 0]`), with `C₀ = 2` and `C₁ = 7` -- so tree `0`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 1 > 0` -- `[0, 0, 1]` is the BFS-designated position: `[0, 0, 0]` is already created (quota 0, so not pending), and `[0, 0, 1]` is lex-first among the remaining next slots. This is the round-13 designation for tree `0`. -/
theorem BuildState.isBfsDesignated_zero_zero_one_of_twelve_creates_t0 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 2) (hC₁ : C₁ = 7)
    (hC₂ : 1 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).IsBfsDesignated [0, 0, 1] := by
  have hcr : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))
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
  have hqR : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0] = C₀ - 2 := by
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
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).quota [1] = C₁ - 7 := by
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
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0] = C₂ - 1 := by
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
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq000 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
    BuildState.create_quota_new
  have hns00 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [0, 0] = 1 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0) [0, 0]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm0 : m = 0 := by omega
      rcases hm0 with rfl
      simp [hcr]
  have hns01 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns16 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 6] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 6]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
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
    · refine Or.inr ?_
      rw [hrq, hns16]
      exact Or.inr ⟨rfl, by decide⟩
    · rw [hq000] at hqpos
      omega

/-- After twelve creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 5]`, then the leaf create `[0, 0] -> [0, 0, 0]`), with `C₀ = 3` and `C₁ = 6` -- so tree `1`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 1 > 0` -- `[0, 0, 1]` is the BFS-designated position: `[0, 0, 0]` is already created (quota 0, so not pending), and `[0, 0, 1]` is lex-first among the remaining next slots. This is the round-13 designation for tree `1`. -/
theorem BuildState.isBfsDesignated_zero_zero_one_of_twelve_creates_t1 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 3) (hC₁ : C₁ = 6)
    (hC₂ : 1 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).IsBfsDesignated [0, 0, 1] := by
  have hcr : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))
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
  have hqR : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0] = C₀ - 3 := by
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
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).quota [1] = C₁ - 6 := by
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
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0] = C₂ - 1 := by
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
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq000 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
    BuildState.create_quota_new
  have hns00 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [0, 0] = 1 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0) [0, 0]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm0 : m = 0 := by omega
      rcases hm0 with rfl
      simp [hcr]
  have hns01 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inr ⟨rfl, by decide⟩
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
    · rw [hq000] at hqpos
      omega

/-- After twelve creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 4]`, then the leaf create `[0, 0] -> [0, 0, 0]`), with `C₀ = 4` and `C₁ = 5` -- so tree `2`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 1 > 0` -- `[0, 0, 1]` is the BFS-designated position: `[0, 0, 0]` is already created (quota 0, so not pending), and `[0, 0, 1]` is lex-first among the remaining next slots. This is the round-13 designation for tree `2`. -/
theorem BuildState.isBfsDesignated_zero_zero_one_of_twelve_creates_t2 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 4) (hC₁ : C₁ = 5)
    (hC₂ : 1 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).IsBfsDesignated [0, 0, 1] := by
  have hcr : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))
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
  have hqR : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0] = C₀ - 4 := by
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
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).quota [1] = C₁ - 5 := by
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
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0] = C₂ - 1 := by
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
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq000 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
    BuildState.create_quota_new
  have hns00 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [0, 0] = 1 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0) [0, 0]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      have hm0 : m = 0 := by omega
      rcases hm0 with rfl
      simp [hcr]
  have hns01 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns03 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0) [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inr ⟨rfl, by decide⟩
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
    · rw [hq000] at hqpos
      omega

/-- After thirteen creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 6]`, then the leaf creates `[0, 0] -> [0, 0, 0]` and `[0, 0] -> [0, 0, 1]`), with `C₀ = 2` and `C₁ = 7` -- so tree `0`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 2 > 0` -- `[0, 0, 2]` is the BFS-designated position: `[0, 0, 0]` and `[0, 0, 1]` are already created (quota 0, so not pending), and `[0, 0, 2]` is lex-first among the remaining next slots. This is the round-14 designation for tree `0`. -/
theorem BuildState.isBfsDesignated_zero_zero_two_of_thirteen_creates_t0 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 2) (hC₁ : C₁ = 7)
    (hC₂ : 2 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).IsBfsDesignated [0, 0, 2] := by
  have hcr : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))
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
  have hqR : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0] = C₀ - 2 := by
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
    rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [1] = C₁ - 7 := by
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
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0] = C₂ - 2 := by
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
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq000 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq001 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
    BuildState.create_quota_new
  have hns00 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [0, 0] = 2 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [0, 0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp [hcr]
  have hns01 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns16 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 6] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 6]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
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
    · refine Or.inr ?_
      rw [hrq, hns16]
      exact Or.inr ⟨rfl, by decide⟩
    · rw [hq000] at hqpos
      omega
    · rw [hq001] at hqpos
      omega

/-- After thirteen creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 5]`, then the leaf creates `[0, 0] -> [0, 0, 0]` and `[0, 0] -> [0, 0, 1]`), with `C₀ = 3` and `C₁ = 6` -- so tree `1`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 2 > 0` -- `[0, 0, 2]` is the BFS-designated position: `[0, 0, 0]` and `[0, 0, 1]` are already created (quota 0, so not pending), and `[0, 0, 2]` is lex-first among the remaining next slots. This is the round-14 designation for tree `1`. -/
theorem BuildState.isBfsDesignated_zero_zero_two_of_thirteen_creates_t1 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 3) (hC₁ : C₁ = 6)
    (hC₂ : 2 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).IsBfsDesignated [0, 0, 2] := by
  have hcr : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))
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
  have hqR : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0] = C₀ - 3 := by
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
    rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [1] = C₁ - 6 := by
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
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0] = C₂ - 2 := by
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
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq000 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq001 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
    BuildState.create_quota_new
  have hns00 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [0, 0] = 2 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [0, 0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp [hcr]
  have hns01 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inr ⟨rfl, by decide⟩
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
    · rw [hq000] at hqpos
      omega
    · rw [hq001] at hqpos
      omega

/-- After thirteen creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 4]`, then the leaf creates `[0, 0] -> [0, 0, 0]` and `[0, 0] -> [0, 0, 1]`), with `C₀ = 4` and `C₁ = 5` -- so tree `2`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 2 > 0` -- `[0, 0, 2]` is the BFS-designated position: `[0, 0, 0]` and `[0, 0, 1]` are already created (quota 0, so not pending), and `[0, 0, 2]` is lex-first among the remaining next slots. This is the round-14 designation for tree `2`. -/
theorem BuildState.isBfsDesignated_zero_zero_two_of_thirteen_creates_t2 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 4) (hC₁ : C₁ = 5)
    (hC₂ : 2 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).IsBfsDesignated [0, 0, 2] := by
  have hcr : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))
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
  have hqR : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0] = C₀ - 4 := by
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
    rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [1] = C₁ - 5 := by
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
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0] = C₂ - 2 := by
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
    rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq000 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq001 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
    BuildState.create_quota_new
  have hns00 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [0, 0] = 2 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [0, 0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp [hcr]
  have hns01 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns03 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inr ⟨rfl, by decide⟩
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
    · rw [hq000] at hqpos
      omega
    · rw [hq001] at hqpos
      omega

/-- After fourteen creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 6]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, `[0, 0] -> [0, 0, 1]` and `[0, 0] -> [0, 0, 2]`), with `C₀ = 2` and `C₁ = 7` -- so tree `0`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 3 > 0` -- `[0, 0, 3]` is the BFS-designated position: `[0, 0, 0]`, `[0, 0, 1]` and `[0, 0, 2]` are already created (quota 0, so not pending), and `[0, 0, 3]` is lex-first among the remaining next slots. This is the round-15 designation for tree `0`. -/
theorem BuildState.isBfsDesignated_zero_zero_three_of_fourteen_creates_t0 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 2) (hC₁ : C₁ = 7)
    (hC₂ : 3 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).IsBfsDesignated [0, 0, 3] := by
  have hcr : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))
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
  have hqR : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0] = C₀ - 2 := by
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
    rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [1] = C₁ - 7 := by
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
    rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0] = C₂ - 3 := by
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
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq000 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq001 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq002 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
    BuildState.create_quota_new
  have hns00 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [0, 0] = 3 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [0, 0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> simp [hcr]
  have hns01 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns16 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 6] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 6]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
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
    · refine Or.inr ?_
      rw [hrq, hns16]
      exact Or.inr ⟨rfl, by decide⟩
    · rw [hq000] at hqpos
      omega
    · rw [hq001] at hqpos
      omega
    · rw [hq002] at hqpos
      omega

/-- After fourteen creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 5]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, `[0, 0] -> [0, 0, 1]` and `[0, 0] -> [0, 0, 2]`), with `C₀ = 3` and `C₁ = 6` -- so tree `1`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 3 > 0` -- `[0, 0, 3]` is the BFS-designated position: `[0, 0, 0]`, `[0, 0, 1]` and `[0, 0, 2]` are already created (quota 0, so not pending), and `[0, 0, 3]` is lex-first among the remaining next slots. This is the round-15 designation for tree `1`. -/
theorem BuildState.isBfsDesignated_zero_zero_three_of_fourteen_creates_t1 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 3) (hC₁ : C₁ = 6)
    (hC₂ : 3 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).IsBfsDesignated [0, 0, 3] := by
  have hcr : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))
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
  have hqR : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0] = C₀ - 3 := by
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
    rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [1] = C₁ - 6 := by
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
    rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0] = C₂ - 3 := by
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
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq000 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq001 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq002 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
    BuildState.create_quota_new
  have hns00 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [0, 0] = 3 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [0, 0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> simp [hcr]
  have hns01 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inr ⟨rfl, by decide⟩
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
    · rw [hq000] at hqpos
      omega
    · rw [hq001] at hqpos
      omega
    · rw [hq002] at hqpos
      omega

/-- After fourteen creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 4]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, `[0, 0] -> [0, 0, 1]` and `[0, 0] -> [0, 0, 2]`), with `C₀ = 4` and `C₁ = 5` -- so tree `2`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 3 > 0` -- `[0, 0, 3]` is the BFS-designated position: `[0, 0, 0]`, `[0, 0, 1]` and `[0, 0, 2]` are already created (quota 0, so not pending), and `[0, 0, 3]` is lex-first among the remaining next slots. This is the round-15 designation for tree `2`. -/
theorem BuildState.isBfsDesignated_zero_zero_three_of_fourteen_creates_t2 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 4) (hC₁ : C₁ = 5)
    (hC₂ : 3 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).IsBfsDesignated [0, 0, 3] := by
  have hcr : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))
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
  have hqR : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0] = C₀ - 4 := by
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
    rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [1] = C₁ - 5 := by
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
    rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0] = C₂ - 3 := by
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
    rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq000 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 0] = 0 := by
    have h1 : ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).quota [0, 0, 0] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0)
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 0]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq001 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq002 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
    BuildState.create_quota_new
  have hns00 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [0, 0] = 3 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [0, 0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> simp [hcr]
  have hns01 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns03 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inr ⟨rfl, by decide⟩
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
    · rw [hq000] at hqpos
      omega
    · rw [hq001] at hqpos
      omega
    · rw [hq002] at hqpos
      omega

/-- After fifteen creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 6]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, `[0, 0] -> [0, 0, 1]`, `[0, 0] -> [0, 0, 2]` and `[0, 0] -> [0, 0, 3]`), with `C₀ = 2` and `C₁ = 7` -- so tree `0`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 4 > 0` -- `[0, 0, 4]` is the BFS-designated position: `[0, 0, 0]`, `[0, 0, 1]`, `[0, 0, 2]` and `[0, 0, 3]` are already created (quota 0, so not pending), and `[0, 0, 4]` is lex-first among the remaining next slots. This is the round-16 designation for tree `0`. -/
theorem BuildState.isBfsDesignated_zero_zero_four_of_fifteen_creates_t0 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 2) (hC₁ : C₁ = 7)
    (hC₂ : 4 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).IsBfsDesignated [0, 0, 4] := by
  have hcr : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))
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
  have hqR : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0] = C₀ - 2 := by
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
    rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [1] = C₁ - 7 := by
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
    rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0] = C₂ - 4 := by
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
    rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq000 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 0] = 0 := by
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
    rw [h4, h3, h2]
    exact h1
  have hq001 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq002 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq003 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
    BuildState.create_quota_new
  have hns00 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [0, 0] = 4 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [0, 0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns16 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 6] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 6]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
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
    · refine Or.inr ?_
      rw [hrq, hns16]
      exact Or.inr ⟨rfl, by decide⟩
    · rw [hq000] at hqpos
      omega
    · rw [hq001] at hqpos
      omega
    · rw [hq002] at hqpos
      omega
    · rw [hq003] at hqpos
      omega

/-- After fifteen creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 5]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, `[0, 0] -> [0, 0, 1]`, `[0, 0] -> [0, 0, 2]` and `[0, 0] -> [0, 0, 3]`), with `C₀ = 3` and `C₁ = 6` -- so tree `1`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 4 > 0` -- `[0, 0, 4]` is the BFS-designated position: `[0, 0, 0]`, `[0, 0, 1]`, `[0, 0, 2]` and `[0, 0, 3]` are already created (quota 0, so not pending), and `[0, 0, 4]` is lex-first among the remaining next slots. This is the round-16 designation for tree `1`. -/
theorem BuildState.isBfsDesignated_zero_zero_four_of_fifteen_creates_t1 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 3) (hC₁ : C₁ = 6)
    (hC₂ : 4 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).IsBfsDesignated [0, 0, 4] := by
  have hcr : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))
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
  have hqR : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0] = C₀ - 3 := by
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
    rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [1] = C₁ - 6 := by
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
    rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0] = C₂ - 4 := by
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
    rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq000 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 0] = 0 := by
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
    rw [h4, h3, h2]
    exact h1
  have hq001 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq002 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq003 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
    BuildState.create_quota_new
  have hns00 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [0, 0] = 4 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [0, 0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inr ⟨rfl, by decide⟩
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
    · rw [hq000] at hqpos
      omega
    · rw [hq001] at hqpos
      omega
    · rw [hq002] at hqpos
      omega
    · rw [hq003] at hqpos
      omega

/-- After fifteen creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 4]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, `[0, 0] -> [0, 0, 1]`, `[0, 0] -> [0, 0, 2]` and `[0, 0] -> [0, 0, 3]`), with `C₀ = 4` and `C₁ = 5` -- so tree `2`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 4 > 0` -- `[0, 0, 4]` is the BFS-designated position: `[0, 0, 0]`, `[0, 0, 1]`, `[0, 0, 2]` and `[0, 0, 3]` are already created (quota 0, so not pending), and `[0, 0, 4]` is lex-first among the remaining next slots. This is the round-16 designation for tree `2`. -/
theorem BuildState.isBfsDesignated_zero_zero_four_of_fifteen_creates_t2 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 4) (hC₁ : C₁ = 5)
    (hC₂ : 4 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).IsBfsDesignated [0, 0, 4] := by
  have hcr : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))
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
  have hqR : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0] = C₀ - 4 := by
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
    rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [1] = C₁ - 5 := by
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
    rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0] = C₂ - 4 := by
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
    rw [h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq000 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 0] = 0 := by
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
    rw [h4, h3, h2]
    exact h1
  have hq001 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 1] = 0 := by
    have h1 : (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).quota [0, 0, 1] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0)
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 1]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq002 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq003 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
    BuildState.create_quota_new
  have hns00 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [0, 0] = 4 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [0, 0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns03 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inr ⟨rfl, by decide⟩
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
    · rw [hq000] at hqpos
      omega
    · rw [hq001] at hqpos
      omega
    · rw [hq002] at hqpos
      omega
    · rw [hq003] at hqpos
      omega

/-- After sixteen creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 6]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, `[0, 0] -> [0, 0, 1]`, `[0, 0] -> [0, 0, 2]`, `[0, 0] -> [0, 0, 3]` and `[0, 0] -> [0, 0, 4]`), with `C₀ = 2` and `C₁ = 7` -- so tree `0`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 5 > 0` -- `[0, 0, 5]` is the BFS-designated position: `[0, 0, 0]`, `[0, 0, 1]`, `[0, 0, 2]`, `[0, 0, 3]` and `[0, 0, 4]` are already created (quota 0, so not pending), and `[0, 0, 5]` is lex-first among the remaining next slots. This is the round-17 designation for tree `0`. -/
theorem BuildState.isBfsDesignated_zero_zero_five_of_sixteen_creates_t0 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 2) (hC₁ : C₁ = 7)
    (hC₂ : 5 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).IsBfsDesignated [0, 0, 5] := by
  have hcr : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))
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
  have hqR : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0] = C₀ - 2 := by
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
    rw [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [1] = C₁ - 7 := by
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
    rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0] = C₂ - 5 := by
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
    rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq000 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 0] = 0 := by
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
    rw [h5, h4, h3, h2]
    exact h1
  have hq001 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 1] = 0 := by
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
    rw [h4, h3, h2]
    exact h1
  have hq002 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq003 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 3] = 0 := by
    have h1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq004 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 4] = 0 :=
    BuildState.create_quota_new
  have hns00 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [0, 0] = 5 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [0, 0]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns16 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 6] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [1] [1, 0] C₄).create [1] [1, 1] C₅).create [1] [1, 2] C₆).create [1] [1, 3] C₇).create [1] [1, 4] C₈).create [1] [1, 5] C₉).create [1] [1, 6] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 6]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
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
    · refine Or.inr ?_
      rw [hrq, hns16]
      exact Or.inr ⟨rfl, by decide⟩
    · rw [hq000] at hqpos
      omega
    · rw [hq001] at hqpos
      omega
    · rw [hq002] at hqpos
      omega
    · rw [hq003] at hqpos
      omega
    · rw [hq004] at hqpos
      omega

/-- After sixteen creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 5]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, `[0, 0] -> [0, 0, 1]`, `[0, 0] -> [0, 0, 2]`, `[0, 0] -> [0, 0, 3]` and `[0, 0] -> [0, 0, 4]`), with `C₀ = 3` and `C₁ = 6` -- so tree `1`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 5 > 0` -- `[0, 0, 5]` is the BFS-designated position: `[0, 0, 0]`, `[0, 0, 1]`, `[0, 0, 2]`, `[0, 0, 3]` and `[0, 0, 4]` are already created (quota 0, so not pending), and `[0, 0, 5]` is lex-first among the remaining next slots. This is the round-17 designation for tree `1`. -/
theorem BuildState.isBfsDesignated_zero_zero_five_of_sixteen_creates_t1 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 3) (hC₁ : C₁ = 6)
    (hC₂ : 5 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).IsBfsDesignated [0, 0, 5] := by
  have hcr : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))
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
  have hqR : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0] = C₀ - 3 := by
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
    rw [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [1] = C₁ - 6 := by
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
    rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0] = C₂ - 5 := by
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
    rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq000 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 0] = 0 := by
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
    rw [h5, h4, h3, h2]
    exact h1
  have hq001 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 1] = 0 := by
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
    rw [h4, h3, h2]
    exact h1
  have hq002 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq003 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 3] = 0 := by
    have h1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq004 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 4] = 0 :=
    BuildState.create_quota_new
  have hns00 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [0, 0] = 5 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [0, 0]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns15 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 5] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [1] [1, 0] C₅).create [1] [1, 1] C₆).create [1] [1, 2] C₇).create [1] [1, 3] C₈).create [1] [1, 4] C₉).create [1] [1, 5] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 5]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inr ⟨rfl, by decide⟩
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
    · rw [hq000] at hqpos
      omega
    · rw [hq001] at hqpos
      omega
    · rw [hq002] at hqpos
      omega
    · rw [hq003] at hqpos
      omega
    · rw [hq004] at hqpos
      omega

/-- After sixteen creates (round 1 `[0]`, round 2 `[1]`, then the nine level-two creates ending at `[1, 4]`, then the leaf creates `[0, 0] -> [0, 0, 0]`, `[0, 0] -> [0, 0, 1]`, `[0, 0] -> [0, 0, 2]`, `[0, 0] -> [0, 0, 3]` and `[0, 0] -> [0, 0, 4]`), with `C₀ = 4` and `C₁ = 5` -- so tree `2`'s quotas at `[0]` and `[1]` are spent, and `quota [0, 0] = C₂ - 5 > 0` -- `[0, 0, 5]` is the BFS-designated position: `[0, 0, 0]`, `[0, 0, 1]`, `[0, 0, 2]`, `[0, 0, 3]` and `[0, 0, 4]` are already created (quota 0, so not pending), and `[0, 0, 5]` is lex-first among the remaining next slots. This is the round-17 designation for tree `2`. -/
theorem BuildState.isBfsDesignated_zero_zero_five_of_sixteen_creates_t2 {B : BuildState}
    (C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ C₁₀ : ℕ) (hC₀ : C₀ = 4) (hC₁ : C₁ = 5)
    (hC₂ : 5 < C₂)
    (hcreated : B.created = {[]}) (hns : B.nextSlot [] = 0)
    (hq : B.quota [] = 2) :
    ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).IsBfsDesignated [0, 0, 5] := by
  have hcr : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]} := by
    ext x
    simp only [BuildState.create_mem_created, hcreated, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))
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
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))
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
  have hqR : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [] = 0 := by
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
    rw [hq] at h1
    rw [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hq0 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0] = C₀ - 4 := by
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
    rw [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq1 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [1] = C₁ - 5 := by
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
    rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq00 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0] = C₂ - 5 := by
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
    rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    omega
  have hq000 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 0] = 0 := by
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
    rw [h5, h4, h3, h2]
    exact h1
  have hq001 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 1] = 0 := by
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
    rw [h4, h3, h2]
    exact h1
  have hq002 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 2] = 0 := by
    have h1 : ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).quota [0, 0, 2] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0)
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 2]) (qq := 0) (by decide) (by decide)
    rw [h3, h2]
    exact h1
  have hq003 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 3] = 0 := by
    have h1 : (((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).quota [0, 0, 3] = 0 :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0)
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 0, 3]) (qq := 0) (by decide) (by decide)
    rw [h2]
    exact h1
  have hq004 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).quota [0, 0, 4] = 0 :=
    BuildState.create_quota_new
  have hns00 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [0, 0] = 5 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [0, 0]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> simp [hcr]
  have hns01 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns02 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [0, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [0, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns03 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [0, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [0, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns10 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 0] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns11 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 1] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns12 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 2] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 2]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns13 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 3] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 3]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  have hns14 : ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).nextSlot [1, 4] = 0 := by
    show Nat.find (exists_missing_slot
      ((((((((((((((((B.create [] [0] C₀).create [] [1] C₁).create [0] [0, 0] C₂).create [0] [0, 1] C₃).create [0] [0, 2] C₄).create [0] [0, 3] C₅).create [1] [1, 0] C₆).create [1] [1, 1] C₇).create [1] [1, 2] C₈).create [1] [1, 3] C₉).create [1] [1, 4] C₁₀).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0) [1, 4]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr]
      decide
    · intro m hm
      omega
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨[0, 0], by rw [hcr]; simp, by rw [hq00]; omega, by rw [hns00]; rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqpos, hrq⟩ := hr
    simp only [hcr, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqR] at hqpos
      omega
    · rw [hq0, hC₀] at hqpos
      omega
    · rw [hq1, hC₁] at hqpos
      omega
    · exact Or.inl (by rw [hrq, hns00]; rfl)
    · refine Or.inr ?_
      rw [hrq, hns01]
      exact Or.inr ⟨rfl, by decide⟩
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
    · rw [hq000] at hqpos
      omega
    · rw [hq001] at hqpos
      omega
    · rw [hq002] at hqpos
      omega
    · rw [hq003] at hqpos
      omega
    · rw [hq004] at hqpos
      omega


end E3BfsOrder

end Erdos592
