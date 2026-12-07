/-
Brick 7 (part 7, step 1): the Ramsey dichotomy (paper step 3, (R-dich)) —
the combinatorial core.

Sources: Schipperus's thesis (`countable.tex`, § "A Ramsey Dichotomy"),
our paper (`erdos592_paper.tex`, §2.3 "The game and the dichotomy
strategy"), and the restatement (`erdos592_schipperus_restatement.md`,
§7; `erdos592_gamma3_assembly.md`, §3).

The dichotomy theorem: given a colouring `χ`, there is an infinite
`H ⊆ ω` such that, when Builder plays sufficiently large in `H`, either
Architect has a winning strategy `σ` or every sufficiently large Builder
play wins. Its proof (thesis § "A Ramsey Dichotomy") is an induction on
game positions plus the Nash–Williams theorem, with a diagonalisation
over a decreasing sequence of infinite sets. This file builds the
combinatorial core that the induction consumes:

* `IsInitSeg`: the initial-segment relation on finite sets of naturals
  (`s` is an initial segment of `t` if `s ⊆ t` and every element of `t`
  outside `s` exceeds every element of `s`), with its order API.
* `Block`: a set of finite sets with no element a (proper) initial
  segment of another — the Nash–Williams input — with its API
  (subsets, restriction to `[H]^<ω`, uniform cardinality, sections).
* `NashWilliams`: the Nash–Williams statement itself, as a `def`
  (its proof is the remaining hard step of (R-dich); see below).
* `diagSeq` / `diagSet`: the diagonalisation over a decreasing
  sequence of infinite sets (the `H = {h₀, h₁, …}` of the dichotomy
  proof, where `hₘ` is the `m`-th element of `Hₘ`): the diagonal set
  is infinite and its `n`-tail lies in `Hₙ`.

Two design records (so no later round takes a wrong shortcut):

* The uniform-cardinality shortcut does NOT discharge the dichotomy.
  The Builder's replies in the thesis game do not alternate with the
  Architect's moves ("the Builder continues to chose elements untill
  he comes to a point where a decision must be made and then the
  Architect will provide the necessary size and the Builder can
  continue", thesis § "A Game", line ~1003): between two Architect
  moves the Builder may make several moves, so the sets `Yₙ` in the
  dichotomy proof need not have uniform cardinality. Full
  Nash–Williams is genuinely needed; `block_of_uniform_card` is
  recorded only as a tool for other uses.
* The block lemma for the game — for a fixed Architect-turn position
  `P` and Architect move `M`, the set `{s | P ⌢ M ⌢ s is a position
  and the next move is the Architect}` is a block — is the interface
  between the game and Nash–Williams. It cannot be stated yet: the
  pair game (positions, turns, `⌢`) does not exist in Lean; the
  three-tree iteration (`ThreeIterState`) is the simultaneous-game
  machinery, not the pair game. Stating and proving the block lemma
  belongs to the round that builds the pair game.

Next steps for (R-dich): prove `NashWilliams` (rank induction over
the tree of finite sets with no initial segment in the block, or a
literature-backed route — the thesis cites it as Nash–Williams [4]
without proof); then the position induction (the dichotomy theorem
itself, on the pair game); then the finite-cover corollary (refine a
winning `σ` to a single class); then discharge the assembly's `hDich`
together with the Builder branch (R-build).
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Monotone.Basic

open Classical

namespace Erdos592

section InitSeg

/-- `s` is an initial segment of `t` (as finite sets of naturals): `s ⊆ t`
and every element of `t` outside `s` exceeds every element of `s`.
Equivalently, the increasing enumeration of `s` is a prefix of the
increasing enumeration of `t`. -/
def IsInitSeg (s t : Finset ℕ) : Prop :=
  s ⊆ t ∧ ∀ x ∈ t, x ∉ s → ∀ y ∈ s, y < x

/-- The empty set is an initial segment of everything. -/
theorem isInitSeg_empty (t : Finset ℕ) : IsInitSeg ∅ t :=
  ⟨Finset.empty_subset _, fun _ _ _ y hy => (Finset.notMem_empty y hy).elim⟩

/-- Initial segments are reflexive. -/
theorem isInitSeg_refl (s : Finset ℕ) : IsInitSeg s s :=
  ⟨Finset.Subset.refl _, fun _x hx hnx _ _ => absurd hx hnx⟩

/-- Initial segments are transitive. -/
theorem isInitSeg_trans {s t u : Finset ℕ} (h1 : IsInitSeg s t) (h2 : IsInitSeg t u) :
    IsInitSeg s u := by
  refine ⟨Finset.Subset.trans h1.1 h2.1, fun x hxU hxns y hy => ?_⟩
  by_cases hxt : x ∈ t
  · exact h1.2 x hxt hxns y hy
  · exact h2.2 x hxU hxt y (h1.1 hy)

/-- Initial segments are antisymmetric. -/
theorem isInitSeg_antisymm {s t : Finset ℕ} (h1 : IsInitSeg s t) (h2 : IsInitSeg t s) :
    s = t :=
  Finset.Subset.antisymm h1.1 h2.1

/-- An initial segment is a subset. -/
theorem isInitSeg_subset {s t : Finset ℕ} (h : IsInitSeg s t) : s ⊆ t := h.1

/-- An initial segment is no larger (in cardinality) than its host. -/
theorem isInitSeg_card_le {s t : Finset ℕ} (h : IsInitSeg s t) : s.card ≤ t.card :=
  Finset.card_le_card h.1

/-- An initial segment of the same cardinality is the whole set. -/
theorem isInitSeg_eq_of_card_eq {s t : Finset ℕ} (h : IsInitSeg s t)
    (hc : s.card = t.card) : s = t :=
  Finset.eq_of_subset_of_card_le h.1 (le_of_eq hc.symm)

/-- A proper initial segment is a proper subset. -/
theorem isInitSeg_ssubset_of_ne {s t : Finset ℕ} (h : IsInitSeg s t) (hne : s ≠ t) :
    s ⊂ t :=
  Finset.ssubset_iff_subset_ne.mpr ⟨h.1, hne⟩

/-- A proper initial segment is strictly smaller in cardinality. -/
theorem isInitSeg_card_lt_of_ne {s t : Finset ℕ} (h : IsInitSeg s t) (hne : s ≠ t) :
    s.card < t.card :=
  Finset.card_lt_card (isInitSeg_ssubset_of_ne h hne)

/-- Two initial segments of the same set are comparable: the
initial segments of `t` are totally ordered by inclusion. -/
theorem isInitSeg_total {s s' t : Finset ℕ} (h : IsInitSeg s t) (h' : IsInitSeg s' t) :
    s ⊆ s' ∨ s' ⊆ s := by
  by_cases hss : s ⊆ s'
  · exact Or.inl hss
  · right
    obtain ⟨y, hy, hyns'⟩ := Finset.not_subset.mp hss
    intro x hx
    by_contra hxns
    have hyT : y ∈ t := h.1 hy
    have hxT : x ∈ t := h'.1 hx
    have hxy : x < y := h'.2 y hyT hyns' x hx
    have hyx : y < x := h.2 x hxT hxns y hy
    exact absurd (lt_trans hxy hyx) (lt_irrefl _)

/-- Adding a fresh larger element to the host keeps an initial segment
an initial segment. -/
theorem isInitSeg_insert_right {s t : Finset ℕ} {n : ℕ} (h : IsInitSeg s t)
    (hn : ∀ y ∈ s, y < n) : IsInitSeg s (insert n t) := by
  refine ⟨Finset.Subset.trans h.1 (Finset.subset_insert n t), fun x hx hxn y hy => ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hxt
  · exact hn y hy
  · exact h.2 x hxt hxn y hy

end InitSeg

section Block

/-- A set `B` of finite sets of naturals is a block if no element of `B`
is a (proper) initial segment of another element of `B` (thesis § "A
Ramsey Dichotomy", Definition). Since `IsInitSeg` is reflexive, this is
stated as: an initial segment of a member that is itself a member must
be equal to it. -/
def Block (B : Set (Finset ℕ)) : Prop :=
  ∀ s ∈ B, ∀ t ∈ B, IsInitSeg s t → s = t

/-- The empty set is a block. -/
theorem block_empty : Block ∅ :=
  fun s hs _ _ _ => absurd hs (Set.notMem_empty s)

/-- A singleton is a block. -/
theorem block_singleton (s : Finset ℕ) : Block {s} := by
  intro a ha b hb _
  rw [Set.mem_singleton_iff] at ha hb
  rw [ha, hb]

/-- A subset of a block is a block. -/
theorem Block.mono {B B' : Set (Finset ℕ)} (h : Block B') (hsub : B ⊆ B') :
    Block B :=
  fun s hs t ht hseg => h s (hsub hs) t (hsub ht) hseg

/-- Restricting a block to the finite subsets of `H` keeps it a block. -/
theorem Block.restrict (B : Set (Finset ℕ)) (H : Set ℕ) (hB : Block B) :
    Block (B ∩ {s : Finset ℕ | (s : Set ℕ) ⊆ H}) :=
  hB.mono Set.inter_subset_left

/-- A family of finite sets all of the same cardinality is a block: a
proper initial segment is strictly smaller (see
`isInitSeg_card_lt_of_ne`), so it cannot have the same cardinality. -/
theorem block_of_uniform_card {B : Set (Finset ℕ)} {k : ℕ}
    (h : ∀ s ∈ B, s.card = k) : Block B := by
  intro s hs t ht hseg
  by_contra hne
  have hlt := isInitSeg_card_lt_of_ne hseg hne
  rw [h s hs, h t ht] at hlt
  exact lt_irrefl k hlt

/-- The section of a block above `n`: the sets `s` (all of whose
elements exceed `n`) with `{n} ∪ s ∈ B` form a block. Sections are
what the Nash–Williams induction consumes. -/
theorem Block.section {B : Set (Finset ℕ)} (hB : Block B) (n : ℕ) :
    Block {s : Finset ℕ | ∃ t ∈ B, t = insert n s ∧ n ∉ s ∧ ∀ y ∈ s, n < y} := by
  intro s hs t ht hseg
  obtain ⟨u, huB, rfl, hns, hlt⟩ := hs
  obtain ⟨v, hvB, rfl, hnt, hlt'⟩ := ht
  have hseg' : IsInitSeg (insert n s) (insert n t) := by
    refine ⟨Finset.insert_subset_insert n hseg.1, fun x hx hxn y hy => ?_⟩
    rcases Finset.mem_insert.mp hx with hxn_eq | hxt
    · rw [hxn_eq] at hxn
      exact absurd (Finset.mem_insert_self n s) hxn
    · have hxns : x ∉ s := fun hxs => hxn (Finset.mem_insert_of_mem hxs)
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact hlt' x hxt
      · exact hseg.2 x hxt hxns y hys
  have heq := hB _ huB _ hvB hseg'
  have herase := congrArg (fun w : Finset ℕ => w.erase n) heq
  rwa [Finset.erase_insert hns, Finset.erase_insert hnt] at herase

end Block

section NashWilliams

/-- The Nash–Williams theorem (thesis § "A Ramsey Dichotomy", Theorem):
if `B` is a block and `χ : B → 2`, there is an infinite `H ⊆ ω` on
which `χ` is constant (on `B ∩ [H]^<ω`). Stated as a `def` so the
dichotomy induction can consume it as an explicit hypothesis; proving
it is the remaining hard step of (R-dich). -/
def NashWilliams (B : Set (Finset ℕ)) (χ : Finset ℕ → Fin 2) : Prop :=
  ∃ H : Set ℕ, H.Infinite ∧ ∃ c : Fin 2, ∀ s ∈ B, (s : Set ℕ) ⊆ H → χ s = c

/-- Nash–Williams holds vacuously for the empty block. -/
theorem nashWilliams_empty (χ : Finset ℕ → Fin 2) : NashWilliams ∅ χ :=
  ⟨Set.univ, Set.infinite_univ, 0, fun s hs => absurd hs (Set.notMem_empty s)⟩

/-- Nash–Williams for a block implies it for any sub-block (with the
same colouring). -/
theorem nashWilliams_mono {B B' : Set (Finset ℕ)} {χ : Finset ℕ → Fin 2}
    (h : NashWilliams B' χ) (hsub : B ⊆ B') : NashWilliams B χ := by
  obtain ⟨H, hHinf, c, hc⟩ := h
  exact ⟨H, hHinf, c, fun s hs hsubH => hc s (hsub hs) hsubH⟩

end NashWilliams

section Diagonal

/-- The diagonal sequence over a sequence of infinite sets: `diagSeq H hH n`
is an element of `H n` larger than all previous diagonal elements
(chosen with `Set.Infinite.exists_gt`). This is the `H = {h₀, h₁, …}`
of the dichotomy proof, where `hₘ` is the `m`-th element of `Hₘ`. -/
noncomputable def diagSeq (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) : ℕ → ℕ
  | 0 => ((hH 0).exists_gt 0).choose
  | n + 1 => ((hH (n + 1)).exists_gt (diagSeq H hH n)).choose

/-- The `0`-th diagonal element is the chosen element of `H 0`. -/
theorem diagSeq_zero (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) :
    diagSeq H hH 0 = ((hH 0).exists_gt 0).choose :=
  rfl

/-- The `(n+1)`-st diagonal element is the chosen element of `H (n+1)`
above the `n`-th. -/
theorem diagSeq_succ (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) (n : ℕ) :
    diagSeq H hH (n + 1) = ((hH (n + 1)).exists_gt (diagSeq H hH n)).choose :=
  rfl

/-- Each diagonal element lies in its set. -/
theorem diagSeq_mem (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) (n : ℕ) :
    diagSeq H hH n ∈ H n := by
  induction n with
  | zero =>
    rw [diagSeq_zero]
    exact ((hH 0).exists_gt 0).choose_spec.1
  | succ n ih =>
    rw [diagSeq_succ]
    exact ((hH (n + 1)).exists_gt (diagSeq H hH n)).choose_spec.1

/-- The diagonal sequence is strictly increasing. -/
theorem diagSeq_lt_succ (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) (n : ℕ) :
    diagSeq H hH n < diagSeq H hH (n + 1) := by
  rw [diagSeq_succ]
  exact ((hH (n + 1)).exists_gt (diagSeq H hH n)).choose_spec.2

/-- The diagonal sequence is strictly monotone. -/
theorem diagSeq_strictMono (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) :
    StrictMono (diagSeq H hH) :=
  strictMono_nat_of_lt_succ (diagSeq_lt_succ H hH)

/-- The diagonal set: the range of the diagonal sequence. -/
noncomputable def diagSet (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) : Set ℕ :=
  Set.range (diagSeq H hH)

/-- The diagonal set is infinite. -/
theorem diagSet_infinite (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) :
    (diagSet H hH).Infinite :=
  Set.infinite_range_of_injective (diagSeq_strictMono H hH).injective

/-- For a decreasing sequence of sets, the `m`-th diagonal element (with
`m ≥ n`) lies in `H n`: the diagonal is eventually inside every `H n`. -/
theorem diagSeq_mem_of_le {H : ℕ → Set ℕ} (hH : ∀ n, (H n).Infinite)
    (hdec : Antitone H) {n m : ℕ} (hmn : n ≤ m) :
    diagSeq H hH m ∈ H n :=
  hdec hmn (diagSeq_mem H hH m)

/-- The `n`-tail of the diagonal sequence lies in `H n`. -/
theorem diagSet_tail_subset {H : ℕ → Set ℕ} (hH : ∀ n, (H n).Infinite)
    (hdec : Antitone H) (n : ℕ) :
    Set.range (fun m => diagSeq H hH (m + n)) ⊆ H n := by
  intro x hx
  obtain ⟨m, rfl⟩ := hx
  exact diagSeq_mem_of_le hH hdec (Nat.le_add_left n m)

/-- Diagonalisation: from a decreasing sequence of infinite sets, an
infinite set whose `n`-tail lies in `H n` for every `n`. This is the
diagonal step of the dichotomy proof (thesis § "A Ramsey Dichotomy":
`H = {h₀, h₁, …}` with `hₘ` the `m`-th element of `Hₘ`). -/
theorem exists_diagonal {H : ℕ → Set ℕ} (hH : ∀ n, (H n).Infinite)
    (hdec : Antitone H) :
    ∃ D : Set ℕ, D.Infinite ∧
      ∀ n, Set.range (fun m => diagSeq H hH (m + n)) ⊆ H n :=
  ⟨diagSet H hH, diagSet_infinite H hH, fun n => diagSet_tail_subset hH hdec n⟩

end Diagonal

end Erdos592
