/-
Brick 3 (part 1): convex partitions of `Seq T`, the sets `X(T,D)` and
`G(T,D)`, splitting nodes, and the `Δ`-labels of Schipperus's thesis
(`countable.tex`, § "Combinatorics of ω^(ω^β)" and § "Good Partitions").

Formalisation decisions (see `erdos592_lean_survey.md` §3, brick 3):

* A convex partition `D` of `Seq T` is a `Finset (Finset ℕ)` of nonempty,
  pairwise disjoint classes whose union is `Seq T` and which are convex
  in `Seq T` (the thesis: for `k₁, k₂ ∈ Dᵢ`, `[k₁, k₂] ∩ Dⱼ = ∅` for
  `j ≠ i`). The classes are ordered by their maxima; the last class is
  the one containing the largest element of `Seq T`, so `X(T,D)` — the
  terminal nodes carrying the maxima of all but the last class — is the
  set of class maxima that are not the largest element of `Seq T`.

* Nodes of `T` are identified with the subtrees rooted at them
  (`IsSubtreeOf`). A node is in `G(T,D)` iff one of its terminal values
  is in `X(T,D)`; this is the upward closure of `X(T,D)`, since a
  subtree contains an `X`-leaf iff one of its terminal values is an
  `X`-value.

* `Δ_x(D)` is a `Set ℕ`, uniform over the three node kinds (dispatched
  on the label `α_x`): a leaf carries its singleton terminal value; a
  successor node carries the indices of its `G`-successors together
  with the terminal index; a limit node carries `δ_x(D)` together with
  the ladder position of its unique successor. `δ_x(D)` is a `Set ℕ`
  (not a `Finset`): without ladder hypotheses it can genuinely be
  infinite, since a splitting node below `x` can satisfy the interval
  condition for many `n` if the ladder is not strictly monotone.
  Finiteness of `δ_x(D)` under a strictly monotone cofinal ladder is
  part 2. For `n = 0` the interval `(α_x(-1), α_x(0)]` is read as
  `[0, α_x(0)]` (the thesis is silent on `n = 0`; this is the completion
  making `δ_x` record every splitting node below `x`).

The `good` conditions (which need the lexicographic order `<_lex` on
nodes) and the reconstruction proposition ("`Δ` determines `G`,
`G` determines `D`") are part 2.
-/

import Erdos592.WTree
import Erdos592.WOrderSucc
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Finset.Max

open Ordinal
open Classical

universe u

namespace Erdos592

variable {fund : Ordinal.{u} → ℕ → Ordinal.{u}}

section ConvexPartition

/-- A convex partition of a finite set `S ⊆ ℕ`: a finite family of
nonempty classes whose union is `S`, pairwise disjoint, and convex:
if two points of a class straddle a point of `S`, that point lies in
the class too. This is Schipperus's convex partition of `Seq T`. -/
structure IsConvexPartition (S : Finset ℕ) (D : Finset (Finset ℕ)) : Prop where
  nonempty : ∀ C ∈ D, C.Nonempty
  cover : D.biUnion id = S
  disjoint : (D : Set (Finset ℕ)).PairwiseDisjoint id
  convex : ∀ C ∈ D, ∀ a b : ℕ, a ∈ C → b ∈ C → ∀ c : ℕ, c ∈ S → a ≤ c → c ≤ b →
    c ∈ C

theorem IsConvexPartition.subset {S : Finset ℕ} {D : Finset (Finset ℕ)}
    (hD : IsConvexPartition S D) {C : Finset ℕ} (hC : C ∈ D) : C ⊆ S := by
  rw [← hD.cover]
  exact Finset.subset_biUnion_of_mem id hC

theorem IsConvexPartition.exists_class {S : Finset ℕ} {D : Finset (Finset ℕ)}
    (hD : IsConvexPartition S D) {n : ℕ} (hn : n ∈ S) : ∃ C ∈ D, n ∈ C := by
  have h : n ∈ D.biUnion id := by
    rw [hD.cover]
    exact hn
  rwa [Finset.mem_biUnion] at h

theorem IsConvexPartition.exists_unique_class {S : Finset ℕ}
    {D : Finset (Finset ℕ)} (hD : IsConvexPartition S D) {n : ℕ} (hn : n ∈ S) :
    ∃! C, C ∈ D ∧ n ∈ C := by
  obtain ⟨C₀, hC₀, hn₀⟩ := hD.exists_class hn
  refine ⟨C₀, ⟨hC₀, hn₀⟩, ?_⟩
  intro C ⟨hC, hnC⟩
  by_contra hne
  have hdis : Disjoint C₀ C := hD.disjoint hC₀ hC (fun h => hne h.symm)
  exact (Finset.disjoint_left.mp hdis) hn₀ hnC

/-- `n` is the maximum of its class in `D`. -/
def isClassMax (D : Finset (Finset ℕ)) (n : ℕ) : Prop :=
  ∃ C ∈ D, n ∈ C ∧ ∀ m ∈ C, m ≤ n

/-- `X(T,D)` as a set of terminal values: the maxima of all but the
last class of `D` (the last class is the one containing the largest
element of `S`, so "all but the last" is "a class maximum that is not
the largest element of `S`"). -/
noncomputable def Xvals (S : Finset ℕ) (D : Finset (Finset ℕ)) : Finset ℕ :=
  S.filter (fun n => isClassMax D n ∧ ∃ m ∈ S, n < m)

theorem mem_Xvals_iff {S : Finset ℕ} {D : Finset (Finset ℕ)} {n : ℕ} :
    n ∈ Xvals S D ↔ n ∈ S ∧ (isClassMax D n ∧ ∃ m ∈ S, n < m) :=
  Finset.mem_filter

theorem Xvals_subset {S : Finset ℕ} {D : Finset (Finset ℕ)} : Xvals S D ⊆ S :=
  Finset.filter_subset _ _

/-- The largest element of `S` is the maximum of the last class, hence
never in `X(T,D)`. -/
theorem max'_not_mem_Xvals {S : Finset ℕ} {D : Finset (Finset ℕ)}
    (hS : S.Nonempty) : S.max' hS ∉ Xvals S D := by
  rw [mem_Xvals_iff]
  rintro ⟨-, -, m, hm, hlt⟩
  have hle : m ≤ S.max' hS := Finset.le_max' S m hm
  exact (not_le_of_gt hlt) hle

end ConvexPartition

section Subtree

/-- `S` occurs as a subtree of `T` (as the subtree rooted at some node
of `T`, including `T` itself). Nodes of a tree are identified with the
subtrees rooted at them. -/
inductive IsSubtreeOf : WTree.{u} → WTree.{u} → Prop where
  | refl (T : WTree.{u}) : IsSubtreeOf T T
  | child {S T c : WTree.{u}} (hc : c ∈ T.children) (h : IsSubtreeOf S c) :
      IsSubtreeOf S T

theorem IsSubtreeOf.child_mem {T c : WTree.{u}} (hc : c ∈ T.children) :
    IsSubtreeOf c T :=
  IsSubtreeOf.child hc (IsSubtreeOf.refl c)

theorem IsSubtreeOf.trans {S T U : WTree.{u}} (h₂ : IsSubtreeOf T U) :
    IsSubtreeOf S T → IsSubtreeOf S U := by
  induction h₂ with
  | refl => exact id
  | child hc h ih => exact fun h₁ => IsSubtreeOf.child hc (ih h₁)

theorem seq_subset_of_mem_children {T c : WTree.{u}} (hc : c ∈ T.children) :
    c.Seq ⊆ T.Seq := by
  cases T with
  | node α d cs =>
    simp only [WTree.children] at hc
    have hsub := (terminals_sublist_of_mem_children hc α d).subset
    intro n hn
    exact List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hn))

theorem IsSubtreeOf.seq_subset {S T : WTree.{u}} (h : IsSubtreeOf S T) :
    S.Seq ⊆ T.Seq := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | child hc h ih => exact fun _ hn => seq_subset_of_mem_children hc (ih hn)

/-- `S` is a subtree of `T` rooted at a node strictly below the root of `T`. -/
def IsStrictSubtree (S T : WTree.{u}) : Prop :=
  IsSubtreeOf S T ∧ S ≠ T

theorem IsStrictSubtree.isSubtreeOf {S T : WTree.{u}} (h : IsStrictSubtree S T) :
    IsSubtreeOf S T := h.1

/- The number of nodes of a tree. -/
namespace WTree

/-- The number of nodes of a tree. -/
def nnodes : WTree.{u} → ℕ
  | WTree.node _ _ cs => 1 + (cs.map nnodes).sum

end WTree

theorem nnodes_lt_of_mem_children {T c : WTree.{u}} (hc : c ∈ T.children) :
    c.nnodes < T.nnodes := by
  cases T with
  | node α d cs =>
    simp only [WTree.children] at hc
    revert hc
    induction cs with
    | nil => intro hc; simp at hc
    | cons c' cs' ih =>
      intro hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp only [WTree.nnodes, List.map_cons, List.sum_cons]
        omega
      · have hlt := ih hc
        simp only [WTree.nnodes, List.map_cons, List.sum_cons] at hlt ⊢
        omega

theorem nnodes_le_of_isSubtreeOf {S T : WTree.{u}} (h : IsSubtreeOf S T) :
    S.nnodes ≤ T.nnodes := by
  induction h with
  | refl => exact le_rfl
  | child hc h ih => exact le_trans ih (le_of_lt (nnodes_lt_of_mem_children hc))

theorem isStrictSubtree_of_mem_children_of_isSubtreeOf {S T c : WTree.{u}}
    (hc : c ∈ T.children) (h : IsSubtreeOf S c) : IsStrictSubtree S T := by
  refine ⟨IsSubtreeOf.child hc h, ?_⟩
  intro heq
  have h1 : S.nnodes ≤ c.nnodes := nnodes_le_of_isSubtreeOf h
  have h2 : c.nnodes < T.nnodes := nnodes_lt_of_mem_children hc
  rw [heq] at h1
  exact lt_irrefl _ (lt_of_le_of_lt h1 h2)

end Subtree

section Gmem

/-- `S` lies in `G(T,D)` for the `X`-values `X`: some terminal value
of `S` is a class maximum (of a non-last class). This is the upward
closure of `X(T,D)`: a subtree contains an `X`-leaf iff one of its
terminal values is an `X`-value. -/
def Gmem (X : Finset ℕ) (S : WTree.{u}) : Prop :=
  (S.Seq ∩ X).Nonempty

theorem gmem_iff {X : Finset ℕ} {S : WTree.{u}} :
    Gmem X S ↔ ∃ n, n ∈ S.Seq ∧ n ∈ X := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h
    rw [Finset.mem_inter] at hn
    exact ⟨n, hn.1, hn.2⟩
  · rintro ⟨n, hnS, hnX⟩
    exact ⟨n, Finset.mem_inter.mpr ⟨hnS, hnX⟩⟩

theorem Gmem_of_mem_children {X : Finset ℕ} {S c : WTree.{u}}
    (hc : c ∈ S.children) (h : Gmem X c) : Gmem X S :=
  Finset.Nonempty.mono
    (Finset.inter_subset_inter (IsSubtreeOf.child_mem hc).seq_subset
      Finset.Subset.rfl) h

theorem exists_Gmem_child_of_Gmem {X : Finset ℕ} {S : WTree.{u}}
    (h : Gmem X S) (hne : S.children ≠ []) : ∃ c ∈ S.children, Gmem X c := by
  obtain ⟨n, hnS, hnX⟩ := gmem_iff.mp h
  cases S with
  | node α d cs =>
    simp only [WTree.children] at hne
    have hterm : n ∈ (WTree.node α d cs).terminals :=
      List.mem_toFinset.mp hnS
    cases cs with
    | nil => exact absurd rfl hne
    | cons c' cs' =>
      rw [WTree.terminals_node_cons] at hterm
      obtain ⟨c, hc, hcn⟩ := List.mem_flatMap.mp hterm
      exact ⟨c, hc, gmem_iff.mpr ⟨n, List.mem_toFinset.mpr hcn, hnX⟩⟩

theorem Gmem_leaf_iff {X : Finset ℕ} {n : ℕ} :
    Gmem X (WTree.node 0 (some n) []) ↔ n ∈ X := by
  rw [gmem_iff]
  constructor
  · rintro ⟨m, hmS, hmX⟩
    rw [WTree.seq_leaf] at hmS
    rw [Finset.mem_singleton] at hmS
    rwa [hmS] at hmX
  · intro hn
    exact ⟨n, by rw [WTree.seq_leaf]; exact Finset.mem_singleton_self n, hn⟩

theorem Gmem_node_iff {X : Finset ℕ} {α : Ordinal.{u}} {d : Option ℕ}
    {cs : List WTree.{u}} (hne : cs ≠ []) :
    Gmem X (WTree.node α d cs) ↔ ∃ c ∈ cs, Gmem X c := by
  constructor
  · intro h
    exact exists_Gmem_child_of_Gmem h hne
  · rintro ⟨c, hc, hgc⟩
    exact Gmem_of_mem_children hc hgc

end Gmem

section Splitting

/-- A node `x` is a *splitting node* for `D` (with `X`-values `X`) when
`x ∈ G(T,D)` and more than one of its successors lies in `G(T,D)`. -/
noncomputable def IsSplitting (X : Finset ℕ) (S : WTree.{u}) : Prop :=
  Gmem X S ∧ 1 < (S.children.filter fun c => Gmem X c).length

theorem isSplitting_iff {X : Finset ℕ} {S : WTree.{u}} :
    IsSplitting X S ↔
      Gmem X S ∧ 1 < (S.children.filter fun c => Gmem X c).length :=
  Iff.rfl

theorem IsSplitting.gmem {X : Finset ℕ} {S : WTree.{u}} (h : IsSplitting X S) :
    Gmem X S := h.1

theorem IsSplitting.two_le_children_length {X : Finset ℕ} {S : WTree.{u}}
    (h : IsSplitting X S) : 2 ≤ S.children.length := by
  have hle : (S.children.filter fun c => Gmem X c).length ≤ S.children.length :=
    List.Sublist.length_le List.filter_sublist
  have h2 := h.2
  omega

/-- In a `W_γ` tree, a splitting node is a successor node: it has at
least two successors, so it is neither a leaf nor a limit node. -/
theorem isSplitting_label_succ {X : Finset ℕ} {γ : Ordinal.{u}} {S : WTree.{u}}
    (hT : MemW fund γ S) (h : IsSplitting X S) : ∃ δ, S.label = δ + 1 := by
  have hlen := h.two_le_children_length
  rcases isWTree_cases hT.1 with ⟨n, h0, rfl⟩ | ⟨δ, cs, hδ, hne, rfl, -⟩ |
      ⟨δ, k, c, hδlim, hδ, rfl, -⟩
  · simp [WTree.children] at hlen
  · exact ⟨δ, rfl⟩
  · simp [WTree.children] at hlen

end Splitting

section SuccDelta

/-- The `Δ`-label of a successor node `x`, as a finite set: the indices
of the successors of `x` lying in `G(T,D)`, together with the terminal
index `n` (the last index, `x` having `n + 1` successors). This is the
thesis definition `Δ_x(D) = {m₀, …, m_q, n}`. -/
noncomputable def succDelta (X : Finset ℕ) (S : WTree.{u}) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin S.children.length =>
    Gmem X (S.children.get i))).image Fin.val ∪ {S.children.length - 1}

theorem mem_succDelta_iff {X : Finset ℕ} {S : WTree.{u}} {i : ℕ} :
    i ∈ succDelta X S ↔
      (∃ j : Fin S.children.length, (j : ℕ) = i ∧ Gmem X (S.children.get j)) ∨
        i = S.children.length - 1 := by
  constructor
  · intro h
    simp only [succDelta, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton] at h
    rcases h with ⟨j, hgj, hji⟩ | hlast
    · exact Or.inl ⟨j, hji, hgj⟩
    · exact Or.inr hlast
  · rintro (⟨j, hji, hgj⟩ | hlast)
    · simp only [succDelta, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      exact Or.inl ⟨j, hgj, hji⟩
    · simp only [succDelta, Finset.mem_union, Finset.mem_singleton]
      exact Or.inr hlast

theorem last_mem_succDelta {X : Finset ℕ} {S : WTree.{u}} :
    S.children.length - 1 ∈ succDelta X S := by
  rw [mem_succDelta_iff]
  exact Or.inr rfl

/-- Every `Δ`-value at a successor node is a child index: the `Δ`-label
sits strictly below the number of successors. (The terminal index is
the largest value; a `G`-successor index is a `Fin` of the successor
count.) -/
theorem mem_succDelta_lt {X : Finset ℕ} {S : WTree.{u}}
    (hL : 0 < S.children.length) {i : ℕ} (h : i ∈ succDelta X S) :
    i < S.children.length := by
  rcases mem_succDelta_iff.mp h with ⟨j, hji, -⟩ | hlast
  · rw [← hji]
    exact j.isLt
  · rw [hlast]
    omega

/-- The largest element of `Δ_x(D)` at a successor node is the terminal
index: every `G`-successor index is `<` the number of successors. -/
theorem succDelta_max {X : Finset ℕ} {S : WTree.{u}} :
    (succDelta X S).max' ⟨S.children.length - 1, last_mem_succDelta⟩ =
      S.children.length - 1 := by
  apply le_antisymm
  · refine Finset.max'_le (succDelta X S)
      ⟨S.children.length - 1, last_mem_succDelta⟩ (S.children.length - 1) ?_
    intro i hi
    rw [mem_succDelta_iff] at hi
    rcases hi with ⟨j, hji, -⟩ | hlast
    · have hj := j.isLt
      rw [← hji]
      omega
    · exact hlast.le
  · exact Finset.le_max' (succDelta X S) _ last_mem_succDelta

/-- A successor of `x` lying in `G` contributes its index to `Δ_x(D)`. -/
theorem mem_succDelta_of_Gmem_child {X : Finset ℕ} {S : WTree.{u}} {i : ℕ}
    (h : i < S.children.length) (hg : Gmem X (S.children.get ⟨i, h⟩)) :
    i ∈ succDelta X S := by
  rw [mem_succDelta_iff]
  exact Or.inl ⟨⟨i, h⟩, rfl, hg⟩

/-- An index of `Δ_x(D)` other than the terminal index is the index of
a `G`-successor. (The terminal index itself is in `Δ_x(D)`
unconditionally, so it carries no `G`-information.) -/
theorem Gmem_child_of_mem_succDelta {X : Finset ℕ} {S : WTree.{u}} {i : ℕ}
    (h : i < S.children.length) (hi : i ∈ succDelta X S)
    (hne : i ≠ S.children.length - 1) :
    Gmem X (S.children.get ⟨i, h⟩) := by
  rw [mem_succDelta_iff] at hi
  rcases hi with ⟨j, hji, hgj⟩ | hlast
  · have hj : j = ⟨i, h⟩ := Fin.ext hji
    rwa [hj] at hgj
  · exact absurd hlast hne

end SuccDelta

section DeltaLabel

/-- The auxiliary set `δ_x(D)` for a limit node `x`: the ladder
positions `n` for which some splitting node strictly below `x` has its
label in the `n`-th gap of the ladder at `α_x`. For `n = 0` the gap is
`[0, α_x(0)]` (see the file header). -/
def deltaSet (fund : Ordinal.{u} → ℕ → Ordinal.{u}) (X : Finset ℕ)
    (x : WTree.{u}) : Set ℕ :=
  {n | ∃ z, IsStrictSubtree z x ∧ IsSplitting X z ∧
    ((n = 0 ∧ z.label ≤ fund x.label 0) ∨
     ∃ m, n = m + 1 ∧ fund x.label m < z.label ∧ z.label ≤ fund x.label (m + 1))}

theorem mem_deltaSet_iff {X : Finset ℕ} {x : WTree.{u}} {n : ℕ} :
    n ∈ deltaSet fund X x ↔ ∃ z, IsStrictSubtree z x ∧ IsSplitting X z ∧
      ((n = 0 ∧ z.label ≤ fund x.label 0) ∨
       ∃ m, n = m + 1 ∧ fund x.label m < z.label ∧ z.label ≤ fund x.label (m + 1)) :=
  Iff.rfl

/-- The `Δ`-label `Δ_x(D)` of a node `x` of `T`, as a set of natural
numbers. The three cases of the thesis definition are dispatched on
the label `α_x`: a leaf (`α_x = 0`) carries its singleton terminal
value; a successor node carries `succDelta`; a limit node carries
`δ_x(D)` together with the ladder position of its unique successor. -/
noncomputable def deltaLabel (fund : Ordinal.{u} → ℕ → Ordinal.{u})
    (X : Finset ℕ) (S : WTree.{u}) : Set ℕ :=
  if S.label = 0 then {n | S.delta = some n}
  else if ∃ δ, S.label = δ + 1 then ↑(succDelta X S)
  else deltaSet fund X S ∪ {m | ∃ c, S.children = [c] ∧ c.label = fund S.label m}

theorem deltaLabel_of_label_zero {X : Finset ℕ} {S : WTree.{u}}
    (h : S.label = 0) : deltaLabel fund X S = {n | S.delta = some n} := by
  simp only [deltaLabel, if_pos h]

theorem deltaLabel_of_label_succ {X : Finset ℕ} {S : WTree.{u}}
    {δ : Ordinal.{u}} (h : S.label = δ + 1) :
    deltaLabel fund X S = ↑(succDelta X S) := by
  have h0 : S.label ≠ 0 := by
    rw [h]
    exact ne_of_gt (add_pos_of_right (show (0 : Ordinal.{u}) < 1 by simp) δ)
  have hex : ∃ δ', S.label = δ' + 1 := ⟨δ, h⟩
  simp only [deltaLabel, if_neg h0, if_pos hex]

theorem deltaLabel_of_label_lim {X : Finset ℕ} {S : WTree.{u}}
    (h : Order.IsSuccLimit S.label) :
    deltaLabel fund X S =
      deltaSet fund X S ∪ {m | ∃ c, S.children = [c] ∧ c.label = fund S.label m} := by
  have h0 : S.label ≠ 0 := h.ne_zero
  have hnex : ¬ ∃ δ, S.label = δ + 1 := by
    rintro ⟨δ, hδ⟩
    rw [hδ] at h
    rw [← Order.succ_eq_add_one] at h
    exact Order.not_isSuccLimit_succ δ h
  simp only [deltaLabel, if_neg h0, if_neg hnex]

theorem deltaLabel_leaf {X : Finset ℕ} {n : ℕ} :
    deltaLabel fund X (WTree.node 0 (some n) []) = {n} := by
  rw [deltaLabel_of_label_zero rfl]
  ext m
  simp only [Set.mem_ofPred_eq, WTree.delta_node, Option.some.injEq,
    Set.mem_singleton_iff, eq_comm]

/-- `Full_D(T)`: the union of all `Δ`-labels over the nodes of `T`. -/
noncomputable def FullSet (fund : Ordinal.{u} → ℕ → Ordinal.{u})
    (X : Finset ℕ) (T : WTree.{u}) : Set ℕ :=
  ⋃ (x : WTree.{u}) (_ : IsSubtreeOf x T), deltaLabel fund X x

theorem mem_FullSet_iff {X : Finset ℕ} {T : WTree.{u}} {n : ℕ} :
    n ∈ FullSet fund X T ↔
      ∃ x, IsSubtreeOf x T ∧ n ∈ deltaLabel fund X x := by
  simp only [FullSet, Set.mem_iUnion, exists_prop]

theorem deltaLabel_subset_FullSet {X : Finset ℕ} {T x : WTree.{u}}
    (h : IsSubtreeOf x T) : deltaLabel fund X x ⊆ FullSet fund X T := by
  intro n hn
  rw [mem_FullSet_iff]
  exact ⟨x, h, hn⟩

end DeltaLabel

section SuccRealize

/-- Any admissible label shape at a successor node is realised by some
`X`-set: the label must contain the terminal index and sit inside the
index range. The realising set is the image, under a choice of one
terminal value per named child, of the named indices. The load-bearing
fact is that distinct children have disjoint `Seq` sets
(`seq_disjoint_of_children_get`), so hitting one child never
accidentally hits another. -/
theorem exists_succDelta_eq {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {δ : Ordinal.{0}} {S : WTree.{0}} (hS : MemW fund (δ + 1) S)
    {D : Finset ℕ} (hDsub : D ⊆ Finset.range S.children.length)
    (hDlast : S.children.length - 1 ∈ D) :
    ∃ X : Finset ℕ, succDelta X S = D := by
  classical
  obtain ⟨cs, hne, rfl, hch⟩ := memW_succ hS
  have hL : 0 < cs.length := List.length_pos_of_ne_nil hne
  have hDsub' : D ⊆ Finset.range cs.length := hDsub
  have hDlast' : cs.length - 1 ∈ D := hDlast
  have hchildSeq : ∀ i (hi : i < cs.length),
      ((cs.get ⟨i, hi⟩).Seq).Nonempty := by
    intro i hi
    have hmem : MemW fund δ (cs.get ⟨i, hi⟩) :=
      hch _ (List.getElem_mem hi)
    obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _
      (terminals_nonempty hmem.1)
    exact ⟨n, List.mem_toFinset.mpr hn⟩
  have hex : ∀ i : ℕ, ∃ s, ∀ (hi : i < cs.length) (hD : i ∈ D),
      s ∈ (cs.get ⟨i, hi⟩).Seq := by
    intro i
    by_cases hi : i < cs.length
    · by_cases hD : i ∈ D
      · obtain ⟨s, hs⟩ := hchildSeq i hi
        exact ⟨s, fun _ _ => hs⟩
      · exact ⟨0, fun _ hD' => absurd hD' hD⟩
    · exact ⟨0, fun hi' _ => absurd hi' hi⟩
  choose s hs using hex
  refine ⟨(D.filter (fun i => i < cs.length - 1)).image s, ?_⟩
  ext i
  rw [mem_succDelta_iff]
  constructor
  · rintro (⟨j, hji, hg⟩ | hlast)
    · have hg' : ((cs.get j).Seq ∩
          (D.filter (fun i => i < cs.length - 1)).image s).Nonempty := hg
      obtain ⟨v, hv⟩ := hg'
      obtain ⟨hvSeq, hvX⟩ := Finset.mem_inter.mp hv
      obtain ⟨k, hk, hks⟩ := Finset.mem_image.mp hvX
      have hkD : k ∈ D := (Finset.mem_filter.mp hk).1
      have hkL1 : k < cs.length - 1 := (Finset.mem_filter.mp hk).2
      have hkL : k < cs.length := by omega
      have hkj : k = (j : ℕ) := by
        by_contra hne'
        exact (Finset.disjoint_left.mp
          (seq_disjoint_of_children_get hS hkL j.isLt hne'))
          (hks ▸ hs k hkL hkD) hvSeq
      rw [← hji, ← hkj]
      exact hkD
    · rw [hlast]
      exact hDlast'
  · intro hiD
    have hiL : i < cs.length := Finset.mem_range.mp (hDsub' hiD)
    by_cases hlast : i = cs.length - 1
    · exact Or.inr hlast
    · have hiL1 : i < cs.length - 1 := by omega
      refine Or.inl ⟨⟨i, hiL⟩, rfl, ?_⟩
      refine ⟨s i, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact hs i hiL hiD
      · rw [Finset.mem_image]
        exact ⟨i, Finset.mem_filter.mpr ⟨hiD, hiL1⟩, rfl⟩

end SuccRealize

end Erdos592
