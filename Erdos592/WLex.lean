/-
Brick 3 (part 2): the lexicographic order `<_lex` on the nodes of a
tree, the `good` partitions of Schipperus's thesis (`countable.tex`,
§ "Good Partitions"), and the reconstruction propositions ("`Δ`
determines `G`").

Formalisation decisions:

* `<_lex` is an inductive relation `LexLt T x y` on the nodes of `T`
  (nodes identified with the subtrees rooted at them), with `T` as an
  *index* (not a parameter) so that induction on a `LexLt` derivation
  can move to a child subtree. The three constructors are the thesis
  definition: the root precedes every strict descendant; the order
  inside a child subtree lifts; nodes in an earlier child subtree
  precede nodes in a later one. On terminal nodes this agrees with the
  order of the terminal values (`lexLt_leaf_terminal_lt`).

  Note on the node model: nodes are subtree *values*, so two occurrences
  of the same subtree value are the same node here. In the thesis nodes
  are positions, and condition (i) of `good` (which forces distinct
  `Δ`-labels on `<_lex`-comparable nodes) is unsatisfiable for a tree
  with a repeated subtree value — exactly as at the position level,
  where two occurrences of one subtree carry the same `Δ`-label. So
  the value-level model does not change which partitions are good; it
  only means `LexLt` is not proved to be a strict order in general,
  and we do not need that: only the terminal comparison and the
  ancestor/child-order facts below are used.

* `IsGood` is a property of the `X`-values `X` and the tree `T`
  (`IsGoodPartition` instantiates `X := Xvals T.Seq D`).
  Condition (i) is stated elementwise (`a ∈ Δ_x`, `b ∈ Δ_y` imply
  `a < b`), which is the thesis's `max Δ_x < min Δ_y` in a form that
  needs no finiteness or max/min of a `Set ℕ` (the `Δ`-labels are
  always nonempty: a leaf carries `{n}`, a successor node carries its
  terminal index, a limit node carries its ladder position).
  Condition (ii) is stated as `∀ n ∈ δ_x, n < m` for every ladder
  position `m` of the unique successor; this is equivalent to the
  thesis's `max Δ_x ∉ δ_x` once `Δ_x` is finite (then `max Δ_x = m`),
  and it yields the reconstruction `δ_x = Δ_x ∖ {ladder positions}`
  with no finiteness hypothesis at all.
  Condition (iii) is the thesis's: the `<_y`-largest successor of any
  node (the last child in the child order) is not in `G(T,D)`.

* Reconstruction proved here: at a successor node, the `G`-successors
  are exactly the indices of `Δ_y` other than the terminal index
  (`good_succ_Gmem_iff`, using condition (iii)); at a limit node,
  `δ_x` is `Δ_x` minus the ladder positions of the unique successor
  (`good_lim_deltaSet_eq`), hence `δ_x = Δ_x ∖ {m}` when the ladder is
  strictly monotone (`good_lim_deltaSet_eq_of_strictMono`).
  The remaining reconstruction ("`G` determines `D`", i.e. `X(T,D)`
  and the class maxima determine the convex partition) is part 3, as
  is the finiteness of `δ_x` under a strictly monotone cofinal ladder
  (proved in the `DeltaFinite` section below: only strict monotonicity
  is needed for finiteness, not cofinality).
-/

import Erdos592.WDelta
import Erdos592.WOrderSucc
import Mathlib.Data.Set.Finite.Lattice

open Ordinal
open Classical

universe u

namespace Erdos592

variable {fund : Ordinal.{u} → ℕ → Ordinal.{u}}

section LexLt

/-- The lexicographic order `<_lex` on the nodes of `T` (nodes
identified with the subtrees rooted at them), following Schipperus:
`x ≤_lex y` when `y ≤_T x` (i.e. `x` is an ancestor of `y`), or when
`x` and `y` are `≤_T`-incomparable and the child of their least upper
bound containing `x` precedes the one containing `y`. The three
constructors are these two clauses, with the second split into the
"inside one child" and "across two children" cases. -/
inductive LexLt : WTree.{u} → WTree.{u} → WTree.{u} → Prop where
  | root {T x : WTree.{u}} (h : IsStrictSubtree x T) : LexLt T T x
  | child {T c x y : WTree.{u}} (hc : c ∈ T.children) (h : LexLt c x y) :
      LexLt T x y
  | split {T x y : WTree.{u}} (i j : ℕ) (hi : i < T.children.length)
      (hj : j < T.children.length) (hij : i < j)
      (hx : IsSubtreeOf x (T.children.get ⟨i, hi⟩))
      (hy : IsSubtreeOf y (T.children.get ⟨j, hj⟩)) : LexLt T x y

theorem lexLt_isSubtreeOf_left {T x y : WTree.{u}} (h : LexLt T x y) :
    IsSubtreeOf x T := by
  induction h with
  | root h => exact IsSubtreeOf.refl _
  | child hc h ih => exact IsSubtreeOf.child hc ih
  | split i j hi hj hij hx hy =>
    exact IsSubtreeOf.child (List.get_mem _ _) hx

theorem lexLt_isSubtreeOf_right {T x y : WTree.{u}} (h : LexLt T x y) :
    IsSubtreeOf y T := by
  induction h with
  | root h => exact h.1
  | child hc h ih => exact IsSubtreeOf.child hc ih
  | split i j hi hj hij hx hy =>
    exact IsSubtreeOf.child (List.get_mem _ _) hy

/-- Ancestors precede their descendants in `<_lex` (thesis clause (i):
`y ≤_T x` gives `x ≤_lex y`). -/
theorem lexLt_of_isStrictSubtree {T x y : WTree.{u}} (hxT : IsSubtreeOf x T) :
    IsStrictSubtree y x → LexLt T x y := by
  induction hxT with
  | refl => intro h; exact LexLt.root h
  | child hc h ih => intro h; exact LexLt.child hc (ih h)

/-- The order inside a child subtree lifts to the whole tree. -/
theorem lexLt_child {T c x y : WTree.{u}} (hc : c ∈ T.children)
    (h : LexLt c x y) : LexLt T x y :=
  LexLt.child hc h

/-- Nodes in an earlier child subtree precede nodes in a later one. -/
theorem lexLt_split {T x y : WTree.{u}} {i j : ℕ}
    (hi : i < T.children.length) (hj : j < T.children.length) (hij : i < j)
    (hx : IsSubtreeOf x (T.children.get ⟨i, hi⟩))
    (hy : IsSubtreeOf y (T.children.get ⟨j, hj⟩)) : LexLt T x y :=
  LexLt.split i j hi hj hij hx hy

/-- A subtree of a leaf is the leaf itself (a leaf has no children). -/
theorem isSubtreeOf_leaf {n : ℕ} {y : WTree.{u}}
    (h : IsSubtreeOf y (WTree.node 0 (some n) [])) :
    y = WTree.node 0 (some n) [] := by
  cases h with
  | refl => rfl
  | child hc h => simp [WTree.children] at hc

/-- The terminal value of a leaf node occurs in the terminal list of
any tree containing the leaf as a subtree. -/
theorem mem_terminals_of_isSubtreeOf_leaf {c : WTree.{u}} {n : ℕ}
    (h : IsSubtreeOf (WTree.node 0 (some n) []) c) :
    n ∈ c.terminals := by
  have hsub := h.seq_subset
  rw [WTree.seq_leaf] at hsub
  have hmem : n ∈ c.Seq := hsub (Finset.mem_singleton_self n)
  simp only [WTree.Seq, List.mem_toFinset] at hmem
  exact hmem

/-- If the `i`-th child of a node precedes the `j`-th child (`i < j`),
a terminal value of the earlier child is smaller than a terminal value
of the later child, when the terminal list is pairwise increasing.
The terminal list splits at the `i`-th child into the block of the
first `i + 1` children and the rest, and `List.pairwise_append` compares
across the split. -/
theorem terminals_lt_of_child_index {α : Ordinal.{u}} {d : Option ℕ}
    {cs : List WTree.{u}} {i j : ℕ} (hij : i < j) (hi : i < cs.length)
    (hj : j < cs.length)
    (hP : (WTree.node α d cs).terminals.Pairwise (· < ·))
    {n m : ℕ} (hn : n ∈ (cs.get ⟨i, hi⟩).terminals)
    (hm : m ∈ (cs.get ⟨j, hj⟩).terminals) : n < m := by
  have hne : cs ≠ [] := by
    intro h
    rw [h] at hi
    simp at hi
  have hterm : (WTree.node α d cs).terminals = cs.flatMap WTree.terminals := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons c cs' => exact WTree.terminals_node_cons α d c cs'
  have hsplit : (WTree.node α d cs).terminals =
      (cs.take (i + 1)).flatMap WTree.terminals ++
        (cs.drop (i + 1)).flatMap WTree.terminals := by
    calc (WTree.node α d cs).terminals = cs.flatMap WTree.terminals := hterm
      _ = (cs.take (i + 1) ++ cs.drop (i + 1)).flatMap WTree.terminals := by
          rw [List.take_append_drop]
      _ = (cs.take (i + 1)).flatMap WTree.terminals ++
            (cs.drop (i + 1)).flatMap WTree.terminals := List.flatMap_append
  rw [hsplit, List.pairwise_append] at hP
  refine hP.2.2 n ?_ m ?_
  · rw [List.mem_flatMap]
    refine ⟨cs.get ⟨i, hi⟩, ?_, hn⟩
    have e : (cs.take (i + 1)).get ⟨i, by rw [List.length_take]; omega⟩ =
        cs.get ⟨i, hi⟩ := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_take]
    rw [← e]
    exact List.get_mem _ _
  · rw [List.mem_flatMap]
    refine ⟨cs.get ⟨j, hj⟩, ?_, hm⟩
    have e : (cs.drop (i + 1)).get ⟨j - (i + 1), by rw [List.length_drop]; omega⟩ =
        cs.get ⟨j, hj⟩ := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_drop]
      show cs[(i + 1) + (j - (i + 1))] = cs[j]
      congr 1
      omega
    rw [← e]
    exact List.get_mem _ _

/-- The terminal list of a child subtree is pairwise increasing when the
parent's is. -/
theorem pairwise_terminals_of_mem_children {T c : WTree.{u}}
    (hc : c ∈ T.children) (hP : T.terminals.Pairwise (· < ·)) :
    c.terminals.Pairwise (· < ·) := by
  obtain ⟨α, d, cs, rfl⟩ : ∃ α d cs, T = WTree.node α d cs := by
    cases T with
    | node α d cs => exact ⟨α, d, cs, rfl⟩
  exact List.Pairwise.sublist (terminals_sublist_of_mem_children hc α d) hP

/-- The `T`-variable form of `terminals_lt_of_child_index`, for use in
induction branches where `T` must not be destructed in place. -/
theorem terminals_lt_of_child_index' {T : WTree.{u}} {i j : ℕ} (hij : i < j)
    (hi : i < T.children.length) (hj : j < T.children.length)
    (hP : T.terminals.Pairwise (· < ·))
    {n m : ℕ} (hn : n ∈ (T.children.get ⟨i, hi⟩).terminals)
    (hm : m ∈ (T.children.get ⟨j, hj⟩).terminals) : n < m := by
  cases T with
  | node α d cs =>
    exact terminals_lt_of_child_index hij hi hj hP hn hm

/-- On terminal nodes, `<_lex` agrees with the order of the terminal
values: if the leaf carrying `n` precedes the leaf carrying `m` in the
lexicographic order, then `n < m` (in a `W_γ` tree, whose terminal
values increase strictly from left to right). -/
theorem lexLt_leaf_terminal_lt {T x y : WTree.{u}}
    {n m : ℕ} (hP : T.terminals.Pairwise (· < ·))
    (hxn : x = WTree.node 0 (some n) []) (hym : y = WTree.node 0 (some m) [])
    (h : LexLt T x y) : n < m := by
  revert hP
  induction h with
  | root h =>
    intro hP
    subst hxn
    exact absurd (isSubtreeOf_leaf h.1) h.2
  | child hc h ih =>
    intro hP
    exact ih hxn hym (pairwise_terminals_of_mem_children hc hP)
  | split i j hi hj hij hx hy =>
    intro hP
    exact terminals_lt_of_child_index' hij hi hj hP
      (mem_terminals_of_isSubtreeOf_leaf (by rw [← hxn]; exact hx))
      (mem_terminals_of_isSubtreeOf_leaf (by rw [← hym]; exact hy))

end LexLt

section Good

/-- A partition of `Seq T` (given by its `X`-values `X`) is *good* in
Schipperus's sense when:
(i) the `Δ`-labels are strictly increasing along `<_lex`;
(ii) at a limit node, every `δ_x`-element is below every ladder position
of the unique successor (the thesis's `max Δ_x ∉ δ_x`, since `max Δ_x`
is then that ladder position);
(iii) the `<_y`-largest successor of any node is not in `G(T,D)`. -/
def IsGood (fund : Ordinal.{u} → ℕ → Ordinal.{u}) (X : Finset ℕ)
    (T : WTree.{u}) : Prop :=
  (∀ x y, IsSubtreeOf x T → IsSubtreeOf y T → LexLt T x y →
    ∀ a ∈ deltaLabel fund X x, ∀ b ∈ deltaLabel fund X y, a < b) ∧
  (∀ x, IsSubtreeOf x T → Order.IsSuccLimit x.label →
    ∀ m, (∃ c, x.children = [c] ∧ c.label = fund x.label m) →
      ∀ n ∈ deltaSet fund X x, n < m) ∧
  (∀ y, IsSubtreeOf y T → ∀ hne : y.children ≠ [],
    ¬ Gmem X (y.children.getLast hne))

/-- A convex partition `D` of `Seq T` is good when its `X`-values make
`IsGood` hold. -/
def IsGoodPartition (fund : Ordinal.{u} → ℕ → Ordinal.{u}) (T : WTree.{u})
    (D : Finset (Finset ℕ)) : Prop :=
  IsGood fund (Xvals T.Seq D) T

theorem isGoodPartition_iff (fund : Ordinal.{u} → ℕ → Ordinal.{u})
    (T : WTree.{u}) (D : Finset (Finset ℕ)) :
    IsGoodPartition fund T D ↔ IsGood fund (Xvals T.Seq D) T :=
  Iff.rfl

/-- Reconstruction at a successor node (thesis Proposition after the
definition of good): under condition (iii), the `G`-successors of a
successor node are exactly the indices of `Δ_y` other than the terminal
index — the terminal index itself is in `Δ_y` unconditionally, and the
last successor is not in `G` by (iii). -/
theorem good_succ_Gmem_iff {T y : WTree.{u}} (hgood : IsGood fund X T)
    (hy : IsSubtreeOf y T) {i : ℕ} (hi : i < y.children.length) :
    Gmem X (y.children.get ⟨i, hi⟩) ↔
      i ∈ succDelta X y ∧ i ≠ y.children.length - 1 := by
  constructor
  · intro hg
    refine ⟨mem_succDelta_of_Gmem_child hi hg, ?_⟩
    intro heq
    have hne : y.children ≠ [] := by
      intro hnil
      rw [hnil] at hi
      simp at hi
    have hfin : (⟨i, hi⟩ : Fin y.children.length) =
        ⟨y.children.length - 1, by omega⟩ := Fin.ext heq
    have hlast : y.children.get ⟨i, hi⟩ = y.children.getLast hne := by
      rw [List.getLast_eq_getElem, hfin, List.get_eq_getElem]
    exact hgood.2.2 y hy hne (hlast ▸ hg)
  · rintro ⟨hiΔ, hne⟩
    exact Gmem_child_of_mem_succDelta hi hiΔ hne

/-- Reconstruction at a limit node (thesis, clause (ii) of good):
`δ_x` is `Δ_x` with the ladder positions of the unique successor
removed — so `δ_x` is determined by `Δ_x`. -/
theorem good_lim_deltaSet_eq {T x : WTree.{u}} (hgood : IsGood fund X T)
    (hx : IsSubtreeOf x T) (hlim : Order.IsSuccLimit x.label) :
    deltaSet fund X x =
      deltaLabel fund X x \
        {m | ∃ c, x.children = [c] ∧ c.label = fund x.label m} := by
  rw [deltaLabel_of_label_lim hlim]
  ext n
  constructor
  · intro hn
    refine ⟨Set.mem_union_left _ hn, ?_⟩
    rintro ⟨c, hch, hcl⟩
    exact (lt_irrefl n) (hgood.2.1 x hx hlim n ⟨c, hch, hcl⟩ n hn)
  · intro hn
    rcases hn.1 with hnδ | hnS
    · exact hnδ
    · exact absurd hnS hn.2

/-- Under a strictly monotone ladder the ladder position of the unique
successor is unique, so `δ_x = Δ_x ∖ {m}` for that position `m`. -/
theorem good_lim_deltaSet_eq_of_strictMono {T x : WTree.{u}}
    (hgood : IsGood fund X T) (hx : IsSubtreeOf x T)
    (hlim : Order.IsSuccLimit x.label)
    (hmono : StrictMono (fund x.label))
    {m : ℕ} (hm : ∃ c, x.children = [c] ∧ c.label = fund x.label m) :
    deltaSet fund X x = deltaLabel fund X x \ {m} := by
  rw [good_lim_deltaSet_eq hgood hx hlim]
  congr 1
  ext n
  constructor
  · rintro ⟨c, hch, hcl⟩
    obtain ⟨c₀, hch₀, hcl₀⟩ := hm
    have hcc : c = c₀ := (List.cons.inj (hch.symm.trans hch₀)).1
    have hfm : fund x.label n = fund x.label m := by
      rw [← hcl, ← hcl₀, hcc]
    exact hmono.injective hfm
  · intro hn
    rw [Set.mem_singleton_iff] at hn
    rw [hn]
    exact hm

end Good

section DeltaFinite

/-- The gap of a strictly monotone ladder containing a label is unique:
the gaps `[0, f 0]`, `(f 0, f 1]`, `(f 1, f 2]`, … are pairwise
disjoint. This is the form in which the gap condition appears in
`deltaSet`. -/
theorem gap_unique {γ : Ordinal.{u}} (hmono : StrictMono (fund γ))
    {ℓ : Ordinal.{u}} {n m : ℕ}
    (hn : (n = 0 ∧ ℓ ≤ fund γ 0) ∨
      ∃ a, n = a + 1 ∧ fund γ a < ℓ ∧ ℓ ≤ fund γ (a + 1))
    (hm : (m = 0 ∧ ℓ ≤ fund γ 0) ∨
      ∃ b, m = b + 1 ∧ fund γ b < ℓ ∧ ℓ ≤ fund γ (b + 1)) :
    n = m := by
  rcases hn with ⟨rfl, hℓ0⟩ | ⟨a, rfl, ha1, ha2⟩ <;>
  rcases hm with ⟨rfl, hℓ0'⟩ | ⟨b, rfl, hb1, hb2⟩
  · rfl
  · have hle : fund γ 0 ≤ fund γ b := hmono.monotone (Nat.zero_le b)
    exact absurd (lt_of_lt_of_le hb1 (le_trans hℓ0 hle)) (lt_irrefl _)
  · have hle : fund γ 0 ≤ fund γ a := hmono.monotone (Nat.zero_le a)
    exact absurd (lt_of_lt_of_le ha1 (le_trans hℓ0' hle)) (lt_irrefl _)
  · rcases lt_trichotomy a b with hab | hab | hab
    · have h1 : fund γ (a + 1) ≤ fund γ b := hmono.monotone (by omega)
      exact absurd (lt_of_lt_of_le hb1 (le_trans ha2 h1)) (lt_irrefl _)
    · subst hab
      rfl
    · have h1 : fund γ (b + 1) ≤ fund γ a := hmono.monotone (by omega)
      exact absurd (lt_of_lt_of_le ha1 (le_trans hb2 h1)) (lt_irrefl _)

/-- The subtrees of a finite tree are finitely many: a subtree is the
tree itself or a subtree of one of its children. -/
theorem finite_isSubtreeOf (T : WTree.{u}) :
    Set.Finite {z | IsSubtreeOf z T} := by
  induction T using wtree_induction with
  | node γ d cs ih =>
    have hsub : {z | IsSubtreeOf z (WTree.node γ d cs)} ⊆
        {WTree.node γ d cs} ∪
          ⋃ c ∈ (↑cs.toFinset : Set WTree.{u}), {z | IsSubtreeOf z c} := by
      intro z hz
      cases hz with
      | refl => exact Or.inl rfl
      | child hc h =>
        simp only [WTree.children] at hc
        exact Or.inr (Set.mem_biUnion (List.mem_toFinset.mpr hc) h)
    exact Set.Finite.subset
      ((Set.finite_singleton _).union
        (Set.Finite.biUnion (Finset.finite_toSet cs.toFinset)
          (fun c hc => ih c (List.mem_toFinset.mp hc))))
      hsub

/-- `δ_x(D)` is finite when the ladder at `x` is strictly monotone:
each splitting node below `x` lies in exactly one ladder gap
(`gap_unique`), and there are only finitely many nodes below `x`
(`finite_isSubtreeOf`). Cofinality of the ladder is not needed for
finiteness — only for the existence of a gap for every label below
`x.label`, which is not used here. -/
theorem deltaSet_finite {X : Finset ℕ} {x : WTree.{u}}
    (hmono : StrictMono (fund x.label)) :
    (deltaSet fund X x).Finite := by
  have hsub : deltaSet fund X x ⊆
      ⋃ z ∈ {z | IsStrictSubtree z x ∧ IsSplitting X z},
        {n | (n = 0 ∧ z.label ≤ fund x.label 0) ∨
          ∃ m, n = m + 1 ∧ fund x.label m < z.label ∧
            z.label ≤ fund x.label (m + 1)} := by
    intro n hn
    rw [mem_deltaSet_iff] at hn
    obtain ⟨z, hzsub, hsplit, hgap⟩ := hn
    exact Set.mem_biUnion ⟨hzsub, hsplit⟩ hgap
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.biUnion ?_ ?_
  · exact Set.Finite.subset (finite_isSubtreeOf x)
      (fun z hz => hz.1.isSubtreeOf)
  · intro z _
    apply Set.Subsingleton.finite
    intro n hn m hm
    exact gap_unique hmono hn hm

end DeltaFinite

end Erdos592
