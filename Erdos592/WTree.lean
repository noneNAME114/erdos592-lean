/-
Brick 2: Schipperus's `W_γ` trees — the concrete representation of the
ordinal `ω ^ (ω ^ γ)` by finite labelled trees.

Source: Schipperus's thesis (`countable.tex`, § "Representation of
ω^(ω^β)"), as summarised in `erdos592_paper.tex` §1.3. A tree in `W_γ`
is a finite tree whose nodes carry ordinal labels; along every branch
the labels form a complete ancestral sequence at `γ` (a successor
`δ + 1` is followed by `δ`; a limit `λ` is followed by one member of
its ladder); a limit-labelled node has exactly one successor; a
successor-labelled node may have finitely many successors, linearly
ordered at that node; a terminal node, necessarily labelled `0`,
carries a singleton `Δ_x ⊆ ω`. The finite set of terminal values is
`Seq T`. The terminal values increase strictly from left to right in
lexicographic order; for terminal nodes the lexicographic order is the
depth-first order, which is what `terminals` computes.

The ladder is a parameter `fund : Ordinal → ℕ → Ordinal`: at a limit
node the unique successor is labelled `fund γ k` for some `k`. For the
γ = 3 line the ladder is never consulted (there are no limit ordinals
below 3), but parametrising by it makes this already the general
definition, ready for the generalisation brick (brick 8).

Technical note: `cases` on `IsWTree` fails when an index is `0` or
`γ + 1` (dependent elimination cannot solve the index equation, as
ordinal addition is defined through a quotient). The inversion lemmas
below therefore go through `isWTree_cases`, whose statement keeps the
index a variable.
-/

import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Data.List.Flatten
import Mathlib.Data.Finset.Basic
import Mathlib.Order.SuccPred.Limit

open Ordinal

universe u

namespace Erdos592

/-- A finite labelled tree: each node carries an ordinal label, an
optional terminal value (`some n` only at terminal nodes), and a
linearly ordered list of successor subtrees. -/
inductive WTree.{v} : Type (v + 1) where
  | node : Ordinal.{v} → Option ℕ → List WTree → WTree

namespace WTree

/-- The ordinal label of the root. -/
def label : WTree.{u} → Ordinal.{u}
  | node α _ _ => α

/-- The terminal value at the root, if the root is a terminal node. -/
def delta : WTree.{u} → Option ℕ
  | node _ d _ => d

/-- The list of successor subtrees of the root, in their linear order. -/
def children : WTree.{u} → List WTree.{u}
  | node _ _ cs => cs

/-- The terminal values of `T`, in depth-first (left-to-right) order.
For terminal nodes this is the lexicographic order of Schipperus's
definition. -/
def terminals : WTree.{u} → List ℕ
  | node _ (some n) [] => [n]
  | node _ _ cs => cs.flatMap terminals

/-- `Seq T`: the finite set of terminal values of `T`. -/
def Seq (T : WTree.{u}) : Finset ℕ :=
  T.terminals.toFinset

@[simp] theorem label_node (α : Ordinal.{u}) (d : Option ℕ) (cs : List WTree.{u}) :
    (node α d cs).label = α := rfl

@[simp] theorem delta_node (α : Ordinal.{u}) (d : Option ℕ) (cs : List WTree.{u}) :
    (node α d cs).delta = d := rfl

@[simp] theorem children_node (α : Ordinal.{u}) (d : Option ℕ) (cs : List WTree.{u}) :
    (node α d cs).children = cs := rfl

@[simp] theorem terminals_leaf_some (α : Ordinal.{u}) (n : ℕ) :
    (node α (some n) []).terminals = [n] := by simp [terminals]

@[simp] theorem terminals_leaf_none (α : Ordinal.{u}) :
    (node α none []).terminals = [] := by simp [terminals]

theorem terminals_node_cons (α : Ordinal.{u}) (d : Option ℕ) (c : WTree.{u})
    (cs : List WTree.{u}) :
    (node α d (c :: cs)).terminals = (c :: cs).flatMap terminals := by
  simp [terminals]

theorem seq_leaf (n : ℕ) : (node 0 (some n) []).Seq = {n} := by
  simp [Seq]

end WTree

/-- The local structural conditions of Schipperus's `W_γ` definition:
the root is labelled `γ`; a node labelled `δ + 1` has a nonempty list
of successors, all of which lie in `W_δ`; a limit-labelled node has
exactly one successor, labelled by one member of its ladder; a node
labelled `0` is a leaf carrying a singleton terminal value. The
left-to-right increase of the terminal values (condition (ii) of the
definition) is kept separate, in `MemW`. -/
inductive IsWTree (fund : Ordinal.{u} → ℕ → Ordinal.{u}) :
    Ordinal.{u} → WTree.{u} → Prop where
  | leaf {n : ℕ} : IsWTree fund 0 (WTree.node 0 (some n) [])
  | succ {γ : Ordinal.{u}} {cs : List WTree.{u}} (hne : cs ≠ [])
      (h : ∀ c ∈ cs, IsWTree fund γ c) :
      IsWTree fund (γ + 1) (WTree.node (γ + 1) none cs)
  | lim {γ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ) {k : ℕ} {c : WTree.{u}}
      (hc : IsWTree fund (fund γ k) c) :
      IsWTree fund γ (WTree.node γ none [c])

/-- `T ∈ W_γ` (Schipperus's definition): the branch labels are complete
ancestral sequences at `γ` (captured by `IsWTree`), and the terminal
values increase strictly from left to right in lexicographic order
(captured by the depth-first terminal list being pairwise increasing). -/
def MemW (fund : Ordinal.{u} → ℕ → Ordinal.{u}) (γ : Ordinal.{u})
    (T : WTree.{u}) : Prop :=
  IsWTree fund γ T ∧ T.terminals.Pairwise (· < ·)

/-- The class `W_γ` as a set of trees. -/
def WSet (fund : Ordinal.{u} → ℕ → Ordinal.{u}) (γ : Ordinal.{u}) :
    Set WTree.{u} :=
  {T | MemW fund γ T}

/-- `W_γ(H)`: trees in `W_γ` whose terminal values all lie in `H`. -/
def WSetH (fund : Ordinal.{u} → ℕ → Ordinal.{u}) (γ : Ordinal.{u})
    (H : Set ℕ) : Set WTree.{u} :=
  {T ∈ WSet fund γ | ↑T.Seq ⊆ H}

theorem isWTree_root_label {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    {γ : Ordinal.{u}} {T : WTree.{u}} (h : IsWTree fund γ T) :
    T.label = γ := by
  cases h <;> rfl

/-- Case analysis on `IsWTree`, with the index kept a variable so that
`cases` can eliminate. The three inversion lemmas below are the usable
form of this statement. -/
theorem isWTree_cases {fund : Ordinal.{u} → ℕ → Ordinal.{u}} {γ : Ordinal.{u}}
    {T : WTree.{u}} (h : IsWTree fund γ T) :
    (∃ n, γ = 0 ∧ T = WTree.node 0 (some n) []) ∨
    (∃ δ cs, γ = δ + 1 ∧ cs ≠ [] ∧ T = WTree.node (δ + 1) none cs ∧
      ∀ c ∈ cs, IsWTree fund δ c) ∨
    (∃ δ k c, Order.IsSuccLimit δ ∧ γ = δ ∧ T = WTree.node δ none [c] ∧
      IsWTree fund (fund δ k) c) := by
  cases h with
  | leaf => exact Or.inl ⟨_, rfl, rfl⟩
  | succ hne h => exact Or.inr (Or.inl ⟨_, _, rfl, hne, rfl, h⟩)
  | lim hγ hc => exact Or.inr (Or.inr ⟨_, _, _, hγ, rfl, rfl, hc⟩)

/-- A tree in `W_0` is a single node labelled `0` carrying one terminal
value. -/
theorem isWTree_zero {fund : Ordinal.{u} → ℕ → Ordinal.{u}} {T : WTree.{u}}
    (h : IsWTree fund 0 T) : ∃ n, T = WTree.node 0 (some n) [] := by
  rcases isWTree_cases h with ⟨n, -, rfl⟩ | ⟨δ, cs, hδ, hne, -, -⟩ |
      ⟨δ, k, c, hδlim, hδ, -, -⟩
  · exact ⟨n, rfl⟩
  · exact absurd hδ.symm (ne_of_gt (add_pos_of_right (by simp) δ))
  · subst hδ
    exact absurd rfl hδlim.ne_zero

/-- A tree in `W_{γ+1}` has a nonempty list of successors, all in `W_γ`. -/
theorem isWTree_succ {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    {γ : Ordinal.{u}} {T : WTree.{u}} (h : IsWTree fund (γ + 1) T) :
    ∃ cs, cs ≠ [] ∧ T = WTree.node (γ + 1) none cs ∧
      ∀ c ∈ cs, IsWTree fund γ c := by
  rcases isWTree_cases h with ⟨n, h0, -⟩ | ⟨δ, cs, hδ, hne, rfl, hch⟩ |
      ⟨δ, k, c, hδlim, hδ, -, -⟩
  · exact absurd h0 (ne_of_gt (add_pos_of_right (by simp) γ))
  · have hδγ : γ = δ := Order.succ_injective hδ
    subst hδγ
    exact ⟨cs, hne, rfl, hch⟩
  · subst hδ
    exact absurd hδlim (Order.not_isSuccLimit_succ γ)

/-- A tree in `W_γ` for limit `γ` is a single successor below the root. -/
theorem isWTree_lim {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    {γ : Ordinal.{u}} {T : WTree.{u}} (hγ : Order.IsSuccLimit γ)
    (h : IsWTree fund γ T) :
    ∃ k c, T = WTree.node γ none [c] ∧ IsWTree fund (fund γ k) c := by
  rcases isWTree_cases h with ⟨n, h0, -⟩ | ⟨δ, cs, hδ, hne, -, -⟩ |
      ⟨δ, k, c, hδlim, hδ, rfl, hc⟩
  · subst h0
    exact absurd rfl hγ.ne_zero
  · subst hδ
    exact absurd hγ (Order.not_isSuccLimit_succ δ)
  · subst hδ
    exact ⟨k, c, rfl, hc⟩

/-- The terminal values of a child subtree appear, in order, inside the
terminal values of the parent. -/
theorem terminals_sublist_of_mem_children {c : WTree.{u}} {cs : List WTree.{u}}
    (hc : c ∈ cs) (α : Ordinal.{u}) (d : Option ℕ) :
    List.Sublist c.terminals (WTree.node α d cs).terminals := by
  cases cs with
  | nil => simp at hc
  | cons c' cs' =>
    have hsub : List.Sublist [c] (c' :: cs') := List.singleton_sublist.mpr hc
    have hflat := hsub.flatMap WTree.terminals
    simpa [WTree.terminals] using hflat

/-- Schipperus's Proposition (ii): the subtree rooted at a node `x` of
`T ∈ W_γ` lies in `W_{α_x}`. -/
theorem memW_child {fund : Ordinal.{u} → ℕ → Ordinal.{u}} {γ : Ordinal.{u}}
    {T : WTree.{u}} {c : WTree.{u}} (hT : MemW fund γ T)
    (hc : c ∈ T.children) : MemW fund c.label c := by
  obtain ⟨hI, hP⟩ := hT
  cases hI with
  | leaf => simp [WTree.children] at hc
  | succ hne h =>
    refine ⟨?_, ?_⟩
    · rw [isWTree_root_label (h c hc)]
      exact h c hc
    · exact List.Pairwise.sublist (terminals_sublist_of_mem_children hc _ _) hP
  | lim hγ hc' =>
    simp only [WTree.children, List.mem_singleton] at hc
    subst hc
    refine ⟨?_, ?_⟩
    · rw [isWTree_root_label hc']
      exact hc'
    · simpa [WTree.terminals] using hP

/-- A tree in `W_0` is a single terminal node. -/
theorem memW_zero {fund : Ordinal.{u} → ℕ → Ordinal.{u}} {T : WTree.{u}}
    (hT : MemW fund 0 T) : ∃ n, T = WTree.node 0 (some n) [] :=
  isWTree_zero hT.1

theorem memW_zero_iff {fund : Ordinal.{u} → ℕ → Ordinal.{u}} {T : WTree.{u}} :
    MemW fund 0 T ↔ ∃ n, T = WTree.node 0 (some n) [] := by
  constructor
  · exact memW_zero
  · rintro ⟨n, rfl⟩
    refine ⟨IsWTree.leaf, ?_⟩
    simp only [WTree.terminals, List.pairwise_singleton]

/-- `Seq` of a `W_0` tree is a singleton. -/
theorem seq_zero {fund : Ordinal.{u} → ℕ → Ordinal.{u}} {T : WTree.{u}}
    (hT : MemW fund 0 T) : ∃ n, T.Seq = {n} := by
  obtain ⟨n, rfl⟩ := memW_zero hT
  exact ⟨n, WTree.seq_leaf n⟩

/-- A strictly increasing terminal list has no repetitions, so `Seq`
counts exactly the terminal nodes. -/
theorem seq_card_eq_terminals_length {T : WTree.{u}}
    (hP : T.terminals.Pairwise (· < ·)) :
    T.Seq.card = T.terminals.length := by
  rw [WTree.Seq, List.toFinset_card_of_nodup hP.nodup]

/-- A tree in `W_{γ+1}` has a nonempty list of successors, all in `W_γ`,
with the terminal-value order inherited. -/
theorem memW_succ {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    {γ : Ordinal.{u}} {T : WTree.{u}} (hT : MemW fund (γ + 1) T) :
    ∃ cs, cs ≠ [] ∧ T = WTree.node (γ + 1) none cs ∧
      ∀ c ∈ cs, MemW fund γ c := by
  obtain ⟨cs, hne, rfl, h⟩ := isWTree_succ hT.1
  refine ⟨cs, hne, rfl, fun c hc => ?_⟩
  have hlab : c.label = γ := isWTree_root_label (h c hc)
  rw [← hlab]
  exact memW_child ⟨IsWTree.succ hne h, hT.2⟩ hc

theorem mem_WSetH {fund : Ordinal.{u} → ℕ → Ordinal.{u}} {γ : Ordinal.{u}}
    {H : Set ℕ} {T : WTree.{u}} :
    T ∈ WSetH fund γ H ↔ MemW fund γ T ∧ ↑T.Seq ⊆ H :=
  Iff.rfl

section SeqDisjoint

/-- Cross-block disjointness: in a pairwise-increasing concatenation,
the two blocks share no value — a value in both would be strictly
smaller than itself. -/
theorem pairwise_lt_append_disjoint {l₁ l₂ : List ℕ}
    (h : (l₁ ++ l₂).Pairwise (· < ·)) :
    Disjoint l₁.toFinset l₂.toFinset := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [List.mem_toFinset] at hv1 hv2
  exact absurd ((List.pairwise_append.mp h).2.2 v hv1 v hv2) (lt_irrefl v)

/-- The core induction: distinct positions of a children list have
disjoint terminal sets, whenever the whole terminal list is pairwise
increasing. Positions are named by `getElem?`, so the induction can
split on the head: the head block is disjoint from every later block
by the cross fact of `List.pairwise_append`, and the tail case is the
induction hypothesis. -/
theorem seq_disjoint_of_getElem? {cs : List WTree.{u}}
    (h : (cs.flatMap WTree.terminals).Pairwise (· < ·))
    {i j : ℕ} (hne : i ≠ j) {a b : WTree.{u}}
    (ha : cs[i]? = some a) (hb : cs[j]? = some b) :
    Disjoint a.Seq b.Seq := by
  induction cs generalizing i j with
  | nil => simp at ha
  | cons c cs ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨-, htail, hcross⟩ := List.pairwise_append.mp h
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at ha
      obtain rfl : c = a := Option.some.inj ha
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        rw [List.getElem?_cons_succ] at hb
        have hbmem : b ∈ cs := List.mem_of_getElem? hb
        have hsub : List.Sublist b.terminals (cs.flatMap WTree.terminals) := by
          have h1 := (List.singleton_sublist.mpr hbmem).flatMap WTree.terminals
          simpa using h1
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [WTree.Seq, List.mem_toFinset] at hv1 hv2
        exact absurd (hcross v hv1 v (hsub.subset hv2)) (lt_irrefl v)
    | succ i' =>
      cases j with
      | zero =>
        rw [List.getElem?_cons_zero] at hb
        obtain rfl : c = b := Option.some.inj hb
        rw [List.getElem?_cons_succ] at ha
        have hamem : a ∈ cs := List.mem_of_getElem? ha
        have hsub : List.Sublist a.terminals (cs.flatMap WTree.terminals) := by
          have h1 := (List.singleton_sublist.mpr hamem).flatMap WTree.terminals
          simpa using h1
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [WTree.Seq, List.mem_toFinset] at hv1 hv2
        exact absurd (hcross v hv2 v (hsub.subset hv1)) (lt_irrefl v)
      | succ j' =>
        rw [List.getElem?_cons_succ] at ha hb
        exact ih htail (fun hij => hne (congrArg Nat.succ hij)) ha hb

/-- Distinct children of a `W`-tree have disjoint `Seq` sets: the
terminal values increase strictly from left to right, so no value can
sit under two different children. This is the remaining hard core of
brick 6 (part 3) — the infrastructure the recovery bridge needs in
order to realise a prescribed label by an `X`-set. -/
theorem seq_disjoint_of_mem_children {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    {γ : Ordinal.{u}} {T : WTree.{u}} (hT : MemW fund γ T)
    {c₁ c₂ : WTree.{u}} (h₁ : c₁ ∈ T.children) (h₂ : c₂ ∈ T.children)
    (hne : c₁ ≠ c₂) : Disjoint c₁.Seq c₂.Seq := by
  cases T with
  | node α d cs =>
    cases cs with
    | nil => simp at h₁
    | cons c cs' =>
      have hpair : ((c :: cs').flatMap WTree.terminals).Pairwise (· < ·) := by
        have h2 := hT.2
        rw [WTree.terminals_node_cons] at h2
        exact h2
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h₁
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h₂
      have hij : i ≠ j := by
        intro hij
        subst hij
        rw [hi] at hj
        exact hne (Option.some.inj hj)
      exact seq_disjoint_of_getElem? hpair hij hi hj

/-- The index form used by the realisation lemma: the children at two
distinct indices have disjoint `Seq` sets. -/
theorem seq_disjoint_of_children_get {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    {γ : Ordinal.{u}} {T : WTree.{u}} (hT : MemW fund γ T)
    {i j : ℕ} (hi : i < T.children.length) (hj : j < T.children.length)
    (hne : i ≠ j) :
    Disjoint (T.children.get ⟨i, hi⟩).Seq (T.children.get ⟨j, hj⟩).Seq := by
  cases T with
  | node α d cs =>
    cases cs with
    | nil => simp at hi
    | cons c cs' =>
      have hpair : ((c :: cs').flatMap WTree.terminals).Pairwise (· < ·) := by
        have h2 := hT.2
        rw [WTree.terminals_node_cons] at h2
        exact h2
      have hi' : (c :: cs')[i]? = some ((c :: cs').get ⟨i, hi⟩) :=
        List.getElem?_eq_getElem hi
      have hj' : (c :: cs')[j]? = some ((c :: cs').get ⟨j, hj⟩) :=
        List.getElem?_eq_getElem hj
      exact seq_disjoint_of_getElem? hpair hne hi' hj'

end SeqDisjoint

end Erdos592
