/-
Brick 2 (continued): relabelling terminal values, and the order type
of the trees with a given number of successors.

Source: Schipperus's thesis (`countable.tex`, Lemma `lemm-ordertype`):
`ot(W_{α+1}) = [ot(W_α)]^ω`, proved via the sets `V_n` of trees
whose root has exactly `n` successors, with `ot(V_n) = [ot(W_α)]^n`.
The two ingredients of that proof are developed here:

* Relabelling: applying a strictly monotone `f : ℕ → ℕ` to every
  terminal value of a tree preserves membership in `W_γ` and the
  order `WLT`. For a tail set `H = {m : m > M}` the shift
  `n ↦ n + (M + 1)` maps `W_γ` onto `W_γ(H)` (and `n ↦ n - (M + 1)`
  maps back), which is the `W_γ(H)`-invariance the thesis uses
  (there stated for arbitrary infinite `H`, via the unique order
  isomorphism `H ≃ ω`; the tail case is all the successor formula
  needs). The lemmas below are stated with a predicate `P` on the
  terminal values, so that one statement covers both the globally
  strictly monotone relabelling and the shift-back, which is strictly
  monotone only on values above `M`.

* `V_n` and `ot(V_n) = [ot(W_α)]^n` (next section of this file).
-/

import Erdos592.WOrderType
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Ordinal

universe u

namespace Erdos592

/- The ladder, pinned to the file's universe `u` (see WOrderType.lean:
without this, the auto-bound `fund` gets its own universe parameter
and the explicit `WTree.{u}` annotations fail to unify). -/
variable {fund : Ordinal.{u} → ℕ → Ordinal.{u}}

/-- Structural induction on `WTree`, with induction hypotheses for
all children. (`WTree` is a nested inductive, so the plain `induction`
tactic refuses it and `WTree.rec` needs a second motive for lists;
this packages that recursor once.) -/
theorem wtree_induction {motive : WTree.{u} → Prop}
    (node : ∀ (γ : Ordinal.{u}) (d : Option ℕ) (cs : List WTree.{u}),
      (∀ c ∈ cs, motive c) → motive (WTree.node γ d cs)) :
    ∀ T : WTree.{u}, motive T := by
  intro T
  refine WTree.rec (motive_1 := motive)
    (motive_2 := fun cs => ∀ c ∈ cs, motive c) ?_ ?_ ?_ T
  · intro γ d cs ih
    exact node γ d cs ih
  · intro c hc
    exact absurd hc (List.not_mem_nil)
  · intro head tail ih_head ih_tail c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ih_head
    · exact ih_tail c hc'

section Relabel

/-- Apply `f : ℕ → ℕ` to every terminal value of a tree. Labels and
shape are unchanged; a leaf `some n` becomes `some (f n)`. -/
def relabelTerminals (f : ℕ → ℕ) : WTree.{u} → WTree.{u}
  | WTree.node γ d cs => WTree.node γ (d.map f) (cs.map (relabelTerminals f))

theorem relabelTerminals_label (f : ℕ → ℕ) (T : WTree.{u}) :
    (relabelTerminals f T).label = T.label := by
  cases T with
  | node γ d cs => simp [relabelTerminals]

theorem relabelTerminals_delta (f : ℕ → ℕ) (T : WTree.{u}) :
    (relabelTerminals f T).delta = T.delta.map f := by
  cases T with
  | node γ d cs => simp [relabelTerminals]

theorem relabelTerminals_children (f : ℕ → ℕ) (T : WTree.{u}) :
    (relabelTerminals f T).children = T.children.map (relabelTerminals f) := by
  cases T with
  | node γ d cs => simp [relabelTerminals]

/-- Relabelling acts on the terminal list by mapping `f` over it. -/
theorem relabelTerminals_terminals (f : ℕ → ℕ) (T : WTree.{u}) :
    (relabelTerminals f T).terminals = T.terminals.map f := by
  induction T using wtree_induction with
  | node γ d cs ih =>
    cases d with
    | some n =>
      cases cs with
      | nil => simp [relabelTerminals]
      | cons c cs' =>
        simp only [relabelTerminals, List.map_cons, WTree.terminals_node_cons]
        rw [List.flatMap_cons, List.flatMap_map, List.map_flatMap,
          List.flatMap_cons, ih c List.mem_cons_self]
        congr 1
        apply List.flatMap_congr
        intro x hx
        exact ih x (List.mem_cons_of_mem _ hx)
    | none =>
      cases cs with
      | nil => simp [relabelTerminals]
      | cons c cs' =>
        simp only [relabelTerminals, List.map_cons, WTree.terminals_node_cons]
        rw [List.flatMap_cons, List.flatMap_map, List.map_flatMap,
          List.flatMap_cons, ih c List.mem_cons_self]
        congr 1
        apply List.flatMap_congr
        intro x hx
        exact ih x (List.mem_cons_of_mem _ hx)

/-- Relabelling preserves the local structural conditions. -/
theorem relabelTerminals_isWTree (f : ℕ → ℕ) {γ : Ordinal.{u}} {T : WTree.{u}}
    (h : IsWTree fund γ T) : IsWTree fund γ (relabelTerminals f T) := by
  induction h with
  | leaf =>
    simp only [relabelTerminals]
    exact IsWTree.leaf
  | succ hne h ih =>
    simp only [relabelTerminals]
    refine IsWTree.succ ?_ ?_
    · simpa using hne
    · intro c hc
      rw [List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      exact ih c' hc'
  | lim hγ hc ih =>
    simp only [relabelTerminals, List.map_cons, List.map_nil]
    exact IsWTree.lim hγ ih

/-- A `Pairwise` list stays pairwise after mapping through `f`, when
`f` preserves the relation on the values that occur. -/
theorem pairwise_map_of {R R' : ℕ → ℕ → Prop} {f : ℕ → ℕ} {P : ℕ → Prop}
    (hf : ∀ {a b}, P a → P b → R a b → R' (f a) (f b)) :
    ∀ {l : List ℕ}, l.Pairwise R → (∀ n ∈ l, P n) → (l.map f).Pairwise R' := by
  intro l h
  induction h with
  | nil => intro _; exact List.Pairwise.nil
  | cons hrel htail ih =>
    intro hP
    refine List.Pairwise.cons (fun b hb => ?_)
      (ih (fun n hn => hP n (List.mem_cons_of_mem _ hn)))
    rw [List.mem_map] at hb
    obtain ⟨b', hb', rfl⟩ := hb
    exact hf (hP _ List.mem_cons_self) (hP _ (List.mem_cons_of_mem _ hb'))
      (hrel _ hb')

/-- Relabelling preserves membership in `W_γ`, when `f` is strictly
monotone on the terminal values that occur. -/
theorem relabelTerminals_memW_of (f : ℕ → ℕ) {P : ℕ → Prop}
    (hf : ∀ {a b}, P a → P b → a < b → f a < f b)
    {γ : Ordinal.{u}} {T : WTree.{u}} (h : MemW fund γ T)
    (hP : ∀ n ∈ T.terminals, P n) :
    MemW fund γ (relabelTerminals f T) := by
  refine ⟨relabelTerminals_isWTree f h.1, ?_⟩
  rw [relabelTerminals_terminals]
  exact pairwise_map_of (fun ha hb hab => hf ha hb hab) h.2 hP

/-- Two lists map to the same list under `g` only when they are equal,
given `g` is injective on the elements that occur. -/
theorem list_map_eq_of_injOn {α β : Type*} {g : α → β} {l₁ l₂ : List α}
    (h : ∀ a ∈ l₁, ∀ b ∈ l₂, g a = g b → a = b) :
    l₁.map g = l₂.map g → l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    intro h'
    cases l₂ with
    | nil => rfl
    | cons b bs => simp at h'
  | cons a as ih =>
    intro h'
    cases l₂ with
    | nil => simp at h'
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h'
      obtain ⟨hab, htail⟩ := h'
      have hab' : a = b := h a List.mem_cons_self b List.mem_cons_self hab
      subst hab'
      rw [ih (fun x hx y hy hxy =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy) htail]

/-- Relabelling is injective on `W_γ` trees whose terminal values
satisfy `P`, when `f` is injective on `P`. Proved by transfinite
induction on `γ` (following `wlt_irrefl`): leaves are read off from
the terminal value, successor nodes from the (injective) child lists,
limit nodes from the single child (whose ladder rung is pinned down
by the preserved root label). -/
theorem relabelTerminals_inj_of (f : ℕ → ℕ) {P : ℕ → Prop}
    (hf : ∀ {a b}, P a → P b → f a = f b → a = b) (hfund : IsFundSeq fund) :
    ∀ γ : Ordinal.{u}, ∀ {T R : WTree.{u}}, MemW fund γ T → MemW fund γ R →
      (∀ n ∈ T.terminals, P n) → (∀ n ∈ R.terminals, P n) →
      relabelTerminals f T = relabelTerminals f R → T = R := by
  intro γ
  exact WellFoundedLT.induction γ (motive := fun γ => ∀ {T R : WTree.{u}},
    MemW fund γ T → MemW fund γ R → (∀ n ∈ T.terminals, P n) →
    (∀ n ∈ R.terminals, P n) → relabelTerminals f T = relabelTerminals f R →
    T = R) (by
    intro δ ih T R hT hR hTP hRP heq
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨ζ, hζ⟩ | hδlim
    · obtain ⟨n, rfl⟩ := memW_zero hT
      obtain ⟨m, rfl⟩ := memW_zero hR
      have hfm : f n = f m := by
        have h1 := congrArg WTree.delta heq
        simpa [relabelTerminals] using h1
      have hPn : P n := hTP n (by simp)
      have hPm : P m := hRP m (by simp)
      rw [hf hPn hPm hfm]
    · rw [Order.succ_eq_add_one] at hζ
      subst hζ
      have hltζ : ζ < ζ + 1 := by
        rw [← Order.succ_eq_add_one]
        exact Order.lt_succ _
      obtain ⟨cs, _hne, rfl, hchT⟩ := memW_succ hT
      obtain ⟨ds, _hne', rfl, hchR⟩ := memW_succ hR
      simp only [relabelTerminals, WTree.node.injEq] at heq
      obtain ⟨-, -, heq⟩ := heq
      have hcs : cs = ds := by
        refine list_map_eq_of_injOn ?_ heq
        intro c hc d hd hcd
        have hmemc : MemW fund ζ c := by
          have hlab : c.label = ζ := isWTree_root_label (hchT c hc).1
          rw [← hlab]
          exact memW_child hT hc
        exact ih ζ hltζ hmemc (hchR d hd)
          (fun n hn => hTP n (List.Sublist.subset
            (terminals_sublist_of_mem_children hc _ _) hn))
          (fun n hn => hRP n (List.Sublist.subset
            (terminals_sublist_of_mem_children hd _ _) hn))
          hcd
      rw [hcs]
    · obtain ⟨k, c, rfl, hcI⟩ := isWTree_lim hδlim hT.1
      obtain ⟨k', d, rfl, hdI⟩ := isWTree_lim hδlim hR.1
      simp only [relabelTerminals, WTree.node.injEq] at heq
      have hcd : relabelTerminals f c = relabelTerminals f d := by
        simpa using heq
      have hlab : c.label = d.label := by
        have h1 := congrArg WTree.label hcd
        rwa [relabelTerminals_label, relabelTerminals_label] at h1
      have hmemc : MemW fund (fund δ k) c := by
        have hcchild : c ∈ (WTree.node δ none [c]).children := by simp
        have hc' := memW_child hT hcchild
        rwa [isWTree_root_label hcI] at hc'
      have hmemd : MemW fund (fund δ k) d := by
        have hrung : fund δ k' = fund δ k := by
          rw [← isWTree_root_label hdI, ← hlab, isWTree_root_label hcI]
        rw [← hrung]
        have hdchild : d ∈ (WTree.node δ none [d]).children := by simp
        have hd' := memW_child hR hdchild
        rwa [isWTree_root_label hdI] at hd'
      have hcc : c = d := ih (fund δ k) (hfund δ hδlim k) hmemc hmemd
        (fun n hn => hTP n (List.Sublist.subset
          (terminals_sublist_of_mem_children (by simp) _ _) hn))
        (fun n hn => hRP n (List.Sublist.subset
          (terminals_sublist_of_mem_children (by simp) _ _) hn))
        hcd
      rw [hcc])

/-- `ListLex` is preserved when each element is mapped through `g`,
given `g` is injective on the elements that occur and preserves the
relation pointwise. (The analogue of `listLex_map`, without assuming
a global inverse: the injectivity is only needed on the lists at
hand.) -/
theorem listLex_map_iff_of {α : Type*} {r : α → α → Prop} {g : α → α}
    {l₁ l₂ : List α}
    (hinj : ∀ a ∈ l₁, ∀ b ∈ l₂, g a = g b → a = b)
    (hiff : ∀ a ∈ l₁, ∀ b ∈ l₂, r (g a) (g b) ↔ r a b) :
    ListLex r (l₁.map g) (l₂.map g) ↔ ListLex r l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => constructor <;> intro h <;> cases h
    | cons b bs => constructor <;> intro h <;> cases h
  | cons a as ih =>
    cases l₂ with
    | nil => constructor <;> intro h <;> cases h
    | cons b bs =>
      simp only [List.map_cons]
      by_cases hab : g a = g b
      · have hab' : a = b := hinj a List.mem_cons_self b List.mem_cons_self hab
        subst hab'
        rw [listLex_cons_iff, listLex_cons_iff]
        exact or_congr (hiff a List.mem_cons_self a List.mem_cons_self) (ih
          (fun x hx y hy hxy =>
            hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)
          (fun x hx y hy =>
            hiff x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)))
      · rw [listLex_head_iff hab,
          listLex_head_iff (fun h => hab (congrArg g h))]
        exact hiff a List.mem_cons_self b List.mem_cons_self

/-- Relabelling preserves the order `WLT` on `W_γ`, when `f` is
strictly monotone on the terminal values that occur. Proved by
transfinite induction on `γ`: leaves compare by terminal values,
successor nodes by count then lexicographic recursion (via
`listLex_map_iff_of`), limit nodes by successor label then recursion
(the ladder rung is pinned down by the label equality). -/
theorem relabelTerminals_wlt_of (f : ℕ → ℕ) {P : ℕ → Prop}
    (hf : ∀ {a b}, P a → P b → (f a < f b ↔ a < b)) (hfund : IsFundSeq fund) :
    ∀ γ : Ordinal.{u}, ∀ {T R : WTree.{u}}, MemW fund γ T → MemW fund γ R →
      (∀ n ∈ T.terminals, P n) → (∀ n ∈ R.terminals, P n) →
      (WLT (relabelTerminals f T) (relabelTerminals f R) ↔ WLT T R) := by
  intro γ
  exact WellFoundedLT.induction γ (motive := fun γ => ∀ {T R : WTree.{u}},
    MemW fund γ T → MemW fund γ R → (∀ n ∈ T.terminals, P n) →
    (∀ n ∈ R.terminals, P n) →
    (WLT (relabelTerminals f T) (relabelTerminals f R) ↔ WLT T R)) (by
    intro δ ih T R hT hR hTP hRP
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨ζ, hζ⟩ | hδlim
    · obtain ⟨n, rfl⟩ := memW_zero hT
      obtain ⟨m, rfl⟩ := memW_zero hR
      have hPn : P n := hTP n (by simp)
      have hPm : P m := hRP m (by simp)
      simp only [relabelTerminals]
      show WLT (WTree.node 0 (some (f n)) []) (WTree.node 0 (some (f m)) []) ↔
        WLT (WTree.node 0 (some n) []) (WTree.node 0 (some m) [])
      rw [wlt_leaf_iff, wlt_leaf_iff]
      exact hf hPn hPm
    · rw [Order.succ_eq_add_one] at hζ
      subst hζ
      have hltζ : ζ < ζ + 1 := by
        rw [← Order.succ_eq_add_one]
        exact Order.lt_succ _
      obtain ⟨cs, _hne, rfl, hchT⟩ := memW_succ hT
      obtain ⟨ds, _hne', rfl, hchR⟩ := memW_succ hR
      simp only [relabelTerminals]
      show WLT (WTree.node (ζ + 1) none (cs.map (relabelTerminals f)))
          (WTree.node (ζ + 1) none (ds.map (relabelTerminals f))) ↔
        WLT (WTree.node (ζ + 1) none cs) (WTree.node (ζ + 1) none ds)
      rw [wlt_succ_iff, wlt_succ_iff]
      simp only [List.length_map]
      apply or_congr Iff.rfl
      apply and_congr Iff.rfl
      apply listLex_map_iff_of
      · intro c hc d hd hcd
        have hinj : ∀ {a b}, P a → P b → f a = f b → a = b := by
          intro a b ha hb hab
          rcases lt_trichotomy a b with h | h | h
          · exact absurd ((hf ha hb).mpr h) (by rw [hab]; exact lt_irrefl _)
          · exact h
          · exact absurd ((hf hb ha).mpr h) (by rw [hab]; exact lt_irrefl _)
        exact relabelTerminals_inj_of f hinj hfund ζ
          (hchT c hc) (hchR d hd)
          (fun n hn => hTP n (List.Sublist.subset
            (terminals_sublist_of_mem_children hc _ _) hn))
          (fun n hn => hRP n (List.Sublist.subset
            (terminals_sublist_of_mem_children hd _ _) hn))
          hcd
      · intro c hc d hd
        exact ih ζ hltζ (hchT c hc) (hchR d hd)
          (fun n hn => hTP n (List.Sublist.subset
            (terminals_sublist_of_mem_children hc _ _) hn))
          (fun n hn => hRP n (List.Sublist.subset
            (terminals_sublist_of_mem_children hd _ _) hn))
    · obtain ⟨k, c, rfl, hcI⟩ := isWTree_lim hδlim hT.1
      obtain ⟨k', d, rfl, hdI⟩ := isWTree_lim hδlim hR.1
      have hmemc : MemW fund (fund δ k) c := by
        have hcchild : c ∈ (WTree.node δ none [c]).children := by simp
        have hc' := memW_child hT hcchild
        rwa [isWTree_root_label hcI] at hc'
      have hmemd0 : MemW fund (fund δ k') d := by
        have hdchild : d ∈ (WTree.node δ none [d]).children := by simp
        have hd' := memW_child hR hdchild
        rwa [isWTree_root_label hdI] at hd'
      simp only [relabelTerminals, List.map_cons, List.map_nil]
      show WLT (WTree.node δ none [relabelTerminals f c])
          (WTree.node δ none [relabelTerminals f d]) ↔
        WLT (WTree.node δ none [c]) (WTree.node δ none [d])
      rw [wlt_lim_iff hδlim, wlt_lim_iff hδlim]
      simp only [relabelTerminals_label]
      constructor
      · rintro (h | ⟨heq, h'⟩)
        · exact Or.inl h
        · refine Or.inr ⟨heq, ?_⟩
          have hrung : fund δ k' = fund δ k := by
            rw [← isWTree_root_label hdI, ← heq, isWTree_root_label hcI]
          have hmemd : MemW fund (fund δ k) d := by
            rw [hrung] at hmemd0
            exact hmemd0
          exact (ih (fund δ k) (hfund δ hδlim k) hmemc hmemd
            (fun n hn => hTP n (List.Sublist.subset
              (terminals_sublist_of_mem_children (by simp) _ _) hn))
            (fun n hn => hRP n (List.Sublist.subset
              (terminals_sublist_of_mem_children (by simp) _ _) hn))).mp h'
      · rintro (h | ⟨heq, h'⟩)
        · exact Or.inl h
        · refine Or.inr ⟨heq, ?_⟩
          have hrung : fund δ k' = fund δ k := by
            rw [← isWTree_root_label hdI, ← heq, isWTree_root_label hcI]
          have hmemd : MemW fund (fund δ k) d := by
            rw [hrung] at hmemd0
            exact hmemd0
          exact (ih (fund δ k) (hfund δ hδlim k) hmemc hmemd
            (fun n hn => hTP n (List.Sublist.subset
              (terminals_sublist_of_mem_children (by simp) _ _) hn))
            (fun n hn => hRP n (List.Sublist.subset
              (terminals_sublist_of_mem_children (by simp) _ _) hn))).mpr h')

/-- Mapping a list through a function that is the identity on the
list's elements leaves the list unchanged. -/
theorem list_map_id_of {α : Type*} {g : α → α} :
    ∀ {l : List α}, (∀ c ∈ l, g c = c) → l.map g = l := by
  intro l h
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons]
    rw [h c List.mem_cons_self]
    congr 1
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Relabelling twice composes: if `f ∘ g` is the identity on the
terminal values that occur, the double relabelling is the identity.
Proved by transfinite induction on `γ`. -/
theorem relabelTerminals_comp_of (f g : ℕ → ℕ) (hfund : IsFundSeq fund) :
    ∀ γ : Ordinal.{u}, ∀ {T : WTree.{u}}, MemW fund γ T →
      (∀ n ∈ T.terminals, f (g n) = n) →
      relabelTerminals f (relabelTerminals g T) = T := by
  intro γ
  exact WellFoundedLT.induction γ (motive := fun γ => ∀ {T : WTree.{u}},
    MemW fund γ T → (∀ n ∈ T.terminals, f (g n) = n) →
    relabelTerminals f (relabelTerminals g T) = T) (by
    intro δ ih T hT hfg
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨ζ, hζ⟩ | hδlim
    · obtain ⟨n, rfl⟩ := memW_zero hT
      simp only [relabelTerminals]
      show WTree.node 0 (some (f (g n))) [] = WTree.node 0 (some n) []
      rw [hfg n (by simp)]
    · rw [Order.succ_eq_add_one] at hζ
      subst hζ
      have hltζ : ζ < ζ + 1 := by
        rw [← Order.succ_eq_add_one]
        exact Order.lt_succ _
      obtain ⟨cs, _hne, rfl, hch⟩ := memW_succ hT
      simp only [relabelTerminals]
      show WTree.node (ζ + 1) none
          ((cs.map (relabelTerminals g)).map (relabelTerminals f)) =
        WTree.node (ζ + 1) none cs
      have hmap : (cs.map (relabelTerminals g)).map (relabelTerminals f) = cs := by
        rw [List.map_map]
        exact list_map_id_of (fun c hc => ih ζ hltζ (hch c hc)
          (fun n hn => hfg n (List.Sublist.subset
            (terminals_sublist_of_mem_children hc _ _) hn)))
      rw [hmap]
    · obtain ⟨k, c, rfl, hcI⟩ := isWTree_lim hδlim hT.1
      simp only [relabelTerminals, List.map_cons, List.map_nil]
      show WTree.node δ none [relabelTerminals f (relabelTerminals g c)] =
        WTree.node δ none [c]
      have hmemc : MemW fund (fund δ k) c := by
        have hcchild : c ∈ (WTree.node δ none [c]).children := by simp
        have hc' := memW_child hT hcchild
        rwa [isWTree_root_label hcI] at hc'
      rw [ih (fund δ k) (hfund δ hδlim k) hmemc
        (fun n hn => hfg n (List.Sublist.subset
          (terminals_sublist_of_mem_children (by simp) _ _) hn))])

end Relabel

section V

/-- The maximum terminal value of a tree (0 if there are none). -/
def maxTerm (T : WTree.{u}) : ℕ := T.terminals.foldr max 0

theorem le_foldr_max {l : List ℕ} {n : ℕ} (hn : n ∈ l) : n ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hn
  | cons a as ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hn with rfl | hn
    · exact le_max_left _ _
    · exact le_trans (ih hn) (le_max_right _ _)

/-- Every terminal value of a tree is at most its maximum. -/
theorem le_maxTerm (T : WTree.{u}) {n : ℕ} (hn : n ∈ T.terminals) :
    n ≤ maxTerm T :=
  le_foldr_max hn

/-- Every tree in `W_γ` has at least one terminal value. -/
theorem terminals_nonempty {γ : Ordinal.{u}} {T : WTree.{u}}
    (h : IsWTree fund γ T) : T.terminals ≠ [] := by
  induction h with
  | leaf => simp
  | succ hne h ih =>
    obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [WTree.terminals_node_cons]
    intro h
    rw [List.flatMap_eq_nil_iff] at h
    exact ih c List.mem_cons_self (h c List.mem_cons_self)
  | lim hγ hc ih =>
    simpa [WTree.terminals_node_cons] using ih

/-- Lexicographic comparison of lists with one element appended:
compare the prefixes first; if they are equal, compare the appended
elements. Irreflexivity of `r` is needed: with equal heads the
comparison must fall through to the tails. -/
theorem listLex_singleton {α : Type*} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) {c d : α} :
    ListLex r [c] [d] ↔ r c d := by
  constructor
  · intro h
    cases h with
    | head h => exact h
    | cons h => cases h
  · intro h
    by_cases hcd : c = d
    · subst hcd
      exact absurd h (hirr _)
    · exact ListLex.head h

theorem listLex_append_singleton {α : Type*} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) {cs ds : List α} {c d : α}
    (hlen : cs.length = ds.length) :
    ListLex r (cs ++ [c]) (ds ++ [d]) ↔ ListLex r cs ds ∨ (cs = ds ∧ r c d) := by
  induction cs generalizing ds with
  | nil =>
    revert hlen
    cases ds with
    | nil =>
      intro _
      simp only [List.nil_append]
      constructor
      · intro h
        exact Or.inr ⟨by simp, (listLex_singleton hirr).mp h⟩
      · rintro (h | ⟨-, h⟩)
        · cases h
        · exact (listLex_singleton hirr).mpr h
    | cons b bs =>
      intro h
      simp at h
  | cons a as ih =>
    revert hlen
    cases ds with
    | nil =>
      intro h
      simp at h
    | cons b bs =>
      intro hlen
      simp only [List.length_cons] at hlen
      have hlen' : as.length = bs.length := Nat.succ.inj hlen
      simp only [List.cons_append]
      by_cases hab : a = b
      · subst hab
        rw [listLex_cons_iff, listLex_cons_iff, ih hlen']
        simp [hirr a]
      · simp only [listLex_head_iff hab]
        simp [hab]

/-- `V_n`: the trees in `W_{α+1}` whose root has exactly `n` successors
(Schipperus, Lemma `lemm-ordertype`). -/
def V (fund : Ordinal.{u} → ℕ → Ordinal.{u}) (α : Ordinal.{u}) (n : ℕ) :
    Type (u + 1) :=
  {T : WTree.{u} // MemW fund (α + 1) T ∧ T.children.length = n}

/-- `WLT` restricts to a linear order on `V_n` (same pattern as
`wltLinearOrder`). -/
noncomputable def vLinearOrder (hfund : IsFundSeq fund) (α : Ordinal.{u}) (n : ℕ) :
    LinearOrder (V fund α n) where
  le a b := WLT a.1 b.1 ∨ a.1 = b.1
  lt a b := WLT a.1 b.1
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with hab | hab <;> rcases hbc with hbc | hbc
    · exact Or.inl (wlt_trans hfund (α + 1) a.1 b.1 c.1 a.2.1 b.2.1 c.2.1 hab hbc)
    · exact Or.inl (by rw [← hbc]; exact hab)
    · exact Or.inl (by rw [hab]; exact hbc)
    · exact Or.inr (hab.trans hbc)
  le_antisymm a b hab hba := by
    rcases hab with hab | hab <;> rcases hba with hba | hba
    · exact absurd (wlt_trans hfund (α + 1) a.1 b.1 a.1 a.2.1 b.2.1 a.2.1 hab hba)
        (wlt_irrefl hfund (α + 1) a.1 a.2.1)
    · exact Subtype.ext hba.symm
    · exact Subtype.ext hab
    · exact Subtype.ext hab
  le_total a b := by
    rcases wlt_total hfund (α + 1) a.1 b.1 a.2.1 b.2.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h' | h')
      · exact wlt_irrefl hfund (α + 1) a.1 a.2.1
          (wlt_trans hfund (α + 1) a.1 b.1 a.1 a.2.1 b.2.1 a.2.1 h h')
      · exact wlt_irrefl hfund (α + 1) a.1 a.2.1 (by rw [h'] at h; exact h)
    · rintro ⟨h, hnot⟩
      rcases h with h | h
      · exact h
      · exact absurd (Or.inr h.symm) hnot

/-- `WLT` is a well-order on `V_n`: transport of `wlt_isWellOrder`
along the injection into `{T // MemW fund (α + 1) T}`. -/
theorem vIsWellOrder (hfund : IsFundSeq fund) (α : Ordinal.{u}) (n : ℕ) :
    IsWellOrder (V fund α n) (fun a b => WLT a.1 b.1) := by
  haveI := wlt_isWellOrder hfund (α + 1)
  exact Function.Injective.isWellOrder
    (fun a b : {T : WTree.{u} // MemW fund (α + 1) T} => WLT a.1 b.1)
    (f := fun a : V fund α n =>
      (⟨a.1, a.2.1⟩ : {T : WTree.{u} // MemW fund (α + 1) T}))
    (fun a b hab => by
      have h : a.1 = b.1 :=
        congrArg (fun x : {T : WTree.{u} // MemW fund (α + 1) T} => (x : WTree.{u})) hab
      exact Subtype.ext h)

/-- `ot(V_n)`: the order type of the trees in `W_{α+1}` with exactly
`n` successors at the root. -/
noncomputable def otV (hfund : IsFundSeq fund) (α : Ordinal.{u}) (n : ℕ) :
    Ordinal.{u+1} :=
  @Ordinal.type (V fund α n) (fun a b => WLT a.1 b.1) (vIsWellOrder hfund α n)

/-- The terminals of a node are the concatenation of its children's
terminals. -/
theorem terminals_node (γ : Ordinal.{u}) (cs : List WTree.{u}) :
    (WTree.node γ none cs).terminals = cs.flatMap WTree.terminals := by
  simp [WTree.terminals]

/-- The `foldr max 0` of a nonempty list of naturals occurs in the list. -/
theorem foldr_max_mem {l : List ℕ} (hl : l ≠ []) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih =>
    rw [List.foldr_cons]
    by_cases has : as = []
    · subst has
      simp only [List.foldr_nil, max_eq_left (Nat.zero_le a), List.mem_singleton]
    · have h := ih has
      rcases max_choice a (as.foldr max 0) with h' | h'
      · rw [h']; exact List.mem_cons_self
      · rw [h']; exact List.mem_cons_of_mem _ h

/-- The maximum terminal value of a tree with a nonempty terminal list
occurs in that list. -/
theorem maxTerm_mem (T : WTree.{u}) (h : T.terminals ≠ []) :
    maxTerm T ∈ T.terminals :=
  foldr_max_mem h

/-- The children of a `W_{α+1}` tree at the end of a prefix list all
lie in `W_α`. -/
theorem memW_of_mem_children_prefix {α : Ordinal.{u}} {T : WTree.{u}}
    (hT : MemW fund (α + 1) T) {ps : List WTree.{u}} {c : WTree.{u}}
    (hT' : T = WTree.node (α + 1) none (ps ++ [c])) :
    ∀ c' ∈ ps, MemW fund α c' := by
  obtain ⟨cs, -, hcs, hch⟩ := memW_succ hT
  have hcs' : ps ++ [c] = cs := by
    have h := congrArg WTree.children (hT'.symm.trans hcs)
    simpa using h
  intro c' hc'
  exact hch c' (by rw [← hcs']; exact List.mem_append_left _ hc')

/-- The tree formed by the first `ps` successors of a `W_{α+1}` tree
is itself in `W_{α+1}`. -/
theorem memW_node_prefix {α : Ordinal.{u}} {T : WTree.{u}}
    (hT : MemW fund (α + 1) T) {ps : List WTree.{u}} {c : WTree.{u}}
    (hne : ps ≠ []) (hT' : T = WTree.node (α + 1) none (ps ++ [c])) :
    MemW fund (α + 1) (WTree.node (α + 1) none ps) := by
  refine ⟨IsWTree.succ hne (fun c' hc' =>
    (memW_of_mem_children_prefix hT hT' c' hc').1), ?_⟩
  have hP : (WTree.node (α + 1) none (ps ++ [c])).terminals.Pairwise (· < ·) := by
    rw [← hT']; exact hT.2
  rw [terminals_node, List.flatMap_append] at hP
  rw [terminals_node]
  exact (List.pairwise_append.mp hP).1

/-- Every terminal value of the last successor exceeds the maximum
terminal value of the prefix tree. -/
theorem lt_maxTerm_of_memW_last {α : Ordinal.{u}} {T : WTree.{u}}
    (hT : MemW fund (α + 1) T) {ps : List WTree.{u}} {c : WTree.{u}}
    (hne : ps ≠ []) (hT' : T = WTree.node (α + 1) none (ps ++ [c]))
    {n : ℕ} (hn : n ∈ c.terminals) :
    maxTerm (WTree.node (α + 1) none ps) < n := by
  have hP : (WTree.node (α + 1) none (ps ++ [c])).terminals.Pairwise (· < ·) := by
    rw [← hT']; exact hT.2
  rw [terminals_node, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at hP
  obtain ⟨-, -, hcross⟩ := List.pairwise_append.mp hP
  have hM : maxTerm (WTree.node (α + 1) none ps) ∈
      (WTree.node (α + 1) none ps).terminals := by
    apply maxTerm_mem
    rw [terminals_node]
    intro h
    rw [List.flatMap_eq_nil_iff] at h
    obtain ⟨c', hc'⟩ := List.exists_mem_of_ne_nil _ hne
    exact terminals_nonempty
      (memW_of_mem_children_prefix hT hT' c' hc').1 (h c' hc')
  rw [terminals_node] at hM
  exact hcross _ hM _ hn

/-- Appending a shifted `W_α` tree to the successors of a `W_{α+1}`
tree stays in `W_{α+1}`: the shift `· + (M + 1)` puts every terminal
of the new child above the prefix maximum `M`. -/
theorem memW_node_join {α : Ordinal.{u}} {P R : WTree.{u}}
    (hP : MemW fund (α + 1) P)
    (hR : MemW fund α R) :
    MemW fund (α + 1) (WTree.node (α + 1) none
      (P.children ++ [relabelTerminals (· + (maxTerm P + 1)) R])) := by
  obtain ⟨cs, -, hPnode, hch⟩ := memW_succ hP
  have hPc : P.children = cs := by rw [hPnode]; rfl
  have hR' : MemW fund α (relabelTerminals (· + (maxTerm P + 1)) R) :=
    relabelTerminals_memW_of (· + (maxTerm P + 1))
      (fun _ _ hab => by omega) hR (fun _ _ => True.intro)
  have hPterm : P.terminals = P.children.flatMap WTree.terminals := by
    rw [hPnode, terminals_node, WTree.children_node]
  refine ⟨IsWTree.succ
    (List.ne_nil_of_mem
      (List.mem_append_right _ (List.mem_singleton_self _)))
    (fun c hc => ?_), ?_⟩
  · rcases List.mem_append.mp hc with hc | hc
    · exact (hch c (by rw [← hPc]; exact hc)).1
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact hR'.1
  · have hterm : (WTree.node (α + 1) none
        (P.children ++ [relabelTerminals (· + (maxTerm P + 1)) R])).terminals =
        P.terminals ++ (relabelTerminals (· + (maxTerm P + 1)) R).terminals := by
      rw [terminals_node, List.flatMap_append, hPterm]
      congr 1
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hterm, relabelTerminals_terminals]
    refine List.pairwise_append.mpr ⟨hP.2, ?_, ?_⟩
    · exact pairwise_map_of (fun _ _ hab => by omega) hR.2 (fun _ _ => True.intro)
    · intro a ha b hb
      rw [List.mem_map] at hb
      obtain ⟨r, hr, rfl⟩ := hb
      have hle : a ≤ maxTerm P := le_maxTerm P ha
      omega

/-- A `W_{α+1}` tree is the node over its own children. -/
theorem memW_succ_eq {α : Ordinal.{u}} {T : WTree.{u}} (hT : MemW fund (α + 1) T) :
    T = WTree.node (α + 1) none T.children := by
  obtain ⟨cs, -, hnode, -⟩ := memW_succ hT
  rw [hnode]
  congr 1

/-- A child of a `W_{α+1}` tree lies in `W_α`. -/
theorem memW_child_of_mem_children {α : Ordinal.{u}} {T : WTree.{u}}
    (hT : MemW fund (α + 1) T) {c : WTree.{u}} (hc : c ∈ T.children) :
    MemW fund α c := by
  obtain ⟨cs, -, hnode, hch⟩ := memW_succ hT
  have hcc : T.children = cs := by rw [hnode]; rfl
  exact hch c (by rw [← hcc]; exact hc)

/-- Split a `V_{n+1}` tree into its `n`-successor prefix and its last
successor, relabelled down by `M + 1` where `M` is the prefix maximum.
(`n ≥ 1` so the prefix is nonempty.) -/
noncomputable def splitLast (hfund : IsFundSeq fund) {α : Ordinal.{u}} {n : ℕ}
    (hn : 1 ≤ n) (T : V fund α (n + 1)) :
    V fund α n × {T : WTree.{u} // MemW fund α T} := by
  have hcslen : T.1.children.length = n + 1 := T.2.2
  have hne : T.1.children ≠ [] := by
    intro h
    rw [h, List.length_nil] at hcslen
    omega
  have hcs' : T.1.children =
      T.1.children.dropLast ++ [T.1.children.getLast hne] :=
    (List.dropLast_append_getLast hne).symm
  have hpslen : T.1.children.dropLast.length = n := by
    rw [List.length_dropLast, hcslen]
    omega
  have hpsne : T.1.children.dropLast ≠ [] := by
    intro h
    rw [h, List.length_nil] at hpslen
    omega
  have hT' : T.1 = WTree.node (α + 1) none
      (T.1.children.dropLast ++ [T.1.children.getLast hne]) := by
    have h1 := memW_succ_eq T.2.1
    rw [hcs'] at h1
    exact h1
  have hPmem : MemW fund (α + 1)
      (WTree.node (α + 1) none T.1.children.dropLast) :=
    memW_node_prefix T.2.1 hpsne hT'
  have hcM : MemW fund α (T.1.children.getLast hne) :=
    memW_child_of_mem_children T.2.1 (List.getLast_mem hne)
  have hRmem : MemW fund α
      (relabelTerminals
        (· - (maxTerm (WTree.node (α + 1) none T.1.children.dropLast) + 1))
        (T.1.children.getLast hne)) :=
    relabelTerminals_memW_of
      (· - (maxTerm (WTree.node (α + 1) none T.1.children.dropLast) + 1))
      (fun ha hb hab => by omega) hcM
      (fun n hn' => lt_maxTerm_of_memW_last T.2.1 hpsne hT' hn')
  exact (⟨WTree.node (α + 1) none T.1.children.dropLast, hPmem, hpslen⟩,
    ⟨relabelTerminals
      (· - (maxTerm (WTree.node (α + 1) none T.1.children.dropLast) + 1))
      (T.1.children.getLast hne), hRmem⟩)

/-- Join a `V_n` tree and a `W_α` tree into a `V_{n+1}` tree, shifting
the new last successor up by `M + 1` where `M` is the prefix maximum. -/
noncomputable def joinLast (hfund : IsFundSeq fund) {α : Ordinal.{u}} {n : ℕ}
    (hn : 1 ≤ n)
    (p : V fund α n × {T : WTree.{u} // MemW fund α T}) : V fund α (n + 1) := by
  obtain ⟨P, R⟩ := p
  refine ⟨WTree.node (α + 1) none
    (P.1.children ++ [relabelTerminals (· + (maxTerm P.1 + 1)) R.1]),
    memW_node_join P.2.1 R.2, ?_⟩
  rw [WTree.children_node, List.length_append, List.length_singleton, P.2.2]

/-- The lexicographic order on `V_n × W_α` is asymmetric. -/
theorem prodLex_wlt_asymm {α : Ordinal.{u}} {n : ℕ} (hfund : IsFundSeq fund)
    {a b : V fund α n × {T : WTree.{u} // MemW fund α T}}
    (h1 : Prod.Lex (fun x y : V fund α n => WLT x.1 y.1)
      (fun x y : {T : WTree.{u} // MemW fund α T} => WLT x.1 y.1) a b)
    (h2 : Prod.Lex (fun x y : V fund α n => WLT x.1 y.1)
      (fun x y : {T : WTree.{u} // MemW fund α T} => WLT x.1 y.1) b a) :
    False := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  simp only [Prod.lex_iff] at h1 h2
  rcases h1 with h1 | ⟨h1eq, h1⟩ <;> rcases h2 with h2 | ⟨h2eq, h2⟩
  · exact wlt_irrefl hfund (α + 1) a₁.1 a₁.2.1
      (wlt_trans hfund (α + 1) a₁.1 b₁.1 a₁.1 a₁.2.1 b₁.2.1 a₁.2.1 h1 h2)
  · rw [h2eq] at h1
    exact wlt_irrefl hfund (α + 1) a₁.1 a₁.2.1 h1
  · rw [← h1eq] at h2
    exact wlt_irrefl hfund (α + 1) a₁.1 a₁.2.1 h2
  · exact wlt_irrefl hfund α a₂.1 a₂.2
      (wlt_trans hfund α a₂.1 b₂.1 a₂.1 a₂.2 b₂.2 a₂.2 h1 h2)

/-- The lexicographic linear order on `V_n × W_α`: compare the `V_n`
components first, then the `W_α` components. -/
noncomputable def prodLexLinearOrder (hfund : IsFundSeq fund) (α : Ordinal.{u})
    (n : ℕ) :
    LinearOrder (V fund α n × {T : WTree.{u} // MemW fund α T}) where
  le a b := Prod.Lex (fun x y : V fund α n => WLT x.1 y.1)
      (fun x y : {T : WTree.{u} // MemW fund α T} => WLT x.1 y.1) a b ∨ a = b
  lt a b := Prod.Lex (fun x y : V fund α n => WLT x.1 y.1)
      (fun x y : {T : WTree.{u} // MemW fund α T} => WLT x.1 y.1) a b
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with hab | hab <;> rcases hbc with hbc | hbc
    · haveI := vIsWellOrder hfund α n
      haveI := wlt_isWellOrder hfund α
      exact Or.inl (IsTrans.trans _ _ _ hab hbc)
    · exact Or.inl (by rw [← hbc]; exact hab)
    · exact Or.inl (by rw [hab]; exact hbc)
    · exact Or.inr (hab.trans hbc)
  le_antisymm a b hab hba := by
    rcases hab with hab | hab <;> rcases hba with hba | hba
    · exact (prodLex_wlt_asymm hfund hab hba).elim
    · exact hba.symm
    · exact hab
    · exact hab
  le_total a b := by
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    rcases wlt_total hfund (α + 1) a₁.1 b₁.1 a₁.2.1 b₁.2.1 with h | h | h
    · exact Or.inl (Or.inl (Prod.Lex.left _ _ h))
    · have ha₁ : a₁ = b₁ := Subtype.ext h
      subst ha₁
      rcases wlt_total hfund α a₂.1 b₂.1 a₂.2 b₂.2 with h2 | h2 | h2
      · exact Or.inl (Or.inl (Prod.Lex.right _ h2))
      · exact Or.inl (Or.inr (Prod.ext rfl (Subtype.ext h2)))
      · exact Or.inr (Or.inl (Prod.Lex.right _ h2))
    · exact Or.inr (Or.inl (Prod.Lex.left _ _ h))
  toDecidableLE := Classical.decRel _
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h' | h')
      · exact prodLex_wlt_asymm hfund h h'
      · subst h'
        exact prodLex_wlt_asymm hfund h h
    · rintro ⟨h, hnot⟩
      rcases h with h | h
      · exact h
      · exact absurd (Or.inr h.symm) hnot

/-- `WLT` is irreflexive on all trees (not only those in some `W_γ`):
by structural induction, using the membership-restricted
irreflexivity of `ListLex` in the successor case. -/
theorem wlt_irrefl_all (T : WTree.{u}) : ¬ WLT T T := by
  induction T using wtree_induction with
  | node γ d cs ih =>
    intro h
    cases h with
    | leaf h => exact absurd h (lt_irrefl _)
    | lim_lt hγ h => exact absurd h (lt_irrefl _)
    | lim_eq hγ heq h' =>
      exact ih _ (List.mem_singleton_self _) h'
    | succ_lt h => exact absurd h (lt_irrefl _)
    | succ_lex hlen h =>
      exact listLex_irrefl_mem (P := (· ∈ cs)) (fun a ha => ih a ha) h
        (fun a ha => ha)

/-- The first component of `splitLast T`: the prefix tree. -/
theorem splitLast_fst (hfund : IsFundSeq fund) {α : Ordinal.{u}} {n : ℕ}
    (hn : 1 ≤ n) (T : V fund α (n + 1)) :
    (splitLast hfund hn T).1.1 = WTree.node (α + 1) none T.1.children.dropLast :=
  rfl

/-- The second component of `splitLast T`: the relabelled last successor. -/
theorem splitLast_snd (hfund : IsFundSeq fund) {α : Ordinal.{u}} {n : ℕ}
    (hn : 1 ≤ n) (T : V fund α (n + 1)) (hne : T.1.children ≠ []) :
    (splitLast hfund hn T).2.1 = relabelTerminals
      (· - (maxTerm (WTree.node (α + 1) none T.1.children.dropLast) + 1))
      (T.1.children.getLast hne) :=
  rfl

/-- The tree produced by `joinLast`: the node over the joined children. -/
theorem joinLast_fst (hfund : IsFundSeq fund) {α : Ordinal.{u}} {n : ℕ}
    (hn : 1 ≤ n) (p : V fund α n × {T : WTree.{u} // MemW fund α T}) :
    (joinLast hfund hn p).1 = WTree.node (α + 1) none
      (p.1.1.children ++ [relabelTerminals (· + (maxTerm p.1.1 + 1)) p.2.1]) :=
  rfl

/-- `joinLast` undoes `splitLast`. -/
theorem splitLast_joinLast (hfund : IsFundSeq fund) {α : Ordinal.{u}} {n : ℕ}
    (hn : 1 ≤ n) (T : V fund α (n + 1)) :
    joinLast hfund hn (splitLast hfund hn T) = T := by
  have hne : T.1.children ≠ [] := by
    intro h
    have hcslen : T.1.children.length = n + 1 := T.2.2
    rw [h, List.length_nil] at hcslen
    omega
  have hpslen : T.1.children.dropLast.length = n := by
    rw [List.length_dropLast, T.2.2]
    omega
  have hpsne : T.1.children.dropLast ≠ [] := by
    intro h
    rw [h, List.length_nil] at hpslen
    omega
  have hT' : T.1 = WTree.node (α + 1) none
      (T.1.children.dropLast ++ [T.1.children.getLast hne]) := by
    have h1 := memW_succ_eq T.2.1
    have hcs' : T.1.children =
        T.1.children.dropLast ++ [T.1.children.getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    rw [hcs'] at h1
    exact h1
  have hcomp : relabelTerminals
      (· + (maxTerm (WTree.node (α + 1) none T.1.children.dropLast) + 1))
      (relabelTerminals
        (· - (maxTerm (WTree.node (α + 1) none T.1.children.dropLast) + 1))
        (T.1.children.getLast hne)) = T.1.children.getLast hne :=
    relabelTerminals_comp_of
      (· + (maxTerm (WTree.node (α + 1) none T.1.children.dropLast) + 1))
      (· - (maxTerm (WTree.node (α + 1) none T.1.children.dropLast) + 1))
      hfund α
      (memW_child_of_mem_children T.2.1 (List.getLast_mem hne))
      (fun m hm => by
        have hlt := lt_maxTerm_of_memW_last T.2.1 hpsne hT' hm
        omega)
  apply Subtype.ext
  rw [joinLast_fst, splitLast_fst, splitLast_snd hfund hn _ hne, WTree.children_node,
    hcomp, List.dropLast_append_getLast hne]
  exact (memW_succ_eq T.2.1).symm

/-- `splitLast` undoes `joinLast`. -/
theorem joinLast_splitLast (hfund : IsFundSeq fund) {α : Ordinal.{u}} {n : ℕ}
    (hn : 1 ≤ n) (p : V fund α n × {T : WTree.{u} // MemW fund α T}) :
    splitLast hfund hn (joinLast hfund hn p) = p := by
  obtain ⟨P, R⟩ := p
  have hch : (joinLast hfund hn (P, R)).1.children =
      P.1.children ++ [relabelTerminals (· + (maxTerm P.1 + 1)) R.1] := by
    rw [joinLast_fst]
    rfl
  have hne : (joinLast hfund hn (P, R)).1.children ≠ [] := by
    rw [hch]
    exact List.ne_nil_of_mem (List.mem_append_right _ (List.mem_singleton_self _))
  have hfst : (splitLast hfund hn (joinLast hfund hn (P, R))).1 = P := by
    apply Subtype.ext
    rw [splitLast_fst, hch, List.dropLast_concat]
    exact (memW_succ_eq P.2.1).symm
  have hsnd : (splitLast hfund hn (joinLast hfund hn (P, R))).2 = R := by
    apply Subtype.ext
    rw [splitLast_snd hfund hn _ hne]
    have hget : (joinLast hfund hn (P, R)).1.children.getLast hne =
        relabelTerminals (· + (maxTerm P.1 + 1)) R.1 := by
      show (P.1.children ++ [relabelTerminals (· + (maxTerm P.1 + 1)) R.1]).getLast
          (List.ne_nil_of_mem (List.mem_append_right _ (List.mem_singleton_self _))) =
        relabelTerminals (· + (maxTerm P.1 + 1)) R.1
      exact List.getLast_concat
    rw [hget]
    have hM' : maxTerm
        (WTree.node (α + 1) none (joinLast hfund hn (P, R)).1.children.dropLast) =
        maxTerm P.1 := by
      have hdrop : (joinLast hfund hn (P, R)).1.children.dropLast = P.1.children := by
        rw [hch, List.dropLast_concat]
      rw [hdrop]
      congr 1
      exact (memW_succ_eq P.2.1).symm
    rw [hM']
    exact relabelTerminals_comp_of (· - (maxTerm P.1 + 1)) (· + (maxTerm P.1 + 1))
      hfund α R.2 (fun m _ => Nat.add_sub_cancel m (maxTerm P.1 + 1))
  exact Prod.ext hfst hsnd

/-- `WLT` on `V_{n+1}` trees, read off from their `splitLast` images:
compare the prefixes lexicographically, and on a tie compare the
relabelled last successors. -/
theorem wlt_iff_splitLast (hfund : IsFundSeq fund) {α : Ordinal.{u}} {n : ℕ}
    (hn : 1 ≤ n) {T R : V fund α (n + 1)} :
    WLT T.1 R.1 ↔ Prod.Lex (fun x y : V fund α n => WLT x.1 y.1)
      (fun x y : {T : WTree.{u} // MemW fund α T} => WLT x.1 y.1)
      (splitLast hfund hn T) (splitLast hfund hn R) := by
  have hneT : T.1.children ≠ [] := by
    intro h
    have hcslen : T.1.children.length = n + 1 := T.2.2
    rw [h, List.length_nil] at hcslen
    omega
  have hneR : R.1.children ≠ [] := by
    intro h
    have hcslen : R.1.children.length = n + 1 := R.2.2
    rw [h, List.length_nil] at hcslen
    omega
  have hpslenT : T.1.children.dropLast.length = n := by
    rw [List.length_dropLast, T.2.2]
    omega
  have hpslenR : R.1.children.dropLast.length = n := by
    rw [List.length_dropLast, R.2.2]
    omega
  have hpsneT : T.1.children.dropLast ≠ [] := by
    intro h
    rw [h, List.length_nil] at hpslenT
    omega
  have hpsneR : R.1.children.dropLast ≠ [] := by
    intro h
    rw [h, List.length_nil] at hpslenR
    omega
  have hTT : T.1 = WTree.node (α + 1) none
      (T.1.children.dropLast ++ [T.1.children.getLast hneT]) := by
    have h1 := memW_succ_eq T.2.1
    have hcs' : T.1.children =
        T.1.children.dropLast ++ [T.1.children.getLast hneT] :=
      (List.dropLast_append_getLast hneT).symm
    rw [hcs'] at h1
    exact h1
  have hRR : R.1 = WTree.node (α + 1) none
      (R.1.children.dropLast ++ [R.1.children.getLast hneR]) := by
    have h1 := memW_succ_eq R.2.1
    have hcs' : R.1.children =
        R.1.children.dropLast ++ [R.1.children.getLast hneR] :=
      (List.dropLast_append_getLast hneR).symm
    rw [hcs'] at h1
    exact h1
  have key : WLT T.1 R.1 ↔ ListLex WLT T.1.children.dropLast R.1.children.dropLast ∨
      (T.1.children.dropLast = R.1.children.dropLast ∧
        WLT (T.1.children.getLast hneT) (R.1.children.getLast hneR)) := by
    conv_lhs => rw [hTT, hRR, wlt_succ_iff]
    have hlen : (T.1.children.dropLast ++ [T.1.children.getLast hneT]).length =
        (R.1.children.dropLast ++ [R.1.children.getLast hneR]).length := by
      rw [List.length_append, List.length_singleton, List.length_append,
        List.length_singleton, hpslenT, hpslenR]
    rw [hlen]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact absurd h (lt_irrefl _)
      · exact (listLex_append_singleton wlt_irrefl_all
          (hpslenT.trans hpslenR.symm)).mp h
    · intro h
      exact Or.inr ⟨rfl, (listLex_append_singleton wlt_irrefl_all
        (hpslenT.trans hpslenR.symm)).mpr h⟩
  have key2 : Prod.Lex (fun x y : V fund α n => WLT x.1 y.1)
      (fun x y : {T : WTree.{u} // MemW fund α T} => WLT x.1 y.1)
      (splitLast hfund hn T) (splitLast hfund hn R) ↔
      ListLex WLT T.1.children.dropLast R.1.children.dropLast ∨
      (T.1.children.dropLast = R.1.children.dropLast ∧
        WLT (T.1.children.getLast hneT) (R.1.children.getLast hneR)) := by
    simp only [Prod.lex_iff]
    rw [splitLast_fst, splitLast_fst]
    have hwltPQ : WLT (WTree.node (α + 1) none T.1.children.dropLast)
        (WTree.node (α + 1) none R.1.children.dropLast) ↔
        ListLex WLT T.1.children.dropLast R.1.children.dropLast := by
      rw [wlt_succ_iff]
      constructor
      · rintro (h | ⟨-, h⟩)
        · exfalso
          omega
        · exact h
      · intro h
        exact Or.inr ⟨by rw [hpslenT, hpslenR], h⟩
    rw [hwltPQ]
    have hPeq : (splitLast hfund hn T).1 = (splitLast hfund hn R).1 ↔
        T.1.children.dropLast = R.1.children.dropLast := by
      constructor
      · intro h
        have h2 := congrArg (fun x : V fund α n => x.1.children) h
        rw [splitLast_fst, splitLast_fst] at h2
        simpa using h2
      · intro h
        apply Subtype.ext
        rw [splitLast_fst, splitLast_fst, h]
    rw [hPeq]
    have hrel : (T.1.children.dropLast = R.1.children.dropLast ∧
        WLT (splitLast hfund hn T).2.1 (splitLast hfund hn R).2.1) ↔
        (T.1.children.dropLast = R.1.children.dropLast ∧
        WLT (T.1.children.getLast hneT) (R.1.children.getLast hneR)) := by
      have hM : ∀ {hps : T.1.children.dropLast = R.1.children.dropLast},
          maxTerm (WTree.node (α + 1) none T.1.children.dropLast) =
            maxTerm (WTree.node (α + 1) none R.1.children.dropLast) :=
        fun {hps} => by rw [hps]
      have hwlt : ∀ {hps : T.1.children.dropLast = R.1.children.dropLast},
          (WLT (relabelTerminals
            (· - (maxTerm (WTree.node (α + 1) none R.1.children.dropLast) + 1))
            (T.1.children.getLast hneT))
          (relabelTerminals
            (· - (maxTerm (WTree.node (α + 1) none R.1.children.dropLast) + 1))
            (R.1.children.getLast hneR)) ↔
          WLT (T.1.children.getLast hneT) (R.1.children.getLast hneR)) := by
        intro hps
        apply relabelTerminals_wlt_of
          (· - (maxTerm (WTree.node (α + 1) none R.1.children.dropLast) + 1))
          (fun {a b}
            (ha : maxTerm (WTree.node (α + 1) none R.1.children.dropLast) < a)
            (hb : maxTerm (WTree.node (α + 1) none R.1.children.dropLast) < b) => by
            omega)
          hfund α
          (memW_child_of_mem_children T.2.1 (List.getLast_mem hneT))
          (memW_child_of_mem_children R.2.1 (List.getLast_mem hneR))
        · intro m hm
          show maxTerm (WTree.node (α + 1) none R.1.children.dropLast) < m
          rw [← hM (hps := hps)]
          exact lt_maxTerm_of_memW_last T.2.1 hpsneT hTT hm
        · intro m hm
          exact lt_maxTerm_of_memW_last R.2.1 hpsneR hRR hm
      constructor
      · rintro ⟨hps, hw⟩
        refine ⟨hps, ?_⟩
        rw [splitLast_snd hfund hn _ hneT, splitLast_snd hfund hn _ hneR,
          hM (hps := hps)] at hw
        exact (hwlt (hps := hps)).mp hw
      · rintro ⟨hps, hw⟩
        refine ⟨hps, ?_⟩
        rw [splitLast_snd hfund hn _ hneT, splitLast_snd hfund hn _ hneR,
          hM (hps := hps)]
        exact (hwlt (hps := hps)).mpr hw
    rw [hrel]
  exact key.trans key2.symm

/-- The order isomorphism `V_{n+1} ≃o V_n × W_α` (Schipperus, Lemma
`lemm-ordertype`, first part): split off the last successor. -/
noncomputable def vSuccOrderIso (hfund : IsFundSeq fund) {α : Ordinal.{u}} {n : ℕ}
    (hn : 1 ≤ n) :
    @OrderIso (V fund α (n + 1)) (V fund α n × {T : WTree.{u} // MemW fund α T})
      (vLinearOrder hfund α (n + 1)).toLE (prodLexLinearOrder hfund α n).toLE :=
  { toFun := splitLast hfund hn
    invFun := joinLast hfund hn
    left_inv := splitLast_joinLast hfund hn
    right_inv := joinLast_splitLast hfund hn
    map_rel_iff' := by
      intro T R
      show (Prod.Lex (fun x y : V fund α n => WLT x.1 y.1)
          (fun x y : {T : WTree.{u} // MemW fund α T} => WLT x.1 y.1)
          (splitLast hfund hn T) (splitLast hfund hn R) ∨
          splitLast hfund hn T = splitLast hfund hn R) ↔
        (WLT T.1 R.1 ∨ T.1 = R.1)
      constructor
      · rintro (h | h)
        · exact Or.inl ((wlt_iff_splitLast hfund hn).mpr h)
        · exact Or.inr (by
            have hTR : T = R := by
              have h1 := splitLast_joinLast hfund hn T
              have h2 := splitLast_joinLast hfund hn R
              rw [h] at h1
              exact h1.symm.trans h2
            exact congrArg Subtype.val hTR)
      · rintro (h | h)
        · exact Or.inl ((wlt_iff_splitLast hfund hn).mp h)
        · exact Or.inr (congrArg (splitLast hfund hn) (Subtype.ext h)) }

/-- `V_1 ≃ W_α`: a tree with one successor at the root is its single
child. Hence `ot(V_1) = ot(W_α)`. -/
theorem otV_one (hfund : IsFundSeq fund) {α : Ordinal.{u}} :
    otV hfund α 1 = otW hfund α := by
  haveI := vIsWellOrder hfund α 1
  haveI := wlt_isWellOrder hfund α
  have hlast : ∀ T : V fund α 1, T.1.children ≠ [] := by
    intro T h
    have hcslen : T.1.children.length = 1 := T.2.2
    rw [h, List.length_nil] at hcslen
    exact absurd hcslen (by decide)
  have hnode : ∀ T : V fund α 1,
      T.1 = WTree.node (α + 1) none [T.1.children.getLast (hlast T)] := by
    intro T
    have h1 := memW_succ_eq T.2.1
    have hcs : T.1.children = [T.1.children.getLast (hlast T)] := by
      have hdl : T.1.children.dropLast = [] := by
        have hlen : T.1.children.dropLast.length = 0 := by
          rw [List.length_dropLast, T.2.2]
        exact List.eq_nil_of_length_eq_zero hlen
      have h2 := List.dropLast_append_getLast (hlast T)
      rw [hdl, List.nil_append] at h2
      exact h2.symm
    rw [hcs] at h1
    exact h1
  have hterm : ∀ c : {T : WTree.{u} // MemW fund α T},
      (WTree.node (α + 1) none [c.1]).terminals = c.1.terminals := by
    intro c
    rw [terminals_node]
    simp
  have hrel : (fun a b : V fund α 1 => WLT a.1 b.1) ≃r
      (fun a b : {T : WTree.{u} // MemW fund α T} => WLT a.1 b.1) :=
    { toEquiv :=
        { toFun := fun T => ⟨T.1.children.getLast (hlast T),
            memW_child_of_mem_children T.2.1 (List.getLast_mem _)⟩
          invFun := fun c => ⟨WTree.node (α + 1) none [c.1],
            ⟨IsWTree.succ (by simp) (fun d hd => by
              simp only [List.mem_singleton] at hd
              subst hd
              exact c.2.1), by rw [hterm c]; exact c.2.2⟩, rfl⟩
          left_inv := by
            intro c
            apply Subtype.ext
            exact (hnode c).symm
          right_inv := by
            intro c
            apply Subtype.ext
            simp }
      map_rel_iff' := by
        intro T R
        show WLT (T.1.children.getLast (hlast T)) (R.1.children.getLast (hlast R)) ↔
          WLT T.1 R.1
        conv_rhs => rw [hnode T, hnode R, wlt_succ_iff]
        constructor
        · intro h
          exact Or.inr ⟨rfl, (listLex_singleton (fun a => wlt_irrefl_all a)).mpr h⟩
        · rintro (h | ⟨-, h⟩)
          · simp at h
          · exact (listLex_singleton (fun a => wlt_irrefl_all a)).mp h }
  exact RelIso.ordinalType_congr hrel

/-- `ot(V_{n+1}) = ot(W_α) * ot(V_n)`, from the order isomorphism
`V_{n+1} ≃o V_n × W_α`. -/
theorem otV_succ (hfund : IsFundSeq fund) {α : Ordinal.{u}} {n : ℕ} (hn : 1 ≤ n) :
    otV hfund α (n + 1) = otW hfund α * otV hfund α n := by
  haveI := vIsWellOrder hfund α (n + 1)
  haveI := vIsWellOrder hfund α n
  haveI := wlt_isWellOrder hfund α
  have hrel : (fun a b : V fund α (n + 1) => WLT a.1 b.1) ≃r
      (Prod.Lex (fun x y : V fund α n => WLT x.1 y.1)
        (fun x y : {T : WTree.{u} // MemW fund α T} => WLT x.1 y.1)) :=
    ⟨(vSuccOrderIso hfund hn).toEquiv, fun {a b} => (wlt_iff_splitLast hfund hn).symm⟩
  have h1 := RelIso.ordinalType_congr hrel
  rw [Ordinal.type_prod_lex] at h1
  exact h1

/-- `ot(V_n) = (ot(W_α))^n` for `n ≥ 1`. -/
theorem otV_pow (hfund : IsFundSeq fund) {α : Ordinal.{u}} {n : ℕ} (hn : 1 ≤ n) :
    otV hfund α n = (otW hfund α) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => rw [otV_one hfund, pow_one]
  | succ n hn ih =>
    rw [otV_succ hfund hn, ih, ← pow_succ']

/-- Every `W_α` contains two trees in `WLT` order: the order type is
at least 2. Proved by limit induction, lifting a pair from a lower
level through a one-child node. -/
theorem exists_wlt_pair (hfund : IsFundSeq fund) (α : Ordinal.{u}) :
    ∃ T R : {T : WTree.{u} // MemW fund α T}, WLT T.1 R.1 := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    refine ⟨⟨WTree.node 0 (some 0) [],
      ⟨IsWTree.leaf, by simp⟩⟩,
      ⟨WTree.node 0 (some 1) [],
      ⟨IsWTree.leaf, by simp⟩⟩, WLT.leaf Nat.zero_lt_one⟩
  | add_one δ ih =>
    obtain ⟨T, R, hTR⟩ := ih
    have mk : ∀ c : {T : WTree.{u} // MemW fund δ T},
        MemW fund (δ + 1) (WTree.node (δ + 1) none [c.1]) := by
      intro c
      refine ⟨IsWTree.succ (by simp) (fun d hd => by
        simp only [List.mem_singleton] at hd
        subst hd
        exact c.2.1), ?_⟩
      have hterm : (WTree.node (δ + 1) none [c.1]).terminals = c.1.terminals := by
        rw [terminals_node]
        simp
      rw [hterm]
      exact c.2.2
    refine ⟨⟨WTree.node (δ + 1) none [T.1], mk T⟩,
      ⟨WTree.node (δ + 1) none [R.1], mk R⟩, ?_⟩
    rw [wlt_succ_iff]
    exact Or.inr ⟨rfl, (listLex_singleton (fun a => wlt_irrefl_all a)).mpr hTR⟩
  | limit γ hγ ih =>
    obtain ⟨T, R, hTR⟩ := ih (fund γ 0) (hfund γ hγ 0)
    have mk : ∀ c : {T : WTree.{u} // MemW fund (fund γ 0) T},
        MemW fund γ (WTree.node γ none [c.1]) := by
      intro c
      refine ⟨IsWTree.lim hγ c.2.1, ?_⟩
      have hterm : (WTree.node γ none [c.1]).terminals = c.1.terminals := by
        rw [terminals_node]
        simp
      rw [hterm]
      exact c.2.2
    refine ⟨⟨WTree.node γ none [T.1], mk T⟩,
      ⟨WTree.node γ none [R.1], mk R⟩, ?_⟩
    rw [wlt_lim_iff hγ]
    exact Or.inr ⟨by rw [isWTree_root_label T.2.1, isWTree_root_label R.2.1], hTR⟩

/-- `ot(W_α) > 1`: the base of the geometric series is at least 2. -/
theorem one_lt_otW (hfund : IsFundSeq fund) (α : Ordinal.{u}) :
    1 < otW hfund α := by
  obtain ⟨T, R, hTR⟩ := exists_wlt_pair hfund α
  haveI := wlt_isWellOrder hfund α
  have h1 : Ordinal.typein (fun a b : {T : WTree.{u} // MemW fund α T} => WLT a.1 b.1)
        T <
      Ordinal.typein (fun a b : {T : WTree.{u} // MemW fund α T} => WLT a.1 b.1) R :=
    (Ordinal.typein_lt_typein _).mpr hTR
  have h2 : Ordinal.typein (fun a b : {T : WTree.{u} // MemW fund α T} => WLT a.1 b.1)
        R <
      otW hfund α :=
    Ordinal.typein_lt_type _ R
  have h3 : 1 ≤ Ordinal.typein
      (fun a b : {T : WTree.{u} // MemW fund α T} => WLT a.1 b.1) R := by
    have h := Order.add_one_le_of_lt h1
    calc (1 : Ordinal.{u+1}) = 0 + 1 := by simp
    _ ≤ Ordinal.typein (fun a b : {T : WTree.{u} // MemW fund α T} => WLT a.1 b.1)
          T + 1 :=
        add_le_add zero_le (le_refl 1)
    _ ≤ Ordinal.typein (fun a b : {T : WTree.{u} // MemW fund α T} => WLT a.1 b.1)
          R := h
  exact lt_of_le_of_lt h3 h2

end V

section WSuccType

/-- `W_{α+1}` trees with at most `n` successors at the root: the
finite initial segments of `W_{α+1}` by successor count. -/
def Wle (fund : Ordinal.{u} → ℕ → Ordinal.{u}) (α : Ordinal.{u}) (n : ℕ) :
    Type (u + 1) :=
  {T : WTree.{u} // MemW fund (α + 1) T ∧ T.children.length ≤ n}

/-- `WLT` is a well-order on `Wle fund α n`: transport along the
inclusion into `W_{α+1}`, as in `vIsWellOrder`. -/
theorem wleIsWellOrder (hfund : IsFundSeq fund) (α : Ordinal.{u}) (n : ℕ) :
    IsWellOrder (Wle fund α n) (fun a b => WLT a.1 b.1) := by
  haveI := wlt_isWellOrder hfund (α + 1)
  exact Function.Injective.isWellOrder
    (fun a b : {T : WTree.{u} // MemW fund (α + 1) T} => WLT a.1 b.1)
    (f := fun a : Wle fund α n =>
      (⟨a.1, a.2.1⟩ : {T : WTree.{u} // MemW fund (α + 1) T}))
    (fun a b hab => by
      have h : a.1 = b.1 :=
        congrArg (fun x : {T : WTree.{u} // MemW fund (α + 1) T} => (x : WTree.{u})) hab
      exact Subtype.ext h)

/-- The order type of the `W_{α+1}` trees with at most `n`
successors. -/
noncomputable def otWle (hfund : IsFundSeq fund) (α : Ordinal.{u}) (n : ℕ) :
    Ordinal.{u+1} :=
  @Ordinal.type (Wle fund α n) (fun a b => WLT a.1 b.1) (wleIsWellOrder hfund α n)

/-- `V_0` is empty: a `W_{α+1}` tree has a nonempty successor list. -/
theorem otV_zero (hfund : IsFundSeq fund) {α : Ordinal.{u}} :
    otV hfund α 0 = 0 := by
  haveI := vIsWellOrder hfund α 0
  haveI : IsEmpty (V fund α 0) :=
    ⟨fun ⟨T, hT, hlen⟩ => by
      obtain ⟨cs, hne, hnode, -⟩ := memW_succ hT
      have h : T.children = cs := congrArg WTree.children hnode
      rw [h] at hlen
      exact hne (List.eq_nil_of_length_eq_zero hlen)⟩
  exact Ordinal.type_eq_zero_of_empty _

/-- `Wle fund α 0` is empty, for the same reason. -/
theorem otWle_zero (hfund : IsFundSeq fund) {α : Ordinal.{u}} :
    otWle hfund α 0 = 0 := by
  haveI := wleIsWellOrder hfund α 0
  haveI : IsEmpty (Wle fund α 0) :=
    ⟨fun ⟨T, hT, hle⟩ => by
      obtain ⟨cs, hne, hnode, -⟩ := memW_succ hT
      have h : T.children = cs := congrArg WTree.children hnode
      rw [h] at hle
      exact hne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle))⟩
  exact Ordinal.type_eq_zero_of_empty _

/-- Two `W_{α+1}` trees, compared through their successor lists
(`wlt_succ_iff` with the trees in place of the nodes). -/
theorem wlt_succ_iff' {α : Ordinal.{u}} {T R : WTree.{u}}
    (hT : MemW fund (α + 1) T) (hR : MemW fund (α + 1) R) :
    WLT T R ↔ T.children.length < R.children.length ∨
      (T.children.length = R.children.length ∧ ListLex WLT T.children R.children) := by
  obtain ⟨cs, -, hTc, -⟩ := memW_succ hT
  obtain ⟨ds, -, hRd, -⟩ := memW_succ hR
  have hTc' : T.children = cs := congrArg WTree.children hTc
  have hRd' : R.children = ds := congrArg WTree.children hRd
  conv_lhs => rw [hTc, hRd]
  rw [wlt_succ_iff, hTc', hRd']

/-- Fewer successors means smaller in `WLT`. -/
theorem wlt_of_length_lt {α : Ordinal.{u}} {T R : WTree.{u}}
    (hT : MemW fund (α + 1) T) (hR : MemW fund (α + 1) R)
    (h : T.children.length < R.children.length) : WLT T R :=
  (wlt_succ_iff' hT hR).mpr (Or.inl h)

/-- More successors means not smaller in `WLT`. -/
theorem not_wlt_of_length_lt {α : Ordinal.{u}} {T R : WTree.{u}}
    (hT : MemW fund (α + 1) T) (hR : MemW fund (α + 1) R)
    (h : R.children.length < T.children.length) : ¬ WLT T R := by
  rw [wlt_succ_iff' hT hR]
  rintro (h' | ⟨h', -⟩) <;> omega

/-- With equally many successors, `WLT` is the lexicographic
comparison of the successor lists. -/
theorem wlt_iff_of_length_eq {α : Ordinal.{u}} {T R : WTree.{u}}
    (hT : MemW fund (α + 1) T) (hR : MemW fund (α + 1) R)
    (h : T.children.length = R.children.length) :
    WLT T R ↔ ListLex WLT T.children R.children := by
  rw [wlt_succ_iff' hT hR]
  constructor
  · rintro (h' | ⟨-, h'⟩)
    · omega
    · exact h'
  · intro h'
    exact Or.inr ⟨h, h'⟩

/-- Inversion of `Sum.Lex` on two left injections. -/
theorem sumLex_inl_iff {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    {a b : α} : Sum.Lex r s (Sum.inl a) (Sum.inl b) ↔ r a b := by
  constructor
  · intro h
    cases h with
    | inl h => exact h
  · intro h
    exact Sum.Lex.inl h

/-- Inversion of `Sum.Lex` on two right injections. -/
theorem sumLex_inr_iff {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    {a b : β} : Sum.Lex r s (Sum.inr a) (Sum.inr b) ↔ s a b := by
  constructor
  · intro h
    cases h with
    | inr h => exact h
  · intro h
    exact Sum.Lex.inr h

/-- Adding the trees with exactly `n + 1` successors: the order type
grows by `ot(V_{n+1})`. -/
theorem otWle_succ (hfund : IsFundSeq fund) {α : Ordinal.{u}} {n : ℕ} :
    otWle hfund α (n + 1) = otWle hfund α n + otV hfund α (n + 1) := by
  haveI := wleIsWellOrder hfund α (n + 1)
  haveI := wleIsWellOrder hfund α n
  haveI := vIsWellOrder hfund α (n + 1)
  classical
  have hrel : (fun a b : Wle fund α (n + 1) => WLT a.1 b.1) ≃r
      Sum.Lex (fun a b : Wle fund α n => WLT a.1 b.1)
        (fun a b : V fund α (n + 1) => WLT a.1 b.1) :=
    { toEquiv :=
        { toFun := fun T =>
            if h : T.1.children.length ≤ n then Sum.inl ⟨T.1, T.2.1, h⟩
            else Sum.inr ⟨T.1, T.2.1, by
              have hle := T.2.2
              omega⟩
          invFun := fun s => s.rec
            (fun a => ⟨a.1, a.2.1, le_trans a.2.2 (Nat.le_succ n)⟩)
            (fun b => ⟨b.1, b.2.1, b.2.2.le⟩)
          left_inv := by
            intro T
            by_cases h : T.1.children.length ≤ n
            · apply Subtype.ext
              simp only [dif_pos h]
            · apply Subtype.ext
              simp only [dif_neg h]
          right_inv := by
            intro s
            cases s with
            | inl a =>
              obtain ⟨t, ht1, ht2⟩ := a
              simp only [dif_pos ht2]
            | inr b =>
              obtain ⟨t, ht1, ht2⟩ := b
              simp only [dif_neg (show ¬ t.children.length ≤ n by omega)] }
      map_rel_iff' := by
        intro T R
        have hTle := T.2.2
        have hRle := R.2.2
        by_cases hT : T.1.children.length ≤ n <;> by_cases hR : R.1.children.length ≤ n
        · simp only [Equiv.coe_fn_mk, dif_pos hT, dif_pos hR]
          exact sumLex_inl_iff
        · simp only [Equiv.coe_fn_mk, dif_pos hT, dif_neg hR]
          constructor
          · intro _
            exact wlt_of_length_lt T.2.1 R.2.1 (by omega)
          · intro _
            exact Sum.Lex.sep _ _
        · simp only [Equiv.coe_fn_mk, dif_neg hT, dif_pos hR]
          constructor
          · intro h
            cases h
          · intro h
            exact absurd h (not_wlt_of_length_lt T.2.1 R.2.1 (by omega))
        · simp only [Equiv.coe_fn_mk, dif_neg hT, dif_neg hR]
          exact sumLex_inr_iff }
  calc otWle hfund α (n + 1)
      = Ordinal.type (fun a b : Wle fund α (n + 1) => WLT a.1 b.1) := rfl
    _ = Ordinal.type (Sum.Lex (fun a b : Wle fund α n => WLT a.1 b.1)
          (fun a b : V fund α (n + 1) => WLT a.1 b.1)) :=
        RelIso.ordinalType_congr hrel
    _ = otWle hfund α n + otV hfund α (n + 1) := Ordinal.type_sum_lex _ _

/-- The trees with exactly `n + 1` successors sit inside the trees
with at most `n + 1` successors. -/
theorem otV_le_otWle (hfund : IsFundSeq fund) {α : Ordinal.{u}} (n : ℕ) :
    otV hfund α (n + 1) ≤ otWle hfund α (n + 1) := by
  rw [otWle_succ hfund]
  exact le_add_of_nonneg_left zero_le

/-- Each finite initial segment is at most the next power of `β`:
`ot(Wle n) ≤ β^(n+1)`. (Ordinal addition is not commutative, so the
finite partial sums are handled by induction on `n`, not `Finset.sum`;
and it is not right-strict-monotone, so this is the non-strict form —
`β^(n+1) < β^ω` supplies the strictness at the end.) -/
theorem otWle_le_pow_succ (hfund : IsFundSeq fund) {α : Ordinal.{u}} (n : ℕ) :
    otWle hfund α n ≤ (otW hfund α) ^ (n + 1) := by
  have hβ : 1 < otW hfund α := one_lt_otW hfund α
  induction n with
  | zero =>
    show otWle hfund α 0 ≤ (otW hfund α) ^ 1
    rw [otWle_zero hfund, pow_one]
    exact zero_le
  | succ n ih =>
    rw [otWle_succ hfund, otV_pow hfund (Nat.le_add_left 1 n)]
    have h2 : (2 : Ordinal.{u+1}) ≤ otW hfund α := by
      rw [← one_add_one_eq_two]
      exact Order.add_one_le_of_lt hβ
    calc otWle hfund α n + (otW hfund α) ^ (n + 1)
        ≤ (otW hfund α) ^ (n + 1) + (otW hfund α) ^ (n + 1) :=
          add_le_add ih le_rfl
      _ = (otW hfund α) ^ (n + 1) * 2 := (Ordinal.mul_two _).symm
      _ ≤ (otW hfund α) ^ (n + 1) * otW hfund α := mul_le_mul_right h2 _
      _ = (otW hfund α) ^ (n + 1 + 1) := (pow_succ _ _).symm

/-- The initial segment below a `W_{α+1}` tree with `n` successors
sits inside the trees with at most `n` successors. -/
theorem typein_le_otWle (hfund : IsFundSeq fund) {α : Ordinal.{u}}
    (T : {T : WTree.{u} // MemW fund (α + 1) T}) :
    @Ordinal.typein _ (fun a b : {T : WTree.{u} // MemW fund (α + 1) T} => WLT a.1 b.1)
        (wlt_isWellOrder hfund (α + 1)) T
      ≤ otWle hfund α T.1.children.length := by
  haveI := wlt_isWellOrder hfund (α + 1)
  haveI := wleIsWellOrder hfund α T.1.children.length
  have hle : ∀ R : {T : WTree.{u} // MemW fund (α + 1) T},
      WLT R.1 T.1 → R.1.children.length ≤ T.1.children.length := by
    intro R hR
    rcases (wlt_succ_iff' R.2 T.2).mp hR with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  have hemb : (Subrel (fun a b : {T : WTree.{u} // MemW fund (α + 1) T} => WLT a.1 b.1)
        (fun x => WLT x.1 T.1)) ↪r
      (fun a b : Wle fund α T.1.children.length => WLT a.1 b.1) :=
    { toFun := fun R => ⟨R.1.1, R.1.2, hle R.1 R.2⟩
      inj' := by
        intro R S h
        dsimp only at h
        have h' : (⟨R.1.1, R.1.2, hle R.1 R.2⟩ : Wle fund α T.1.children.length)
            = ⟨S.1.1, S.1.2, hle S.1 S.2⟩ := h
        rw [Subtype.mk.injEq] at h'
        exact Subtype.ext (Subtype.ext h')
      map_rel_iff' := by
        intro R S
        exact Iff.rfl }
  rw [← Ordinal.type_subrel]
  exact RelEmbedding.ordinal_type_le hemb

/-- Each finite initial segment sits inside `W_{α+1}`. -/
theorem otWle_le_otW (hfund : IsFundSeq fund) {α : Ordinal.{u}} (n : ℕ) :
    otWle hfund α n ≤ otW hfund (α + 1) := by
  haveI := wlt_isWellOrder hfund (α + 1)
  haveI := wleIsWellOrder hfund α n
  have hemb : (fun a b : Wle fund α n => WLT a.1 b.1) ↪r
      (fun a b : {T : WTree.{u} // MemW fund (α + 1) T} => WLT a.1 b.1) :=
    { toFun := fun T => ⟨T.1, T.2.1⟩
      inj' := by
        intro T R h
        dsimp only at h
        have h' : (⟨T.1, T.2.1⟩ : {T : WTree.{u} // MemW fund (α + 1) T})
            = ⟨R.1, R.2.1⟩ := h
        rw [Subtype.mk.injEq] at h'
        exact Subtype.ext h'
      map_rel_iff' := by
        intro T R
        exact Iff.rfl }
  exact RelEmbedding.ordinal_type_le hemb

/-- `otWle` is strictly increasing: each step adds a nonempty `V`. -/
theorem otWle_lt_succ (hfund : IsFundSeq fund) {α : Ordinal.{u}} (n : ℕ) :
    otWle hfund α n < otWle hfund α (n + 1) := by
  rw [otWle_succ hfund]
  have hpos : 0 < otV hfund α (n + 1) := by
    rw [otV_pow hfund (Nat.le_add_left 1 n), ← Ordinal.opow_natCast]
    exact Ordinal.opow_pos _ (zero_lt_one.trans (one_lt_otW hfund α))
  exact lt_add_of_pos_right _ hpos

/-- `ot(W_{α+1})` is the supremum of the finite initial segments. -/
theorem otW_eq_iSup_otWle (hfund : IsFundSeq fund) {α : Ordinal.{u}} :
    otW hfund (α + 1) = ⨆ n : ℕ, otWle hfund α n := by
  apply le_antisymm
  · apply le_of_forall_lt
    intro c hc
    haveI := wlt_isWellOrder hfund (α + 1)
    obtain ⟨T, hT⟩ := Ordinal.typein_surj
      (fun a b : {T : WTree.{u} // MemW fund (α + 1) T} => WLT a.1 b.1)
      (show c < Ordinal.type (fun a b : {T : WTree.{u} // MemW fund (α + 1) T} => WLT a.1 b.1)
        from hc)
    rw [← hT]
    exact lt_of_le_of_lt (typein_le_otWle hfund T)
      (lt_of_lt_of_le (otWle_lt_succ hfund (α := α) T.1.children.length)
        (Ordinal.le_iSup (fun n => otWle hfund α n) _))
  · apply Ordinal.iSup_le
    intro n
    exact otWle_le_otW hfund n

/-- The supremum of the finite initial segments is `β^ω`. -/
theorem iSup_otWle_eq_opow (hfund : IsFundSeq fund) {α : Ordinal.{u}} :
    ⨆ n : ℕ, otWle hfund α n = (otW hfund α) ^ ω := by
  have hβ : 1 < otW hfund α := one_lt_otW hfund α
  have hβ0 : 0 < otW hfund α := zero_lt_one.trans hβ
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    exact ((otWle_le_pow_succ hfund n).trans_lt (by
      rw [← Ordinal.opow_natCast]
      exact (Ordinal.opow_lt_opow_iff_right hβ).mpr
        (Ordinal.lt_omega0.mpr ⟨n + 1, rfl⟩))).le
  · rw [Ordinal.opow_limit (ne_of_gt hβ0) Ordinal.isSuccLimit_omega0]
    apply Ordinal.iSup_le
    rintro ⟨b, hb⟩
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hb
    have h1 : (otW hfund α) ^ (m : Ordinal.{u+1}) ≤ otWle hfund α (m + 1) := by
      have hterm : (otW hfund α) ^ (m : Ordinal.{u+1}) ≤ otV hfund α (m + 1) := by
        rw [otV_pow hfund (Nat.le_add_left 1 m), ← Ordinal.opow_natCast]
        apply Ordinal.opow_le_opow_right hβ0
        push_cast
        exact le_self_add
      exact hterm.trans (otV_le_otWle hfund m)
    exact h1.trans (Ordinal.le_iSup (fun n => otWle hfund α n) _)

/-- The successor formula (Schipperus, Lemma `lemm-ordertype`):
`ot(W_{α+1}) = [ot(W_α)]^ω`. -/
theorem otW_succ (hfund : IsFundSeq fund) {α : Ordinal.{u}} :
    otW hfund (α + 1) = (otW hfund α) ^ ω := by
  rw [otW_eq_iSup_otWle hfund, iSup_otWle_eq_opow hfund]

end WSuccType

section WLimit

/-! ## The limit formula: decomposition by ladder rung

For a limit `γ`, a tree `T ∈ W_γ` is `node γ none [c]` with `c ∈ W_{fund γ k}`
for a unique rung `k`. This section is the first part of the limit formula:
the rung subtype `limV γ k` (the analogue of `V_n` for the successor case)
is order-isomorphic to `W_{fund γ k}`, so `ot(limV γ k) = ot(W_{fund γ k})`.

**Strengthened ladder hypothesis.** The bare `IsFundSeq` (every rung below
its limit) does *not* suffice for a limit formula: if `fund γ k = 0` for all
`k` (allowed by `IsFundSeq`), then `W_γ ≃ W_0`, so `ot(W_γ) = ω`, while
`⨆ k, ot(W_{fund γ k + 1}) = ot(W_1) = ω ^ ω`. The limit formula therefore
takes `StrictMono (fund γ)` as an extra hypothesis (Schipperus's ladders
are strictly increasing cofinal sequences); cofinality enters only at the
final assembly `ot(W_γ) = ω ^ (ω ^ γ)`. The rung decomposition below needs
no monotonicity. -/

/-- `limV γ k`: the trees in `W_γ` (γ limit) whose unique successor is
labelled `fund γ k` — the k-th rung of the ladder. -/
def limV (fund : Ordinal.{u} → ℕ → Ordinal.{u}) (γ : Ordinal.{u})
    (hγ : Order.IsSuccLimit γ) (k : ℕ) : Type (u + 1) :=
  {T : WTree.{u} // MemW fund γ T ∧
    ∃ c, T = WTree.node γ none [c] ∧ c.label = fund γ k}

/-- The unique successor of a `limV γ k` tree lies in `W_{fund γ k}`. -/
theorem limV_child {γ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ) {k : ℕ}
    (T : limV fund γ hγ k) :
    ∃ c : {T : WTree.{u} // MemW fund (fund γ k) T},
      T.1 = WTree.node γ none [c.1] ∧ c.1.label = fund γ k := by
  obtain ⟨c, hT, hlab⟩ := T.2.2
  have hc : c ∈ T.1.children := by
    rw [hT]
    simp
  have hmem := memW_child T.2.1 hc
  rw [hlab] at hmem
  exact ⟨⟨c, hmem⟩, hT, hlab⟩

/-- A one-child node over a `W_{fund γ k}` tree is in `W_γ`. -/
theorem memW_node_lim {γ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ) {k : ℕ}
    (c : {T : WTree.{u} // MemW fund (fund γ k) T}) :
    MemW fund γ (WTree.node γ none [c.1]) := by
  refine ⟨IsWTree.lim hγ c.2.1, ?_⟩
  have hterm : (WTree.node γ none [c.1]).terminals = c.1.terminals := by
    rw [terminals_node]
    simp
  rw [hterm]
  exact c.2.2

/-- The unique successor of a `limV γ k` tree, as a `W_{fund γ k}` tree. -/
noncomputable def limVChild {γ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ)
    {k : ℕ} (T : limV fund γ hγ k) :
    {T : WTree.{u} // MemW fund (fund γ k) T} :=
  (limV_child hγ T).choose

theorem limVChild_spec {γ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ) {k : ℕ}
    (T : limV fund γ hγ k) :
    T.1 = WTree.node γ none [(limVChild hγ T).1] ∧
      (limVChild hγ T).1.label = fund γ k :=
  (limV_child hγ T).choose_spec

/-- A `W_{fund γ k}` tree, viewed as a `limV γ k` tree. -/
noncomputable def limVMk {γ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ) {k : ℕ}
    (c : {T : WTree.{u} // MemW fund (fund γ k) T}) : limV fund γ hγ k :=
  ⟨WTree.node γ none [c.1], memW_node_lim hγ c, c.1, rfl,
    isWTree_root_label c.2.1⟩

/-- `WLT` is a well-order on `limV γ k`: transport along the inclusion
into `W_γ`, as in `vIsWellOrder`. -/
theorem limVIsWellOrder (hfund : IsFundSeq fund) {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) (k : ℕ) :
    IsWellOrder (limV fund γ hγ k) (fun a b => WLT a.1 b.1) := by
  haveI := wlt_isWellOrder hfund γ
  exact Function.Injective.isWellOrder
    (fun a b : {T : WTree.{u} // MemW fund γ T} => WLT a.1 b.1)
    (f := fun a : limV fund γ hγ k =>
      (⟨a.1, a.2.1⟩ : {T : WTree.{u} // MemW fund γ T}))
    (fun a b hab => by
      have h : a.1 = b.1 :=
        congrArg (fun x : {T : WTree.{u} // MemW fund γ T} => (x : WTree.{u})) hab
      exact Subtype.ext h)

/-- `ot(limV γ k)`: the order type of the k-th rung of `W_γ`. -/
noncomputable def otLimV (hfund : IsFundSeq fund) {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) (k : ℕ) : Ordinal.{u+1} :=
  @Ordinal.type (limV fund γ hγ k) (fun a b => WLT a.1 b.1)
    (limVIsWellOrder hfund hγ k)

/-- The rung subtype is order-isomorphic to `W_{fund γ k}`: send a tree
to its unique successor. -/
noncomputable def limV_relIso {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) (k : ℕ) :
    (fun a b : limV fund γ hγ k => WLT a.1 b.1) ≃r
      (fun a b : {T : WTree.{u} // MemW fund (fund γ k) T} => WLT a.1 b.1) :=
  { toEquiv :=
      { toFun := limVChild hγ
        invFun := limVMk hγ
        left_inv := by
          intro T
          apply Subtype.ext
          exact (limVChild_spec hγ T).1.symm
        right_inv := by
          intro c
          apply Subtype.ext
          have hnode : (limVMk hγ c).1 = WTree.node γ none [c.1] := rfl
          have hspec := (limVChild_spec hγ (limVMk hγ c)).1
          rw [hnode] at hspec
          have h2 := congrArg WTree.children hspec
          exact (List.cons.inj h2).1.symm }
    map_rel_iff' := by
      intro T R
      have hT := limVChild_spec hγ T
      have hR := limVChild_spec hγ R
      show WLT (limVChild hγ T).1 (limVChild hγ R).1 ↔ WLT T.1 R.1
      rw [hT.1, hR.1, wlt_lim_iff hγ]
      constructor
      · intro h
        exact Or.inr ⟨by rw [hT.2, hR.2], h⟩
      · rintro (h | ⟨-, h⟩)
        · rw [hT.2, hR.2] at h
          exact absurd h (lt_irrefl _)
        · exact h }

/-- `ot(limV γ k) = ot(W_{fund γ k})` (Schipperus, Lemma `lemm-ordertype`,
limit part, rung decomposition). -/
theorem otLimV_eq (hfund : IsFundSeq fund) {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) (k : ℕ) :
    otLimV hfund hγ k = otW hfund (fund γ k) := by
  haveI := limVIsWellOrder hfund hγ k
  haveI := wlt_isWellOrder hfund (fund γ k)
  exact RelIso.ordinalType_congr (limV_relIso hγ k)

/-- A tree whose successor has a smaller label is smaller in `WLT`. -/
theorem wlt_lim_of_label_lt {γ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ)
    {T R : WTree.{u}} {c d : WTree.{u}}
    (hT : T = WTree.node γ none [c]) (hR : R = WTree.node γ none [d])
    (h : c.label < d.label) : WLT T R := by
  rw [hT, hR, wlt_lim_iff hγ]
  exact Or.inl h

/-- A tree whose successor has a larger label is not smaller in `WLT`. -/
theorem not_wlt_lim_of_label_lt {γ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ)
    {T R : WTree.{u}} {c d : WTree.{u}}
    (hT : T = WTree.node γ none [c]) (hR : R = WTree.node γ none [d])
    (h : d.label < c.label) : ¬ WLT T R := by
  rw [hT, hR, wlt_lim_iff hγ]
  rintro (h' | ⟨heq, -⟩)
  · exact absurd (h'.trans h) (lt_irrefl _)
  · rw [heq] at h
    exact absurd h (lt_irrefl _)

/-- `WlimLe γ k`: the trees in `W_γ` (γ limit) whose ladder rung is at
most `k` — the finite initial segments of `W_γ` by rung. Under a
strictly monotone ladder these are genuine initial segments. -/
def WlimLe (fund : Ordinal.{u} → ℕ → Ordinal.{u}) (γ : Ordinal.{u})
    (hγ : Order.IsSuccLimit γ) (k : ℕ) : Type (u + 1) :=
  {T : WTree.{u} // MemW fund γ T ∧
    ∃ j ≤ k, ∃ c, T = WTree.node γ none [c] ∧ c.label = fund γ j}

/-- `WLT` is a well-order on `WlimLe γ k`: transport along the
inclusion into `W_γ`, as in `wleIsWellOrder`. -/
theorem wlimLeIsWellOrder (hfund : IsFundSeq fund) {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) (k : ℕ) :
    IsWellOrder (WlimLe fund γ hγ k) (fun a b => WLT a.1 b.1) := by
  haveI := wlt_isWellOrder hfund γ
  exact Function.Injective.isWellOrder
    (fun a b : {T : WTree.{u} // MemW fund γ T} => WLT a.1 b.1)
    (f := fun a : WlimLe fund γ hγ k =>
      (⟨a.1, a.2.1⟩ : {T : WTree.{u} // MemW fund γ T}))
    (fun a b hab => by
      have h : a.1 = b.1 :=
        congrArg (fun x : {T : WTree.{u} // MemW fund γ T} => (x : WTree.{u})) hab
      exact Subtype.ext h)

/-- The order type of the `W_γ` trees with rung at most `k`. -/
noncomputable def otWlimLe (hfund : IsFundSeq fund) {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) (k : ℕ) : Ordinal.{u+1} :=
  @Ordinal.type (WlimLe fund γ hγ k) (fun a b => WLT a.1 b.1)
    (wlimLeIsWellOrder hfund hγ k)

/-- Adding the trees of rung `k + 1`: the order type grows by
`ot(limV (k+1))`. (Needs the ladder strictly monotone, so that rung
`k + 1` lies above every rung `≤ k`.) -/
theorem otWlimLe_succ (hfund : IsFundSeq fund) {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) (hmono : StrictMono (fund γ)) (k : ℕ) :
    otWlimLe hfund hγ (k + 1) = otWlimLe hfund hγ k + otLimV hfund hγ (k + 1) := by
  haveI := wlimLeIsWellOrder hfund hγ (k + 1)
  haveI := wlimLeIsWellOrder hfund hγ k
  haveI := limVIsWellOrder hfund hγ (k + 1)
  classical
  have hrel : (fun a b : WlimLe fund γ hγ (k + 1) => WLT a.1 b.1) ≃r
      Sum.Lex (fun a b : WlimLe fund γ hγ k => WLT a.1 b.1)
        (fun a b : limV fund γ hγ (k + 1) => WLT a.1 b.1) :=
    { toEquiv :=
        { toFun := fun T =>
            if h : ∃ j ≤ k, ∃ c, T.1 = WTree.node γ none [c] ∧
                c.label = fund γ j then
              Sum.inl ⟨T.1, T.2.1, h⟩
            else
              Sum.inr ⟨T.1, T.2.1, by
                obtain ⟨j, hj, c, hT, hlab⟩ := T.2.2
                have hjk : j = k + 1 := by
                  by_contra hne
                  exact h ⟨j, by omega, c, hT, hlab⟩
                exact ⟨c, hT, by rw [hjk] at hlab; exact hlab⟩⟩
          invFun := fun s => s.rec (motive := fun _ => WlimLe fund γ hγ (k + 1))
            (fun a => ⟨a.1, a.2.1, by
              obtain ⟨j, hj, c, hT, hlab⟩ := a.2.2
              exact ⟨j, hj.trans (Nat.le_succ k), c, hT, hlab⟩⟩)
            (fun b => ⟨b.1, b.2.1, by
              obtain ⟨c, hT, hlab⟩ := b.2.2
              exact ⟨k + 1, Nat.le_refl _, c, hT, hlab⟩⟩)
          left_inv := by
            intro T
            by_cases h : ∃ j ≤ k, ∃ c, T.1 = WTree.node γ none [c] ∧
              c.label = fund γ j
            · apply Subtype.ext
              simp only [dif_pos h]
            · apply Subtype.ext
              simp only [dif_neg h]
          right_inv := by
            intro s
            cases s with
            | inl a =>
              obtain ⟨t, ht1, ht2⟩ := a
              simp only [dif_pos ht2]
            | inr b =>
              obtain ⟨t, ht1, ht2⟩ := b
              obtain ⟨c, htc, hclab⟩ := ht2
              simp only [dif_neg (show ¬ ∃ j ≤ k, ∃ d,
                  t = WTree.node γ none [d] ∧ d.label = fund γ j from
                fun ⟨j, hj, d, htd, hdlab⟩ => by
                  have hcd : c = d := by
                    have h2 : [c] = [d] := by
                      have hch := congrArg WTree.children (htc.symm.trans htd)
                      simpa using hch
                    exact (List.cons.inj h2).1
                  have hfeq : fund γ j = fund γ (k + 1) := by
                    rw [← hdlab, ← hclab, hcd]
                  have hjk : j = k + 1 := hmono.injective hfeq
                  omega)] }
      map_rel_iff' := by
        intro T R
        have hTle := T.2.2
        have hRle := R.2.2
        by_cases hT : ∃ j ≤ k, ∃ c, T.1 = WTree.node γ none [c] ∧
            c.label = fund γ j <;>
          by_cases hR : ∃ j ≤ k, ∃ c, R.1 = WTree.node γ none [c] ∧
            c.label = fund γ j
        · simp only [Equiv.coe_fn_mk, dif_pos hT, dif_pos hR]
          exact sumLex_inl_iff
        · simp only [Equiv.coe_fn_mk, dif_pos hT, dif_neg hR]
          constructor
          · intro _
            obtain ⟨j, hj, cT, hTnode, hTlab⟩ := hT
            obtain ⟨j', hj', cR, hRnode, hRlab⟩ := hRle
            have hj'eq : j' = k + 1 := by
              by_contra hne
              exact hR ⟨j', by omega, cR, hRnode, hRlab⟩
            have hlt : cT.label < cR.label := by
              rw [hTlab, hRlab, hj'eq]
              exact hmono (by omega : j < k + 1)
            exact wlt_lim_of_label_lt hγ hTnode hRnode hlt
          · intro _
            exact Sum.Lex.sep _ _
        · simp only [Equiv.coe_fn_mk, dif_neg hT, dif_pos hR]
          constructor
          · intro h
            cases h
          · intro h
            obtain ⟨j, hj, cT, hTnode, hTlab⟩ := hTle
            obtain ⟨j', hj', cR, hRnode, hRlab⟩ := hR
            have hjk : j = k + 1 := by
              by_contra hne
              exact hT ⟨j, by omega, cT, hTnode, hTlab⟩
            have hlt : cR.label < cT.label := by
              rw [hRlab, hTlab, hjk]
              exact hmono (by omega : j' < k + 1)
            exact absurd h (not_wlt_lim_of_label_lt hγ hTnode hRnode hlt)
        · simp only [Equiv.coe_fn_mk, dif_neg hT, dif_neg hR]
          exact sumLex_inr_iff }
  calc otWlimLe hfund hγ (k + 1)
      = Ordinal.type (fun a b : WlimLe fund γ hγ (k + 1) => WLT a.1 b.1) := rfl
    _ = Ordinal.type (Sum.Lex (fun a b : WlimLe fund γ hγ k => WLT a.1 b.1)
          (fun a b : limV fund γ hγ (k + 1) => WLT a.1 b.1)) :=
        RelIso.ordinalType_congr hrel
    _ = otWlimLe hfund hγ k + otLimV hfund hγ (k + 1) := Ordinal.type_sum_lex _ _

/-- `otWlimLe` is monotone in the rung bound. -/
theorem otWlimLe_mono (hfund : IsFundSeq fund) {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) (hmono : StrictMono (fund γ)) {j k : ℕ}
    (h : j ≤ k) : otWlimLe hfund hγ j ≤ otWlimLe hfund hγ k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact ih.trans (by
      rw [otWlimLe_succ hfund hγ hmono]
      exact le_add_of_nonneg_right zero_le)

/-- `otWlimLe` is strictly increasing: each step adds a nonempty rung. -/
theorem otWlimLe_lt_succ (hfund : IsFundSeq fund) {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) (hmono : StrictMono (fund γ)) (k : ℕ) :
    otWlimLe hfund hγ k < otWlimLe hfund hγ (k + 1) := by
  rw [otWlimLe_succ hfund hγ hmono]
  have hpos : 0 < otLimV hfund hγ (k + 1) := by
    rw [otLimV_eq hfund hγ]
    exact zero_lt_one.trans (one_lt_otW hfund _)
  exact lt_add_of_pos_right _ hpos

/-- The initial segment below a `W_γ` tree of rung `k` sits inside the
trees of rung at most `k` (the rung can only drop along `WLT`, by
strict monotonicity of the ladder). -/
theorem typein_le_otWlimLe (hfund : IsFundSeq fund) {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) (hmono : StrictMono (fund γ)) {k : ℕ}
    (T : {T : WTree.{u} // MemW fund γ T})
    (hT : ∃ c, T.1 = WTree.node γ none [c] ∧ c.label = fund γ k) :
    @Ordinal.typein _ (fun a b : {T : WTree.{u} // MemW fund γ T} => WLT a.1 b.1)
        (wlt_isWellOrder hfund γ) T
      ≤ otWlimLe hfund hγ k := by
  haveI := wlt_isWellOrder hfund γ
  haveI := wlimLeIsWellOrder hfund hγ k
  obtain ⟨cT, hTnode, hTlab⟩ := hT
  have hle : ∀ R : {T : WTree.{u} // MemW fund γ T},
      WLT R.1 T.1 → ∃ j ≤ k, ∃ c, R.1 = WTree.node γ none [c] ∧
        c.label = fund γ j := by
    intro R hR
    obtain ⟨i, cR, hRnode, hcRI⟩ := isWTree_lim hγ R.2.1
    have hclab : cR.label = fund γ i := isWTree_root_label hcRI
    rw [hRnode, hTnode, wlt_lim_iff hγ] at hR
    rcases hR with hlt | ⟨heq, -⟩
    · have hi : i < k := hmono.lt_iff_lt.mp (by
        rw [← hclab, ← hTlab]
        exact hlt)
      exact ⟨i, hi.le, cR, hRnode, hclab⟩
    · have hi : i = k := hmono.injective (by
        rw [← hclab, ← hTlab]
        exact heq)
      exact ⟨i, hi.le, cR, hRnode, hclab⟩
  have hemb : (Subrel (fun a b : {T : WTree.{u} // MemW fund γ T} => WLT a.1 b.1)
        (fun x => WLT x.1 T.1)) ↪r
      (fun a b : WlimLe fund γ hγ k => WLT a.1 b.1) :=
    { toFun := fun R => ⟨R.1.1, R.1.2, hle R.1 R.2⟩
      inj' := by
        intro R S h
        dsimp only at h
        have h' : (⟨R.1.1, R.1.2, hle R.1 R.2⟩ : WlimLe fund γ hγ k)
            = ⟨S.1.1, S.1.2, hle S.1 S.2⟩ := h
        rw [Subtype.mk.injEq] at h'
        exact Subtype.ext (Subtype.ext h')
      map_rel_iff' := by
        intro R S
        exact Iff.rfl }
  rw [← Ordinal.type_subrel]
  exact RelEmbedding.ordinal_type_le hemb

/-- Each finite rung initial segment sits inside `W_γ`. -/
theorem otWlimLe_le_otW (hfund : IsFundSeq fund) {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) (k : ℕ) :
    otWlimLe hfund hγ k ≤ otW hfund γ := by
  haveI := wlt_isWellOrder hfund γ
  haveI := wlimLeIsWellOrder hfund hγ k
  have hemb : (fun a b : WlimLe fund γ hγ k => WLT a.1 b.1) ↪r
      (fun a b : {T : WTree.{u} // MemW fund γ T} => WLT a.1 b.1) :=
    { toFun := fun T => ⟨T.1, T.2.1⟩
      inj' := by
        intro T R h
        dsimp only at h
        have h' : (⟨T.1, T.2.1⟩ : {T : WTree.{u} // MemW fund γ T})
            = ⟨R.1, R.2.1⟩ := h
        rw [Subtype.mk.injEq] at h'
        exact Subtype.ext h'
      map_rel_iff' := by
        intro T R
        exact Iff.rfl }
  exact RelEmbedding.ordinal_type_le hemb

/-- The limit formula (Schipperus, Lemma `lemm-ordertype`, limit part):
`ot(W_γ)` is the supremum of the finite rung initial segments, for a
strictly monotone ladder. -/
theorem otW_eq_iSup_otWlimLe (hfund : IsFundSeq fund) {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) (hmono : StrictMono (fund γ)) :
    otW hfund γ = ⨆ k : ℕ, otWlimLe hfund hγ k := by
  apply le_antisymm
  · apply le_of_forall_lt
    intro c hc
    haveI := wlt_isWellOrder hfund γ
    obtain ⟨T, hT⟩ := Ordinal.typein_surj
      (fun a b : {T : WTree.{u} // MemW fund γ T} => WLT a.1 b.1)
      (show c < Ordinal.type (fun a b : {T : WTree.{u} // MemW fund γ T} => WLT a.1 b.1)
        from hc)
    rw [← hT]
    obtain ⟨k, c, hTnode, hcI⟩ := isWTree_lim hγ T.2.1
    have hTk : ∃ d, T.1 = WTree.node γ none [d] ∧ d.label = fund γ k :=
      ⟨c, hTnode, isWTree_root_label hcI⟩
    exact lt_of_le_of_lt (typein_le_otWlimLe hfund hγ hmono T hTk)
      (lt_of_lt_of_le (otWlimLe_lt_succ hfund hγ hmono k)
        (Ordinal.le_iSup (fun n => otWlimLe hfund hγ n) _))
  · apply Ordinal.iSup_le
    intro k
    exact otWlimLe_le_otW hfund hγ k

end WLimit

section WOrderTypeFormula

/-! ## The order-type formula `ot(W_γ) = ω ^ (ω ^ γ)`

Assembly of the successor formula (`otW_succ`), the limit formula
(`otW_eq_iSup_otWlimLe`) and the rung decomposition (`otLimV_eq`),
by transfinite induction on `γ`. The limit case needs the ladder
strictly monotone and cofinal. The order type lives in `Ordinal.{u+1}`
while `γ : Ordinal.{u}`, so the formula is stated with `Ordinal.lift`. -/

universe v

/-- Absorption: a smaller power of `ω` is absorbed by a larger one. -/
theorem add_opow_omega_eq_of_lt {a b : Ordinal.{v}} (h : a < b) :
    ω ^ a + ω ^ b = ω ^ b := by
  have hle : a + 1 ≤ b := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt h
  obtain ⟨d, hd⟩ : ∃ d, b = (a + 1) + d :=
    ⟨b - (a + 1), (Ordinal.add_sub_cancel_of_le hle).symm⟩
  have hpow : ω ^ ((a + 1) + d) = ω ^ a * (ω * ω ^ d) := by
    rw [Ordinal.opow_add, ← Order.succ_eq_add_one, Ordinal.opow_succ, mul_assoc]
  have hone : (1 : Ordinal.{v}) + ω * ω ^ d = ω * ω ^ d := by
    apply Ordinal.one_add_of_omega0_le
    calc ω = ω ^ (1 : Ordinal.{v}) := (Ordinal.opow_one ω).symm
      _ ≤ ω ^ (1 + d) :=
          Ordinal.opow_le_opow_right Ordinal.omega0_pos (le_add_of_nonneg_right zero_le)
      _ = ω * ω ^ d := by rw [Ordinal.opow_add, Ordinal.opow_one]
  calc ω ^ a + ω ^ b
      = ω ^ a * 1 + ω ^ a * (ω * ω ^ d) := by rw [hd, hpow, mul_one]
    _ = ω ^ a * (1 + ω * ω ^ d) := (mul_add _ _ _).symm
    _ = ω ^ a * (ω * ω ^ d) := by rw [hone]
    _ = ω ^ b := by rw [hd, hpow]

/-- Continuity of `ω ^ ·` along a strictly monotone `ℕ`-sequence:
the supremum of the powers is the power of the supremum. -/
theorem iSup_omega_opow_of_strictMono {f : ℕ → Ordinal.{v}} (hf : StrictMono f) :
    ⨆ k, ω ^ (f k) = ω ^ (⨆ k, f k) := by
  have hs : Order.IsSuccLimit (⨆ k, f k) := by
    rw [Ordinal.isSuccLimit_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have h01 : f 0 < f 1 := hf Nat.zero_lt_one
      have h1le : f 1 ≤ ⨆ k, f k := Ordinal.le_iSup f 1
      rw [h0] at h1le
      exact lt_irrefl _ ((h01.trans_le h1le).trans_le zero_le)
    · rw [Order.isSuccPrelimit_iff_succ_lt]
      intro a ha
      obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp ha
      exact lt_of_le_of_lt (Order.succ_le_of_lt hk)
        ((hf (Nat.lt_succ_self k)).trans_le (Ordinal.le_iSup f _))
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro k
    exact Ordinal.opow_le_opow_right Ordinal.omega0_pos (Ordinal.le_iSup f k)
  · rw [Ordinal.opow_limit Ordinal.omega0_ne_zero hs]
    apply Ordinal.iSup_le
    rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hx
    exact (Ordinal.opow_le_opow_right Ordinal.omega0_pos hk.le).trans
      (Ordinal.le_iSup (fun k => ω ^ (f k)) k)

/-- The rung-`0` initial segment is the rung-`0` subtype (`j ≤ 0` means
`j = 0`). -/
noncomputable def wlimLe_zero_relIso {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) :
    (fun a b : WlimLe fund γ hγ 0 => WLT a.1 b.1) ≃r
      (fun a b : limV fund γ hγ 0 => WLT a.1 b.1) :=
  { toEquiv :=
      { toFun := fun T => ⟨T.1, T.2.1, by
            obtain ⟨j, hj, c, hT, hlab⟩ := T.2.2
            exact ⟨c, hT, by rw [Nat.le_zero.mp hj] at hlab; exact hlab⟩⟩
        invFun := fun T => ⟨T.1, T.2.1, by
            obtain ⟨c, hT, hlab⟩ := T.2.2
            exact ⟨0, Nat.le_refl 0, c, hT, hlab⟩⟩
        left_inv := fun T => Subtype.ext rfl
        right_inv := fun T => Subtype.ext rfl }
    map_rel_iff' := by
      intro a b
      exact Iff.rfl }

theorem otWlimLe_zero (hfund : IsFundSeq fund) {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) :
    otWlimLe hfund hγ 0 = otLimV hfund hγ 0 := by
  haveI := wlimLeIsWellOrder hfund hγ 0
  haveI := limVIsWellOrder hfund hγ 0
  exact RelIso.ordinalType_congr (wlimLe_zero_relIso hγ)

/-- Under the rung values, the finite rung initial segment collapses to
its top rung: the smaller powers of `ω` are absorbed by the largest. -/
theorem otWlimLe_eq_otW_of_forall (hfund : IsFundSeq fund) {γ : Ordinal.{u}}
    (hγ : Order.IsSuccLimit γ) (hmono : StrictMono (fund γ))
    (hval : ∀ k, otW hfund (fund γ k) =
      ω ^ (ω ^ Ordinal.lift.{u+1, u} (fund γ k))) (k : ℕ) :
    otWlimLe hfund hγ k = otW hfund (fund γ k) := by
  induction k with
  | zero =>
    rw [otWlimLe_zero hfund hγ, otLimV_eq hfund hγ]
  | succ k ih =>
    rw [otWlimLe_succ hfund hγ hmono, ih, otLimV_eq hfund hγ,
      hval k, hval (k + 1)]
    apply add_opow_omega_eq_of_lt
    exact (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr
      (Ordinal.lift_lt.mpr (hmono (Nat.lt_succ_self k)))

/-- The lift of a cofinal ladder is cofinal: `⨆ k, lift (fund γ k) =
lift γ`. The `≤` direction is monotonicity; the `≥` direction uses that
every ordinal below `lift γ` is itself a lift (`mem_range_lift_of_le`). -/
theorem iSup_lift_of_cofinal {f : ℕ → Ordinal.{u}} (hf : StrictMono f)
    {γ : Ordinal.{u}} (hcof : ⨆ k, f k = γ) :
    ⨆ k, Ordinal.lift.{u+1, u} (f k) = Ordinal.lift.{u+1, u} γ := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro k
    exact Ordinal.lift_le.mpr ((Ordinal.le_iSup f k).trans_eq hcof)
  · apply le_of_forall_lt
    intro c hc
    obtain ⟨d, hd⟩ := Ordinal.mem_range_lift_of_le hc.le
    have hdγ : d < γ := by
      have hlt : Ordinal.lift.{u+1, u} d < Ordinal.lift.{u+1, u} γ := by
        rw [hd]
        exact hc
      exact Ordinal.lift_lt.mp hlt
    have hd' : d < ⨆ k, f k := hcof.symm ▸ hdγ
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hd'
    have hck : c < Ordinal.lift.{u+1, u} (f k) := by
      rw [← hd]
      exact Ordinal.lift_lt.mpr hk
    exact hck.trans_le
      (Ordinal.le_iSup (fun k => Ordinal.lift.{u+1, u} (f k)) k)

/-- The order-type formula (Schipperus, Lemma `lemm-ordertype`):
`ot(W_γ) = ω ^ (ω ^ γ)`, for a strictly monotone cofinal ladder. -/
theorem otW_eq_opow_opow (hfund : IsFundSeq fund)
    (hmono : ∀ γ, Order.IsSuccLimit γ → StrictMono (fund γ))
    (hcof : ∀ γ, Order.IsSuccLimit γ → ⨆ k, fund γ k = γ) (γ : Ordinal.{u}) :
    otW hfund γ = ω ^ (ω ^ Ordinal.lift.{u+1, u} γ) := by
  induction γ using Ordinal.limitRecOn with
  | zero =>
    rw [otW_zero hfund, Ordinal.lift_zero, Ordinal.opow_zero, Ordinal.opow_one]
  | add_one α ih =>
    rw [otW_succ hfund, ih, Ordinal.lift_add_one, ← Ordinal.opow_mul]
    congr 1
    rw [← Order.succ_eq_add_one, Ordinal.opow_succ]
  | limit γ hγ ih =>
    have hmonoγ := hmono γ hγ
    have hcofγ := hcof γ hγ
    have hval : ∀ k, otW hfund (fund γ k) =
        ω ^ (ω ^ Ordinal.lift.{u+1, u} (fund γ k)) :=
      fun k => ih _ (hfund γ hγ k)
    have htel : ∀ k, otWlimLe hfund hγ k = otW hfund (fund γ k) :=
      fun k => otWlimLe_eq_otW_of_forall hfund hγ hmonoγ hval k
    rw [otW_eq_iSup_otWlimLe hfund hγ hmonoγ]
    have hsup : ⨆ k, otWlimLe hfund hγ k =
        ⨆ k, ω ^ (ω ^ Ordinal.lift.{u+1, u} (fund γ k)) := by
      apply iSup_congr
      intro k
      rw [htel k, hval k]
    rw [hsup]
    have hmono' : StrictMono (fun k => Ordinal.lift.{u+1, u} (fund γ k)) :=
      fun a b hab => Ordinal.lift_lt.mpr (hmonoγ hab)
    have hmono'' : StrictMono (fun k => ω ^ Ordinal.lift.{u+1, u} (fund γ k)) :=
      fun a b hab => (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr (hmono' hab)
    rw [iSup_omega_opow_of_strictMono hmono'',
      iSup_omega_opow_of_strictMono hmono',
      iSup_lift_of_cofinal hmonoγ hcofγ]

/-- The `γ = 3` case of the order-type formula: `ot(W_3) = ω ^ (ω ^ 3)`.
This is the order type at the level the Erdős 592 three-summand case
needs: `Erdos592GammaThree` is `PartitionRel (ω ^ (ω ^ 3))`. -/
theorem otW_three (hfund : IsFundSeq fund)
    (hmono : ∀ γ, Order.IsSuccLimit γ → StrictMono (fund γ))
    (hcof : ∀ γ, Order.IsSuccLimit γ → ⨆ k, fund γ k = γ) :
    otW hfund 3 = ω ^ (ω ^ (3 : Ordinal.{u+1})) := by
  have h3 : Ordinal.lift.{u+1, u} (3 : Ordinal.{u}) = (3 : Ordinal.{u+1}) :=
    Ordinal.lift_natCast 3
  rw [otW_eq_opow_opow hfund hmono hcof, h3]

end WOrderTypeFormula

end Erdos592
