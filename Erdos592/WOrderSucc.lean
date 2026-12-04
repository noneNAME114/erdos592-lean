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

end V

end Erdos592
