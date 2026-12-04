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

end Erdos592
