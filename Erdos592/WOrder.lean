/-
Brick 2 (continued): Schipperus's order on `W_γ`.

Source: Schipperus's thesis (`countable.tex`, § "An order on W_γ is
defined by recursion on γ"). For `T, R ∈ W_γ` with roots `x₀, y₀`:

* γ limit: compare the labels of the unique successors `x₁, y₁`;
  if they differ, that decides; if they are equal, say `α`, compare
  `T_{x₁}` and `R_{y₁}` as elements of `W_α`.
* γ = ζ + 1: compare the number of successors of the roots; if equal,
  compare the successor sequences lexicographically as elements of
  `W_ζ`.
* γ = 0: compare the terminal values.

The order is defined here as an inductive relation `WLT` on all
`WTree`s (the dispatch is by root label, which equals `γ` on members
of `W_γ` by `isWTree_root_label`), with the lexicographic comparison
of successor lists factored out as the standalone relation `ListLex`.
The three `*_iff` lemmas are the complete case analysis of `WLT`;
the `W_0` case is proved outright (a strict total order, decided by
the terminal values). Totality and transitivity at general `γ` need
transfinite induction on `γ` and are proved in `WOrderTotal.lean`.

Correction (2026-12-04): clause 4 of the original definition applies
the lexicographic comparison only when the two roots have the same
number of successors ("have the same number of successors, say n,
then we have two sequences of trees of length n"). The first version
of `succ_lex` omitted the equal-length condition, and the resulting
relation is not transitive: in `W_1`, with `T = [leaf 5]`,
`R = [leaf 3, leaf 4]`, `S = [leaf 4]`, one has `WLT T R` by count
and `WLT R S` by a head-lexicographic step, but `¬ WLT T S`. The
`hlen` argument of `succ_lex` restores the original definition, and
with it `WLT` is a strict total order on `W_γ` (see `WOrderTotal.lean`).
-/

import Erdos592.WTree

open Ordinal

universe u

namespace Erdos592

/-- Lexicographic comparison of two lists under a relation `r` on the
elements: either the first differing elements are `r`-related
(`head`), or the heads agree and the tails are lexicographically
related (`cons`). For equal-length lists this is the usual
lexicographic order; it is used for the successor sequences in
Schipperus's order (clause 4). -/
inductive ListLex {α : Type*} (r : α → α → Prop) : List α → List α → Prop where
  | head {a b : α} {as bs : List α} (h : r a b) : ListLex r (a :: as) (b :: bs)
  | cons {a : α} {as bs : List α} (h : ListLex r as bs) :
      ListLex r (a :: as) (a :: bs)

/-- Lexicographic comparison is irreflexive when the element relation
is. The auxiliary form carries the list equality as a hypothesis,
since induction on a derivation whose two indices coincide is not
directly possible. -/
theorem listLex_irrefl {α : Type*} {r : α → α → Prop} (hirr : ∀ a, ¬ r a a)
    {l : List α} (h : ListLex r l l) : False := by
  have key : ∀ {l₁ l₂ : List α}, ListLex r l₁ l₂ → l₁ = l₂ → False := by
    intro l₁ l₂ h heq
    revert heq
    induction h with
    | head h =>
      intro heq
      have hab : _ = _ := (List.cons.inj heq).1
      subst hab
      exact hirr _ h
    | cons h ih =>
      intro heq
      exact ih (List.cons.inj heq).2
  exact key h rfl

/-- Lexicographic comparison is transitive when the element relation
is. -/
theorem listLex_trans {α : Type*} {r : α → α → Prop}
    (htrans : ∀ {a b c}, r a b → r b c → r a c)
    {l₁ l₂ : List α} (h₁ : ListLex r l₁ l₂) :
    ∀ {l₃ : List α}, ListLex r l₂ l₃ → ListLex r l₁ l₃ := by
  induction h₁ with
  | head h =>
    intro l₃ h₂
    cases h₂ with
    | head h' => exact ListLex.head (htrans h h')
    | cons h' => exact ListLex.head h
  | cons h ih =>
    intro l₃ h₂
    cases h₂ with
    | head h' => exact ListLex.head h'
    | cons h' => exact ListLex.cons (ih h')

/-- Lexicographic trichotomy for equal-length lists, given trichotomy
of the element relation. -/
theorem listLex_trichotomy {α : Type*} {r : α → α → Prop}
    (htri : ∀ a b, r a b ∨ a = b ∨ r b a)
    {l₁ l₂ : List α} (hlen : l₁.length = l₂.length) :
    ListLex r l₁ l₂ ∨ l₁ = l₂ ∨ ListLex r l₂ l₁ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b bs => simp at hlen
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by
        simp only [List.length_cons] at hlen
        omega
      rcases htri a b with h | h | h
      · exact Or.inl (ListLex.head h)
      · subst h
        rcases ih hlen' with h' | h' | h'
        · exact Or.inl (ListLex.cons h')
        · exact Or.inr (Or.inl (by rw [h']))
        · exact Or.inr (Or.inr (ListLex.cons h'))
      · exact Or.inr (Or.inr (ListLex.head h))

/-- Schipperus's order on `W_γ` (countable.tex, "An order on W_γ is
defined by recursion on γ"), as an inductive relation on `WTree`.
The five constructors are the five clauses of the definition:
`leaf` is clause 5 (γ = 0, terminal values), `lim_lt` / `lim_eq`
are clauses 1–2 (γ limit, successor labels then recursion),
`succ_lt` / `succ_lex` are clauses 3–4 (γ = ζ + 1, number of
successors then lexicographic recursion). -/
inductive WLT : WTree.{u} → WTree.{u} → Prop where
  | leaf {n m : ℕ} (h : n < m) :
      WLT (WTree.node 0 (some n) []) (WTree.node 0 (some m) [])
  | lim_lt {γ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ) {c d : WTree.{u}}
      (h : c.label < d.label) :
      WLT (WTree.node γ none [c]) (WTree.node γ none [d])
  | lim_eq {γ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ) {c d : WTree.{u}}
      (h : c.label = d.label) (h' : WLT c d) :
      WLT (WTree.node γ none [c]) (WTree.node γ none [d])
  | succ_lt {ζ : Ordinal.{u}} {cs ds : List WTree.{u}}
      (h : cs.length < ds.length) :
      WLT (WTree.node (ζ + 1) none cs) (WTree.node (ζ + 1) none ds)
  | succ_lex {ζ : Ordinal.{u}} {cs ds : List WTree.{u}}
      (hlen : cs.length = ds.length) (h : ListLex WLT cs ds) :
      WLT (WTree.node (ζ + 1) none cs) (WTree.node (ζ + 1) none ds)

/-- Compared trees always have the same root label (hence lie in the
same `W_γ`). -/
theorem wlt_root_label {T R : WTree.{u}} (h : WLT T R) : T.label = R.label := by
  cases h <;> rfl

/-- Case analysis on `WLT`, with the index equations made explicit.
`cases` on `WLT` fails when the indices are concrete trees (the
equation `ζ + 1 = 0` is not solvable by unification, as ordinal
addition is defined through a quotient), so all inversion goes
through this lemma, proved by induction with the indices kept as
variables. -/
theorem wlt_cases {T R : WTree.{u}} (h : WLT T R) :
    (∃ n m, n < m ∧ T = WTree.node 0 (some n) [] ∧
      R = WTree.node 0 (some m) []) ∨
    (∃ γ c d, Order.IsSuccLimit γ ∧ c.label < d.label ∧
      T = WTree.node γ none [c] ∧ R = WTree.node γ none [d]) ∨
    (∃ γ c d, Order.IsSuccLimit γ ∧ c.label = d.label ∧ WLT c d ∧
      T = WTree.node γ none [c] ∧ R = WTree.node γ none [d]) ∨
    (∃ ζ cs ds, cs.length < ds.length ∧
      T = WTree.node (ζ + 1) none cs ∧ R = WTree.node (ζ + 1) none ds) ∨
    (∃ ζ cs ds, cs.length = ds.length ∧ ListLex WLT cs ds ∧
      T = WTree.node (ζ + 1) none cs ∧ R = WTree.node (ζ + 1) none ds) := by
  -- `WLT` is a nested inductive (`succ_lex` mentions `ListLex WLT`),
  -- so `induction` is unavailable; `cases` suffices here as no
  -- induction hypothesis is needed.
  cases h with
  | leaf h => exact Or.inl ⟨_, _, h, rfl, rfl⟩
  | lim_lt hγ h => exact Or.inr (Or.inl ⟨_, _, _, hγ, h, rfl, rfl⟩)
  | lim_eq hγ h h' =>
    exact Or.inr (Or.inr (Or.inl ⟨_, _, _, hγ, h, h', rfl, rfl⟩))
  | succ_lt h =>
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, h, rfl, rfl⟩)))
  | succ_lex hlen h =>
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, hlen, h, rfl, rfl⟩)))

/-- Case analysis of `WLT` at γ = 0: two leaves compare exactly by
their terminal values. -/
theorem wlt_leaf_iff {n m : ℕ} :
    WLT (WTree.node 0 (some n) []) (WTree.node 0 (some m) []) ↔ n < m := by
  constructor
  · intro h
    rcases wlt_cases h with ⟨n', m', hlt, hT, hR⟩ | ⟨γ, c, d, hγ, hlt, hT, hR⟩ |
      ⟨γ, c, d, hγ, heq, h', hT, hR⟩ | ⟨ζ, cs, ds, hlt, hT, hR⟩ |
      ⟨ζ, cs, ds, _hlen, hlex, hT, hR⟩
    · have hnn : n = n' := by
        have hd := congrArg WTree.delta hT
        simpa using hd
      have hmm : m = m' := by
        have hd := congrArg WTree.delta hR
        simpa using hd
      rw [hnn, hmm]
      exact hlt
    · simp at hT
    · simp at hT
    · simp at hT
    · simp at hT
  · intro h
    exact WLT.leaf h

/-- Case analysis of `WLT` at γ = ζ + 1: compare successor counts,
then lexicographically (the lexicographic step requires equal counts,
per clause 4 of the original definition). -/
theorem wlt_succ_iff {ζ : Ordinal.{u}} {cs ds : List WTree.{u}} :
    WLT (WTree.node (ζ + 1) none cs) (WTree.node (ζ + 1) none ds) ↔
      cs.length < ds.length ∨ (cs.length = ds.length ∧ ListLex WLT cs ds) := by
  constructor
  · intro h
    rcases wlt_cases h with ⟨n, m, hlt, hT, hR⟩ | ⟨γ, c, d, hγ, hlt, hT, hR⟩ |
      ⟨γ, c, d, hγ, heq, h', hT, hR⟩ | ⟨ζ', cs', ds', hlt, hT, hR⟩ |
      ⟨ζ', cs', ds', hlen, hlex, hT, hR⟩
    · simp at hT
    · have hγγ : ζ + 1 = γ := by
        have hl := congrArg WTree.label hT
        simpa using hl
      rw [← hγγ] at hγ
      exact absurd hγ (Order.not_isSuccLimit_succ ζ)
    · have hγγ : ζ + 1 = γ := by
        have hl := congrArg WTree.label hT
        simpa using hl
      rw [← hγγ] at hγ
      exact absurd hγ (Order.not_isSuccLimit_succ ζ)
    · have hcs : cs = cs' := by
        have hch := congrArg WTree.children hT
        simpa using hch
      have hds : ds = ds' := by
        have hch := congrArg WTree.children hR
        simpa using hch
      rw [hcs, hds]
      exact Or.inl hlt
    · have hcs : cs = cs' := by
        have hch := congrArg WTree.children hT
        simpa using hch
      have hds : ds = ds' := by
        have hch := congrArg WTree.children hR
        simpa using hch
      rw [hcs, hds]
      exact Or.inr ⟨hlen, hlex⟩
  · rintro (h | ⟨hlen, h⟩)
    · exact WLT.succ_lt h
    · exact WLT.succ_lex hlen h

/-- Case analysis of `WLT` at limit γ: compare the labels of the
unique successors, then recurse. -/
theorem wlt_lim_iff {γ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ)
    {c d : WTree.{u}} :
    WLT (WTree.node γ none [c]) (WTree.node γ none [d]) ↔
      c.label < d.label ∨ (c.label = d.label ∧ WLT c d) := by
  constructor
  · intro h
    rcases wlt_cases h with ⟨n, m, hlt, hT, hR⟩ | ⟨γ', c', d', hγ', hlt, hT, hR⟩ |
      ⟨γ', c', d', hγ', heq, h', hT, hR⟩ | ⟨ζ, cs, ds, hlt, hT, hR⟩ |
      ⟨ζ, cs, ds, _hlen, hlex, hT, hR⟩
    · simp at hT
    · have hc : c = c' := by
        have hch := congrArg WTree.children hT
        simpa using hch
      have hd : d = d' := by
        have hch := congrArg WTree.children hR
        simpa using hch
      rw [hc, hd]
      exact Or.inl hlt
    · have hc : c = c' := by
        have hch := congrArg WTree.children hT
        simpa using hch
      have hd : d = d' := by
        have hch := congrArg WTree.children hR
        simpa using hch
      rw [hc, hd]
      exact Or.inr ⟨heq, h'⟩
    · have hγγ : γ = ζ + 1 := by
        have hl := congrArg WTree.label hT
        simpa using hl
      rw [hγγ] at hγ
      exact absurd hγ (Order.not_isSuccLimit_succ ζ)
    · have hγγ : γ = ζ + 1 := by
        have hl := congrArg WTree.label hT
        simpa using hl
      rw [hγγ] at hγ
      exact absurd hγ (Order.not_isSuccLimit_succ ζ)
  · rintro (h | ⟨h, h'⟩)
    · exact WLT.lim_lt hγ h
    · exact WLT.lim_eq hγ h h'

/-- On `W_0`, `WLT` is irreflexive (base case of the strict-total-order
proof). -/
theorem wlt_zero_irrefl {fund : Ordinal.{u} → ℕ → Ordinal.{u}} {T : WTree.{u}}
    (hT : MemW fund 0 T) : ¬ WLT T T := by
  obtain ⟨n, rfl⟩ := memW_zero hT
  intro h
  exact lt_irrefl n (wlt_leaf_iff.mp h)

/-- On `W_0`, `WLT` is transitive (base case). -/
theorem wlt_zero_trans {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    {T R S : WTree.{u}} (hT : MemW fund 0 T) (hR : MemW fund 0 R)
    (hS : MemW fund 0 S) (hTR : WLT T R) (hRS : WLT R S) : WLT T S := by
  obtain ⟨n, rfl⟩ := memW_zero hT
  obtain ⟨m, rfl⟩ := memW_zero hR
  obtain ⟨k, rfl⟩ := memW_zero hS
  exact WLT.leaf (lt_trans (wlt_leaf_iff.mp hTR) (wlt_leaf_iff.mp hRS))

/-- On `W_0`, `WLT` is total (base case): any two `W_0` trees are
equal or one precedes the other. -/
theorem wlt_zero_total {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    {T R : WTree.{u}} (hT : MemW fund 0 T) (hR : MemW fund 0 R) :
    WLT T R ∨ T = R ∨ WLT R T := by
  obtain ⟨n, rfl⟩ := memW_zero hT
  obtain ⟨m, rfl⟩ := memW_zero hR
  rcases lt_trichotomy n m with h | h | h
  · exact Or.inl (WLT.leaf h)
  · exact Or.inr (Or.inl (by rw [h]))
  · exact Or.inr (Or.inr (WLT.leaf h))

end Erdos592
