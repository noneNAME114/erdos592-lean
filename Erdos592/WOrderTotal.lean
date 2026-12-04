/-
Brick 2 (continued): `WLT` is a strict total order on `W_γ`.

This chunk proves, by transfinite induction on `γ`, that Schipperus's
order is irreflexive, transitive and total on the trees of `W_γ` (for
an admissible ladder, see `IsFundSeq`), and packages the three as a
`LinearOrder` on the subtype `{T // MemW fund γ T}`. The `W_0` cases
are `wlt_zero_irrefl` / `wlt_zero_trans` / `wlt_zero_total`; the
successor case compares successor counts and, at equal counts, the
lexicographic order (the membership-restricted `ListLex` lemmas below
are needed because trichotomy / transitivity / irreflexivity of `WLT`
are only known on `W_ζ` trees, not on arbitrary trees); the limit case
compares the labels of the unique successors and recurses, using that
every ladder rung lies below its limit (`IsFundSeq`).
-/

import Erdos592.WOrder
import Mathlib.SetTheory.Ordinal.Arithmetic

open Ordinal

universe u

namespace Erdos592

/-- A ladder is admissible when every rung of a limit ordinal lies
below it. Schipperus's ladders are cofinal sequences, hence satisfy
this; the condition is exactly what the limit case of the transfinite
induction below needs. -/
def IsFundSeq (fund : Ordinal.{u} → ℕ → Ordinal.{u}) : Prop :=
  ∀ γ, Order.IsSuccLimit γ → ∀ k, fund γ k < γ

section ListLexMem

/-- Lexicographic comparison is irreflexive on lists whose elements
satisfy `P`, when the element relation is irreflexive on `P`. -/
theorem listLex_irrefl_mem {α : Type*} {r : α → α → Prop} {P : α → Prop}
    (hirr : ∀ a, P a → ¬ r a a)
    {l : List α} (h : ListLex r l l) (hm : ∀ a ∈ l, P a) : False := by
  have key : ∀ {l₁ l₂ : List α}, ListLex r l₁ l₂ → l₁ = l₂ →
      (∀ a ∈ l₁, P a) → False := by
    intro l₁ l₂ h heq
    revert heq
    induction h with
    | head h =>
      intro heq hm
      have hab : _ = _ := (List.cons.inj heq).1
      subst hab
      exact hirr _ (hm _ List.mem_cons_self) h
    | cons h ih =>
      intro heq hm
      exact ih (List.cons.inj heq).2 (fun a ha => hm a (List.mem_cons_of_mem _ ha))
  exact key h rfl hm

/-- Lexicographic comparison is transitive on lists whose elements
satisfy `P`, when the element relation is transitive on `P`. -/
theorem listLex_trans_mem {α : Type*} {r : α → α → Prop} {P : α → Prop}
    (htrans : ∀ {a b c}, P a → P b → P c → r a b → r b c → r a c)
    {l₁ l₂ : List α} (h₁ : ListLex r l₁ l₂) :
    (∀ a ∈ l₁, P a) → (∀ a ∈ l₂, P a) →
    ∀ {l₃ : List α}, ListLex r l₂ l₃ → (∀ a ∈ l₃, P a) → ListLex r l₁ l₃ := by
  induction h₁ with
  | head h =>
    intro hm₁ hm₂ l₃ h₂ hm₃
    cases h₂ with
    | head h' =>
      exact ListLex.head (htrans (hm₁ _ List.mem_cons_self)
        (hm₂ _ List.mem_cons_self) (hm₃ _ List.mem_cons_self) h h')
    | cons h' => exact ListLex.head h
  | cons h ih =>
    intro hm₁ hm₂ l₃ h₂ hm₃
    cases h₂ with
    | head h' => exact ListLex.head h'
    | cons h' =>
      exact ListLex.cons (ih (fun a ha => hm₁ a (List.mem_cons_of_mem _ ha))
        (fun a ha => hm₂ a (List.mem_cons_of_mem _ ha)) h'
        (fun a ha => hm₃ a (List.mem_cons_of_mem _ ha)))

/-- Lexicographic trichotomy for equal-length lists whose elements
satisfy `P`, given trichotomy of the element relation on `P`. -/
theorem listLex_trichotomy_mem {α : Type*} {r : α → α → Prop} {P : α → Prop}
    (htri : ∀ a b, P a → P b → r a b ∨ a = b ∨ r b a)
    {l₁ l₂ : List α} (hlen : l₁.length = l₂.length)
    (hm₁ : ∀ a ∈ l₁, P a) (hm₂ : ∀ a ∈ l₂, P a) :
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
      rcases htri a b (hm₁ a List.mem_cons_self) (hm₂ b List.mem_cons_self) with
        h | h | h
      · exact Or.inl (ListLex.head h)
      · subst h
        rcases ih hlen' (fun x hx => hm₁ x (List.mem_cons_of_mem _ hx))
          (fun x hx => hm₂ x (List.mem_cons_of_mem _ hx)) with h' | h' | h'
        · exact Or.inl (ListLex.cons h')
        · exact Or.inr (Or.inl (by rw [h']))
        · exact Or.inr (Or.inr (ListLex.cons h'))
      · exact Or.inr (Or.inr (ListLex.head h))

end ListLexMem

/-- On `W_γ`, `WLT` is irreflexive, by transfinite induction on `γ`. -/
theorem wlt_irrefl (hfund : IsFundSeq fund) :
    ∀ γ : Ordinal.{u}, ∀ T : WTree.{u}, MemW fund γ T → ¬ WLT T T := by
  intro γ
  exact WellFoundedLT.induction γ (motive := fun γ => ∀ T : WTree.{u},
    MemW fund γ T → ¬ WLT T T) (by
    intro δ ih T hT h
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨ζ, hζ⟩ | hδlim
    · exact wlt_zero_irrefl hT h
    · rw [Order.succ_eq_add_one] at hζ
      subst hζ
      have hltζ : ζ < ζ + 1 := by
        rw [← Order.succ_eq_add_one]
        exact Order.lt_succ _
      obtain ⟨cs, _hne, rfl, hch⟩ := memW_succ hT
      rw [wlt_succ_iff] at h
      rcases h with hlt | ⟨_heq, hlex⟩
      · exact lt_irrefl _ hlt
      · exact listLex_irrefl_mem
          (fun a ha => ih ζ hltζ a ha) hlex (fun a ha => hch a ha)
    · obtain ⟨k, c, rfl, hcI⟩ := isWTree_lim hδlim hT.1
      rw [wlt_lim_iff hδlim] at h
      rcases h with hlt | ⟨_heq, hcc⟩
      · exact lt_irrefl _ hlt
      · have hmem : MemW fund (fund δ k) c := by
          have hc : c ∈ (WTree.node δ none [c]).children := by simp
          have hc' := memW_child hT hc
          rwa [isWTree_root_label hcI] at hc'
        exact ih (fund δ k) (hfund δ hδlim k) c hmem hcc)

/-- On `W_γ`, `WLT` is transitive, by transfinite induction on `γ`. -/
theorem wlt_trans (hfund : IsFundSeq fund) :
    ∀ γ : Ordinal.{u}, ∀ T R S : WTree.{u}, MemW fund γ T → MemW fund γ R →
      MemW fund γ S → WLT T R → WLT R S → WLT T S := by
  intro γ
  exact WellFoundedLT.induction γ (motive := fun γ => ∀ T R S : WTree.{u},
    MemW fund γ T → MemW fund γ R → MemW fund γ S → WLT T R → WLT R S →
      WLT T S) (by
    intro δ ih T R S hT hR hS hTR hRS
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨ζ, hζ⟩ | hδlim
    · exact wlt_zero_trans hT hR hS hTR hRS
    · rw [Order.succ_eq_add_one] at hζ
      subst hζ
      have hltζ : ζ < ζ + 1 := by
        rw [← Order.succ_eq_add_one]
        exact Order.lt_succ _
      obtain ⟨cs, _hne, rfl, hchT⟩ := memW_succ hT
      obtain ⟨ds, _hne', rfl, hchR⟩ := memW_succ hR
      obtain ⟨es, _hne'', rfl, hchS⟩ := memW_succ hS
      rw [wlt_succ_iff] at hTR hRS
      rcases hTR with hltTR | ⟨heqTR, hlexTR⟩ <;>
      rcases hRS with hltRS | ⟨heqRS, hlexRS⟩
      · exact WLT.succ_lt (lt_trans hltTR hltRS)
      · exact WLT.succ_lt (by rw [heqRS] at hltTR; exact hltTR)
      · exact WLT.succ_lt (by rw [← heqTR] at hltRS; exact hltRS)
      · exact WLT.succ_lex (by omega) (listLex_trans_mem
          (fun {a b c} ha hb hc hab hbc => ih ζ hltζ a b c ha hb hc hab hbc)
          hlexTR (fun a ha => hchT a ha) (fun a ha => hchR a ha)
          hlexRS (fun a ha => hchS a ha))
    · obtain ⟨k, c, rfl, hcI⟩ := isWTree_lim hδlim hT.1
      obtain ⟨_k', d, rfl, _hdI⟩ := isWTree_lim hδlim hR.1
      obtain ⟨_k'', e, rfl, _heI⟩ := isWTree_lim hδlim hS.1
      rw [wlt_lim_iff hδlim] at hTR hRS
      rcases hTR with hltTR | ⟨heqTR, hcd⟩ <;>
      rcases hRS with hltRS | ⟨heqRS, hde⟩
      · exact WLT.lim_lt hδlim (lt_trans hltTR hltRS)
      · exact WLT.lim_lt hδlim (by rw [heqRS] at hltTR; exact hltTR)
      · exact WLT.lim_lt hδlim (by rw [← heqTR] at hltRS; exact hltRS)
      · have hmemc : MemW fund (fund δ k) c := by
          have hc : c ∈ (WTree.node δ none [c]).children := by simp
          have hc' := memW_child hT hc
          rwa [isWTree_root_label hcI] at hc'
        have hmemd : MemW fund (fund δ k) d := by
          have hd : d ∈ (WTree.node δ none [d]).children := by simp
          have hd' := memW_child hR hd
          have hdl : d.label = fund δ k := by
            rw [← heqTR]
            exact isWTree_root_label hcI
          rwa [hdl] at hd'
        have hmeme : MemW fund (fund δ k) e := by
          have he : e ∈ (WTree.node δ none [e]).children := by simp
          have he' := memW_child hS he
          have hel : e.label = fund δ k := by
            rw [← heqRS, ← heqTR]
            exact isWTree_root_label hcI
          rwa [hel] at he'
        exact WLT.lim_eq hδlim (heqTR.trans heqRS)
          (ih (fund δ k) (hfund δ hδlim k) c d e hmemc hmemd hmeme hcd hde))

/-- On `W_γ`, `WLT` is total, by transfinite induction on `γ`. -/
theorem wlt_total (hfund : IsFundSeq fund) :
    ∀ γ : Ordinal.{u}, ∀ T R : WTree.{u}, MemW fund γ T → MemW fund γ R →
      WLT T R ∨ T = R ∨ WLT R T := by
  intro γ
  exact WellFoundedLT.induction γ (motive := fun γ => ∀ T R : WTree.{u},
    MemW fund γ T → MemW fund γ R → WLT T R ∨ T = R ∨ WLT R T) (by
    intro δ ih T R hT hR
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨ζ, hζ⟩ | hδlim
    · exact wlt_zero_total hT hR
    · rw [Order.succ_eq_add_one] at hζ
      subst hζ
      have hltζ : ζ < ζ + 1 := by
        rw [← Order.succ_eq_add_one]
        exact Order.lt_succ _
      obtain ⟨cs, _hne, rfl, hchT⟩ := memW_succ hT
      obtain ⟨ds, _hne', rfl, hchR⟩ := memW_succ hR
      rcases lt_trichotomy cs.length ds.length with hlt | heq | hlt
      · exact Or.inl (WLT.succ_lt hlt)
      · rcases listLex_trichotomy_mem
          (fun a b ha hb => ih ζ hltζ a b ha hb) heq
          (fun a ha => hchT a ha) (fun a ha => hchR a ha) with hlex | heqcs | hlex
        · exact Or.inl (WLT.succ_lex heq hlex)
        · exact Or.inr (Or.inl (by rw [heqcs]))
        · exact Or.inr (Or.inr (WLT.succ_lex heq.symm hlex))
      · exact Or.inr (Or.inr (WLT.succ_lt hlt))
    · obtain ⟨k, c, rfl, hcI⟩ := isWTree_lim hδlim hT.1
      obtain ⟨_k', d, rfl, _hdI⟩ := isWTree_lim hδlim hR.1
      rcases lt_trichotomy c.label d.label with hlt | heq | hlt
      · exact Or.inl (WLT.lim_lt hδlim hlt)
      · have hmemc : MemW fund (fund δ k) c := by
          have hc : c ∈ (WTree.node δ none [c]).children := by simp
          have hc' := memW_child hT hc
          rwa [isWTree_root_label hcI] at hc'
        have hmemd : MemW fund (fund δ k) d := by
          have hd : d ∈ (WTree.node δ none [d]).children := by simp
          have hd' := memW_child hR hd
          have hdl : d.label = fund δ k := by
            rw [← heq]
            exact isWTree_root_label hcI
          rwa [hdl] at hd'
        rcases ih (fund δ k) (hfund δ hδlim k) c d hmemc hmemd with hcd | heqcd | hdc
        · exact Or.inl (WLT.lim_eq hδlim heq hcd)
        · exact Or.inr (Or.inl (by rw [heqcd]))
        · exact Or.inr (Or.inr (WLT.lim_eq hδlim heq.symm hdc))
      · exact Or.inr (Or.inr (WLT.lim_lt hδlim hlt)))

/-- The strict total order on `W_γ` as a `LinearOrder` on the subtype
of its trees, with `≤` the reflexive closure of `WLT`. This is the
order whose order type is `ot(W_γ)`. -/
noncomputable def wltLinearOrder (hfund : IsFundSeq fund) (γ : Ordinal.{u}) :
    LinearOrder {T : WTree.{u} // MemW fund γ T} where
  le a b := WLT a.1 b.1 ∨ a.1 = b.1
  lt a b := WLT a.1 b.1
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with hab | hab <;> rcases hbc with hbc | hbc
    · exact Or.inl (wlt_trans hfund γ a.1 b.1 c.1 a.2 b.2 c.2 hab hbc)
    · exact Or.inl (by rw [← hbc]; exact hab)
    · exact Or.inl (by rw [hab]; exact hbc)
    · exact Or.inr (hab.trans hbc)
  le_antisymm a b hab hba := by
    rcases hab with hab | hab <;> rcases hba with hba | hba
    · exact absurd (wlt_trans hfund γ a.1 b.1 a.1 a.2 b.2 a.2 hab hba)
        (wlt_irrefl hfund γ a.1 a.2)
    · exact Subtype.ext hba.symm
    · exact Subtype.ext hab
    · exact Subtype.ext hab
  le_total a b := by
    rcases wlt_total hfund γ a.1 b.1 a.2 b.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h' | h')
      · exact wlt_irrefl hfund γ a.1 a.2
          (wlt_trans hfund γ a.1 b.1 a.1 a.2 b.2 a.2 h h')
      · exact wlt_irrefl hfund γ a.1 a.2 (by rw [h'] at h; exact h)
    · rintro ⟨h, hnot⟩
      rcases h with h | h
      · exact h
      · exact absurd (Or.inr h.symm) hnot

end Erdos592
