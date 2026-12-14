/-
Erdos592/AssemblyEM.lean — the Erdős–Milner reduction (paper step 6),
proved modulo the SameBlkZero special case.

Contents:
* §0 the single partition-relation interface: `OrdPart` and `R1Stmt`
  (the smaller-exponent partition relation
  `ω^(ω²·2m) → (ω^(ω²·m), 4)²`, `ω ^ 2` is npow).
* §1 R1 self-proof: `R1_proved : R1Stmt`, via the general
  Erdős–Milner step-up `ordPart_mul_self`
  (`ξ · ξ → (ξ, 4)²` for strongly indecomposable countable `ξ > 1`;
  skeleton adapted from Paulson, arXiv:2104.11613).  No external
  premise remains.
* §2 interface (`SameBlkZero` / `Hom0` / `Concl` / `killBlk` /
  `ClassRefinement`) and the conditional assembly
  `em_reduction_of_classRefinement` (pure logic).
* §3 R2 tail unboundedness + R3 enum transport + R4 sequence/union
  assembly: `classRefinement_of_R1`, hence the unconditional
  `classRefinement` (only `hfund`) and `em_reduction`
  (only `hfund` + `hSpecial`, the SameBlkZero special case on the
  dichotomy side — the one remaining non-EM input).
* §4 repair of repo `EMReduction` (Assembly.lean, two arms), which is
  false as stated (`not_emReduction_const_one`: constant-`1`
  counterexample).  Recommended replacement `EMReductionTri` adds the
  `Triangle` third arm; `EMReductionNoTri` (¬Triangle premise) is the
  equivalent alternative.  Both are discharged by `em_reduction` +
  `hSpecial` (`emReductionTri_of_hSpecial`), and
  `gammaThree_of_treeAssemblyTri` is the conditional assembly with
  `hEM : EMReductionTri …` in place of the false two-arm hypothesis.

All declarations live in namespace `Erdos592.EM`; repo names
(`W3Tree`, `typeW3`, `Blk`, `Triangle`, `EMReduction`, …) are the
parent-namespace ones from `Erdos592.Assembly`.

No `sorry`, no `native_decide`, no new axioms: `#print axioms` lines
for the headline declarations belong in `Audit.lean`, not here.
-/

import Erdos592.Assembly
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.SetTheory.Cardinal.Ordinal

open Ordinal

namespace Erdos592

namespace EM

set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

/-! ## §0. Partition-relation interface (single copy)

`OrdPart α a b` is `α → (a, b)²` for symmetric 2-colourings, in the
exact form used by `R1Stmt`.  (The night scratch carried two verbatim
copies, one per segment; this module keeps one.) -/

/-- Partition relation `α → (a, b)²` for symmetric 2-colourings:
a `0`-homogeneous set of order type exactly `a`, or a `1`-homogeneous
`b`-element finset. -/
def OrdPart (α a : Ordinal.{0}) (b : ℕ) : Prop :=
  ∀ χ : α.ToType → α.ToType → Fin 2, (∀ x y, χ x y = χ y x) →
    (∃ S : Set α.ToType, Ordinal.type (· < · : S → S → Prop) = a ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ x y = 0) ∨
    (∃ T : Finset α.ToType, T.card = b ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → χ x y = 1)

/-- R1 statement: `ω^(ω²·2m) → (ω^(ω²·m), 4)²` for every `m > 0`
(`ω ^ 2` is npow).  Proved in §1 as `R1_proved`. -/
def R1Stmt : Prop := ∀ m : ℕ, 0 < m →
  OrdPart ((ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) ^ 2 * (2 * m : ℕ)))
          ((ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) ^ 2 * (m : ℕ))) 4

/-! ## §1. R1 self-proof (Erdős–Milner step-up) -/

/-- Order type of a subset of a linear well-order. -/
noncomputable def tp {α : Type} [LinearOrder α] [WellFoundedLT α]
    (S : Set α) : Ordinal :=
  Ordinal.type (· < · : S → S → Prop)

variable {α : Type} [LinearOrder α] [WellFoundedLT α]

theorem tp_mono {S T : Set α} (h : S ⊆ T) : tp S ≤ tp T :=
  Ordinal.type_mono h

theorem add_one_le_of_lt' {a b : Ordinal} (h : a < b) : a + 1 ≤ b :=
  Order.add_one_le_of_lt h

theorem typein_lt_tp {S : Set α} (y : S) :
    Ordinal.typein (· < · : S → S → Prop) y < tp S :=
  Ordinal.typein_lt_type _ y

theorem lt_of_typein_lt {S : Set α} {a b : S}
    (h : Ordinal.typein (· < · : S → S → Prop) a
      < Ordinal.typein (· < · : S → S → Prop) b) : a < b :=
  (Ordinal.typein_lt_typein (· < · : S → S → Prop)).mp h

/-- Coordinate of an element of `o.ToType` as an ordinal `< o`. -/
noncomputable def ordOf {o : Ordinal} (t : o.ToType) : Ordinal :=
  (Ordinal.ToType.toOrd t).1

theorem ordOf_lt {o : Ordinal} (t : o.ToType) : ordOf t < o :=
  (Ordinal.ToType.toOrd t).2

theorem ordOf_lt_iff {o : Ordinal} {s t : o.ToType} :
    ordOf s < ordOf t ↔ s < t := by
  have h := (Ordinal.ToType.mk (o := o)).symm.lt_iff_lt (x := s) (y := t)
  exact h

theorem exists_ordOf_eq {o : Ordinal} {δ : Ordinal} (h : δ < o) :
    ∃ t : o.ToType, ordOf t = δ := by
  refine ⟨Ordinal.ToType.mk ⟨δ, h⟩, ?_⟩
  simp [ordOf, Ordinal.ToType.toOrd]

/-- Embedding characterisation of `δ ≤ tp S`. -/
theorem le_tp_iff {S : Set α} {δ : Ordinal} :
    δ ≤ tp S ↔ ∃ f : δ.ToType → α, StrictMono f ∧ Set.range f ⊆ S := by
  constructor
  · intro h
    have h' : Ordinal.type (· < · : δ.ToType → δ.ToType → Prop) ≤ tp S := by
      rwa [Ordinal.type_toType]
    obtain ⟨e⟩ := Ordinal.type_le_iff'.mp h'
    refine ⟨fun t => (e t).1, ?_, ?_⟩
    · intro a b hab
      have := e.map_rel_iff.mpr hab
      exact this
    · rintro _ ⟨t, rfl⟩
      exact (e t).2
  · rintro ⟨f, hf, hrange⟩
    have h' : Ordinal.type (· < · : δ.ToType → δ.ToType → Prop) ≤ tp S := by
      apply RelEmbedding.ordinal_type_le (s := (· < · : S → S → Prop))
      exact RelEmbedding.ofMonotone (fun t => ⟨f t, hrange ⟨t, rfl⟩⟩)
        (fun a b hab => hf hab)
    rwa [Ordinal.type_toType] at h'

theorem tp_univ_toType (o : Ordinal) : tp (Set.univ : Set o.ToType) = o := by
  apply le_antisymm
  · have hle : tp (Set.univ : Set o.ToType)
        ≤ Ordinal.type (· < · : o.ToType → o.ToType → Prop) := by
      apply RelEmbedding.ordinal_type_le
      exact RelEmbedding.ofMonotone Subtype.val (fun a b hab => hab)
    rwa [Ordinal.type_toType] at hle
  · exact le_tp_iff.mpr ⟨id, strictMono_id, by simp⟩

/-- A strict-monotone parametrisation with range `S` computes `tp S`. -/
theorem tp_eq_of_range {S : Set α} {δ : Ordinal} {f : δ.ToType → α}
    (hf : StrictMono f) (hrange : Set.range f = S) : tp S = δ := by
  apply le_antisymm
  · -- embedding S → δ.ToType via chosen preimages
    have hle : tp S ≤ Ordinal.type (· < · : δ.ToType → δ.ToType → Prop) := by
      apply RelEmbedding.ordinal_type_le (r := (· < · : S → S → Prop))
      refine RelEmbedding.ofMonotone
        (fun y => Classical.choose (show ∃ t, f t = y.1 from by
          have : y.1 ∈ Set.range f := hrange.symm ▸ y.2
          exact this)) ?_
      intro a b hab
      -- if chosen preimages were not increasing, f-monotonicity contradicts a < b
      by_contra hnot
      have hle' : Classical.choose (show ∃ t, f t = b.1 from by
            have : b.1 ∈ Set.range f := hrange.symm ▸ b.2
            exact this)
          ≤ Classical.choose (show ∃ t, f t = a.1 from by
            have : a.1 ∈ Set.range f := hrange.symm ▸ a.2
            exact this) := le_of_not_gt hnot
      have hspeca := Classical.choose_spec (show ∃ t, f t = a.1 from by
        have : a.1 ∈ Set.range f := hrange.symm ▸ a.2
        exact this)
      have hspecb := Classical.choose_spec (show ∃ t, f t = b.1 from by
        have : b.1 ∈ Set.range f := hrange.symm ▸ b.2
        exact this)
      rcases hle'.eq_or_lt with heq | hlt
      · have hval : a.1 = b.1 := by rw [← hspeca, ← hspecb, heq]
        have hab' : a.1 < b.1 := hab
        rw [hval] at hab'
        exact lt_irrefl _ hab'
      · have := hf hlt
        rw [hspeca, hspecb] at this
        exact absurd hab (not_lt_of_gt this)
    rwa [Ordinal.type_toType] at hle
  · exact le_tp_iff.mpr ⟨f, hf, hrange.le⟩

/-- Subset of exact order type. -/
theorem exists_subset_tp_eq {S : Set α} {δ : Ordinal} (h : δ ≤ tp S) :
    ∃ T ⊆ S, tp T = δ := by
  obtain ⟨f, hf, hrange⟩ := le_tp_iff.mp h
  exact ⟨Set.range f, hrange, tp_eq_of_range hf rfl⟩

/-- Ordered union lower bound: `κ₁ + κ₂ ≤ tp (D₁ ∪ D₂)` if `D₁ < D₂`. -/
theorem add_le_tp_union {D₁ D₂ : Set α} {κ₁ κ₂ : Ordinal}
    (hord : ∀ x ∈ D₁, ∀ y ∈ D₂, x < y)
    (h₁ : κ₁ ≤ tp D₁) (h₂ : κ₂ ≤ tp D₂) :
    κ₁ + κ₂ ≤ tp (D₁ ∪ D₂) := by
  obtain ⟨f₁, hf₁, hr₁⟩ := le_tp_iff.mp h₁
  obtain ⟨f₂, hf₂, hr₂⟩ := le_tp_iff.mp h₂
  have htype : Ordinal.type (Sum.Lex (· < · : κ₁.ToType → κ₁.ToType → Prop)
      (· < · : κ₂.ToType → κ₂.ToType → Prop)) = κ₁ + κ₂ := by
    rw [Ordinal.type_sum_lex, Ordinal.type_toType, Ordinal.type_toType]
  rw [← htype]
  apply RelEmbedding.ordinal_type_le (s := (· < · : ↥(D₁ ∪ D₂) → ↥(D₁ ∪ D₂) → Prop))
  refine RelEmbedding.ofMonotone
    (fun z => Sum.elim (fun t => ⟨f₁ t, Or.inl (hr₁ ⟨t, rfl⟩)⟩)
      (fun t => ⟨f₂ t, Or.inr (hr₂ ⟨t, rfl⟩)⟩) z) ?_
  intro a b hab
  cases hab with
  | inl h => exact hf₁ h
  | sep a b => exact hord _ (hr₁ ⟨a, rfl⟩) _ (hr₂ ⟨b, rfl⟩)
  | inr h => exact hf₂ h

/-- Product lower bound for an ordered family of sets each of type `≥ δ`. -/
theorem mul_le_tp_biUnion {ι : Type} [LinearOrder ι] [WellFoundedLT ι]
    {D : ι → Set α} {I0 : Set ι} {δ : Ordinal}
    (hord : ∀ i ∈ I0, ∀ j ∈ I0, i < j → ∀ x ∈ D i, ∀ y ∈ D j, x < y)
    (hD : ∀ i ∈ I0, δ ≤ tp (D i)) :
    δ * tp I0 ≤ tp (⋃ i ∈ I0, D i) := by
  classical
  have hex : ∀ i : I0, ∃ f : δ.ToType → α, StrictMono f ∧ Set.range f ⊆ D i.1 :=
    fun i => le_tp_iff.mp (hD i.1 i.2)
  choose F hFmono hFrange using hex
  have htype : Ordinal.type (Prod.Lex (· < · : I0 → I0 → Prop)
      (· < · : δ.ToType → δ.ToType → Prop)) = δ * tp I0 := by
    rw [Ordinal.type_prod_lex, Ordinal.type_toType]
    rfl
  rw [← htype]
  apply RelEmbedding.ordinal_type_le
    (s := (· < · : ↥(⋃ i ∈ I0, D i) → ↥(⋃ i ∈ I0, D i) → Prop))
  refine RelEmbedding.ofMonotone
    (fun p => ⟨F p.1 p.2, Set.mem_biUnion p.1.2 (hFrange p.1 ⟨p.2, rfl⟩)⟩) ?_
  intro a b hab
  rcases Prod.lex_iff.mp hab with h | ⟨heq, h⟩
  · exact hord a.1.1 a.1.2 b.1.1 b.1.2 h _ (hFrange a.1 ⟨a.2, rfl⟩)
      _ (hFrange b.1 ⟨b.2, rfl⟩)
  · rw [heq]
    exact hFmono b.1 h

/-- Cut a set at order-type `κ`: initial piece of type `κ`, tail of
type `tp S - κ`, ordered. -/
theorem exists_cut {S : Set α} {κ : Ordinal} (hκ : κ ≤ tp S) :
    ∃ D1 D2 : Set α, D1 ∪ D2 = S ∧ D1 ⊆ S ∧ D2 ⊆ S ∧
      (∀ x ∈ D1, ∀ y ∈ D2, x < y) ∧ tp D1 = κ ∧ tp D2 = tp S - κ := by
  classical
  -- parametrisations of the two pieces via enum of S
  set e : (δ : Ordinal) → δ < tp S → S :=
    fun δ hδ => Ordinal.enum (· < · : S → S → Prop) ⟨δ, hδ⟩ with he
  have he_typein : ∀ (δ : Ordinal) (hδ : δ < tp S),
      Ordinal.typein (· < · : S → S → Prop) (e δ hδ) = δ :=
    fun δ hδ => Ordinal.typein_enum _ _
  set f : κ.ToType → α :=
    fun t => (e (ordOf t) (lt_of_lt_of_le (ordOf_lt t) hκ)).1 with hf
  set g : (tp S - κ).ToType → α :=
    fun t => (e (κ + ordOf t) (by
      have h1 : κ + ordOf t < κ + (tp S - κ) :=
        (by gcongr; exact ordOf_lt t)
      rwa [Ordinal.add_sub_cancel_of_le hκ] at h1)).1 with hg
  have hf_mono : StrictMono f := by
    intro a b hab
    have hlt : ordOf a < ordOf b := ordOf_lt_iff.mpr hab
    have := lt_of_typein_lt (S := S)
      (a := e (ordOf a) (lt_of_lt_of_le (ordOf_lt a) hκ))
      (b := e (ordOf b) (lt_of_lt_of_le (ordOf_lt b) hκ))
      (by rw [he_typein, he_typein]; exact hlt)
    exact this
  have hbound_g : ∀ t : (tp S - κ).ToType, κ + ordOf t < tp S := by
    intro t
    have h1 : κ + ordOf t < κ + (tp S - κ) := by
      gcongr; exact ordOf_lt t
    rwa [Ordinal.add_sub_cancel_of_le hκ] at h1
  have hg_mono : StrictMono g := by
    intro a b hab
    have hlt : κ + ordOf a < κ + ordOf b := by
      gcongr; exact ordOf_lt_iff.mpr hab
    have := lt_of_typein_lt (S := S)
      (a := e (κ + ordOf a) (hbound_g a))
      (b := e (κ + ordOf b) (hbound_g b))
      (by rw [he_typein, he_typein]; exact hlt)
    exact this
  have hmem_f : ∀ x : α, x ∈ Set.range f ↔
      ∃ h : x ∈ S, Ordinal.typein (· < · : S → S → Prop) ⟨x, h⟩ < κ := by
    intro x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(e (ordOf t) _).2, ?_⟩
      have : (⟨(e (ordOf t) (lt_of_lt_of_le (ordOf_lt t) hκ)).1,
          (e (ordOf t) (lt_of_lt_of_le (ordOf_lt t) hκ)).2⟩ : S)
          = e (ordOf t) (lt_of_lt_of_le (ordOf_lt t) hκ) := Subtype.ext rfl
      rw [this, he_typein]
      exact ordOf_lt t
    · rintro ⟨h, hlt⟩
      obtain ⟨t, ht⟩ := exists_ordOf_eq hlt
      refine ⟨t, ?_⟩
      have htypein : Ordinal.typein (· < · : S → S → Prop)
          (e (ordOf t) (lt_of_lt_of_le (ordOf_lt t) hκ))
          = Ordinal.typein (· < · : S → S → Prop) ⟨x, h⟩ := by
        rw [he_typein, ht]
      have heq := Ordinal.typein_injective _ htypein
      rw [hf]
      simp only []
      rw [heq]
  have hmem_g : ∀ x : α, x ∈ Set.range g ↔
      ∃ h : x ∈ S, κ ≤ Ordinal.typein (· < · : S → S → Prop) ⟨x, h⟩ := by
    intro x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(e (κ + ordOf t) _).2, ?_⟩
      have hsub : (⟨(e (κ + ordOf t) (by
            have h1 : κ + ordOf t < κ + (tp S - κ) :=
              (by gcongr; exact ordOf_lt t)
            rwa [Ordinal.add_sub_cancel_of_le hκ] at h1)).1,
          (e (κ + ordOf t) (by
            have h1 : κ + ordOf t < κ + (tp S - κ) :=
              (by gcongr; exact ordOf_lt t)
            rwa [Ordinal.add_sub_cancel_of_le hκ] at h1)).2⟩ : S)
          = e (κ + ordOf t) (by
            have h1 : κ + ordOf t < κ + (tp S - κ) :=
              (by gcongr; exact ordOf_lt t)
            rwa [Ordinal.add_sub_cancel_of_le hκ] at h1) := Subtype.ext rfl
      rw [hsub, he_typein]
      exact le_self_add
    · rintro ⟨h, hle⟩
      have hlt : Ordinal.typein (· < · : S → S → Prop) ⟨x, h⟩ - κ < tp S - κ := by
        rw [Ordinal.sub_lt_of_le hle, Ordinal.add_sub_cancel_of_le hκ]
        exact typein_lt_tp _
      obtain ⟨t, ht⟩ := exists_ordOf_eq hlt
      refine ⟨t, ?_⟩
      have htypein : Ordinal.typein (· < · : S → S → Prop)
          (e (κ + ordOf t) (by
            have h1 : κ + ordOf t < κ + (tp S - κ) :=
              (by gcongr; exact ordOf_lt t)
            rwa [Ordinal.add_sub_cancel_of_le hκ] at h1))
          = Ordinal.typein (· < · : S → S → Prop) ⟨x, h⟩ := by
        rw [he_typein, ht, Ordinal.add_sub_cancel_of_le hle]
      have heq := Ordinal.typein_injective _ htypein
      rw [hg]
      simp only []
      rw [heq]
  refine ⟨Set.range f, Set.range g, ?_, ?_, ?_, ?_,
    tp_eq_of_range hf_mono rfl, tp_eq_of_range hg_mono rfl⟩
  · ext x
    simp only [Set.mem_union]
    constructor
    · rintro (h | h)
      · exact ((hmem_f x).mp h).choose
      · exact ((hmem_g x).mp h).choose
    · intro hx
      by_cases hlt : Ordinal.typein (· < · : S → S → Prop) ⟨x, hx⟩ < κ
      · exact Or.inl ((hmem_f x).mpr ⟨hx, hlt⟩)
      · exact Or.inr ((hmem_g x).mpr ⟨hx, le_of_not_gt hlt⟩)
  · intro x hx
    exact ((hmem_f x).mp hx).choose
  · intro x hx
    exact ((hmem_g x).mp hx).choose
  · intro x hx y hy
    obtain ⟨hxS, hxlt⟩ := (hmem_f x).mp hx
    obtain ⟨hyS, hyle⟩ := (hmem_g y).mp hy
    have hlt : Ordinal.typein (· < · : S → S → Prop) ⟨x, hxS⟩
        < Ordinal.typein (· < · : S → S → Prop) ⟨y, hyS⟩ :=
      lt_of_lt_of_le hxlt hyle
    exact lt_of_typein_lt hlt

/-- Block decomposition: a set of type `δ * θ` splits into `θ` ordered
blocks of type `δ` covering it. -/
theorem exists_blocks {S : Set α} {δ θ : Ordinal} (hS : tp S = δ * θ) :
    ∃ D : θ.ToType → Set α,
      (∀ i, tp (D i) = δ) ∧ (∀ i, D i ⊆ S) ∧
      (∀ i j, i < j → ∀ x ∈ D i, ∀ y ∈ D j, x < y) ∧
      (∀ x ∈ S, ∃ i, x ∈ D i) := by
  classical
  set e : (γ : Ordinal) → γ < tp S → S :=
    fun γ hγ => Ordinal.enum (· < · : S → S → Prop) ⟨γ, hγ⟩ with he
  have he_typein : ∀ (γ : Ordinal) (hγ : γ < tp S),
      Ordinal.typein (· < · : S → S → Prop) (e γ hγ) = γ :=
    fun γ hγ => Ordinal.typein_enum _ _
  have hbound : ∀ (i : θ.ToType) (t : δ.ToType),
      δ * ordOf i + ordOf t < tp S := by
    intro i t
    rw [hS]
    calc δ * ordOf i + ordOf t < δ * ordOf i + δ :=
          (by gcongr; exact ordOf_lt t)
      _ = δ * (ordOf i + 1) := by rw [mul_add_one]
      _ ≤ δ * θ := by
          gcongr
          exact add_one_le_of_lt' (ordOf_lt i)
  set F : θ.ToType → δ.ToType → α :=
    fun i t => (e (δ * ordOf i + ordOf t) (hbound i t)).1 with hF
  have hF_mono : ∀ i, StrictMono (F i) := by
    intro i a b hab
    have hlt : δ * ordOf i + ordOf a < δ * ordOf i + ordOf b :=
      (by gcongr; exact ordOf_lt_iff.mpr hab)
    have := lt_of_typein_lt (S := S)
      (a := e (δ * ordOf i + ordOf a) (hbound i a))
      (b := e (δ * ordOf i + ordOf b) (hbound i b))
      (by rw [he_typein, he_typein]; exact hlt)
    exact this
  refine ⟨fun i => Set.range (F i), fun i => tp_eq_of_range (hF_mono i) rfl,
    ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨t, rfl⟩ := hx
    exact (e (δ * ordOf i + ordOf t) (hbound i t)).2
  · intro i j hij x hx y hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    have hlt : δ * ordOf i + ordOf a < δ * ordOf j + ordOf b := by
      calc δ * ordOf i + ordOf a < δ * ordOf i + δ :=
            (by gcongr; exact ordOf_lt a)
        _ = δ * (ordOf i + 1) := by rw [mul_add_one]
        _ ≤ δ * ordOf j := by
            gcongr
            exact add_one_le_of_lt' (ordOf_lt_iff.mpr hij)
        _ ≤ δ * ordOf j + ordOf b := le_self_add
    have := lt_of_typein_lt (S := S)
      (a := e (δ * ordOf i + ordOf a) (hbound i a))
      (b := e (δ * ordOf j + ordOf b) (hbound j b))
      (by rw [he_typein, he_typein]; exact hlt)
    exact this
  · intro x hxS
    -- divide typein x by δ
    by_cases hδ : δ = 0
    · exfalso
      have hlt := typein_lt_tp (S := S) ⟨x, hxS⟩
      rw [hS, hδ] at hlt
      simp at hlt
    · set γ := Ordinal.typein (· < · : S → S → Prop) ⟨x, hxS⟩ with hγ
      have hγlt : γ < δ * θ := by
        have hlt := typein_lt_tp (S := S) ⟨x, hxS⟩
        rw [hS] at hlt
        exact hlt
      have hq : γ / δ < θ := by
        by_contra hnot
        have hle : δ * θ ≤ δ * (γ / δ) :=
          (by gcongr; exact le_of_not_gt hnot)
        have hle2 : δ * (γ / δ) ≤ γ := Ordinal.mul_div_le γ δ
        exact absurd hγlt (not_lt_of_ge (hle.trans hle2))
      have hr : γ % δ < δ := Ordinal.mod_lt γ hδ
      obtain ⟨i, hi⟩ := exists_ordOf_eq hq
      obtain ⟨t, ht⟩ := exists_ordOf_eq hr
      refine ⟨i, t, ?_⟩
      have htypein : Ordinal.typein (· < · : S → S → Prop)
          (e (δ * ordOf i + ordOf t) (hbound i t))
          = Ordinal.typein (· < · : S → S → Prop) ⟨x, hxS⟩ := by
        rw [he_typein, hi, ht]
        rw [← hγ]; exact Ordinal.div_add_mod γ δ
      have heq := Ordinal.typein_injective _ htypein
      show F i t = x
      rw [hF]
      simp only []
      rw [heq]

/-- Strong indecomposability of an ordinal `κ`. -/
def SI (κ : Ordinal) : Prop :=
  ∀ {α : Type} [LinearOrder α] [WellFoundedLT α] (A B C : Set α),
    A = B ∪ C → tp A = κ → tp B = κ ∨ tp C = κ

theorem tp_le_of_union {A B C : Set α} {κ : Ordinal}
    (h : A = B ∪ C) (hA : tp A = κ) : tp B ≤ κ ∧ tp C ≤ κ := by
  constructor
  · have := tp_mono (S := B) (T := A) (by rw [h]; exact Set.subset_union_left)
    rwa [hA] at this
  · have := tp_mono (S := C) (T := A) (by rw [h]; exact Set.subset_union_right)
    rwa [hA] at this

/-- Chosen element of `o.ToType` with given coordinate. -/
noncomputable def toTypeOf {o δ : Ordinal} (h : δ < o) : o.ToType :=
  Classical.choose (exists_ordOf_eq h)

theorem ordOf_toTypeOf {o δ : Ordinal} (h : δ < o) :
    ordOf (toTypeOf h) = δ :=
  Classical.choose_spec (exists_ordOf_eq h)

theorem tp_empty : tp (∅ : Set α) = 0 := by
  apply tp_eq_of_range (δ := 0)
    (f := fun t => absurd (ordOf_lt t) (by simp))
  · intro a b _
    exact absurd (ordOf_lt a) (by simp)
  · ext x
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨t, -⟩
    exact absurd (ordOf_lt t) (by simp)

theorem tp_singleton (x : α) : tp ({x} : Set α) = 1 := by
  apply tp_eq_of_range (δ := 1) (f := fun _ => x)
  · intro a b hab
    have h1 : ordOf a < ordOf b := ordOf_lt_iff.mpr hab
    have h2 : ordOf b < 1 := ordOf_lt b
    have h3 : ordOf a < 1 := lt_trans h1 h2
    rw [Order.lt_one_iff] at h2 h3
    rw [h2, h3] at h1
    exact absurd h1 (lt_irrefl _)
  · ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, rfl⟩; rfl
    · intro hy
      exact ⟨toTypeOf (zero_lt_one), hy.symm⟩

theorem SI_one : SI 1 := by
  intro α _ _ A B C h hA
  obtain ⟨hB, hC⟩ := tp_le_of_union h hA
  -- A is nonempty since tp A = 1 ≠ 0
  have hAne : A.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, tp_empty] at hA
    exact one_ne_zero hA.symm
  obtain ⟨x, hxA⟩ := hAne
  rw [h] at hxA
  rcases hxA with hxB | hxC
  · left
    apply le_antisymm hB
    have := tp_mono (S := ({x} : Set α)) (T := B) (Set.singleton_subset_iff.mpr hxB)
    rwa [tp_singleton] at this
  · right
    apply le_antisymm hC
    have := tp_mono (S := ({x} : Set α)) (T := C) (Set.singleton_subset_iff.mpr hxC)
    rwa [tp_singleton] at this

/-- Rank of `x` inside `S`. -/
noncomputable def rank (S : Set α) (x : α) : Ordinal :=
  tp {y | y ∈ S ∧ y < x}

theorem rank_le (S : Set α) (x : α) : rank S x ≤ tp S :=
  tp_mono (fun y hy => hy.1)

theorem rank_mono (S : Set α) {x y : α} (h : x ≤ y) :
    rank S x ≤ rank S y :=
  tp_mono (fun z hz => ⟨hz.1, lt_of_lt_of_le hz.2 h⟩)

theorem typein_eq_tp_inter_Iio {S : Set α} {x : α} (hx : x ∈ S) :
    Ordinal.typein (· < · : S → S → Prop) ⟨x, hx⟩ = tp (S ∩ Set.Iio x) := by
  rw [← Ordinal.type_subrel]
  apply RelIso.ordinalType_congr
  exact {
    toFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
    invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
    left_inv := fun y => Subtype.ext (Subtype.ext rfl)
    right_inv := fun y => Subtype.ext rfl
    map_rel_iff' := Iff.rfl }

theorem rank_lt_of_mem {S : Set α} {x y : α} (hx : x ∈ S) (hxy : x < y) :
    rank S x < rank S y := by
  have h1 : rank S x
      = Ordinal.typein (· < · : {z | z ∈ S ∧ z < y} → {z | z ∈ S ∧ z < y} → Prop)
          ⟨x, hx, hxy⟩ := by
    rw [typein_eq_tp_inter_Iio]
    show tp {z | z ∈ S ∧ z < x} = tp ({z | z ∈ S ∧ z < y} ∩ Set.Iio x)
    congr 1
    ext z
    constructor
    · intro hz; exact ⟨⟨hz.1, lt_trans hz.2 hxy⟩, hz.2⟩
    · intro hz; exact ⟨hz.1.1, hz.2⟩
  rw [h1]
  exact typein_lt_tp _

/-- Product-form union bound (rank-pair embedding). -/
theorem tp_le_mul_succ_of_union {A B C : Set α} (h : A = B ∪ C) :
    tp A ≤ (tp C + 1) * (tp B + 1) := by
  classical
  have htype : Ordinal.type (Prod.Lex (· < · : (tp B + 1).ToType → (tp B + 1).ToType → Prop)
      (· < · : (tp C + 1).ToType → (tp C + 1).ToType → Prop))
      = (tp C + 1) * (tp B + 1) := by
    rw [Ordinal.type_prod_lex, Ordinal.type_toType, Ordinal.type_toType]
  rw [← htype]
  apply RelEmbedding.ordinal_type_le (r := (· < · : A → A → Prop))
    (s := Prod.Lex (· < · : (tp B + 1).ToType → (tp B + 1).ToType → Prop)
      (· < · : (tp C + 1).ToType → (tp C + 1).ToType → Prop))
  refine RelEmbedding.ofMonotone
    (fun x => (toTypeOf (lt_of_le_of_lt (rank_le B x.1) (lt_add_one _)),
      toTypeOf (lt_of_le_of_lt (rank_le C x.1) (lt_add_one _)))) ?_
  intro x y hxy
  have hxy' : x.1 < y.1 := hxy
  have hxA : x.1 ∈ B ∪ C := h.symm ▸ x.2
  rw [Prod.lex_iff]
  rcases hxA with hxB | hxC
  · left
    rw [← ordOf_lt_iff, ordOf_toTypeOf, ordOf_toTypeOf]
    exact rank_lt_of_mem hxB hxy'
  · rcases lt_or_eq_of_le (rank_mono B hxy'.le) with hlt | heq
    · left
      rw [← ordOf_lt_iff, ordOf_toTypeOf, ordOf_toTypeOf]
      exact hlt
    · right
      constructor
      · -- coordinates equal since ordOf equal
        by_contra hne
        rcases lt_trichotomy (toTypeOf (lt_of_le_of_lt (rank_le B x.1) (lt_add_one _)))
            (toTypeOf (lt_of_le_of_lt (rank_le B y.1) (lt_add_one _))) with hlt | heq2 | hgt
        · rw [← ordOf_lt_iff, ordOf_toTypeOf, ordOf_toTypeOf] at hlt
          exact absurd heq (ne_of_lt hlt)
        · exact hne heq2
        · rw [← ordOf_lt_iff, ordOf_toTypeOf, ordOf_toTypeOf] at hgt
          exact absurd heq.symm (ne_of_lt hgt)
      · rw [← ordOf_lt_iff, ordOf_toTypeOf, ordOf_toTypeOf]
        exact rank_lt_of_mem hxC hxy'

theorem SI_omega : SI ω := by
  intro α _ _ A B C h hA
  obtain ⟨hB, hC⟩ := tp_le_of_union h hA
  by_cases hBeq : tp B = ω
  · exact Or.inl hBeq
  by_cases hCeq : tp C = ω
  · exact Or.inr hCeq
  exfalso
  have hBlt : tp B < ω := lt_of_le_of_ne hB hBeq
  have hClt : tp C < ω := lt_of_le_of_ne hC hCeq
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hBlt
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hClt
  have hbound := tp_le_mul_succ_of_union h
  rw [hA, hn, hm] at hbound
  have hfin : ((m : Ordinal) + 1) * ((n : Ordinal) + 1) < ω := by
    have : ((m : Ordinal) + 1) * ((n : Ordinal) + 1)
        = (((m + 1) * (n + 1) : ℕ) : Ordinal) := by push_cast; ring
    rw [this]
    exact Ordinal.natCast_lt_omega0 _
  exact absurd hbound (not_le_of_gt hfin)

/-- SI is closed under ordinal multiplication (block decomposition). -/
theorem SI_mul {δ θ : Ordinal} (hδ : SI δ) (hθ : SI θ) : SI (δ * θ) := by
  intro α _ _ A B C h hA
  obtain ⟨hB, hC⟩ := tp_le_of_union h hA
  obtain ⟨D, hDtp, hDsub, hDord, hDcover⟩ := exists_blocks hA
  -- each block: B-part or C-part full
  have hblock : ∀ i : θ.ToType, tp (B ∩ D i) = δ ∨ tp (C ∩ D i) = δ := by
    intro i
    apply hδ (D i) (B ∩ D i) (C ∩ D i) _ (hDtp i)
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union]
    constructor
    · intro hx
      have hxA : x ∈ A := hDsub i hx
      rw [h] at hxA
      rcases hxA with hxB | hxC
      · exact Or.inl ⟨hxB, hx⟩
      · exact Or.inr ⟨hxC, hx⟩
    · rintro (⟨-, hx⟩ | ⟨-, hx⟩) <;> exact hx
  set IB : Set θ.ToType := {i | tp (B ∩ D i) = δ} with hIB
  set IC : Set θ.ToType := {i | tp (C ∩ D i) = δ} with hIC
  have hcover : (Set.univ : Set θ.ToType) = IB ∪ IC := by
    ext i
    simp only [Set.mem_univ, Set.mem_union, hIB, hIC, Set.mem_setOf_eq, true_iff]
    exact hblock i
  rcases hθ Set.univ IB IC hcover (tp_univ_toType θ) with hIBtp | hICtp
  · left
    apply le_antisymm hB
    calc δ * θ = δ * tp IB := by rw [hIBtp]
      _ ≤ tp (⋃ i ∈ IB, B ∩ D i) := by
          apply mul_le_tp_biUnion
          · intro i _ j _ hij x hx y hy
            exact hDord i j hij x hx.2 y hy.2
          · intro i hi
            exact le_of_eq hi.symm
      _ ≤ tp B := tp_mono (by
          intro x hx
          simp only [Set.mem_iUnion] at hx
          obtain ⟨i, hi, hx⟩ := hx
          exact hx.1)
  · right
    apply le_antisymm hC
    calc δ * θ = δ * tp IC := by rw [hICtp]
      _ ≤ tp (⋃ i ∈ IC, C ∩ D i) := by
          apply mul_le_tp_biUnion
          · intro i _ j _ hij x hx y hy
            exact hDord i j hij x hx.2 y hy.2
          · intro i hi
            exact le_of_eq hi.symm
      _ ≤ tp C := tp_mono (by
          intro x hx
          simp only [Set.mem_iUnion] at hx
          obtain ⟨i, hi, hx⟩ := hx
          exact hx.1)

/-- Every `ω^e` is strongly indecomposable. -/
theorem SI_opow (e : Ordinal) : SI (ω ^ e) := by
  induction e using Ordinal.lt_wf.induction with
  | _ e IH =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit e with rfl | ⟨f, rfl⟩ | hlim
    · rw [Ordinal.opow_zero]; exact SI_one
    · have h : ω ^ (Order.succ f) = ω ^ f * ω := by
        rw [Order.succ_eq_add_one, Ordinal.opow_add_one]
      rw [h]
      have hlt : f < Order.succ f := by
        rw [Order.succ_eq_add_one]; exact lt_add_one f
      show SI (ω ^ f * ω)
      exact SI_mul (IH f hlt) SI_omega
    · intro α _ _ A B C h hA
      obtain ⟨hB, hC⟩ := tp_le_of_union h hA
      by_cases hBeq : tp B = ω ^ e
      · exact Or.inl hBeq
      by_cases hCeq : tp C = ω ^ e
      · exact Or.inr hCeq
      exfalso
      have he0 : e ≠ 0 := by
        intro he
        rw [he] at hlim
        exact hlim.ne_bot rfl
      have hBlt : tp B < ω ^ e := lt_of_le_of_ne hB hBeq
      have hClt : tp C < ω ^ e := lt_of_le_of_ne hC hCeq
      obtain ⟨c, hc, n, hn⟩ := (Ordinal.lt_omega0_opow he0).mp hBlt
      obtain ⟨d, hd, m, hm⟩ := (Ordinal.lt_omega0_opow he0).mp hClt
      have hB' : tp B < ω ^ (c + 1) :=
        hn.trans (Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 n)
          (lt_add_one c))
      have hC' : tp C < ω ^ (d + 1) :=
        hm.trans (Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 m)
          (lt_add_one d))
      have hc1 : c + 1 < e := by
        have := hlim.succ_lt hc
        rwa [Order.succ_eq_add_one] at this
      have hd1 : d + 1 < e := by
        have := hlim.succ_lt hd
        rwa [Order.succ_eq_add_one] at this
      set f := max (c + 1) (d + 1) with hf
      have hfe : f < e := max_lt hc1 hd1
      have hBf : tp B < ω ^ f :=
        lt_of_lt_of_le hB' (Ordinal.opow_le_opow_right Ordinal.omega0_pos (le_max_left _ _))
      have hCf : tp C < ω ^ f :=
        lt_of_lt_of_le hC' (Ordinal.opow_le_opow_right Ordinal.omega0_pos (le_max_right _ _))
      obtain ⟨U, hUA, hUtp⟩ := exists_subset_tp_eq (S := A) (δ := ω ^ f) (by
        rw [hA]
        exact Ordinal.opow_le_opow_right Ordinal.omega0_pos hfe.le)
      have hUcover : U = (U ∩ B) ∪ (U ∩ C) := by
        ext x
        simp only [Set.mem_union, Set.mem_inter_iff]
        constructor
        · intro hx
          have hxA : x ∈ A := hUA hx
          rw [h] at hxA
          rcases hxA with hxB | hxC
          · exact Or.inl ⟨hx, hxB⟩
          · exact Or.inr ⟨hx, hxC⟩
        · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
      rcases IH f hfe U (U ∩ B) (U ∩ C) hUcover hUtp with hUB | hUC
      · have := tp_mono (S := U ∩ B) (T := B) Set.inter_subset_right
        rw [hUB] at this
        exact absurd this (not_le_of_gt hBf)
      · have := tp_mono (S := U ∩ C) (T := C) Set.inter_subset_right
        rw [hUC] at this
        exact absurd this (not_le_of_gt hCf)

/-- Finite-union bound from SI: union of two sets of type `< κ` has
type `< κ` when `κ` is strongly indecomposable. -/
theorem tp_union_lt_of_SI {κ : Ordinal} (hκ : SI κ) {S T : Set α}
    (hS : tp S < κ) (hT : tp T < κ) : tp (S ∪ T) < κ := by
  by_contra hnot
  obtain ⟨U, hUsub, hUtp⟩ := exists_subset_tp_eq (le_of_not_gt hnot)
  have hUcover : U = (U ∩ S) ∪ (U ∩ T) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff]
    constructor
    · intro hx
      rcases hUsub hx with hxS | hxT
      · exact Or.inl ⟨hx, hxS⟩
      · exact Or.inr ⟨hx, hxT⟩
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
  rcases hκ U (U ∩ S) (U ∩ T) hUcover hUtp with hUS | hUT
  · have := tp_mono (S := U ∩ S) (T := S) Set.inter_subset_right
    rw [hUS] at this
    exact absurd this (not_le_of_gt hS)
  · have := tp_mono (S := U ∩ T) (T := T) Set.inter_subset_right
    rw [hUT] at this
    exact absurd this (not_le_of_gt hT)

theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

theorem ordOf_injective {o : Ordinal} : Function.Injective (ordOf (o := o)) := by
  intro s t h
  rcases lt_trichotomy s t with hlt | heq | hgt
  · rw [← ordOf_lt_iff] at hlt
    rw [h] at hlt
    exact absurd hlt (lt_irrefl _)
  · exact heq
  · rw [← ordOf_lt_iff] at hgt
    rw [h] at hgt
    exact absurd hgt (lt_irrefl _)

theorem tp_Iio_toType {o : Ordinal} (f : o.ToType) :
    tp (Set.Iio f) = ordOf f := by
  apply tp_eq_of_range (δ := ordOf f)
    (f := fun t => toTypeOf (lt_trans (ordOf_lt t) (ordOf_lt f)))
  · intro a b hab
    rw [← ordOf_lt_iff, ordOf_toTypeOf, ordOf_toTypeOf]
    exact ordOf_lt_iff.mpr hab
  · ext y
    simp only [Set.mem_range, Set.mem_Iio]
    constructor
    · rintro ⟨t, rfl⟩
      rw [← ordOf_lt_iff, ordOf_toTypeOf]
      exact ordOf_lt t
    · intro hy
      have hlt : ordOf y < ordOf f := ordOf_lt_iff.mpr hy
      refine ⟨toTypeOf hlt, ?_⟩
      apply ordOf_injective
      rw [ordOf_toTypeOf, ordOf_toTypeOf]

/-- `0`-neighbours of `x`. -/
def K0 {β : Type} (χ : β → β → Fin 2) (x : β) : Set β :=
  {y | y ≠ x ∧ χ x y = 0}

/-- `1`-neighbours of `x`. -/
def K1 {β : Type} (χ : β → β → Fin 2) (x : β) : Set β :=
  {y | y ≠ x ∧ χ x y = 1}

/-- `M(x)` from Erdős–Milner claim (9), relative to index set `D`. -/
def Mset {ξ : Ordinal} (χ : (ξ * ξ).ToType → (ξ * ξ).ToType → Fin 2)
    (Fam : ξ.ToType → Set (ξ * ξ).ToType) (D : Set ξ.ToType)
    (x : (ξ * ξ).ToType) : Set ξ.ToType :=
  {ν ∈ D | ξ ≤ tp (K0 χ x ∩ Fam ν)}

section StepUp

variable {ξ : Ordinal} (hξSI : SI ξ) (hξ1 : 1 < ξ)
  {χ : (ξ * ξ).ToType → (ξ * ξ).ToType → Fin 2}
  (hχsymm : ∀ a b, χ a b = χ b a)
  (hNoClique : ¬ ∃ T : Finset (ξ * ξ).ToType, T.card = 4 ∧
    ∀ a ∈ T, ∀ b ∈ T, a ≠ b → χ a b = 1)
  (hNoHom : ¬ ∃ S : Set (ξ * ξ).ToType, tp S = ξ ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → χ a b = 0)

include hξSI hξ1 hχsymm hNoClique hNoHom in
/-- Claim (8): every set of type `≥ ξ` contains a `1`-pair. -/
theorem claim8 {A : Set (ξ * ξ).ToType} (hA : ξ ≤ tp A) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ χ x y = 1 := by
  by_cases hex : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ χ x y = 1
  · exact hex
  · exfalso
    push_neg at hex
    obtain ⟨U, hUA, hUtp⟩ := exists_subset_tp_eq hA
    apply hNoHom
    refine ⟨U, hUtp, ?_⟩
    intro a ha b hb hab
    have hne : χ a b ≠ 1 := hex a (hUA ha) b (hUA hb) hab
    rcases fin2_eq_zero_or_one (χ a b) with h0 | h1
    · exact h0
    · exact absurd h1 hne

include hξSI hξ1 hχsymm hNoClique hNoHom in
/-- Claim (9), strongly-indecomposable index set case `tp D = ω^e`. -/
theorem claim9_SI {e : Ordinal} {D : Set ξ.ToType} (hD : tp D = ω ^ e)
    {Fam : ξ.ToType → Set (ξ * ξ).ToType}
    (hFam : ∀ ν ∈ D, tp (Fam ν) = ξ)
    {A : Set (ξ * ξ).ToType} (hA : tp A = ξ) :
    ξ ≤ tp {x ∈ A | tp D ≤ tp (Mset χ Fam D x)} := by
  by_contra hnot
  have hgood : tp {x ∈ A | tp D ≤ tp (Mset χ Fam D x)} < ξ :=
    lt_of_not_ge hnot
  set Bad : Set (ξ * ξ).ToType := {x ∈ A | tp (Mset χ Fam D x) < tp D} with hBad
  have hcover : A = {x ∈ A | tp D ≤ tp (Mset χ Fam D x)} ∪ Bad := by
    ext x
    simp only [Set.mem_union, hBad, Set.mem_setOf_eq]
    constructor
    · intro hx
      by_cases hle : tp D ≤ tp (Mset χ Fam D x)
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr ⟨hx, lt_of_not_ge hle⟩
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
  have hBadTp : tp Bad = ξ := by
    rcases hξSI A _ Bad hcover hA with h | h
    · rw [h] at hgood
      exact absurd hgood (lt_irrefl _)
    · exact h
  obtain ⟨x1, hx1Bad, x2, hx2Bad, hx12, hχ12⟩ :=
    claim8 hξSI hξ1 hχsymm hNoClique hNoHom (le_of_eq hBadTp.symm)
  have hx1A : x1 ∈ A := hx1Bad.1
  have hx2A : x2 ∈ A := hx2Bad.1
  have hM1 : tp (Mset χ Fam D x1) < ω ^ e := hD ▸ hx1Bad.2
  have hM2 : tp (Mset χ Fam D x2) < ω ^ e := hD ▸ hx2Bad.2
  have hunion : tp (Mset χ Fam D x1 ∪ Mset χ Fam D x2) < ω ^ e :=
    tp_union_lt_of_SI (SI_opow e) hM1 hM2
  -- some index ν ∈ D outside both M(xᵢ)
  have hexν : ∃ ν ∈ D, ν ∉ Mset χ Fam D x1 ∧ ν ∉ Mset χ Fam D x2 := by
    by_contra hnone
    push_neg at hnone
    have hsub : D ⊆ Mset χ Fam D x1 ∪ Mset χ Fam D x2 := by
      intro ν hν
      by_cases h1 : ν ∈ Mset χ Fam D x1
      · exact Or.inl h1
      · exact Or.inr (hnone ν hν h1)
    have := tp_mono hsub
    rw [hD] at this
    exact absurd this (not_le_of_gt hunion)
  obtain ⟨ν, hνD, hν1, hν2⟩ := hexν
  have hK01 : tp (K0 χ x1 ∩ Fam ν) < ξ := by
    by_contra hnot
    exact hν1 ⟨hνD, le_of_not_gt hnot⟩
  have hK02 : tp (K0 χ x2 ∩ Fam ν) < ξ := by
    by_contra hnot
    exact hν2 ⟨hνD, le_of_not_gt hnot⟩
  set W : Set (ξ * ξ).ToType := K1 χ x1 ∩ K1 χ x2 ∩ Fam ν with hW
  have hWtp : ξ ≤ tp W := by
    by_contra hnot
    have hWlt : tp W < ξ := lt_of_not_ge hnot
    have hsing1 : tp ({x1} : Set (ξ * ξ).ToType) < ξ := by
      rw [tp_singleton]; exact hξ1
    have hsing2 : tp ({x2} : Set (ξ * ξ).ToType) < ξ := by
      rw [tp_singleton]; exact hξ1
    have hunion2 : tp ((K0 χ x1 ∩ Fam ν) ∪ (K0 χ x2 ∩ Fam ν) ∪ W
        ∪ {x1} ∪ {x2}) < ξ := by
      apply tp_union_lt_of_SI hξSI _ hsing2
      apply tp_union_lt_of_SI hξSI _ hsing1
      apply tp_union_lt_of_SI hξSI _ hWlt
      exact tp_union_lt_of_SI hξSI hK01 hK02
    have hsub : Fam ν ⊆ (K0 χ x1 ∩ Fam ν) ∪ (K0 χ x2 ∩ Fam ν) ∪ W
        ∪ {x1} ∪ {x2} := by
      intro y hy
      by_cases hy1 : y = x1
      · simp [hy1]
      by_cases hy2 : y = x2
      · simp [hy2]
      rcases fin2_eq_zero_or_one (χ x1 y) with h0 | h1
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hy1, h0⟩, hy⟩)))
      rcases fin2_eq_zero_or_one (χ x2 y) with h0' | h1'
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hy2, h0'⟩, hy⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨⟨hy1, h1⟩, ⟨hy2, h1'⟩⟩, hy⟩))
    have := tp_mono hsub
    rw [hFam ν hνD] at this
    exact absurd this (not_le_of_gt hunion2)
  obtain ⟨y1, hy1W, y2, hy2W, hy12, hχy⟩ := claim8 hξSI hξ1 hχsymm hNoClique hNoHom hWtp
  -- assemble the 1-clique {x1, x2, y1, y2}
  have hy1x1 : y1 ≠ x1 := hy1W.1.1.1
  have hy1x2 : y1 ≠ x2 := hy1W.1.2.1
  have hy2x1 : y2 ≠ x1 := hy2W.1.1.1
  have hy2x2 : y2 ≠ x2 := hy2W.1.2.1
  have hχx1y1 : χ x1 y1 = 1 := hy1W.1.1.2
  have hχx2y1 : χ x2 y1 = 1 := hy1W.1.2.2
  have hχx1y2 : χ x1 y2 = 1 := hy2W.1.1.2
  have hχx2y2 : χ x2 y2 = 1 := hy2W.1.2.2
  apply hNoClique
  refine ⟨{x1, x2, y1, y2}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hy12]
    · simp [Ne.symm hy1x2, Ne.symm hy2x2]
    · simp [hx12, Ne.symm hy1x1, Ne.symm hy2x1]
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hab
        | assumption
        | (rw [hχsymm]; assumption)

include hξSI hξ1 hχsymm hNoClique hNoHom in
/-- Claim (9) for arbitrary index set `D`, by induction on `tp D`
(splitting off the leading Cantor term `ω^(log ω (tp D))`). -/
theorem claim9 (δ : Ordinal) :
    ∀ {D : Set ξ.ToType}, tp D = δ →
    ∀ {Fam : ξ.ToType → Set (ξ * ξ).ToType},
      (∀ ν ∈ D, tp (Fam ν) = ξ) →
    ∀ {A : Set (ξ * ξ).ToType}, tp A = ξ →
      ξ ≤ tp {x ∈ A | δ ≤ tp (Mset χ Fam D x)} := by
  induction δ using Ordinal.lt_wf.induction with
  | _ δ IH =>
    intro D hD Fam hFam A hA
    by_cases hδ0 : δ = 0
    · subst hδ0
      have : {x ∈ A | (0 : Ordinal) ≤ tp (Mset χ Fam D x)} = A := by
        ext x
        simp
      rw [this, hA]
    · set e := Ordinal.log ω δ with he
      set κ := ω ^ e with hκ
      have hκle : κ ≤ δ := Ordinal.opow_log_le_self ω hδ0
      have hκpos : 0 < κ := Ordinal.opow_pos _ Ordinal.omega0_pos
      -- δ - κ < δ via division by κ
      have hδ' : δ - κ < δ := by
        have hdivlt : δ / κ < ω := Ordinal.div_opow_log_lt δ Ordinal.one_lt_omega0
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdivlt
        have hr : δ % κ < κ := Ordinal.mod_lt δ (ne_of_gt hκpos)
        have hdecomp : κ * (n : Ordinal) + δ % κ = δ := by
          have := Ordinal.div_add_mod δ κ
          rwa [hn] at this
        have hn1 : 1 ≤ n := by
          by_contra hnot
          interval_cases n
          simp at hdecomp
          rw [← hdecomp] at hκle
          exact absurd hκle (not_le_of_gt hr)
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have hle : δ - κ ≤ κ * ((k + 1 - 1 : ℕ) : Ordinal) + δ % κ := by
          rw [Ordinal.sub_le]
          calc δ ≤ κ * ((k + 1 : ℕ) : Ordinal) + δ % κ := le_of_eq hdecomp.symm
            _ = κ + (κ * ((k + 1 - 1 : ℕ) : Ordinal) + δ % κ) := by
                rw [← add_assoc]
                congr 1
                have hcast : (1 : Ordinal) + ((k + 1 - 1 : ℕ) : Ordinal)
                    = ((k + 1 : ℕ) : Ordinal) := by
                  simp only [Nat.add_sub_cancel]
                  exact_mod_cast Nat.add_comm 1 k
                calc κ * ((k + 1 : ℕ) : Ordinal)
                    = κ * (1 + ((k + 1 - 1 : ℕ) : Ordinal)) := by rw [hcast]
                  _ = κ + κ * ((k + 1 - 1 : ℕ) : Ordinal) := by
                      rw [mul_add, mul_one]
        have hlt : κ * ((k + 1 - 1 : ℕ) : Ordinal) + δ % κ < δ := by
          calc κ * ((k + 1 - 1 : ℕ) : Ordinal) + δ % κ
              < κ * ((k + 1 - 1 : ℕ) : Ordinal) + κ := by
                gcongr
            _ = κ * ((k + 1 : ℕ) : Ordinal) := by
                rw [← mul_add_one]
                congr 1
            _ ≤ κ * ((k + 1 : ℕ) : Ordinal) + δ % κ := le_self_add
            _ = δ := hdecomp
        exact lt_of_le_of_lt hle hlt
      obtain ⟨D1, D2, hDunion, hD1sub, hD2sub, hDord, hD1tp, hD2tp⟩ :=
        exists_cut (S := D) (κ := κ) (by rw [hD]; exact hκle)
      rw [hD] at hD2tp
      -- shrink A using D1 (SI case), then D2 (induction)
      have hgood1 : ξ ≤ tp {x ∈ A | tp D1 ≤ tp (Mset χ Fam D1 x)} :=
        claim9_SI hξSI hξ1 hχsymm hNoClique hNoHom hD1tp
          (fun ν hν => hFam ν (hD1sub hν)) hA
      obtain ⟨A1, hA1sub, hA1tp⟩ := exists_subset_tp_eq hgood1
      have hgood2 : ξ ≤ tp {x ∈ A1 | δ - κ ≤ tp (Mset χ Fam D2 x)} :=
        IH (δ - κ) hδ' hD2tp (fun ν hν => hFam ν (hD2sub hν)) hA1tp
      have hsub : {x ∈ A1 | δ - κ ≤ tp (Mset χ Fam D2 x)}
          ⊆ {x ∈ A | δ ≤ tp (Mset χ Fam D x)} := by
        intro x hx
        have hxA1 : x ∈ A1 := hx.1
        have hxgood1 := hA1sub hxA1
        refine ⟨hxgood1.1, ?_⟩
        have hMunion : Mset χ Fam D x
            = Mset χ Fam D1 x ∪ Mset χ Fam D2 x := by
          ext ν
          simp only [Mset, Set.mem_setOf_eq, Set.mem_union]
          constructor
          · rintro ⟨hνD, hν⟩
            have : ν ∈ D1 ∪ D2 := hDunion.symm ▸ hνD
            rcases this with h | h
            · exact Or.inl ⟨h, hν⟩
            · exact Or.inr ⟨h, hν⟩
          · rintro (⟨h, hν⟩ | ⟨h, hν⟩)
            · exact ⟨hD1sub h, hν⟩
            · exact ⟨hD2sub h, hν⟩
        have hle1 : κ ≤ tp (Mset χ Fam D1 x) := by
          have := hxgood1.2
          rwa [hD1tp] at this
        have hle2 : δ - κ ≤ tp (Mset χ Fam D2 x) := hx.2
        have hord : ∀ a ∈ Mset χ Fam D1 x, ∀ b ∈ Mset χ Fam D2 x, a < b :=
          fun a ha b hb => hDord a ha.1 b hb.1
        have := add_le_tp_union hord hle1 hle2
        rw [← hMunion, Ordinal.add_sub_cancel_of_le hκle] at this
        exact this
      exact le_trans hgood2 (tp_mono hsub)

include hξSI hξ1 hχsymm hNoClique hNoHom in
/-- Iterated shrinking for finitely many index-set requirements. -/
theorem exists_shrink_requirements
    {Fam : ξ.ToType → Set (ξ * ξ).ToType}
    (hFam : ∀ ν, tp (Fam ν) = ξ) :
    ∀ (Ds : List (Set ξ.ToType)) {A : Set (ξ * ξ).ToType}, tp A = ξ →
      ∃ A' ⊆ A, tp A' = ξ ∧
        ∀ x ∈ A', ∀ D ∈ Ds, tp D ≤ tp (Mset χ Fam D x) := by
  intro Ds
  induction Ds with
  | nil =>
    intro A hA
    exact ⟨A, fun x hx => hx, hA, by simp⟩
  | cons D Ds IH =>
    intro A hA
    have hgood : ξ ≤ tp {x ∈ A | tp D ≤ tp (Mset χ Fam D x)} :=
      claim9 hξSI hξ1 hχsymm hNoClique hNoHom (tp D) rfl
        (fun ν _ => hFam ν) hA
    obtain ⟨A1, hA1sub, hA1tp⟩ := exists_subset_tp_eq hgood
    obtain ⟨A', hA'sub, hA'tp, hA'cond⟩ := IH hA1tp
    refine ⟨A', hA'sub.trans (fun x hx => (hA1sub hx).1), hA'tp, ?_⟩
    intro x hxA' D' hD'
    rcases List.mem_cons.mp hD' with rfl | hD'list
    · exact (hA1sub (hA'sub hxA')).2
    · exact hA'cond x hxA' D' hD'list

include hξSI hξ1 hχsymm hNoClique hNoHom in
/-- Claim (10): some `x ∈ A` and strictly monotone `g` fixing `F` with
`ξ ≤ tp (K0 x ∩ Fam (g ν))` for all `ν`. -/
theorem claim10 {Fam : ξ.ToType → Set (ξ * ξ).ToType}
    (hFam : ∀ ν, tp (Fam ν) = ξ)
    {A : Set (ξ * ξ).ToType} (hA : tp A = ξ) (F : Finset ξ.ToType) :
    ∃ x ∈ A, ∃ g : ξ.ToType → ξ.ToType, StrictMono g ∧
      (∀ f ∈ F, g f = f) ∧
      ∀ ν, ξ ≤ tp (K0 χ x ∩ Fam (g ν)) := by
  classical
  set Ds : List (Set ξ.ToType) :=
    Set.univ :: (F.toList.map Set.Iio) ++ (F.toList.map fun f => {f}) with hDs
  obtain ⟨A', hA'sub, hA'tp, hcond⟩ :=
    exists_shrink_requirements hξSI hξ1 hχsymm hNoClique hNoHom hFam Ds hA
  have hA'ne : A'.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, tp_empty] at hA'tp
    have : (0 : Ordinal) < ξ := lt_trans zero_lt_one hξ1
    rw [← hA'tp] at this
    exact absurd this (lt_irrefl _)
  obtain ⟨x, hxA'⟩ := hA'ne
  have hxA : x ∈ A := hA'sub hxA'
  have hcond_univ : tp (Set.univ : Set ξ.ToType)
      ≤ tp (Mset χ Fam Set.univ x) :=
    hcond x hxA' Set.univ (by simp [hDs])
  set M : Set ξ.ToType := Mset χ Fam Set.univ x with hM
  have hMtp : tp M = ξ := by
    apply le_antisymm
    · have := tp_mono (S := M) (T := Set.univ) (Set.subset_univ M)
      rwa [tp_univ_toType] at this
    · rwa [tp_univ_toType] at hcond_univ
  have hfM : ∀ f ∈ F, f ∈ M := by
    intro f hfF
    have hcondf : tp ({f} : Set ξ.ToType) ≤ tp (Mset χ Fam {f} x) :=
      hcond x hxA' {f} (by
        rw [hDs]
        simp only [List.mem_cons, List.mem_append, List.mem_map,
          Finset.mem_toList]
        exact Or.inr ⟨f, hfF, rfl⟩)
    rw [tp_singleton] at hcondf
    have hfmem : f ∈ Mset χ Fam {f} x := by
      by_contra hnot
      have hempty : Mset χ Fam {f} x = ∅ := by
        ext ν
        constructor
        · intro hν
          have hνf : ν = f := hν.1
          subst hνf
          exact absurd hν hnot
        · intro hν
          cases hν
      rw [hempty, tp_empty] at hcondf
      exact absurd hcondf (by simp)
    exact ⟨Set.mem_univ f, hfmem.2⟩
  have hIio : ∀ f ∈ F, ordOf f ≤ tp (M ∩ Set.Iio f) := by
    intro f hfF
    have hcondf : tp (Set.Iio f) ≤ tp (Mset χ Fam (Set.Iio f) x) :=
      hcond x hxA' (Set.Iio f) (by
        rw [hDs]
        simp only [List.mem_cons, List.mem_append, List.mem_map,
          Finset.mem_toList]
        exact Or.inl (Or.inr ⟨f, hfF, rfl⟩))
    rw [tp_Iio_toType] at hcondf
    have heq : Mset χ Fam (Set.Iio f) x = M ∩ Set.Iio f := by
      ext ν
      simp [Mset, hM, And.comm]
    rwa [heq] at hcondf
  -- g = enum of M composed with ordOf
  have hexg : ∀ ν : ξ.ToType, ∃ y : M,
      Ordinal.typein (· < · : M → M → Prop) y = ordOf ν := by
    intro ν
    obtain ⟨y, hy⟩ := Ordinal.typein_surj
      (r := (· < · : M → M → Prop)) (o := ordOf ν) (by
        show ordOf ν < tp M
        rw [hMtp]; exact ordOf_lt ν)
    exact ⟨y, hy⟩
  choose G hG using hexg
  refine ⟨x, hxA, fun ν => (G ν).1, ?_, ?_, ?_⟩
  · intro a b hab
    have hlt : Ordinal.typein (· < · : M → M → Prop) (G a)
        < Ordinal.typein (· < · : M → M → Prop) (G b) := by
      rw [hG, hG]
      exact ordOf_lt_iff.mpr hab
    exact lt_of_typein_lt hlt
  · intro f hfF
    have h1 : Ordinal.typein (· < · : M → M → Prop) (G f) = ordOf f := hG f
    have h2 : Ordinal.typein (· < · : M → M → Prop) ⟨f, hfM f hfF⟩
        = ordOf f := by
      rw [typein_eq_tp_inter_Iio]
      apply le_antisymm
      · have := tp_mono (S := M ∩ Set.Iio f) (T := Set.Iio f)
          Set.inter_subset_right
        rwa [tp_Iio_toType] at this
      · exact hIio f hfF
    have heq : G f = ⟨f, hfM f hfF⟩ :=
      Ordinal.typein_injective _ (by rw [h1, h2])
    show (G f).1 = f
    rw [heq]
  · intro ν
    have hνM : (G ν).1 ∈ M := (G ν).2
    exact hνM.2

end StepUp

section Construction

variable {ξ : Ordinal} (hξSI : SI ξ) (hξ1 : 1 < ξ) [Countable ξ.ToType]
  {χ : (ξ * ξ).ToType → (ξ * ξ).ToType → Fin 2}
  (hχsymm : ∀ a b, χ a b = χ b a)
  (hNoClique : ¬ ∃ T : Finset (ξ * ξ).ToType, T.card = 4 ∧
    ∀ a ∈ T, ∀ b ∈ T, a ≠ b → χ a b = 1)
  (hNoHom : ¬ ∃ S : Set (ξ * ξ).ToType, tp S = ξ ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → χ a b = 0)

/-- Invariant for the Erdős–Milner block family. -/
def FamInv {ξ : Ordinal} (Fam : ξ.ToType → Set (ξ * ξ).ToType) : Prop :=
  (∀ ν, tp (Fam ν) = ξ) ∧
  (∀ ν1 ν2, ν1 < ν2 → ∀ x ∈ Fam ν1, ∀ y ∈ Fam ν2, x < y)

include hξSI hξ1 hχsymm hNoClique hNoHom in
/-- One step of the Erdős–Milner construction. -/
theorem step (γ : ℕ → ξ.ToType) (n : ℕ) {Fam : ξ.ToType → Set (ξ * ξ).ToType}
    (hInv : FamInv Fam) :
    ∃ x, ∃ g : ξ.ToType → ξ.ToType, ∃ Fam' : ξ.ToType → Set (ξ * ξ).ToType,
      FamInv Fam' ∧ x ∈ Fam (γ n) ∧ (∀ ν, Fam' ν ⊆ K0 χ x) ∧
      (∀ ν, Fam' ν ⊆ Fam (g ν)) ∧ StrictMono g ∧
      (∀ i ≤ n, g (γ i) = γ i) ∧ ∀ y ∈ Fam' (γ n), x < y := by
  classical
  obtain ⟨x, hxA, g, hgmono, hgfix, hgK⟩ :=
    claim10 hξSI hξ1 hχsymm hNoClique hNoHom hInv.1 (hInv.1 (γ n))
      ((Finset.range (n + 1)).image γ)
  have hgγn : g (γ n) = γ n :=
    hgfix _ (Finset.mem_image.mpr
      ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩)
  have hgfix' : ∀ i ≤ n, g (γ i) = γ i := by
    intro i hi
    apply hgfix
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  -- The part of `K0 x ∩ Fam (γ n)` above `x` still has type `≥ ξ`.
  have hkey : ξ ≤ tp ((K0 χ x ∩ Fam (γ n)) ∩ Set.Ioi x) := by
    by_contra hnot
    have hlt : tp ((K0 χ x ∩ Fam (γ n)) ∩ Set.Ioi x) < ξ := lt_of_not_ge hnot
    have hT : ξ ≤ tp (K0 χ x ∩ Fam (γ n)) := by
      have h := hgK (γ n)
      rwa [hgγn] at h
    have hIio : tp (Fam (γ n) ∩ Set.Iio x) < ξ := by
      have h1 : Ordinal.typein (· < · : Fam (γ n) → Fam (γ n) → Prop)
          ⟨x, hxA⟩ = tp (Fam (γ n) ∩ Set.Iio x) := typein_eq_tp_inter_Iio hxA
      have h2 := typein_lt_tp (S := Fam (γ n)) ⟨x, hxA⟩
      rw [hInv.1 (γ n)] at h2
      rwa [h1] at h2
    have hsing : tp ({x} : Set (ξ * ξ).ToType) < ξ := by
      rw [tp_singleton]; exact hξ1
    have hunion : tp (((K0 χ x ∩ Fam (γ n)) ∩ Set.Ioi x) ∪
        ((Fam (γ n) ∩ Set.Iio x) ∪ {x})) < ξ :=
      tp_union_lt_of_SI hξSI hlt (tp_union_lt_of_SI hξSI hIio hsing)
    have hsub : K0 χ x ∩ Fam (γ n) ⊆
        ((K0 χ x ∩ Fam (γ n)) ∩ Set.Ioi x) ∪
          ((Fam (γ n) ∩ Set.Iio x) ∪ {x}) := by
      intro y hy
      rcases lt_trichotomy y x with h | h | h
      · exact Or.inr (Or.inl ⟨hy.2, h⟩)
      · exact Or.inr (Or.inr h)
      · exact Or.inl ⟨hy, h⟩
    exact absurd (lt_of_le_of_lt (tp_mono hsub) hunion) (not_lt_of_ge hT)
  have hex : ∀ ν, ∃ S ⊆ (K0 χ x ∩ Fam (g ν)) ∩
      (if ν = γ n then Set.Ioi x else Set.univ), tp S = ξ := by
    intro ν
    by_cases hν : ν = γ n
    · subst hν
      rw [if_pos rfl, hgγn]
      exact exists_subset_tp_eq hkey
    · rw [if_neg hν, Set.inter_univ]
      exact exists_subset_tp_eq (hgK ν)
  choose Fam' hFam'sub hFam'tp using hex
  refine ⟨x, g, Fam', ⟨hFam'tp, ?_⟩, hxA, ?_, ?_, hgmono, hgfix', ?_⟩
  · intro ν1 ν2 hν y1 hy1 y2 hy2
    exact hInv.2 _ _ (hgmono hν) _
      ((hFam'sub ν1 hy1).1.2) _ ((hFam'sub ν2 hy2).1.2)
  · intro ν y hy
    exact (hFam'sub ν hy).1.1
  · intro ν y hy
    exact (hFam'sub ν hy).1.2
  · intro y hy
    have h := (hFam'sub (γ n) hy).2
    rwa [if_pos rfl] at h

end Construction

/-- Erdős–Milner special case: `ξ · ξ → (ξ, 4)²` for strongly
indecomposable countable `ξ > 1`. -/
theorem ordPart_mul_self {ξ : Ordinal} (hξSI : SI ξ) (hξ1 : 1 < ξ)
    [Countable ξ.ToType] : OrdPart (ξ * ξ) ξ 4 := by
  classical
  intro χ hχsymm
  by_cases hClique : ∃ T : Finset (ξ * ξ).ToType, T.card = 4 ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → χ a b = 1
  · exact Or.inr hClique
  by_cases hHom : ∃ S : Set (ξ * ξ).ToType,
      Ordinal.type (· < · : S → S → Prop) = ξ ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → χ a b = 0
  · exact Or.inl hHom
  exfalso
  have hNoHom : ¬ ∃ S : Set (ξ * ξ).ToType, tp S = ξ ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → χ a b = 0 := hHom
  -- Initial block family.
  obtain ⟨Fam0, hFam0tp, -, hFam0ord, -⟩ :=
    exists_blocks (S := (Set.univ : Set (ξ * ξ).ToType)) (δ := ξ) (θ := ξ)
      (tp_univ_toType (ξ * ξ))
  have hInv0 : FamInv Fam0 := ⟨hFam0tp, hFam0ord⟩
  haveI : Nonempty ξ.ToType := ⟨toTypeOf (lt_trans zero_lt_one hξ1)⟩
  obtain ⟨γ, hγ⟩ := exists_surjective_nat ξ.ToType
  -- Choice form of the step.
  have stepEx : ∀ (n : ℕ) (s : {Fam : ξ.ToType → Set (ξ * ξ).ToType //
      FamInv Fam}),
      ∃ x, ∃ g : ξ.ToType → ξ.ToType, ∃ Fam' : ξ.ToType → Set (ξ * ξ).ToType,
        FamInv Fam' ∧ x ∈ s.1 (γ n) ∧ (∀ ν, Fam' ν ⊆ K0 χ x) ∧
        (∀ ν, Fam' ν ⊆ s.1 (g ν)) ∧ StrictMono g ∧
        (∀ i ≤ n, g (γ i) = γ i) ∧ ∀ y ∈ Fam' (γ n), x < y :=
    fun n s => step hξSI hξ1 hχsymm hClique hNoHom γ n s.2
  choose xOf gOf FamOf hOf using stepEx
  -- The sequence of states.
  let state : ℕ → {Fam : ξ.ToType → Set (ξ * ξ).ToType // FamInv Fam} :=
    fun n => Nat.rec ⟨Fam0, hInv0⟩
      (fun n s => ⟨FamOf n s, (hOf n s).1⟩) n
  let FamSeq : ℕ → ξ.ToType → Set (ξ * ξ).ToType := fun n => (state n).1
  let xseq : ℕ → (ξ * ξ).ToType := fun n => xOf n (state n)
  let gseq : ℕ → ξ.ToType → ξ.ToType := fun n => gOf n (state n)
  have hFamSeqSucc : ∀ n, FamSeq (n + 1) = FamOf n (state n) := fun n => rfl
  have hInv : ∀ n, FamInv (FamSeq n) := fun n => (state n).2
  have hxmem : ∀ n, xseq n ∈ FamSeq n (γ n) := fun n => (hOf n (state n)).2.1
  have hK0 : ∀ n ν, FamSeq (n + 1) ν ⊆ K0 χ (xseq n) := by
    intro n ν
    rw [hFamSeqSucc n]
    exact (hOf n (state n)).2.2.1 ν
  have hsubg : ∀ n ν, FamSeq (n + 1) ν ⊆ FamSeq n (gseq n ν) := by
    intro n ν
    rw [hFamSeqSucc n]
    exact (hOf n (state n)).2.2.2.1 ν
  have hgmono : ∀ n, StrictMono (gseq n) :=
    fun n => (hOf n (state n)).2.2.2.2.1
  have hgfix : ∀ n, ∀ i ≤ n, gseq n (γ i) = γ i :=
    fun n => (hOf n (state n)).2.2.2.2.2.1
  have hxlt : ∀ n, ∀ y ∈ FamSeq (n + 1) (γ n), xseq n < y := by
    intro n y hy
    rw [hFamSeqSucc n] at hy
    exact (hOf n (state n)).2.2.2.2.2.2 y hy
  -- Future blocks lie in `K0` of earlier points.
  have hFuture : ∀ m n, n < m → ∀ ν, FamSeq m ν ⊆ K0 χ (xseq n) := by
    intro m
    induction m with
    | zero => intro n hn; omega
    | succ m IH =>
      intro n hn ν
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | h
      · exact (hsubg m ν).trans (IH n h (gseq m ν))
      · subst h
        exact hK0 n ν
  -- Composition of the reindexings.
  have hComp : ∀ m n, m ≤ n → ∃ h : ξ.ToType → ξ.ToType, StrictMono h ∧
      (∀ i ≤ m, h (γ i) = γ i) ∧ ∀ ν, FamSeq n ν ⊆ FamSeq m (h ν) := by
    intro m n
    induction n with
    | zero =>
      intro hm
      have : m = 0 := Nat.eq_zero_of_le_zero hm
      subst this
      exact ⟨id, strictMono_id, fun i _ => rfl, fun ν => Set.Subset.rfl⟩
    | succ n IH =>
      intro hm
      rcases Nat.lt_or_eq_of_le hm with h | h
      · obtain ⟨h', h'mono, h'fix, h'sub⟩ := IH (Nat.le_of_lt_succ h)
        refine ⟨h' ∘ gseq n, h'mono.comp (hgmono n), ?_, ?_⟩
        · intro i hi
          show h' (gseq n (γ i)) = γ i
          rw [hgfix n i (le_trans hi (Nat.le_of_lt_succ h))]
          exact h'fix i hi
        · intro ν
          exact (hsubg n ν).trans (h'sub (gseq n ν))
      · subst h
        exact ⟨id, strictMono_id, fun i _ => rfl, fun ν => Set.Subset.rfl⟩
  -- Order of the chosen points is governed by the order of indices.
  have hOrder : ∀ m n, m < n →
      (γ m < γ n → xseq m < xseq n) ∧
      (γ n < γ m → xseq n < xseq m) ∧
      (γ m = γ n → xseq m < xseq n) := by
    intro m n hmn
    obtain ⟨h, hmono, hfix, hsub⟩ := hComp m n hmn.le
    have hxnm : xseq n ∈ FamSeq m (h (γ n)) := hsub (γ n) (hxmem n)
    refine ⟨?_, ?_, ?_⟩
    · intro hlt
      have : γ m < h (γ n) := by
        have h1 := hmono hlt
        rwa [hfix m le_rfl] at h1
      exact (hInv m).2 _ _ this _ (hxmem m) _ hxnm
    · intro hlt
      have : h (γ n) < γ m := by
        have h1 := hmono hlt
        rwa [hfix m le_rfl] at h1
      exact (hInv m).2 _ _ this _ hxnm _ (hxmem m)
    · intro heq
      obtain ⟨h2, -, h2fix, h2sub⟩ := hComp (m + 1) n hmn
      have hxn : xseq n ∈ FamSeq (m + 1) (γ m) := by
        have h1 : xseq n ∈ FamSeq (m + 1) (h2 (γ n)) := h2sub (γ n) (hxmem n)
        rwa [← heq, h2fix m (Nat.le_succ m)] at h1
      exact hxlt m _ hxn
  -- `Z = range xseq` is `0`-homogeneous of type `≥ ξ`.
  set Z : Set (ξ * ξ).ToType := Set.range xseq with hZ
  have hZhom : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → χ a b = 0 := by
    rintro a ⟨m, rfl⟩ b ⟨n, rfl⟩ hab
    rcases lt_trichotomy m n with h | h | h
    · exact (hFuture n m h (γ n) (hxmem n)).2
    · subst h; exact absurd rfl hab
    · have h0 : χ (xseq n) (xseq m) = 0 :=
        (hFuture m n h (γ m) (hxmem m)).2
      rwa [hχsymm] at h0
  have hZtp : ξ ≤ tp Z := by
    have hex : ∀ ν : ξ.ToType, ∃ n, γ n = ν := fun ν => hγ ν
    choose nOf hnOf using hex
    apply le_tp_iff.mpr
    refine ⟨fun ν => xseq (nOf ν), ?_, ?_⟩
    · intro ν1 ν2 hν
      have hne : nOf ν1 ≠ nOf ν2 := by
        intro he
        rw [← hnOf ν1, ← hnOf ν2, he] at hν
        exact lt_irrefl _ hν
      rcases lt_or_gt_of_ne hne with h | h
      · apply (hOrder _ _ h).1
        rw [hnOf ν1, hnOf ν2]
        exact hν
      · apply (hOrder _ _ h).2.1
        rw [hnOf ν1, hnOf ν2]
        exact hν
    · rintro _ ⟨ν, rfl⟩
      exact ⟨nOf ν, rfl⟩
  obtain ⟨S, hSZ, hStp⟩ := exists_subset_tp_eq hZtp
  exact hNoHom ⟨S, hStp, fun a ha b hb hab => hZhom a (hSZ ha) b (hSZ hb) hab⟩

/-- R1, proved. -/
theorem R1_proved : R1Stmt := by
  intro m hm
  set μ : Ordinal := (ω : Ordinal) ^ 2 * (m : Ordinal) with hμ
  have hμpos : 0 < μ := by
    rw [hμ]
    exact mul_pos (pow_pos Ordinal.omega0_pos 2) (by exact_mod_cast hm)
  have hξ1 : 1 < ω ^ μ := Ordinal.one_lt_opow.mpr ⟨Ordinal.one_lt_omega0, hμpos.ne'⟩
  have hμcard : μ.card ≤ Cardinal.aleph0 := by
    rw [hμ, Ordinal.card_mul]
    refine (mul_le_mul' ?_ ?_).trans_eq Cardinal.aleph0_mul_aleph0
    · rw [pow_two, Ordinal.card_mul, Ordinal.card_omega0,
        Cardinal.aleph0_mul_aleph0]
    · rw [Ordinal.card_nat]
      exact Cardinal.natCast_le_aleph0
  haveI : Countable (ω ^ μ).ToType := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType,
      Ordinal.card_omega0_opow hμpos.ne']
    exact max_le le_rfl hμcard
  have hsrc : (ω : Ordinal) ^ ((ω : Ordinal) ^ 2 * ((2 * m : ℕ) : Ordinal))
      = (ω ^ μ) * (ω ^ μ) := by
    rw [← Ordinal.opow_add]
    congr 1
    rw [hμ, ← mul_add]
    congr 1
    exact_mod_cast (by ring : 2 * m = m + m)
  rw [hsrc]
  exact ordPart_mul_self (SI_opow μ) hξ1


/-! ## §2–§3. Interface, R2 tail, R3 enum, R4 assembly -/

variable {fund : Ordinal.{0} → ℕ → Ordinal.{0}}

/-! ### Interface -/

def SameBlkZero (χ : Sym2 (W3Tree fund) → Fin 2) : Prop :=
  ∀ T S : W3Tree fund, T ≠ S → Blk T.1 = Blk S.1 → χ s(T, S) = 0

def Hom0 (hfund : IsFundSeq fund) (χ : Sym2 (W3Tree fund) → Fin 2)
    (A : Set (W3Tree fund)) : Prop :=
  typeW3 fund hfund A = ω ^ (ω ^ (3 : Ordinal.{1})) ∧
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → χ s(x, y) = 0

def Concl (hfund : IsFundSeq fund) (χ : Sym2 (W3Tree fund) → Fin 2) : Prop :=
  (∃ A : Set (W3Tree fund), Hom0 hfund χ A) ∨ Triangle fund χ

/-- Kill equal-Blk pairs: the χ' fed to the WLOG special case. -/
def killBlk (χ : Sym2 (W3Tree fund) → Fin 2) : Sym2 (W3Tree fund) → Fin 2 :=
  Sym2.lift ⟨fun T S => if Blk T.1 = Blk S.1 then 0 else χ s(T, S),
    fun T S => by
      show (if Blk T.1 = Blk S.1 then (0 : Fin 2) else χ s(T, S)) =
        (if Blk S.1 = Blk T.1 then (0 : Fin 2) else χ s(S, T))
      by_cases h : Blk T.1 = Blk S.1
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm), Sym2.eq_swap]⟩

theorem killBlk_apply (χ : Sym2 (W3Tree fund) → Fin 2) (T S : W3Tree fund) :
    killBlk χ s(T, S) = if Blk T.1 = Blk S.1 then 0 else χ s(T, S) := rfl

theorem sameBlkZero_killBlk (χ : Sym2 (W3Tree fund) → Fin 2) :
    SameBlkZero (killBlk χ) := by
  intro T S _ hblk
  rw [killBlk_apply, if_pos hblk]

/-- Triangle arm transfers for free: χ'=1 forces Blk distinct and χ=1. -/
theorem triangle_of_killBlk {χ : Sym2 (W3Tree fund) → Fin 2}
    (h : Triangle fund (killBlk χ)) : Triangle fund χ := by
  obtain ⟨T₁, T₂, T₃, h12, h23, g12, g13, g23, hc12, hc13, hc23⟩ := h
  have key : ∀ {T S : W3Tree fund}, killBlk χ s(T, S) = 1 → χ s(T, S) = 1 := by
    intro T S hTS
    rw [killBlk_apply] at hTS
    by_cases hb : Blk T.1 = Blk S.1
    · rw [if_pos hb] at hTS; exact absurd hTS (by decide)
    · rwa [if_neg hb] at hTS
  exact ⟨T₁, T₂, T₃, h12, h23, g12, g13, g23, key hc12, key hc13, key hc23⟩

/-- Cross-class pairs inside a killBlk-homogeneous set are χ-0.
The ONLY obstruction to Hom0 transfer is within-class pairs. -/
theorem cross_class_zero {χ : Sym2 (W3Tree fund) → Fin 2}
    {A : Set (W3Tree fund)}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → killBlk χ s(x, y) = 0)
    {x y : W3Tree fund} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (hblk : Blk x.1 ≠ Blk y.1) : χ s(x, y) = 0 := by
  have h := hA x hx y hy hxy
  rwa [killBlk_apply, if_neg hblk] at h

/-- The exact remaining content, isolated as a hypothesis:
refine a full-type killBlk-homogeneous set to a full-type
χ-homogeneous set, or find a χ-triangle. This is where the
Blk-class decomposition + smaller-exponent partition relation
+ union order-type computation must go (EM exponent doubling). -/
def ClassRefinement (hfund : IsFundSeq fund) : Prop :=
  ∀ (χ : Sym2 (W3Tree fund) → Fin 2) (A : Set (W3Tree fund)),
    Hom0 hfund (killBlk χ) A → Concl hfund χ

/-- Conditional EM reduction: special case + class refinement
⇒ general case. Pure logic, proved. -/
theorem em_reduction_of_classRefinement (hfund : IsFundSeq fund)
    (hCR : ClassRefinement (fund := fund) hfund)
    (hSpecial : ∀ χ' : Sym2 (W3Tree fund) → Fin 2,
      SameBlkZero χ' → Concl hfund χ')
    (χ : Sym2 (W3Tree fund) → Fin 2) : Concl hfund χ := by
  rcases hSpecial (killBlk χ) (sameBlkZero_killBlk χ) with ⟨A, hA⟩ | htri
  · exact hCR χ A hA
  · exact Or.inr (triangle_of_killBlk htri)


/-! ### Lift bridge -/

/-- The class ordinal `ω ^ (ω ^ 2 * n)` is stable under `lift`
(universe `0 → 1`), via repo `lift_omega_opow_01`. -/
theorem lift_blkClassOrdinal (n : ℕ) :
    Ordinal.lift.{1} (ω ^ (ω ^ (2 : Ordinal.{0}) * (n : Ordinal.{0})))
      = ω ^ (ω ^ (2 : Ordinal.{1}) * (n : Ordinal.{1})) := by
  rw [lift_omega_opow_01, Ordinal.lift_mul, lift_omega_opow_01,
    Ordinal.lift_ofNat, Ordinal.lift_natCast]


/-! ### R2 prerequisites + tail unboundedness -/

/-- The `Blk = n` class inside `W₃`. -/
def blkClass (fund : Ordinal.{0} → ℕ → Ordinal.{0}) (n : ℕ) :
    Set (W3Tree fund) :=
  {T | Blk T.1 = n}

/-- The initial segment `Blk ≤ n` inside `W₃`. -/
def blkLeClass (fund : Ordinal.{0} → ℕ → Ordinal.{0}) (n : ℕ) :
    Set (W3Tree fund) :=
  {T | Blk T.1 ≤ n}

theorem memW_three_iff {T : WTree.{0}} :
    MemW fund 3 T ↔ MemW fund (2 + 1) T := by norm_num


/-- Complete comparison criterion at `γ = 3`: first `Blk`, then
lexicographic on the successor lists (repo `wlt_succ_iff'`,
WOrderSucc.lean:1371, at `α = 2`). -/
theorem wlt_iff_blk {T S : W3Tree fund} :
    WLT T.1 S.1 ↔ Blk T.1 < Blk S.1 ∨
      (Blk T.1 = Blk S.1 ∧ ListLex WLT T.1.children S.1.children) :=
  wlt_succ_iff' (memW_three_iff.mp T.2) (memW_three_iff.mp S.2)

/-- Smaller `Blk` means smaller in `WLT`, regardless of the subtrees. -/
theorem wlt_of_blk_lt {T S : W3Tree fund} (h : Blk T.1 < Blk S.1) :
    WLT T.1 S.1 :=
  wlt_of_length_lt (memW_three_iff.mp T.2) (memW_three_iff.mp S.2) h

/-- `Blk` is monotone along `WLT`. -/
theorem blk_le_of_wlt {T S : W3Tree fund} (h : WLT T.1 S.1) :
    Blk T.1 ≤ Blk S.1 := by
  rcases wlt_iff_blk.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem not_wlt_of_blk_lt {T S : W3Tree fund} (h : Blk S.1 < Blk T.1) :
    ¬ WLT T.1 S.1 :=
  not_wlt_of_length_lt (memW_three_iff.mp T.2) (memW_three_iff.mp S.2) h

/-- Within one class, `WLT` is exactly the lexicographic order on the
successor lists (repo `wlt_iff_of_length_eq`, WOrderSucc.lean:1397). -/

theorem otW_one (hfund : IsFundSeq fund) :
    otW hfund 1 = ω ^ (ω : Ordinal.{1}) := by
  have h1 : (1 : Ordinal.{0}) = 0 + 1 := by norm_num
  rw [h1, otW_succ, otW_zero]

theorem otW_two (hfund : IsFundSeq fund) :
    otW hfund 2 = ω ^ (ω ^ (2 : Ordinal.{1})) := by
  have h2 : (2 : Ordinal.{0}) = 1 + 1 := by norm_num
  rw [h2, otW_succ, otW_one, ← opow_mul]
  congr 1
  rw [← opow_one (ω : Ordinal.{1}), ← opow_add]
  norm_num


/-- The initial segment `Blk ≤ n`, as a subtype, is the repo's
`Wle fund 2 n`. -/
def blkLeClassRelIso (n : ℕ) :
    (fun a b : ↥(blkLeClass fund n) => WLT a.1.1 b.1.1) ≃r
      (fun a b : Wle fund 2 n => WLT a.1 b.1) where
  toEquiv :=
    { toFun := fun x => ⟨x.1.1, memW_three_iff.mp x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y.1, memW_three_iff.mpr y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

theorem typeW3_blkLeClass (hfund : IsFundSeq fund) (n : ℕ) :
    typeW3 fund hfund (blkLeClass fund n) = otWle hfund 2 n := by
  haveI : IsWellOrder ↥(blkLeClass fund n)
      (fun a b => WLT a.1.1 b.1.1) := wlt_isWellOrder_subtype hfund _
  haveI : IsWellOrder (Wle fund 2 n) (fun a b => WLT a.1 b.1) :=
    wleIsWellOrder hfund 2 n
  exact RelIso.ordinalType_congr (blkLeClassRelIso n)

/-- **Initial-segment order type**: for `n ≥ 1`,
`ot(Blk ≤ n) = ω ^ (ω ^ 2 * n)` — the same as the top class alone;
the lower classes are absorbed (`add_opow_omega_eq_of_lt`,
WOrderSucc.lean:2054). Induction via repo `otWle_succ`/`otV_pow`. -/
theorem otWle_two_eq (hfund : IsFundSeq fund) {n : ℕ} (hn : 1 ≤ n) :
    otWle hfund 2 n
      = ω ^ (ω ^ (2 : Ordinal.{1}) * (n : Ordinal.{1})) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := otWle_succ (hfund := hfund) (α := (2 : Ordinal.{0})) (n := 0)
    rw [otWle_zero, zero_add, otV_one, otW_two] at h
    rw [h]
    push_cast
    rw [mul_one, zero_add]
  | succ n hn ih =>
    rw [otWle_succ, ih, otV_pow hfund (by omega), otW_two,
      ← opow_natCast, ← opow_mul]
    apply add_opow_omega_eq_of_lt
    push_cast
    rw [mul_add, mul_one]
    exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)

theorem typeW3_blkLeClass_eq (hfund : IsFundSeq fund) {n : ℕ}
    (hn : 1 ≤ n) :
    typeW3 fund hfund (blkLeClass fund n)
      = ω ^ (ω ^ (2 : Ordinal.{1}) * (n : Ordinal.{1})) := by
  rw [typeW3_blkLeClass, otWle_two_eq hfund hn]

/-! ## Monotonicity of `typeW3` and class-piece bounds -/

theorem typeW3_mono (hfund : IsFundSeq fund) {A B : Set (W3Tree fund)}
    (h : A ⊆ B) : typeW3 fund hfund A ≤ typeW3 fund hfund B := by
  haveI : IsWellOrder ↥A (fun a b => WLT a.1.1 b.1.1) :=
    wlt_isWellOrder_subtype hfund A
  haveI : IsWellOrder ↥B (fun a b => WLT a.1.1 b.1.1) :=
    wlt_isWellOrder_subtype hfund B
  exact RelEmbedding.ordinal_type_le
    { toFun := fun x => ⟨x.1, h x.2⟩
      inj' := by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (Subtype.val : ↥B → W3Tree fund) hxy
      map_rel_iff' := Iff.rfl }


/-! ## Splitting a set by class blocks (for the EM refinement step) -/

/-- Split `A ∩ {Blk ≤ n+1}` into the `Blk ≤ n` part and the
`Blk = n+1` part. -/
def blkSplitFun (A : Set (W3Tree fund)) (n : ℕ) :
    ↥(A ∩ blkLeClass fund (n + 1)) →
      ↥(A ∩ blkLeClass fund n) ⊕ ↥(A ∩ blkClass fund (n + 1)) :=
  fun x =>
    if h : Blk x.1.1 ≤ n then
      Sum.inl ⟨x.1, x.2.1, h⟩
    else
      Sum.inr ⟨x.1, x.2.1, by
        have hle : Blk x.1.1 ≤ n + 1 := x.2.2
        show Blk x.1.1 = n + 1
        omega⟩

/-- Adding one class block: `ot(A ∩ {Blk ≤ n+1}) ≤
ot(A ∩ {Blk ≤ n}) + ot(A ∩ {Blk = n+1})`. Embedding into `Sum.Lex`,
as in repo `otWle_succ` (WOrderSucc.lean:1431) but for arbitrary `A`
and only `≤` (the pieces need not exhaust: `A` may miss a class). -/
theorem typeW3_inter_blkLeClass_succ_le (hfund : IsFundSeq fund)
    (A : Set (W3Tree fund)) (n : ℕ) :
    typeW3 fund hfund (A ∩ blkLeClass fund (n + 1))
      ≤ typeW3 fund hfund (A ∩ blkLeClass fund n)
        + typeW3 fund hfund (A ∩ blkClass fund (n + 1)) := by
  classical
  haveI : IsWellOrder ↥(A ∩ blkLeClass fund (n + 1))
      (fun a b => WLT a.1.1 b.1.1) := wlt_isWellOrder_subtype hfund _
  haveI : IsWellOrder ↥(A ∩ blkLeClass fund n)
      (fun a b => WLT a.1.1 b.1.1) := wlt_isWellOrder_subtype hfund _
  haveI : IsWellOrder ↥(A ∩ blkClass fund (n + 1))
      (fun a b => WLT a.1.1 b.1.1) := wlt_isWellOrder_subtype hfund _
  have hemb : (fun a b : ↥(A ∩ blkLeClass fund (n + 1)) =>
        WLT a.1.1 b.1.1) ↪r
      Sum.Lex (fun a b : ↥(A ∩ blkLeClass fund n) => WLT a.1.1 b.1.1)
        (fun a b : ↥(A ∩ blkClass fund (n + 1)) => WLT a.1.1 b.1.1) :=
    { toFun := blkSplitFun A n
      inj' := by
        intro x y hxy
        by_cases hx : Blk x.1.1 ≤ n <;> by_cases hy : Blk y.1.1 ≤ n
        · simp only [blkSplitFun, dif_pos hx, dif_pos hy,
            Sum.inl.injEq] at hxy
          exact Subtype.ext (congrArg
            (Subtype.val : ↥(A ∩ blkLeClass fund n) → W3Tree fund) hxy)
        · simp only [blkSplitFun, dif_pos hx, dif_neg hy] at hxy
          exact absurd hxy (by simp)
        · simp only [blkSplitFun, dif_neg hx, dif_pos hy] at hxy
          exact absurd hxy (by simp)
        · simp only [blkSplitFun, dif_neg hx, dif_neg hy,
            Sum.inr.injEq] at hxy
          exact Subtype.ext (congrArg
            (Subtype.val : ↥(A ∩ blkClass fund (n + 1)) → W3Tree fund)
            hxy)
      map_rel_iff' := by
        intro x y
        show Sum.Lex _ _ (blkSplitFun A n x) (blkSplitFun A n y) ↔
          WLT x.1.1 y.1.1
        by_cases hx : Blk x.1.1 ≤ n <;> by_cases hy : Blk y.1.1 ≤ n
        · simp only [blkSplitFun, dif_pos hx, dif_pos hy]
          exact sumLex_inl_iff
        · simp only [blkSplitFun, dif_pos hx, dif_neg hy]
          constructor
          · intro _
            apply wlt_of_blk_lt
            have hle : Blk y.1.1 ≤ n + 1 := y.2.2
            omega
          · intro _
            exact Sum.Lex.sep _ _
        · simp only [blkSplitFun, dif_neg hx, dif_pos hy]
          constructor
          · intro h
            cases h
          · intro h
            exact absurd h (not_wlt_of_blk_lt (by omega))
        · simp only [blkSplitFun, dif_neg hx, dif_neg hy]
          exact sumLex_inr_iff }
  calc typeW3 fund hfund (A ∩ blkLeClass fund (n + 1))
      ≤ Ordinal.type (Sum.Lex
          (fun a b : ↥(A ∩ blkLeClass fund n) => WLT a.1.1 b.1.1)
          (fun a b : ↥(A ∩ blkClass fund (n + 1)) =>
            WLT a.1.1 b.1.1)) :=
        RelEmbedding.ordinal_type_le hemb
    _ = typeW3 fund hfund (A ∩ blkLeClass fund n)
          + typeW3 fund hfund (A ∩ blkClass fund (n + 1)) :=
        Ordinal.type_sum_lex _ _

/-- The position of `T ∈ A` is below the type of the initial-segment
piece `A ∩ {Blk ≤ Blk T}` (strict, as `T` itself is in the piece). -/
theorem typein_lt_typeW3_inter_blkLeClass (hfund : IsFundSeq fund)
    (A : Set (W3Tree fund)) (T : ↥A) :
    (@Ordinal.typein ↥A (fun a b => WLT a.1.1 b.1.1)
        (wlt_isWellOrder_subtype hfund A)).toRelEmbedding T
      < typeW3 fund hfund (A ∩ blkLeClass fund (Blk T.1.1)) := by
  haveI : IsWellOrder ↥A (fun a b => WLT a.1.1 b.1.1) :=
    wlt_isWellOrder_subtype hfund A
  haveI : IsWellOrder ↥(A ∩ blkLeClass fund (Blk T.1.1))
      (fun a b => WLT a.1.1 b.1.1) := wlt_isWellOrder_subtype hfund _
  let T' : ↥(A ∩ blkLeClass fund (Blk T.1.1)) :=
    ⟨T.1, T.2, le_refl (Blk T.1.1)⟩
  have hlt : (@Ordinal.typein ↥(A ∩ blkLeClass fund (Blk T.1.1))
        (fun a b => WLT a.1.1 b.1.1)
        (wlt_isWellOrder_subtype hfund _)).toRelEmbedding T'
      < typeW3 fund hfund (A ∩ blkLeClass fund (Blk T.1.1)) :=
    Ordinal.typein_lt_type _ T'
  have heq : (@Ordinal.typein ↥A (fun a b => WLT a.1.1 b.1.1)
        (wlt_isWellOrder_subtype hfund A)).toRelEmbedding T
      = (@Ordinal.typein ↥(A ∩ blkLeClass fund (Blk T.1.1))
          (fun a b => WLT a.1.1 b.1.1)
          (wlt_isWellOrder_subtype hfund _)).toRelEmbedding T' := by
    rw [← Ordinal.type_subrel, ← Ordinal.type_subrel]
    apply RelIso.ordinalType_congr
    exact
      { toEquiv :=
          { toFun := fun x => ⟨⟨x.1.1, x.1.2, blk_le_of_wlt x.2⟩, x.2⟩
            invFun := fun y => ⟨⟨y.1.1, y.1.2.1⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := Iff.rfl }
  rw [heq]
  exact hlt

/-- **Union over classes**: `ot(A) = ⨆ n, ot(A ∩ {Blk ≤ n})`.
Analogue of repo `otW_eq_iSup_otWle` (WOrderSucc.lean:1587) for
arbitrary `A`. With `typeW3_inter_blkLeClass_succ_le` this reduces
bounding `ot(A)` to bounding the class pieces `A ∩ {Blk = n}`. -/
theorem typeW3_eq_iSup_inter_blkLeClass (hfund : IsFundSeq fund)
    (A : Set (W3Tree fund)) :
    typeW3 fund hfund A
      = ⨆ n : ℕ, typeW3 fund hfund (A ∩ blkLeClass fund n) := by
  haveI : IsWellOrder ↥A (fun a b => WLT a.1.1 b.1.1) :=
    wlt_isWellOrder_subtype hfund A
  apply le_antisymm
  · apply le_of_forall_lt
    intro c hc
    obtain ⟨T, hT⟩ := Ordinal.typein_surj
      (fun a b : ↥A => WLT a.1.1 b.1.1)
      (show c < Ordinal.type (fun a b : ↥A => WLT a.1.1 b.1.1) from hc)
    rw [← hT]
    exact lt_of_lt_of_le
      (typein_lt_typeW3_inter_blkLeClass hfund A T)
      (Ordinal.le_iSup
        (fun n => typeW3 fund hfund (A ∩ blkLeClass fund n)) _)
  · apply Ordinal.iSup_le
    intro n
    exact typeW3_mono hfund Set.inter_subset_left


/-! ## R2: tail unboundedness (new)

All order types in `Ordinal.{1}` (as `typeW3` returns).  The exponent
`e` is kept general (`e < ω^3`) so R4 can instantiate `e = ω^2 * 2j`
or any other exponent below `ω^3`. -/

/-- Exponent arithmetic: `ω^2 * k < ω^3` for finite `k`. -/
theorem omega_pow_two_mul_natCast_lt (k : ℕ) :
    ω ^ (2 : Ordinal.{1}) * (k : Ordinal.{1}) < ω ^ (3 : Ordinal.{1}) := by
  have h3 : ω ^ (3 : Ordinal.{1}) = ω ^ (2 : Ordinal.{1}) * ω := by
    rw [show (3 : Ordinal.{1}) = 2 + 1 by norm_num, opow_add, opow_one]
  rw [h3]
  exact (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono
    (natCast_lt_omega0 k)

/-- `ω^(ω^2 * k) < ω^(ω^3)` for finite `k`: every fixed class-scale
exponent is strictly below full type. -/
theorem omega_pow_omega_pow_two_mul_natCast_lt (k : ℕ) :
    ω ^ (ω ^ (2 : Ordinal.{1}) * (k : Ordinal.{1}))
      < ω ^ (ω ^ (3 : Ordinal.{1})) :=
  (opow_lt_opow_iff_right one_lt_omega0).mpr
    (omega_pow_two_mul_natCast_lt k)

/-- The head piece `A ∩ {Blk ≤ N}` always has type `< ω^(ω^3)`
(for `N ≥ 1` it is `≤ ω^(ω^2 * N)`; for `N = 0` it is empty). -/
theorem typeW3_inter_blkLeClass_lt_full (hfund : IsFundSeq fund)
    (A : Set (W3Tree fund)) (N : ℕ) :
    typeW3 fund hfund (A ∩ blkLeClass fund N)
      < ω ^ (ω ^ (3 : Ordinal.{1})) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hle : typeW3 fund hfund (A ∩ blkLeClass fund 0) ≤ 0 := by
      calc typeW3 fund hfund (A ∩ blkLeClass fund 0)
          ≤ typeW3 fund hfund (blkLeClass fund 0) :=
            typeW3_mono hfund Set.inter_subset_right
        _ = 0 := by rw [typeW3_blkLeClass, otWle_zero]
    exact lt_of_le_of_lt hle (opow_pos _ omega0_pos)
  · calc typeW3 fund hfund (A ∩ blkLeClass fund N)
        ≤ typeW3 fund hfund (blkLeClass fund N) :=
          typeW3_mono hfund Set.inter_subset_right
      _ = ω ^ (ω ^ (2 : Ordinal.{1}) * (N : Ordinal.{1})) :=
          typeW3_blkLeClass_eq hfund hN
      _ < ω ^ (ω ^ (3 : Ordinal.{1})) :=
          omega_pow_omega_pow_two_mul_natCast_lt N

/-- Finite tail absorption: if every class piece past `N` has type
`< ω^e`, then every initial-segment piece `A ∩ {Blk ≤ M}` has type
`≤ head + s` for some `s < ω^e` (the finite sum of the tail pieces
between `N` and `M`, absorbed by principality of `ω^e`). -/
theorem exists_lt_opow_typeW3_inter_blkLeClass_le
    (hfund : IsFundSeq fund) (A : Set (W3Tree fund))
    {N : ℕ} {e : Ordinal.{1}}
    (htail : ∀ n, N < n →
      typeW3 fund hfund (A ∩ blkClass fund n) < ω ^ e) (M : ℕ) :
    ∃ s < ω ^ e, typeW3 fund hfund (A ∩ blkLeClass fund M)
      ≤ typeW3 fund hfund (A ∩ blkLeClass fund N) + s := by
  have key : ∀ k : ℕ, ∃ s < ω ^ e,
      typeW3 fund hfund (A ∩ blkLeClass fund (N + k))
        ≤ typeW3 fund hfund (A ∩ blkLeClass fund N) + s := by
    intro k
    induction k with
    | zero =>
      exact ⟨0, opow_pos _ omega0_pos, by simp⟩
    | succ k ih =>
      obtain ⟨s, hs, hle⟩ := ih
      refine ⟨s + typeW3 fund hfund (A ∩ blkClass fund (N + k + 1)),
        isPrincipal_add_omega0_opow e hs (htail _ (by omega)), ?_⟩
      show typeW3 fund hfund (A ∩ blkLeClass fund (N + k + 1)) ≤ _
      calc typeW3 fund hfund (A ∩ blkLeClass fund (N + k + 1))
          ≤ typeW3 fund hfund (A ∩ blkLeClass fund (N + k))
              + typeW3 fund hfund (A ∩ blkClass fund (N + k + 1)) :=
            typeW3_inter_blkLeClass_succ_le hfund A (N + k)
        _ ≤ (typeW3 fund hfund (A ∩ blkLeClass fund N) + s)
              + typeW3 fund hfund (A ∩ blkClass fund (N + k + 1)) :=
            add_le_add_left hle _
        _ = typeW3 fund hfund (A ∩ blkLeClass fund N)
              + (s + typeW3 fund hfund (A ∩ blkClass fund (N + k + 1))) :=
            add_assoc _ _ _
  by_cases hMN : M ≤ N
  · refine ⟨0, opow_pos _ omega0_pos, ?_⟩
    rw [add_zero]
    apply typeW3_mono hfund
    intro T hT
    exact ⟨hT.1, le_trans hT.2 hMN⟩
  · obtain ⟨k, rfl⟩ : ∃ k, M = N + k := ⟨M - N, by omega⟩
    exact key k

/-- Uniform tail bound, `≤` form: `typeW3 A ≤ head + ω^e`. -/
theorem typeW3_le_head_add_opow_of_tail_lt
    (hfund : IsFundSeq fund) (A : Set (W3Tree fund))
    {N : ℕ} {e : Ordinal.{1}}
    (htail : ∀ n, N < n →
      typeW3 fund hfund (A ∩ blkClass fund n) < ω ^ e) :
    typeW3 fund hfund A
      ≤ typeW3 fund hfund (A ∩ blkLeClass fund N) + ω ^ e := by
  rw [typeW3_eq_iSup_inter_blkLeClass hfund A]
  apply Ordinal.iSup_le
  intro M
  obtain ⟨s, hs, hle⟩ :=
    exists_lt_opow_typeW3_inter_blkLeClass_le hfund A htail M
  exact hle.trans (add_le_add_right hs.le _)

/-- **Uniform tail bound ⇒ not full type** (the M2定案 form): the only
class-piece upper bound that forces `A` non-full is a tail-uniform one.
If `e < ω^3` and every piece past `N` has type `< ω^e`, then
`typeW3 A < ω^(ω^3)`. -/
theorem typeW3_lt_full_of_tail_lt
    (hfund : IsFundSeq fund) (A : Set (W3Tree fund))
    {N : ℕ} {e : Ordinal.{1}} (he : e < ω ^ (3 : Ordinal.{1}))
    (htail : ∀ n, N < n →
      typeW3 fund hfund (A ∩ blkClass fund n) < ω ^ e) :
    typeW3 fund hfund A < ω ^ (ω ^ (3 : Ordinal.{1})) :=
  lt_of_le_of_lt
    (typeW3_le_head_add_opow_of_tail_lt hfund A htail)
    (isPrincipal_add_omega0_opow _
      (typeW3_inter_blkLeClass_lt_full hfund A N)
      ((opow_lt_opow_iff_right one_lt_omega0).mpr he))

/-- **Tail unboundedness, general exponent**: a full-type set `A` has,
past any `N`, a class piece of type `≥ ω^e` for every `e < ω^3`. -/
theorem exists_blkClass_piece_ge_of_typeW3_eq_full
    (hfund : IsFundSeq fund) {A : Set (W3Tree fund)}
    (hA : typeW3 fund hfund A = ω ^ (ω ^ (3 : Ordinal.{1})))
    (N : ℕ) {e : Ordinal.{1}} (he : e < ω ^ (3 : Ordinal.{1})) :
    ∃ n, N < n ∧ ω ^ e ≤ typeW3 fund hfund (A ∩ blkClass fund n) := by
  by_contra hcon
  push Not at hcon
  exact (typeW3_lt_full_of_tail_lt hfund A he hcon).ne hA

/-- **R2 statement** (night_em2_report §3): full-type `A` has tail
class pieces of type `≥ ω^(ω^2 * 2m)` past any `N`, for every `m`.
This is exactly the input R4 feeds into R1
(`ω^(ω^2 * 2m) → (ω^(ω^2 * m), 4)²`) at `m = j`, `N = n_{j-1}`. -/
theorem tail_unbounded
    (hfund : IsFundSeq fund) {A : Set (W3Tree fund)}
    (hA : typeW3 fund hfund A = ω ^ (ω ^ (3 : Ordinal.{1})))
    (N m : ℕ) :
    ∃ n, N < n ∧
      ω ^ (ω ^ (2 : Ordinal.{1}) * ((2 * m : ℕ) : Ordinal.{1}))
        ≤ typeW3 fund hfund (A ∩ blkClass fund n) :=
  exists_blkClass_piece_ge_of_typeW3_eq_full hfund hA N
    (omega_pow_two_mul_natCast_lt (2 * m))

/-- Same, with the cast pushed inside (`2 * (m : Ordinal.{1})`),
for whichever form R4 prefers. -/
theorem tail_unbounded_mul
    (hfund : IsFundSeq fund) {A : Set (W3Tree fund)}
    (hA : typeW3 fund hfund A = ω ^ (ω ^ (3 : Ordinal.{1})))
    (N m : ℕ) :
    ∃ n, N < n ∧
      ω ^ (ω ^ (2 : Ordinal.{1}) * (2 * (m : Ordinal.{1})))
        ≤ typeW3 fund hfund (A ∩ blkClass fund n) := by
  simpa using tail_unbounded hfund hA N m

/-! ## R3: subset enum transport (new)

The vehicle is an order embedding of the ordinal-side points
`ξ.ToType` (`ξ : Ordinal.{0}`) into a set `P` of trees whose type is
at least `lift ξ`, obtained from `Ordinal.type_le_iff'` applied to
the `ULift` of `ξ.ToType`.  This is the general-subset form of the
class enum `blkClassOrderIso` (scratch_night_em2_enum): `P` is an
arbitrary class piece `A ∩ {Blk = n}`, not the whole class. -/

/-- **R3 enum**: if `lift ξ ≤ typeW3 P`, the points of `ξ` embed
order-preservingly into `P` (initial-segment enum of a subset). -/
theorem exists_enum_of_typeW3_ge (hfund : IsFundSeq fund)
    {P : Set (W3Tree fund)} {ξ : Ordinal.{0}}
    (hP : Ordinal.lift.{1} ξ ≤ typeW3 fund hfund P) :
    ∃ e : ξ.ToType → W3Tree fund,
      (∀ x, e x ∈ P) ∧ Function.Injective e ∧
        ∀ x y, x < y ↔ WLT (e x).1 (e y).1 := by
  classical
  haveI : IsWellOrder ↥P (fun a b => WLT a.1.1 b.1.1) :=
    wlt_isWellOrder_subtype hfund P
  have htype : Ordinal.type
        (ULift.down ⁻¹'o (· < · : ξ.ToType → ξ.ToType → Prop))
      = Ordinal.lift.{1} ξ := by
    rw [Ordinal.type_ulift, Ordinal.type_toType]
  obtain ⟨f⟩ := Ordinal.type_le_iff'.mp (htype ▸ hP)
  refine ⟨fun x => (f (ULift.up x)).1, fun x => (f (ULift.up x)).2,
    ?_, ?_⟩
  · intro x y hxy
    have h : f (ULift.up x) = f (ULift.up y) := Subtype.ext hxy
    have h2 := f.injective h
    exact congrArg ULift.down h2
  · intro x y
    exact f.map_rel_iff.symm

/-- The image of a subset under an R3 enum has type `lift` of the
subset's ordinal-side type. -/
theorem typeW3_image_eq_lift (hfund : IsFundSeq fund)
    {ξ : Ordinal.{0}} {e : ξ.ToType → W3Tree fund}
    (hinj : Function.Injective e)
    (hlt : ∀ x y, x < y ↔ WLT (e x).1 (e y).1)
    (S : Set ξ.ToType) :
    typeW3 fund hfund (e '' S)
      = Ordinal.lift.{1} (Ordinal.type (· < · : ↥S → ↥S → Prop)) := by
  classical
  haveI : IsWellOrder ↥(e '' S) (fun a b => WLT a.1.1 b.1.1) :=
    wlt_isWellOrder_subtype hfund _
  have hchoice : ∀ b : ↥(e '' S), ∃ u : ↥S, e u.1 = b.1 := by
    intro b
    obtain ⟨u, hu, hub⟩ := b.2
    exact ⟨⟨u, hu⟩, hub⟩
  choose g hg using hchoice
  have iso : (ULift.down ⁻¹'o (· < · : ↥S → ↥S → Prop)) ≃r
      (fun a b : ↥(e '' S) => WLT a.1.1 b.1.1) :=
    { toEquiv :=
        { toFun := fun u => ⟨e u.down.1, u.down.1, u.down.2, rfl⟩
          invFun := fun b => ULift.up (g b)
          left_inv := fun u => by
            obtain ⟨u⟩ := u
            show ULift.up (g ⟨e u.1, u.1, u.2, rfl⟩) = ULift.up u
            congr 1
            apply Subtype.ext
            apply hinj
            exact hg ⟨e u.1, u.1, u.2, rfl⟩
          right_inv := fun b => Subtype.ext (hg b) }
      map_rel_iff' := by
        intro u v
        show WLT (e u.down.1).1 (e v.down.1).1 ↔ u.down < v.down
        exact (hlt u.down.1 v.down.1).symm }
  have h := iso.ordinalType_congr
  rw [Ordinal.type_ulift] at h
  exact h.symm

/-- **R3 subset form**: a set of type `≥ lift ξ` has a subset of
type exactly `lift ξ`. -/
theorem exists_subset_typeW3_eq_of_lift_le (hfund : IsFundSeq fund)
    {P : Set (W3Tree fund)} {ξ : Ordinal.{0}}
    (hP : Ordinal.lift.{1} ξ ≤ typeW3 fund hfund P) :
    ∃ S ⊆ P, typeW3 fund hfund S = Ordinal.lift.{1} ξ := by
  obtain ⟨e, heP, hinj, hlt⟩ := exists_enum_of_typeW3_ge hfund hP
  refine ⟨e '' Set.univ, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact heP x
  · rw [typeW3_image_eq_lift hfund hinj hlt]
    congr 1
    have h : Ordinal.type
          (· < · : ↥(Set.univ : Set ξ.ToType) → ↥(Set.univ : Set ξ.ToType) → Prop)
        = Ordinal.type (· < · : ξ.ToType → ξ.ToType → Prop) :=
      RelIso.ordinalType_congr
        { toEquiv := Equiv.Set.univ ξ.ToType
          map_rel_iff' := Iff.rfl }
    rw [h, Ordinal.type_toType]

/-- `ω ^ 2` in `R1Stmt` is `npow`; the class-type lemmas use
`opow` with exponent `(2 : Ordinal)`.  Bridge: -/
theorem omega_pow_two_eq.{u} (o : Ordinal.{u}) :
    o ^ 2 = o ^ (2 : Ordinal.{u}) := by
  rw [pow_two, show (2 : Ordinal.{u}) = 1 + 1 by norm_num, opow_add,
    opow_one]

/-- Lift bridge in the `npow` form used by `R1Stmt`. -/
theorem lift_omega_pow_two_mul_natCast (k : ℕ) :
    Ordinal.lift.{1}
        ((ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) ^ 2 * ((k : ℕ) : Ordinal.{0})))
      = (ω : Ordinal.{1}) ^ ((ω : Ordinal.{1}) ^ 2 * ((k : ℕ) : Ordinal.{1})) := by
  rw [omega_pow_two_eq, lift_blkClassOrdinal, omega_pow_two_eq]

/-- Pullback of a tree colouring along an enum `e`, as a symmetric
ordinal-side colouring (diagonal set to `0`). -/
noncomputable def pullbackColouring {ξ : Ordinal.{0}} (e : ξ.ToType → W3Tree fund)
    (χ : Sym2 (W3Tree fund) → Fin 2) : ξ.ToType → ξ.ToType → Fin 2 :=
  fun x y => if x = y then 0 else χ s(e x, e y)

theorem pullbackColouring_of_ne {ξ : Ordinal.{0}}
    (e : ξ.ToType → W3Tree fund) (χ : Sym2 (W3Tree fund) → Fin 2)
    {x y : ξ.ToType} (h : x ≠ y) :
    pullbackColouring e χ x y = χ s(e x, e y) :=
  if_neg h

theorem pullbackColouring_symm {ξ : Ordinal.{0}}
    (e : ξ.ToType → W3Tree fund) (χ : Sym2 (W3Tree fund) → Fin 2)
    (x y : ξ.ToType) :
    pullbackColouring e χ x y = pullbackColouring e χ y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [pullbackColouring_of_ne e χ h,
      pullbackColouring_of_ne e χ (Ne.symm h), Sym2.eq_swap]

/-- Three distinct same-`Blk` trees pairwise colour `1` form a
`Triangle` (sort by `WLT`; good pairs by equal `Blk`). -/
theorem triangle_of_three_sameBlk (hfund : IsFundSeq fund)
    {χ : Sym2 (W3Tree fund) → Fin 2} {n : ℕ} {x y z : W3Tree fund}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hbx : Blk x.1 = n) (hby : Blk y.1 = n) (hbz : Blk z.1 = n)
    (hc : ∀ a, a = x ∨ a = y ∨ a = z →
      ∀ b, b = x ∨ b = y ∨ b = z → a ≠ b → χ s(a, b) = 1) :
    Triangle fund χ := by
  letI : LinearOrder (W3Tree fund) := wltLinearOrder hfund 3
  have hblk : ∀ t, t = x ∨ t = y ∨ t = z → Blk t.1 = n := by
    intro t ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have key : ∀ a b c : W3Tree fund,
      (a = x ∨ a = y ∨ a = z) →
      (b = x ∨ b = y ∨ b = z) →
      (c = x ∨ c = y ∨ c = z) →
      a < b → b < c → Triangle fund χ := by
    intro a b c ha hb hc' hab hbc
    exact ⟨a, b, c, hab, hbc,
      goodPair_of_blk_eq ((hblk a ha).trans (hblk b hb).symm),
      goodPair_of_blk_eq ((hblk a ha).trans (hblk c hc').symm),
      goodPair_of_blk_eq ((hblk b hb).trans (hblk c hc').symm),
      hc a ha b hb (ne_of_lt hab),
      hc a ha c hc' (ne_of_lt (lt_trans hab hbc)),
      hc b hb c hc' (ne_of_lt hbc)⟩
  rcases lt_trichotomy x y with h1 | h1 | h1 <;>
    rcases lt_trichotomy x z with h2 | h2 | h2 <;>
    rcases lt_trichotomy y z with h3 | h3 | h3 <;>
    first
      | exact absurd h1 hxy
      | exact absurd h2 hxz
      | exact absurd h3 hyz
      | exact key x y z (by simp) (by simp) (by simp) h1 h3
      | exact key x z y (by simp) (by simp) (by simp) h2 h3
      | exact key y x z (by simp) (by simp) (by simp) h1 h2
      | exact key y z x (by simp) (by simp) (by simp) h3 h2
      | exact key z x y (by simp) (by simp) (by simp) h2 h1
      | exact key z y x (by simp) (by simp) (by simp) h3 h1

/-- **R3+R1 piece refinement** (conditional on the external premise
`R1Stmt`): a class piece `A ∩ {Blk = n}` of type `≥ ω^(ω²·2m)`
contains a `χ`-0-homogeneous subset `B ⊆ A` inside the same class,
of type exactly `ω^(ω²·m)`, or else `χ` has a triangle. -/
theorem piece_refine_of_R1 (hR1 : R1Stmt) (hfund : IsFundSeq fund)
    {χ : Sym2 (W3Tree fund) → Fin 2} {A : Set (W3Tree fund)}
    {n m : ℕ} (hm : 0 < m)
    (hpiece : ω ^ (ω ^ (2 : Ordinal.{1}) * ((2 * m : ℕ) : Ordinal.{1}))
      ≤ typeW3 fund hfund (A ∩ blkClass fund n)) :
    (∃ B ⊆ A, (∀ x ∈ B, Blk x.1 = n) ∧
      typeW3 fund hfund B
        = ω ^ (ω ^ (2 : Ordinal.{1}) * ((m : ℕ) : Ordinal.{1})) ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → χ s(x, y) = 0) ∨
    Triangle fund χ := by
  classical
  have hP : Ordinal.lift.{1}
        ((ω : Ordinal.{0})
          ^ ((ω : Ordinal.{0}) ^ 2 * ((2 * m : ℕ) : Ordinal.{0})))
      ≤ typeW3 fund hfund (A ∩ blkClass fund n) := by
    rw [lift_omega_pow_two_mul_natCast, omega_pow_two_eq]
    exact hpiece
  obtain ⟨e, heP, hinj, hlt⟩ := exists_enum_of_typeW3_ge hfund hP
  rcases hR1 m hm (pullbackColouring e χ)
      (pullbackColouring_symm e χ) with
    ⟨S, hStype, hShom⟩ | ⟨T, hTcard, hThom⟩
  · left
    refine ⟨e '' S, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact (heP x).1
    · rintro _ ⟨x, -, rfl⟩
      exact (heP x).2
    · rw [typeW3_image_eq_lift hfund hinj hlt S, hStype,
        lift_omega_pow_two_mul_natCast, omega_pow_two_eq]
    · rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩ hne
      have hxy : x ≠ y := fun h => hne (by rw [h])
      have h := hShom x hxS y hyS hxy
      rwa [pullbackColouring_of_ne e χ hxy] at h
  · right
    obtain ⟨a, haT⟩ : T.Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨b, hbT, hba⟩ : ∃ b ∈ T, b ≠ a := by
      by_contra h
      push Not at h
      have hsub : T ⊆ {a} :=
        fun x hx => Finset.mem_singleton.mpr (h x hx)
      have hle := Finset.card_le_card hsub
      simp at hle
      omega
    obtain ⟨c, hcT, hca, hcb⟩ : ∃ c ∈ T, c ≠ a ∧ c ≠ b := by
      by_contra h
      push Not at h
      have hsub : T ⊆ {a, b} := by
        intro x hx
        by_cases hxa : x = a
        · simp [hxa]
        · have hxb : x = b := h x hx hxa
          simp [hxb]
      have hle := Finset.card_le_card hsub
      have h2 : ({a, b} : Finset _).card ≤ 2 := by
        calc ({a, b} : Finset _).card ≤ ({b} : Finset _).card + 1 :=
              Finset.card_insert_le _ _
          _ = 2 := by simp
      omega
    apply triangle_of_three_sameBlk hfund (n := n)
      (x := e a) (y := e b) (z := e c)
    · exact fun h => hba (hinj h).symm
    · exact fun h => hca (hinj h).symm
    · exact fun h => hcb (hinj h).symm
    · exact (heP a).2
    · exact (heP b).2
    · exact (heP c).2
    · intro u hu v hv huv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first
          | exact absurd rfl huv
          | (have h := hThom a haT b hbT (Ne.symm hba)
             rwa [pullbackColouring_of_ne e χ (Ne.symm hba)] at h)
          | (have h := hThom a haT c hcT (Ne.symm hca)
             rwa [pullbackColouring_of_ne e χ (Ne.symm hca)] at h)
          | (have h := hThom b hbT a haT hba
             rwa [pullbackColouring_of_ne e χ hba] at h)
          | (have h := hThom b hbT c hcT (Ne.symm hcb)
             rwa [pullbackColouring_of_ne e χ (Ne.symm hcb)] at h)
          | (have h := hThom c hcT a haT hca
             rwa [pullbackColouring_of_ne e χ hca] at h)
          | (have h := hThom c hcT b hbT hcb
             rwa [pullbackColouring_of_ne e χ hcb] at h)

/-! ## R4: sequence / union assembly (new) -/

/-- Supremum of the piece types: `⨆ j, ω^(ω²·(j+1)) = ω^(ω³)`. -/
theorem iSup_omega_pow_two_mul_succ :
    ⨆ j : ℕ, ω ^ (ω ^ (2 : Ordinal.{1}) * (((j + 1 : ℕ)) : Ordinal.{1}))
      = ω ^ (ω ^ (3 : Ordinal.{1})) := by
  have hmono : StrictMono
      (fun j : ℕ => ω ^ (2 : Ordinal.{1}) * (((j + 1 : ℕ)) : Ordinal.{1})) := by
    intro i j hij
    apply (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono
    exact_mod_cast (by omega : i + 1 < j + 1)
  rw [iSup_omega_opow_of_strictMono hmono]
  congr 1
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro j
    exact (omega_pow_two_mul_natCast_lt (j + 1)).le
  · have h3 : ω ^ (3 : Ordinal.{1}) = ω ^ (2 : Ordinal.{1}) * ω := by
      rw [show (3 : Ordinal.{1}) = 2 + 1 by norm_num, opow_add, opow_one]
    rw [h3, ← iSup_mul_natCast]
    apply Ordinal.iSup_le
    intro n
    cases n with
    | zero => simp
    | succ j =>
      exact Ordinal.le_iSup
        (fun k : ℕ => ω ^ (2 : Ordinal.{1}) * (((k + 1 : ℕ)) : Ordinal.{1})) j

/-- Dependent-choice sequence: `depSeq P step j` is chosen with
bound `N = (depSeq P step (j-1)).1` (and `N = 0` for `j = 0`). -/
noncomputable def depSeq
    (P : ℕ → ℕ → ℕ × Set (W3Tree fund) → Prop)
    (step : ∀ N j, ∃ p, P N j p) : ℕ → ℕ × Set (W3Tree fund)
  | 0 => Classical.choose (step 0 0)
  | j + 1 => Classical.choose (step (depSeq P step j).1 (j + 1))

theorem depSeq_spec
    (P : ℕ → ℕ → ℕ × Set (W3Tree fund) → Prop)
    (step : ∀ N j, ∃ p, P N j p) (j : ℕ) :
    P (if j = 0 then 0 else (depSeq P step (j - 1)).1) j
      (depSeq P step j) := by
  cases j with
  | zero => exact Classical.choose_spec (step 0 0)
  | succ j => exact Classical.choose_spec (step (depSeq P step j).1 (j + 1))

/-- **ClassRefinement from R1** (premise discharged by `R1_proved` in §1):
R2 tail unboundedness + R3 piece refinement give, unless there is a
triangle, homogeneous pieces `B_j` in strictly increasing classes
with types `ω^(ω²·(j+1))`; their union is full-type and
`χ`-0-homogeneous (cross-class pairs by `cross_class_zero`). -/
theorem classRefinement_of_R1 (hR1 : R1Stmt) (hfund : IsFundSeq fund) :
    ClassRefinement (fund := fund) hfund := by
  classical
  intro χ A hA
  by_cases htri : Triangle fund χ
  · exact Or.inr htri
  obtain ⟨hAtype, hAhom⟩ := hA
  let P : ℕ → ℕ → ℕ × Set (W3Tree fund) → Prop := fun N j p =>
    N < p.1 ∧ p.2 ⊆ A ∧ (∀ x ∈ p.2, Blk x.1 = p.1) ∧
      typeW3 fund hfund p.2
        = ω ^ (ω ^ (2 : Ordinal.{1}) * (((j + 1 : ℕ)) : Ordinal.{1})) ∧
      ∀ x ∈ p.2, ∀ y ∈ p.2, x ≠ y → χ s(x, y) = 0
  have step : ∀ N j, ∃ p, P N j p := by
    intro N j
    obtain ⟨n, hNn, hpiece⟩ := tail_unbounded hfund hAtype N (j + 1)
    rcases piece_refine_of_R1 hR1 hfund (χ := χ) (A := A) (n := n)
        (m := j + 1) (by omega) hpiece with
      ⟨B, hBA, hBlk, hBtype, hBhom⟩ | htri'
    · exact ⟨⟨n, B⟩, hNn, hBA, hBlk, hBtype, hBhom⟩
    · exact absurd htri' htri
  set st := depSeq P step with hst
  have hspec : ∀ j, P (if j = 0 then 0 else (st (j - 1)).1) j (st j) :=
    fun j => depSeq_spec P step j
  have hmono : StrictMono (fun j => (st j).1) := by
    apply strictMono_nat_of_lt_succ
    intro j
    have h := (hspec (j + 1)).1
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel] at h
    exact h
  refine Or.inl ⟨⋃ j, (st j).2, ?_, ?_⟩
  · apply le_antisymm
    · exact (typeW3_mono hfund
        (Set.iUnion_subset fun j => (hspec j).2.1)).trans hAtype.le
    · rw [← iSup_omega_pow_two_mul_succ]
      apply Ordinal.iSup_le
      intro j
      rw [← (hspec j).2.2.2.1]
      exact typeW3_mono hfund (Set.subset_iUnion (fun j => (st j).2) j)
  · intro x hx y hy hxy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    by_cases hij : i = j
    · subst hij
      exact (hspec i).2.2.2.2 x hi y hj hxy
    · have hneBlk : Blk x.1 ≠ Blk y.1 := by
        rw [(hspec i).2.2.1 x hi, (hspec j).2.2.1 y hj]
        exact fun h => hij (hmono.injective h)
      exact cross_class_zero hAhom ((hspec i).2.1 hi)
        ((hspec j).2.1 hj) hxy hneBlk

/-- **EM_reduction shape from R1** (premise discharged by `R1_proved` in §1):
R1 + the SameBlkZero special case give `Concl` for every colouring.
The unconditional form is `em_reduction` in §4. -/
theorem em_reduction_of_R1 (hR1 : R1Stmt) (hfund : IsFundSeq fund)
    (hSpecial : ∀ χ' : Sym2 (W3Tree fund) → Fin 2,
      SameBlkZero χ' → Concl hfund χ')
    (χ : Sym2 (W3Tree fund) → Fin 2) : Concl hfund χ :=
  em_reduction_of_classRefinement hfund
    (classRefinement_of_R1 hR1 hfund) hSpecial χ


/-! ## §4. Unconditional EM reduction + `EMReduction` repair

`classRefinement` needs only `hfund`; `em_reduction` needs only
`hfund` + `hSpecial` (the SameBlkZero special case, dichotomy side —
not EM content).  No R1 premise remains anywhere: `hR1` is replaced
by `R1_proved` from §1 at the single call site. -/

/-- **ClassRefinement, unconditional in R1** (only `hfund`). -/
theorem classRefinement (hfund : IsFundSeq fund) :
    ClassRefinement (fund := fund) hfund :=
  classRefinement_of_R1 R1_proved hfund

/-- **EM reduction, unconditional in R1**: the SameBlkZero special
case (`hSpecial`, dichotomy side) gives `Concl` for every colouring.
This is `em_reduction_of_R1` with `hR1` replaced by `R1_proved`. -/
theorem em_reduction (hfund : IsFundSeq fund)
    (hSpecial : ∀ χ' : Sym2 (W3Tree fund) → Fin 2,
      SameBlkZero χ' → Concl hfund χ')
    (χ : Sym2 (W3Tree fund) → Fin 2) : Concl hfund χ :=
  em_reduction_of_R1 R1_proved hfund hSpecial χ

/-! ### Repo `EMReduction` repair (Assembly.lean two-arm definition)

Repo definition (two arms):
`SameBlkZero ∨ (∃ A, typeW3 A = ω^(ω^3) ∧ 0-homogeneous)`.
It is **false** for the constant-`1` colouring: arm 1 fails on a
distinct equal-`Blk` pair, arm 2 fails on any distinct pair of a
full-type set (both give `1 = 0`).  Formalised below as
`not_emReduction_const_one`.  Consequently
`gammaThree_of_treeAssembly`'s `hEM` hypothesis cannot be
discharged as stated.

Two equivalent repairs:

* `EMReductionTri` (recommended) -- add the Triangle third arm;
* `EMReductionNoTri` -- add a `¬ Triangle` premise.
Both follow from `em_reduction` + `hSpecial` (pure logic, since
`Concl = Hom0 ∨ Triangle`), and both plug into the assembly
(`gammaThree_of_treeAssemblyTri` / `gammaThree_of_treeAssemblyNoTri`,
mirroring repo `gammaThree_of_treeAssembly`). -/

/-- **Recommended repair (triangle arm)**: repo `EMReduction` plus
`Triangle`.  SameBlkZero ∨ full-type 0-homogeneous ∨ Triangle. -/
def EMReductionTri (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund)
    (χ : Sym2 (W3Tree fund) → Fin 2) : Prop :=
  SameBlkZero χ ∨
  (∃ A : Set (W3Tree fund), Hom0 hfund χ A) ∨
  Triangle fund χ

/-- Alternative repair (`¬ Triangle` premise): repo `EMReduction` under the
assumption that there is no colour-`1` triangle. -/
def EMReductionNoTri (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund)
    (χ : Sym2 (W3Tree fund) → Fin 2) : Prop :=
  ¬ Triangle fund χ →
    SameBlkZero χ ∨
    (∃ A : Set (W3Tree fund), Hom0 hfund χ A)

/-- The two repairs are equivalent (pure logic, classical). -/
theorem emReductionTri_iff_emReductionNoTri (hfund : IsFundSeq fund)
    (χ : Sym2 (W3Tree fund) → Fin 2) :
    EMReductionTri fund hfund χ ↔ EMReductionNoTri fund hfund χ := by
  classical
  constructor
  · rintro (h | h | h) htri
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h htri
  · intro h
    by_cases htri : Triangle fund χ
    · exact Or.inr (Or.inr htri)
    · rcases h htri with h0 | hA
      · exact Or.inl h0
      · exact Or.inr (Or.inl hA)

/-- `Concl` (Hom0 ∨ Triangle) gives repair A (pure logic). -/
theorem emReductionTri_of_concl {hfund : IsFundSeq fund}
    {χ : Sym2 (W3Tree fund) → Fin 2}
    (h : Concl hfund χ) : EMReductionTri fund hfund χ :=
  Or.inr h

/-- `Concl` gives repair B (pure logic). -/
theorem emReductionNoTri_of_concl {hfund : IsFundSeq fund}
    {χ : Sym2 (W3Tree fund) → Fin 2}
    (h : Concl hfund χ) : EMReductionNoTri fund hfund χ :=
  (emReductionTri_iff_emReductionNoTri hfund χ).mp (emReductionTri_of_concl h)

/-- **`EMReductionTri` discharged** from the unconditional EM reduction:
only `hSpecial` (dichotomy side) remains.  This is the statement
that should replace repo `EMReduction` as the `hEM` hypothesis. -/
theorem emReductionTri_of_hSpecial (hfund : IsFundSeq fund)
    (hSpecial : ∀ χ' : Sym2 (W3Tree fund) → Fin 2,
      SameBlkZero χ' → Concl hfund χ')
    (χ : Sym2 (W3Tree fund) → Fin 2) :
    EMReductionTri fund hfund χ :=
  emReductionTri_of_concl (em_reduction hfund hSpecial χ)

/-- **`EMReductionNoTri` discharged**, same hypotheses. -/
theorem emReductionNoTri_of_hSpecial (hfund : IsFundSeq fund)
    (hSpecial : ∀ χ' : Sym2 (W3Tree fund) → Fin 2,
      SameBlkZero χ' → Concl hfund χ')
    (χ : Sym2 (W3Tree fund) → Fin 2) :
    EMReductionNoTri fund hfund χ :=
  emReductionNoTri_of_concl (em_reduction hfund hSpecial χ)

/-! #### Constant-`1` counterexample to repo `EMReduction`, formalised -/

/-- Three pairwise distinct points in any `P` of type `≥ lift 3`,
via the R3 enum (`exists_enum_of_typeW3_ge` at `ξ = 3`). -/
theorem exists_three_ne_of_lift_three_le (hfund : IsFundSeq fund)
    {P : Set (W3Tree fund)}
    (hP : Ordinal.lift.{1} (3 : Ordinal.{0}) ≤ typeW3 fund hfund P) :
    ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨e, heP, hinj, -⟩ :=
    exists_enum_of_typeW3_ge hfund hP
  obtain ⟨a, ha⟩ := exists_ordOf_eq
    (o := (3 : Ordinal.{0})) (δ := 0) (by norm_num)
  obtain ⟨b, hb⟩ := exists_ordOf_eq
    (o := (3 : Ordinal.{0})) (δ := 1) (by norm_num)
  obtain ⟨c, hc⟩ := exists_ordOf_eq
    (o := (3 : Ordinal.{0})) (δ := 2) (by norm_num)
  have hne : ∀ u v : (3 : Ordinal.{0}).ToType,
      ordOf u ≠ ordOf v → e u ≠ e v :=
    fun u v huv he => huv (by rw [← hinj he])
  refine ⟨e a, heP a, e b, heP b, e c, heP c,
    hne a b ?_, hne a c ?_, hne b c ?_⟩ <;> simp [ha, hb, hc]

/-- `3 ≤ ω ^ e` whenever `1 ≤ e` (at `Ordinal.{1}`). -/
theorem three_le_opow_omega {e : Ordinal.{1}} (he : 1 ≤ e) :
    (3 : Ordinal.{1}) ≤ ω ^ e := by
  calc (3 : Ordinal.{1}) ≤ ω := by
        exact le_of_lt (Ordinal.natCast_lt_omega0 3)
    _ = ω ^ (1 : Ordinal.{1}) := (opow_one ω).symm
    _ ≤ ω ^ e := opow_le_opow_right omega0_pos he

/-- **Repo `EMReduction` is false for the constant-`1` colouring**
(Assembly.lean:6513, two arms).  Arm 1: three distinct points of
`blkLeClass fund 1` (type `ω^(ω^2)`) have `Blk ∈ {0,1}`, so two
share a class; arm 2: a full-type set contains distinct points.
Either way `χ ≡ 1` gives `1 = 0`. -/
theorem not_emReduction_const_one (hfund : IsFundSeq fund) :
    ¬ EMReduction fund hfund (fun _ => 1) := by
  rintro (h0 | ⟨A, hAtype, hAhom⟩)
  · have htype : typeW3 fund hfund (blkLeClass fund 1)
        = ω ^ (ω ^ (2 : Ordinal.{1}) * ((1 : ℕ) : Ordinal.{1})) :=
      typeW3_blkLeClass_eq hfund (le_refl 1)
    have hP : Ordinal.lift.{1} (3 : Ordinal.{0})
        ≤ typeW3 fund hfund (blkLeClass fund 1) := by
      rw [htype]
      have h3 : Ordinal.lift.{1} (3 : Ordinal.{0}) = 3 := by simp
      rw [h3]
      apply three_le_opow_omega
      have hpos : (0 : Ordinal.{1})
          < ω ^ (2 : Ordinal.{1}) * ((1 : ℕ) : Ordinal.{1}) :=
        mul_pos (opow_pos _ omega0_pos) (by norm_num)
      exact Order.one_le_iff_pos.mpr hpos
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
      exists_three_ne_of_lift_three_le hfund hP
    have hx1 : Blk x.1 ≤ 1 := hx
    have hy1 : Blk y.1 ≤ 1 := hy
    have hz1 : Blk z.1 ≤ 1 := hz
    by_cases hbxy : Blk x.1 = Blk y.1
    · have h := h0 x y hxy hbxy
      simp at h
    · by_cases hbxz : Blk x.1 = Blk z.1
      · have h := h0 x z hxz hbxz
        simp at h
      · have hbyz : Blk y.1 = Blk z.1 := by omega
        have h := h0 y z hyz hbyz
        simp at h
  · have hP : Ordinal.lift.{1} (3 : Ordinal.{0})
        ≤ typeW3 fund hfund A := by
      rw [hAtype]
      have h3 : Ordinal.lift.{1} (3 : Ordinal.{0}) = 3 := by simp
      rw [h3]
      apply three_le_opow_omega
      have hpos : (0 : Ordinal.{1}) < ω ^ (3 : Ordinal.{1}) :=
        opow_pos _ omega0_pos
      exact Order.one_le_iff_pos.mpr hpos
    obtain ⟨x, hx, y, hy, -, -, hxy, -, -⟩ :=
      exists_three_ne_of_lift_three_le hfund hP
    have h := hAhom x hx y hy hxy
    simp at h

/-! #### Assembly with the repaired definition (pure logic)

Mirrors repo `gammaThree_of_treeAssembly`
with `hEM : EMReductionTri …` in place of the false two-arm
`EMReduction`.  The new third case (Triangle) is discharged by
repo `triangle_of_treeTriangle`; the other two cases are the repo
proof verbatim. -/

theorem gammaThree_of_treeAssemblyTri {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    (hmono : ∀ γ, Order.IsSuccLimit γ → StrictMono (fund γ))
    (hcof : ∀ γ, Order.IsSuccLimit γ → ⨆ k, fund γ k = γ)
    {col : Sym2 (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType → Fin 2}
    (hEM : EMReductionTri fund hfund (treeColoring fund hfund hmono hcof col))
    (hDich : (∀ T S : W3Tree fund, T ≠ S → Blk T.1 = Blk S.1 →
        treeColoring fund hfund hmono hcof col s(T, S) = 0) →
      (∃ σ, IsWinningArchitect fund σ (treeColoring fund hfund hmono hcof col)) ∨
      BuilderBranch fund hfund (treeColoring fund hfund hmono hcof col))
    (hTSAL3 : (∃ σ, IsWinningArchitect fund σ (treeColoring fund hfund hmono hcof col)) →
      Triangle fund (treeColoring fund hfund hmono hcof col)) :
    (∃ A : Set (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType,
      typeLT A = ω ^ (ω ^ (3 : Ordinal.{0})) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0) ∨
    (∃ x y z : (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      col s(x, y) = 1 ∧ col s(x, z) = 1 ∧ col s(y, z) = 1) := by
  rcases hEM with hEM0 | ⟨A, hAtype, hAhom⟩ | htri
  · rcases hDich hEM0 with ⟨σ, hwin⟩ | ⟨A, hA, hhom, -⟩
    · obtain ⟨T₁, T₂, T₃, h12, h23, -, -, -, hc12, hc13, hc23⟩ :=
        hTSAL3 ⟨σ, hwin⟩
      exact Or.inr (triangle_of_treeTriangle hfund hmono hcof h12 h23 hc12 hc13 hc23)
    · exact Or.inl (homogSet_of_treeHomog hfund hmono hcof hA hhom)
  · exact Or.inl (homogSet_of_treeHomog hfund hmono hcof hAtype hAhom)
  · obtain ⟨T₁, T₂, T₃, h12, h23, -, -, -, hc12, hc13, hc23⟩ := htri
    exact Or.inr (triangle_of_treeTriangle hfund hmono hcof h12 h23 hc12 hc13 hc23)

/-- Same assembly with the alternative repair (`EMReductionNoTri`, `¬ Triangle`
premise) as `hEM`: reduces to `gammaThree_of_treeAssemblyTri` by
the equivalence of the two repairs. -/
theorem gammaThree_of_treeAssemblyNoTri {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    (hmono : ∀ γ, Order.IsSuccLimit γ → StrictMono (fund γ))
    (hcof : ∀ γ, Order.IsSuccLimit γ → ⨆ k, fund γ k = γ)
    {col : Sym2 (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType → Fin 2}
    (hEM : EMReductionNoTri fund hfund (treeColoring fund hfund hmono hcof col))
    (hDich : (∀ T S : W3Tree fund, T ≠ S → Blk T.1 = Blk S.1 →
        treeColoring fund hfund hmono hcof col s(T, S) = 0) →
      (∃ σ, IsWinningArchitect fund σ (treeColoring fund hfund hmono hcof col)) ∨
      BuilderBranch fund hfund (treeColoring fund hfund hmono hcof col))
    (hTSAL3 : (∃ σ, IsWinningArchitect fund σ (treeColoring fund hfund hmono hcof col)) →
      Triangle fund (treeColoring fund hfund hmono hcof col)) :
    (∃ A : Set (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType,
      typeLT A = ω ^ (ω ^ (3 : Ordinal.{0})) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0) ∨
    (∃ x y z : (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      col s(x, y) = 1 ∧ col s(x, z) = 1 ∧ col s(y, z) = 1) :=
  gammaThree_of_treeAssemblyTri hfund hmono hcof
    ((emReductionTri_iff_emReductionNoTri hfund _).mpr hEM) hDich hTSAL3


/-- The `γ = 3` theorem in conditional form with the repaired
`EMReductionTri` hypothesis: mirror of repo
`erdos592GammaThree_of_conditional`, with `hEM` now dischargeable
from `hSpecial` alone via `emReductionTri_of_hSpecial`.  This is the
entry point downstream assembly should consume; the repo two-arm
version's `hEM` cannot be discharged (`not_emReduction_const_one`). -/
theorem erdos592GammaThree_of_conditionalTri
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    (hmono : ∀ γ, Order.IsSuccLimit γ → StrictMono (fund γ))
    (hcof : ∀ γ, Order.IsSuccLimit γ → ⨆ k, fund γ k = γ)
    (hEM : ∀ col : Sym2 (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType → Fin 2,
      EMReductionTri fund hfund (treeColoring fund hfund hmono hcof col))
    (hDich : ∀ col : Sym2 (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType → Fin 2,
      (∀ T S : W3Tree fund, T ≠ S → Blk T.1 = Blk S.1 →
        treeColoring fund hfund hmono hcof col s(T, S) = 0) →
      (∃ σ, IsWinningArchitect fund σ (treeColoring fund hfund hmono hcof col)) ∨
      BuilderBranch fund hfund (treeColoring fund hfund hmono hcof col))
    (hTSAL3 : ∀ col : Sym2 (ω ^ (ω ^ (3 : Ordinal.{0}))).ToType → Fin 2,
      (∃ σ, IsWinningArchitect fund σ (treeColoring fund hfund hmono hcof col)) →
      Triangle fund (treeColoring fund hfund hmono hcof col)) :
    Erdos592GammaThree := by
  show PartitionRel (ω ^ (ω ^ (3 : Ordinal.{0})))
  rw [partitionRel_iff_partitionRelColoring]
  intro col
  exact gammaThree_of_treeAssemblyTri hfund hmono hcof
    (hEM col) (hDich col) (hTSAL3 col)

end EM

end Erdos592
