/-
Brick 1 (continued): the positive case at `β = ω` (Chang's `ω → (ω, 3)²`).

The infinite Ramsey theorem for pairs, proved from scratch (Mathlib has
no infinite Ramsey theorem): for any red/blue colouring of the pairs of
`ℕ`, either there is an infinite red clique or a blue triangle. The proof
is the classical greedy argument: keep an infinite reservoir `S` and a
current point `x`; the red neighbours of `x` in `S` or the blue neighbours
of `x` in `S` are infinite; in the first case continue inside the red
neighbours, in the second case the blue neighbours already form an
infinite red clique (any blue edge among them would close a blue triangle
with `x`).

Transport to `PartitionRel ω` goes through the bijection `ℕ ≃ ω.ToType`
given by `Ordinal.enum`, and the fact that an infinite subset of
`ω.ToType` has order type `ω`.
-/

import Erdos592.Statement
import Mathlib.SetTheory.Ordinal.Enum
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Data.Set.Card

open Ordinal SimpleGraph Cardinal
open Classical

namespace Erdos592

/-- An infinite subset of `ω.ToType` has order type `ω`. -/
lemma typeLT_eq_omega0_of_infinite {s : Set (ω : Ordinal.{0}).ToType} (hs : s.Infinite) :
    typeLT s = ω := by
  apply le_antisymm
  · calc typeLT s ≤ typeLT (ω : Ordinal.{0}).ToType := Ordinal.type_set_le s
      _ = ω := Ordinal.type_toType ω
  · rcases Ordinal.eq_natCast_or_omega0_le (typeLT s) with ⟨n, hn⟩ | hω
    · exfalso
      have hcard : #↥s < ℵ₀ := by
        have h1 : (typeLT s).card = #↥s := Ordinal.card_type _
        rw [hn] at h1
        rw [← h1]
        exact Ordinal.card_lt_aleph0.mpr (Ordinal.natCast_lt_omega0 n)
      exact hs (Cardinal.lt_aleph0_iff_set_finite.mp hcard)
    · exact hω

/-- The bijection `ℕ → ω.ToType` given by enumerating `ω` (`Ordinal.enum`). -/
noncomputable def natToOmegaToType (n : ℕ) : (ω : Ordinal.{0}).ToType :=
  Ordinal.enum (· < · : (ω : Ordinal.{0}).ToType → (ω : Ordinal.{0}).ToType → Prop)
    ⟨(n : Ordinal), by
      have hn : (n : Ordinal) < typeLT (ω : Ordinal.{0}).ToType := by
        rw [Ordinal.type_toType]
        exact Ordinal.natCast_lt_omega0 n
      exact hn⟩

lemma natToOmegaToType_apply (n : ℕ) :
    natToOmegaToType n = Ordinal.enum
      (· < · : (ω : Ordinal.{0}).ToType → (ω : Ordinal.{0}).ToType → Prop)
      ⟨(n : Ordinal), by
        have hn : (n : Ordinal) < typeLT (ω : Ordinal.{0}).ToType := by
          rw [Ordinal.type_toType]
          exact Ordinal.natCast_lt_omega0 n
        exact hn⟩ := rfl

lemma natToOmegaToType_injective : Function.Injective natToOmegaToType := by
  intro m n hmn
  simp only [natToOmegaToType_apply] at hmn
  have h := (Ordinal.enum
    (· < · : (ω : Ordinal.{0}).ToType → (ω : Ordinal.{0}).ToType → Prop)).injective hmn
  have hcast : (m : Ordinal) = (n : Ordinal) := congrArg Subtype.val h
  exact_mod_cast hcast

lemma natToOmegaToType_surjective : Function.Surjective natToOmegaToType := by
  intro x
  have hx : Ordinal.typein
      (· < · : (ω : Ordinal.{0}).ToType → (ω : Ordinal.{0}).ToType → Prop) x < ω :=
    Ordinal.typein_lt_self x
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hx
  refine ⟨n, ?_⟩
  rw [natToOmegaToType_apply]
  have hsub : (⟨(n : Ordinal), by
        have hn' : (n : Ordinal) < typeLT (ω : Ordinal.{0}).ToType := by
          rw [Ordinal.type_toType]
          exact Ordinal.natCast_lt_omega0 n
        exact hn'⟩ :
      ↥(Set.Iio (Ordinal.type
        (· < · : (ω : Ordinal.{0}).ToType → (ω : Ordinal.{0}).ToType → Prop)))) =
      ⟨Ordinal.typein
        (· < · : (ω : Ordinal.{0}).ToType → (ω : Ordinal.{0}).ToType → Prop) x,
        Ordinal.typein_lt_type _ x⟩ := Subtype.ext hn.symm
  rw [hsub]
  exact Ordinal.enum_typein _ x

/-- The red neighbours of `x` inside `S` (excluding `x` itself). -/
def ramseyRedNbrs (red : SimpleGraph ℕ) (x : ℕ) (S : Set ℕ) : Set ℕ :=
  {y ∈ S | y ≠ x ∧ red.Adj x y}

/-- The blue neighbours of `x` inside `S` (excluding `x` itself). -/
def ramseyBlueNbrs (blue : SimpleGraph ℕ) (x : ℕ) (S : Set ℕ) : Set ℕ :=
  {y ∈ S | y ≠ x ∧ blue.Adj x y}

/-- One greedy step: if the red neighbours of `x` in `S` are infinite,
continue with them; otherwise the blue neighbours are infinite and
already form a red clique, so stop with them. -/
noncomputable def ramseyStep (red blue : SimpleGraph ℕ)
    (st : Set ℕ ⊕ (ℕ × Set ℕ)) : Set ℕ ⊕ (ℕ × Set ℕ) :=
  match st with
  | Sum.inl B => Sum.inl B
  | Sum.inr (x, S) =>
    if hR : (ramseyRedNbrs red x S).Infinite then
      Sum.inr (hR.nonempty.some, ramseyRedNbrs red x S)
    else Sum.inl (ramseyBlueNbrs blue x S)

lemma ramseyStep_inl (red blue : SimpleGraph ℕ) (B : Set ℕ) :
    ramseyStep red blue (Sum.inl B) = Sum.inl B := rfl

lemma ramseyStep_inr (red blue : SimpleGraph ℕ) (x : ℕ) (S : Set ℕ) :
    ramseyStep red blue (Sum.inr (x, S)) =
      (if hR : (ramseyRedNbrs red x S).Infinite then
        Sum.inr (hR.nonempty.some, ramseyRedNbrs red x S)
      else Sum.inl (ramseyBlueNbrs blue x S)) := rfl

/-- The greedy Ramsey recursion: state `n` is either a found infinite red
clique (`inl`) or the current point and reservoir (`inr`). -/
noncomputable def ramseyState (red blue : SimpleGraph ℕ) : ℕ → Set ℕ ⊕ (ℕ × Set ℕ)
  | 0 => Sum.inr (0, Set.univ)
  | n + 1 => ramseyStep red blue (ramseyState red blue n)

/-- Every point of `S` other than `x` is a red or a blue neighbour of `x`. -/
lemma ramseyNbrs_cover (red blue : SimpleGraph ℕ) (hcompl : IsCompl red blue)
    {x : ℕ} {S : Set ℕ} :
    S \ {x} = ramseyRedNbrs red x S ∪ ramseyBlueNbrs blue x S := by
  ext y
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union, ramseyRedNbrs,
    ramseyBlueNbrs, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hyS, hyx⟩
    have hadj : (red ⊔ blue).Adj x y := by
      rw [hcompl.sup_eq_top]
      exact (SimpleGraph.top_adj x y).mpr (Ne.symm hyx)
    rw [SimpleGraph.sup_adj] at hadj
    rcases hadj with h | h
    · exact Or.inl ⟨hyS, hyx, h⟩
    · exact Or.inr ⟨hyS, hyx, h⟩
  · rintro (⟨hyS, hyx, -⟩ | ⟨hyS, hyx, -⟩) <;> exact ⟨hyS, hyx⟩

/-- One greedy step from a point with an infinite reservoir either stops
with an infinite red clique or continues with an infinite sub-reservoir
all of whose points are red-adjacent to the current point. -/
lemma ramseyStep_inr_spec (red blue : SimpleGraph ℕ) (hcompl : IsCompl red blue)
    (hnotri : ¬∃ x y z : ℕ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      blue.Adj x y ∧ blue.Adj x z ∧ blue.Adj y z)
    {x : ℕ} {S : Set ℕ} (hS : S.Infinite) :
    (∃ B : Set ℕ, ramseyStep red blue (Sum.inr (x, S)) = Sum.inl B ∧
      B.Infinite ∧ red.IsClique B) ∨
    (∃ x' S', ramseyStep red blue (Sum.inr (x, S)) = Sum.inr (x', S') ∧
      S'.Infinite ∧ x' ∈ S' ∧ S' ⊆ S ∧ x ∉ S' ∧ ∀ y ∈ S', red.Adj x y) := by
  have hcover : S \ {x} = ramseyRedNbrs red x S ∪ ramseyBlueNbrs blue x S :=
    ramseyNbrs_cover red blue hcompl
  have hSdiff : (S \ {x}).Infinite := hS.sdiff (Set.finite_singleton x)
  by_cases hR : (ramseyRedNbrs red x S).Infinite
  · right
    refine ⟨hR.nonempty.some, ramseyRedNbrs red x S, ?_, hR,
      hR.nonempty.some_mem, ?_, ?_, ?_⟩
    · rw [ramseyStep_inr, dif_pos hR]
    · intro y hy
      exact hy.1
    · intro hxR
      exact hxR.2.1 rfl
    · intro y hy
      exact hy.2.2
  · left
    have hRfin : (ramseyRedNbrs red x S).Finite := Set.not_infinite.mp hR
    have hB : (ramseyBlueNbrs blue x S).Infinite := by
      by_contra hBfin
      rw [Set.not_infinite] at hBfin
      have hfin : (ramseyRedNbrs red x S ∪ ramseyBlueNbrs blue x S).Finite :=
        hRfin.union hBfin
      rw [← hcover] at hfin
      exact hSdiff hfin
    refine ⟨ramseyBlueNbrs blue x S, ?_, hB, ?_⟩
    · rw [ramseyStep_inr, dif_neg hR]
    · intro y hy z hz hyz
      have hby : blue.Adj x y := hy.2.2
      have hbz : blue.Adj x z := hz.2.2
      have hxy : x ≠ y := Ne.symm hy.2.1
      have hxz : x ≠ z := Ne.symm hz.2.1
      by_contra hnotred
      have hblue : blue.Adj y z := by
        have hadj : (red ⊔ blue).Adj y z := by
          rw [hcompl.sup_eq_top]
          exact (SimpleGraph.top_adj y z).mpr hyz
        rw [SimpleGraph.sup_adj] at hadj
        exact hadj.resolve_left hnotred
      exact hnotri ⟨x, y, z, hxy, hxz, hyz, hby, hbz, hblue⟩

/-- The invariant of the greedy recursion: every state is either a found
infinite red clique or a point with an infinite reservoir. -/
lemma ramseyState_spec (red blue : SimpleGraph ℕ) (hcompl : IsCompl red blue)
    (hnotri : ¬∃ x y z : ℕ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      blue.Adj x y ∧ blue.Adj x z ∧ blue.Adj y z)
    (n : ℕ) :
    (∃ B : Set ℕ, ramseyState red blue n = Sum.inl B ∧ B.Infinite ∧ red.IsClique B) ∨
    (∃ x S, ramseyState red blue n = Sum.inr (x, S) ∧ S.Infinite ∧ x ∈ S) := by
  induction n with
  | zero =>
    right
    exact ⟨0, Set.univ, rfl, Set.infinite_univ, Set.mem_univ 0⟩
  | succ n ih =>
    have hsucc : ramseyState red blue (n + 1) =
        ramseyStep red blue (ramseyState red blue n) := rfl
    rw [hsucc]
    rcases ih with ⟨B, hn, hinf, hcl⟩ | ⟨x, S, hn, hinf, hx⟩
    · left
      rw [hn, ramseyStep_inl]
      exact ⟨B, rfl, hinf, hcl⟩
    · rw [hn]
      rcases ramseyStep_inr_spec (x := x) (S := S) red blue hcompl hnotri hinf with
        ⟨B, hB, hinf', hcl'⟩ | ⟨x', S', hS', hinf', hx', -, -, -⟩
      · exact Or.inl ⟨B, hB, hinf', hcl'⟩
      · exact Or.inr ⟨x', S', hS', hinf', hx'⟩

/-- Infinite Ramsey for pairs on `ℕ`: an infinite red clique or a blue triangle. -/
theorem nat_ramsey (red blue : SimpleGraph ℕ) (hcompl : IsCompl red blue) :
    (∃ s : Set ℕ, red.IsClique s ∧ s.Infinite) ∨
    (∃ x y z : ℕ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      blue.Adj x y ∧ blue.Adj x z ∧ blue.Adj y z) := by
  by_cases htri : ∃ x y z : ℕ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      blue.Adj x y ∧ blue.Adj x z ∧ blue.Adj y z
  · exact Or.inr htri
  · by_cases hstop : ∃ n, ∃ B : Set ℕ, ramseyState red blue n = Sum.inl B
    · obtain ⟨n, B, hn⟩ := hstop
      rcases ramseyState_spec red blue hcompl htri n with
        ⟨B', hn', hinf, hcl⟩ | ⟨x, S, hn', hinf, hx⟩
      · rw [hn] at hn'
        cases hn'
        exact Or.inl ⟨B, hcl, hinf⟩
      · rw [hn] at hn'
        cases hn'
    · push Not at hstop
      have hall : ∀ n, ∃ x S, ramseyState red blue n = Sum.inr (x, S) := by
        intro n
        rcases ramseyState_spec red blue hcompl htri n with
          ⟨B, hn, -, -⟩ | ⟨x, S, hn, -, -⟩
        · exact absurd hn (hstop n B)
        · exact ⟨x, S, hn⟩
      choose f g hfg using hall
      have hspec : ∀ n, (g n).Infinite ∧ f n ∈ g n := by
        intro n
        rcases ramseyState_spec red blue hcompl htri n with
          ⟨B, hn, -, -⟩ | ⟨x, S, hn, hinf, hx⟩
        · exact absurd hn (hstop n B)
        · rw [hfg n] at hn
          obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj hn)
          subst h1
          subst h2
          exact ⟨hinf, hx⟩
      have hstep : ∀ n, g (n + 1) ⊆ g n ∧ f n ∉ g (n + 1) ∧
          ∀ y ∈ g (n + 1), red.Adj (f n) y := by
        intro n
        have h1 : ramseyState red blue (n + 1) =
            ramseyStep red blue (Sum.inr (f n, g n)) := by
          rw [show ramseyState red blue (n + 1) =
              ramseyStep red blue (ramseyState red blue n) from rfl, hfg n]
        rcases ramseyStep_inr_spec (x := f n) (S := g n) red blue hcompl htri
            (hspec n).1 with
          ⟨B, hB, -, -⟩ | ⟨x', S', hS', hinf', hx', hsub, hnotmem, hred⟩
        · have h2 := hfg (n + 1)
          rw [h1, hB] at h2
          cases h2
        · have h2 := hfg (n + 1)
          rw [h1, hS'] at h2
          obtain ⟨h1', h2'⟩ := Prod.mk.inj (Sum.inr.inj h2)
          subst h1'
          subst h2'
          exact ⟨hsub, hnotmem, hred⟩
      have hdec : ∀ {n m : ℕ}, n ≤ m → g m ⊆ g n := by
        intro n m hnm
        induction hnm with
        | refl => exact Set.Subset.rfl
        | step hnm ih => exact (hstep _).1.trans ih
      have hne : ∀ {n m : ℕ}, n < m → f n ≠ f m := by
        intro n m hnm hEq
        have hmem : f m ∈ g (n + 1) := hdec (Nat.succ_le_of_lt hnm) (hspec m).2
        have hnot : f n ∉ g (n + 1) := (hstep n).2.1
        rw [← hEq] at hmem
        exact hnot hmem
      have hinj : Function.Injective f := by
        intro a b hab
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with h | h
        · exact (hne h) hab
        · exact (hne h) hab.symm
      left
      refine ⟨Set.range f, ?_, Set.infinite_range_of_injective hinj⟩
      intro x hx y hy hxy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      have hij : i ≠ j := fun h => hxy (by rw [h])
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hstep i).2.2 _ (hdec (Nat.succ_le_of_lt h) (hspec j).2)
      · exact (red.adj_comm _ _).mp
          ((hstep j).2.2 _ (hdec (Nat.succ_le_of_lt h) (hspec i).2))

/-- Pulling back a complementary pair of graphs along an injective map
preserves complementarity. -/
lemma isCompl_comap_of_injective {α β : Type*} {G H : SimpleGraph β}
    (h : IsCompl G H) {f : α → β} (hf : Function.Injective f) :
    IsCompl (G.comap f) (H.comap f) := by
  refine ⟨?_, ?_⟩
  · -- Disjointness: no edge can be both red and blue after pullback.
    intro x hxG hxH
    rw [le_bot_iff]
    ext v w
    simp only [SimpleGraph.bot_adj]
    constructor
    · intro hadj
      have h1 : (G.comap f).Adj v w := hxG hadj
      have h2 : (H.comap f).Adj v w := hxH hadj
      have hadj2 : (G ⊓ H).Adj (f v) (f w) :=
        (SimpleGraph.inf_adj _ _ _ _).mpr
          ⟨(SimpleGraph.comap_adj).mp h1, (SimpleGraph.comap_adj).mp h2⟩
      rw [h.inf_eq_bot] at hadj2
      exact (SimpleGraph.bot_adj _ _).mp hadj2
    · intro hfalse
      exact hfalse.elim
  · -- Codisjointness: every non-loop pair is red or blue after pullback.
    intro x hxG hxH v w hvw
    have hne : f v ≠ f w :=
      fun hh => (SimpleGraph.top_adj _ _).mp hvw (hf hh)
    have hadj : (G ⊔ H).Adj (f v) (f w) := by
      rw [h.sup_eq_top]
      exact (SimpleGraph.top_adj _ _).mpr hne
    rw [SimpleGraph.sup_adj] at hadj
    rcases hadj with h1 | h2
    · exact hxG ((SimpleGraph.comap_adj).mpr h1)
    · exact hxH ((SimpleGraph.comap_adj).mpr h2)

/-- Chang's positive case at `β = ω`: `ω → (ω, 3)²`. -/
theorem partitionRel_omega : PartitionRel (ω : Ordinal.{0}) := by
  intro red blue hcompl
  have hcomplN : IsCompl (red.comap natToOmegaToType) (blue.comap natToOmegaToType) :=
    isCompl_comap_of_injective hcompl natToOmegaToType_injective
  rcases nat_ramsey (red.comap natToOmegaToType) (blue.comap natToOmegaToType) hcomplN with
    ⟨s, hcl, hinf⟩ | ⟨a, b, c, hab, hac, hbc, hadj_ab, hadj_ac, hadj_bc⟩
  · left
    refine ⟨natToOmegaToType '' s, ?_, ?_⟩
    · intro x hx y hy hne
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hab : a ≠ b := by
        rintro rfl
        exact hne rfl
      exact (SimpleGraph.comap_adj).mp (hcl ha hb hab)
    · exact typeLT_eq_omega0_of_infinite
        (hinf.image natToOmegaToType_injective.injOn)
  · right
    exact ⟨natToOmegaToType a, natToOmegaToType b, natToOmegaToType c,
      fun h => hab (natToOmegaToType_injective h),
      fun h => hac (natToOmegaToType_injective h),
      fun h => hbc (natToOmegaToType_injective h),
      (SimpleGraph.comap_adj).mp hadj_ab,
      (SimpleGraph.comap_adj).mp hadj_ac,
      (SimpleGraph.comap_adj).mp hadj_bc⟩

end Erdos592
