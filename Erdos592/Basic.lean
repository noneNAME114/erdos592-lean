/-
Brick 1: basic API for the partition relation `α → (α, 3)²`.

Contents:
- the trivial positive cases `PartitionRel 0` and `PartitionRel 1`;
- the elementary negative cases: `PartitionRel (n : Ordinal)` fails for
  every finite `n ≥ 2` (one blue pair, everything else red);
- the counting lemma behind the negative cases: a subset of
  `(n : Ordinal).ToType` of order type `n` is the whole type.

These are the "easy cases" of the Erdős 592 story: the paper cites
Specker for the failure at infinite `ω ^ β` with finite `β ≥ 3`, and
Chang for the positive case at `β = ω`; the finite-ordinal cases here
are the elementary counterparts that can be proved from the definitions
alone.
-/

import Erdos592.Statement
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Enum
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Set.Card

open Ordinal SimpleGraph

universe u

namespace Erdos592

/-- The partition relation holds trivially at `α = 0`: the empty set is
a red clique of order type `0`. -/
theorem partitionRel_zero : PartitionRel 0 := by
  intro red blue _
  refine Or.inl ⟨∅, ?_, ?_⟩
  · intro x hx
    exact absurd hx (Set.notMem_empty x)
  · haveI : IsEmpty (∅ : Set (0 : Ordinal).ToType) :=
      ⟨fun a => (Set.notMem_empty _ a.2).elim⟩
    exact Ordinal.type_eq_zero_of_empty _

/-- The partition relation holds at `α = 1`: any singleton is a red
clique of order type `1`. -/
theorem partitionRel_one : PartitionRel 1 := by
  intro red blue _
  obtain ⟨x⟩ : Nonempty (1 : Ordinal).ToType :=
    Ordinal.nonempty_toType_iff.mpr one_ne_zero
  refine Or.inl ⟨{x}, ?_, ?_⟩
  · intro y hy z hz hne
    rw [Set.mem_singleton_iff.mp hy, Set.mem_singleton_iff.mp hz] at hne
    exact absurd rfl hne
  · haveI : Nonempty (({x} : Set (1 : Ordinal).ToType)) := ⟨⟨x, rfl⟩⟩
    haveI : Subsingleton (({x} : Set (1 : Ordinal).ToType)) :=
      ⟨fun ⟨y, hy⟩ ⟨z, hz⟩ => by
        have hy' : y = x := Set.mem_singleton_iff.mp hy
        have hz' : z = x := Set.mem_singleton_iff.mp hz
        subst hy'; subst hz'
        rfl⟩
    exact Ordinal.type_eq_one_of_unique _

/-- Counting lemma: a subset of `(n : Ordinal).ToType` whose order type
is `n` must be the whole type. -/
lemma eq_univ_of_typeLT_eq_natCast {n : ℕ} {s : Set (↑n : Ordinal).ToType}
    (h : typeLT s = ↑n) : s = Set.univ := by
  by_contra hs
  have hsub : s ⊂ Set.univ := Set.ssubset_univ_iff.mpr hs
  have hfin : (Set.univ : Set (↑n : Ordinal).ToType).Finite := by
    rw [← Cardinal.lt_aleph0_iff_set_finite, Cardinal.mk_univ, Cardinal.mk_toType]
    exact Ordinal.card_lt_aleph0.mpr (Ordinal.natCast_lt_omega0 n)
  have hsfin : s.Finite := hfin.subset hsub.subset
  have hlt : s.encard < (Set.univ : Set (↑n : Ordinal).ToType).encard :=
    hsfin.encard_lt_encard hsub
  have htype : typeLT s = typeLT (↑n : Ordinal).ToType := by
    rw [h, Ordinal.type_toType]
  obtain ⟨e⟩ : Nonempty ((· < · : ↥s → ↥s → Prop) ≃r
      (· < · : (↑n : Ordinal).ToType → (↑n : Ordinal).ToType → Prop)) :=
    Ordinal.type_eq.mp htype
  have henc : s.encard = (Set.univ : Set (↑n : Ordinal).ToType).encard :=
    ENat.card_congr (e.toEquiv.trans (Equiv.Set.univ _).symm)
  rw [henc] at hlt
  exact lt_irrefl _ hlt

/-- The partition relation fails at every finite ordinal `n ≥ 2`.
Counterexample: colour exactly one pair blue and all other pairs red.
A red clique of order type `n` would have to be the whole type (by the
counting lemma) and hence contain the blue pair; a blue triangle would
need three distinct points pairwise joined by the single blue pair. -/
theorem not_partitionRel_of_natCast_two_le {n : ℕ} (hn : 2 ≤ n) :
    ¬ PartitionRel (↑n : Ordinal) := by
  have h0 : (0 : Ordinal) < ↑n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (1 : Ordinal) < ↑n := by exact_mod_cast (by omega : 1 < n)
  have h0' : (0 : Ordinal) < typeLT (↑n : Ordinal).ToType := by
    rw [Ordinal.type_toType]; exact h0
  have h1' : (1 : Ordinal) < typeLT (↑n : Ordinal).ToType := by
    rw [Ordinal.type_toType]; exact h1
  -- The two least points of `(n : Ordinal).ToType`.
  let a : (↑n : Ordinal).ToType :=
    Ordinal.enum (· < · : (↑n : Ordinal).ToType → (↑n : Ordinal).ToType → Prop) ⟨0, h0'⟩
  let b : (↑n : Ordinal).ToType :=
    Ordinal.enum (· < · : (↑n : Ordinal).ToType → (↑n : Ordinal).ToType → Prop) ⟨1, h1'⟩
  have hab : a < b := by
    have h := (Ordinal.enum_lt_enum
      (r := (· < · : (↑n : Ordinal).ToType → (↑n : Ordinal).ToType → Prop))
      (o₁ := ⟨0, Set.mem_Iio.mpr h0'⟩) (o₂ := ⟨1, Set.mem_Iio.mpr h1'⟩)).mpr
      (Subtype.mk_lt_mk.mpr (by exact_mod_cast Nat.zero_lt_one))
    exact h
  have hne : a ≠ b := ne_of_lt hab
  -- The red graph: every pair except `{a, b}`.
  let red : SimpleGraph (↑n : Ordinal).ToType :=
    { Adj := fun x y => x ≠ y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
      symm := ⟨fun _ _ hxy => ⟨hxy.1.symm, by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hxy.2 (Or.inr ⟨rfl, rfl⟩)
        · exact hxy.2 (Or.inl ⟨rfl, rfl⟩)⟩⟩
      loopless := ⟨fun _ hx => hx.1 rfl⟩ }
  intro h
  obtain ⟨s, hclique, htype⟩ | ⟨x, y, z, hxy, hxz, hyz, hadjxy, hadjxz, hadjyz⟩ :=
    h red redᶜ isCompl_compl
  · -- A red clique of order type `n` is the whole type, so it contains
    -- the blue pair `a, b` — contradiction.
    have huniv : s = Set.univ := eq_univ_of_typeLT_eq_natCast htype
    have ha : a ∈ s := huniv.symm ▸ Set.mem_univ a
    have hb : b ∈ s := huniv.symm ▸ Set.mem_univ b
    have hadj : a ≠ b ∧ ¬ ((a = a ∧ b = b) ∨ (a = b ∧ b = a)) := hclique ha hb hne
    exact hadj.2 (Or.inl ⟨rfl, rfl⟩)
  · -- Every blue edge is the pair `{a, b}` in some order; three distinct
    -- points cannot be pairwise joined by it.
    rw [SimpleGraph.compl_adj] at hadjxy hadjxz hadjyz
    have key : ∀ {p q : (↑n : Ordinal).ToType}, p ≠ q → ¬ red.Adj p q →
        (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
      intro p q hpq hnpq
      by_contra hcon
      exact hnpq ⟨hpq, hcon⟩
    obtain hxy' := key hxy hadjxy.2
    obtain hxz' := key hxz hadjxz.2
    have hyz_eq : y = z := by
      rcases hxy' with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;>
        rcases hxz' with ⟨hx2, hz2⟩ | ⟨hx2, hz2⟩
      · rw [hy1, hz2]
      · exact absurd (hx1.symm.trans hx2) hne
      · exact absurd (hx2.symm.trans hx1) hne
      · rw [hy1, hz2]
    exact hyz hyz_eq

/-- Weak monotonicity of the partition relation: if `α → (α, 3)²` and
`β ≤ α`, then every colouring of the pairs of `α` admits a red
homogeneous set of order type `β` (or a blue triangle). The red set is
the initial segment of order type `β` of the red `α`-set, indexed by
`β.ToType` through `typein` and `enum`.

This is *not* monotonicity of `PartitionRel` itself: `PartitionRel β`
can fail while `PartitionRel α` holds — e.g. `β = 2 ≤ ω`, where
`PartitionRel 2` fails (proved above) but `PartitionRel ω` holds by
infinite Ramsey. The red set produced here lives on `α`, not on `β`. -/
theorem partitionRel_weak_mono {α β : Ordinal.{u}} (h : PartitionRel α) (hβα : β ≤ α)
    (red blue : SimpleGraph α.ToType) (hcompl : IsCompl red blue) :
    (∃ s : Set α.ToType, red.IsClique s ∧ typeLT s = β) ∨
      (∃ x y z : α.ToType, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        blue.Adj x y ∧ blue.Adj x z ∧ blue.Adj y z) := by
  rcases h red blue hcompl with ⟨S, hSclique, hStype⟩ | htri
  · -- The initial segment of `S` of order type `β`, indexed by `β.ToType`.
    have hβ : β ≤ typeLT ↥S := by rw [hStype]; exact hβα
    let φ : β.ToType → ↥S := fun i =>
      Ordinal.enum (· < · : ↥S → ↥S → Prop)
        ⟨Ordinal.typein (· < · : β.ToType → β.ToType → Prop) i,
          lt_of_lt_of_le (Ordinal.typein_lt_self i) hβ⟩
    have hφ : StrictMono φ := by
      intro i j hij
      apply (Ordinal.enum_lt_enum (r := (· < · : ↥S → ↥S → Prop))).mpr
      exact Subtype.mk_lt_mk.mpr
        ((Ordinal.typein_lt_typein (· < · : β.ToType → β.ToType → Prop)).mpr hij)
    let T : Set α.ToType := Set.range (fun i : β.ToType => (φ i : α.ToType))
    refine Or.inl ⟨T, ?_, ?_⟩
    · -- `T` is a red clique, as a subset of the clique `S`.
      intro x hx y hy hne
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      exact hSclique (φ i).2 (φ j).2 hne
    · -- `typeLT T = β`: `β.ToType ≃o ↥T` via `φ`.
      let g : β.ToType → ↥T := fun i => ⟨(φ i : α.ToType), ⟨i, rfl⟩⟩
      have hg : StrictMono g := by
        intro i j hij
        show (φ i : α.ToType) < (φ j : α.ToType)
        exact hφ hij
      have hsurj : Function.Surjective g := by
        rintro ⟨x, hx⟩
        obtain ⟨i, hi⟩ := hx
        exact ⟨i, Subtype.ext hi⟩
      have hT : β.ToType ≃o ↥T :=
        OrderIso.ofSurjective (OrderEmbedding.ofStrictMono g hg) hsurj
      rw [show typeLT ↥T = typeLT β.ToType from hT.symm.ordinalType_congr,
        Ordinal.type_toType]
  · exact Or.inr htri

end Erdos592
