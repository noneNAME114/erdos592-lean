/-
Brick 1 (continued): bridge to the formal-conjectures encodings of the
partition relation `α → (α, 3)²`.

Our `PartitionRel α` (brick 0) states the blue side as an explicit
triangle of three points. Formal Conjectures encodes the same relation
in three ways (`FormalConjecturesForMathlib`, commit 9097e2f, imported
here as a path dependency on the local clone — see `lakefile.toml`):

* `OrdinalCardinalRamsey α α 3` — blue side: a blue clique `s` with
  `#s = 3`. This is the exact form used by formal-conjectures'
  statement of Erdős 592 (`FormalConjectures/ErdosProblems/592.lean`,
  whose `answer` is itself a `sorry` placeholder — we bridge only to
  the `FormalConjecturesForMathlib` definitions, never to that file).
* `OrdinalMultiColorRamsey α α 3 1` — the `Sym2`-colouring form with
  one small colour; identified with the cardinal form by
  formal-conjectures' own `ordinalMultiColorRamsey_one_iff_ordinalCardinalRamsey`.
* `OrdinalRamsey α α 3` — blue side: a blue clique of *order type* 3.
  Bridged here via `typeLT_three_of_card_three` /
  `card_three_of_typeLT_three` (order type vs. cardinality of a finite
  set, through `Ordinal.card_type` and `Ordinal.card_eq_ofNat`).

The bridge proved here is statement-level: it identifies our
`PartitionRel` with the independent formal-conjectures encodings, so
the eventual proof of `Erdos592GammaThree` will also settle the
formal-conjectures form of Erdős 592 at `β = ω ^ 3`.
-/

import Erdos592.Statement
import FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph
import FormalConjecturesForMathlib.SetTheory.Ordinal.PartitionRelation
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum

open Ordinal SimpleGraph Cardinal

namespace Erdos592

universe u

/-- A blue triangle is a blue clique of cardinality 3. -/
theorem blue_triangle_is_clique_card_three {α : Ordinal.{u}}
    {blue : SimpleGraph α.ToType} {x y z : α.ToType}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxy' : blue.Adj x y) (hxz' : blue.Adj x z) (hyz' : blue.Adj y z) :
    blue.IsClique ({x, y, z} : Set α.ToType) ∧
      #({x, y, z} : Set α.ToType) = 3 := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact hxy'
    · exact hxz'
    · exact hxy'.symm
    · exact absurd rfl hab
    · exact hyz'
    · exact hxz'.symm
    · exact hyz'.symm
    · exact absurd rfl hab
  · rw [Cardinal.mk_insert (by simp [hxy, hxz]),
      Cardinal.mk_insert (by simp [hyz]), Cardinal.mk_singleton]
    norm_num

/-- A blue clique of cardinality 3 contains a blue triangle. -/
theorem blue_clique_card_three_to_triangle {α : Ordinal.{u}}
    {blue : SimpleGraph α.ToType} {s : Set α.ToType}
    (hclique : blue.IsClique s) (hcard : #s = 3) :
    ∃ x y z : α.ToType, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      blue.Adj x y ∧ blue.Adj x z ∧ blue.Adj y z := by
  have henc : s.encard = 3 := by
    rw [← Set.toENat_cardinalMk, hcard]
    simp
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.mp henc
  exact ⟨x, y, z, hxy, hxz, hyz,
    hclique (by simp) (by simp) hxy,
    hclique (by simp) (by simp) hxz,
    hclique (by simp) (by simp) hyz⟩

/-- Our partition relation is formal-conjectures' cardinal form
`OrdinalCardinalRamsey α α 3` — the form in which Erdős 592 itself
is stated there. -/
theorem partitionRel_iff_ordinalCardinalRamsey (α : Ordinal.{u}) :
    PartitionRel α ↔ OrdinalCardinalRamsey α α 3 := by
  constructor
  · intro h red blue hcompl
    obtain ⟨s, hclique, htype⟩ | ⟨x, y, z, hxy, hxz, hyz, axy, axz, ayz⟩ :=
      h red blue hcompl
    · exact Or.inl ⟨s, hclique, htype⟩
    · obtain ⟨hc, hcard⟩ :=
        blue_triangle_is_clique_card_three hxy hxz hyz axy axz ayz
      exact Or.inr ⟨{x, y, z}, hc, hcard⟩
  · intro h red blue hcompl
    obtain ⟨s, hclique, htype⟩ | ⟨s, hclique, hcard⟩ := h red blue hcompl
    · exact Or.inl ⟨s, hclique, htype⟩
    · exact Or.inr (blue_clique_card_three_to_triangle hclique hcard)

/-- Our partition relation is formal-conjectures' multicolour form
with one small colour, via their own bridge theorem. -/
theorem partitionRel_iff_ordinalMultiColorRamsey_one (α : Ordinal.{u}) :
    PartitionRel α ↔ OrdinalMultiColorRamsey α α 3 1 :=
  (partitionRel_iff_ordinalCardinalRamsey α).trans
    (ordinalMultiColorRamsey_one_iff_ordinalCardinalRamsey α α 3).symm

/-- The order type of a set of cardinality `n` is `n` (via
`Ordinal.card_type`: the cardinal of an order type is the cardinal of
the underlying type). -/
theorem typeLT_eq_of_card_eq {α : Ordinal.{u}} {s : Set α.ToType} {n : ℕ}
    (hcard : #s = n) : typeLT s = n := by
  rw [← Ordinal.card_eq_nat, Ordinal.card_type]
  exact hcard

/-- A set of order type `n` has cardinality `n`. -/
theorem card_eq_of_typeLT_eq {α : Ordinal.{u}} {s : Set α.ToType} {n : ℕ}
    (htype : typeLT s = n) : #s = n := by
  have hct : (typeLT s).card = #s := Ordinal.card_type _
  rw [htype] at hct
  have hn : (n : Ordinal).card = n := Ordinal.card_eq_nat.mpr rfl
  rw [hn] at hct
  exact hct.symm

/-- The order type of a 3-element set is `3`. -/
theorem typeLT_three_of_card_three {α : Ordinal.{u}} {s : Set α.ToType}
    (hcard : #s = 3) : typeLT s = 3 := by
  rw [← Ordinal.card_eq_ofNat, Ordinal.card_type]
  exact hcard

/-- A set of order type `3` has cardinality `3`. -/
theorem card_three_of_typeLT_three {α : Ordinal.{u}} {s : Set α.ToType}
    (htype : typeLT s = 3) : #s = 3 := by
  have hct : (typeLT s).card = #s := Ordinal.card_type _
  rw [htype] at hct
  have h3 : (3 : Ordinal).card = 3 := Ordinal.card_eq_ofNat.mpr rfl
  rw [h3] at hct
  exact hct.symm

/-- Our partition relation is formal-conjectures' ordinal form
`OrdinalRamsey α α 3` — the blue side asks for a blue clique of
order type `3` rather than cardinality `3`. -/
theorem partitionRel_iff_ordinalRamsey (α : Ordinal.{u}) :
    PartitionRel α ↔ OrdinalRamsey α α 3 := by
  constructor
  · intro h red blue hcompl
    obtain ⟨s, hclique, htype⟩ | ⟨x, y, z, hxy, hxz, hyz, axy, axz, ayz⟩ :=
      h red blue hcompl
    · exact Or.inl ⟨s, hclique, htype⟩
    · obtain ⟨hc, hcard⟩ :=
        blue_triangle_is_clique_card_three hxy hxz hyz axy axz ayz
      exact Or.inr ⟨{x, y, z}, hc, typeLT_three_of_card_three hcard⟩
  · intro h red blue hcompl
    obtain ⟨s, hclique, htype⟩ | ⟨s, hclique, htype⟩ := h red blue hcompl
    · exact Or.inl ⟨s, hclique, htype⟩
    · exact Or.inr (blue_clique_card_three_to_triangle hclique
        (card_three_of_typeLT_three htype))

end Erdos592
