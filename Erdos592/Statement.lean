/-
Brick 0: the statement of Erdős Problem 592, formalised in Lean.

This file contains *definitions only*, plus one proved lemma: the two
formulations of the partition relation `α → (α, 3)²` given here
(graph style and colouring style) are equivalent.

The Erdős 592 statements themselves (`Erdos592GammaThree`,
`Erdos592ThreeSummandFamily`) are `def`s of `Prop`s — they are the
claims, not theorems. Nothing in this file asserts that they hold.
-/

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Sym.Sym2
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Principal

open Ordinal SimpleGraph

universe u

namespace Erdos592

/-- The partition relation `α → (α, 3)²`, graph formulation.

For every red/blue colouring of the pairs of `α` — encoded as a pair of
complementary simple graphs on the canonical type `α.ToType` — either
there is a red homogeneous set of order type `α`, or there are three
distinct points pairwise joined by blue edges (a blue triangle). -/
def PartitionRel (α : Ordinal.{u}) : Prop :=
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    (∃ s : Set α.ToType, red.IsClique s ∧ typeLT s = α) ∨
    (∃ x y z : α.ToType, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      blue.Adj x y ∧ blue.Adj x z ∧ blue.Adj y z)

/-- The partition relation `α → (α, 3)²`, colouring formulation.

For every colouring `col` of the unordered pairs of `α.ToType` with two
colours (`0` = red, `1` = blue), either there is a set of order type `α`
all of whose pairs have colour `0`, or there are three distinct points
whose three pairs all have colour `1`. -/
def PartitionRelColoring (α : Ordinal.{u}) : Prop :=
  ∀ col : Sym2 α.ToType → Fin 2,
    (∃ A : Set α.ToType, typeLT A = α ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0) ∨
    (∃ x y z : α.ToType, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      col s(x, y) = 1 ∧ col s(x, z) = 1 ∧ col s(y, z) = 1)

/-- The two formulations of the partition relation agree.

This is the only theorem of brick 0: a statement-level equivalence,
proved by transporting colourings to complementary graph pairs and
back. It asserts nothing about whether `PartitionRel α` holds for any
particular `α`. -/
theorem partitionRel_iff_partitionRelColoring (α : Ordinal.{u}) :
    PartitionRel α ↔ PartitionRelColoring α := by
  classical
  constructor
  · intro h col
    -- Colour a pair `0` (red) or `1` (blue); take `red` to be the graph
    -- of `0`-coloured pairs and `blue` its complement.
    let red : SimpleGraph α.ToType :=
      { Adj := fun x y => x ≠ y ∧ col s(x, y) = 0
        symm := ⟨fun _ _ hxy => ⟨hxy.1.symm, by rw [Sym2.eq_swap]; exact hxy.2⟩⟩
        loopless := ⟨fun _ hx => hx.1 rfl⟩ }
    obtain ⟨s, hclique, htype⟩ | ⟨x, y, z, hxy, hxz, hyz, hadjxy, hadjxz, hadjyz⟩ :=
      h red redᶜ isCompl_compl
    · exact Or.inl ⟨s, htype, fun x hx y hy hne => (hclique hx hy hne).2⟩
    · rw [SimpleGraph.compl_adj] at hadjxy hadjxz hadjyz
      have key : ∀ c : Fin 2, c ≠ 0 → c = 1 := by decide
      refine Or.inr ⟨x, y, z, hxy, hxz, hyz, ?_, ?_, ?_⟩
      · exact key _ (fun h0 => hadjxy.2 ⟨hadjxy.1, h0⟩)
      · exact key _ (fun h0 => hadjxz.2 ⟨hadjxz.1, h0⟩)
      · exact key _ (fun h0 => hadjyz.2 ⟨hadjyz.1, h0⟩)
  · intro h red blue hcompl
    -- Turn the pair of complementary graphs into a colouring.
    obtain ⟨A, htype, hmono⟩ | ⟨x, y, z, hxy, hxz, hyz, hxy1, hxz1, hyz1⟩ :=
      h (Sym2.lift ⟨fun x y => if red.Adj x y then (0 : Fin 2) else 1, fun x y => by
        simp [SimpleGraph.adj_comm]⟩)
    · refine Or.inl ⟨A, ?_, htype⟩
      intro x hx y hy hne
      have hcol := hmono x hx y hy hne
      simp only [Sym2.lift_mk] at hcol
      by_contra hadj
      rw [if_neg hadj] at hcol
      exact absurd hcol (by decide)
    · have hnred : ∀ {a b : α.ToType}, (if red.Adj a b then (0 : Fin 2) else 1) = 1 →
          ¬ red.Adj a b := by
        intro a b hab hadj
        rw [if_pos hadj] at hab
        exact absurd hab (by decide)
      have hblue : ∀ {a b : α.ToType}, a ≠ b → ¬ red.Adj a b → blue.Adj a b := by
        intro a b hne hnredab
        have hsup : (red ⊔ blue).Adj a b := by
          rw [hcompl.sup_eq_top]
          simpa using hne
        exact ((SimpleGraph.sup_adj red blue a b).mp hsup).resolve_left hnredab
      simp only [Sym2.lift_mk] at hxy1 hxz1 hyz1
      exact Or.inr ⟨x, y, z, hxy, hxz, hyz,
        hblue hxy (hnred hxy1), hblue hxz (hnred hxz1), hblue hyz (hnred hyz1)⟩

/-- An ordinal is additively indecomposable if it is nonzero and
principal under addition: a sum of two smaller ordinals stays smaller.
(These are exactly the ordinals `ω ^ δ` for `δ` arbitrary, including
`1 = ω ^ 0`; cf. `Ordinal.isPrincipal_add_iff_zero_or_omega0_opow`
in Mathlib, which adds the case `0`.) -/
def AdditivelyIndecomposable (γ : Ordinal.{u}) : Prop :=
  γ ≠ 0 ∧ Ordinal.IsPrincipal (· + ·) γ

/-- `γ` is a sum of exactly three additively indecomposable ordinals. -/
def IsSumOfThreeIndecomposables (γ : Ordinal.{u}) : Prop :=
  ∃ ρ₀ ρ₁ ρ₂ : Ordinal.{u},
    AdditivelyIndecomposable ρ₀ ∧ AdditivelyIndecomposable ρ₁ ∧
    AdditivelyIndecomposable ρ₂ ∧ γ = ρ₀ + ρ₁ + ρ₂

/-- The Erdős 592 partition statement at exponent `γ`: with
`β = ω ^ γ` and `α = ω ^ β`, the relation `α → (α, 3)²`. -/
def Erdos592At (γ : Ordinal.{u}) : Prop :=
  PartitionRel (ω ^ (ω ^ γ))

/-- The first three-summand case of Erdős Problem 592: the statement at
`γ = 3`, i.e. with `β = ω ^ 3`, the relation `ω ^ β → (ω ^ β, 3)²`.

This is a `def` of a `Prop` — the claim made by the companion paper —
not a theorem of this file. -/
def Erdos592GammaThree : Prop :=
  Erdos592At (3 : Ordinal.{0})

/-- The three-summand family statement: Erdős 592's partition relation
holds at every exponent `γ` that is a sum of exactly three additively
indecomposable ordinals.

This is a `def` of a `Prop` — the claim made by the second paper —
not a theorem of this file. -/
def Erdos592ThreeSummandFamily : Prop :=
  ∀ γ : Ordinal.{u}, IsSumOfThreeIndecomposables γ → Erdos592At γ

end Erdos592
