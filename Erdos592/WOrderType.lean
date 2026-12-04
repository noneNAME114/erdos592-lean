/-
Brick 2 (continued): `WLT` is a well-order on `W_γ`, and the order type
`ot(W_γ)`.

Source: Schipperus's thesis (`countable.tex`, § "Representation of
ω^(ω^β)"): `W_γ` is a concrete representation of the ordinal
`ω ^ (ω ^ γ)`, so in particular its order is a well-order. This file
proves that well-foundedness — the step that makes the order type
`ot(W_γ)` definable at all — and computes the first case,
`ot(W_0) = ω`.

The proof is by transfinite induction on `γ`, following the three
cases of the order:

* γ = 0: trees are leaves, compared by terminal value; the order is
  the inverse image of `<` on `ℕ`.
* γ = ζ + 1: trees are nodes with a nonempty list of `W_ζ` successors,
  compared first by successor count, then lexicographically. The list
  comparison (length first, then `ListLex`) is well-founded for any
  well-founded element relation — proved here as `listLengthLex_wf`
  (via `listLex_wf_fixed`, well-foundedness of `ListLex` on lists of
  a fixed length, proved through the lexicographic product
  `Prod.Lex`).
* γ limit: trees are nodes with a single successor; compare the
  successor labels, then recurse. The order is the inverse image of
  `Sigma.Lex` on `Σ ζ : {ζ // ζ < γ}, {T // MemW fund ζ T}`
  (well-founded by `sigmaLex_wf`, via `WellFounded.psigma_lex`).

With well-foundedness in hand, `otW` is the order type of
`{T // MemW fund γ T}` under `wltLinearOrder`, and `otW_zero`
computes it at `γ = 0` through the order isomorphism with `ℕ`.
The successor formula `ot(W_{α+1}) = [ot(W_α)]^ω` and the limit
formula are the next chunk (they need the finite-sequence ordinal
machinery); they are not attempted here.
-/

import Erdos592.WOrderTotal
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Sigma.Lex

open Ordinal

universe u

namespace Erdos592

/- The ladder, pinned to the file's universe `u` for every declaration
below. (Without this, the auto-bound `fund` gets its own universe
parameter and the explicit `WTree.{u}` annotations in the order-type
section fail to unify with it.) -/
variable {fund : Ordinal.{u} → ℕ → Ordinal.{u}}

section ListLexWF

/-- Inversion of `ListLex` on lists with the same head: either the
head is `r`-related to itself, or the tails are lexicographically
related. -/
theorem listLex_cons_iff {α : Type*} {r : α → α → Prop} {a : α} {as bs : List α} :
    ListLex r (a :: as) (a :: bs) ↔ r a a ∨ ListLex r as bs := by
  constructor
  · intro h
    cases h with
    | head h => exact Or.inl h
    | cons h => exact Or.inr h
  · rintro (h | h)
    · exact ListLex.head h
    · exact ListLex.cons h

/-- Inversion of `ListLex` on lists with different heads: only the
head comparison can decide. -/
theorem listLex_head_iff {α : Type*} {r : α → α → Prop} {a b : α} {as bs : List α}
    (hne : a ≠ b) :
    ListLex r (a :: as) (b :: bs) ↔ r a b := by
  constructor
  · intro h
    cases h with
    | head h => exact h
    | cons h => exact absurd rfl hne
  · intro h
    exact ListLex.head h

/-- `ListLex` commutes with `List.map` along an injective function.
(Injectivity is needed: with `f a = f b` but `a ≠ b`, the tails can
decide the mapped comparison while the unmapped one is stuck.) -/
theorem listLex_map {α β : Type*} {r : β → β → Prop} {f : α → β}
    (hf : Function.Injective f) :
    ∀ {l m : List α}, ListLex r (l.map f) (m.map f) ↔
      ListLex (fun a b => r (f a) (f b)) l m := by
  intro l m
  induction l generalizing m with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons a as ih =>
    cases m with
    | nil =>
      constructor
      · intro h; cases h
      · intro h; cases h
    | cons b bs =>
      simp only [List.map_cons]
      by_cases hab : f a = f b
      · have hab' : a = b := hf hab
        subst hab'
        rw [listLex_cons_iff, listLex_cons_iff]
        exact or_congr Iff.rfl ih
      · rw [listLex_head_iff hab,
          listLex_head_iff (fun h => hab (congrArg f h))]

/-- The lexicographic order on a sigma type is well-founded when the
index relation and every fibre relation are. This is `PSigma.Lex`
well-foundedness (`WellFounded.psigma_lex`) transported along the
identification of `Σ` with `Σ'`. -/
theorem sigmaLex_wf {ι : Type*} {α : ι → Type*} {r : ι → ι → Prop}
    {s : ∀ i, α i → α i → Prop} (hr : WellFounded r)
    (hs : ∀ i, WellFounded (s i)) :
    WellFounded (Sigma.Lex r s) := by
  have hps := WellFounded.psigma_lex hr hs
  apply (InvImage.wf
    (fun x : Σ i, α i => (⟨x.1, x.2⟩ : Σ' i, α i)) hps).mono
  intro a b h
  cases h with
  | left a b hij => exact PSigma.Lex.left _ _ hij
  | right a b hab => exact PSigma.Lex.right _ hab

/-- Transport along an equality of list lengths does not change the
underlying list. -/
theorem eqRec_list_fst {α : Type*} {n m : ℕ} (h : n = m) (l : List α)
    (hl : l.length = n) :
    (h.rec ⟨l, hl⟩ : {l : List α // l.length = m}).1 = l := by
  cases h
  rfl

/-- For a well-founded element relation, lexicographic comparison is
well-founded on lists of a fixed length: induction on the length,
through the lexicographic product `Prod.Lex` of the head relation and
the tail relation. -/
theorem listLex_wf_fixed {α : Type*} {r : α → α → Prop} (hwf : WellFounded r) :
    ∀ n : ℕ, WellFounded
      (fun l₁ l₂ : {l : List α // l.length = n} => ListLex r l₁.1 l₂.1) := by
  intro n
  induction n with
  | zero =>
    apply WellFounded.intro
    intro a
    obtain ⟨l, hl⟩ := a
    refine Acc.intro _ (fun ⟨l', hl'⟩ h => ?_)
    cases l with
    | nil => cases h
    | cons x xs => simp at hl
  | succ n ih =>
    let f : {l : List α // l.length = n + 1} → α × {l : List α // l.length = n} :=
      fun ⟨l, hl⟩ => (l.head (by
        intro h
        rw [h] at hl
        simp at hl),
        ⟨l.tail, by simp [List.length_tail, hl]⟩)
    have hwf' : WellFounded (Prod.Lex r
        (fun l₁ l₂ : {l : List α // l.length = n} => ListLex r l₁.1 l₂.1)) :=
      WellFounded.prod_lex hwf ih
    apply (InvImage.wf f hwf').mono
    rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ h
    cases l₁ with
    | nil => simp at hl₁
    | cons x xs =>
      cases l₂ with
      | nil => simp at hl₂
      | cons y ys =>
        cases h with
        | head h => exact Prod.Lex.left _ _ h
        | cons h => exact Prod.Lex.right _ h

/-- Length first, then lexicographic: the successor comparison of
Schipperus's order is well-founded on lists over any well-founded
element relation. The map sends a list to its (length, list) pair in
the sigma type `Σ n, {l // l.length = n}` with the `Sigma.Lex`
order. -/
theorem listLengthLex_wf {α : Type*} {r : α → α → Prop} (hwf : WellFounded r) :
    WellFounded (fun l₁ l₂ : List α =>
      l₁.length < l₂.length ∨ (l₁.length = l₂.length ∧ ListLex r l₁ l₂)) := by
  have hsig : WellFounded (Sigma.Lex (· < ·)
      (fun n : ℕ => fun l₁ l₂ : {l : List α // l.length = n} =>
        ListLex r l₁.1 l₂.1)) :=
    sigmaLex_wf wellFounded_lt (listLex_wf_fixed hwf)
  apply (InvImage.wf
    (fun l : List α => (⟨l.length, ⟨l, rfl⟩⟩ : Σ n, {l : List α // l.length = n}))
    hsig).mono
  intro l₁ l₂ h
  rcases h with h | ⟨hlen, hlex⟩
  · exact Sigma.lex_iff.mpr (Or.inl h)
  · refine Sigma.lex_iff.mpr (Or.inr ⟨hlen, ?_⟩)
    rw [eqRec_list_fst hlen l₁ rfl]
    exact hlex

end ListLexWF

section WLTWellFounded

/-- Schipperus's order on `W_γ` is well-founded, by transfinite
induction on `γ`. -/
theorem wlt_wf (hfund : IsFundSeq fund) :
    ∀ γ : Ordinal.{u}, WellFounded
      (fun a b : {T : WTree.{u} // MemW fund γ T} => WLT a.1 b.1) := by
  intro γ
  exact WellFoundedLT.induction γ (motive := fun γ => WellFounded
      (fun a b : {T : WTree.{u} // MemW fund γ T} => WLT a.1 b.1)) (by
    intro δ ih
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨ζ, hζ⟩ | hδlim
    · -- γ = 0: inverse image of `<` on `ℕ` via the terminal value.
      let toNat : {T : WTree.{u} // MemW fund 0 T} → ℕ :=
        fun a => (memW_zero a.2).choose
      have hiff : ∀ a b : {T : WTree.{u} // MemW fund 0 T},
          WLT a.1 b.1 ↔ toNat a < toNat b := by
        intro a b
        have ha := (memW_zero a.2).choose_spec
        have hb := (memW_zero b.2).choose_spec
        constructor
        · intro h
          rw [ha, hb] at h
          exact wlt_leaf_iff.mp h
        · intro h
          rw [ha, hb]
          exact wlt_leaf_iff.mpr h
      have hrel : (fun a b : {T : WTree.{u} // MemW fund 0 T} => WLT a.1 b.1)
          = InvImage (· < ·) toNat := by
        funext a b
        exact propext (hiff a b)
      rw [hrel]
      exact InvImage.wf toNat wellFounded_lt
    · rw [Order.succ_eq_add_one] at hζ
      subst hζ
      have hltζ : ζ < ζ + 1 := by
        rw [← Order.succ_eq_add_one]
        exact Order.lt_succ _
      have ihζ : WellFounded
          (fun a b : {T : WTree.{u} // MemW fund ζ T} => WLT a.1 b.1) :=
        ih ζ hltζ
      -- γ = ζ + 1: inverse image of the length-first-then-lex order
      -- on the successor lists (as lists of `W_ζ` trees).
      have hchild : ∀ a : {T : WTree.{u} // MemW fund (ζ + 1) T},
          ∃ cs : List {T : WTree.{u} // MemW fund ζ T},
            a.1 = WTree.node (ζ + 1) none (cs.map Subtype.val) := by
        intro a
        obtain ⟨cs, _hne, ha, hch⟩ := memW_succ a.2
        refine ⟨cs.attach.map (fun ⟨c, hc⟩ => ⟨c, hch c hc⟩), ?_⟩
        rw [ha]
        simp [List.map_map]
      let f : {T : WTree.{u} // MemW fund (ζ + 1) T} →
          List {T : WTree.{u} // MemW fund ζ T} :=
        fun a => (hchild a).choose
      have hiff : ∀ a b : {T : WTree.{u} // MemW fund (ζ + 1) T},
          WLT a.1 b.1 ↔ (f a).length < (f b).length ∨
            ((f a).length = (f b).length ∧
              ListLex (fun x y : {T : WTree.{u} // MemW fund ζ T} => WLT x.1 y.1)
                (f a) (f b)) := by
        intro a b
        have ha := (hchild a).choose_spec
        have hb := (hchild b).choose_spec
        rw [ha, hb, wlt_succ_iff]
        simp only [List.length_map]
        exact or_congr Iff.rfl (and_congr Iff.rfl (listLex_map Subtype.val_injective))
      have hrel : (fun a b : {T : WTree.{u} // MemW fund (ζ + 1) T} => WLT a.1 b.1)
          = InvImage (fun l₁ l₂ : List {T : WTree.{u} // MemW fund ζ T} =>
              l₁.length < l₂.length ∨ (l₁.length = l₂.length ∧
                ListLex (fun x y : {T : WTree.{u} // MemW fund ζ T} => WLT x.1 y.1)
                  l₁ l₂)) f := by
        funext a b
        exact propext (hiff a b)
      rw [hrel]
      exact InvImage.wf f (listLengthLex_wf ihζ)
    · -- γ limit: inverse image of `Sigma.Lex` on
      -- `Σ ζ : {ζ // ζ < γ}, {T // MemW fund ζ T}`, sending a tree to
      -- its (successor label, successor) pair.
      have hchild : ∀ a : {T : WTree.{u} // MemW fund δ T},
          ∃ ζ : {ζ : Ordinal.{u} // ζ < δ},
            ∃ c : {T : WTree.{u} // MemW fund ζ.1 T},
              a.1 = WTree.node δ none [c.1] ∧ c.1.label = ζ.1 := by
        intro a
        obtain ⟨k, c, ha, hcI⟩ := isWTree_lim hδlim a.2.1
        have hmem : MemW fund (fund δ k) c := by
          have hc : c ∈ a.1.children := by
            rw [ha]
            simp
          have hc' := memW_child a.2 hc
          rwa [isWTree_root_label hcI] at hc'
        have hpair : c.terminals.Pairwise (· < ·) := by
          have h2 := a.2.2
          rw [ha] at h2
          simpa [WTree.terminals] using h2
        exact ⟨⟨fund δ k, hfund δ hδlim k⟩, ⟨c, ⟨hcI, hpair⟩⟩, ha,
          isWTree_root_label hcI⟩
      let f : {T : WTree.{u} // MemW fund δ T} →
          Σ ζ : {ζ : Ordinal.{u} // ζ < δ}, {T : WTree.{u} // MemW fund ζ.1 T} :=
        fun a => ⟨(hchild a).choose, (hchild a).choose_spec.choose⟩
      have hrec : ∀ {ζ ζ' : {ζ : Ordinal.{u} // ζ < δ}} (h : ζ = ζ')
          (x : {T : WTree.{u} // MemW fund ζ.1 T}),
          (h.rec x : {T : WTree.{u} // MemW fund ζ'.1 T}).1 = x.1 := by
        intro ζ ζ' h x
        cases h
        rfl
      have hiff : ∀ a b : {T : WTree.{u} // MemW fund δ T},
          WLT a.1 b.1 ↔ Sigma.Lex
            (fun x y : {ζ : Ordinal.{u} // ζ < δ} => (x : Ordinal) < (y : Ordinal))
            (fun ζ => fun x y : {T : WTree.{u} // MemW fund ζ.1 T} => WLT x.1 y.1)
            (f a) (f b) := by
        intro a b
        have hPa := (hchild a).choose_spec.choose_spec
        have hPb := (hchild b).choose_spec.choose_spec
        rw [hPa.1, hPb.1, wlt_lim_iff hδlim]
        constructor
        · rintro (h | ⟨heq, h'⟩)
          · exact Sigma.Lex.left _ _
              (show ((f a).1 : Ordinal) < (f b).1 from by
                rw [show ((f a).1 : Ordinal) = (hchild a).choose_spec.choose.1.label
                    from hPa.2.symm,
                  show ((f b).1 : Ordinal) = (hchild b).choose_spec.choose.1.label
                    from hPb.2.symm]
                exact h)
          · refine Sigma.lex_iff.mpr (Or.inr ⟨?_, ?_⟩)
            · exact Subtype.ext (by
                rw [show ((f a).1 : Ordinal) = (hchild a).choose_spec.choose.1.label
                    from hPa.2.symm,
                  show ((f b).1 : Ordinal) = (hchild b).choose_spec.choose.1.label
                    from hPb.2.symm]
                exact heq)
            · rw [hrec]
              exact h'
        · intro h
          rcases Sigma.lex_iff.mp h with h | ⟨heq, hs⟩
          · exact Or.inl (by
              rw [show ((f a).1 : Ordinal) = (hchild a).choose_spec.choose.1.label
                  from hPa.2.symm,
                show ((f b).1 : Ordinal) = (hchild b).choose_spec.choose.1.label
                  from hPb.2.symm] at h
              exact h)
          · refine Or.inr ⟨?_, ?_⟩
            · have := congrArg Subtype.val heq
              rw [show ((f a).1 : Ordinal) = (hchild a).choose_spec.choose.1.label
                  from hPa.2.symm,
                show ((f b).1 : Ordinal) = (hchild b).choose_spec.choose.1.label
                  from hPb.2.symm] at this
              exact this
            · rw [hrec] at hs
              exact hs
      have hwf : WellFounded (Sigma.Lex
          (fun x y : {ζ : Ordinal.{u} // ζ < δ} => (x : Ordinal) < (y : Ordinal))
          (fun ζ => fun x y : {T : WTree.{u} // MemW fund ζ.1 T} => WLT x.1 y.1)) :=
        sigmaLex_wf (InvImage.wf Subtype.val wellFounded_lt)
          (fun ζ => ih ζ.1 ζ.2)
      have hrel : (fun a b : {T : WTree.{u} // MemW fund δ T} => WLT a.1 b.1)
          = InvImage (Sigma.Lex
              (fun x y : {ζ : Ordinal.{u} // ζ < δ} => (x : Ordinal) < (y : Ordinal))
              (fun ζ => fun x y : {T : WTree.{u} // MemW fund ζ.1 T} =>
                WLT x.1 y.1)) f := by
        funext a b
        exact propext (hiff a b)
      rw [hrel]
      exact InvImage.wf f hwf)

end WLTWellFounded

section OrderType

/-- The order on `W_γ` is a well-order: the `LinearOrder` together
with the well-foundedness just proved. -/
theorem wlt_isWellOrder (hfund : IsFundSeq fund) (γ : Ordinal.{u}) :
    IsWellOrder {T : WTree.{u} // MemW fund γ T} (fun a b => WLT a.1 b.1) :=
  @isWellOrder_lt _ (wltLinearOrder hfund γ) ⟨wlt_wf hfund γ⟩

/-- `ot(W_γ)`: the order type of Schipperus's trees at level `γ`.
The trees live in `Type (u + 1)`, so the order type is an
`Ordinal.{u+1}`. -/
noncomputable def otW (hfund : IsFundSeq fund) (γ : Ordinal.{u}) : Ordinal.{u+1} :=
  @Ordinal.type {T : WTree.{u} // MemW fund γ T} (fun a b => WLT a.1 b.1)
    (wlt_isWellOrder hfund γ)

/-- The order isomorphism between `W_0` and `ℕ` (lifted to the
universe of the trees): a `W_0` tree is a leaf, identified with its
terminal value. -/
noncomputable def zeroOrderIso (hfund : IsFundSeq fund) :
    @OrderIso {T : WTree.{u} // MemW fund 0 T} (ULift.{u+1} ℕ)
      (wltLinearOrder hfund 0).toLE inferInstance :=
  letI := wltLinearOrder hfund 0
  { toEquiv :=
      { toFun := fun a => (ULift.up (memW_zero a.2).choose : ULift.{u+1} ℕ)
        invFun := fun n => ⟨WTree.node 0 (some n.down) [],
          memW_zero_iff.mpr ⟨n.down, rfl⟩⟩
        left_inv := by
          intro a
          exact Subtype.ext (memW_zero a.2).choose_spec.symm
        right_inv := by
          intro n
          have h2 : ∀ m : ℕ,
              (memW_zero ((memW_zero_iff (fund := fund)).mpr ⟨m, rfl⟩)).choose = m := by
            intro m
            have h := congrArg WTree.delta
              (memW_zero ((memW_zero_iff (fund := fund)).mpr ⟨m, rfl⟩)).choose_spec
            have h' : m
                = (memW_zero ((memW_zero_iff (fund := fund)).mpr ⟨m, rfl⟩)).choose := by
              simp only [WTree.delta_node, Option.some.injEq] at h
              exact h
            exact h'.symm
          cases n with
          | up m =>
            exact congrArg ULift.up (h2 m) }
    map_rel_iff' := by
      intro a b
      show (ULift.up (memW_zero a.2).choose : ULift.{u+1} ℕ)
          ≤ (ULift.up (memW_zero b.2).choose : ULift.{u+1} ℕ) ↔ a ≤ b
      have ha := (memW_zero a.2).choose_spec
      have hb := (memW_zero b.2).choose_spec
      show (memW_zero a.2).choose ≤ (memW_zero b.2).choose ↔
        WLT a.1 b.1 ∨ a.1 = b.1
      constructor
      · intro h
        rcases lt_or_eq_of_le h with h | h
        · exact Or.inl (by rw [ha, hb]; exact wlt_leaf_iff.mpr h)
        · exact Or.inr (by rw [ha, hb, h])
      · rintro (h | h)
        · have h' : (memW_zero a.2).choose < (memW_zero b.2).choose := by
            rw [ha, hb] at h
            exact wlt_leaf_iff.mp h
          exact le_of_lt h'
        · have h2 : (memW_zero a.2).choose = (memW_zero b.2).choose := by
            rw [ha, hb] at h
            have h3 := congrArg WTree.delta h
            simpa using h3
          exact le_of_eq h2 }

/- The `letI`/`haveI` in the proof below are genuine instances for
typeclass search, not style noise. -/
set_option linter.style.haveILetI false in
/-- `ot(W_0) = ω`: the trees of `W_0` are the leaves, ordered by
terminal value, i.e. a copy of `ℕ`. -/
theorem otW_zero (hfund : IsFundSeq fund) : otW hfund 0 = ω := by
  letI := wltLinearOrder hfund 0
  haveI : WellFoundedLT {T : WTree.{u} // MemW fund 0 T} :=
    ⟨wlt_wf hfund (0 : Ordinal.{u})⟩
  haveI : WellFoundedLT (ULift.{u+1} ℕ) :=
    ⟨InvImage.wf (ULift.down : ULift.{u+1} ℕ → ℕ) wellFounded_lt⟩
  have h1 : typeLT {T : WTree.{u} // MemW fund 0 T} = typeLT (ULift.{u+1} ℕ) :=
    OrderIso.ordinalType_congr (zeroOrderIso hfund)
  have h2 : typeLT (ULift.{u+1} ℕ) = Ordinal.lift (typeLT ℕ) :=
    Ordinal.type_lt_ulift
  have h3 : (Ordinal.lift (typeLT ℕ) : Ordinal.{u+1}) = ω := by
    rw [Ordinal.type_nat_lt, Ordinal.lift_omega0]
  rw [show otW hfund 0 = typeLT {T : WTree.{u} // MemW fund 0 T} from rfl, h1, h2, h3]

end OrderType

end Erdos592
