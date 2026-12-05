/-
Brick 6 (part 1): the Φ ledger attached to a concrete partial play, and
the settlement of Lemma `lem:nested` at the focus-data level.

Sources: our paper (`erdos592_paper.tex`, §4 Lemma `lem:nested` and §6
"Termination measure and completion", Lemmas `lem:netacct` / `lem:decrease`
and Theorem `thm:completion`).

Formalisation decisions:

* A partial play carries its unfinished nodes as a ledger read off the
  built region: a list of `(label, remaining quota)` pairs, one per
  unfinished node. The multiset image of that list is exactly the
  obligation ledger of brick 5 (`phiOf`), so the whole Φ-account of a
  play focus step is the ledger step `stepLedger` read through the
  list coercion. The step defined here is the ledger image of a focus
  step: it focuses one entry `(α, r+1)` — the quota drops by one, and
  the entry leaves the ledger when the quota hits zero — and books one
  fresh entry `(β, q)` at a strictly smaller label. The extension of
  the play's node list itself (appending the new node with its
  simultaneous label) is a separate operation whose ledger image is
  exactly this step; it arrives with the (S5) data attachment and the
  recovery bridge in the next block.

* Well-formedness of the read-off at γ=3: every label is on the chain
  `{0,1,2,3}`, and a label-`0` entry carries no remaining quota (a
  label-`0` node is terminal). The step preserves well-formedness
  provided the new label is on the chain and a label-`0` new node
  carries quota `0`.

* Lemma `lem:nested`, accounting half: the reservation demand at a focus
  node is the number of *distinct* declaration targets
  (`FocusData.reservedTargets`); coincident targets charge once, and the
  count is bounded by the declaration count `φ(x)`, hence by the
  reservation inequality of `lem:onestep`. The position-level half —
  nested targets below one focus node share the single successor slot
  leading toward them — needs the tree-position machinery of (S4) and
  is the next block's work.
-/

import Erdos592.Phi

open Classical

universe u

namespace Erdos592

section PlayLedger

/-- A partial play together with its Φ-obligation ledger, read off the
built region: one `(label, remaining quota)` pair per unfinished node. -/
structure PlayState where
  play : PartialPlay
  entries : List (Ordinal.{u} × ℕ)

/-- The obligation ledger of a play state: the multiset of its unfinished
nodes' `(label, remaining quota)` pairs. -/
def PlayState.ledger (S : PlayState) : Multiset (Ordinal.{u} × ℕ) := S.entries

/-- Φ of a play state (paper §6): the multiset with `r` copies of the
label `α` for each unfinished node `(α, r)`. -/
def PlayState.phi (S : PlayState) : Multiset Ordinal.{u} := phiOf S.ledger

/-- Well-formedness of the ledger read-off at γ=3: every label is on the
chain `{0,1,2,3}`, and a label-`0` entry carries no remaining quota. -/
def PlayState.WF (S : PlayState) : Prop :=
  ∀ p ∈ S.entries, p.1 ≤ 3 ∧ (p.1 = 0 → p.2 = 0)

/-- The ledger image of a play focus step: focus the entry `(α, r+1)` —
its remaining quota drops by one, and it leaves the ledger when the
quota hits zero — and book one fresh entry `(β, q)`. -/
noncomputable def ledgerStep (entries : List (Ordinal.{u} × ℕ)) (α : Ordinal.{u})
    (r q : ℕ) (β : Ordinal.{u}) : List (Ordinal.{u} × ℕ) :=
  -- The `BEq` instance is pinned to `instBEqOfDecidableEq` so that this
  -- `erase` is syntactically the one in `Multiset.coe_erase` (whose
  -- `List.erase` is elaborated under a `[DecidableEq α]` variable);
  -- the default synthesis would pick `instBEqProd` instead, and the two
  -- instances are not definitionally equal.
  @List.erase (Ordinal.{u} × ℕ) instBEqOfDecidableEq entries (α, r + 1) ++
    (if r = 0 then [] else [(α, r)]) ++ [(β, q)]

/-- The ledger image of a play focus step, as a state update. -/
noncomputable def PlayState.step (S : PlayState) (α : Ordinal.{u}) (r q : ℕ)
    (β : Ordinal.{u}) : PlayState :=
  { play := S.play, entries := ledgerStep S.entries α r q β }

/-- List append commutes with the coercion to multisets (definitional:
`Multiset` addition is list append under the quotient). -/
theorem list_coe_append {α : Type*} (l₁ l₂ : List α) :
    ((l₁ ++ l₂ : List α) : Multiset α) = ↑l₁ + ↑l₂ :=
  rfl

/-- The list-level step is the multiset-level ledger step under the list
coercion. -/
theorem ledgerStep_coe (entries : List (Ordinal.{u} × ℕ)) (α : Ordinal.{u})
    (r q : ℕ) (β : Ordinal.{u}) :
    ((ledgerStep entries α r q β : List (Ordinal.{u} × ℕ)) :
      Multiset (Ordinal.{u} × ℕ)) = stepLedger (↑entries) α r q β := by
  simp only [ledgerStep, stepLedger, list_coe_append, Multiset.coe_erase,
    Multiset.coe_singleton]
  by_cases hr : r = 0
  · rw [if_pos hr, if_pos hr, Multiset.coe_nil]
  · rw [if_neg hr, if_neg hr, Multiset.coe_singleton]

/-- The ledger of a stepped state is the ledger step of the ledger. -/
theorem PlayState.step_ledger (S : PlayState) (α : Ordinal.{u}) (r q : ℕ)
    (β : Ordinal.{u}) :
    (S.step α r q β).ledger = stepLedger S.ledger α r q β :=
  ledgerStep_coe S.entries α r q β

/-- The complete Φ-account of a play focus step (paper Lemma
`lem:netacct` at the play level): exactly one copy of `α` is deleted
and exactly `q` copies of `β` are added; nothing else changes. -/
theorem PlayState.phi_step (S : PlayState) {α β : Ordinal.{u}} {r q : ℕ}
    (h : (α, r + 1) ∈ S.entries) :
    (S.step α r q β).phi = S.phi.erase α + Multiset.replicate q β := by
  have h' : (α, r + 1) ∈ S.ledger := Multiset.mem_coe.mpr h
  show phiOf (S.step α r q β).ledger = (phiOf S.ledger).erase α + Multiset.replicate q β
  rw [PlayState.step_ledger]
  exact phiOf_stepLedger h'

/-- Strict decrease at the play level (paper Lemma `lem:decrease`): every
ledger focus step strictly decreases Φ in the Dershowitz–Manna order. -/
theorem PlayState.phi_step_decrease (S : PlayState) {α β : Ordinal.{u}} {r q : ℕ}
    (h : (α, r + 1) ∈ S.entries) (hβ : β < α) :
    Multiset.IsDershowitzMannaLT (S.step α r q β).phi S.phi := by
  have h' : (α, r + 1) ∈ S.ledger := Multiset.mem_coe.mpr h
  show Multiset.IsDershowitzMannaLT (phiOf (S.step α r q β).ledger) (phiOf S.ledger)
  rw [PlayState.step_ledger]
  exact Erdos592.phi_step_decrease h' hβ

/-- Net accounting at the focused label (paper Lemma `lem:netacct`(i)):
exactly `-1` at `α_y`. -/
theorem PlayState.phi_count_step_self (S : PlayState) {α β : Ordinal.{u}}
    {r q : ℕ} (h : (α, r + 1) ∈ S.entries) (hβ : β < α) :
    (S.step α r q β).phi.count α = S.phi.count α - 1 := by
  have h' : (α, r + 1) ∈ S.ledger := Multiset.mem_coe.mpr h
  show (phiOf (S.step α r q β).ledger).count α = (phiOf S.ledger).count α - 1
  rw [PlayState.step_ledger]
  exact Erdos592.phi_count_step_self h' hβ

/-- Net accounting at the new label (paper Lemma `lem:netacct`(ii)):
exactly `+q` at `α_x`. -/
theorem PlayState.phi_count_step_new (S : PlayState) {α β : Ordinal.{u}}
    {r q : ℕ} (h : (α, r + 1) ∈ S.entries) (hβ : β < α) :
    (S.step α r q β).phi.count β = S.phi.count β + q := by
  have h' : (α, r + 1) ∈ S.ledger := Multiset.mem_coe.mpr h
  show (phiOf (S.step α r q β).ledger).count β = (phiOf S.ledger).count β + q
  rw [PlayState.step_ledger]
  exact Erdos592.phi_count_step_new h' hβ

/-- Net accounting elsewhere (paper Lemma `lem:netacct`(iii)): `0` at
every other label. -/
theorem PlayState.phi_count_step_other (S : PlayState) {α β γ : Ordinal.{u}}
    {r q : ℕ} (h : (α, r + 1) ∈ S.entries)
    (hγα : γ ≠ α) (hγβ : γ ≠ β) :
    (S.step α r q β).phi.count γ = S.phi.count γ := by
  have h' : (α, r + 1) ∈ S.ledger := Multiset.mem_coe.mpr h
  show (phiOf (S.step α r q β).ledger).count γ = (phiOf S.ledger).count γ
  rw [PlayState.step_ledger]
  exact Erdos592.phi_count_step_other h' hγα hγβ

/-- A play state is Φ-complete exactly when every unfinished node has
zero remaining quota — the "end state is complete" half of Theorem
`thm:termination`. -/
theorem PlayState.phi_eq_zero_iff (S : PlayState) :
    S.phi = 0 ↔ ∀ p ∈ S.entries, p.2 = 0 := by
  show phiOf S.ledger = 0 ↔ ∀ p ∈ S.entries, p.2 = 0
  rw [phiOf_eq_zero_iff]
  constructor
  · intro h p hp
    exact h p (Multiset.mem_coe.mpr hp)
  · intro h p hp
    exact h p (Multiset.mem_coe.mp hp)

/-- A live obligation contributes its label to Φ. -/
theorem PlayState.mem_phi_of_mem (S : PlayState) {e : Ordinal.{u} × ℕ}
    (h : e ∈ S.entries) (hpos : 0 < e.2) : e.1 ∈ S.phi := by
  obtain ⟨r, hr⟩ : ∃ r, e.2 = r + 1 := ⟨e.2 - 1, by omega⟩
  have h' : (e.1, r + 1) ∈ S.ledger := by
    rw [← hr]
    exact Multiset.mem_coe.mpr h
  exact mem_phiOf_of_mem h'

/-- Membership in a stepped state's entry list: the old entries minus the
focused one, the focused entry with its quota decreased (unless it is
spent), and the fresh entry. -/
theorem PlayState.mem_step_entries (S : PlayState) {p : Ordinal.{u} × ℕ}
    {α β : Ordinal.{u}} {r q : ℕ} :
    p ∈ (S.step α r q β).entries ↔
      p ∈ @List.erase (Ordinal.{u} × ℕ) instBEqOfDecidableEq S.entries (α, r + 1) ∨
        p ∈ (if r = 0 then [] else [(α, r)]) ∨ p ∈ [(β, q)] := by
  simp only [PlayState.step, ledgerStep, List.mem_append, or_assoc]

/-- The empty partial play: no nodes, no unfinished obligations. -/
def PlayState.empty : PlayState :=
  { play := ⟨[], fun _ => [], fun _ => isHBig_nil⟩, entries := [] }

/-- Φ of the empty play state vanishes. -/
theorem PlayState.phi_empty : PlayState.empty.phi = 0 :=
  phiOf_zero

/-- A ledger focus step preserves well-formedness, provided the new label
is on the γ=3 chain and a label-`0` new node carries quota `0`. -/
theorem PlayState.step_wf (S : PlayState) (hS : S.WF) {α β : Ordinal.{u}}
    {r q : ℕ} (h : (α, r + 1) ∈ S.entries) (hβ3 : β ≤ 3) (hq0 : β = 0 → q = 0) :
    (S.step α r q β).WF := by
  have hα := hS (α, r + 1) h
  have hα0 : α ≠ 0 := fun ha => by
    have h0 := hα.2 ha
    simp at h0
  intro p hp
  rw [PlayState.mem_step_entries] at hp
  rcases hp with hp | hp | hp
  · exact hS p (@List.mem_of_mem_erase _ instBEqOfDecidableEq _ _ _ hp)
  · by_cases hr : r = 0
    · rw [if_pos hr] at hp
      simp at hp
    · rw [if_neg hr, List.mem_singleton] at hp
      subst hp
      exact ⟨hα.1, fun ha => absurd ha hα0⟩
  · rw [List.mem_singleton] at hp
    subst hp
    exact ⟨hβ3, hq0⟩

/-- A ledger focus step preserves the γ=3 support bound on Φ: the
deleted label was already in Φ, and the new label is strictly smaller. -/
theorem PlayState.supported3_phi_step (S : PlayState) {α β : Ordinal.{u}}
    {r q : ℕ} (h : (α, r + 1) ∈ S.entries) (hβ : β < α)
    (hsup : Supported3 S.phi) :
    Supported3 (S.step α r q β).phi := by
  have h' : (α, r + 1) ∈ S.ledger := Multiset.mem_coe.mpr h
  show Supported3 (phiOf (S.step α r q β).ledger)
  rw [PlayState.step_ledger]
  exact supported3_phiOf_stepLedger h' hβ hsup

/-- At γ=3, a play focus step strictly decreases the count vector in
descending lexicographic order (paper §6, Lemmas `lem:netacct` /
`lem:decrease` in count-vector form at the play level). -/
theorem PlayState.countVecLT_step (S : PlayState) {α β : Ordinal.{u}}
    {r q : ℕ} (h : (α, r + 1) ∈ S.entries) (hβ : β < α)
    (hsup : Supported3 S.phi) :
    countVecLT (countVec3 (S.step α r q β).phi) (countVec3 S.phi) :=
  (dm_iff_countVecLT (S.supported3_phi_step h hβ hsup) hsup).mp
    (S.phi_step_decrease h hβ)

end PlayLedger

section NestedTargets

/-- The distinct declaration targets at a focus node (paper Lemma
`lem:nested`): the outstanding declarations of the two games, as a set of
target node indices. Coincident targets count once; nested targets are
charged node by node, never twice. -/
def FocusData.reservedTargets (F : FocusData) : Finset ℕ :=
  F.decl₁.toFinset ∪ F.decl₂.toFinset

/-- Single charge (paper Lemma `lem:nested`, accounting half): the number
of distinct declaration targets is at most the declaration count `φ(x)`. -/
theorem FocusData.reservedTargets_card_le_declCount (F : FocusData) :
    F.reservedTargets.card ≤ F.declCount := by
  cases h1 : F.decl₁ with
  | none =>
    cases h2 : F.decl₂ with
    | none => simp [FocusData.reservedTargets, FocusData.declCount, Option.toFinset, h1, h2]
    | some b => simp [FocusData.reservedTargets, FocusData.declCount, Option.toFinset, h1, h2]
  | some a =>
    cases h2 : F.decl₂ with
    | none => simp [FocusData.reservedTargets, FocusData.declCount, Option.toFinset, h1, h2]
    | some b =>
      have hle : ({a} ∪ {b} : Finset ℕ).card ≤ 1 + 1 :=
        le_trans (Finset.card_union_le _ _) (by simp)
      simpa [FocusData.reservedTargets, FocusData.declCount, Option.toFinset, h1, h2] using hle

/-- The reservation inequality in target form (paper Lemma `lem:onestep`
via Lemma `lem:nested`): any demand charging at most one successor
position per distinct declaration target is bounded by the total number
of successor positions the step creates. -/
theorem FocusData.reservation_le_targets (F : FocusData) {ρ : ℕ}
    (hρ : ρ ≤ F.reservedTargets.card) : ρ ≤ F.cardA + F.cardB :=
  F.reservation_le (le_trans hρ F.reservedTargets_card_le_declCount)

end NestedTargets

end Erdos592
