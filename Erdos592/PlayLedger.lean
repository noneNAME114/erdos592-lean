/-
Brick 6 (part 1): the Φ ledger attached to a concrete partial play, and
the settlement of Lemma `lem:nested` at the focus-data level.

Brick 6 (part 2): the position-level half of Lemma `lem:nested` (nested
targets share one successor slot; nesting creates no additional demand),
the (S5) data attachment and the complete (EXT) at the state layer
(designation + data table + strong state ⟹ legal exact focus step), and
the recovery bridge in its focus-data half (the canonical step writes
exactly the label induced by its focus data).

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

Brick 6 (part 3): the partition half of the recovery bridge — a built
region carries one `X`-set per position for each game, and fulfilled
exactness (E) is the statement that every written label equals the
`Δ`-label recovered from the region's own data (`Region.Exact`, with
leaf / successor / limit characterizations and the empty-`X` base case
in which the written label is forced to be the singleton terminal
index) — and the ledger/build-state correspondence: a play state is
unfinished exactly when the build state has a pending position, read
through the multiset of positive remaining quotas on both sides
(`PlayState.TracksBuild`), with the completion-facing collapse that a
completed play under the correspondence has no pending position.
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

section NestedPositions

/-- The successor slot of a focus position `p` on the way to a target
position `t`: the child index of `p` at depth `|p|` in `t`, when `t`
lies strictly below `p`. Positions are paths from the root (`List ℕ`);
this is the position-level reading of paper Lemma `lem:nested`: nested
targets below one focus node share the single successor slot leading
toward them. -/
def childToward (p t : List ℕ) : Option ℕ := t[p.length]?

/-- A target strictly below the focus position has a successor slot. -/
theorem childToward_eq_some_of_prefix {p t : List ℕ} (_hp : p <+: t)
    (hlt : p.length < t.length) : ∃ k, childToward p t = some k := by
  refine ⟨t[p.length], ?_⟩
  show t[p.length]? = some t[p.length]
  exact List.getElem?_eq_getElem hlt

/-- Nested targets charge the same successor slot (paper Lemma `lem:nested`,
position-level half): if `t₁` lies below `p` and `t₂` lies below `t₁`,
then the slot of `p` toward `t₁` is the slot of `p` toward `t₂`. -/
theorem nested_share_slot {p t₁ t₂ : List ℕ} (_h1 : p <+: t₁) (h12 : t₁ <+: t₂)
    (hlt : p.length < t₁.length) : childToward p t₁ = childToward p t₂ := by
  obtain ⟨r, hr⟩ := h12
  show t₁[p.length]? = t₂[p.length]?
  rw [← hr]
  exact (List.getElem?_append_left hlt).symm

/-- If `t` lies below `p` and its slot at `p` is `k`, then the successor
position `p ++ [k]` lies on the way to `t`. -/
theorem prefix_cons_of_get? {p t : List ℕ} {k : ℕ} (hp : p <+: t)
    (hk : t[p.length]? = some k) : p ++ [k] <+: t := by
  obtain ⟨s, rfl⟩ := hp
  have hs : s ≠ [] := by
    rintro rfl
    rw [List.append_nil, List.getElem?_eq_none_iff.mpr (Nat.le_refl _)] at hk
    exact Option.some_ne_none _ hk.symm
  obtain ⟨k', s', rfl⟩ := List.exists_cons_of_ne_nil hs
  have hlt2 : p.length < (p ++ (k' :: s')).length := by
    rw [List.length_append, List.length_cons]
    omega
  have hget : (p ++ (k' :: s'))[p.length] = k' := by
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp
  have hk2 : (p ++ (k' :: s'))[p.length]? = some k' := by
    rw [List.getElem?_eq_getElem hlt2, hget]
  rw [hk2] at hk
  have hkk : k' = k := Option.some.inj hk
  subst hkk
  exact ⟨s', by simp [List.append_assoc]⟩

/-- Ancestor-first serialization (paper Lemma `lem:nested`): if the target
`t₁` lies below the focus position `p` and `t₂` lies below `t₁`, then the
ancestor's step reserves exactly the one successor position `p ++ [k]`
leading toward the descendant target. -/
theorem reserved_slot_leads_to_descendant {p t₁ t₂ : List ℕ} (h1 : p <+: t₁)
    (h12 : t₁ <+: t₂) (hlt : p.length < t₁.length) :
    ∃ k, childToward p t₁ = some k ∧ p ++ [k] <+: t₂ := by
  obtain ⟨k, hk⟩ := childToward_eq_some_of_prefix h1 hlt
  refine ⟨k, hk, ?_⟩
  have h2 : p <+: t₂ := h1.trans h12
  have hk2 : childToward p t₂ = some k := by
    rw [← nested_share_slot h1 h12 hlt]
    exact hk
  exact prefix_cons_of_get? h2 hk2

/-- The successor slots charged by the outstanding declarations at focus
position `p`, under a target-position assignment `τ` (each declaration
target index `n` denotes the tree position `τ n`): each target below `p`
charges the single slot `childToward p (τ n)`; nested targets charge the
same slot, so reservation demand is charged node by node and does not
accumulate with nesting depth. -/
def FocusData.reservedSlots (F : FocusData) (τ : ℕ → List ℕ) (p : List ℕ) :
    Finset ℕ :=
  F.reservedTargets.biUnion fun n => (childToward p (τ n)).toFinset

/-- The charged slots are bounded by the declaration count (paper Lemma
`lem:onestep` via Lemma `lem:nested`): at most one slot per distinct
declaration target, hence at most `φ(x) ≤ 2`. -/
theorem FocusData.reservedSlots_card_le_declCount (F : FocusData)
    (τ : ℕ → List ℕ) (p : List ℕ) :
    (F.reservedSlots τ p).card ≤ F.declCount := by
  have h1 : (F.reservedSlots τ p).card ≤
      ∑ n ∈ F.reservedTargets, (childToward p (τ n)).toFinset.card := by
    show (F.reservedTargets.biUnion fun n => (childToward p (τ n)).toFinset).card ≤ _
    exact Finset.card_biUnion_le
  have h2 : ∀ n ∈ F.reservedTargets, (childToward p (τ n)).toFinset.card ≤ 1 := by
    intro n _
    cases h : childToward p (τ n) <;> simp
  have h3 : ∑ n ∈ F.reservedTargets, (childToward p (τ n)).toFinset.card ≤
      F.reservedTargets.card := by
    calc ∑ n ∈ F.reservedTargets, (childToward p (τ n)).toFinset.card
        ≤ ∑ _n ∈ F.reservedTargets, 1 := Finset.sum_le_sum h2
      _ = F.reservedTargets.card := by simp
  exact le_trans (le_trans h1 h3) F.reservedTargets_card_le_declCount

/-- Two nested declaration targets charge a single slot (paper Lemma
`lem:nested`, collapse form): the ancestor's and the descendant's targets
share the slot `k`, the reserved successor position `p ++ [k]` lies on
the way to the descendant, and every charged slot is that one slot. -/
theorem FocusData.nested_declarations_single_slot (F : FocusData)
    (τ : ℕ → List ℕ) (p : List ℕ) {a b : ℕ} (h1 : F.decl₁ = some a)
    (h2 : F.decl₂ = some b) (hp : p <+: τ a) (h12 : τ a <+: τ b)
    (hlt : p.length < (τ a).length) :
    ∃ k, childToward p (τ a) = some k ∧ childToward p (τ b) = some k ∧
      p ++ [k] <+: τ b ∧ F.reservedSlots τ p ⊆ {k} := by
  obtain ⟨k, hk, hlead⟩ := reserved_slot_leads_to_descendant hp h12 hlt
  have hkb : childToward p (τ b) = some k := by
    rw [← nested_share_slot hp h12 hlt]
    exact hk
  refine ⟨k, hk, hkb, hlead, ?_⟩
  intro x hx
  simp only [FocusData.reservedSlots, Finset.mem_biUnion] at hx
  obtain ⟨n, hn, hnx⟩ := hx
  simp only [FocusData.reservedTargets, h1, h2, Option.toFinset_some,
    Finset.mem_union, Finset.mem_singleton] at hn
  cases hcn : childToward p (τ n) with
  | none => simp only [hcn, Option.toFinset_none, Finset.notMem_empty] at hnx
  | some k' =>
    simp only [hcn, Option.toFinset_some, Finset.mem_singleton] at hnx
    rcases hn with rfl | rfl
    · have hkk : k' = k := Option.some.inj (hcn.symm.trans hk)
      exact Finset.mem_singleton.mpr (hnx.trans hkk)
    · have hkk : k' = k := Option.some.inj (hcn.symm.trans hkb)
      exact Finset.mem_singleton.mpr (hnx.trans hkk)

/-- Nesting creates no additional demand (paper Lemma `lem:nested`): two
nested declaration targets together charge at most one successor slot. -/
theorem FocusData.nested_declarations_card_le_one (F : FocusData)
    (τ : ℕ → List ℕ) (p : List ℕ) {a b : ℕ} (h1 : F.decl₁ = some a)
    (h2 : F.decl₂ = some b) (hp : p <+: τ a) (h12 : τ a <+: τ b)
    (hlt : p.length < (τ a).length) :
    (F.reservedSlots τ p).card ≤ 1 := by
  obtain ⟨k, -, -, -, hsub⟩ :=
    F.nested_declarations_single_slot τ p h1 h2 hp h12 hlt
  exact le_trans (Finset.card_le_card hsub) (by simp)

end NestedPositions

section DataAttachment

/-- The node of a tree at a position path: `T.atPath p` is the subtree of
`T` reached by following the child indices of `p` from the root. This is
the bridge between the (S4) position language (`List ℕ` paths, brick 4)
and the (S5) focus data, whose `pos` names the focus node itself. -/
def WTree.atPath (T : WTree.{u}) : List ℕ → Option WTree.{u}
  | [] => some T
  | k :: p => (T.children[k]?).bind fun c => c.atPath p

theorem WTree.atPath_nil (T : WTree.{u}) : T.atPath [] = some T := rfl

theorem WTree.atPath_cons (T : WTree.{u}) (k : ℕ) (p : List ℕ) :
    T.atPath (k :: p) = (T.children[k]?).bind fun c => c.atPath p := rfl

/-- Unfolding a `bind` under `isSome`: the bound computation succeeds
exactly when the option holds a value whose image succeeds. -/
theorem isSome_bind_iff {α β : Type*} {o : Option α} {f : α → Option β} :
    (o.bind f).isSome ↔ ∃ a, o = some a ∧ (f a).isSome := by
  cases o <;> simp

/-- Ancestor positions are reachable whenever a descendant is: if the node
at `q` exists, then the node at any prefix `p` of `q` exists. This is the
ancestor-first half of the (S4)/(S5) hookup — a designated descendant
position guarantees its ancestor focus nodes are addressable. -/
theorem WTree.atPath_some_of_prefix {T : WTree.{u}} {p q : List ℕ} (hp : p <+: q)
    (hq : (T.atPath q).isSome) : (T.atPath p).isSome := by
  induction p generalizing T q with
  | nil => simp [WTree.atPath]
  | cons k p ih =>
    obtain ⟨r, hr⟩ := hp
    rw [List.cons_append] at hr
    subst hr
    rw [WTree.atPath_cons] at hq ⊢
    rw [isSome_bind_iff] at hq
    obtain ⟨c, hc, hcs⟩ := hq
    have hp' : p <+: p ++ r := ⟨r, rfl⟩
    have h := ih hp' hcs
    rw [isSome_bind_iff]
    exact ⟨c, hc, h⟩

/-- A data table for (S5): the focus data attached to each position of a
tree, when present. One table per tree in the full story; here a single
table indexed by position, with the tree named alongside it. -/
abbrev DataTable := List ℕ → Option FocusData

/-- A build state is incomplete when it has a pending position — a created
node with positive remaining quota still has its next successor slot to
create (paper §4, (EXT) hypothesis). -/
def BuildState.Incomplete (S : BuildState) : Prop := S.pending.Nonempty

/-- The complete (EXT) at the current state layer (paper Theorem `thm:ext`):
an incomplete build state — a pending position exists — whose data table
carries `σ`-compatible focus data at the designated position, together
with a strong state (which carries (S1)/(S2) in its play and (S3) in its
invariant; the one-step construction itself consumes only the bound on
values used so far), admits a legal focus step at that position, and the
step is exact. The designated position comes from (S4); the data from
(S5); the step from Lemma `lem:onestep` via `strongPlay_step`. -/
theorem exists_step_at_designated (S : StrongPlay) (B : BuildState)
    (T : WTree.{0}) (tab : DataTable) (hinc : B.Incomplete)
    (hdata : ∀ q, B.IsDesignated q →
      ∃ F : FocusData, tab q = some F ∧ F.Legal ∧ T.atPath q = some F.pos.1) :
    ∃ q, B.IsDesignated q ∧ ∃ F : FocusData, tab q = some F ∧
      T.atPath q = some F.pos.1 ∧
      ∃ Tp : FocusStep, Tp.data = F ∧ Tp.IsLegal S.bound ∧ Tp.Exact S.bound := by
  obtain ⟨q, hq⟩ := B.exists_designated hinc
  obtain ⟨F, hFtab, hFlegal, hFatt⟩ := hdata q hq
  obtain ⟨Tp, hTdata, hTlegal, hTexact⟩ := strongPlay_step S F hFlegal
  exact ⟨q, hq, F, hFtab, hFatt, Tp, hTdata, hTlegal, hTexact⟩

end DataAttachment

section LevelAtPath

/-- The `atPath` API for the level constructors of brick 7 (B′): a
position `[i]` / `[i, j]` / `[i, j, k]` in a `levelOne` / `levelTwo` /
`levelThree` tree reads off exactly the child built from the
corresponding entry of the nested terminal-value table. This is the
addressing the assembly wiring needs: a focus step at a position of a
(B′)-built `W_3` tree names its node by table lookup, and the node it
finds is a genuine `W_2` / `W_1` / `W_0` tree at the expected label
(the `IsWTree` / `MemW` forms below), with the label readable off the
position (`Region.labelAt` agrees with these values). -/

theorem atPath_succNode (k : ℕ) (cs : List WTree.{u}) (i : ℕ) :
    (succNode k cs).atPath [i] = cs[i]? := by
  rw [WTree.atPath_cons]
  rw [show (succNode k cs).children = cs from rfl]
  cases h : cs[i]? with
  | none => rfl
  | some c => rfl

theorem atPath_levelOne (ns : List ℕ) (i : ℕ) :
    (levelOne ns).atPath [i] =
      (ns[i]?).map fun n => WTree.node 0 (some n) [] := by
  show (succNode 0 (ns.map fun n => WTree.node 0 (some n) [])).atPath [i] = _
  rw [atPath_succNode, List.getElem?_map]

theorem atPath_levelTwo (groups : List (List ℕ)) (i : ℕ) :
    (levelTwo groups).atPath [i] = (groups[i]?).map levelOne := by
  show (succNode 1 (groups.map levelOne)).atPath [i] = _
  rw [atPath_succNode, List.getElem?_map]

theorem atPath_levelThree (groups : List (List (List ℕ))) (i : ℕ) :
    (levelThree groups).atPath [i] = (groups[i]?).map levelTwo := by
  show (succNode 2 (groups.map levelTwo)).atPath [i] = _
  rw [atPath_succNode, List.getElem?_map]

theorem atPath_levelTwo_pair (groups : List (List ℕ)) (i j : ℕ) :
    (levelTwo groups).atPath [i, j] =
      (groups[i]?).bind fun g => (g[j]?).map fun n => WTree.node 0 (some n) [] := by
  rw [WTree.atPath_cons, children_levelTwo, List.getElem?_map]
  cases h : groups[i]? with
  | none => rfl
  | some g =>
    show (levelOne g).atPath [j] =
      (g[j]?).map fun n => WTree.node 0 (some n) []
    rw [atPath_levelOne]

theorem atPath_levelThree_pair (groups : List (List (List ℕ))) (i j : ℕ) :
    (levelThree groups).atPath [i, j] =
      (groups[i]?).bind fun g => (g[j]?).map levelOne := by
  rw [WTree.atPath_cons, children_levelThree, List.getElem?_map]
  cases h : groups[i]? with
  | none => rfl
  | some g =>
    show (levelTwo g).atPath [j] = (g[j]?).map levelOne
    rw [atPath_levelTwo]

theorem atPath_levelThree_triple (groups : List (List (List ℕ)))
    (i j k : ℕ) :
    (levelThree groups).atPath [i, j, k] =
      (groups[i]?).bind fun g => (g[j]?).bind fun h =>
        (h[k]?).map fun n => WTree.node 0 (some n) [] := by
  rw [WTree.atPath_cons, children_levelThree, List.getElem?_map]
  cases h : groups[i]? with
  | none => rfl
  | some g =>
    show (levelTwo g).atPath [j, k] =
      (g[j]?).bind fun h => (h[k]?).map fun n => WTree.node 0 (some n) []
    rw [atPath_levelTwo_pair]

theorem atPath_levelOne_of_getElem? {ns : List ℕ} {i : ℕ} {n : ℕ}
    (h : ns[i]? = some n) :
    (levelOne ns).atPath [i] = some (WTree.node 0 (some n) []) := by
  simp [atPath_levelOne, h]

theorem atPath_levelTwo_of_getElem? {groups : List (List ℕ)} {i : ℕ}
    {g : List ℕ} (h : groups[i]? = some g) :
    (levelTwo groups).atPath [i] = some (levelOne g) := by
  simp [atPath_levelTwo, h]

theorem atPath_levelTwo_pair_of_getElem? {groups : List (List ℕ)} {i j : ℕ}
    {g : List ℕ} {n : ℕ} (h : groups[i]? = some g) (h' : g[j]? = some n) :
    (levelTwo groups).atPath [i, j] = some (WTree.node 0 (some n) []) := by
  simp [atPath_levelTwo_pair, h, h']

theorem atPath_levelThree_of_getElem? {groups : List (List (List ℕ))}
    {i : ℕ} {g : List (List ℕ)} (h : groups[i]? = some g) :
    (levelThree groups).atPath [i] = some (levelTwo g) := by
  simp [atPath_levelThree, h]

theorem atPath_levelThree_pair_of_getElem? {groups : List (List (List ℕ))}
    {i j : ℕ} {g : List (List ℕ)} {h' : List ℕ} (h : groups[i]? = some g)
    (h2 : g[j]? = some h') :
    (levelThree groups).atPath [i, j] = some (levelOne h') := by
  simp [atPath_levelThree_pair, h, h2]

theorem atPath_levelThree_triple_of_getElem? {groups : List (List (List ℕ))}
    {i j k : ℕ} {g : List (List ℕ)} {h' : List ℕ} {n : ℕ}
    (h : groups[i]? = some g) (h2 : g[j]? = some h') (h3 : h'[k]? = some n) :
    (levelThree groups).atPath [i, j, k] =
      some (WTree.node 0 (some n) []) := by
  simp [atPath_levelThree_triple, h, h2, h3]

theorem label_atPath_levelOne (ns : List ℕ) {i : ℕ} {n : ℕ}
    (h : ns[i]? = some n) :
    ((levelOne ns).atPath [i]).map WTree.label = some 0 := by
  simp [atPath_levelOne, h]

theorem label_atPath_levelTwo (groups : List (List ℕ)) {i : ℕ} {g : List ℕ}
    (h : groups[i]? = some g) :
    ((levelTwo groups).atPath [i]).map WTree.label = some 1 := by
  simp [atPath_levelTwo, h, label_levelOne]

theorem label_atPath_levelTwo_pair (groups : List (List ℕ)) {i j : ℕ}
    {g : List ℕ} {n : ℕ} (h : groups[i]? = some g) (h' : g[j]? = some n) :
    ((levelTwo groups).atPath [i, j]).map WTree.label = some 0 := by
  simp [atPath_levelTwo_pair, h, h']

theorem label_atPath_levelThree (groups : List (List (List ℕ))) {i : ℕ}
    {g : List (List ℕ)} (h : groups[i]? = some g) :
    ((levelThree groups).atPath [i]).map WTree.label = some 2 := by
  simp [atPath_levelThree, h, label_levelTwo]

theorem label_atPath_levelThree_pair (groups : List (List (List ℕ)))
    {i j : ℕ} {g : List (List ℕ)} {h' : List ℕ} (h : groups[i]? = some g)
    (h2 : g[j]? = some h') :
    ((levelThree groups).atPath [i, j]).map WTree.label = some 1 := by
  simp [atPath_levelThree_pair, h, h2, label_levelOne]

theorem label_atPath_levelThree_triple (groups : List (List (List ℕ)))
    {i j k : ℕ} {g : List (List ℕ)} {h' : List ℕ} {n : ℕ}
    (h : groups[i]? = some g) (h2 : g[j]? = some h') (h3 : h'[k]? = some n) :
    ((levelThree groups).atPath [i, j, k]).map WTree.label = some 0 := by
  simp [atPath_levelThree_triple, h, h2, h3]

theorem isWTree_atPath_levelOne {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    (ns : List ℕ) {i : ℕ} {n : ℕ} (h : ns[i]? = some n) :
    ∃ m, (levelOne ns).atPath [i] = some m ∧ IsWTree fund 0 m :=
  ⟨WTree.node 0 (some n) [], atPath_levelOne_of_getElem? h, IsWTree.leaf⟩

theorem isWTree_atPath_levelTwo {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    (groups : List (List ℕ)) {i : ℕ} {g : List ℕ}
    (h : groups[i]? = some g) (hg : g ≠ []) :
    ∃ m, (levelTwo groups).atPath [i] = some m ∧ IsWTree fund 1 m := by
  refine ⟨levelOne g, atPath_levelTwo_of_getElem? h, ?_⟩
  have h1 : (((0 : ℕ) : Ordinal.{u}) + 1) = 1 := by simp
  rw [← h1]
  exact isWTree_levelOne hg

theorem isWTree_atPath_levelTwo_pair {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    (groups : List (List ℕ)) {i j : ℕ} {g : List ℕ} {n : ℕ}
    (h : groups[i]? = some g) (h' : g[j]? = some n) :
    ∃ m, (levelTwo groups).atPath [i, j] = some m ∧ IsWTree fund 0 m :=
  ⟨WTree.node 0 (some n) [], atPath_levelTwo_pair_of_getElem? h h',
    IsWTree.leaf⟩

theorem isWTree_atPath_levelThree {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    (groups : List (List (List ℕ))) {i : ℕ} {g : List (List ℕ)}
    (h : groups[i]? = some g)
    (hne : ∀ h' ∈ g, h' ≠ []) (hgne : g ≠ []) :
    ∃ m, (levelThree groups).atPath [i] = some m ∧ IsWTree fund 2 m := by
  refine ⟨levelTwo g, atPath_levelThree_of_getElem? h, ?_⟩
  have h2 : (((1 : ℕ) : Ordinal.{u}) + 1) = 2 := by norm_cast
  rw [← h2]
  exact isWTree_levelTwo hne hgne

theorem isWTree_atPath_levelThree_pair {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    (groups : List (List (List ℕ))) {i j : ℕ} {g : List (List ℕ)}
    {h' : List ℕ} (h : groups[i]? = some g) (h2 : g[j]? = some h')
    (hh' : h' ≠ []) :
    ∃ m, (levelThree groups).atPath [i, j] = some m ∧ IsWTree fund 1 m := by
  refine ⟨levelOne h', atPath_levelThree_pair_of_getElem? h h2, ?_⟩
  have h1 : (((0 : ℕ) : Ordinal.{u}) + 1) = 1 := by simp
  rw [← h1]
  exact isWTree_levelOne hh'

theorem isWTree_atPath_levelThree_triple {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    (groups : List (List (List ℕ))) {i j k : ℕ} {g : List (List ℕ)}
    {h' : List ℕ} {n : ℕ}
    (h : groups[i]? = some g) (h2 : g[j]? = some h') (h3 : h'[k]? = some n) :
    ∃ m, (levelThree groups).atPath [i, j, k] = some m ∧ IsWTree fund 0 m :=
  ⟨WTree.node 0 (some n) [], atPath_levelThree_triple_of_getElem? h h2 h3,
    IsWTree.leaf⟩

theorem memW_atPath_levelOne {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    (ns : List ℕ) {i : ℕ} {n : ℕ} (h : ns[i]? = some n) :
    ∃ m, (levelOne ns).atPath [i] = some m ∧ MemW fund 0 m :=
  ⟨WTree.node 0 (some n) [], atPath_levelOne_of_getElem? h,
    memW_zero_iff.mpr ⟨n, rfl⟩⟩

theorem memW_atPath_levelTwo {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    (groups : List (List ℕ)) {i : ℕ} {g : List ℕ}
    (h : groups[i]? = some g) (hg : g ≠ []) (hp : g.Pairwise (· < ·)) :
    ∃ m, (levelTwo groups).atPath [i] = some m ∧ MemW fund 1 m :=
  ⟨levelOne g, atPath_levelTwo_of_getElem? h, memW_levelOne hg hp⟩

theorem memW_atPath_levelTwo_pair {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    (groups : List (List ℕ)) {i j : ℕ} {g : List ℕ} {n : ℕ}
    (h : groups[i]? = some g) (h' : g[j]? = some n) :
    ∃ m, (levelTwo groups).atPath [i, j] = some m ∧ MemW fund 0 m :=
  ⟨WTree.node 0 (some n) [], atPath_levelTwo_pair_of_getElem? h h',
    memW_zero_iff.mpr ⟨n, rfl⟩⟩

theorem memW_atPath_levelThree {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    (groups : List (List (List ℕ))) {i : ℕ} {g : List (List ℕ)}
    (h : groups[i]? = some g)
    (hne : ∀ h' ∈ g, h' ≠ []) (hgne : g ≠ []) (hp : g.flatten.Pairwise (· < ·)) :
    ∃ m, (levelThree groups).atPath [i] = some m ∧ MemW fund 2 m :=
  ⟨levelTwo g, atPath_levelThree_of_getElem? h, memW_levelTwo hne hgne hp⟩

theorem memW_atPath_levelThree_pair {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    (groups : List (List (List ℕ))) {i j : ℕ} {g : List (List ℕ)}
    {h' : List ℕ} (h : groups[i]? = some g) (h2 : g[j]? = some h')
    (hh' : h' ≠ []) (hp : h'.Pairwise (· < ·)) :
    ∃ m, (levelThree groups).atPath [i, j] = some m ∧ MemW fund 1 m :=
  ⟨levelOne h', atPath_levelThree_pair_of_getElem? h h2,
    memW_levelOne hh' hp⟩

theorem memW_atPath_levelThree_triple {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    (groups : List (List (List ℕ))) {i j k : ℕ} {g : List (List ℕ)}
    {h' : List ℕ} {n : ℕ}
    (h : groups[i]? = some g) (h2 : g[j]? = some h') (h3 : h'[k]? = some n) :
    ∃ m, (levelThree groups).atPath [i, j, k] = some m ∧ MemW fund 0 m :=
  ⟨WTree.node 0 (some n) [], atPath_levelThree_triple_of_getElem? h h2 h3,
    memW_zero_iff.mpr ⟨n, rfl⟩⟩

end LevelAtPath

section RecoveryBridge

/-- The label induced by focus data `F` at bound `B` (paper §5, the recovery
form of (E), focus-data half): the canonical simultaneous label with the
prescribed cardinalities, fresh common maximum `M = B + a + b + 1`, the
forced sets realized by initial segments of fresh values, and the (J1)
lower/upper block separation. A step writes exactly this label when it
follows the canonical construction; the partition half of the recovery —
the written label equals `deltaLabel` of the region's own induced
partition data (brick 3) — needs per-node partition data carried by the
state and is the next block's work. -/
def FocusData.inducedLabel (F : FocusData) (B : ℕ) : SimLabel := by
  have hMi : B + F.boundA < B + F.boundA + F.boundB + 1 := by omega
  have hMj : B + F.boundA + F.boundB < B + F.boundA + F.boundB + 1 := by omega
  have hneI : (stepLabelI F.boundA B (B + F.boundA + F.boundB + 1)).Nonempty :=
    ⟨B + F.boundA + F.boundB + 1,
      Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  have hneJ : (stepLabelJ F.boundA F.boundB B (B + F.boundA + F.boundB + 1)).Nonempty :=
    ⟨B + F.boundA + F.boundB + 1,
      Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  exact ⟨stepLabelI F.boundA B (B + F.boundA + F.boundB + 1),
    stepLabelJ F.boundA F.boundB B (B + F.boundA + F.boundB + 1),
    hneI, hneJ, by rw [stepLabelI_max' hMi hneI, stepLabelJ_max' hMj hneJ]⟩

/-- The induced label has the prescribed first cardinality. -/
theorem FocusData.inducedLabel_card_i (F : FocusData) (B : ℕ) :
    (F.inducedLabel B).Δi.card = F.cardA := by
  have hMi : B + F.boundA < B + F.boundA + F.boundB + 1 := by omega
  show (stepLabelI F.boundA B (B + F.boundA + F.boundB + 1)).card = F.cardA
  exact (stepLabelI_card hMi).trans F.boundA_add_one

/-- The induced label has the prescribed second cardinality. -/
theorem FocusData.inducedLabel_card_j (F : FocusData) (B : ℕ) :
    (F.inducedLabel B).Δj.card = F.cardB := by
  have hMj : B + F.boundA + F.boundB < B + F.boundA + F.boundB + 1 := by omega
  show (stepLabelJ F.boundA F.boundB B (B + F.boundA + F.boundB + 1)).card = F.cardB
  exact (stepLabelJ_card hMj).trans F.boundB_add_one

/-- The common maximum of the induced label is the fresh `M`. -/
theorem FocusData.inducedLabel_commonMax (F : FocusData) (B : ℕ) :
    (F.inducedLabel B).commonMax = B + F.boundA + F.boundB + 1 := by
  have hMi : B + F.boundA < B + F.boundA + F.boundB + 1 := by omega
  show (stepLabelI F.boundA B (B + F.boundA + F.boundB + 1)).max' _ =
    B + F.boundA + F.boundB + 1
  exact stepLabelI_max' hMi _

/-- Every non-maximal value of the first induced label is fresh. -/
theorem FocusData.inducedLabel_fresh_i (F : FocusData) (B : ℕ) :
    ∀ x ∈ (F.inducedLabel B).Δi, x ≠ (F.inducedLabel B).commonMax → B < x := by
  intro x hx hxM
  rw [F.inducedLabel_commonMax] at hxM
  exact stepLabelI_fresh hx hxM

/-- Every non-maximal value of the second induced label is fresh. -/
theorem FocusData.inducedLabel_fresh_j (F : FocusData) (B : ℕ) :
    ∀ x ∈ (F.inducedLabel B).Δj, x ≠ (F.inducedLabel B).commonMax → B < x := by
  intro x hx hxM
  rw [F.inducedLabel_commonMax] at hxM
  exact stepLabelJ_fresh hx hxM

/-- The (J1) block separation of the induced label: non-maximal values of
the first label lie strictly below those of the second. -/
theorem FocusData.inducedLabel_sep (F : FocusData) (B : ℕ) :
    ∀ x ∈ (F.inducedLabel B).Δi, x ≠ (F.inducedLabel B).commonMax →
      ∀ y ∈ (F.inducedLabel B).Δj, y ≠ (F.inducedLabel B).commonMax → x < y := by
  intro x hx hxM y hy hyM
  rw [F.inducedLabel_commonMax] at hxM hyM
  exact stepLabels_separate hx hxM hy hyM

/-- The canonical label realizes the forced sets in relative order: the
values realizing `Fi` / `Fj` are the initial segments of fresh values,
read off by the order-preserving maps. -/
theorem FocusData.inducedLabel_realizes_forced (F : FocusData) (hlegal : F.Legal)
    (B : ℕ) :
    (∃ φi : ℕ → ℕ, (∀ x ∈ F.Fi, φi x ∈ (F.inducedLabel B).Δi.erase (F.inducedLabel B).commonMax) ∧
      ∀ x ∈ F.Fi, ∀ y ∈ F.Fi, x < y → φi x < φi y) ∧
    (∃ φj : ℕ → ℕ, (∀ x ∈ F.Fj, φj x ∈ (F.inducedLabel B).Δj.erase (F.inducedLabel B).commonMax) ∧
      ∀ x ∈ F.Fj, ∀ y ∈ F.Fj, x < y → φj x < φj y) := by
  have hMi : B + F.boundA < B + F.boundA + F.boundB + 1 := by omega
  have hMj : B + F.boundA + F.boundB < B + F.boundA + F.boundB + 1 := by omega
  constructor
  · obtain ⟨S, hScard, hSsub, -⟩ := stepLabelI_forced hMi hlegal.1
    obtain ⟨φi, hφmem, hφmono⟩ :=
      exists_strictMono_map_of_card_eq (s := F.Fi) (t := S) hScard.symm
    refine ⟨φi, ?_, hφmono⟩
    intro x hx
    rw [F.inducedLabel_commonMax]
    exact hSsub (hφmem x hx)
  · obtain ⟨S, hScard, hSsub, -⟩ := stepLabelJ_forced hMj hlegal.2
    obtain ⟨φj, hφmem, hφmono⟩ :=
      exists_strictMono_map_of_card_eq (s := F.Fj) (t := S) hScard.symm
    refine ⟨φj, ?_, hφmono⟩
    intro x hx
    rw [F.inducedLabel_commonMax]
    exact hSsub (hφmem x hx)

/-- Recovery, focus-data half: the canonical one-step construction writes
exactly the label induced by its own focus data. Combined with
`FocusData.inducedLabel_realizes_forced` this is the statement that the
written label is recovered from the data that produced it. -/
theorem FocusData.exists_step_writing_induced (F : FocusData) (hlegal : F.Legal)
    (B : ℕ) :
    ∃ S : FocusStep, S.data = F ∧ S.IsLegal B ∧ S.label = F.inducedLabel B := by
  obtain ⟨⟨φi, hφimem, hφimono⟩, ⟨φj, hφjmem, hφjmono⟩⟩ :=
    F.inducedLabel_realizes_forced hlegal B
  refine ⟨⟨F, F.inducedLabel B, φi, φj⟩, rfl, ?_, rfl⟩
  exact ⟨F.inducedLabel_card_i B, F.inducedLabel_card_j B,
    by rw [F.inducedLabel_commonMax]; omega,
    F.inducedLabel_fresh_i B, F.inducedLabel_fresh_j B, F.inducedLabel_sep B,
    hφimem, hφimono, hφjmem, hφjmono⟩

end RecoveryBridge

section RecoveryPartition

/-- A built region, carrying its own partition data: the tree, one `X`-set
per position for each of the two games (the `X(T,D)` data of brick 3,
recorded position by position), and the written simultaneous label at
each position, when present. This is the state that carries the
partition half of the recovery bridge (paper §5, (E)): the written
label at a node is exactly the `Δ`-label recovered from the region's
own induced data. -/
structure Region where
  tree : WTree.{0}
  Xi : List ℕ → Finset ℕ
  Xj : List ℕ → Finset ℕ
  lab : List ℕ → Option SimLabel

/-- Fulfilled exactness (E) at the state layer (paper §5): at every
position carrying a written label, the label's two components are
exactly the `Δ`-labels recovered from the region's own `X`-sets at
that node — the first from `Xi`, the second from `Xj`. -/
def Region.Exact (R : Region) (fund : Ordinal.{0} → ℕ → Ordinal.{0}) : Prop :=
  ∀ p n L, R.tree.atPath p = some n → R.lab p = some L →
    (↑L.Δi : Set ℕ) = deltaLabel fund (R.Xi p) n ∧
    (↑L.Δj : Set ℕ) = deltaLabel fund (R.Xj p) n

/-- The empty region — no written label anywhere — is exact, vacuously. -/
theorem Region.exact_empty {R : Region} (h : R.lab = fun _ => none)
    (fund : Ordinal.{0} → ℕ → Ordinal.{0}) : R.Exact fund := by
  intro p n L _ hlab
  rw [h] at hlab
  simp at hlab

/-- Exactness at a terminal node: the recovered label is the singleton
terminal value, so both written components are that singleton. -/
theorem Region.exact_leaf {R : Region} {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hex : R.Exact fund) {p : List ℕ} {n : ℕ} {L : SimLabel}
    (hat : R.tree.atPath p = some (WTree.node 0 (some n) []))
    (hlab : R.lab p = some L) : L.Δi = {n} ∧ L.Δj = {n} := by
  obtain ⟨hi, hj⟩ := hex p _ L hat hlab
  rw [deltaLabel_leaf, ← Finset.coe_singleton] at hi hj
  exact ⟨Finset.coe_inj.mp hi, Finset.coe_inj.mp hj⟩

/-- Exactness at a successor node: the written components are the
`succDelta` sets of the region's `X`-sets at that node. -/
theorem Region.exact_succ {R : Region} {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hex : R.Exact fund) {p : List ℕ} {n : WTree.{0}} {δ : Ordinal.{0}}
    {L : SimLabel} (hδ : n.label = δ + 1)
    (hat : R.tree.atPath p = some n) (hlab : R.lab p = some L) :
    (↑L.Δi : Set ℕ) = ↑(succDelta (R.Xi p) n) ∧
    (↑L.Δj : Set ℕ) = ↑(succDelta (R.Xj p) n) := by
  obtain ⟨hi, hj⟩ := hex p n L hat hlab
  rw [deltaLabel_of_label_succ hδ] at hi hj
  exact ⟨hi, hj⟩

/-- Exactness at a limit node: the written components are the `δ`-set
together with the ladder position of the node's unique successor. -/
theorem Region.exact_lim {R : Region} {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hex : R.Exact fund) {p : List ℕ} {n : WTree.{0}} {L : SimLabel}
    (hlim : Order.IsSuccLimit n.label)
    (hat : R.tree.atPath p = some n) (hlab : R.lab p = some L) :
    (↑L.Δi : Set ℕ) = deltaSet fund (R.Xi p) n ∪
        {m | ∃ c, n.children = [c] ∧ c.label = fund n.label m} ∧
    (↑L.Δj : Set ℕ) = deltaSet fund (R.Xj p) n ∪
        {m | ∃ c, n.children = [c] ∧ c.label = fund n.label m} := by
  obtain ⟨hi, hj⟩ := hex p n L hat hlab
  rw [deltaLabel_of_label_lim hlim] at hi hj
  exact ⟨hi, hj⟩

/-- Exactness at a successor node pins the common maximum: both written
components have maximum equal to the terminal index, the number of
successors minus one. -/
theorem Region.exact_succ_max {R : Region}
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hex : R.Exact fund) {p : List ℕ} {n : WTree.{0}} {δ : Ordinal.{0}}
    {L : SimLabel} (hδ : n.label = δ + 1)
    (hat : R.tree.atPath p = some n) (hlab : R.lab p = some L) :
    L.Δi.max' L.hi = n.children.length - 1 ∧
    L.Δj.max' L.hj = n.children.length - 1 := by
  obtain ⟨hi, hj⟩ := R.exact_succ hex hδ hat hlab
  have hi' : L.Δi = succDelta (R.Xi p) n := Finset.coe_inj.mp hi
  have hj' : L.Δj = succDelta (R.Xj p) n := Finset.coe_inj.mp hj
  have key : ∀ (s : Finset ℕ) (hs : s.Nonempty) (X : Finset ℕ),
      s = succDelta X n → s.max' hs = n.children.length - 1 := by
    intro s hs X hsX
    apply le_antisymm
    · refine Finset.max'_le s hs (n.children.length - 1) ?_
      intro x hx
      rw [hsX, mem_succDelta_iff] at hx
      rcases hx with ⟨j, hji, -⟩ | hlast
      · have hjlt := j.isLt
        rw [← hji]
        omega
      · exact hlast.le
    · exact Finset.le_max' s _ (by rw [hsX]; exact last_mem_succDelta)
  exact ⟨key L.Δi L.hi _ hi', key L.Δj L.hj _ hj'⟩

/-- With no `X`-data at a successor node, the recovered label is just
the terminal index: no successor lies in `G`, so nothing else is
recorded. This is the base case of recovery — a written label with no
forced splitting is a singleton. -/
theorem succDelta_empty {S : WTree.{u}} :
    succDelta ∅ S = {S.children.length - 1} := by
  ext i
  simp only [mem_succDelta_iff, Finset.mem_singleton]
  constructor
  · rintro (⟨j, hji, hgj⟩ | hlast)
    · exfalso
      rw [gmem_iff] at hgj
      obtain ⟨m, -, hmX⟩ := hgj
      exact Finset.notMem_empty m hmX
    · exact hlast
  · intro h
    exact Or.inr h

/-- Recovery, empty-`X` instance: at a successor node whose region
carries no `X`-data on either side, exactness forces both written
components to be the singleton terminal index. -/
theorem Region.exact_singleton_of_emptyX {R : Region}
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hex : R.Exact fund)
    {p : List ℕ} {n : WTree.{0}} {δ : Ordinal.{0}} {L : SimLabel}
    (hδ : n.label = δ + 1)
    (hXi : R.Xi p = ∅) (hXj : R.Xj p = ∅)
    (hat : R.tree.atPath p = some n) (hlab : R.lab p = some L) :
    L.Δi = {n.children.length - 1} ∧ L.Δj = {n.children.length - 1} := by
  obtain ⟨hi, hj⟩ := R.exact_succ hex hδ hat hlab
  rw [hXi, succDelta_empty] at hi
  rw [hXj, succDelta_empty] at hj
  exact ⟨Finset.coe_inj.mp hi, Finset.coe_inj.mp hj⟩

/-- Exactness is preserved when the region's data are replaced by
pointwise-equal data: it is a property of the data, not of the
particular functions carrying them. -/
theorem Region.exact_congr_lab {R R' : Region}
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hT : R.tree = R'.tree) (hXi : R.Xi = R'.Xi) (hXj : R.Xj = R'.Xj)
    (hlab : ∀ p, R.lab p = R'.lab p) (hex : R.Exact fund) :
    R'.Exact fund := by
  intro p n L hat hlab'
  have hat' : R.tree.atPath p = some n := by rw [hT]; exact hat
  have hlab'' : R.lab p = some L := by rw [hlab]; exact hlab'
  obtain ⟨hi, hj⟩ := hex p n L hat' hlab''
  rw [hXi] at hi
  rw [hXj] at hj
  exact ⟨hi, hj⟩

end RecoveryPartition

section LedgerPending

/-- A play state is unfinished when its ledger still carries an
obligation with positive remaining quota — a node of the built region
still has successors to create. -/
def PlayState.Unfinished (S : PlayState) : Prop :=
  ∃ p ∈ S.entries, 0 < p.2

/-- Unfinished is exactly non-vanishing Φ: the ledger is empty as a
multiset iff every quota is zero. -/
theorem PlayState.unfinished_iff_phi_ne_zero (S : PlayState) :
    S.Unfinished ↔ S.phi ≠ 0 := by
  constructor
  · rintro ⟨p, hp, hpos⟩ hzero
    rw [PlayState.phi_eq_zero_iff] at hzero
    exact (Nat.ne_of_gt hpos) (hzero p hp)
  · intro hne
    by_contra hno
    apply hne
    rw [PlayState.phi_eq_zero_iff]
    intro p hp
    by_contra hpos
    exact hno ⟨p, hp, Nat.pos_of_ne_zero hpos⟩

/-- A focus step that books a fresh obligation with positive quota
leaves the stepped state unfinished. -/
theorem PlayState.step_unfinished_of_new_quota (S : PlayState)
    {α β : Ordinal.{u}} {r q : ℕ} (hq : 0 < q) :
    (S.step α r q β).Unfinished := by
  refine ⟨(β, q), ?_, hq⟩
  rw [PlayState.mem_step_entries]
  exact Or.inr (Or.inr (by simp))

/-- A build state is incomplete exactly when some created node still
has positive remaining quota — the pending positions are the next
slots of exactly those nodes. -/
theorem BuildState.incomplete_iff_exists_pos_quota (B : BuildState) :
    B.Incomplete ↔ ∃ p ∈ B.created, 0 < B.quota p := by
  constructor
  · rintro ⟨q, hq⟩
    rw [BuildState.mem_pending] at hq
    obtain ⟨p, hp, hpos, -⟩ := hq
    exact ⟨p, hp, hpos⟩
  · rintro ⟨p, hp, hpos⟩
    exact ⟨p ++ [B.nextSlot p], BuildState.mem_pending.mpr ⟨p, hp, hpos, rfl⟩⟩

/-- The multiset of positive remaining quotas in the ledger: the
obligation side of the ledger/build-state correspondence. -/
def PlayState.posQuotas (S : PlayState) : Multiset ℕ :=
  ((S.entries.filter fun p => 0 < p.2).map Prod.snd : Multiset ℕ)

/-- The multiset of positive remaining quotas over the created
positions: the build-state side of the correspondence. -/
def BuildState.posQuotas (B : BuildState) : Multiset ℕ :=
  (B.created.filter fun p => 0 < B.quota p).val.map B.quota

/-- The ledger tracks the build state when the two positive-quota
multisets agree — the ledger's unfinished obligations are exactly
the build state's unfinished nodes, with the same remaining quotas. -/
def PlayState.TracksBuild (S : PlayState) (B : BuildState) : Prop :=
  S.posQuotas = B.posQuotas

/-- A play state is unfinished exactly when its positive-quota
multiset is nonzero. -/
theorem PlayState.unfinished_iff_posQuotas_ne_zero (S : PlayState) :
    S.Unfinished ↔ S.posQuotas ≠ 0 := by
  have hcard : S.posQuotas.card = (S.entries.filter fun p => 0 < p.2).length := by
    simp [PlayState.posQuotas]
  rw [← Multiset.card_pos, hcard]
  constructor
  · rintro ⟨p, hp, hpos⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hp, by simpa using hpos⟩)
  · intro h
    have hne : (S.entries.filter fun p => 0 < p.2) ≠ [] := by
      intro hnil
      rw [hnil] at h
      simp at h
    obtain ⟨p, as, hcon⟩ := List.exists_cons_of_ne_nil hne
    have hp : p ∈ S.entries.filter fun q => 0 < q.2 := by
      rw [hcon]
      exact List.mem_cons_self
    rw [List.mem_filter] at hp
    exact ⟨p, hp.1, by simpa using hp.2⟩

/-- A build state is incomplete exactly when its positive-quota
multiset is nonzero. -/
theorem BuildState.incomplete_iff_posQuotas_ne_zero (B : BuildState) :
    B.Incomplete ↔ B.posQuotas ≠ 0 := by
  have hcard : B.posQuotas.card = (B.created.filter fun p => 0 < B.quota p).card :=
    Multiset.card_map _ _
  rw [← Multiset.card_pos, hcard, BuildState.incomplete_iff_exists_pos_quota]
  constructor
  · rintro ⟨p, hp, hpos⟩
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpos⟩⟩
  · intro h
    rw [Finset.card_pos] at h
    obtain ⟨p, hp⟩ := h
    rw [Finset.mem_filter] at hp
    exact ⟨p, hp.1, hp.2⟩

/-- The correspondence itself: when the ledger tracks the build
state, the ledger is unfinished exactly when the build state has a
pending position. -/
theorem PlayState.unfinished_iff_incomplete_of_tracksBuild (S : PlayState)
    (B : BuildState) (ht : S.TracksBuild B) :
    S.Unfinished ↔ B.Incomplete := by
  have ht' : S.posQuotas = B.posQuotas := ht
  rw [S.unfinished_iff_posQuotas_ne_zero,
    B.incomplete_iff_posQuotas_ne_zero, ht']

/-- A play state is complete when Φ vanishes — no unfinished
obligation remains. This is the end state of Theorem
`thm:termination` at the play level. -/
def PlayState.Complete (S : PlayState) : Prop := S.phi = 0

/-- Complete is exactly not unfinished. -/
theorem PlayState.complete_iff_not_unfinished (S : PlayState) :
    S.Complete ↔ ¬ S.Unfinished := by
  show S.phi = 0 ↔ ¬ S.Unfinished
  rw [PlayState.unfinished_iff_phi_ne_zero]
  exact not_not.symm

/-- Complete is exactly every remaining quota being zero. -/
theorem PlayState.complete_iff_forall_quota_zero (S : PlayState) :
    S.Complete ↔ ∀ p ∈ S.entries, p.2 = 0 := by
  show S.phi = 0 ↔ _
  exact PlayState.phi_eq_zero_iff S

/-- At completion, under the ledger/build-state correspondence, no
position is pending: the build is finished exactly when the ledger
is. This is the (C2) collapse at the state layer — a completed play
has no continuation, so exactness there is exact equality with its
own final induced partitions. -/
theorem PlayState.no_pending_of_complete_of_tracksBuild (S : PlayState)
    (B : BuildState) (ht : S.TracksBuild B) (hc : S.Complete) :
    B.pending = ∅ := by
  have ht' : S.posQuotas = B.posQuotas := ht
  rw [← Finset.not_nonempty_iff_eq_empty]
  intro hinc
  have hunf : S.Unfinished :=
    (S.unfinished_iff_incomplete_of_tracksBuild B ht').mpr hinc
  exact (S.complete_iff_not_unfinished.mp hc) hunf

end LedgerPending

end Erdos592
