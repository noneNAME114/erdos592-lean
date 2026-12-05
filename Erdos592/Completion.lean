/-
Brick 7 (part 1): the completion theorem at the ledger level — the
termination half of paper Theorem `thm:completion`.

The paper's `thm:completion` says: a maximal chain of (EXT) steps is
finite and ends in a complete state, and the complete state collapses
(C2) to the desired partition. This file proves the ledger half of that
statement, on the state layer built in bricks 5–6:

* one ledger step is a relation `PlayState.StepRel` on play states
  (focus an entry `(α, r+1)`, book a fresh entry `(β, q)` at a strictly
  smaller label, with the booked entry well-formedness-admissible);
* every step strictly decreases Φ in the Dershowitz–Manna order
  (`PlayState.stepRel_phi_decrease`, from brick 6), hence the step
  relation is well-founded and there is no infinite chain of steps
  (`PlayState.no_infinite_step_chain`, from brick 5's
  `dm_no_descending_chain`);
* from any well-formed play state there is a finite chain of ledger
  steps ending in a complete state — Φ vanishes, every remaining quota
  is zero (`PlayState.exists_chain_to_complete`, by well-founded
  induction on Φ; the end state is well-formed too).

What is NOT proved here (next blocks of brick 7): the game-level
iteration, i.e. that each ledger step in the chain is realised by an
actual (EXT) focus step — via `exists_step_at_designated` — updating
the play, the build state and the region in lockstep, so that the
complete end state is a genuine completed play whose (C2) collapse
(`no_pending_of_complete_of_tracksBuild`) yields the partition. The
brick-6 residual (successor-node realisability for a general `X`-set)
is also still open; see `PROGRESS.md`.

Sources: our paper (`erdos592_paper.tex`, §6 "Termination measure and
completion", Theorem `thm:completion`).
-/

import Erdos592.PlayLedger

universe u

namespace Erdos592

section Completion

/-- One ledger step as a relation on play states (paper §6, the step of
Theorem `thm:completion` at the ledger level): `S₁` is reached from `S`
by focusing an entry `(α, r+1)` and booking a fresh entry `(β, q)` at a
strictly smaller label. The booked entry is required to be
well-formedness-admissible (label on the γ=3 chain, and a label-`0`
entry carries quota `0`), so that a step from a well-formed state stays
well-formed. -/
def PlayState.StepRel (S S₁ : PlayState.{u}) : Prop :=
  ∃ α β r q, (α, r + 1) ∈ S.entries ∧ β < α ∧ β ≤ 3 ∧ (β = 0 → q = 0) ∧
    S₁ = S.step α r q β

/-- Constructor for the step relation, from a focused entry and a
well-formedness-admissible fresh entry. -/
theorem PlayState.stepRel_of_step (S : PlayState.{u}) {α β : Ordinal.{u}} {r q : ℕ}
    (h : (α, r + 1) ∈ S.entries) (hβ : β < α) (hβ3 : β ≤ 3)
    (hq0 : β = 0 → q = 0) :
    PlayState.StepRel S (S.step α r q β) :=
  ⟨α, β, r, q, h, hβ, hβ3, hq0, rfl⟩

/-- Every ledger step strictly decreases Φ in the Dershowitz–Manna
order (paper Lemma `lem:decrease` at the step-relation level). -/
theorem PlayState.stepRel_phi_decrease {S S₁ : PlayState.{u}}
    (h : PlayState.StepRel S S₁) :
    Multiset.IsDershowitzMannaLT S₁.phi S.phi := by
  obtain ⟨α, β, r, q, hmem, hβ, -, -, rfl⟩ := h
  exact S.phi_step_decrease hmem hβ

/-- A ledger step from a well-formed state stays well-formed. -/
theorem PlayState.stepRel_wf {S S₁ : PlayState.{u}} (h : PlayState.StepRel S S₁)
    (hS : S.WF) : S₁.WF := by
  obtain ⟨α, β, r, q, hmem, hβ, hβ3, hq0, rfl⟩ := h
  exact S.step_wf hS hmem hβ3 hq0

/-- From an unfinished well-formed state there is always a next ledger
step: focus any entry with positive quota and book nothing new
(`β = 0`, `q = 0`). The focused label is nonzero — well-formedness
forces a label-`0` entry to carry quota `0` — so `0` is a strictly
smaller label. -/
theorem PlayState.exists_step_of_unfinished (S : PlayState.{u}) (hS : S.WF)
    (hunf : S.Unfinished) : ∃ S₁, PlayState.StepRel S S₁ := by
  obtain ⟨⟨α, r'⟩, hmem, hpos⟩ := hunf
  obtain ⟨r, hr⟩ : ∃ r, r' = r + 1 := ⟨r' - 1, by omega⟩
  rw [hr] at hmem
  have hα := hS (α, r + 1) hmem
  have hα0 : α ≠ 0 := fun ha => Nat.succ_ne_zero r (hα.2 ha)
  have hβ : (0 : Ordinal.{u}) < α :=
    lt_of_le_of_ne zero_le (Ne.symm hα0)
  exact ⟨S.step α r 0 0, α, 0, r, 0, hmem, hβ, le_trans hβ.le hα.1, fun _ => rfl,
    rfl⟩

/-- Well-founded induction on Φ: from any well-formed play state with
Φ-value `M` there is a finite chain of ledger steps ending in a
complete, well-formed state. -/
theorem PlayState.exists_chain_to_complete_aux (M : Multiset Ordinal.{u}) :
    ∀ S : PlayState.{u}, S.WF → S.phi = M →
      ∃ S', Relation.ReflTransGen PlayState.StepRel S S' ∧ S'.Complete ∧ S'.WF := by
  refine dm_wellFounded.induction
    (C := fun M => ∀ S : PlayState.{u}, S.WF → S.phi = M →
      ∃ S', Relation.ReflTransGen PlayState.StepRel S S' ∧ S'.Complete ∧ S'.WF) M ?_
  intro M ih S hS hphi
  rcases Classical.em S.Complete with hcomp | hcomp
  · exact ⟨S, Relation.ReflTransGen.refl, hcomp, hS⟩
  · have hunf : S.Unfinished := by
      rw [PlayState.complete_iff_not_unfinished] at hcomp
      exact not_not.mp hcomp
    obtain ⟨S₁, hstep⟩ := S.exists_step_of_unfinished hS hunf
    have hdec : Multiset.IsDershowitzMannaLT S₁.phi M := by
      rw [← hphi]
      exact PlayState.stepRel_phi_decrease hstep
    have hS₁wf : S₁.WF := PlayState.stepRel_wf hstep hS
    obtain ⟨S', hchain, hcomp', hS'wf⟩ := ih S₁.phi hdec S₁ hS₁wf rfl
    exact ⟨S', Relation.ReflTransGen.head hstep hchain, hcomp', hS'wf⟩

/-- Theorem `thm:completion`, ledger half: from any well-formed play
state there is a finite chain of ledger steps ending in a complete
state — Φ vanishes, every remaining quota is zero — and the end state
is well-formed. -/
theorem PlayState.exists_chain_to_complete (S : PlayState.{u}) (hS : S.WF) :
    ∃ S', Relation.ReflTransGen PlayState.StepRel S S' ∧ S'.Complete ∧ S'.WF :=
  PlayState.exists_chain_to_complete_aux S.phi S hS rfl

/-- Maximal chains are finite (paper Theorem `thm:termination` at the
step-relation level): there is no infinite chain of ledger steps, since
Φ would strictly decrease along it in the Dershowitz–Manna order. -/
theorem PlayState.no_infinite_step_chain :
    ¬ ∃ f : ℕ → PlayState, ∀ n, PlayState.StepRel (f n) (f (n + 1)) := by
  rintro ⟨f, hf⟩
  exact dm_no_descending_chain ⟨fun n => (f n).phi,
    fun n => PlayState.stepRel_phi_decrease (hf n)⟩

end Completion

end Erdos592
