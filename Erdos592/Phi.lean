/-
Brick 5 (part 1): the Φ termination measure — the Dershowitz–Manna
multiset order, the Φ ledger, and the one-step decrease.

Sources: our paper (`erdos592_paper.tex`, §6 "Termination measure and
completion", Lemmas `lem:netacct` and `lem:decrease`, Theorem
`thm:completion`) and the generalisation (`erdos592_paper2.tex`, §8
"Termination", Theorem `thm:termination`).

Formalisation decisions:

* The Dershowitz–Manna order is Mathlib's `Multiset.IsDershowitzMannaLT`
  (`Mathlib/Data/Multiset/DershowitzManna.lean`), whose
  `WellFoundedRelation (Multiset α)` instance is exactly that order.
  The one-step replacement lemma (`isDershowitzMannaLT_of_oneStep`)
  is private in Mathlib, so the two replacement lemmas used here
  (`dm_lt_of_oneStep`, `dm_lt_of_erase_add`) are proved from the
  definition.

* Φ lives on an *obligation ledger*: a finite multiset of pairs
  `(α, r)` — a label `α` (an ordinal) with `r` remaining copies.
  `phiOf obs` is the multiset with `r` copies of `α` for each
  obligation `(α, r)` in the ledger. This is the paper's
  `Φ(P) = {{ α_y repeated r_y times : y unfinished in P }}` at the
  level where the labels and quotas are already abstracted away from
  the play state. Attaching the ledger to a concrete partial play
  (reading the labels and quotas off the built region) is brick-6
  work, together with the (S5) data attachment and the recovery
  bridge; the ledger-level account here is what brick 6 consumes.

* A focus step on the ledger (`stepLedger`) focuses one obligation
  `(α, r+1)` — its remaining quota drops by one, and it leaves the
  ledger when the quota hits zero — and books one fresh obligation
  `(β, q)` at a strictly smaller label `β < α`. The `q = 0` case (a
  node of label `0`, whose step only deletes) is uniform: `(β, 0)`
  contributes nothing to Φ. The net account (`phiOf_stepLedger`,
  `phi_count_step_*`) is paper Lemma `lem:netacct`; the strict
  decrease (`phi_step_decrease`) is Lemma `lem:decrease`; the absence
  of an infinite descending chain (`phi_no_infinite_chain`) is the
  termination content of Theorem `thm:termination`.
-/

import Erdos592.WGame
import Mathlib.Data.Multiset.DershowitzManna

open Classical

universe u

namespace Erdos592

section DershowitzManna

variable {α : Type*} [Preorder α] [DecidableEq α]

omit [DecidableEq α] in
/-- The one-step Dershowitz–Manna replacement: deleting one element `a`
and inserting finitely many elements all strictly smaller than `a`
strictly decreases the multiset. (Mathlib's own version of this is
private; this is proved directly from `IsDershowitzMannaLT`.) -/
theorem dm_lt_of_oneStep {M N X Y : Multiset α} {a : α}
    (hM : M = X + Y) (hN : N = X + {a}) (hY : ∀ y ∈ Y, y < a) :
    Multiset.IsDershowitzMannaLT M N :=
  ⟨X, Y, {a}, by simp, hM, hN, fun y hy => ⟨a, Multiset.mem_singleton_self a, hY y hy⟩⟩

/-- Deleting one copy of `a` from a multiset and adjoining finitely many
elements all strictly smaller than `a` is a Dershowitz–Manna decrease. -/
theorem dm_lt_of_erase_add {M : Multiset α} {a : α} {Y : Multiset α}
    (ha : a ∈ M) (hY : ∀ y ∈ Y, y < a) :
    Multiset.IsDershowitzMannaLT (M.erase a + Y) M := by
  have hM : M = M.erase a + {a} := by
    conv_lhs => rw [← Multiset.cons_erase ha]
    rw [add_comm (M.erase a) {a}, Multiset.singleton_add]
  exact dm_lt_of_oneStep rfl hM hY

end DershowitzManna

section DMWellFounded

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]

/-- The Dershowitz–Manna order on finite multisets over a well-founded
order is well-founded (Mathlib's `wellFounded_isDershowitzMannaLT`). -/
theorem dm_wellFounded :
    WellFounded (Multiset.IsDershowitzMannaLT : Multiset α → Multiset α → Prop) :=
  Multiset.wellFounded_isDershowitzMannaLT

omit [LinearOrder α] [WellFoundedLT α] in
/-- No infinite descending chain from an accessible point: the usual
induction on `Acc`. -/
theorem no_descending_chain_of_acc {r : α → α → Prop} {x : α}
    (h : Acc r x) : ¬ ∃ f : ℕ → α, f 0 = x ∧ ∀ n, r (f (n + 1)) (f n) := by
  induction h with
  | intro x _ ih =>
    rintro ⟨f, rfl, hf⟩
    exact ih (f 1) (hf 0) ⟨fun n => f (n + 1), rfl, fun n => hf (n + 1)⟩

/-- Termination, abstract form: there is no infinite strictly
Dershowitz–Manna-descending chain of finite multisets. -/
theorem dm_no_descending_chain :
    ¬ ∃ f : ℕ → Multiset α,
      ∀ n, Multiset.IsDershowitzMannaLT (f (n + 1)) (f n) := by
  rintro ⟨f, hf⟩
  exact no_descending_chain_of_acc (dm_wellFounded.apply (f 0)) ⟨f, rfl, hf⟩

end DMWellFounded

section PhiLedger

/-- Φ on an obligation ledger (paper §6): the finite multiset with `r`
copies of the label `α` for each obligation `(α, r)` in the ledger. -/
def phiOf (obs : Multiset (Ordinal.{u} × ℕ)) : Multiset Ordinal.{u} :=
  obs.bind fun p => Multiset.replicate p.2 p.1

theorem phiOf_zero : phiOf (0 : Multiset (Ordinal.{u} × ℕ)) = 0 := by
  simp only [phiOf, Multiset.zero_bind]

theorem phiOf_add (s t : Multiset (Ordinal.{u} × ℕ)) :
    phiOf (s + t) = phiOf s + phiOf t := by
  simp only [phiOf, Multiset.add_bind]

theorem phiOf_singleton (α : Ordinal.{u}) (r : ℕ) :
    phiOf ({(α, r)} : Multiset (Ordinal.{u} × ℕ)) = Multiset.replicate r α := by
  simp only [phiOf, Multiset.singleton_bind]

theorem phiOf_cons (α : Ordinal.{u}) (r : ℕ) (obs : Multiset (Ordinal.{u} × ℕ)) :
    phiOf ((α, r) ::ₘ obs) = Multiset.replicate r α + phiOf obs := by
  simp only [phiOf, Multiset.cons_bind]

/-- Erasing one obligation `(α, r+1)` from the ledger erases exactly one
copy of `α` from Φ, leaving `r` copies behind. -/
theorem phiOf_erase_succ {obs : Multiset (Ordinal.{u} × ℕ)} {α : Ordinal.{u}}
    {r : ℕ} (h : (α, r + 1) ∈ obs) :
    (phiOf obs).erase α = Multiset.replicate r α + phiOf (obs.erase (α, r + 1)) := by
  have hcons : (α, r + 1) ::ₘ obs.erase (α, r + 1) = obs := Multiset.cons_erase h
  have hphi : phiOf obs
      = α ::ₘ (Multiset.replicate r α + phiOf (obs.erase (α, r + 1))) := by
    conv_lhs => rw [← hcons]
    rw [phiOf_cons, Multiset.replicate_succ, Multiset.cons_add]
  rw [hphi, Multiset.erase_cons_head]

/-- A label with a live obligation contributes to Φ. -/
theorem mem_phiOf_of_mem {obs : Multiset (Ordinal.{u} × ℕ)} {α : Ordinal.{u}}
    {r : ℕ} (h : (α, r + 1) ∈ obs) : α ∈ phiOf obs := by
  have hcons : (α, r + 1) ::ₘ obs.erase (α, r + 1) = obs := Multiset.cons_erase h
  rw [← hcons, phiOf_cons]
  exact Multiset.mem_add.mpr
    (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))

/-- A focus step on the obligation ledger (paper Lemma `lem:netacct`):
focus the obligation `(α, r+1)` — its remaining quota drops by one,
and it leaves the ledger when the quota hits zero — and book one fresh
obligation `(β, q)` at a strictly smaller label. -/
noncomputable def stepLedger (obs : Multiset (Ordinal.{u} × ℕ)) (α : Ordinal.{u}) (r q : ℕ)
    (β : Ordinal.{u}) : Multiset (Ordinal.{u} × ℕ) :=
  obs.erase (α, r + 1) + (if r = 0 then 0 else {(α, r)}) + {(β, q)}

/-- The complete Φ-account of a ledger step (paper Lemma `lem:netacct`):
exactly one copy of `α` is deleted and exactly `q` copies of `β` are
added; nothing else changes. -/
theorem phiOf_stepLedger {obs : Multiset (Ordinal.{u} × ℕ)} {α β : Ordinal.{u}}
    {r q : ℕ} (h : (α, r + 1) ∈ obs) :
    phiOf (stepLedger obs α r q β)
      = (phiOf obs).erase α + Multiset.replicate q β := by
  have hmid : phiOf (if r = 0 then (0 : Multiset (Ordinal.{u} × ℕ)) else {(α, r)})
      = if r = 0 then 0 else Multiset.replicate r α := by
    by_cases hr : r = 0 <;> simp [hr, phiOf]
  rw [show stepLedger obs α r q β
      = obs.erase (α, r + 1) + (if r = 0 then 0 else {(α, r)}) + {(β, q)} from rfl,
    phiOf_add, phiOf_add, hmid, phiOf_singleton, phiOf_erase_succ h]
  by_cases hr : r = 0
  · subst hr
    simp
  · rw [if_neg hr]
    ac_rfl

/-- Strict decrease (paper Lemma `lem:decrease`): every ledger focus
step — one copy of `α` deleted, finitely many copies of a strictly
smaller label `β` adjoined — is a legal Dershowitz–Manna replacement,
so Φ strictly decreases. -/
theorem phi_step_decrease {obs : Multiset (Ordinal.{u} × ℕ)} {α β : Ordinal.{u}}
    {r q : ℕ} (h : (α, r + 1) ∈ obs) (hβ : β < α) :
    Multiset.IsDershowitzMannaLT (phiOf (stepLedger obs α r q β)) (phiOf obs) := by
  rw [phiOf_stepLedger h]
  apply dm_lt_of_erase_add
  · exact mem_phiOf_of_mem h
  · intro y hy
    obtain ⟨-, rfl⟩ := Multiset.mem_replicate.mp hy
    exact hβ

/-- Net accounting at the focused label (paper Lemma `lem:netacct`(i)):
exactly `-1` at `α_y`. -/
theorem phi_count_step_self {obs : Multiset (Ordinal.{u} × ℕ)} {α β : Ordinal.{u}}
    {r q : ℕ} (h : (α, r + 1) ∈ obs) (hβ : β < α) :
    (phiOf (stepLedger obs α r q β)).count α = (phiOf obs).count α - 1 := by
  rw [phiOf_stepLedger h, Multiset.count_add, Multiset.count_erase_self,
    Multiset.count_replicate, if_neg (ne_of_lt hβ), add_zero]

/-- Net accounting at the new label (paper Lemma `lem:netacct`(ii)):
exactly `+q` at `α_x`. -/
theorem phi_count_step_new {obs : Multiset (Ordinal.{u} × ℕ)} {α β : Ordinal.{u}}
    {r q : ℕ} (h : (α, r + 1) ∈ obs) (hβ : β < α) :
    (phiOf (stepLedger obs α r q β)).count β = (phiOf obs).count β + q := by
  rw [phiOf_stepLedger h, Multiset.count_add, Multiset.count_replicate_self,
    Multiset.count_erase_of_ne (ne_of_lt hβ)]

/-- Net accounting elsewhere (paper Lemma `lem:netacct`(iii)): `0` at
every other label. -/
theorem phi_count_step_other {obs : Multiset (Ordinal.{u} × ℕ)}
    {α β γ : Ordinal.{u}} {r q : ℕ} (h : (α, r + 1) ∈ obs)
    (hγα : γ ≠ α) (hγβ : γ ≠ β) :
    (phiOf (stepLedger obs α r q β)).count γ = (phiOf obs).count γ := by
  rw [phiOf_stepLedger h, Multiset.count_add, Multiset.count_erase_of_ne hγα,
    Multiset.count_replicate, if_neg hγβ.symm, add_zero]

/-- Φ vanishes exactly when every obligation has zero remaining quota —
the "end state is complete" half of Theorem `thm:termination`. -/
theorem phiOf_eq_zero_iff {obs : Multiset (Ordinal.{u} × ℕ)} :
    phiOf obs = 0 ↔ ∀ p ∈ obs, p.2 = 0 := by
  induction obs using Multiset.induction_on with
  | empty => simp [phiOf]
  | cons p obs ih =>
    rw [phiOf_cons, add_eq_zero]
    constructor
    · rintro ⟨hrep, hphi⟩ q hq
      rw [Multiset.mem_cons] at hq
      rcases hq with rfl | hq
      · have hcount := congrArg (Multiset.count q.1) hrep
        rw [Multiset.count_replicate_self, Multiset.count_zero] at hcount
        exact hcount
      · exact ih.mp hphi q hq
    · intro h
      refine ⟨?_, ih.mpr (fun q hq => h q (Multiset.mem_cons_of_mem hq))⟩
      have hp := h p (Multiset.mem_cons_self p obs)
      rw [hp]
      exact Multiset.replicate_zero _

/-- Termination (paper Theorem `thm:termination`, the order-theoretic
content): no infinite strictly Dershowitz–Manna-descending chain of
Φ-values exists, so every maximal chain of ledger steps is finite. -/
theorem phi_no_infinite_chain :
    ¬ ∃ f : ℕ → Multiset Ordinal.{u},
      ∀ n, Multiset.IsDershowitzMannaLT (f (n + 1)) (f n) :=
  dm_no_descending_chain

end PhiLedger

end Erdos592
