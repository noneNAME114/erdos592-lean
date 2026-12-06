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

omit [DecidableEq α] in
/-- The Dershowitz–Manna order is preserved by adding a common multiset
on the right: the replacement witness `X` just grows by `K`. -/
theorem dm_add_right {M N K : Multiset α}
    (h : Multiset.IsDershowitzMannaLT M N) :
    Multiset.IsDershowitzMannaLT (M + K) (N + K) := by
  obtain ⟨X, Y, Z, hZ, hM, hN, hYZ⟩ := h
  exact ⟨X + K, Y, Z, hZ, by rw [hM]; ac_rfl, by rw [hN]; ac_rfl, hYZ⟩

omit [DecidableEq α] in
/-- The Dershowitz–Manna order is preserved by adding a common multiset
on the left. -/
theorem dm_add_left {M N K : Multiset α}
    (h : Multiset.IsDershowitzMannaLT M N) :
    Multiset.IsDershowitzMannaLT (K + M) (K + N) := by
  obtain ⟨X, Y, Z, hZ, hM, hN, hYZ⟩ := h
  exact ⟨K + X, Y, Z, hZ, by rw [hM]; ac_rfl, by rw [hN]; ac_rfl, hYZ⟩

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

section CountVector

/-- The γ=3 count vector `(c_3, c_2, c_1, c_0)`: `c_j` is the total
number of copies of label `j` in the Φ-multiset (paper §6). -/
noncomputable def countVec3 (M : Multiset Ordinal.{u}) : ℕ × ℕ × ℕ × ℕ :=
  (M.count 3, M.count 2, M.count 1, M.count 0)

/-- Descending lexicographic order on the γ=3 count vector: the count at
label 3 is compared first, then 2, then 1, then 0. -/
def countVecLT (v w : ℕ × ℕ × ℕ × ℕ) : Prop :=
  v.1 < w.1 ∨ (v.1 = w.1 ∧ v.2.1 < w.2.1) ∨
    (v.1 = w.1 ∧ v.2.1 = w.2.1 ∧ v.2.2.1 < w.2.2.1) ∨
    (v.1 = w.1 ∧ v.2.1 = w.2.1 ∧ v.2.2.1 = w.2.2.1 ∧ v.2.2.2 < w.2.2.2)

/-- A Φ-multiset supported on the γ=3 label chain `{0, 1, 2, 3}`. -/
def Supported3 (M : Multiset Ordinal.{u}) : Prop := ∀ a ∈ M, a ≤ 3

section GeneralDM

variable {α : Type*} [LinearOrder α]

/-- Splitting a multiset at a threshold `a`: the part strictly above `a`,
the part strictly below `a`, and the copies of `a` itself. -/
theorem filter_split {s : Multiset α} (a : α) :
    s = s.filter (· > a) + s.filter (· < a) + Multiset.replicate (s.count a) a := by
  apply Multiset.ext'
  intro b
  rw [Multiset.count_add, Multiset.count_add, Multiset.count_filter,
    Multiset.count_filter, Multiset.count_replicate]
  rcases lt_trichotomy b a with h | h | h
  · have h1 : ¬ a < b := not_lt.mpr h.le
    have h2 : a ≠ b := (ne_of_lt h).symm
    simp [h, h1, h2]
  · subst h
    simp
  · have h1 : ¬ b < a := not_lt.mpr h.le
    have h2 : a ≠ b := ne_of_lt h
    simp [h, h1, h2]

/-- The part of a multiset strictly above `a` is determined by the counts
strictly above `a`. -/
theorem filter_gt_eq_of_count_eq {M N : Multiset α} {a : α}
    (h : ∀ b > a, M.count b = N.count b) :
    M.filter (· > a) = N.filter (· > a) := by
  apply Multiset.ext'
  intro b
  rw [Multiset.count_filter, Multiset.count_filter]
  by_cases hb : a < b
  · rw [if_pos hb, if_pos hb, h b hb]
  · rw [if_neg hb, if_neg hb]

/-- If `N` has strictly more copies of `a` than `M` and the two agree
above `a`, then `M` is strictly smaller in the Dershowitz–Manna order.
The witness takes the common part above `a` (plus `M`'s copies of `a`)
as `X`, everything of `M` below `a` as `Y`, and everything of `N` below
`a` (plus the surplus copies of `a`) as `Z`. -/
theorem dm_lt_of_count_lt_of_count_eq_above {M N : Multiset α} {a : α}
    (hlt : M.count a < N.count a) (habove : ∀ b > a, M.count b = N.count b) :
    Multiset.IsDershowitzMannaLT M N := by
  refine ⟨M.filter (· > a) + Multiset.replicate (M.count a) a,
    M.filter (· < a),
    N.filter (· < a) + Multiset.replicate (N.count a - M.count a) a, ?_, ?_, ?_, ?_⟩
  · intro hZ
    have hrep : Multiset.replicate (N.count a - M.count a) a = 0 :=
      (add_eq_zero.mp hZ).2
    have hcount := congrArg (Multiset.count a) hrep
    rw [Multiset.count_replicate_self, Multiset.count_zero] at hcount
    omega
  · conv_lhs => rw [filter_split a (s := M)]
    ac_rfl
  · have hR : Multiset.replicate (N.count a) a =
        Multiset.replicate (M.count a) a + Multiset.replicate (N.count a - M.count a) a := by
      rw [← Multiset.replicate_add, Nat.add_sub_cancel' hlt.le]
    conv_lhs => rw [filter_split a (s := N), ← filter_gt_eq_of_count_eq habove, hR]
    ac_rfl
  · intro y hy
    exact ⟨a, Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr
      ⟨Nat.sub_pos_of_lt hlt |>.ne', rfl⟩)), (Multiset.mem_filter.mp hy).2⟩

/-- From a Dershowitz–Manna witness, read off the largest label where the
counts differ: the two multisets agree strictly above it, and `M` has
strictly fewer copies at it. -/
theorem exists_count_lt_of_dm {M N : Multiset α} (h : Multiset.IsDershowitzMannaLT M N) :
    ∃ a ∈ N, (∀ b > a, M.count b = N.count b) ∧ M.count a < N.count a := by
  obtain ⟨X, Y, Z, hZ, hM, hN, hYZ⟩ := h
  have hZne : Z.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr hZ
  set a := Z.toFinset.max' hZne
  have haZ : a ∈ Z := Multiset.mem_toFinset.mp (Finset.max'_mem Z.toFinset hZne)
  have haMax : ∀ b ∈ Z, b ≤ a := by
    intro b hb
    exact Finset.le_max' Z.toFinset b (Multiset.mem_toFinset.mpr hb)
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [hN]
    exact Multiset.mem_add.mpr (Or.inr haZ)
  · intro b hb
    have hYb : Y.count b = 0 := by
      apply Multiset.count_eq_zero_of_notMem
      intro hy
      obtain ⟨z, hz, hlt⟩ := hYZ b hy
      exact absurd ((hlt.trans_le (haMax z hz)).trans hb) (lt_irrefl b)
    have hZb : Z.count b = 0 := by
      apply Multiset.count_eq_zero_of_notMem
      intro hbZ
      exact absurd (haMax b hbZ) (not_le_of_gt hb)
    rw [hM, hN, Multiset.count_add, Multiset.count_add, hYb, hZb, add_zero]
  · have hYa : Y.count a = 0 := by
      apply Multiset.count_eq_zero_of_notMem
      intro hy
      obtain ⟨z, hz, hlt⟩ := hYZ a hy
      exact absurd (hlt.trans_le (haMax z hz)) (lt_irrefl a)
    have hZa : 1 ≤ Z.count a := Multiset.one_le_count_iff_mem.mpr haZ
    rw [hM, hN, Multiset.count_add, Multiset.count_add, hYa, add_zero]
    omega

end GeneralDM

/-- Small-numeral comparisons on ordinals, via the natural-number cast. -/
theorem ord_natCast_lt {m n : ℕ} (h : m < n) :
    (m : Ordinal.{u}) < (n : Ordinal.{u}) :=
  (Nat.cast_lt (α := Ordinal.{u})).mpr h

/-- An ordinal at most `3` is one of `0`, `1`, `2`, `3`. -/
theorem ord_le_three_cases {a : Ordinal.{u}} (h : a ≤ 3) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  obtain ⟨n, hn, hn3⟩ : ∃ n : ℕ, a = n ∧ n ≤ 3 := by
    obtain ⟨n, hn⟩ := Ordinal.eq_natCast_of_le_natCast (b := 3) h
    refine ⟨n, hn, ?_⟩
    rw [hn] at h
    exact (Nat.cast_le (α := Ordinal.{u})).mp h
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [hn]

/-- Above a threshold `a`, two supported multisets agree on every count
provided they agree on the finitely many coordinates strictly between
`a` and `3`; above `3` both counts vanish by the support bound. -/
theorem count_eq_above_of_supported {M N : Multiset Ordinal.{u}} {a : Ordinal.{u}}
    (hM : Supported3 M) (hN : Supported3 N)
    (h : ∀ b, a < b → b ≤ 3 → M.count b = N.count b) :
    ∀ b > a, M.count b = N.count b := by
  intro b hb
  by_cases hb3 : b ≤ 3
  · exact h b hb hb3
  · have hbM : b ∉ M := fun hbm => absurd (hM b hbm) (not_le_of_gt (not_le.mp hb3))
    have hbN : b ∉ N := fun hbn => absurd (hN b hbn) (not_le_of_gt (not_le.mp hb3))
    rw [Multiset.count_eq_zero_of_notMem hbM, Multiset.count_eq_zero_of_notMem hbN]

/-- The small-numeral ordinal comparisons used in the γ=3 case split. -/
theorem ord_small_lt :
    (0 : Ordinal.{u}) < 3 ∧ (1 : Ordinal.{u}) < 3 ∧ (2 : Ordinal.{u}) < 3 ∧
    (0 : Ordinal.{u}) < 2 ∧ (0 : Ordinal.{u}) < 1 ∧ (1 : Ordinal.{u}) < 2 := by
  have h23 : (2 : ℕ) < 3 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simpa using ord_natCast_lt h23
  · simp
  · simp
  · simp

/-- Paper §6, γ=3: on the finite label chain `{0, 1, 2, 3}` the
Dershowitz–Manna order is the descending lexicographic order on the count
vector `(c_3, c_2, c_1, c_0)`. -/
theorem dm_iff_countVecLT {M N : Multiset Ordinal.{u}}
    (hM : Supported3 M) (hN : Supported3 N) :
    Multiset.IsDershowitzMannaLT M N ↔ countVecLT (countVec3 M) (countVec3 N) := by
  obtain ⟨h03, h13, h23, h02, h01, h12⟩ := ord_small_lt
  constructor
  · intro h
    obtain ⟨a, haN, habove, hlt⟩ := exists_count_lt_of_dm h
    have ha3 : a ≤ 3 := hN a haN
    rcases ord_le_three_cases ha3 with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr ⟨habove 3 h03, habove 2 h02, habove 1 h01, hlt⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨habove 3 h13, habove 2 h12, hlt⟩))
    · exact Or.inr (Or.inl ⟨habove 3 h23, hlt⟩)
    · exact Or.inl hlt
  · intro h
    rcases h with h | ⟨h3, h⟩ | ⟨h3, h2, h⟩ | ⟨h3, h2, h1, h⟩
    · refine dm_lt_of_count_lt_of_count_eq_above (a := 3) h ?_
      intro b hb
      have hbM : b ∉ M := fun hbm => absurd (hM b hbm) (not_le_of_gt hb)
      have hbN : b ∉ N := fun hbn => absurd (hN b hbn) (not_le_of_gt hb)
      rw [Multiset.count_eq_zero_of_notMem hbM, Multiset.count_eq_zero_of_notMem hbN]
    · refine dm_lt_of_count_lt_of_count_eq_above (a := 2) h ?_
      apply count_eq_above_of_supported hM hN
      intro b hb hb3
      rcases ord_le_three_cases hb3 with rfl | rfl | rfl | rfl
      · exact absurd (hb.trans_le h02.le) (lt_irrefl 2)
      · exact absurd (hb.trans_le h12.le) (lt_irrefl 2)
      · exact absurd hb (lt_irrefl 2)
      · exact h3
    · refine dm_lt_of_count_lt_of_count_eq_above (a := 1) h ?_
      apply count_eq_above_of_supported hM hN
      intro b hb hb3
      rcases ord_le_three_cases hb3 with rfl | rfl | rfl | rfl
      · exact absurd (hb.trans_le h01.le) (lt_irrefl 1)
      · exact absurd hb (lt_irrefl 1)
      · exact h2
      · exact h3
    · refine dm_lt_of_count_lt_of_count_eq_above (a := 0) h ?_
      apply count_eq_above_of_supported hM hN
      intro b hb hb3
      rcases ord_le_three_cases hb3 with rfl | rfl | rfl | rfl
      · exact absurd hb (lt_irrefl 0)
      · exact h1
      · exact h2
      · exact h3

/-- A ledger focus step preserves the γ=3 support bound on Φ: the
deleted label was already in Φ, and the new label is strictly smaller. -/
theorem supported3_phiOf_stepLedger {obs : Multiset (Ordinal.{u} × ℕ)} {α β : Ordinal.{u}}
    {r q : ℕ} (h : (α, r + 1) ∈ obs) (hβ : β < α)
    (hsup : Supported3 (phiOf obs)) :
    Supported3 (phiOf (stepLedger obs α r q β)) := by
  intro c hc
  rw [phiOf_stepLedger h] at hc
  rcases Multiset.mem_add.mp hc with hc | hc
  · exact hsup c (Multiset.mem_of_mem_erase hc)
  · obtain ⟨-, rfl⟩ := Multiset.mem_replicate.mp hc
    exact le_trans hβ.le (hsup α (mem_phiOf_of_mem h))

/-- At γ=3, a ledger focus step strictly decreases the count vector in
descending lexicographic order (paper §6, Lemmas `lem:netacct` /
`lem:decrease` in count-vector form). -/
theorem countVecLT_stepLedger {obs : Multiset (Ordinal.{u} × ℕ)} {α β : Ordinal.{u}}
    {r q : ℕ} (h : (α, r + 1) ∈ obs) (hβ : β < α)
    (hsup : Supported3 (phiOf obs)) :
    countVecLT (countVec3 (phiOf (stepLedger obs α r q β))) (countVec3 (phiOf obs)) :=
  (dm_iff_countVecLT (supported3_phiOf_stepLedger h hβ hsup) hsup).mp
    (phi_step_decrease h hβ)

end CountVector

end Erdos592
