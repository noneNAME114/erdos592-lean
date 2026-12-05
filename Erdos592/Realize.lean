/-
Brick 7 (part 3): successor-node realisability for the step oracle.

The game-layer iteration of brick 7 (part 2, `Erdos592/GameIter.lean`)
is conditional on a step-availability oracle: at an unfinished
invariant state, a step must exist whose label is recovered from the
region's `X`-data at the new node (`hrec` in `IterState.Step`). This
file discharges the oracle's successor-node half.

At a successor node the recovered label is a set of child indices
(`deltaLabel_of_label_succ` + `succDelta`): the `G`-successor indices
plus the terminal index. The (EXT) label can therefore be chosen as an
index set — the two fresh intervals below the terminal index, split
lower/upper for (J1), with the shared terminal index as common
maximum — provided there is *room*: the node's children count must
exceed the current bound plus the two prescribed capacities. The main
theorem `exists_succStep_realizing` builds such a legal and exact
focus step and realises both of its labels by `X`-sets, via
`exists_succDelta_eq` (which rests on the pairwise disjointness of
child `Seq` sets, `seq_disjoint_of_children_get`).

What this file does NOT do (recorded as the remaining design gap in
`PROGRESS.md`): discharge the oracle itself. One obstruction that used
to sit outside the successor case — the leaf case (a designated leaf
admits no `FocusData`, whose label range is `1 ≤ label ≤ 3`, so the
`DataAvailable` invariant as stated was unsatisfiable for a genuine
tree) — is now repaired in `Erdos592/GameIter.lean`: `DataAvailable`
is weakened to non-leaf positions and leaf positions are built by
separately legislated leaf steps (`IterState.LeafStep`, with
`leafStep_ledgerStep` preserving every invariant). The remaining
obstruction is the room invariant (the bound grows to the last step's
terminal index, so room at every step is a global property of the
tree and the table, not a local one). The oracle discharge needs a
design decision there; the lemmas here are the part of it that is
already provable, and they pin down exactly what "room" means.

Sources: our paper (`erdos592_paper.tex`, §4–§6, Lemmas
`lem:onestep`/`lem:nested`, Theorem `thm:ext`) and Schipperus's thesis
(`countable.tex`).
-/

import Erdos592.WGame
import Erdos592.WDelta

namespace Erdos592

section SuccStepLabels

/-- The index label for the first game at a successor step: the fresh
interval below the terminal index, plus the terminal index itself. -/
def succStepLabelI (B a L : ℕ) : Finset ℕ :=
  Finset.Icc (B + 1) (B + a) ∪ {L - 1}

/-- The index label for the second game: the fresh interval above the
first game's, plus the shared terminal index — the (J1) block split. -/
def succStepLabelJ (B a b L : ℕ) : Finset ℕ :=
  Finset.Icc (B + a + 1) (B + a + b) ∪ {L - 1}

theorem succStepLabelI_card {B a L : ℕ} (h : B + a < L - 1) :
    (succStepLabelI B a L).card = a + 1 := by
  have hdisj : Disjoint (Finset.Icc (B + 1) (B + a)) {L - 1} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
    omega
  rw [succStepLabelI, Finset.card_union_of_disjoint hdisj, Nat.card_Icc,
    Finset.card_singleton]
  omega

theorem succStepLabelJ_card {B a b L : ℕ} (h : B + a + b < L - 1) :
    (succStepLabelJ B a b L).card = b + 1 := by
  have hdisj : Disjoint (Finset.Icc (B + a + 1) (B + a + b)) {L - 1} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
    omega
  rw [succStepLabelJ, Finset.card_union_of_disjoint hdisj, Nat.card_Icc,
    Finset.card_singleton]
  omega

theorem succStepLabelI_max {B a L : ℕ} (h : B + a < L - 1)
    (hne : (succStepLabelI B a L).Nonempty) :
    (succStepLabelI B a L).max' hne = L - 1 := by
  apply le_antisymm
  · refine Finset.max'_le _ hne (L - 1) ?_
    intro x hx
    rw [succStepLabelI, Finset.mem_union] at hx
    rcases hx with hx | hx
    · rw [Finset.mem_Icc] at hx
      omega
    · rw [Finset.mem_singleton] at hx
      exact hx.le
  · apply Finset.le_max'
    rw [succStepLabelI]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))

theorem succStepLabelJ_max {B a b L : ℕ} (h : B + a + b < L - 1)
    (hne : (succStepLabelJ B a b L).Nonempty) :
    (succStepLabelJ B a b L).max' hne = L - 1 := by
  apply le_antisymm
  · refine Finset.max'_le _ hne (L - 1) ?_
    intro x hx
    rw [succStepLabelJ, Finset.mem_union] at hx
    rcases hx with hx | hx
    · rw [Finset.mem_Icc] at hx
      omega
    · rw [Finset.mem_singleton] at hx
      exact hx.le
  · apply Finset.le_max'
    rw [succStepLabelJ]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))

end SuccStepLabels

section SuccStepRealize

/-- Successor-node realisability (the (EXT) half of the step oracle):
at a successor node with room — more children than the current bound
plus the two prescribed capacities — every legal focus datum admits a
legal and exact focus step whose two labels are exactly the `Δ`-labels
recovered from suitable `X`-sets. -/
theorem exists_succStep_realizing {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {δ : Ordinal.{0}} {S : WTree.{0}} (hS : MemW fund (δ + 1) S)
    (F : FocusData) (hF : F.Legal) (B : ℕ)
    (hroom : B + F.boundA + F.boundB + 1 < S.children.length) :
    ∃ Xi Xj : Finset ℕ, ∃ Tp : FocusStep, Tp.data = F ∧ Tp.IsLegal B ∧
      Tp.Exact B ∧ (↑Tp.label.Δi : Set ℕ) = ↑(succDelta Xi S) ∧
      (↑Tp.label.Δj : Set ℕ) = ↑(succDelta Xj S) := by
  classical
  have hFi : F.Fi.card ≤ F.boundA := hF.1
  have hFj : F.Fj.card ≤ F.boundB := hF.2
  have hroomI : B + F.boundA < S.children.length - 1 := by omega
  have hroomJ : B + F.boundA + F.boundB < S.children.length - 1 := by omega
  -- The two index labels, with the terminal index as shared maximum.
  set Di := succStepLabelI B F.boundA S.children.length with hDi
  set Dj := succStepLabelJ B F.boundA F.boundB S.children.length with hDj
  have hMemI : S.children.length - 1 ∈ Di := by
    rw [hDi, succStepLabelI]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
  have hMemJ : S.children.length - 1 ∈ Dj := by
    rw [hDj, succStepLabelJ]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
  have hneI : Di.Nonempty := ⟨S.children.length - 1, hMemI⟩
  have hneJ : Dj.Nonempty := ⟨S.children.length - 1, hMemJ⟩
  have hmaxI : Di.max' hneI = S.children.length - 1 :=
    succStepLabelI_max hroomI hneI
  have hmaxJ : Dj.max' hneJ = S.children.length - 1 :=
    succStepLabelJ_max hroomJ hneJ
  have hmax : Di.max' hneI = Dj.max' hneJ := hmaxI.trans hmaxJ.symm
  have hcardI : Di.card = F.cardA := by
    have h := succStepLabelI_card hroomI
    rw [← F.boundA_add_one]
    exact h
  have hcardJ : Dj.card = F.cardB := by
    have h := succStepLabelJ_card hroomJ
    rw [← F.boundB_add_one]
    exact h
  -- The simultaneous label and its common maximum.
  let Lbl : SimLabel := ⟨Di, Dj, hneI, hneJ, hmax⟩
  have hcm : Lbl.commonMax = S.children.length - 1 := hmaxI
  -- Membership in the two labels, split into the terminal index and
  -- the fresh interval.
  have hDi_mem : ∀ x ∈ Di, x = S.children.length - 1 ∨
      (B + 1 ≤ x ∧ x ≤ B + F.boundA) := by
    intro x hx
    rw [hDi, succStepLabelI, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_singleton] at hx
    rcases hx with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hDj_mem : ∀ y ∈ Dj, y = S.children.length - 1 ∨
      (B + F.boundA + 1 ≤ y ∧ y ≤ B + F.boundA + F.boundB) := by
    intro y hy
    rw [hDj, succStepLabelJ, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_singleton] at hy
    rcases hy with h | h
    · exact Or.inr h
    · exact Or.inl h
  -- The forced sets are realised in relative order inside the fresh
  -- intervals, via the equal-cardinality strict-monotone maps.
  obtain ⟨φi, hφimem, hφimono⟩ :=
    exists_strictMono_map_of_card_eq (s := F.Fi)
      (t := Finset.Icc (B + 1) (B + F.Fi.card)) (by rw [Nat.card_Icc]; omega)
  obtain ⟨φj, hφjmem, hφjmono⟩ :=
    exists_strictMono_map_of_card_eq (s := F.Fj)
      (t := Finset.Icc (B + F.boundA + 1) (B + F.boundA + F.Fj.card))
      (by rw [Nat.card_Icc]; omega)
  have hφi : ∀ x ∈ F.Fi, φi x ∈ Di.erase (S.children.length - 1) := by
    intro x hx
    have hxI := hφimem x hx
    rw [Finset.mem_Icc] at hxI
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · intro heq
      have hle : φi x ≤ B + F.boundA := le_trans hxI.2 (by omega)
      omega
    · rw [hDi, succStepLabelI]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr
        ⟨hxI.1, le_trans hxI.2 (by omega)⟩))
  have hφj : ∀ y ∈ F.Fj, φj y ∈ Dj.erase (S.children.length - 1) := by
    intro y hy
    have hyJ := hφjmem y hy
    rw [Finset.mem_Icc] at hyJ
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · intro heq
      have hle : φj y ≤ B + F.boundA + F.boundB :=
        le_trans hyJ.2 (by omega)
      omega
    · rw [hDj, succStepLabelJ]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr
        ⟨hyJ.1, le_trans hyJ.2 (by omega)⟩))
  -- The step is legal at bound `B`.
  have hlegal : (⟨F, Lbl, φi, φj⟩ : FocusStep).IsLegal B := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hcardI
    · exact hcardJ
    · exact hcm.symm ▸ (by omega : B < S.children.length - 1)
    · intro x hx hxM
      rcases hDi_mem x hx with h | h
      · exact absurd (h.trans hcm.symm) hxM
      · omega
    · intro y hy hyM
      rcases hDj_mem y hy with h | h
      · exact absurd (h.trans hcm.symm) hyM
      · omega
    · intro x hx hxM y hy hyM
      rcases hDi_mem x hx with hx1 | hx1
      · exact absurd (hx1.trans hcm.symm) hxM
      rcases hDj_mem y hy with hy1 | hy1
      · exact absurd (hy1.trans hcm.symm) hyM
      · omega
    · intro x hx
      have h1 := hφi x hx
      rw [Finset.mem_erase] at h1 ⊢
      refine ⟨?_, h1.2⟩
      intro heq
      exact h1.1 (heq.trans hcm)
    · exact hφimono
    · intro y hy
      have h1 := hφj y hy
      rw [Finset.mem_erase] at h1 ⊢
      refine ⟨?_, h1.2⟩
      intro heq
      exact h1.1 (heq.trans hcm)
    · exact hφjmono
  have hexact : (⟨F, Lbl, φi, φj⟩ : FocusStep).Exact B :=
    FocusStep.exact_of_legal _ B hlegal
  -- The labels are realised by `X`-sets.
  obtain ⟨Xi, hXi⟩ := exists_succDelta_eq hS (D := Di) (by
    intro x hx
    rw [Finset.mem_range]
    rcases hDi_mem x hx with h | h
    · rw [h]
      omega
    · omega) hMemI
  obtain ⟨Xj, hXj⟩ := exists_succDelta_eq hS (D := Dj) (by
    intro x hx
    rw [Finset.mem_range]
    rcases hDj_mem x hx with h | h
    · rw [h]
      omega
    · omega) hMemJ
  refine ⟨Xi, Xj, ⟨F, Lbl, φi, φj⟩, rfl, hlegal, hexact, ?_, ?_⟩
  · rw [hXi]
  · rw [hXj]

end SuccStepRealize

end Erdos592
