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

The oracle itself is discharged below, conditionally on the room
hypothesis (`IterState.Room`): at an unfinished invariant state, the
designated position is either a leaf — built by a leaf step
(`leafStep_ledgerStep`) — or a successor node — built by a focus step
whose labels are realised by `exists_succStep_realizing` — while a
limit node is impossible in a `W_3` tree (a limit label is `≥ ω`).
The discharge needs design decision (D) from `Erdos592/GameIter.lean`:
a focus step chooses its `X`-sets and records them in the region, so
the realising sets are chosen, not found. What remains open is the
room invariant itself: the bound grows to the last step's terminal
index, so room at every step is a global property of the tree and the
table, not a local one (recorded as the remaining design gap in
`PROGRESS.md`). The completion theorem below is therefore stated
conditionally on room holding at every reachable invariant state.
The last section (`RoomNecessity`) proves the converse: room is
necessary — any legal focus step at a successor node forces the room
inequality (`room_necessary_of_step`, and its state form
`IterState.room_of_step`) — so the conditional oracle is sharp, and
discharging room needs the growing-tree refactor (A) or a tree built
to fit the table, not a better proof of the same fixed-tree statement.
The final sections formalise the arithmetic design (2) for the (B′)
route (`RoomSchedule`: child counts chosen along the assignment order
from the table-bound sums, each exceeding the sum of all earlier
counts plus its own table bound — the (i′) superincreasing form of
design ruling (Lewis 2026-12-06 14:00), so that room holds at every
successor step via `roomCounts_room_focusData` even after the leaf
steps have ratcheted the bound up to their fresh terminal values)
and its bound evolution (`BoundEvolution`: a successor step leaves
the bound at the terminal index just written, inside the next
ceiling; a leaf step raises the bound to its terminal value at most,
and the ceiling absorbs it because leaf values are the fresh
increasing sequence `0, 1, 2, …` below the running sum — so the
schedule index still counts successor steps only, while the bound is
kept below the ceiling `schedBound`, not equal to it). The ratchet
section (`BoundRatchet`) shows the obstruction: room at every
`AnyStep`-reachable state of a fixed tree is impossible when two
incomparable successor positions exist, so design ruling (F) restricts
the iteration to the scheduled chain (route (i), refined to (i′) by
the superincreasing schedule and the relaxed bound). The last section
(`ScheduledChain`) carries that out at the interface level: room is
only ever needed at the designated position
(`IterState.RoomAtDesignated`, to which the step oracle is now
relativised), the scheduled invariant (`IterState.SchedInv` — the
bound below the ceiling `schedBound B ss i`, the designated node at
the scheduled count and table sum, and the tree pinned to the
scheduled tree) discharges it, and the
scheduled-chain completion theorem is proved conditionally on a
schedule oracle — the oracle's discharge (schedule preservation along
steps, from the tree built to the schedule and the flat leaf values)
is the remaining assembly work (3) (see `PROGRESS.md`). The
`SchedTree` section builds that tree (`schedTree B ss`: a single
top-level group whose level-one lists are consecutive blocks of the
fresh increasing terminal sequence, so its flattened terminals are
one initial segment) and proves it a genuine `W_3` tree
(`schedTree_memW`). The
`DesignatedRank` section starts that discharge at part (a): the
designated position is the lex-first uncreated tree position
(`BuildState.designated_lexMin_created`, both directions), and
creation is lex-downward-closed among tree positions
(`IterState.LexClosed`, initial and preserved by either step) — so
successor positions are created in lex order and the schedule rank is
the number of created successor positions. The `SuccRank` section
finishes part (a): the finite set of successor positions of the fixed
tree (`WTree.succPositions`), the rank of a position among them
(`WTree.succRank`, non-root positions in lex order — the root's child
count is fixed by the top-level group count, outside the schedule),
the designated successor position's rank equals the number of created
non-root successor positions (`BuildState.designated_succRank`), and
the count along a chain (a successor step creates exactly one, a leaf
step none: `BuildState.createdSuccCount_create` /
`createdSuccCount_create_of_notSucc`). A `W_3` bridge
(`WTree.label_ne_zero_isSucc_of_memW_three`) turns every non-leaf
designated node into a successor position, so the oracle can read the
schedule index off the created count.

Sources: our paper (`erdos592_paper.tex`, §4–§6, Lemmas
`lem:onestep`/`lem:nested`, Theorem `thm:ext`) and Schipperus's thesis
(`countable.tex`).
-/

import Erdos592.WGame
import Erdos592.WDelta
import Erdos592.GameIter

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
      Tp.Exact B ∧ Tp.label.commonMax = S.children.length - 1 ∧
      (↑Tp.label.Δi : Set ℕ) = ↑(succDelta Xi S) ∧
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
  refine ⟨Xi, Xj, ⟨F, Lbl, φi, φj⟩, rfl, hlegal, hexact, hcm, ?_, ?_⟩
  · rw [hXi]
  · rw [hXj]

end SuccStepRealize

section OracleDischarge

/-- The room condition at a state: at every designated successor
position of a positive-quota created parent, the node's successor
count exceeds the current bound plus the two prescribed capacities of
the table's focus datum there. This is the one obstruction the
successor realisability of `exists_succStep_realizing` cannot supply
by itself: the bound grows to the last step's terminal index, so room
at every step is a global property of the tree and the table, not a
local one — it is carried here as an explicit hypothesis, and its
preservation (or a growing-tree refactor) is the remaining design
problem. -/
def IterState.Room (G : IterState) : Prop :=
  ∀ p F, p ∈ G.build.created → 0 < G.build.quota p →
    G.tab (p ++ [G.build.nextSlot p]) = some F → F.Legal →
    ∀ nq, G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some nq →
      nq.label ≠ 0 →
      G.strong.bound + F.boundA + F.boundB + 1 < nq.children.length

/-- Room at the designated position only: the room inequality is
asked solely of the lex-first pending position — the one the next
step is taken at (`BuildState.IsDesignated` is unique). The full
`IterState.Room` asks it of every pending position; the step oracle
below needs only this designated form, and the scheduled chain of
design ruling (F) discharges exactly this form (see
`IterState.SchedInv`). -/
def IterState.RoomAtDesignated (G : IterState) : Prop :=
  ∀ p F, p ∈ G.build.created → 0 < G.build.quota p →
    G.build.IsDesignated (p ++ [G.build.nextSlot p]) →
    G.tab (p ++ [G.build.nextSlot p]) = some F → F.Legal →
    ∀ nq, G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some nq →
      nq.label ≠ 0 →
      G.strong.bound + F.boundA + F.boundB + 1 < nq.children.length

/-- Full room implies room at the designated position. -/
theorem IterState.Room.roomAtDesignated {G : IterState} (h : G.Room) :
    G.RoomAtDesignated :=
  fun p F hp hqpos _hdes htab hF nq hat hnq0 =>
    h p F hp hqpos htab hF nq hat hnq0

/-- The step-availability oracle, discharged conditionally on room at
the designated position: at an unfinished invariant state there is
always a next game step — a leaf step at a designated leaf, a focus
step at a designated successor node — and the stepped state satisfies
every invariant. A designated limit node is impossible in a `W_3`
tree: its label would be a limit ordinal, hence `≥ ω`, while every
label below the root is `≤ 3`. Only the designated position is ever
consulted, so the full `IterState.Room` is not needed here. -/
theorem IterState.exists_anyStep_of_unfinished {G : IterState}
    (hG : G.Inv) (hroom : G.RoomAtDesignated) (hunf : G.play.Unfinished) :
    ∃ G₂, IterState.AnyStep G G₂ ∧ G₂.Inv := by
  -- `obtain` clears the destructured hypothesis, so keep a copy of `hG`
  -- for the step-preservation calls below.
  have hGinv := hG
  obtain ⟨hWF, _hPlay, _hSI, hLink, _hExact, hTree, _hPre, _hChild, hData⟩ := hGinv
  -- From an unfinished ledger, a created parent with positive quota.
  obtain ⟨e, he, hpos⟩ := hunf
  have hmem0 : e ∈ G.play.posEntries := by
    show e ∈ (G.play.entries : Multiset (Ordinal.{0} × ℕ)).filter (fun e => 0 < e.2)
    exact Multiset.mem_filter.mpr ⟨he, hpos⟩
  have hmem1 : e ∈ G.build.posEntries G.region := hLink ▸ hmem0
  have hmem2 : e ∈ Multiset.map (fun x => (G.region.labelAt x, G.build.quota x))
      (Multiset.filter (fun x => 0 < G.build.quota x) G.build.created.val) := hmem1
  obtain ⟨x, hx, -⟩ := Multiset.mem_map.mp hmem2
  rw [Multiset.mem_filter, Finset.mem_val] at hx
  obtain ⟨hxcreated, hxpos⟩ := hx
  -- The designated position of a positive-quota parent.
  have hpend : G.build.pending.Nonempty :=
    ⟨x ++ [G.build.nextSlot x],
      BuildState.mem_pending.mpr ⟨x, hxcreated, hxpos, rfl⟩⟩
  obtain ⟨q, hqdes⟩ := BuildState.exists_designated G.build hpend
  obtain ⟨p, hp, hqpos, rfl⟩ := BuildState.mem_pending.mp hqdes.1
  obtain ⟨np, hatp, hchp⟩ := hTree p hp
  have hk : G.build.nextSlot p < np.children.length := by omega
  obtain ⟨nq, hat⟩ := WTree.atPath_snoc_some_of_lt hatp hk
  have hchild : nq ∈ np.children :=
    WTree.mem_children_of_atPath_snoc hatp hat
  by_cases hnq0 : nq.label = 0
  · -- Leaf case: build by a leaf step.
    obtain ⟨n, hn⟩ := memW_zero (hnq0 ▸ memW_atPath G.htree hat)
    refine ⟨G.leafStep p n nq,
      Or.inr ⟨p, n, nq, hp, hqpos, hqdes, hat, hn, rfl⟩, ?_⟩
    exact (IterState.leafStep_ledgerStep hG hp hqpos hqdes hat hn).2
  · -- Focus case: table data + room + successor realisability.
    obtain ⟨F, htab, hF, hFpos, hFlabel⟩ := hData _ _ hat hnq0
    have hroom' := hroom p F hp hqpos hqdes htab hF nq hat hnq0
    have hmemW := memW_atPath G.htree hat
    -- Do not `subst` the node equation in the successor branch: it
    -- would eliminate `nq`, which the rest of the branch still names.
    rcases isWTree_cases hmemW.1 with ⟨n, h0, -⟩ | ⟨δ, cs, hδ, hne, -, hch⟩ |
        ⟨δ, k, c, hδlim, hδ, -, -⟩
    · exact absurd h0 hnq0
    · have hS : MemW G.fund (δ + 1) nq := hδ ▸ hmemW
      obtain ⟨Xi, Xj, Tp, hTpD, hTpL, hTpE, _hcm, hXi, hXj⟩ :=
        exists_succStep_realizing hS F hF G.strong.bound hroom'
      have hrecI : (↑Tp.label.Δi : Set ℕ) = deltaLabel G.fund Xi nq := by
        rw [deltaLabel_of_label_succ hδ]
        exact hXi
      have hrecJ : (↑Tp.label.Δj : Set ℕ) = deltaLabel G.fund Xj nq := by
        rw [deltaLabel_of_label_succ hδ]
        exact hXj
      refine ⟨G.step p F Tp nq Xi Xj,
        Or.inl ⟨p, F, Tp, nq, Xi, Xj, hp, hqpos, hqdes, htab, hF, hat, hnq0,
          hFpos, hTpD, hTpL, hTpE, hrecI, hrecJ, rfl⟩, ?_⟩
      exact (IterState.step_ledgerStep hG hp hqpos hqdes htab hF hat hFpos
        hFlabel ⟨hTpD, hTpL, hTpE⟩ hrecI hrecJ).2
    · -- Limit case: impossible in a `W_3` tree — a limit label is `≥ ω`.
      exfalso
      have hα : G.region.labelAt p = np.label := Region.labelAt_of_atPath hatp
      have hmem0 : (G.region.labelAt p, G.build.quota p) ∈ G.play.entries := by
        have hpair : (G.region.labelAt p, G.build.quota p) ∈
            G.build.posEntries G.region := by
          show (G.region.labelAt p, G.build.quota p) ∈
            (Multiset.map (fun x => (G.region.labelAt x, G.build.quota x))
              (Multiset.filter (fun x => 0 < G.build.quota x) G.build.created.val))
          exact Multiset.mem_map.mpr ⟨p, by
            rw [Multiset.mem_filter, Finset.mem_val]
            exact ⟨hp, hqpos⟩, rfl⟩
        have h1 : (G.region.labelAt p, G.build.quota p) ∈ G.play.posEntries := by
          rw [hLink]; exact hpair
        exact (Multiset.mem_filter.mp h1).1
      have hα3 : np.label ≤ 3 := by
        have hwf : G.region.labelAt p ≤ 3 := (hWF _ hmem0).1
        rwa [hα] at hwf
      have hβlt : nq.label < np.label :=
        label_lt_of_mem_children G.hfund (memW_atPath G.htree hatp) hchild
      have hlt3 : δ < 3 := by
        rw [← hδ]
        exact lt_of_lt_of_le hβlt hα3
      have hω : Ordinal.omega0 ≤ δ := Ordinal.omega0_le_of_isSuccLimit hδlim
      have h3ω : (3 : Ordinal.{0}) < Ordinal.omega0 :=
        Ordinal.lt_omega0.mpr ⟨3, by norm_cast⟩
      exact absurd (le_trans hω hlt3.le) (not_le_of_gt h3ω)

/-- Room is NECESSARY for a focus step, not just sufficient: a focus
step at a successor node forces the bound strictly below the node's
successor count. The step's `Δ`-label is realised as `succDelta`, so
its common maximum is a child index (`mem_succDelta_lt`), while
legality forces the bound below that maximum. In particular a node
with a single child — every node of a chain tree — admits no focus
step at any bound `≥ 0`: the only realisable `Δ`-label is `{0}`,
whose maximum `0` is not above the bound. This is the obstruction
that blocks the balanced-round oracle for the chain triple (see
`Assembly.lean`, section `ThreeTreeOracle`): the oracle's
simultaneous-completion design needs a step from every tree, but a
chain tree's first designated node cannot be focused (and is not a
leaf, so it cannot be leaf-stepped either). -/
theorem IterState.step_needs_room {G : IterState} {p : List ℕ} {F : FocusData}
    {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    (hat : G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some nq)
    (hT : Tp.IsLegal G.strong.bound)
    (hrecI : (↑Tp.label.Δi : Set ℕ) = deltaLabel G.fund Xi nq)
    {δ : Ordinal.{0}} (hδ : nq.label = δ + 1) :
    G.strong.bound + 1 < nq.children.length := by
  have hmemW : MemW G.fund nq.label nq := memW_atPath G.htree hat
  rw [hδ] at hmemW
  obtain ⟨cs, hne, hnq, -⟩ := isWTree_succ hmemW.1
  have hL : 0 < nq.children.length := by
    rw [hnq]
    exact List.length_pos_of_ne_nil hne
  have hdl : deltaLabel G.fund Xi nq = ↑(succDelta Xi nq) :=
    deltaLabel_of_label_succ hδ
  have hcm : Tp.label.commonMax ∈ Tp.label.Δi := SimLabel.commonMax_mem_i _
  have hmem : Tp.label.commonMax ∈ succDelta Xi nq := by
    have hset : Tp.label.commonMax ∈ (↑Tp.label.Δi : Set ℕ) :=
      Finset.mem_coe.mpr hcm
    rw [hrecI, hdl] at hset
    exact Finset.mem_coe.mp hset
  have hlt : Tp.label.commonMax < nq.children.length := mem_succDelta_lt hL hmem
  have hB : G.strong.bound < Tp.label.commonMax := hT.2.2.1
  omega

/-- The iteration over either step, conditional on room holding at
every reachable invariant state: from any invariant state there is a
finite chain of game steps ending in a complete invariant state. -/
theorem IterState.exists_chain_to_complete_any_aux_of_room
    (M : Multiset Ordinal.{0}) :
    ∀ G : IterState, G.Inv →
      (∀ G₁ : IterState, Relation.ReflTransGen IterState.AnyStep G G₁ →
        G₁.Inv → G₁.Room) → G.play.phi = M →
      ∃ G', Relation.ReflTransGen IterState.AnyStep G G' ∧ G'.play.Complete ∧
        G'.Inv := by
  refine dm_wellFounded.induction
    (C := fun M => ∀ G : IterState, G.Inv →
      (∀ G₁ : IterState, Relation.ReflTransGen IterState.AnyStep G G₁ →
        G₁.Inv → G₁.Room) → G.play.phi = M →
      ∃ G', Relation.ReflTransGen IterState.AnyStep G G' ∧ G'.play.Complete ∧
        G'.Inv) M ?_
  intro M ih G hG hroom hphi
  rcases Classical.em G.play.Complete with hcomp | hcomp
  · exact ⟨G, Relation.ReflTransGen.refl, hcomp, hG⟩
  · have hunf : G.play.Unfinished := by
      rw [PlayState.complete_iff_not_unfinished] at hcomp
      exact not_not.mp hcomp
    obtain ⟨G₂, hstep, hG₂⟩ := IterState.exists_anyStep_of_unfinished hG
      ((hroom G Relation.ReflTransGen.refl hG).roomAtDesignated) hunf
    have hdec : Multiset.IsDershowitzMannaLT G₂.play.phi M := by
      rw [← hphi]
      exact PlayState.ledgerStep_phi_decrease (IterState.anyStep_ledgerStep hG hstep).1
    have hroom₂ : ∀ G₁ : IterState, Relation.ReflTransGen IterState.AnyStep G₂ G₁ →
        G₁.Inv → G₁.Room :=
      fun G₁ hreach hG₁ => hroom G₁ (Relation.ReflTransGen.head hstep hreach) hG₁
    obtain ⟨G', hchain, hcomp', hG'⟩ := ih G₂.play.phi hdec G₂ hG₂ hroom₂ rfl
    exact ⟨G', Relation.ReflTransGen.head hstep hchain, hcomp', hG'⟩

/-- Theorem `thm:completion`, game-layer form, conditional on room:
from any invariant state, if room holds at every reachable invariant
state, there is a finite chain of game steps ending in a complete
invariant state. Room at every reachable state is impossible for a
fixed tree with two incomparable successor positions (see the
obstruction note in `PROGRESS.md`); the way forward is the
scheduled-chain form `exists_chain_to_complete_of_sched` below
(design ruling (F)), which asks room only at the designated position
along the scheduled chain. -/
theorem IterState.exists_chain_to_complete_of_room
    (G : IterState) (hG : G.Inv)
    (hroom : ∀ G₁ : IterState, Relation.ReflTransGen IterState.AnyStep G G₁ →
      G₁.Inv → G₁.Room) :
    ∃ G', Relation.ReflTransGen IterState.AnyStep G G' ∧ G'.play.Complete ∧
      G'.Inv :=
  IterState.exists_chain_to_complete_any_aux_of_room G.play.phi G hG hroom rfl

end OracleDischarge

section RoomNecessity

/-- Room is necessary (the sharpness half of the step oracle): at a
successor node, any legal focus step whose labels are the `Δ`-labels
recovered from `X`-sets already forces the room inequality. The
counting is the point: the two labels have `boundA + 1` and
`boundB + 1` elements, share the common maximum `M`, and their
non-maximal elements are `boundA + boundB` distinct fresh values in
`(B, M)` — the (J1) separation keeps the two blocks disjoint — so
`B + boundA + boundB + 1 ≤ M`; and `M` lies in the node's
`succDelta`, hence `M ≤ children.length - 1`. Legality alone
suffices: exactness is implied by legality (`exact_of_legal`), and no
hypothesis on the table or on the rest of the state is used. Together
with `exists_anyStep_of_unfinished` (room implies a step), room is
exactly the obstruction to a step at a designated successor node in
the fixed-tree setting: no unconditional step oracle can hold there
while the table's `d`-values are unbounded (paper §4, `d_x ∈ ω`
arbitrary), so discharging room needs the tree to grow with the play
(design (A)) or the tree to be built to fit the table. -/
theorem room_necessary_of_step {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {δ : Ordinal.{0}} {S : WTree.{0}} (hδ : S.label = δ + 1)
    (F : FocusData) (B : ℕ)
    (Tp : FocusStep) (hTpD : Tp.data = F) (hTpL : Tp.IsLegal B)
    {Xi Xj : Finset ℕ}
    (hrecI : (↑Tp.label.Δi : Set ℕ) = deltaLabel fund Xi S)
    (hrecJ : (↑Tp.label.Δj : Set ℕ) = deltaLabel fund Xj S) :
    B + F.boundA + F.boundB + 1 < S.children.length := by
  obtain ⟨hcardI, hcardJ, hMB, hfreshI, hfreshJ, hsep, -, -, -, -⟩ := hTpL
  rw [hTpD] at hcardI hcardJ
  -- The labels are the node's `succDelta` sets.
  have hΔi : (↑Tp.label.Δi : Set ℕ) = ↑(succDelta Xi S) :=
    hrecI.trans (deltaLabel_of_label_succ hδ)
  have hΔj : (↑Tp.label.Δj : Set ℕ) = ↑(succDelta Xj S) :=
    hrecJ.trans (deltaLabel_of_label_succ hδ)
  -- The common maximum lies in the `succDelta` set, hence below the
  -- terminal index.
  have hMmem : Tp.label.commonMax ∈ succDelta Xi S := by
    have h : Tp.label.commonMax ∈ (↑Tp.label.Δi : Set ℕ) :=
      SimLabel.commonMax_mem_i Tp.label
    rw [hΔi] at h
    exact Finset.mem_coe.mp h
  have hMle : Tp.label.commonMax ≤ S.children.length - 1 := by
    rw [mem_succDelta_iff] at hMmem
    rcases hMmem with ⟨j, hji, -⟩ | hlast
    · have hj := j.isLt
      omega
    · omega
  -- The erased labels have the prescribed numbers of fresh values.
  have hcardEi : (Tp.label.Δi.erase Tp.label.commonMax).card = F.boundA := by
    rw [Finset.card_erase_of_mem (SimLabel.commonMax_mem_i Tp.label), hcardI]
    have hA := F.boundA_add_one
    omega
  have hcardEj : (Tp.label.Δj.erase Tp.label.commonMax).card = F.boundB := by
    rw [Finset.card_erase_of_mem (SimLabel.commonMax_mem_j Tp.label), hcardJ]
    have hB := F.boundB_add_one
    omega
  -- Both erased labels sit inside the fresh interval `(B, M)`.
  have hsubI : Tp.label.Δi.erase Tp.label.commonMax ⊆
      Finset.Ico (B + 1) Tp.label.commonMax := by
    intro x hx
    rw [Finset.mem_erase] at hx
    rw [Finset.mem_Ico]
    have hBx : B < x := hfreshI x hx.2 hx.1
    have hle : x ≤ Tp.label.commonMax := Tp.label.le_commonMax_i hx.2
    constructor <;> omega
  have hsubJ : Tp.label.Δj.erase Tp.label.commonMax ⊆
      Finset.Ico (B + 1) Tp.label.commonMax := by
    intro x hx
    rw [Finset.mem_erase] at hx
    rw [Finset.mem_Ico]
    have hBx : B < x := hfreshJ x hx.2 hx.1
    have hle : x ≤ Tp.label.commonMax := Tp.label.le_commonMax_j hx.2
    constructor <;> omega
  -- The (J1) separation keeps the two erased labels disjoint.
  have hdisj : Disjoint (Tp.label.Δi.erase Tp.label.commonMax)
      (Tp.label.Δj.erase Tp.label.commonMax) := by
    rw [Finset.disjoint_left]
    intro x hxI hxJ
    rw [Finset.mem_erase] at hxI hxJ
    exact absurd (hsep x hxI.2 hxI.1 x hxJ.2 hxJ.1) (lt_irrefl x)
  -- Counting the fresh values gives the room inequality.
  have hcount : F.boundA + F.boundB ≤ Tp.label.commonMax - B - 1 := by
    have hunion : (Tp.label.Δi.erase Tp.label.commonMax ∪
        Tp.label.Δj.erase Tp.label.commonMax).card = F.boundA + F.boundB := by
      rw [Finset.card_union_of_disjoint hdisj, hcardEi, hcardEj]
    have hle : (Tp.label.Δi.erase Tp.label.commonMax ∪
        Tp.label.Δj.erase Tp.label.commonMax).card ≤
          (Finset.Ico (B + 1) Tp.label.commonMax).card := by
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact hsubI hx
      · exact hsubJ hx
    rw [Nat.card_Ico] at hle
    omega
  omega

/-- Room is necessary at the state level: if a focus step exists at
all from an invariant state, then room already holds at the step's
own designated successor node — the converse of
`exists_anyStep_of_unfinished` at that node. The leaf case of
`isWTree_cases` contradicts the step's `nq.label ≠ 0`, the limit case
contradicts the table datum's label bound (`1 ≤ label ≤ 3` against
`δ ≥ ω`), and the successor case is `room_necessary_of_step`. Hence
the conditional form of the step oracle is sharp: at a designated
successor node, room holds if and only if a step exists. -/
theorem IterState.room_of_step {G G₂ : IterState} (hG : G.Inv)
    (hstep : IterState.Step G G₂) :
    ∃ p F nq, p ∈ G.build.created ∧ 0 < G.build.quota p ∧
      G.build.IsDesignated (p ++ [G.build.nextSlot p]) ∧
      G.tab (p ++ [G.build.nextSlot p]) = some F ∧ F.Legal ∧
      G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some nq ∧
      nq.label ≠ 0 ∧
      G.strong.bound + F.boundA + F.boundB + 1 < nq.children.length := by
  obtain ⟨p, F, Tp, nq, Xi, Xj, hp, hqpos, hqdes, htab, hF, hat, hnq0,
    _hFpos, hTpD, hTpL, _hTpE, hrecI, hrecJ, rfl⟩ := hstep
  refine ⟨p, F, nq, hp, hqpos, hqdes, htab, hF, hat, hnq0, ?_⟩
  obtain ⟨_hWF, _hPlay, _hSI, _hLink, _hExact, _hTree, _hPre, _hChild, hData⟩ := hG
  have hmemW := memW_atPath G.htree hat
  rcases isWTree_cases hmemW.1 with ⟨n, h0, -⟩ | ⟨δ, cs, hδ, hne, -, hch⟩ |
      ⟨δ, k, c, hδlim, hδ, -, -⟩
  · exact absurd h0 hnq0
  · exact room_necessary_of_step hδ F G.strong.bound Tp hTpD hTpL hrecI hrecJ
  · exfalso
    obtain ⟨F', htab', _hF', _hF'pos, hF'label⟩ := hData _ _ hat hnq0
    have hFF : F' = F := by
      rw [htab] at htab'
      exact Option.some.inj htab'.symm
    rw [hFF] at hF'label
    have hle3 : (F.label : Ordinal.{0}) ≤ 3 := by exact_mod_cast F.hlabel.2
    rw [hF'label] at hle3
    have hω : Ordinal.omega0 ≤ δ := Ordinal.omega0_le_of_isSuccLimit hδlim
    rw [← hδ] at hω
    have h3ω : (3 : Ordinal.{0}) < Ordinal.omega0 :=
      Ordinal.lt_omega0.mpr ⟨3, by norm_cast⟩
    exact absurd (le_trans hω hle3) (not_le_of_gt h3ω)

end RoomNecessity

section RoomSchedule

/-- Child counts along the assignment order — the arithmetic design (2)
of brick 7 part 3, for the (B′) tree built to fit the table, in its
(i′) superincreasing form (design ruling, Lewis 2026-12-06 14:00).

The parameter is the running sum `S`: the count at a step whose
table-bound sum is `s` (the `boundA + boundB` of the focus datum at
the designated position) is `S + s + 2`, and the next step's running
sum is `S` grown by that count (`S + (S + s + 2)`). Called as
`roomCounts B ss`, the first count is `B + s₀ + 2` — room at the
first step, from the initial bound `B` — and every later count
exceeds the sum of all earlier counts plus its own table bound
(`roomCounts_exceeds_prev`). The superincreasing growth is what the
leaf-terminal-value counting needs: the leaves created before step
`i` number at most the running sum `Sᵢ` (their values are the fresh
increasing sequence `0, 1, 2, …`), so the bound in force before step
`i` — the largest successor terminal index so far, or the largest
leaf value so far — stays below `Sᵢ`, and `Sᵢ + sᵢ + 1 < Lᵢ`: room
at every step. The root's own count is not part of this schedule —
it fixes how many top-level groups there are, and room is only ever
asked of the node created at a step. -/
def roomCounts : ℕ → List ℕ → List ℕ
  | _, [] => []
  | S, s :: ss => (S + s + 2) :: roomCounts (S + (S + s + 2)) ss

/-- The running sums in force before each step, in order: the `i`-th
entry is `B + Σ_{j<i} Lⱼ` — the ceiling for the bound at schedule
index `i` (see `schedBound`). The bound before step `i` is at most
the largest successor terminal index so far (`L_{i-1} - 1`) or the
largest leaf value so far (below the leaf count, itself below the
running sum), hence at most `Sᵢ`. The list has the same length as
the table-bound list. -/
def roomSums : ℕ → List ℕ → List ℕ
  | _, [] => []
  | S, s :: ss => S :: roomSums (S + (S + s + 2)) ss

theorem roomCounts_length (B : ℕ) (ss : List ℕ) :
    (roomCounts B ss).length = ss.length := by
  induction ss generalizing B with
  | nil => rfl
  | cons s ss ih => simp [roomCounts, ih]

theorem roomSums_length (B : ℕ) (ss : List ℕ) :
    (roomSums B ss).length = ss.length := by
  induction ss generalizing B with
  | nil => rfl
  | cons s ss ih => simp [roomSums, ih]

/-- The scheduled lists have the same indices as the table-bound list:
an index valid for `ss` is valid for both of them. -/
theorem roomCounts_lt_length {B : ℕ} {ss : List ℕ} {i : ℕ}
    (hi : i < ss.length) : i < (roomCounts B ss).length := by
  rw [roomCounts_length]; exact hi

theorem roomSums_lt_length {B : ℕ} {ss : List ℕ} {i : ℕ}
    (hi : i < ss.length) : i < (roomSums B ss).length := by
  rw [roomSums_length]; exact hi

/-- Reading one step past the head of the schedule is reading the tail
schedule from the grown bound — the induction step for all the
`getElem` lemmas below. The `getElem` validity proofs are carried
explicitly (`a[i]'h`): on a computed list Lean cannot synthesise them
from `i < ss.length` alone. -/
theorem roomCounts_cons_succ (B s : ℕ) (ss : List ℕ) (j : ℕ)
    (hj : j < ss.length) :
    (roomCounts B (s :: ss))[j + 1]'(roomCounts_lt_length (by
      simp only [List.length_cons]; omega)) =
    (roomCounts (B + (B + s + 2)) ss)[j]'(roomCounts_lt_length hj) := rfl

theorem roomSums_cons_succ (B s : ℕ) (ss : List ℕ) (j : ℕ)
    (hj : j < ss.length) :
    (roomSums B (s :: ss))[j + 1]'(roomSums_lt_length (by
      simp only [List.length_cons]; omega)) =
    (roomSums (B + (B + s + 2)) ss)[j]'(roomSums_lt_length hj) := rfl

theorem list_cons_succ (s : ℕ) (ss : List ℕ) (j : ℕ)
    (hj : j < ss.length) :
    (s :: ss)[j + 1]'(by simp only [List.length_cons]; omega) =
    ss[j]'hj := rfl

theorem roomCounts_cons_zero (B s : ℕ) (ss : List ℕ) :
    (roomCounts B (s :: ss))[0]'(by simp [roomCounts_length]) = B + s + 2 := rfl

theorem roomSums_cons_zero (B s : ℕ) (ss : List ℕ) :
    (roomSums B (s :: ss))[0]'(by simp [roomSums_length]) = B := rfl

theorem list_cons_zero (s : ℕ) (ss : List ℕ) :
    (s :: ss)[0]'(by simp) = s := rfl

/-- The count at step `i` is exactly the running sum before that step
plus its table bound plus two — the room inequality with one to spare. -/
theorem roomCounts_getElem_eq (B : ℕ) (ss : List ℕ) (i : ℕ)
    (hi : i < ss.length) :
    (roomCounts B ss)[i]'(roomCounts_lt_length hi) =
    (roomSums B ss)[i]'(roomSums_lt_length hi) + ss[i] + 2 := by
  induction ss generalizing B i with
  | nil => simp at hi
  | cons s ss ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < ss.length := by
        simp only [List.length_cons] at hi; omega
      rw [roomCounts_cons_succ B s ss j hj, roomSums_cons_succ B s ss j hj,
        list_cons_succ s ss j hj]
      exact ih (B + (B + s + 2)) j hj

/-- Room at every step: the running sum before step `i` plus its table
bound plus one is strictly below the count chosen there. -/
theorem roomCounts_room (B : ℕ) (ss : List ℕ) (i : ℕ)
    (hi : i < ss.length) :
    (roomSums B ss)[i]'(roomSums_lt_length hi) + ss[i] + 1 <
      (roomCounts B ss)[i]'(roomCounts_lt_length hi) := by
  rw [roomCounts_getElem_eq B ss i hi]
  omega

/-- The running sum never drops below the starting bound. -/
theorem roomSums_ge (B : ℕ) (ss : List ℕ) (i : ℕ)
    (hi : i < ss.length) :
    B ≤ (roomSums B ss)[i]'(roomSums_lt_length hi) := by
  induction ss generalizing B i with
  | nil => simp at hi
  | cons s ss ih =>
    cases i with
    | zero => exact Nat.le_refl B
    | succ j =>
      have hj : j < ss.length := by
        simp only [List.length_cons] at hi; omega
      rw [roomSums_cons_succ B s ss j hj]
      have h := ih (B + (B + s + 2)) j hj
      omega

/-- The head of a nonempty sums list is the starting bound. -/
theorem roomSums_head (B : ℕ) (ss : List ℕ) (hne : ss ≠ []) :
    (roomSums B ss)[0]'(by
      rw [roomSums_length]
      cases ss with
      | nil => exact absurd rfl hne
      | cons s ss => simp only [List.length_cons]; omega) = B := by
  cases ss with
  | nil => exact absurd rfl hne
  | cons s ss => exact roomSums_cons_zero B s ss

/-- The running sum before the next step is the running sum before
this step plus the count just chosen: the next step's ceiling grows
by the whole count, which is what makes the schedule
superincreasing — the ceiling at `i + 1` already exceeds every leaf
value the step at `i` can create, and the terminal index it leaves
behind (`Lᵢ - 1`) sits inside it. -/
theorem roomSums_succ (B : ℕ) (ss : List ℕ) (i : ℕ)
    (hi : i < ss.length) (hi' : i + 1 < ss.length) :
    (roomSums B ss)[i + 1]'(roomSums_lt_length hi') =
      (roomSums B ss)[i]'(roomSums_lt_length hi) +
        (roomCounts B ss)[i]'(roomCounts_lt_length hi) := by
  induction ss generalizing B i with
  | nil => simp at hi
  | cons s ss ih =>
    cases i with
    | zero =>
      have h0 : 0 < ss.length := by
        simp only [List.length_cons] at hi'; omega
      have hne : ss ≠ [] := by
        intro hnil; subst hnil; simp at h0
      rw [roomSums_cons_succ B s ss 0 h0, roomSums_cons_zero,
        roomCounts_cons_zero, roomSums_head (B + (B + s + 2)) ss hne]
    | succ j =>
      have hj : j < ss.length := by
        simp only [List.length_cons] at hi; omega
      have hj' : j + 1 < ss.length := by
        simp only [List.length_cons] at hi'; omega
      rw [roomSums_cons_succ B s ss (j + 1) hj',
        roomSums_cons_succ B s ss j hj, roomCounts_cons_succ B s ss j hj]
      exact ih (B + (B + s + 2)) j hj hj'

/-- Every earlier count is at most the running sum before a later
step: the sum `Sᵢ = B + Σ_{j<i} Lⱼ` contains each `Lⱼ`, `j < i`, as
a summand. This is the superincreasing content — an earlier count
plus the current table bound still fits under the current count. -/
theorem roomCounts_le_roomSums_of_lt (B : ℕ) (ss : List ℕ) (j i : ℕ)
    (hji : j < i) (hj : j < ss.length) (hi : i < ss.length) :
    (roomCounts B ss)[j]'(roomCounts_lt_length hj) ≤
      (roomSums B ss)[i]'(roomSums_lt_length hi) := by
  induction ss generalizing B j i with
  | nil => simp at hi
  | cons s ss ih =>
    cases i with
    | zero => exact absurd hji (Nat.not_lt_zero j)
    | succ k =>
      cases j with
      | zero =>
        have hk : k < ss.length := by
          simp only [List.length_cons] at hi; omega
        rw [roomCounts_cons_zero, roomSums_cons_succ B s ss k hk]
        have h := roomSums_ge (B + (B + s + 2)) ss k hk
        omega
      | succ m =>
        have hm : m < k := by omega
        have hk : k < ss.length := by
          simp only [List.length_cons] at hi; omega
        have hm' : m < ss.length := by omega
        rw [roomCounts_cons_succ B s ss m hm',
          roomSums_cons_succ B s ss k hk]
        exact ih (B + (B + s + 2)) m k hm hm' hk

/-- Each step's count exceeds every earlier count plus its own table
bound — the headline property of the design: counts grow along the
assignment order past the running maximum plus the table bound. -/
theorem roomCounts_exceeds_prev (B : ℕ) (ss : List ℕ) (j i : ℕ)
    (hji : j < i) (hj : j < ss.length) (hi : i < ss.length) :
    (roomCounts B ss)[j]'(roomCounts_lt_length hj) + ss[i] <
      (roomCounts B ss)[i]'(roomCounts_lt_length hi) := by
  have hle := roomCounts_le_roomSums_of_lt B ss j i hji hj hi
  have hget := roomCounts_getElem_eq B ss i hi
  omega

/-- The counts are strictly increasing along the assignment order. -/
theorem roomCounts_strictMono (B : ℕ) (ss : List ℕ) (j i : ℕ)
    (hji : j < i) (hj : j < ss.length) (hi : i < ss.length) :
    (roomCounts B ss)[j]'(roomCounts_lt_length hj) <
      (roomCounts B ss)[i]'(roomCounts_lt_length hi) := by
  have h := roomCounts_exceeds_prev B ss j i hji hj hi
  omega

/-- The schedule discharges the room inequality at a step whose table
datum has `boundA + boundB` equal to the scheduled table-bound sum:
with the running sum (the bound's ceiling) in force, the count
chosen there exceeds `bound + boundA + boundB + 1` — exactly what
`IterState.Room` asks for at the designated successor node. -/
theorem roomCounts_room_focusData {B : ℕ} {ss : List ℕ} {i : ℕ}
    (hi : i < ss.length) (F : FocusData)
    (hs : ss[i] = F.boundA + F.boundB) :
    (roomSums B ss)[i]'(roomSums_lt_length hi) + F.boundA + F.boundB + 1 <
      (roomCounts B ss)[i]'(roomCounts_lt_length hi) := by
  -- `rw [← hs]` fails here: `X + A + B + 1` is left-associated, so the
  -- subterm `A + B` never occurs. Rewrite in the hypothesis instead
  -- and let `omega` sort out the association.
  have h := roomCounts_room B ss i hi
  rw [hs] at h
  omega

end RoomSchedule

section SchedTree

/-- Concatenating ranges: the initial segment of length `m + n` is the
initial segment of length `m` followed by the initial segment of
length `n` shifted by `m`. -/
theorem range_add_map (m n : ℕ) :
    List.range (m + n) = List.range m ++ (List.range n).map (· + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : m + (n + 1) = (m + n) + 1 := by omega
    rw [e, List.range_succ, ih, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc, Nat.add_comm n m]

/-- The leaf-terminal lists of the scheduled tree, built from the tail
of the count list by a bounded recursion: the `j`-th list is the
`j`-th count's worth of fresh terminal values, as one consecutive
block of the increasing sequence `0, 1, 2, …` — the offset is threaded
through, so the flattened list is a single initial segment of `ℕ`.
`n` is fuel: only the first `n` entries of the count list are used,
so the definition is total even when the count list is short (the API
lemmas below all carry the side condition that it is long enough). -/
def schedLeafListsGo (off : ℕ) (n : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | L :: Ls =>
    match n with
    | 0 => []
    | n' + 1 => (List.range L).map (· + off) :: schedLeafListsGo (off + L) n' Ls

/-- The level-one terminal lists of the scheduled tree, from a count
list `Ls`: the first entry fixes how many level-one nodes there are,
and the remaining entries fix their leaf counts; the values are the
fresh increasing sequence, each list one consecutive block. -/
def schedLeafLists : List ℕ → List (List ℕ)
  | [] => []
  | L₀ :: Ls => schedLeafListsGo 0 L₀ Ls

/-- The `levelThree` table of the scheduled tree: a single top-level
group, whose level-one nodes are the scheduled ones. One group is
enough: the successor positions are then `[0]` and `[0, j]`, in lex
order, of ranks `0` and `1 + j` — exactly the schedule's indices. -/
def schedGroups (B : ℕ) (ss : List ℕ) : List (List (List ℕ)) :=
  [schedLeafLists (roomCounts B ss)]

/-- The scheduled tree: the `W_3` tree built to fit the schedule
(`B`, `ss`) — its successor positions, in lex order, have exactly the
scheduled child counts, and its leaves carry the fresh increasing
terminal values. -/
def schedTree (B : ℕ) (ss : List ℕ) : WTree.{0} :=
  levelThree (schedGroups B ss)

/-- The length of the bounded leaf-list recursion: at most the fuel,
at most the count list. -/
theorem schedLeafListsGo_length (off : ℕ) (n : ℕ) (Ms : List ℕ) :
    (schedLeafListsGo off n Ms).length = min n Ms.length := by
  induction Ms generalizing off n with
  | nil =>
    cases n with
    | zero => rfl
    | succ n' => rfl
  | cons L Ls ih =>
    cases n with
    | zero => rfl
    | succ n' =>
      have hgo : schedLeafListsGo off (n' + 1) (L :: Ls) =
          (List.range L).map (· + off) :: schedLeafListsGo (off + L) n' Ls := rfl
      rw [hgo, List.length_cons, ih, List.length_cons]
      omega

/-- Flattening the bounded leaf-list recursion gives one initial
segment, shifted by the starting offset. -/
theorem schedLeafListsGo_flatten (off : ℕ) (n : ℕ) (Ms : List ℕ)
    (h : n ≤ Ms.length) :
    (schedLeafListsGo off n Ms).flatten =
      (List.range ((Ms.take n).sum)).map (· + off) := by
  revert h
  induction Ms generalizing off n with
  | nil =>
    intro h
    have hn : n = 0 := by simpa using h
    subst hn
    rfl
  | cons L Ls ih =>
    intro h
    cases n with
    | zero => rfl
    | succ n' =>
      have h' : n' ≤ Ls.length := by
        simp only [List.length_cons] at h; omega
      have hsum : ((L :: Ls).take (n' + 1)).sum = L + (Ls.take n').sum := rfl
      have hgo : schedLeafListsGo off (n' + 1) (L :: Ls) =
          (List.range L).map (· + off) :: schedLeafListsGo (off + L) n' Ls := rfl
      rw [hsum, hgo, List.flatten_cons, ih (off + L) n' h', range_add_map,
        List.map_append, List.map_map]
      have hfun : (· + (off + L)) = (· + off) ∘ (· + L) := by
        funext x
        simp only [Function.comp_apply]
        omega
      rw [hfun]

/-- Flattening the level-one lists gives one initial segment. -/
theorem schedLeafLists_flatten (L₀ : ℕ) (Ls : List ℕ) (h : L₀ ≤ Ls.length) :
    (schedLeafLists (L₀ :: Ls)).flatten =
      List.range ((Ls.take L₀).sum) := by
  show (schedLeafListsGo 0 L₀ Ls).flatten = List.range ((Ls.take L₀).sum)
  rw [schedLeafListsGo_flatten 0 L₀ Ls h]
  simp

/-- The number of level-one lists is the first count, when the count
list is long enough. -/
theorem schedLeafLists_length (L₀ : ℕ) (Ls : List ℕ) (h : L₀ ≤ Ls.length) :
    (schedLeafLists (L₀ :: Ls)).length = L₀ := by
  show (schedLeafListsGo 0 L₀ Ls).length = L₀
  rw [schedLeafListsGo_length]
  exact min_eq_left h

/-- Every leaf list in the bounded recursion is nonempty, when every
count is positive. -/
theorem schedLeafListsGo_mem_nonempty (off : ℕ) (n : ℕ) (Ms : List ℕ)
    (hpos : ∀ L ∈ Ms, 0 < L) {g : List ℕ}
    (hg : g ∈ schedLeafListsGo off n Ms) : g ≠ [] := by
  revert hpos hg
  induction Ms generalizing off n with
  | nil =>
    intro hpos hg
    have hgo : schedLeafListsGo off n [] = [] := by simp only [schedLeafListsGo]
    rw [hgo] at hg
    simp at hg
  | cons L Ls ih =>
    intro hpos hg
    cases n with
    | zero =>
      have hgo : schedLeafListsGo off 0 (L :: Ls) = [] := rfl
      rw [hgo] at hg
      simp at hg
    | succ n' =>
      have hgo : schedLeafListsGo off (n' + 1) (L :: Ls) =
          (List.range L).map (· + off) :: schedLeafListsGo (off + L) n' Ls := rfl
      rw [hgo, List.mem_cons] at hg
      rcases hg with rfl | hg
      · have hL : 0 < L := hpos L List.mem_cons_self
        intro hnil
        have h0 : ((List.range L).map (· + off)).length = 0 := by
          rw [hnil]; rfl
        rw [List.length_map, List.length_range] at h0
        omega
      · exact ih (off + L) n' (fun M hM => hpos M (List.mem_cons_of_mem L hM)) hg

/-- Every level-one list of the scheduled tree is nonempty, when every
count is positive. -/
theorem schedLeafLists_mem_nonempty (L₀ : ℕ) (Ls : List ℕ)
    (hpos : ∀ L ∈ L₀ :: Ls, 0 < L) {g : List ℕ}
    (hg : g ∈ schedLeafLists (L₀ :: Ls)) : g ≠ [] :=
  schedLeafListsGo_mem_nonempty 0 L₀ Ls
    (fun M hM => hpos M (List.mem_cons_of_mem L₀ hM)) hg

/-- Every scheduled count is positive (it is a running sum plus a
table bound plus two). -/
theorem roomCounts_pos (B : ℕ) (ss : List ℕ) (i : ℕ) (hi : i < ss.length) :
    0 < (roomCounts B ss)[i]'(roomCounts_lt_length hi) := by
  have h := roomCounts_getElem_eq B ss i hi
  rw [h]
  omega

/-- An initial segment is strictly increasing. -/
theorem pairwise_range : ∀ N : ℕ, (List.range N).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | N + 1 => by
    rw [List.range_succ, List.pairwise_append]
    refine ⟨pairwise_range N, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    subst hb
    exact ha

/-- The scheduled tree is a genuine `W_3` tree (for any fundamental
sequence): one top-level group, every level-one list nonempty (its
count is at least two), and the flattened terminal values are one
initial segment, hence strictly increasing. The side condition is the
schedule's exact-coverage condition: the table-bound list has length
`B + s₀ + 3`, one more than the first count — so the single group's
level-one nodes are exactly the schedule's successor positions after
the first. -/
theorem schedTree_memW {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2) {fund : Ordinal.{0} → ℕ → Ordinal.{0}} :
    MemW fund 3 (schedTree B (s₀ :: ss')) := by
  have hle : B + s₀ + 2 ≤ (roomCounts (B + (B + s₀ + 2)) ss').length := by
    rw [roomCounts_length]; omega
  have hlen1 : (schedLeafLists ((B + s₀ + 2) ::
      roomCounts (B + (B + s₀ + 2)) ss')).length = B + s₀ + 2 :=
    schedLeafLists_length _ _ hle
  have hpos : ∀ M ∈ (B + s₀ + 2) :: roomCounts (B + (B + s₀ + 2)) ss', 0 < M := by
    intro M hM
    rw [List.mem_cons] at hM
    rcases hM with rfl | hM
    · omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hM
      rw [roomCounts_length] at hi
      exact roomCounts_pos (B + (B + s₀ + 2)) ss' i hi
  show MemW fund 3 (levelThree [schedLeafLists (roomCounts B (s₀ :: ss'))])
  rw [show roomCounts B (s₀ :: ss') =
      (B + s₀ + 2) :: roomCounts (B + (B + s₀ + 2)) ss' from rfl]
  apply memW_levelThree
  · intro g hg
    rw [List.mem_singleton] at hg
    subst hg
    refine ⟨?_, ?_⟩
    · intro hnil
      rw [hnil, List.length_nil] at hlen1
      omega
    · intro h hh
      exact schedLeafLists_mem_nonempty _ _ hpos hh
  · simp
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [schedLeafLists_flatten _ _ hle]
    exact pairwise_range _

end SchedTree


section SchedCeil

/-- The ceiling for the bound at schedule index `i` (design ruling
(i′)): the `i`-th running sum while successor steps remain, and the
final running sum — the fold of `S ↦ S + (S + u + 2)` over the whole
table-bound list — once the schedule is exhausted (no successor step
is left to take). The invariant keeps the bound *below* this ceiling,
not equal to it: a successor step leaves the bound at the terminal
index just written (`Lᵢ - 1 ≤ Sᵢ₊₁`), a leaf step ratchets it up to
its terminal value (below the running sum, since leaf values are the
fresh increasing sequence), so the bound in force is always some
value at most the ceiling — and room at the next step needs exactly
that (`bound ≤ Sᵢ` gives `bound + sᵢ + 1 < Lᵢ`). -/
def schedBound (B : ℕ) (ss : List ℕ) (i : ℕ) : ℕ :=
  if h : i < ss.length then (roomSums B ss)[i]'(roomSums_lt_length h)
  else ss.foldl (fun S u => S + (S + u + 2)) B

/-- Inside the schedule, the ceiling is the running sum. -/
theorem schedBound_eq_of_lt {B : ℕ} {ss : List ℕ} {i : ℕ}
    (hi : i < ss.length) :
    schedBound B ss i = (roomSums B ss)[i]'(roomSums_lt_length hi) := by
  unfold schedBound
  rw [dif_pos hi]

/-- Past the schedule, the ceiling is the final folded sum. -/
theorem schedBound_final {B : ℕ} {ss : List ℕ} {i : ℕ}
    (hi : ¬ i < ss.length) :
    schedBound B ss i = ss.foldl (fun S u => S + (S + u + 2)) B := by
  unfold schedBound
  rw [dif_neg hi]

/-- The ceiling just after the last successor step: if `i` is the
last index of the schedule, the ceiling at `i + 1` is the running sum
at `i` grown by the last count — the value the fold leaves behind
there, by `roomSums_succ`'s terminal form. -/
theorem schedBound_succ_last {B : ℕ} {ss : List ℕ} {i : ℕ}
    (hi : i + 1 = ss.length) :
    schedBound B ss (i + 1) =
      (roomSums B ss)[i]'(roomSums_lt_length (by omega)) +
        (roomCounts B ss)[i]'(roomCounts_lt_length (by omega)) := by
  unfold schedBound
  rw [dif_neg (by omega : ¬ i + 1 < ss.length)]
  induction ss generalizing B i with
  | nil => simp at hi
  | cons s ss ih =>
    cases ss with
    | nil =>
      have hi0 : i = 0 := by
        simp only [List.length_cons, List.length_nil] at hi; omega
      subst hi0
      rfl
    | cons t ss' =>
      have hlen : 1 ≤ i := by
        simp only [List.length_cons] at hi; omega
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hi' : j + 1 = (t :: ss').length := by
        simp only [List.length_cons] at hi ⊢; omega
      have h := ih (B := B + (B + s + 2)) (i := j) hi'
      have hfold : (s :: t :: ss').foldl (fun S u => S + (S + u + 2)) B =
          (t :: ss').foldl (fun S u => S + (S + u + 2)) (B + (B + s + 2)) := rfl
      rw [hfold, h, roomSums_cons_succ B s (t :: ss') j
        (by simp only [List.length_cons] at hi ⊢; omega),
        roomCounts_cons_succ B s (t :: ss') j
        (by simp only [List.length_cons] at hi ⊢; omega)]

end SchedCeil

section BoundEvolution

/-- The bound after a successor step is the maximum of the old bound
and the step label's common maximum — by definition of
`StrongPlay.extend`. -/
theorem step_bound_eq (G : IterState) (p : List ℕ) (F : FocusData)
    (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ) :
    (G.step p F Tp nq Xi Xj).strong.bound =
      max G.strong.bound Tp.label.commonMax := rfl

/-- At a successor step whose label's common maximum is the node's
terminal index, the bound after the step is exactly that terminal
index: room forces the old bound strictly below it, so the `max`
resolves to the new value. This is the bound half of the schedule:
`roomSums_succ` says the ceiling after step `i` grows by the count
just chosen, so the terminal index the step leaves behind sits
inside the next ceiling. -/
theorem step_bound_eq_of_terminal {G : IterState} {p : List ℕ} {F : FocusData}
    {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    (hroom : G.strong.bound + F.boundA + F.boundB + 1 < nq.children.length)
    (hcm : Tp.label.commonMax = nq.children.length - 1) :
    (G.step p F Tp nq Xi Xj).strong.bound = nq.children.length - 1 := by
  rw [step_bound_eq, hcm]
  exact Nat.max_eq_right (by omega)

/-- The bound after a leaf step is the maximum of the old bound and
the leaf's terminal value — by definition of `StrongPlay.extendLeaf`
and `leafLabel_commonMax`. -/
theorem leafStep_bound_eq (G : IterState) (p : List ℕ) (n : ℕ)
    (nq : WTree.{0}) :
    (G.leafStep p n nq).strong.bound = max G.strong.bound n := by
  rw [show (G.leafStep p n nq).strong.bound =
      max G.strong.bound (SimLabel.leafLabel n).commonMax from rfl,
    SimLabel.leafLabel_commonMax]

/-- A leaf step whose terminal value lies within the current bound
leaves the bound unchanged — the flat-terminal-value control the
assembly needs: leaf steps do not advance the schedule, so the
schedule index counts successor steps only. -/
theorem leafStep_bound_eq_of_le {G : IterState} {p : List ℕ} {n : ℕ}
    {nq : WTree.{0}} (hn : n ≤ G.strong.bound) :
    (G.leafStep p n nq).strong.bound = G.strong.bound := by
  rw [leafStep_bound_eq]
  exact Nat.max_eq_left hn

/-- A leaf step whose terminal value lies below the ceiling leaves
the bound below the ceiling: the bound after the step is the maximum
of the old bound and the leaf value, and both are below the ceiling.
This is the leaf half of the schedule-preservation wiring — the
ceiling is what the `SchedTree` construction must keep leaf values
under (brick 7 part 3 (b)): the leaf created at index `i` has value
below `schedBound B ss i`, since leaf values are the fresh increasing
sequence and fewer than the running sum have been created. -/
theorem leafStep_bound_le_of_le {G : IterState} {p : List ℕ} {n : ℕ}
    {nq : WTree.{0}} {B : ℕ} {ss : List ℕ} {i : ℕ}
    (hB : G.strong.bound ≤ schedBound B ss i)
    (hn : n ≤ schedBound B ss i) :
    (G.leafStep p n nq).strong.bound ≤ schedBound B ss i := by
  rw [leafStep_bound_eq]
  exact max_le hB hn

/-- The bound stays below the ceiling across a successor step: if the
bound before the step is below the ceiling at index `i`, the
designated node's count is the scheduled count at `i`, and the
step's datum has the scheduled table-bound sum, then the bound after
the step is below the ceiling at `i + 1` — the step that
`roomCounts_room_focusData` discharges, with the terminal index it
leaves behind (`Lᵢ - 1`) inside the next ceiling (`Sᵢ₊₁ = Sᵢ + Lᵢ`,
or the final fold at the last step). Together with
`leafStep_bound_le_of_le`, this is the assembly wiring for the bound:
successor steps advance the schedule by one, leaf steps (with
terminal values below the ceiling) leave the index in place. -/
theorem step_bound_scheduled {G : IterState} {p : List ℕ} {F : FocusData}
    {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {B : ℕ} {ss : List ℕ} {i : ℕ}
    (hi : i < ss.length)
    (hB : G.strong.bound ≤ schedBound B ss i)
    (hL : nq.children.length =
      (roomCounts B ss)[i]'(roomCounts_lt_length hi))
    (hs : ss[i] = F.boundA + F.boundB)
    (hcm : Tp.label.commonMax = nq.children.length - 1) :
    (G.step p F Tp nq Xi Xj).strong.bound ≤ schedBound B ss (i + 1) := by
  have hroom : G.strong.bound + F.boundA + F.boundB + 1 < nq.children.length := by
    rw [schedBound_eq_of_lt hi] at hB
    rw [hL]
    have h := roomCounts_room_focusData (B := B) hi F hs
    omega
  rw [step_bound_eq_of_terminal hroom hcm, hL]
  by_cases hi' : i + 1 < ss.length
  · rw [schedBound_eq_of_lt hi']
    have hsucc := roomSums_succ B ss i hi hi'
    omega
  · have hlast : i + 1 = ss.length := by omega
    rw [schedBound_succ_last hlast]
    omega

end BoundEvolution

section BoundRatchet

/-- The common maximum of a realised successor step is forced: any
focus step whose labels are the `Δ`-labels recovered from `X`-sets at
a successor node has common maximum exactly the node's terminal index.
This is not a choice of the construction in `exists_succStep_realizing`:
`succDelta` always contains the terminal index (`last_mem_succDelta`),
and every element of a `Δ`-label at a successor node is at most it, so
the maximum of the label — the common maximum of the two games — is
the terminal index, whatever legal and exact step is taken. -/
theorem commonMax_eq_of_realized {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {δ : Ordinal.{0}} {S : WTree.{0}} (hδ : S.label = δ + 1)
    (Tp : FocusStep) (Xi : Finset ℕ)
    (hrec : (↑Tp.label.Δi : Set ℕ) = deltaLabel fund Xi S) :
    Tp.label.commonMax = S.children.length - 1 := by
  have hΔ : (↑Tp.label.Δi : Set ℕ) = ↑(succDelta Xi S) :=
    hrec.trans (deltaLabel_of_label_succ hδ)
  have hEq : Tp.label.Δi = succDelta Xi S := Finset.coe_inj.mp hΔ
  have hmem : S.children.length - 1 ∈ Tp.label.Δi := by
    rw [hEq]; exact last_mem_succDelta
  have hle : ∀ x ∈ Tp.label.Δi, x ≤ S.children.length - 1 := by
    intro x hx
    rw [hEq, mem_succDelta_iff] at hx
    rcases hx with ⟨j, hji, -⟩ | hlast
    · have hj := j.isLt
      omega
    · rw [hlast]
  show Tp.label.Δi.max' Tp.label.hi = S.children.length - 1
  apply le_antisymm
  · exact Finset.max'_le _ _ _ (fun x hx => hle x hx)
  · exact Finset.le_max' _ _ hmem

/-- The bound after any realised successor step is the maximum of the
old bound and the stepped node's terminal index — the ratchet behind
the room obstruction: the step's common maximum is forced to `L - 1`
by `commonMax_eq_of_realized`, so `StrongPlay.extend` leaves the bound
there, whatever the step. In particular the bound after a successor
step at a node with `L` children is always `≥ L - 1`, so room at any
node designated afterwards needs its count to exceed `L` plus its own
table bound — the arithmetic that makes room at every reachable state
impossible for a fixed tree with two incomparable successor positions
(see the obstruction note in `PROGRESS.md`). -/
theorem step_bound_eq_of_realized {G : IterState} {p : List ℕ} {F : FocusData}
    {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ} {δ : Ordinal.{0}}
    (hδ : nq.label = δ + 1)
    (hrecI : (↑Tp.label.Δi : Set ℕ) = deltaLabel G.fund Xi nq) :
    (G.step p F Tp nq Xi Xj).strong.bound =
      max G.strong.bound (nq.children.length - 1) := by
  rw [step_bound_eq, commonMax_eq_of_realized hδ Tp Xi hrecI]

end BoundRatchet

section ScheduledChain

/-- The scheduled invariant at index `i` (design ruling (F), route
(i′)): the state lies on the scheduled chain — the bound is *below*
the ceiling at `i` (not equal to it: leaf steps ratchet the bound up
to their terminal values, so only an upper bound is maintainable),
and, while successor steps remain, the designated successor node (if
any) has exactly the scheduled child count at `i` and its table
datum has exactly the scheduled table-bound sum at `i`. Only the
designated position is constrained: the schedule fixes the order in
which positions are stepped (the lex-first designated position), so
room is only ever needed there — see `IterState.RoomAtDesignated`.
The tree itself is pinned: the state lies on the scheduled tree
(`schedTree B ss`). The pin is load-bearing for the schedule oracle
in `exists_chain_to_complete_of_sched`: the oracle must produce the
next scheduled step from *any* state satisfying the invariant, and
the child-count / leaf-value facts it needs hold for the scheduled
tree only — a state on another tree could satisfy the first three
components and still have no next scheduled step. Steps preserve the
tree (`step` / `leafStep` only touch `Xi` / `Xj` / `lab`), so the pin
travels along the chain for free.
The index `i` counts successor steps taken so far; leaf steps leave
it unchanged. -/
def IterState.SchedInv (B : ℕ) (ss : List ℕ) (i : ℕ) (G : IterState) : Prop :=
  i ≤ ss.length ∧
  G.strong.bound ≤ schedBound B ss i ∧
  (∀ (hi : i < ss.length) (p : List ℕ) (F : FocusData) (nq : WTree.{0}),
    p ∈ G.build.created → 0 < G.build.quota p →
    G.build.IsDesignated (p ++ [G.build.nextSlot p]) →
    G.tab (p ++ [G.build.nextSlot p]) = some F → F.Legal →
    G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some nq →
    nq.label ≠ 0 →
    nq.children.length = (roomCounts B ss)[i]'(roomCounts_lt_length hi) ∧
    ss[i]'hi = F.boundA + F.boundB) ∧
  G.region.tree = schedTree B ss

/-- The scheduled invariant discharges room at the designated
position: the bound is below the ceiling at `i`, the designated
node's count is the scheduled count at `i`, and its table-bound sum
is the scheduled sum at `i` — exactly the data
`roomCounts_room_focusData` needs. -/
theorem IterState.schedInv_roomAtDesignated {B : ℕ} {ss : List ℕ} {i : ℕ}
    {G : IterState} (hi : i < ss.length) (hsched : G.SchedInv B ss i) :
    G.RoomAtDesignated := by
  obtain ⟨-, hB, hdes, -⟩ := hsched
  intro p F hp hqpos hqdes htab hF nq hat hnq0
  obtain ⟨hL, hs⟩ := hdes hi p F nq hp hqpos hqdes htab hF hat hnq0
  rw [schedBound_eq_of_lt hi] at hB
  rw [hL]
  have h := roomCounts_room_focusData (B := B) hi F hs
  omega

/-- The scheduled-chain completion theorem (design ruling (F), route
(i′)): from a state on the scheduled chain, if every unfinished
scheduled state admits a next scheduled step — the schedule oracle,
whose discharge (schedule preservation along steps, from the tree
built to the schedule and the flat leaf values) is the remaining work
of brick 7 part 3 — then there is a finite chain of game steps ending
in a complete invariant state. Φ strictly decreases along the chain,
so the chain terminates; the oracle's steps are `AnyStep`s, so the
complete end state is a genuine completed play and
`complete_collapse` applies to it exactly as in the room-conditional
form. In particular no step outside the schedule is ever needed: the
Builder chooses the `X`-sets at each step (design ruling (D)) and the
designated position is forced at each state, so the only freedom is
the step's labels, which the schedule realises. -/
theorem IterState.exists_chain_to_complete_sched_aux
    {B : ℕ} {ss : List ℕ}
    (oracle : ∀ G₁ : IterState, G₁.Inv → G₁.play.Unfinished →
      ∀ i : ℕ, G₁.SchedInv B ss i →
        ∃ G₂ i₂, IterState.AnyStep G₁ G₂ ∧ G₂.Inv ∧ G₂.SchedInv B ss i₂)
    (M : Multiset Ordinal.{0}) :
    ∀ G : IterState, G.Inv → ∀ i : ℕ, G.SchedInv B ss i → G.play.phi = M →
      ∃ G', Relation.ReflTransGen IterState.AnyStep G G' ∧ G'.play.Complete ∧
        G'.Inv := by
  refine dm_wellFounded.induction
    (C := fun M => ∀ G : IterState, G.Inv → ∀ i : ℕ, G.SchedInv B ss i →
      G.play.phi = M →
      ∃ G', Relation.ReflTransGen IterState.AnyStep G G' ∧ G'.play.Complete ∧
        G'.Inv) M ?_
  intro M ih G hG i hsched hphi
  rcases Classical.em G.play.Complete with hcomp | hcomp
  · exact ⟨G, Relation.ReflTransGen.refl, hcomp, hG⟩
  · have hunf : G.play.Unfinished := by
      rw [PlayState.complete_iff_not_unfinished] at hcomp
      exact not_not.mp hcomp
    obtain ⟨G₂, i₂, hstep, hG₂, hsched₂⟩ := oracle G hG hunf i hsched
    have hdec : Multiset.IsDershowitzMannaLT G₂.play.phi M := by
      rw [← hphi]
      exact PlayState.ledgerStep_phi_decrease (IterState.anyStep_ledgerStep hG hstep).1
    obtain ⟨G', hchain, hcomp', hG'⟩ := ih G₂.play.phi hdec G₂ hG₂ i₂ hsched₂ rfl
    exact ⟨G', Relation.ReflTransGen.head hstep hchain, hcomp', hG'⟩

/-- Theorem `thm:completion`, scheduled-chain form, conditional on the
schedule oracle: from a state on the scheduled chain there is a finite
chain of game steps ending in a complete invariant state. -/
theorem IterState.exists_chain_to_complete_of_sched
    {B : ℕ} {ss : List ℕ}
    (oracle : ∀ G₁ : IterState, G₁.Inv → G₁.play.Unfinished →
      ∀ i : ℕ, G₁.SchedInv B ss i →
        ∃ G₂ i₂, IterState.AnyStep G₁ G₂ ∧ G₂.Inv ∧ G₂.SchedInv B ss i₂)
    (G : IterState) (hG : G.Inv) {i : ℕ} (hsched : G.SchedInv B ss i) :
    ∃ G', Relation.ReflTransGen IterState.AnyStep G G' ∧ G'.play.Complete ∧
      G'.Inv :=
  IterState.exists_chain_to_complete_sched_aux oracle G.play.phi G hG i hsched rfl

end ScheduledChain

section DesignatedRank

/-- A child slot that holds a node lies below the node's successor
count: the `atPath` computation only succeeds at in-range slots. -/
theorem WTree.lt_children_length_of_atPath_snoc {T : WTree.{0}} {p : List ℕ}
    {k : ℕ} {np nq : WTree.{0}} (hp : T.atPath p = some np)
    (hq : T.atPath (p ++ [k]) = some nq) : k < np.children.length := by
  induction p generalizing T with
  | nil =>
    rw [WTree.atPath_nil] at hp
    obtain rfl : T = np := Option.some.inj hp
    simp only [List.nil_append] at hq
    rw [WTree.atPath_cons, bind_eq_some] at hq
    obtain ⟨c, hc, -⟩ := hq
    have hne : T.children[k]? ≠ none := by rw [hc]; simp
    exact Nat.lt_of_not_ge (fun h => hne (List.getElem?_eq_none_iff.mpr h))
  | cons a p ih =>
    rw [List.cons_append] at hq
    rw [WTree.atPath_cons, bind_eq_some] at hp hq
    obtain ⟨c₁, hc₁, hcp⟩ := hp
    obtain ⟨c₂, hc₂, hcq⟩ := hq
    rw [hc₁] at hc₂
    obtain rfl : c₁ = c₂ := Option.some.inj hc₂
    exact ih hcp hcq

/-- The designated position is the lex-first uncreated tree position:
every tree position lex-smaller than the designated position is
already created. The proof is a strong induction on the measure
`r.sum + r.length`: the parent of an uncreated position is either
uncreated (a strict prefix, smaller measure) or created — and then
the position's slot either lies below its parent's next slot (already
created), equals it (the position is pending, contradicting the
designated position's lex-minimality), or lies above it (recurse on
the earlier sibling at the parent's next slot, same length but a
smaller last index). The tree linkage is what keeps the pending case
honest: the node's successor count is quota plus next slot, so the
slot equal to the next slot has positive quota behind it. -/
theorem BuildState.designated_lexMin_created {S : BuildState} {T : WTree.{0}}
    (hlink : ∀ p ∈ S.created, ∃ n, T.atPath p = some n ∧
      n.children.length = S.quota p + S.nextSlot p)
    (hpre : S.PrefixClosed)
    {q : List ℕ} (hq : S.IsDesignated q) :
    ∀ r : List ℕ, (∃ n, T.atPath r = some n) → PosLt r q →
      r ∈ S.created := by
  have key : ∀ m : ℕ, ∀ r : List ℕ, r.sum + r.length = m →
      (∃ n, T.atPath r = some n) → PosLt r q → r ∈ S.created := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro r hrmeas hat hrlt
      by_cases hr0 : r = []
      · subst hr0
        obtain ⟨p₀, hp₀, -, -⟩ := BuildState.mem_pending.mp hq.1
        exact hpre p₀ hp₀ [] List.nil_prefix
      · obtain ⟨p, k, rfl⟩ : ∃ p k, r = p ++ [k] :=
          ⟨r.dropLast, r.getLast hr0, (List.dropLast_append_getLast hr0).symm⟩
        obtain ⟨n, hatn⟩ := hat
        have hpre2 : (T.atPath p).isSome :=
          WTree.atPath_some_of_prefix (p := p) (q := p ++ [k]) ⟨[k], rfl⟩
            (Option.isSome_iff_exists.mpr ⟨n, hatn⟩)
        obtain ⟨np, hatp⟩ := Option.isSome_iff_exists.mp hpre2
        have hk : k < np.children.length :=
          WTree.lt_children_length_of_atPath_snoc hatp hatn
        have hsum : (p ++ [k]).sum = p.sum + k := by simp [List.sum_append]
        have hlen : (p ++ [k]).length = p.length + 1 := by simp
        by_cases hpc : p ∈ S.created
        · rcases lt_trichotomy (S.nextSlot p) k with hlt | heq | hgt
          · -- The earlier sibling is an uncreated tree position
            -- lex-smaller than `q`, so the induction hypothesis
            -- contradicts `nextSlot_not_mem`: this case is impossible.
            exfalso
            obtain ⟨nq, hatq⟩ := WTree.atPath_snoc_some_of_lt (k := S.nextSlot p)
              hatp (by omega)
            have hlt2 : PosLt (p ++ [S.nextSlot p]) (p ++ [k]) :=
              posLt_append_cons_of_lt hlt [] []
            have hltq : PosLt (p ++ [S.nextSlot p]) q :=
              posLt_trans hlt2 hrlt
            have hmeas : (p ++ [S.nextSlot p]).sum +
                (p ++ [S.nextSlot p]).length < m := by
              have hs2 : (p ++ [S.nextSlot p]).sum =
                  p.sum + S.nextSlot p := by simp [List.sum_append]
              have hl2 : (p ++ [S.nextSlot p]).length = p.length + 1 := by simp
              omega
            exact S.nextSlot_not_mem p
              (ih _ hmeas (p ++ [S.nextSlot p]) rfl ⟨nq, hatq⟩ hltq)
          · exfalso
            obtain ⟨np', hatp', hlen2⟩ := hlink p hpc
            have hnp : np = np' := Option.some.inj (hatp.symm.trans hatp')
            subst hnp
            have hqpos : 0 < S.quota p := by omega
            have hpend : p ++ [k] ∈ S.pending := by
              rw [BuildState.mem_pending]
              exact ⟨p, hpc, hqpos, by rw [heq]⟩
            rcases hq.2 _ hpend with h | h
            · subst h
              exact posLt_irrefl _ hrlt
            · exact posLt_irrefl _ (posLt_trans h hrlt)
          · exact S.nextSlot_mem_of_lt p hgt
        · -- The parent is an uncreated tree position lex-smaller
          -- than `q`, so the induction hypothesis contradicts the
          -- case hypothesis: this case is impossible.
          exfalso
          have hltp : PosLt p (p ++ [k]) :=
            posLt_of_strictPrefix ⟨[k], rfl⟩ (by
              intro hcon
              have h2 := congrArg List.length hcon
              simp only [List.length_append, List.length_singleton] at h2
              omega)
          have hltq : PosLt p q := posLt_trans hltp hrlt
          have hmeas : p.sum + p.length < m := by omega
          exact hpc (ih _ hmeas p rfl ⟨np, hatp⟩ hltq)
  exact fun r hat hrlt => key _ r rfl hat hrlt

/-- The frontier: a lex-minimal uncreated tree position is pending.
Its parent is created (a strict prefix, hence lex-smaller), its
earlier siblings are created (lex-smaller still), so its slot is
exactly its parent's next slot, and its parent has positive quota
(the tree gives the slot a child). -/
theorem BuildState.lexMin_uncreated_pending {S : BuildState} {T : WTree.{0}}
    (hlink : ∀ p ∈ S.created, ∃ n, T.atPath p = some n ∧
      n.children.length = S.quota p + S.nextSlot p)
    {p : List ℕ} {k : ℕ}
    (hat : ∃ n, T.atPath (p ++ [k]) = some n)
    (hu : p ++ [k] ∉ S.created)
    (hmin : ∀ r : List ℕ, (∃ n, T.atPath r = some n) →
      PosLt r (p ++ [k]) → r ∈ S.created) :
    p ++ [k] ∈ S.pending := by
  obtain ⟨n, hatn⟩ := hat
  have hpre2 : (T.atPath p).isSome :=
    WTree.atPath_some_of_prefix (p := p) (q := p ++ [k]) ⟨[k], rfl⟩
      (Option.isSome_iff_exists.mpr ⟨n, hatn⟩)
  obtain ⟨np, hatp⟩ := Option.isSome_iff_exists.mp hpre2
  have hltp : PosLt p (p ++ [k]) :=
    posLt_of_strictPrefix ⟨[k], rfl⟩ (by
      intro hcon
      have h2 := congrArg List.length hcon
      simp only [List.length_append, List.length_singleton] at h2
      omega)
  have hpcreated : p ∈ S.created := hmin p ⟨np, hatp⟩ hltp
  have hk : k < np.children.length :=
    WTree.lt_children_length_of_atPath_snoc hatp hatn
  obtain ⟨np', hatp', hlen⟩ := hlink p hpcreated
  have hnp : np = np' := Option.some.inj (hatp.symm.trans hatp')
  subst hnp
  have hns : S.nextSlot p = k := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      exact hu (S.nextSlot_mem_of_lt p hlt)
    · by_contra hlt
      push Not at hlt
      have hpos : ∃ nq, T.atPath (p ++ [S.nextSlot p]) = some nq :=
        WTree.atPath_snoc_some_of_lt hatp (by omega)
      have hlt2 : PosLt (p ++ [S.nextSlot p]) (p ++ [k]) :=
        posLt_append_cons_of_lt hlt [] []
      exact S.nextSlot_not_mem p (hmin _ hpos hlt2)
  have hq : 0 < S.quota p := by omega
  rw [BuildState.mem_pending]
  exact ⟨p, hpcreated, hq, by rw [hns]⟩

/-- Conversely, a lex-minimal uncreated tree position is designated:
it is pending by the frontier lemma, and it is lex-first among
pending positions — any other pending position is an uncreated tree
position, so it cannot precede it (its predecessors are all
created). -/
theorem BuildState.designated_of_lexMin_uncreated {S : BuildState}
    {T : WTree.{0}}
    (hlink : ∀ p ∈ S.created, ∃ n, T.atPath p = some n ∧
      n.children.length = S.quota p + S.nextSlot p)
    {p : List ℕ} {k : ℕ}
    (hat : ∃ n, T.atPath (p ++ [k]) = some n)
    (hu : p ++ [k] ∉ S.created)
    (hmin : ∀ r : List ℕ, (∃ n, T.atPath r = some n) →
      PosLt r (p ++ [k]) → r ∈ S.created) :
    S.IsDesignated (p ++ [k]) := by
  have hpend : p ++ [k] ∈ S.pending :=
    BuildState.lexMin_uncreated_pending hlink hat hu hmin
  refine ⟨hpend, fun r hr => ?_⟩
  rcases posLt_trichotomy (p ++ [k]) r with h | h | h
  · exact Or.inr h
  · exact Or.inl h
  · exfalso
    obtain ⟨p', hp', hq', rfl⟩ := BuildState.mem_pending.mp hr
    obtain ⟨np, hatp, hlen⟩ := hlink p' hp'
    have hlt : S.nextSlot p' < np.children.length := by omega
    obtain ⟨nr, hatr⟩ := WTree.atPath_snoc_some_of_lt hatp hlt
    exact S.nextSlot_not_mem p' (hmin _ ⟨nr, hatr⟩ h)

/-- Creation is lex-downward-closed among tree positions: a created
tree position's lex-smaller tree positions are created too. The
designated position is the lex-first uncreated tree position
(`BuildState.designated_lexMin_created` /
`BuildState.designated_of_lexMin_uncreated`), so each step creates
exactly the lex-first uncreated position and the closure is
preserved — this is the invariant that makes the schedule rank
well-defined: successor positions are created in lex order, so the
number of created successor positions is the rank of the next
designated successor position. -/
def IterState.LexClosed (G : IterState) : Prop :=
  ∀ r s : List ℕ, (∃ n, G.region.tree.atPath r = some n) →
    (∃ n, G.region.tree.atPath s = some n) → PosLt r s →
    s ∈ G.build.created → r ∈ G.build.created

/-- Creating the designated position preserves lex-closure, at the
build-state level (the tree is fixed): the new position is the
lex-first uncreated tree position, so every lex-smaller tree
position is already created. -/
theorem BuildState.lexClosed_create {S : BuildState} {T : WTree.{0}}
    (hlink : ∀ p ∈ S.created, ∃ n, T.atPath p = some n ∧
      n.children.length = S.quota p + S.nextSlot p)
    (hpre : S.PrefixClosed)
    (hclosed : ∀ r s : List ℕ, (∃ n, T.atPath r = some n) →
      (∃ n, T.atPath s = some n) → PosLt r s → s ∈ S.created →
      r ∈ S.created)
    {p : List ℕ} {qq : ℕ}
    (hdes : S.IsDesignated (p ++ [S.nextSlot p])) :
    ∀ r s : List ℕ, (∃ n, T.atPath r = some n) →
      (∃ n, T.atPath s = some n) → PosLt r s →
      s ∈ (S.create p (p ++ [S.nextSlot p]) qq).created →
      r ∈ (S.create p (p ++ [S.nextSlot p]) qq).created := by
  intro r s hr hs hlt hs2
  rw [BuildState.create_mem_created] at hs2 ⊢
  rcases hs2 with rfl | hs2
  · exact Or.inr (BuildState.designated_lexMin_created hlink hpre hdes r hr hlt)
  · exact Or.inr (hclosed r s hr hs hlt hs2)

/-- A focus step preserves lex-closure. -/
theorem IterState.lexClosed_step {G G₂ : IterState} (hlink : G.TreeLinked)
    (hpre : G.build.PrefixClosed) (hclosed : G.LexClosed)
    (hstep : IterState.Step G G₂) : G₂.LexClosed := by
  obtain ⟨p, F, Tp, nq, Xi, Xj, -, -, hdes, -, -, -, -, -, -, -, -, -, -, rfl⟩ :=
    hstep
  exact BuildState.lexClosed_create hlink hpre hclosed hdes

/-- A leaf step preserves lex-closure. -/
theorem IterState.lexClosed_leafStep {G G₂ : IterState} (hlink : G.TreeLinked)
    (hpre : G.build.PrefixClosed) (hclosed : G.LexClosed)
    (hstep : IterState.LeafStep G G₂) : G₂.LexClosed := by
  obtain ⟨p, n, nq, -, -, hdes, -, -, rfl⟩ := hstep
  exact BuildState.lexClosed_create hlink hpre hclosed hdes

/-- Either step preserves lex-closure. -/
theorem IterState.lexClosed_anyStep {G G₂ : IterState} (hlink : G.TreeLinked)
    (hpre : G.build.PrefixClosed) (hclosed : G.LexClosed)
    (hstep : IterState.AnyStep G G₂) : G₂.LexClosed := by
  rcases hstep with h | h
  · exact IterState.lexClosed_step hlink hpre hclosed h
  · exact IterState.lexClosed_leafStep hlink hpre hclosed h

/-- The initial state is lex-closed: only the root is created, and
nothing precedes the root in the building order. -/
theorem IterState.lexClosed_initial (T : WTree.{0})
    (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund) (hT : MemW fund 3 T) (tab : DataTable)
    (hdata : ∀ q n, T.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label) :
    (IterState.initial T fund hfund hT tab hdata).LexClosed := by
  intro r s hr hs hlt hsmem
  have hsmem' : s ∈ ({[]} : Finset (List ℕ)) := hsmem
  have hs0 : s = [] := Finset.mem_singleton.mp hsmem'
  subst hs0
  cases r with
  | nil => exact absurd hlt (posLt_irrefl [])
  | cons a t => cases hlt

end DesignatedRank

section SuccRank

/-- The number of nodes of a finite tree, for well-founded recursion
over subtrees (a child always has a strictly smaller count). -/
def WTree.nodeCount : WTree.{0} → ℕ
  | node _ _ cs => 1 + (cs.map WTree.nodeCount).sum

/-- A child subtree has a strictly smaller node count than its parent:
its count is one summand of the parent's child-count sum. -/
theorem WTree.nodeCount_lt_of_getElem {α : Ordinal.{0}} {d : Option ℕ}
    {cs : List WTree.{0}} {i : ℕ} (h : i < cs.length) :
    WTree.nodeCount (cs[i]'h) < WTree.nodeCount (WTree.node α d cs) := by
  simp only [WTree.nodeCount]
  have hmem : WTree.nodeCount (cs[i]'h) ∈ cs.map WTree.nodeCount :=
    List.mem_map_of_mem (List.getElem_mem h)
  have hle := List.single_le_sum (fun _ _ => Nat.zero_le _)
    (WTree.nodeCount (cs[i]'h)) hmem
  omega

/-- All positions (paths from the root) of a finite tree, as a finite
set: the root, plus every child position prefixed by its child index.
Well-founded recursion on the node count, since `cs[i]` is not a
structural subterm of the node. -/
def WTree.positions : WTree.{0} → Finset (List ℕ)
  | node _ _ cs =>
    insert [] ((Finset.range cs.length).biUnion fun i =>
      if h : i < cs.length then
        WTree.positions (cs[i]'h) |>.image (fun p => i :: p) else ∅)
termination_by T => T.nodeCount
decreasing_by
  simp only [WTree.nodeCount]
  have hmem : WTree.nodeCount (cs[i]'h) ∈ cs.map WTree.nodeCount :=
    List.mem_map_of_mem (List.getElem_mem h)
  have hle := List.single_le_sum (fun _ _ => Nat.zero_le _)
    (WTree.nodeCount (cs[i]'h)) hmem
  omega

/-- The positions of a tree are exactly the paths `atPath` reaches:
strong induction on the node count, one child at a time. -/
theorem WTree.mem_positions_aux : ∀ m : ℕ, ∀ T : WTree.{0},
    T.nodeCount = m → ∀ p : List ℕ,
      p ∈ T.positions ↔ ∃ n, T.atPath p = some n := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro T hT p
    cases T with
    | node α d cs =>
      have hlt : ∀ {i : ℕ} (hi : i < cs.length),
          WTree.nodeCount (cs[i]'hi) < m := fun hi =>
        hT ▸ WTree.nodeCount_lt_of_getElem hi
      simp only [WTree.positions]
      constructor
      · intro hp
        rw [Finset.mem_insert, Finset.mem_biUnion] at hp
        rcases hp with rfl | ⟨i, hi, hp⟩
        · exact ⟨_, WTree.atPath_nil _⟩
        · rw [Finset.mem_range] at hi
          rw [dif_pos hi] at hp
          rw [Finset.mem_image] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          obtain ⟨n, hn⟩ := (ih _ (hlt hi) _ rfl q).mp hq
          refine ⟨n, ?_⟩
          rw [WTree.atPath_cons, bind_eq_some]
          exact ⟨cs[i]'hi, List.getElem?_eq_getElem hi, hn⟩
      · rintro ⟨n, hn⟩
        cases p with
        | nil =>
          rw [Finset.mem_insert]
          exact Or.inl rfl
        | cons k q =>
          rw [WTree.atPath_cons, bind_eq_some] at hn
          obtain ⟨c, hc, hcq⟩ := hn
          simp only [WTree.children_node] at hc
          obtain ⟨hk, hck⟩ := List.getElem?_eq_some_iff.mp hc
          subst hck
          rw [Finset.mem_insert, Finset.mem_biUnion]
          refine Or.inr ⟨k, Finset.mem_range.mpr hk, ?_⟩
          rw [dif_pos hk, Finset.mem_image]
          exact ⟨q, (ih _ (hlt hk) _ rfl q).mpr ⟨n, hcq⟩, rfl⟩

/-- The positions of a tree are exactly the paths `atPath` reaches. -/
theorem WTree.mem_positions {T : WTree.{0}} {p : List ℕ} :
    p ∈ T.positions ↔ ∃ n, T.atPath p = some n :=
  WTree.mem_positions_aux T.nodeCount T rfl p

/-- The successor positions of a tree: positions whose node carries a
successor ordinal label. (Classical filter: successor-hood of an
ordinal label is not decidable in general.) -/
noncomputable def WTree.succPositions (T : WTree.{0}) : Finset (List ℕ) :=
  @Finset.filter _ (fun p => ∃ n, T.atPath p = some n ∧ ∃ β, n.label = β + 1)
    (Classical.decPred _) T.positions

/-- Membership in the successor positions, in `atPath` form. -/
theorem WTree.mem_succPositions {T : WTree.{0}} {p : List ℕ} :
    p ∈ T.succPositions ↔
      ∃ n, T.atPath p = some n ∧ ∃ β, n.label = β + 1 := by
  simp only [WTree.succPositions, Finset.mem_filter, WTree.mem_positions]
  constructor
  · rintro ⟨⟨n, hn⟩, n', hn', hs⟩
    exact ⟨n', hn', hs⟩
  · rintro ⟨n, hn, hs⟩
    exact ⟨⟨n, hn⟩, n, hn, hs⟩

/-- The rank of a position among the non-root successor positions, in
lex order: the number of non-root successor positions lex-smaller
than it. The root is excluded because its child count is fixed by
the top-level group count, outside the schedule. -/
noncomputable def WTree.succRank (T : WTree.{0}) (q : List ℕ) : ℕ :=
  (T.succPositions.filter (fun r => r ≠ [] ∧ PosLt r q)).card

/-- The number of created non-root successor positions — the schedule
index in force at a state: successor steps create exactly one, leaf
steps create none. -/
noncomputable def BuildState.createdSuccCount (S : BuildState) (T : WTree.{0}) : ℕ :=
  (T.succPositions.filter (fun r => r ≠ [] ∧ r ∈ S.created)).card

/-- The designated successor position's rank is the number of created
non-root successor positions: the created non-root successor
positions are exactly the non-root successor positions lex-smaller
than the designated one. Forward: every lex-smaller tree position is
created (`designated_lexMin_created`). Backward: a created position
cannot follow the designated one in lex order, else lex-closure
(`hclosed`) would create the designated position itself — and it
cannot equal it, since the designated position is pending, hence
uncreated. -/
theorem BuildState.designated_succRank {S : BuildState} {T : WTree.{0}}
    (hlink : ∀ p ∈ S.created, ∃ n, T.atPath p = some n ∧
      n.children.length = S.quota p + S.nextSlot p)
    (hpre : S.PrefixClosed)
    (hclosed : ∀ r s : List ℕ, (∃ n, T.atPath r = some n) →
      (∃ n, T.atPath s = some n) → PosLt r s → s ∈ S.created → r ∈ S.created)
    {q : List ℕ} (hq : S.IsDesignated q)
    {nq : WTree.{0}} (hatq : T.atPath q = some nq) (hsucc : ∃ β, nq.label = β + 1) :
    q ∈ T.succPositions ∧ q ∉ S.created ∧
      T.succRank q = S.createdSuccCount T := by
  have hqpos : q ∈ T.succPositions :=
    WTree.mem_succPositions.mpr ⟨nq, hatq, hsucc⟩
  have hqnot : q ∉ S.created := by
    obtain ⟨p, hp, -, rfl⟩ := BuildState.mem_pending.mp hq.1
    exact S.nextSlot_not_mem p
  refine ⟨hqpos, hqnot, ?_⟩
  have hfilter : T.succPositions.filter (fun r => r ≠ [] ∧ PosLt r q) =
      T.succPositions.filter (fun r => r ≠ [] ∧ r ∈ S.created) := by
    ext r
    simp only [Finset.mem_filter, WTree.mem_succPositions]
    constructor
    · rintro ⟨⟨n, hrn, hs⟩, hne, hlt⟩
      exact ⟨⟨n, hrn, hs⟩, hne,
        BuildState.designated_lexMin_created hlink hpre hq r ⟨n, hrn⟩ hlt⟩
    · rintro ⟨⟨n, hrn, hs⟩, hne, hmem⟩
      refine ⟨⟨n, hrn, hs⟩, hne, ?_⟩
      rcases posLt_trichotomy r q with h | h | h
      · exact h
      · exfalso
        rw [h] at hmem
        exact hqnot hmem
      · exfalso
        exact hqnot (hclosed q r ⟨nq, hatq⟩ ⟨n, hrn⟩ h hmem)
  rw [WTree.succRank, BuildState.createdSuccCount, hfilter]

/-- The designated successor position's rank, at the iteration-state
level: the tree linkage, prefix-closure and lex-closure come from the
invariant state. -/
theorem IterState.designated_succRank {G : IterState} (hG : G.Inv)
    (hclosed : G.LexClosed) {q : List ℕ}
    (hdes : G.build.IsDesignated q) {nq : WTree.{0}}
    (hatq : G.region.tree.atPath q = some nq) (hsucc : ∃ β, nq.label = β + 1) :
    q ∈ G.region.tree.succPositions ∧ q ∉ G.build.created ∧
      G.region.tree.succRank q = G.build.createdSuccCount G.region.tree := by
  obtain ⟨-, -, -, -, -, hlink, hpre, -, -⟩ := hG
  exact BuildState.designated_succRank hlink hpre hclosed hdes hatq hsucc

/-- Creating a non-root successor position raises the created
successor count by exactly one: the new position joins the filtered
created set and nothing else changes. -/
theorem BuildState.createdSuccCount_create {S : BuildState} {T : WTree.{0}}
    {p q : List ℕ} {qq : ℕ}
    (hqmem : q ∈ T.succPositions) (hqne : q ≠ []) (hqnot : q ∉ S.created) :
    (S.create p q qq).createdSuccCount T = S.createdSuccCount T + 1 := by
  simp only [BuildState.createdSuccCount]
  have hnot : q ∉ T.succPositions.filter (fun r => r ≠ [] ∧ r ∈ S.created) := by
    simp only [Finset.mem_filter]
    exact fun ⟨_, _, hmem⟩ => hqnot hmem
  have hset : T.succPositions.filter (fun r => r ≠ [] ∧ r ∈ (S.create p q qq).created) =
      insert q (T.succPositions.filter (fun r => r ≠ [] ∧ r ∈ S.created)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert, BuildState.create_mem_created]
    constructor
    · rintro ⟨hr, hne, (rfl | hmem)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hr, hne, hmem⟩
    · rintro (rfl | ⟨hr, hne, hmem⟩)
      · exact ⟨hqmem, hqne, Or.inl rfl⟩
      · exact ⟨hr, hne, Or.inr hmem⟩
  rw [hset, Finset.card_insert_of_notMem hnot]

/-- Creating a non-successor position (a leaf step) leaves the created
successor count unchanged: the new position fails the successor
filter, so the filtered created set is the same. -/
theorem BuildState.createdSuccCount_create_of_notSucc {S : BuildState}
    {T : WTree.{0}} {p q : List ℕ} {qq : ℕ}
    (hqnot : q ∉ T.succPositions) :
    (S.create p q qq).createdSuccCount T = S.createdSuccCount T := by
  simp only [BuildState.createdSuccCount]
  congr 1
  ext r
  simp only [Finset.mem_filter, BuildState.create_mem_created]
  constructor
  · rintro ⟨hr, hne, (rfl | hmem)⟩
    · exact absurd hr hqnot
    · exact ⟨hr, hne, hmem⟩
  · rintro ⟨hr, hne, hmem⟩
    exact ⟨hr, hne, Or.inr hmem⟩

/-- In a genuine `W`-tree every node label is at most the root label:
labels strictly drop from parent to child. -/
theorem WTree.label_le_root_of_memW
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {γ : Ordinal.{0}} {T : WTree.{0}} (hT : MemW fund γ T)
    {q : List ℕ} {nq : WTree.{0}} (hat : T.atPath q = some nq) :
    nq.label ≤ T.label := by
  induction q generalizing T γ with
  | nil =>
    rw [WTree.atPath_nil] at hat
    obtain rfl : T = nq := Option.some.inj hat
    exact le_refl _
  | cons k q ih =>
    rw [WTree.atPath_cons, bind_eq_some] at hat
    obtain ⟨c, hc, hcq⟩ := hat
    have hcmem : c ∈ T.children := List.mem_of_getElem? hc
    have hlt : c.label < T.label := label_lt_of_mem_children hfund hT hcmem
    have hle : nq.label ≤ c.label := ih (memW_child hT hcmem) hcq
    exact le_trans hle (le_of_lt hlt)

/-- In a `W_3` tree a nonzero label is a successor ordinal (`1`, `2`
or `3`): the label is at most the root label `3`, hence a natural
number, and a nonzero natural is a successor. This is what lets the
schedule oracle treat every non-leaf designated node as a successor
step. -/
theorem WTree.label_ne_zero_isSucc_of_memW_three
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : WTree.{0}} (hT : MemW fund 3 T) {q : List ℕ} {nq : WTree.{0}}
    (hat : T.atPath q = some nq) (h0 : nq.label ≠ 0) :
    ∃ β, nq.label = β + 1 := by
  have hle : nq.label ≤ 3 := by
    have h := WTree.label_le_root_of_memW hfund hT hat
    rwa [isWTree_root_label hT.1] at h
  have hlt : nq.label < Ordinal.omega0 :=
    lt_of_le_of_lt hle (Ordinal.lt_omega0.mpr ⟨3, by norm_cast⟩)
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hlt
  have hn3 : n ≤ 3 := by
    have hle' : (n : Ordinal.{0}) ≤ 3 := hn ▸ hle
    exact_mod_cast hle'
  have hn0 : n ≠ 0 := by
    intro h0n
    apply h0
    rw [hn, h0n]
    simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨(m : Ordinal.{0}), by rw [hn]; norm_cast⟩

end SuccRank

section SchedTreePositions

/-- Zero is never a successor ordinal plus one. -/
theorem ordinal_zero_ne_add_one {β : Ordinal.{0}} :
    (0 : Ordinal.{0}) ≠ β + 1 := by
  intro h
  have hpos : (0 : Ordinal.{0}) < β + 1 := lt_of_le_of_lt zero_le (lt_add_one β)
  rw [h] at hpos
  exact lt_irrefl _ hpos

/-- The root's child in the scheduled tree is the level-two node of the
single group. -/
theorem schedTree_atPath_zero (B : ℕ) (ss : List ℕ) :
    (schedTree B ss).atPath [0] =
      some (levelTwo (schedLeafLists (roomCounts B ss))) := by
  show (levelThree [schedLeafLists (roomCounts B ss)]).atPath [0] = _
  exact atPath_levelThree_of_getElem? (by simp)

/-- The level-one node at `[0, j]` is the `j`-th scheduled list. -/
theorem schedTree_atPath_pair (B : ℕ) (ss : List ℕ) {j : ℕ}
    (hj : j < (schedLeafLists (roomCounts B ss)).length) :
    (schedTree B ss).atPath [0, j] =
      some (levelOne ((schedLeafLists (roomCounts B ss))[j]'hj)) := by
  show (levelThree [schedLeafLists (roomCounts B ss)]).atPath [0, j] = _
  exact atPath_levelThree_pair_of_getElem?
    (g := schedLeafLists (roomCounts B ss))
    (by simp) (List.getElem?_eq_getElem hj)

/-- The leaf at `[0, j, k]` carries the `k`-th terminal value of the
`j`-th scheduled list. -/
theorem schedTree_atPath_triple (B : ℕ) (ss : List ℕ) {j k : ℕ}
    (hj : j < (schedLeafLists (roomCounts B ss)).length)
    (hk : k < ((schedLeafLists (roomCounts B ss))[j]'hj).length) :
    (schedTree B ss).atPath [0, j, k] =
      some (WTree.node 0
        (some (((schedLeafLists (roomCounts B ss))[j]'hj)[k]'hk)) []) := by
  show (levelThree [schedLeafLists (roomCounts B ss)]).atPath [0, j, k] = _
  exact atPath_levelThree_triple_of_getElem?
    (g := schedLeafLists (roomCounts B ss))
    (h' := (schedLeafLists (roomCounts B ss))[j]'hj)
    (by simp) (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hk)

/-- No position of length four or more exists in the scheduled tree:
past the leaves there are no children. -/
theorem schedTree_atPath_none_of_long {B : ℕ} {ss : List ℕ} {r : List ℕ}
    (h : 4 ≤ r.length) : (schedTree B ss).atPath r = none := by
  obtain ⟨a, b, c, d, rest, rfl⟩ : ∃ a b c d rest, r = a :: b :: c :: d :: rest := by
    cases r with
    | nil => simp at h
    | cons a r1 =>
      cases r1 with
      | nil => simp at h
      | cons b r2 =>
        cases r2 with
        | nil => simp at h
        | cons c r3 =>
          cases r3 with
          | nil => simp at h
          | cons d rest => exact ⟨a, b, c, d, rest, rfl⟩
  show (levelThree [schedLeafLists (roomCounts B ss)]).atPath
      (a :: b :: c :: d :: rest) = none
  rw [WTree.atPath_cons, children_levelThree]
  cases a with
  | succ a' => rfl
  | zero =>
    show (levelTwo (schedLeafLists (roomCounts B ss))).atPath
        (b :: c :: d :: rest) = none
    rw [WTree.atPath_cons, children_levelTwo, List.getElem?_map]
    cases hb : (schedLeafLists (roomCounts B ss))[b]? with
    | none => simp
    | some h' =>
      show (levelOne h').atPath (c :: d :: rest) = none
      rw [WTree.atPath_cons, children_levelOne, List.getElem?_map]
      cases hc : h'[c]? with
      | none => simp
      | some m =>
        show (WTree.node 0 (some m) []).atPath (d :: rest) = none
        rw [WTree.atPath_cons]
        rfl

/-- The successor positions of the scheduled tree are exactly the root,
the level-two node, and the level-one nodes. -/
theorem schedTree_succPositions (B : ℕ) (ss : List ℕ) :
    (schedTree B ss).succPositions =
      insert [] (insert [0] ((Finset.range
        (schedLeafLists (roomCounts B ss)).length).image (fun j => [0, j]))) := by
  ext r
  rw [WTree.mem_succPositions]
  constructor
  · rintro ⟨n, hat, β, hlabel⟩
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    cases r with
    | nil => exact Or.inl rfl
    | cons a r' =>
      cases r' with
      | nil =>
        have h1 : (levelThree [schedLeafLists (roomCounts B ss)]).atPath [a] =
            some n := hat
        rw [atPath_levelThree] at h1
        cases a with
        | zero => exact Or.inr (Or.inl rfl)
        | succ a' => simp at h1
      | cons b r'' =>
        cases r'' with
        | nil =>
          have h1 : (levelThree [schedLeafLists (roomCounts B ss)]).atPath
              [a, b] = some n := hat
          rw [atPath_levelThree_pair] at h1
          cases a with
          | succ a' => simp at h1
          | zero =>
            simp only [List.getElem?_cons_zero, Option.bind_some] at h1
            cases hb : (schedLeafLists (roomCounts B ss))[b]? with
            | none => simp [hb] at h1
            | some h' =>
              have hbnd : b < (schedLeafLists (roomCounts B ss)).length := by
                by_contra hcon
                have hle : (schedLeafLists (roomCounts B ss)).length ≤ b :=
                  Nat.le_of_not_lt hcon
                rw [List.getElem?_eq_none_iff.mpr hle] at hb
                simp at hb
              exact Or.inr (Or.inr ⟨b, hbnd, rfl⟩)
        | cons c r''' =>
          cases r''' with
          | nil =>
            have h1 : (levelThree [schedLeafLists (roomCounts B ss)]).atPath
                [a, b, c] = some n := hat
            rw [atPath_levelThree_triple] at h1
            cases a with
            | succ a' => simp at h1
            | zero =>
              simp only [List.getElem?_cons_zero, Option.bind_some] at h1
              obtain ⟨h', -, hh2⟩ := Option.bind_eq_some_iff.mp h1
              obtain ⟨m, -, hm2⟩ := Option.map_eq_some_iff.mp hh2
              rw [← hm2] at hlabel
              change (0 : Ordinal.{0}) = β + 1 at hlabel
              exact absurd hlabel ordinal_zero_ne_add_one
          | cons d rest =>
            have hlong : (schedTree B ss).atPath (a :: b :: c :: d :: rest) =
                none :=
              schedTree_atPath_none_of_long (by
                simp only [List.length_cons]; omega)
            rw [hlong] at hat
            exact (Option.some_ne_none _ hat.symm).elim
  · intro hr
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hr
    rcases hr with rfl | rfl | ⟨j', hj'N, rfl⟩
    · exact ⟨schedTree B ss, WTree.atPath_nil _, 2, by
        show (levelThree [schedLeafLists (roomCounts B ss)]).label =
          (2 : Ordinal.{0}) + 1
        rw [label_levelThree]
        norm_cast⟩
    · exact ⟨levelTwo (schedLeafLists (roomCounts B ss)),
        schedTree_atPath_zero B ss, 1, by
        rw [label_levelTwo]
        norm_cast⟩
    · exact ⟨levelOne ((schedLeafLists (roomCounts B ss))[j']'hj'N),
        schedTree_atPath_pair B ss hj'N, 0, by
        rw [label_levelOne]
        simp⟩

/-- The level-two node is lex-smaller than every level-one node. -/
theorem posLt_zero_pair {j : ℕ} : PosLt [0] [0, j] :=
  List.Lex.cons List.Lex.nil

/-- Lex order between level-one nodes is the order of their indices. -/
theorem posLt_pair_pair {j' j : ℕ} : PosLt [0, j'] [0, j] ↔ j' < j := by
  constructor
  · intro h
    cases h with
    | rel hlt => omega
    | cons h' =>
      cases h' with
      | rel hlt => exact hlt
      | cons h'' => cases h''
  · intro hlt
    exact List.Lex.cons (List.Lex.rel hlt)

/-- The level-two node has rank zero: nothing non-root is lex-smaller
than it. -/
theorem schedTree_succRank_zero (B : ℕ) (ss : List ℕ) :
    (schedTree B ss).succRank [0] = 0 := by
  show ((schedTree B ss).succPositions.filter
      (fun r => r ≠ [] ∧ PosLt r [0])).card = 0
  rw [schedTree_succPositions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r hr hp
  obtain ⟨hrne, hlt⟩ := hp
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hr
  rcases hr with rfl | rfl | ⟨j', -, rfl⟩
  · exact hrne rfl
  · exact posLt_irrefl _ hlt
  · cases hlt with
    | rel hlt => omega
    | cons h' => cases h'

/-- The level-one node at `[0, j]` has rank `1 + j`: the non-root
successor positions lex-smaller than it are `[0]` and the earlier
level-one nodes. -/
theorem schedTree_succRank_pair (B : ℕ) (ss : List ℕ) {j : ℕ}
    (hj : j < (schedLeafLists (roomCounts B ss)).length) :
    (schedTree B ss).succRank [0, j] = 1 + j := by
  have hfilter : ((schedTree B ss).succPositions.filter
      (fun r => r ≠ [] ∧ PosLt r [0, j])) =
      insert [0] ((Finset.range j).image (fun j' => [0, j'])) := by
    rw [schedTree_succPositions]
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨hmem, hrne, hlt⟩
      rcases hmem with h0 | h0 | ⟨j', -, h0⟩
      · subst h0; exact absurd rfl hrne
      · subst h0; exact Or.inl rfl
      · subst h0; exact Or.inr ⟨j', posLt_pair_pair.mp hlt, rfl⟩
    · rintro (rfl | ⟨j', hj'j, rfl⟩)
      · exact ⟨Or.inr (Or.inl rfl), by simp, posLt_zero_pair⟩
      · exact ⟨Or.inr (Or.inr ⟨j', by omega, rfl⟩), by simp,
          posLt_pair_pair.mpr hj'j⟩
  have hnotmem : [0] ∉ (Finset.range j).image (fun j' => [0, j']) := by
    intro hmem
    obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp hmem
    simp at hj'
  have hinj : Function.Injective (fun j' => [0, j']) := by
    intro a b hab
    simpa using hab
  show ((schedTree B ss).succPositions.filter
      (fun r => r ≠ [] ∧ PosLt r [0, j])).card = 1 + j
  rw [hfilter, Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ hinj, Finset.card_range]
  omega

/-- The `j`-th leaf list of the bounded recursion has length the `j`-th
count. -/
theorem schedLeafListsGo_getElem?_length (off : ℕ) (n : ℕ) (Ms : List ℕ)
    (j : ℕ) (hj : j < n) (hj' : j < Ms.length) :
    ((schedLeafListsGo off n Ms)[j]?).map List.length = some (Ms[j]'hj') := by
  induction Ms generalizing off n j with
  | nil => simp at hj'
  | cons L Ls ih =>
    cases n with
    | zero => omega
    | succ n' =>
      cases j with
      | zero =>
        show (((List.range L).map (· + off) ::
            schedLeafListsGo (off + L) n' Ls)[0]?).map List.length = some L
        simp
      | succ j' =>
        have hj1 : j' < n' := by omega
        have hj2 : j' < Ls.length := by
          simp only [List.length_cons] at hj'; omega
        have hgo : schedLeafListsGo off (n' + 1) (L :: Ls) =
            (List.range L).map (· + off) :: schedLeafListsGo (off + L) n' Ls := rfl
        rw [hgo, List.getElem?_cons_succ]
        exact ih (off + L) n' j' hj1 hj2

/-- The `j`-th level-one list has length the `j`-th count of the tail. -/
theorem schedLeafLists_getElem?_length (L₀ : ℕ) (Ls : List ℕ)
    (j : ℕ) (hj : j < L₀) (hj' : j < Ls.length) :
    ((schedLeafLists (L₀ :: Ls))[j]?).map List.length = some (Ls[j]'hj') :=
  schedLeafListsGo_getElem?_length 0 L₀ Ls j hj hj'

/-- Under exact coverage, the level-two node has exactly the first
scheduled child count. -/
theorem schedTree_children_length_zero {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2)
    {nq : WTree.{0}} (hat : (schedTree B (s₀ :: ss')).atPath [0] = some nq) :
    nq.children.length = (roomCounts B (s₀ :: ss'))[0]'(by
      rw [roomCounts_length]; exact Nat.zero_lt_succ _) := by
  rw [schedTree_atPath_zero] at hat
  have hnq : levelTwo (schedLeafLists (roomCounts B (s₀ :: ss'))) = nq :=
    Option.some.inj hat
  rw [← hnq, children_length_levelTwo]
  have hle : B + s₀ + 2 ≤ (roomCounts (B + (B + s₀ + 2)) ss').length := by
    rw [roomCounts_length]; omega
  show (schedLeafLists ((B + s₀ + 2) ::
      roomCounts (B + (B + s₀ + 2)) ss')).length =
    (roomCounts B (s₀ :: ss'))[0]'_
  rw [schedLeafLists_length _ _ hle]
  rfl

/-- Under exact coverage, the level-one node at `[0, j]` has exactly the
scheduled child count at rank `1 + j`. -/
theorem schedTree_children_length_pair {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2) {j : ℕ}
    (hj : j < (schedLeafLists (roomCounts B (s₀ :: ss'))).length)
    (hi : 1 + j < (roomCounts B (s₀ :: ss')).length)
    {nq : WTree.{0}} (hat : (schedTree B (s₀ :: ss')).atPath [0, j] = some nq) :
    nq.children.length = (roomCounts B (s₀ :: ss'))[1 + j]'hi := by
  rw [schedTree_atPath_pair B (s₀ :: ss') hj] at hat
  have hnq : levelOne ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj) = nq :=
    Option.some.inj hat
  rw [← hnq, children_length_levelOne]
  have hle : B + s₀ + 2 ≤ (roomCounts (B + (B + s₀ + 2)) ss').length := by
    rw [roomCounts_length]; omega
  have hGslen : (schedLeafLists (roomCounts B (s₀ :: ss'))).length =
      B + s₀ + 2 := by
    show (schedLeafLists ((B + s₀ + 2) ::
        roomCounts (B + (B + s₀ + 2)) ss')).length = B + s₀ + 2
    exact schedLeafLists_length _ _ hle
  have hj1 : j < B + s₀ + 2 := by rw [← hGslen]; exact hj
  have hj2 : j < (roomCounts (B + (B + s₀ + 2)) ss').length := by
    rw [roomCounts_length]; omega
  have hlen2 : ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]?).map
      List.length = some ((roomCounts (B + (B + s₀ + 2)) ss')[j]'hj2) :=
    schedLeafLists_getElem?_length (B + s₀ + 2)
      (roomCounts (B + (B + s₀ + 2)) ss') j hj1 hj2
  rw [List.getElem?_eq_getElem hj] at hlen2
  have hLj : ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj).length =
      (roomCounts (B + (B + s₀ + 2)) ss')[j]'hj2 :=
    Option.some.inj hlen2
  have hcons : (roomCounts B (s₀ :: ss'))[1 + j]? =
      (roomCounts (B + (B + s₀ + 2)) ss')[j]? := by
    have h1j : (1 : ℕ) + j = j + 1 := by omega
    rw [h1j]
    have hrc : roomCounts B (s₀ :: ss') =
        (B + s₀ + 2) :: roomCounts (B + (B + s₀ + 2)) ss' := rfl
    rw [hrc, List.getElem?_cons_succ]
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj2] at hcons
  exact hLj.trans (Option.some.inj hcons).symm

end SchedTreePositions

section SchedLeafValues

/-- Taking one more element grows the taken sum by that element. -/
theorem list_take_succ_sum (Ms : List ℕ) (j : ℕ) (hj : j < Ms.length) :
    (Ms.take (j + 1)).sum = (Ms.take j).sum + Ms[j]'hj := by
  induction Ms generalizing j with
  | nil => simp at hj
  | cons L Ls ih =>
    cases j with
    | zero =>
      show L = 0 + L
      omega
    | succ j' =>
      have hj' : j' < Ls.length := by
        simp only [List.length_cons] at hj; omega
      have htake1 : ((L :: Ls).take (j' + 1 + 1)).sum =
          L + (Ls.take (j' + 1)).sum := rfl
      have htake2 : ((L :: Ls).take (j' + 1)).sum = L + (Ls.take j').sum := rfl
      have hget : (L :: Ls)[j' + 1]'hj = Ls[j']'hj' := rfl
      rw [htake1, htake2, hget, ih j' hj']
      omega

/-- The running sum before step `i` is the starting bound plus the
sum of the first `i` counts. -/
theorem roomSums_eq_sum (B : ℕ) (ss : List ℕ) (i : ℕ) (hi : i < ss.length) :
    (roomSums B ss)[i]'(roomSums_lt_length hi) =
      B + ((roomCounts B ss).take i).sum := by
  induction ss generalizing B i with
  | nil => simp at hi
  | cons s ss ih =>
    cases i with
    | zero =>
      rw [roomSums_cons_zero]
      simp
    | succ j =>
      have hj : j < ss.length := by
        simp only [List.length_cons] at hi; omega
      rw [roomSums_cons_succ B s ss j hj]
      have htake : ((roomCounts B (s :: ss)).take (j + 1)).sum =
          (B + s + 2) + ((roomCounts (B + (B + s + 2)) ss).take j).sum := rfl
      rw [htake, ih (B + (B + s + 2)) j hj]
      omega

/-- The `j`-th list of the bounded leaf-list recursion is the `j`-th
count's worth of fresh terminal values, as one consecutive block of
the increasing sequence starting at the offset accumulated from the
earlier counts. -/
theorem schedLeafListsGo_getElem? (off : ℕ) (n : ℕ) (Ms : List ℕ)
    (j : ℕ) (hj : j < n) (hj' : j < Ms.length) :
    (schedLeafListsGo off n Ms)[j]? =
      some ((List.range (Ms[j]'hj')).map (· + (off + (Ms.take j).sum))) := by
  induction Ms generalizing off n j with
  | nil => simp at hj'
  | cons L Ls ih =>
    cases n with
    | zero => omega
    | succ n' =>
      cases j with
      | zero =>
        have hgo : schedLeafListsGo off (n' + 1) (L :: Ls) =
            (List.range L).map (· + off) :: schedLeafListsGo (off + L) n' Ls := rfl
        rw [hgo]
        simp
      | succ j' =>
        have hj1 : j' < n' := by omega
        have hj2 : j' < Ls.length := by
          simp only [List.length_cons] at hj'; omega
        have hgo : schedLeafListsGo off (n' + 1) (L :: Ls) =
            (List.range L).map (· + off) :: schedLeafListsGo (off + L) n' Ls := rfl
        have hmap : (List.range (Ls[j']'hj2)).map (· + ((off + L) + (Ls.take j').sum)) =
            (List.range ((L :: Ls)[j' + 1]'hj')).map
              (· + (off + ((L :: Ls).take (j' + 1)).sum)) := by
          have hget : (L :: Ls)[j' + 1]'hj' = Ls[j']'hj2 := rfl
          have htake : ((L :: Ls).take (j' + 1)).sum = L + (Ls.take j').sum := rfl
          have hoff : (off + L) + (Ls.take j').sum =
              off + (L + (Ls.take j').sum) := by omega
          rw [hget, htake, hoff]
        rw [hgo, List.getElem?_cons_succ, ih (off + L) n' j' hj1 hj2, hmap]

/-- The `j`-th level-one list of the scheduled tree is the `j`-th
count's worth of fresh terminal values, offset by the sum of the
earlier counts. -/
theorem schedLeafLists_getElem? (L₀ : ℕ) (Ls : List ℕ) (j : ℕ)
    (hj : j < L₀) (hj' : j < Ls.length) :
    (schedLeafLists (L₀ :: Ls))[j]? =
      some ((List.range (Ls[j]'hj')).map (· + (Ls.take j).sum)) := by
  have h := schedLeafListsGo_getElem? 0 L₀ Ls j hj hj'
  show (schedLeafListsGo 0 L₀ Ls)[j]? = _
  simpa using h

/-- Under exact coverage, the scheduled tree has exactly the first
count's worth of level-one nodes. -/
theorem schedTree_leafLists_length {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2) :
    (schedLeafLists (roomCounts B (s₀ :: ss'))).length = B + s₀ + 2 := by
  have hle : B + s₀ + 2 ≤ (roomCounts (B + (B + s₀ + 2)) ss').length := by
    rw [roomCounts_length]; omega
  have hrc : roomCounts B (s₀ :: ss') =
      (B + s₀ + 2) :: roomCounts (B + (B + s₀ + 2)) ss' := rfl
  rw [hrc]
  exact schedLeafLists_length _ _ hle

/-- Under exact coverage, the `j`-th leaf list of the scheduled tree
is a genuine tail count: the level-one node index `j` is below the
`j`-th tail count's index. -/
theorem schedTree_leafIndex_lt_length {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2)
    {j : ℕ} (hj : j < (schedLeafLists (roomCounts B (s₀ :: ss'))).length) :
    j < (roomCounts (B + (B + s₀ + 2)) ss').length := by
  have hle : B + s₀ + 2 ≤ (roomCounts (B + (B + s₀ + 2)) ss').length := by
    rw [roomCounts_length]; omega
  have hGslen := schedTree_leafLists_length hlen
  omega

/-- Under exact coverage, the `j`-th leaf list of the scheduled tree
is the `j`-th tail count's worth of fresh values, offset by the sum
of the earlier tail counts. -/
theorem schedLeafLists_getElem_of_schedTree {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2)
    {j : ℕ} (hj : j < (schedLeafLists (roomCounts B (s₀ :: ss'))).length) :
    (schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj =
      (List.range ((roomCounts (B + (B + s₀ + 2)) ss')[j]'
        (schedTree_leafIndex_lt_length hlen hj))).map
        (· + ((roomCounts (B + (B + s₀ + 2)) ss').take j).sum) := by
  have hjLs := schedTree_leafIndex_lt_length hlen hj
  have hGslen := schedTree_leafLists_length hlen
  have hj0 : j < B + s₀ + 2 := by rw [← hGslen]; exact hj
  have hget? : (schedLeafLists (roomCounts B (s₀ :: ss')))[j]? =
      some ((List.range ((roomCounts (B + (B + s₀ + 2)) ss')[j]'hjLs)).map
        (· + ((roomCounts (B + (B + s₀ + 2)) ss').take j).sum)) := by
    have hrc : roomCounts B (s₀ :: ss') =
        (B + s₀ + 2) :: roomCounts (B + (B + s₀ + 2)) ss' := rfl
    rw [hrc]
    exact schedLeafLists_getElem? _ _ j hj0 hjLs
  rw [List.getElem?_eq_getElem hj] at hget?
  exact Option.some.inj hget?

/-- The leaf value at `[0, j, k]` is `k` past the offset accumulated
from the earlier leaf lists. -/
theorem schedTree_leafValue_eq {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2)
    {j k : ℕ} (hj : j < (schedLeafLists (roomCounts B (s₀ :: ss'))).length)
    (hk : k < ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj).length) :
    ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj)[k]'hk =
      k + ((roomCounts (B + (B + s₀ + 2)) ss').take j).sum := by
  have hlist := schedLeafLists_getElem_of_schedTree hlen hj
  rw [List.getElem_of_eq hlist hk, List.getElem_map, List.getElem_range]

/-- The leaf index `k` is below the `j`-th tail count — the leaf is
inside the `j`-th block. -/
theorem schedTree_leafIndex_lt {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2)
    {j k : ℕ} (hj : j < (schedLeafLists (roomCounts B (s₀ :: ss'))).length)
    (hk : k < ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj).length) :
    k < (roomCounts (B + (B + s₀ + 2)) ss')[j]'
      (schedTree_leafIndex_lt_length hlen hj) := by
  have hlist := schedLeafLists_getElem_of_schedTree hlen hj
  have hlen2 : ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj).length =
      (roomCounts (B + (B + s₀ + 2)) ss')[j]'
        (schedTree_leafIndex_lt_length hlen hj) := by
    rw [hlist, List.length_map, List.length_range]
  rw [hlen2] at hk
  exact hk

/-- (T2) Leaf-terminal-value bound, running-sum form: the leaf at
`[0, j, k]` of the scheduled tree carries a terminal value below the
running sum at index `j + 2` — the ceiling in force while its leaves
are being created (the level-one node `[0, j]` has rank `1 + j`, so
after it is created the schedule index is `j + 2`). The value is the
`k`-th element of the `j`-th leaf list, i.e. `k` past the offset
`(Ls.take j).sum`, with `k < Ls[j]`; the running sum at `j + 2`
already contains the whole block `(Ls.take j).sum + Ls[j]` plus the
first count and the starting bound. -/
theorem schedTree_leafValue_lt {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2)
    {j k : ℕ} (hj : j < (schedLeafLists (roomCounts B (s₀ :: ss'))).length)
    (hk : k < ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj).length)
    (hj2 : j + 2 < (s₀ :: ss').length) :
    ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj)[k]'hk <
      (roomSums B (s₀ :: ss'))[j + 2]'(roomSums_lt_length hj2) := by
  have hval := schedTree_leafValue_eq hlen hj hk
  have hkLs := schedTree_leafIndex_lt hlen hj hk
  have hS : (roomSums B (s₀ :: ss'))[j + 2]'(roomSums_lt_length hj2) =
      B + ((roomCounts B (s₀ :: ss')).take (j + 2)).sum :=
    roomSums_eq_sum B (s₀ :: ss') (j + 2) hj2
  have htake : ((roomCounts B (s₀ :: ss')).take (j + 2)).sum =
      (B + s₀ + 2) + (((roomCounts (B + (B + s₀ + 2)) ss').take j).sum +
        (roomCounts (B + (B + s₀ + 2)) ss')[j]'
          (schedTree_leafIndex_lt_length hlen hj)) := by
    have hrc : roomCounts B (s₀ :: ss') =
        (B + s₀ + 2) :: roomCounts (B + (B + s₀ + 2)) ss' := rfl
    rw [hrc]
    show (B + s₀ + 2) +
        ((roomCounts (B + (B + s₀ + 2)) ss').take (j + 1)).sum = _
    rw [list_take_succ_sum _ j (schedTree_leafIndex_lt_length hlen hj)]
  omega

/-- (T2) Leaf-terminal-value bound, ceiling form: the leaf at
`[0, j, k]` carries a terminal value below the ceiling at index
`j + 2` — the form `leafStep_bound_le_of_le` consumes. Inside the
schedule this is the running sum above; for the last level-one node
(`j + 2 = ss.length`) the ceiling is the final fold, i.e.
`roomSums[j+1] + roomCounts[j+1]`, which still contains the whole
`j`-th block. -/
theorem schedTree_leafValue_lt_schedBound {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2)
    {j k : ℕ} (hj : j < (schedLeafLists (roomCounts B (s₀ :: ss'))).length)
    (hk : k < ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj).length) :
    ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj)[k]'hk <
      schedBound B (s₀ :: ss') (j + 2) := by
  by_cases hj2 : j + 2 < (s₀ :: ss').length
  · rw [schedBound_eq_of_lt hj2]
    exact schedTree_leafValue_lt hlen hj hk hj2
  · have hval := schedTree_leafValue_eq hlen hj hk
    have hkLs := schedTree_leafIndex_lt hlen hj hk
    have hjLs := schedTree_leafIndex_lt_length hlen hj
    have hGslen := schedTree_leafLists_length hlen
    have hlen2 : (s₀ :: ss').length = ss'.length + 1 := rfl
    have hlast : j + 1 + 1 = (s₀ :: ss').length := by omega
    show ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj)[k]'hk <
      schedBound B (s₀ :: ss') (j + 1 + 1)
    rw [schedBound_succ_last hlast]
    have hS : (roomSums B (s₀ :: ss'))[j + 1]'(roomSums_lt_length (by omega)) =
        B + ((roomCounts B (s₀ :: ss')).take (j + 1)).sum :=
      roomSums_eq_sum B (s₀ :: ss') (j + 1) (by omega)
    have htake : ((roomCounts B (s₀ :: ss')).take (j + 1)).sum =
        (B + s₀ + 2) + ((roomCounts (B + (B + s₀ + 2)) ss').take j).sum := rfl
    have hL : (roomCounts B (s₀ :: ss'))[j + 1]'(roomCounts_lt_length (by omega)) =
        (roomCounts (B + (B + s₀ + 2)) ss')[j]'hjLs :=
      -- `rw [hrc]` fails here: the goal's `getElem` proof term mentions
      -- the list being rewritten (motive not type correct). The
      -- `list_cons_succ` equation is `rfl`, so `exact` closes the goal
      -- by definitional equality plus proof irrelevance instead.
      list_cons_succ (B + s₀ + 2) (roomCounts (B + (B + s₀ + 2)) ss') j hjLs
    omega

/-- (T2), node form: the leaf at `[0, j, k]` — read off the tree by
`atPath` — carries a terminal value below the ceiling at index
`j + 2`, the form the schedule oracle consumes when it builds the
leaf step at the designated leaf position. -/
theorem schedTree_leafTerminal_lt_schedBound {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2)
    {j k : ℕ} (hj : j < (schedLeafLists (roomCounts B (s₀ :: ss'))).length)
    (hk : k < ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj).length)
    {nq : WTree.{0}} (hat : (schedTree B (s₀ :: ss')).atPath [0, j, k] = some nq)
    {n : ℕ} (hn : nq = WTree.node 0 (some n) []) :
    n < schedBound B (s₀ :: ss') (j + 2) := by
  rw [schedTree_atPath_triple B (s₀ :: ss') hj hk] at hat
  have h1 : WTree.node 0
      (some (((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj)[k]'hk)) [] = nq :=
    Option.some.inj hat
  rw [hn] at h1
  have hmn : ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj)[k]'hk = n :=
    Option.some.inj (congrArg WTree.delta h1)
  rw [← hmn]
  exact schedTree_leafValue_lt_schedBound hlen hj hk

end SchedLeafValues

section SchedTab

/-- The table datum at a scheduled successor position: the node `n`
itself as the focus position (slot `0`), the node's label, the whole
scheduled table-bound sum `s` carried as the first game's demand
(`moves₁`, `d₁ = s`) with the second game silent, and no forced sets
or outstanding declarations — so legality is immediate (`∅ ≤ s`,
`∅ ≤ 0`) and the bound sum is exactly `s`. -/
def schedDatum (n : WTree.{0}) (lbl : ℕ) (h : 1 ≤ lbl ∧ lbl ≤ 3) (s : ℕ) :
    FocusData where
  pos := (n, 0)
  label := lbl
  hlabel := h
  moves₁ := true
  moves₂ := false
  d₁ := s
  d₂ := 0
  gSucc₁ := false
  gSucc₂ := false
  Fi := ∅
  Fj := ∅
  decl₁ := none
  decl₂ := none

theorem schedDatum_boundA (n : WTree.{0}) (lbl : ℕ) (h : 1 ≤ lbl ∧ lbl ≤ 3)
    (s : ℕ) : (schedDatum n lbl h s).boundA = s := rfl

theorem schedDatum_boundB (n : WTree.{0}) (lbl : ℕ) (h : 1 ≤ lbl ∧ lbl ≤ 3)
    (s : ℕ) : (schedDatum n lbl h s).boundB = 0 := rfl

theorem schedDatum_legal (n : WTree.{0}) (lbl : ℕ) (h : 1 ≤ lbl ∧ lbl ≤ 3)
    (s : ℕ) : (schedDatum n lbl h s).Legal := by
  simp [schedDatum, FocusData.Legal, FocusData.boundA, FocusData.boundB]

theorem schedDatum_pos (n : WTree.{0}) (lbl : ℕ) (h : 1 ≤ lbl ∧ lbl ≤ 3)
    (s : ℕ) : (schedDatum n lbl h s).pos.1 = n := rfl

theorem schedDatum_label (n : WTree.{0}) (lbl : ℕ) (h : 1 ≤ lbl ∧ lbl ≤ 3)
    (s : ℕ) : (schedDatum n lbl h s).label = lbl := rfl

/-- The scheduled table: the datum at each successor position of the
scheduled tree, and `none` elsewhere. The root carries the zero sum
(it is never stepped — its child count is fixed by the top-level
group count — but the invariant's table component asks for a datum
at every non-leaf position, root included); `[0]` carries the first
table-bound sum `ss[0]`; `[0, j]` carries `ss[1 + j]`, the sum at its
rank. Everywhere else the table is empty, so a state whose table is
`schedTab` satisfies the invariant's table component exactly at the
scheduled tree's successor positions. -/
def schedTab (B : ℕ) (ss : List ℕ) : DataTable
  | [] => some (schedDatum (schedTree B ss) 3 ⟨by decide, by decide⟩ 0)
  | [0] => (ss[0]?).map
      (schedDatum (levelTwo (schedLeafLists (roomCounts B ss))) 2
        ⟨by decide, by decide⟩)
  | [0, j] => ((schedLeafLists (roomCounts B ss))[j]?).bind fun ns =>
      (ss[1 + j]?).map
        (schedDatum (levelOne ns) 1 ⟨by decide, by decide⟩)
  | _ => none

theorem schedTab_root (B : ℕ) (ss : List ℕ) :
    schedTab B ss [] =
      some (schedDatum (schedTree B ss) 3 ⟨by decide, by decide⟩ 0) := rfl

theorem schedTab_zero {B : ℕ} {ss : List ℕ} (h0 : 0 < ss.length) :
    schedTab B ss [0] =
      some (schedDatum (levelTwo (schedLeafLists (roomCounts B ss))) 2
        ⟨by decide, by decide⟩ ss[0]) := by
  simp [schedTab, List.getElem?_eq_getElem h0]

theorem schedTab_pair {B : ℕ} {ss : List ℕ} {j : ℕ}
    (hj : j < (schedLeafLists (roomCounts B ss)).length)
    (h1 : 1 + j < ss.length) :
    schedTab B ss [0, j] =
      some (schedDatum (levelOne ((schedLeafLists (roomCounts B ss))[j]'hj)) 1
        ⟨by decide, by decide⟩ ss[1 + j]) := by
  simp [schedTab, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem h1]

/-- (T3) The scheduled table meets the invariant's table component at
every non-leaf position of the scheduled tree: the datum is legal,
its focus position is the node itself, and its label is the node's
label. The three cases are the root, the level-two node, and the
level-one nodes — exactly the successor positions. -/
theorem schedTab_spec {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2)
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {q : List ℕ} {nq : WTree.{0}}
    (hat : (schedTree B (s₀ :: ss')).atPath q = some nq) (h0 : nq.label ≠ 0) :
    ∃ F, schedTab B (s₀ :: ss') q = some F ∧ F.Legal ∧ F.pos.1 = nq ∧
      (F.label : Ordinal) = nq.label := by
  have hmemW : MemW fund 3 (schedTree B (s₀ :: ss')) := schedTree_memW hlen
  have hsucc : ∃ β, nq.label = β + 1 :=
    WTree.label_ne_zero_isSucc_of_memW_three hfund hmemW hat h0
  have hqmem : q ∈ (schedTree B (s₀ :: ss')).succPositions :=
    WTree.mem_succPositions.mpr ⟨nq, hat, hsucc⟩
  rw [schedTree_succPositions] at hqmem
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hqmem
  rcases hqmem with rfl | rfl | ⟨j, hj, rfl⟩
  · refine ⟨schedDatum (schedTree B (s₀ :: ss')) 3 ⟨by decide, by decide⟩ 0,
      schedTab_root B (s₀ :: ss'), schedDatum_legal _ _ _ _, ?_, ?_⟩
    · have hnq : nq = schedTree B (s₀ :: ss') := by
        rw [WTree.atPath_nil] at hat
        exact (Option.some.inj hat).symm
      rw [schedDatum_pos, hnq]
    · have hnq : nq = schedTree B (s₀ :: ss') := by
        rw [WTree.atPath_nil] at hat
        exact (Option.some.inj hat).symm
      rw [schedDatum_label, hnq]
      show ((3 : ℕ) : Ordinal.{0}) =
        (levelThree [schedLeafLists (roomCounts B (s₀ :: ss'))]).label
      rw [label_levelThree]
      norm_cast
  · have h0len : 0 < (s₀ :: ss').length := by simp
    rw [schedTab_zero h0len]
    refine ⟨schedDatum (levelTwo (schedLeafLists (roomCounts B (s₀ :: ss')))) 2
        ⟨by decide, by decide⟩ (s₀ :: ss')[0],
      rfl, schedDatum_legal _ _ _ _, ?_, ?_⟩
    · have hnq : nq = levelTwo (schedLeafLists (roomCounts B (s₀ :: ss'))) := by
        rw [schedTree_atPath_zero] at hat
        exact (Option.some.inj hat).symm
      rw [schedDatum_pos, hnq]
    · have hnq : nq = levelTwo (schedLeafLists (roomCounts B (s₀ :: ss'))) := by
        rw [schedTree_atPath_zero] at hat
        exact (Option.some.inj hat).symm
      rw [schedDatum_label, hnq]
      exact_mod_cast (label_levelTwo _).symm
  · have h1 : 1 + j < (s₀ :: ss').length := by
      have hGslen := schedTree_leafLists_length hlen
      have hlen2 : (s₀ :: ss').length = ss'.length + 1 := rfl
      omega
    rw [schedTab_pair hj h1]
    refine ⟨schedDatum
        (levelOne ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj)) 1
        ⟨by decide, by decide⟩ (s₀ :: ss')[1 + j],
      rfl, schedDatum_legal _ _ _ _, ?_, ?_⟩
    · have hnq : nq =
        levelOne ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj) := by
        rw [schedTree_atPath_pair B (s₀ :: ss') hj] at hat
        exact (Option.some.inj hat).symm
      rw [schedDatum_pos, hnq]
    · have hnq : nq =
        levelOne ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj) := by
        rw [schedTree_atPath_pair B (s₀ :: ss') hj] at hat
        exact (Option.some.inj hat).symm
      rw [schedDatum_label, hnq]
      exact_mod_cast (label_levelOne _).symm

/-- (T3) The scheduled table discharges the table component of the
scheduled invariant at the designated position: the designated
successor node has exactly the scheduled child count at its rank,
and its table datum's bounds sum to the scheduled table-bound sum
at that rank. The rank is supplied from the outside — the chain
maintains it as the created successor count, via
`IterState.designated_succRank` — this lemma is the pure
tree-plus-table content. -/
theorem schedTab_schedInv_table {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2)
    {G : IterState} (htab : G.tab = schedTab B (s₀ :: ss'))
    (htree : G.region.tree = schedTree B (s₀ :: ss'))
    {i : ℕ} (hi : i < (s₀ :: ss').length)
    {p : List ℕ} {F : FocusData} {nq : WTree.{0}}
    (_hp : p ∈ G.build.created) (_hqpos : 0 < G.build.quota p)
    (_hqdes : G.build.IsDesignated (p ++ [G.build.nextSlot p]))
    (hFtab : G.tab (p ++ [G.build.nextSlot p]) = some F) (_hF : F.Legal)
    (hat : G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some nq)
    (hnq0 : nq.label ≠ 0)
    (hrank : (schedTree B (s₀ :: ss')).succRank (p ++ [G.build.nextSlot p]) = i) :
    nq.children.length = (roomCounts B (s₀ :: ss'))[i]'(roomCounts_lt_length hi) ∧
      (s₀ :: ss')[i]'hi = F.boundA + F.boundB := by
  have hatT : (schedTree B (s₀ :: ss')).atPath (p ++ [G.build.nextSlot p]) =
      some nq := by
    rw [← htree]; exact hat
  have hsucc : ∃ β, nq.label = β + 1 :=
    WTree.label_ne_zero_isSucc_of_memW_three G.hfund
      (by rw [← htree]; exact G.htree) hatT hnq0
  have hqmem : (p ++ [G.build.nextSlot p]) ∈
      (schedTree B (s₀ :: ss')).succPositions :=
    WTree.mem_succPositions.mpr ⟨nq, hatT, hsucc⟩
  rw [schedTree_succPositions] at hqmem
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hqmem
  have hqne : p ++ [G.build.nextSlot p] ≠ [] := by simp
  rcases hqmem with h | h | ⟨j, hj, h⟩
  · exact absurd h hqne
  · have hr0 : (schedTree B (s₀ :: ss')).succRank [0] = i := by
      rw [← h]; exact hrank
    rw [schedTree_succRank_zero] at hr0
    have hi0 : i = 0 := hr0.symm
    subst hi0
    have hat0 : (schedTree B (s₀ :: ss')).atPath [0] = some nq := by
      rw [← h]; exact hatT
    have hFtab0 : schedTab B (s₀ :: ss') [0] = some F := by
      rw [← htab, ← h]; exact hFtab
    rw [schedTab_zero (show 0 < (s₀ :: ss').length by simp)] at hFtab0
    have hFeq : F = schedDatum
        (levelTwo (schedLeafLists (roomCounts B (s₀ :: ss')))) 2
        ⟨by decide, by decide⟩ (s₀ :: ss')[0] :=
      (Option.some.inj hFtab0).symm
    refine ⟨schedTree_children_length_zero hlen hat0, ?_⟩
    rw [hFeq, schedDatum_boundA, schedDatum_boundB]
    simp
  · have hr1 : (schedTree B (s₀ :: ss')).succRank [0, j] = i := by
      rw [← h] at hrank; exact hrank
    rw [schedTree_succRank_pair B (s₀ :: ss') hj] at hr1
    subst hr1
    have hat1 : (schedTree B (s₀ :: ss')).atPath [0, j] = some nq := by
      rw [← h] at hatT; exact hatT
    have hFtab1 : schedTab B (s₀ :: ss') [0, j] = some F := by
      rw [← h, htab] at hFtab; exact hFtab
    rw [schedTab_pair hj hi] at hFtab1
    have hFeq : F = schedDatum
        (levelOne ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj)) 1
        ⟨by decide, by decide⟩ (s₀ :: ss')[1 + j] :=
      (Option.some.inj hFtab1).symm
    have hi' : 1 + j < (roomCounts B (s₀ :: ss')).length := by
      rw [roomCounts_length]; exact hi
    refine ⟨schedTree_children_length_pair hlen hj hi' hat1, ?_⟩
    rw [hFeq, schedDatum_boundA, schedDatum_boundB]
    simp

end SchedTab

section SchedOracle

/-- Lex order between a level-one node and a leaf below a later
level-one node: the level-one index decides, with equality when the
leaf lies below that very node. -/
theorem posLt_pair_triple {j' j k : ℕ} :
    PosLt [0, j'] [0, j, k] ↔ j' ≤ j := by
  constructor
  · intro h
    cases h with
    | rel hlt => omega
    | cons h' =>
      cases h' with
      | rel hlt => exact le_of_lt hlt
      | cons h'' =>
        cases h''
        exact le_refl _
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact List.Lex.cons (List.Lex.cons List.Lex.nil)
    · exact List.Lex.cons (List.Lex.rel hlt)

/-- (c) The non-root successor positions of the scheduled tree are
exactly the schedule's indices: one per table bound, under exact
coverage. -/
theorem schedTree_nonrootSuccPositions_card {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2) :
    ((schedTree B (s₀ :: ss')).succPositions.filter (fun r => r ≠ [])).card =
      (s₀ :: ss').length := by
  have hL : (schedLeafLists (roomCounts B (s₀ :: ss'))).length = B + s₀ + 2 :=
    schedTree_leafLists_length hlen
  have hset : ((schedTree B (s₀ :: ss')).succPositions.filter
      (fun r => r ≠ [])) =
      insert [0] ((Finset.range
        (schedLeafLists (roomCounts B (s₀ :: ss'))).length).image
        (fun j => [0, j])) := by
    rw [schedTree_succPositions]
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨hmem, hrne⟩
      rcases hmem with h | h | ⟨j, hj, h⟩
      · exact absurd h hrne
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, h⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨Or.inr (Or.inl rfl), by simp⟩
      · exact ⟨Or.inr (Or.inr ⟨j, hj, rfl⟩), by simp⟩
  rw [hset]
  have hnotmem : [0] ∉ (Finset.range
      (schedLeafLists (roomCounts B (s₀ :: ss'))).length).image (fun j => [0, j]) := by
    intro hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
    simp at hj
  have hinj : Function.Injective (fun j' => [0, j']) := by
    intro a b hab
    simpa using hab
  rw [Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ hinj, Finset.card_range, hL]
  simp only [List.length_cons]
  omega

/-- At a designated position, the created non-root successor
positions are exactly the non-root successor positions lex-smaller
than it: the designated position is the lex-first uncreated tree
position, and creation is lex-downward-closed. This is the counting
half of `BuildState.designated_succRank`, stated for an arbitrary
designated position (leaf or successor). -/
theorem BuildState.createdSuccCount_eq_filter_lt_of_designated
    {S : BuildState} {T : WTree.{0}}
    (hlink : ∀ p ∈ S.created, ∃ n, T.atPath p = some n ∧
      n.children.length = S.quota p + S.nextSlot p)
    (hpre : S.PrefixClosed)
    (hclosed : ∀ r s : List ℕ, (∃ n, T.atPath r = some n) →
      (∃ n, T.atPath s = some n) → PosLt r s → s ∈ S.created → r ∈ S.created)
    {q : List ℕ} (hq : S.IsDesignated q) :
    S.createdSuccCount T =
      (T.succPositions.filter (fun r => r ≠ [] ∧ PosLt r q)).card := by
  obtain ⟨p, hp, hqpos, rfl⟩ := BuildState.mem_pending.mp hq.1
  have hqnot : p ++ [S.nextSlot p] ∉ S.created := S.nextSlot_not_mem p
  obtain ⟨np, hatp, hchp⟩ := hlink p hp
  have hk : S.nextSlot p < np.children.length := by omega
  obtain ⟨nq, hatq⟩ := WTree.atPath_snoc_some_of_lt hatp hk
  have hfilter : T.succPositions.filter
      (fun r => r ≠ [] ∧ PosLt r (p ++ [S.nextSlot p])) =
      T.succPositions.filter (fun r => r ≠ [] ∧ r ∈ S.created) := by
    ext r
    simp only [Finset.mem_filter, WTree.mem_succPositions]
    constructor
    · rintro ⟨⟨n, hrn, hs⟩, hne, hlt⟩
      exact ⟨⟨n, hrn, hs⟩, hne,
        BuildState.designated_lexMin_created hlink hpre hq r ⟨n, hrn⟩ hlt⟩
    · rintro ⟨⟨n, hrn, hs⟩, hne, hmem⟩
      refine ⟨⟨n, hrn, hs⟩, hne, ?_⟩
      rcases posLt_trichotomy r (p ++ [S.nextSlot p]) with h | h | h
      · exact h
      · exfalso
        rw [h] at hmem
        exact hqnot hmem
      · exfalso
        exact hqnot (hclosed _ r ⟨nq, hatq⟩ ⟨n, hrn⟩ h hmem)
  show (T.succPositions.filter (fun r => r ≠ [] ∧ r ∈ S.created)).card = _
  rw [hfilter]

/-- If the designated position is a successor node, the created
successor count is still below the schedule length — the designated
position itself is an uncreated successor position. -/
theorem IterState.createdSuccCount_lt_of_succDesignated
    {B : ℕ} {s₀ : ℕ} {ss' : List ℕ} (hlen : ss'.length = B + s₀ + 2)
    {G : IterState} (hG : G.Inv) (hclosed : G.LexClosed)
    {q : List ℕ} (hdes : G.build.IsDesignated q) {nq : WTree.{0}}
    (hatq : G.region.tree.atPath q = some nq) (hsucc : ∃ β, nq.label = β + 1)
    (htree : G.region.tree = schedTree B (s₀ :: ss')) :
    G.build.createdSuccCount G.region.tree < (s₀ :: ss').length := by
  obtain ⟨p, hp, hqpos, rfl⟩ := BuildState.mem_pending.mp hdes.1
  obtain ⟨hqpos', hqnot, -⟩ :=
    IterState.designated_succRank hG hclosed hdes hatq hsucc
  have hlt : (G.region.tree.succPositions.filter
      (fun r => r ≠ [] ∧ r ∈ G.build.created)).card <
      (G.region.tree.succPositions.filter (fun r => r ≠ [])).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro r hr
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, hr.2.1⟩
    · intro hEq
      have hmem : p ++ [G.build.nextSlot p] ∈
          G.region.tree.succPositions.filter
            (fun r => r ≠ [] ∧ r ∈ G.build.created) := by
        rw [hEq]
        simp only [Finset.mem_filter]
        exact ⟨hqpos', by simp⟩
      simp only [Finset.mem_filter] at hmem
      exact hqnot hmem.2.2
  have hcard : (G.region.tree.succPositions.filter (fun r => r ≠ [])).card =
      (s₀ :: ss').length := by
    rw [htree]
    exact schedTree_nonrootSuccPositions_card hlen
  rw [hcard] at hlt
  exact hlt

/-- The scheduled invariant plus its two travelling pins: the
schedule index is the created successor count, and the table is the
scheduled table. Both travel along steps for free — `step` /
`leafStep` touch neither the table nor the successor-creation count
(a leaf step creates no successor position, a focus step creates
exactly one) — so the oracle can thread this combined invariant
through the chain. -/
def IterState.SchedInvPlus (B : ℕ) (ss : List ℕ) (i : ℕ) (G : IterState) : Prop :=
  G.SchedInv B ss i ∧ G.build.createdSuccCount G.region.tree = i ∧
    G.tab = schedTab B ss

/-- The designated leaf below level-one node `j` is created after
exactly `j + 2` successor steps: the created non-root successor
positions are `[0]` and the level-one nodes up to `[0, j]` — the
"leaf step leaves the index at `j + 2`" fact the oracle needs to
feed the leaf-value bound to `leafStep_bound_le_of_le`. -/
theorem BuildState.createdSuccCount_of_leafDesignated {B : ℕ} {ss : List ℕ}
    {S : BuildState}
    (hlink : ∀ p ∈ S.created, ∃ n, (schedTree B ss).atPath p = some n ∧
      n.children.length = S.quota p + S.nextSlot p)
    (hpre : S.PrefixClosed)
    (hclosed : ∀ r s : List ℕ, (∃ n, (schedTree B ss).atPath r = some n) →
      (∃ n, (schedTree B ss).atPath s = some n) → PosLt r s →
      s ∈ S.created → r ∈ S.created)
    {j k : ℕ} (hj : j < (schedLeafLists (roomCounts B ss)).length)
    (hq : S.IsDesignated [0, j, k]) :
    S.createdSuccCount (schedTree B ss) = j + 2 := by
  rw [BuildState.createdSuccCount_eq_filter_lt_of_designated hlink hpre hclosed hq]
  have hfilter : ((schedTree B ss).succPositions.filter
      (fun r => r ≠ [] ∧ PosLt r [0, j, k])) =
      insert [0] ((Finset.range (j + 1)).image (fun j' => [0, j'])) := by
    rw [schedTree_succPositions]
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨hmem, hrne, hlt⟩
      rcases hmem with h0 | h0 | ⟨j', hj', h0⟩
      · subst h0
        exact absurd rfl hrne
      · subst h0
        exact Or.inl rfl
      · subst h0
        exact Or.inr ⟨j', by have hle := posLt_pair_triple.mp hlt; omega, rfl⟩
    · rintro (rfl | ⟨j', hj'j, rfl⟩)
      · exact ⟨Or.inr (Or.inl rfl), by simp, List.Lex.cons List.Lex.nil⟩
      · exact ⟨Or.inr (Or.inr ⟨j', by
            have hLj : j' < (schedLeafLists (roomCounts B ss)).length := by omega
            exact hLj, rfl⟩), by simp, posLt_pair_triple.mpr (by omega)⟩
  rw [hfilter]
  have hnotmem : [0] ∉ (Finset.range (j + 1)).image (fun j' => [0, j']) := by
    intro hmem
    obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp hmem
    simp at hj'
  have hinj : Function.Injective (fun j' => [0, j']) := by
    intro a b hab
    simpa using hab
  rw [Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- At a state on the scheduled chain, a designated successor
position has rank exactly the schedule index in force. -/
theorem IterState.schedInvPlus_succRank {B : ℕ} {ss : List ℕ} {i : ℕ}
    {G : IterState} (hG : G.Inv) (hclosed : G.LexClosed)
    (hplus : G.SchedInvPlus B ss i)
    {q : List ℕ} (hdes : G.build.IsDesignated q) {nq : WTree.{0}}
    (hatq : G.region.tree.atPath q = some nq) (hsucc : ∃ β, nq.label = β + 1) :
    G.region.tree.succRank q = i := by
  obtain ⟨-, hcount, -⟩ := hplus
  obtain ⟨-, -, hrank⟩ :=
    IterState.designated_succRank hG hclosed hdes hatq hsucc
  rw [hrank, hcount]

/-- At a state on the scheduled chain, a designated successor node
means successor steps remain: the schedule index is below the table
length. -/
theorem IterState.schedInvPlus_lt_of_succDesignated {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2)
    {G : IterState} (hG : G.Inv) (hclosed : G.LexClosed)
    {i : ℕ} (hplus : G.SchedInvPlus B (s₀ :: ss') i)
    {q : List ℕ} (hdes : G.build.IsDesignated q) {nq : WTree.{0}}
    (hatq : G.region.tree.atPath q = some nq) (hsucc : ∃ β, nq.label = β + 1) :
    i < (s₀ :: ss').length := by
  obtain ⟨⟨-, -, -, htree⟩, hcount, -⟩ := hplus
  have hlt := IterState.createdSuccCount_lt_of_succDesignated hlen hG hclosed
    hdes hatq hsucc htree
  rw [hcount] at hlt
  exact hlt

/-- A label-`0` position of the scheduled tree is a leaf below a
level-one node: the root has label `3`, the level-two node label `2`,
level-one nodes label `1`, and positions of length four or more do
not exist — so only `[0, j, k]` remains, with both indices in range. -/
theorem schedTree_leaf_of_label_zero {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    {q : List ℕ} {nq : WTree.{0}}
    (hat : (schedTree B (s₀ :: ss')).atPath q = some nq) (h0 : nq.label = 0) :
    ∃ j k, ∃ hj : j < (schedLeafLists (roomCounts B (s₀ :: ss'))).length,
      q = [0, j, k] ∧
      k < ((schedLeafLists (roomCounts B (s₀ :: ss')))[j]'hj).length := by
  cases q with
  | nil =>
    rw [WTree.atPath_nil] at hat
    have hnq : nq = schedTree B (s₀ :: ss') := (Option.some.inj hat).symm
    have hlab : (schedTree B (s₀ :: ss')).label = 3 := label_levelThree _
    rw [hnq, hlab] at h0
    exact absurd h0 (by exact_mod_cast (by decide : (3 : ℕ) ≠ 0))
  | cons a q1 =>
    cases q1 with
    | nil =>
      rw [show (schedTree B (s₀ :: ss')) =
          levelThree [schedLeafLists (roomCounts B (s₀ :: ss'))] from rfl,
        atPath_levelThree] at hat
      cases a with
      | zero =>
        rw [List.getElem?_cons_zero] at hat
        have hnq : nq = levelTwo (schedLeafLists (roomCounts B (s₀ :: ss'))) :=
          (Option.some.inj hat).symm
        have hlab : (levelTwo (schedLeafLists (roomCounts B (s₀ :: ss')))).label
            = 2 := label_levelTwo _
        rw [hnq, hlab] at h0
        exact absurd h0 (by exact_mod_cast (by decide : (2 : ℕ) ≠ 0))
      | succ a' =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil] at hat
        simp at hat
    | cons b q2 =>
      cases q2 with
      | nil =>
        rw [show (schedTree B (s₀ :: ss')) =
            levelThree [schedLeafLists (roomCounts B (s₀ :: ss'))] from rfl,
          atPath_levelThree_pair] at hat
        cases a with
        | zero =>
          obtain ⟨g', hg', hrest⟩ := bind_eq_some.mp hat
          rw [List.getElem?_cons_zero] at hg'
          have hg'g : schedLeafLists (roomCounts B (s₀ :: ss')) = g' :=
            Option.some.inj hg'
          subst hg'g
          cases hb : (schedLeafLists (roomCounts B (s₀ :: ss')))[b]? with
          | none =>
            rw [hb] at hrest
            simp at hrest
          | some h' =>
            rw [hb] at hrest
            have hnq : levelOne h' = nq := Option.some.inj hrest
            have hlab : (levelOne h').label = 1 := label_levelOne _
            rw [← hnq, hlab] at h0
            exact absurd h0 (by exact_mod_cast (by decide : (1 : ℕ) ≠ 0))
        | succ a' =>
          simp only [List.getElem?_cons_succ, List.getElem?_nil] at hat
          simp at hat
      | cons c q3 =>
        cases q3 with
        | nil =>
          rw [show (schedTree B (s₀ :: ss')) =
              levelThree [schedLeafLists (roomCounts B (s₀ :: ss'))] from rfl,
            atPath_levelThree_triple] at hat
          cases a with
          | zero =>
            obtain ⟨g', hg', hrest⟩ := bind_eq_some.mp hat
            rw [List.getElem?_cons_zero] at hg'
            have hg'g : schedLeafLists (roomCounts B (s₀ :: ss')) = g' :=
              Option.some.inj hg'
            subst hg'g
            obtain ⟨h', hb', hrest2⟩ := bind_eq_some.mp hrest
            cases hc : h'[c]? with
            | none =>
              rw [hc] at hrest2
              simp at hrest2
            | some n =>
              rw [hc] at hrest2
              have hnq : WTree.node 0 (some n) [] = nq := Option.some.inj hrest2
              have hj : b < (schedLeafLists (roomCounts B (s₀ :: ss'))).length := by
                by_contra hcon
                push Not at hcon
                rw [List.getElem?_eq_none_iff.mpr hcon] at hb'
                exact absurd hb'.symm (Option.some_ne_none _)
              have hk : c < h'.length := by
                by_contra hcon
                push Not at hcon
                rw [List.getElem?_eq_none_iff.mpr hcon] at hc
                exact absurd hc.symm (Option.some_ne_none _)
              have hget : (schedLeafLists (roomCounts B (s₀ :: ss')))[b]'hj = h' := by
                have h := List.getElem?_eq_getElem hj
                rw [hb'] at h
                exact (Option.some.inj h).symm
              exact ⟨b, c, hj, rfl, by rw [hget]; exact hk⟩
          | succ a' =>
            simp only [List.getElem?_cons_succ, List.getElem?_nil] at hat
            simp at hat
        | cons d rest =>
          exfalso
          have hnone := schedTree_atPath_none_of_long (B := B) (ss := s₀ :: ss')
            (r := a :: b :: c :: d :: rest) (by simp)
          rw [hnone] at hat
          simp at hat

/-- The table component of the scheduled invariant, from the two
travelling pins alone: at any state whose tree is the scheduled tree,
whose table is the scheduled table, and whose created successor count
is the schedule index `i`, a designated successor position has
exactly the scheduled child count at `i` and its table datum's bounds
sum to the scheduled table-bound sum at `i`. The rank comes from
`designated_succRank` (the count pin is the rank), the tree-plus-table
content from `schedTab_schedInv_table`. This is the form the oracle
reuses at every stepped state — the pins, not the whole
`SchedInvPlus`, are the inputs, so there is no circularity. -/
theorem IterState.schedInvPlus_table {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2)
    {G : IterState} (hG : G.Inv) (hclosed : G.LexClosed)
    (htree : G.region.tree = schedTree B (s₀ :: ss'))
    (htab : G.tab = schedTab B (s₀ :: ss'))
    {i : ℕ} (hcount : G.build.createdSuccCount G.region.tree = i)
    (hi : i < (s₀ :: ss').length)
    {p : List ℕ} {F : FocusData} {nq : WTree.{0}}
    (hp : p ∈ G.build.created) (hqpos : 0 < G.build.quota p)
    (hqdes : G.build.IsDesignated (p ++ [G.build.nextSlot p]))
    (hFtab : G.tab (p ++ [G.build.nextSlot p]) = some F) (hF : F.Legal)
    (hat : G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some nq)
    (hnq0 : nq.label ≠ 0) :
    nq.children.length = (roomCounts B (s₀ :: ss'))[i]'(roomCounts_lt_length hi) ∧
      (s₀ :: ss')[i]'hi = F.boundA + F.boundB := by
  have hsucc : ∃ β, nq.label = β + 1 :=
    WTree.label_ne_zero_isSucc_of_memW_three G.hfund G.htree hat hnq0
  have hrank : G.region.tree.succRank (p ++ [G.build.nextSlot p]) = i := by
    have h := IterState.designated_succRank hG hclosed hqdes hat hsucc
    rw [h.2.2, hcount]
  have hrankT : (schedTree B (s₀ :: ss')).succRank (p ++ [G.build.nextSlot p])
      = i := by
    rw [← htree]; exact hrank
  exact schedTab_schedInv_table hlen htab htree hi hp hqpos hqdes hFtab hF hat
    hnq0 hrankT

/-- The schedule oracle (brick 7 part 3 (c)): at an unfinished state
on the scheduled chain, the designated position takes the next
scheduled step — a leaf step at a designated leaf (its terminal value
is below the ceiling at `j + 2 = i`, so the bound stays put and the
index does not move), or a focus step at a designated successor node
(realised by `exists_succStep_realizing` at the scheduled room, so
the bound lands below the ceiling at `i + 1` and the index advances
by one) — and the stepped state stays on the scheduled chain. A
designated limit node is impossible in a `W_3` tree, as in
`exists_anyStep_of_unfinished`. -/
theorem schedOracle {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2)
    {G : IterState} (hG : G.Inv) (hclosed : G.LexClosed)
    {i : ℕ} (hplus : G.SchedInvPlus B (s₀ :: ss') i)
    (hunf : G.play.Unfinished) :
    ∃ G₂ i₂, IterState.AnyStep G G₂ ∧ G₂.Inv ∧
      G₂.SchedInvPlus B (s₀ :: ss') i₂ := by
  have hsched : G.SchedInv B (s₀ :: ss') i := hplus.1
  have hcount : G.build.createdSuccCount G.region.tree = i := hplus.2.1
  have htab : G.tab = schedTab B (s₀ :: ss') := hplus.2.2
  have htree : G.region.tree = schedTree B (s₀ :: ss') := hsched.2.2.2
  have hGinv := hG
  obtain ⟨hWF, _hPlay, _hSI, hLink, _hExact, hTree, hPre, _hChild, hData⟩ := hGinv
  -- From an unfinished ledger, a created parent with positive quota.
  obtain ⟨e, he, hpos⟩ := hunf
  have hmem0 : e ∈ G.play.posEntries := by
    show e ∈ (G.play.entries : Multiset (Ordinal.{0} × ℕ)).filter (fun e => 0 < e.2)
    exact Multiset.mem_filter.mpr ⟨he, hpos⟩
  have hmem1 : e ∈ G.build.posEntries G.region := hLink ▸ hmem0
  have hmem2 : e ∈ Multiset.map (fun x => (G.region.labelAt x, G.build.quota x))
      (Multiset.filter (fun x => 0 < G.build.quota x) G.build.created.val) := hmem1
  obtain ⟨x, hx, -⟩ := Multiset.mem_map.mp hmem2
  rw [Multiset.mem_filter, Finset.mem_val] at hx
  obtain ⟨hxcreated, hxpos⟩ := hx
  -- The designated position of a positive-quota parent.
  have hpend : G.build.pending.Nonempty :=
    ⟨x ++ [G.build.nextSlot x],
      BuildState.mem_pending.mpr ⟨x, hxcreated, hxpos, rfl⟩⟩
  obtain ⟨q, hqdes⟩ := BuildState.exists_designated G.build hpend
  obtain ⟨p, hp, hqpos, rfl⟩ := BuildState.mem_pending.mp hqdes.1
  obtain ⟨np, hatp, hchp⟩ := hTree p hp
  have hk : G.build.nextSlot p < np.children.length := by omega
  obtain ⟨nq, hat⟩ := WTree.atPath_snoc_some_of_lt hatp hk
  by_cases hnq0 : nq.label = 0
  · -- Leaf case: the designated leaf is `[0, j, k]`; its terminal
    -- value is below the ceiling at `j + 2 = i`.
    obtain ⟨n, hn⟩ := memW_zero (hnq0 ▸ memW_atPath G.htree hat)
    have hatT : (schedTree B (s₀ :: ss')).atPath (p ++ [G.build.nextSlot p]) =
        some nq := by
      rw [← htree]; exact hat
    obtain ⟨j, k, hj, hqeq, hk⟩ := schedTree_leaf_of_label_zero hatT hnq0
    have hqdes' : G.build.IsDesignated [0, j, k] := by
      rw [← hqeq]; exact hqdes
    have hatT' : (schedTree B (s₀ :: ss')).atPath [0, j, k] = some nq := by
      rw [← hqeq]; exact hatT
    have hclosedT : ∀ r s : List ℕ,
        (∃ n, (schedTree B (s₀ :: ss')).atPath r = some n) →
        (∃ n, (schedTree B (s₀ :: ss')).atPath s = some n) → PosLt r s →
        s ∈ G.build.created → r ∈ G.build.created := by
      intro r s hr hs hlt hsmem
      rw [← htree] at hr hs
      exact hclosed r s hr hs hlt hsmem
    have hi2 : G.build.createdSuccCount G.region.tree = j + 2 := by
      rw [htree]
      exact BuildState.createdSuccCount_of_leafDesignated
        (fun p hp => by
          obtain ⟨m, hm, hch⟩ := hTree p hp
          exact ⟨m, by rw [← htree]; exact hm, hch⟩)
        hPre hclosedT hj hqdes'
    have hij : i = j + 2 := hcount.symm.trans hi2
    have hnbound : n < schedBound B (s₀ :: ss') (j + 2) :=
      schedTree_leafTerminal_lt_schedBound hlen hj hk hatT' hn
    rw [← hij] at hnbound
    have hB : G.strong.bound ≤ schedBound B (s₀ :: ss') i := hsched.2.1
    have hG₂inv := (IterState.leafStep_ledgerStep hG hp hqpos hqdes hat hn).2
    have hclosed₂ : (G.leafStep p n nq).LexClosed :=
      IterState.lexClosed_leafStep hTree hPre hclosed
        ⟨p, n, nq, hp, hqpos, hqdes, hat, hn, rfl⟩
    have hqnotsucc : p ++ [G.build.nextSlot p] ∉ G.region.tree.succPositions := by
      intro hmem
      obtain ⟨n', hat', ⟨β, hβ⟩⟩ := WTree.mem_succPositions.mp hmem
      have hnn : n' = nq := Option.some.inj (hat'.symm.trans hat)
      rw [hnn, hnq0] at hβ
      exact ordinal_zero_ne_add_one hβ
    have hcount₂ : (G.leafStep p n nq).build.createdSuccCount
        (G.leafStep p n nq).region.tree = i := by
      show (G.build.create p (p ++ [G.build.nextSlot p]) 0).createdSuccCount
        G.region.tree = i
      rw [BuildState.createdSuccCount_create_of_notSucc hqnotsucc, hcount]
    refine ⟨G.leafStep p n nq, i,
      Or.inr ⟨p, n, nq, hp, hqpos, hqdes, hat, hn, rfl⟩, hG₂inv, ?_⟩
    refine ⟨⟨hsched.1, ?_, ?_, htree⟩, hcount₂, htab⟩
    · exact leafStep_bound_le_of_le hB hnbound.le
    · intro hi' p' F' nq' hp' hqpos' hqdes' hFtab' hF' hat' hnq0'
      exact IterState.schedInvPlus_table hlen hG₂inv hclosed₂ htree htab
        hcount₂ hi' hp' hqpos' hqdes' hFtab' hF' hat' hnq0'
  · -- Focus case: table data + scheduled room + successor realisability.
    have hsucc : ∃ β, nq.label = β + 1 :=
      WTree.label_ne_zero_isSucc_of_memW_three G.hfund G.htree hat hnq0
    have hi : i < (s₀ :: ss').length :=
      IterState.schedInvPlus_lt_of_succDesignated hlen hG hclosed hplus hqdes
        hat hsucc
    have hrank : G.region.tree.succRank (p ++ [G.build.nextSlot p]) = i :=
      IterState.schedInvPlus_succRank hG hclosed hplus hqdes hat hsucc
    obtain ⟨F, hFtab, hF, hFpos, hFlabel⟩ := hData _ _ hat hnq0
    have hrankT : (schedTree B (s₀ :: ss')).succRank
        (p ++ [G.build.nextSlot p]) = i := by
      rw [← htree]; exact hrank
    obtain ⟨hL, hs⟩ := schedTab_schedInv_table hlen htab htree hi hp hqpos
      hqdes hFtab hF hat hnq0 hrankT
    have hroom := IterState.schedInv_roomAtDesignated hi hsched
    have hroom' := hroom p F hp hqpos hqdes hFtab hF nq hat hnq0
    have hmemW := memW_atPath G.htree hat
    rcases isWTree_cases hmemW.1 with ⟨n, h0, -⟩ | ⟨δ, cs, hδ, hne, -, hch⟩ |
        ⟨δ, k, c, hδlim, hδ, -, -⟩
    · exact absurd h0 hnq0
    · have hS : MemW G.fund (δ + 1) nq := hδ ▸ hmemW
      obtain ⟨Xi, Xj, Tp, hTpD, hTpL, hTpE, hcm, hXi, hXj⟩ :=
        exists_succStep_realizing hS F hF G.strong.bound hroom'
      have hrecI : (↑Tp.label.Δi : Set ℕ) = deltaLabel G.fund Xi nq := by
        rw [deltaLabel_of_label_succ hδ]
        exact hXi
      have hrecJ : (↑Tp.label.Δj : Set ℕ) = deltaLabel G.fund Xj nq := by
        rw [deltaLabel_of_label_succ hδ]
        exact hXj
      have hstep : IterState.Step G (G.step p F Tp nq Xi Xj) :=
        ⟨p, F, Tp, nq, Xi, Xj, hp, hqpos, hqdes, hFtab, hF, hat, hnq0,
          hFpos, hTpD, hTpL, hTpE, hrecI, hrecJ, rfl⟩
      have hG₂inv := (IterState.step_ledgerStep hG hp hqpos hqdes hFtab hF hat
        hFpos hFlabel ⟨hTpD, hTpL, hTpE⟩ hrecI hrecJ).2
      have hclosed₂ : (G.step p F Tp nq Xi Xj).LexClosed :=
        IterState.lexClosed_step hTree hPre hclosed hstep
      have hdsr := IterState.designated_succRank hG hclosed hqdes hat hsucc
      have hqmem : p ++ [G.build.nextSlot p] ∈ G.region.tree.succPositions :=
        hdsr.1
      have hqnot : p ++ [G.build.nextSlot p] ∉ G.build.created := hdsr.2.1
      have hqne : p ++ [G.build.nextSlot p] ≠ [] := by simp
      have hcount₂ : (G.step p F Tp nq Xi Xj).build.createdSuccCount
          (G.step p F Tp nq Xi Xj).region.tree = i + 1 := by
        show (G.build.create p (p ++ [G.build.nextSlot p])
          nq.children.length).createdSuccCount G.region.tree = i + 1
        rw [BuildState.createdSuccCount_create hqmem hqne hqnot, hcount]
      refine ⟨G.step p F Tp nq Xi Xj, i + 1, Or.inl hstep, hG₂inv, ?_⟩
      refine ⟨⟨by omega, ?_, ?_, htree⟩, hcount₂, htab⟩
      · exact step_bound_scheduled hi hsched.2.1 hL hs hcm
      · intro hi' p' F' nq' hp' hqpos' hqdes' hFtab' hF' hat' hnq0'
        exact IterState.schedInvPlus_table hlen hG₂inv hclosed₂ htree htab
          hcount₂ hi' hp' hqpos' hqdes' hFtab' hF' hat' hnq0'
    · -- Limit case: impossible in a `W_3` tree — a limit label is `≥ ω`.
      exfalso
      have hα : G.region.labelAt p = np.label := Region.labelAt_of_atPath hatp
      have hmem0 : (G.region.labelAt p, G.build.quota p) ∈ G.play.entries := by
        have hpair : (G.region.labelAt p, G.build.quota p) ∈
            G.build.posEntries G.region := by
          show (G.region.labelAt p, G.build.quota p) ∈
            (Multiset.map (fun x => (G.region.labelAt x, G.build.quota x))
              (Multiset.filter (fun x => 0 < G.build.quota x) G.build.created.val))
          exact Multiset.mem_map.mpr ⟨p, by
            rw [Multiset.mem_filter, Finset.mem_val]
            exact ⟨hp, hqpos⟩, rfl⟩
        have h1 : (G.region.labelAt p, G.build.quota p) ∈ G.play.posEntries := by
          rw [hLink]; exact hpair
        exact (Multiset.mem_filter.mp h1).1
      have hα3 : np.label ≤ 3 := by
        have hwf : G.region.labelAt p ≤ 3 := (hWF _ hmem0).1
        rwa [hα] at hwf
      have hchild : nq ∈ np.children :=
        WTree.mem_children_of_atPath_snoc hatp hat
      have hβlt : nq.label < np.label :=
        label_lt_of_mem_children G.hfund (memW_atPath G.htree hatp) hchild
      have hlt3 : δ < 3 := by
        rw [← hδ]
        exact lt_of_lt_of_le hβlt hα3
      have hω : Ordinal.omega0 ≤ δ := Ordinal.omega0_le_of_isSuccLimit hδlim
      have h3ω : (3 : Ordinal.{0}) < Ordinal.omega0 :=
        Ordinal.lt_omega0.mpr ⟨3, by norm_cast⟩
      exact absurd (le_trans hω hlt3.le) (not_le_of_gt h3ω)

/-- The scheduled-chain completion theorem, `SchedInvPlus` form: from
a lex-closed state on the scheduled chain, the oracle's steps iterate
to a complete invariant state — the `dm` induction threads both the
schedule index (via `SchedInvPlus`) and lex-closure (via
`lexClosed_anyStep`), since the oracle needs both at every state. -/
theorem IterState.exists_chain_to_complete_schedPlus_aux
    {B : ℕ} {s₀ : ℕ} {ss' : List ℕ} (hlen : ss'.length = B + s₀ + 2)
    (M : Multiset Ordinal.{0}) :
    ∀ G : IterState, G.Inv → G.LexClosed → ∀ i : ℕ,
      G.SchedInvPlus B (s₀ :: ss') i → G.play.phi = M →
      ∃ G', Relation.ReflTransGen IterState.AnyStep G G' ∧ G'.play.Complete ∧
        G'.Inv := by
  refine dm_wellFounded.induction
    (C := fun M => ∀ G : IterState, G.Inv → G.LexClosed → ∀ i : ℕ,
      G.SchedInvPlus B (s₀ :: ss') i → G.play.phi = M →
      ∃ G', Relation.ReflTransGen IterState.AnyStep G G' ∧ G'.play.Complete ∧
        G'.Inv) M ?_
  intro M ih G hG hclosed i hplus hphi
  rcases Classical.em G.play.Complete with hcomp | hcomp
  · exact ⟨G, Relation.ReflTransGen.refl, hcomp, hG⟩
  · have hunf : G.play.Unfinished := by
      rw [PlayState.complete_iff_not_unfinished] at hcomp
      exact not_not.mp hcomp
    obtain ⟨G₂, i₂, hstep, hG₂, hplus₂⟩ := schedOracle hlen hG hclosed hplus hunf
    have hGinv := hG
    obtain ⟨-, -, -, -, -, hlink, hpre, -, -⟩ := hGinv
    have hclosed₂ : G₂.LexClosed :=
      IterState.lexClosed_anyStep hlink hpre hclosed hstep
    have hdec : Multiset.IsDershowitzMannaLT G₂.play.phi M := by
      rw [← hphi]
      exact PlayState.ledgerStep_phi_decrease (IterState.anyStep_ledgerStep hG hstep).1
    obtain ⟨G', hchain, hcomp', hG'⟩ := ih G₂.play.phi hdec G₂ hG₂ hclosed₂ i₂ hplus₂ rfl
    exact ⟨G', Relation.ReflTransGen.head hstep hchain, hcomp', hG'⟩

/-- Theorem `thm:completion`, scheduled-chain form with the travelling
pins: from a lex-closed state on the scheduled chain there is a finite
chain of game steps ending in a complete invariant state. -/
theorem IterState.exists_chain_to_complete_of_schedPlus
    {B : ℕ} {s₀ : ℕ} {ss' : List ℕ} (hlen : ss'.length = B + s₀ + 2)
    (G : IterState) (hG : G.Inv) (hclosed : G.LexClosed) {i : ℕ}
    (hplus : G.SchedInvPlus B (s₀ :: ss') i) :
    ∃ G', Relation.ReflTransGen IterState.AnyStep G G' ∧ G'.play.Complete ∧
      G'.Inv :=
  IterState.exists_chain_to_complete_schedPlus_aux hlen G.play.phi G hG hclosed
    i hplus rfl

/-- The initial state is on the scheduled chain at index `0`: only
the root is created (so the created successor count is `0`), the
bound is `0` (below the ceiling at `0`), the table is the scheduled
table, and the designated-position component follows from the table
lemma at the initial state. -/
theorem IterState.schedInvPlus_initial {B : ℕ} {s₀ : ℕ} {ss' : List ℕ}
    (hlen : ss'.length = B + s₀ + 2)
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    (hT : MemW fund 3 (schedTree B (s₀ :: ss'))) :
    (IterState.initial (schedTree B (s₀ :: ss')) fund hfund hT
      (schedTab B (s₀ :: ss'))
      (fun q n hat h0 => schedTab_spec hlen hfund hat h0)).SchedInvPlus
        B (s₀ :: ss') 0 := by
  have hG₀inv : (IterState.initial (schedTree B (s₀ :: ss')) fund hfund hT
      (schedTab B (s₀ :: ss'))
      (fun q n hat h0 => schedTab_spec hlen hfund hat h0)).Inv :=
    IterState.initial_inv _ _ _ _ _ _
  have hG₀closed : (IterState.initial (schedTree B (s₀ :: ss')) fund hfund hT
      (schedTab B (s₀ :: ss'))
      (fun q n hat h0 => schedTab_spec hlen hfund hat h0)).LexClosed :=
    IterState.lexClosed_initial _ _ _ _ _ _
  have hcount : (IterState.initial (schedTree B (s₀ :: ss')) fund hfund hT
      (schedTab B (s₀ :: ss'))
      (fun q n hat h0 => schedTab_spec hlen hfund hat h0)).build.createdSuccCount
        (IterState.initial (schedTree B (s₀ :: ss')) fund hfund hT
          (schedTab B (s₀ :: ss'))
          (fun q n hat h0 => schedTab_spec hlen hfund hat h0)).region.tree
        = 0 := by
    show ((schedTree B (s₀ :: ss')).succPositions.filter
      (fun r => r ≠ [] ∧ r ∈ ({[]} : Finset (List ℕ)))).card = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ ⟨hne, hmem⟩
    rw [Finset.mem_singleton] at hmem
    exact hne hmem
  refine ⟨⟨Nat.zero_le _, ?_, ?_, rfl⟩, hcount, rfl⟩
  · show (0 : ℕ) ≤ schedBound B (s₀ :: ss') 0
    exact Nat.zero_le _
  · intro hi p F nq hp hqpos hqdes hFtab hF hat hnq0
    exact IterState.schedInvPlus_table hlen hG₀inv hG₀closed rfl rfl hcount hi
      hp hqpos hqdes hFtab hF hat hnq0

end SchedOracle

section SchedAssembly

/-- The scheduled-chain completion, packaged as one existence theorem:
from the initial state on the scheduled tree there is a finite chain
of game steps ending in a complete invariant state whose build is
fully discharged (`pending = ∅`), whose strong play satisfies the
strong invariant, and whose region is exact. This is the whole content
of brick 7 part 3's (b)+(c) in a single statement — the completed play
that the TSAL-3 assembly consumes — and it closes the scheduled-chain
wiring of part 3 itself.

Scope note (honest): this does NOT prove `Erdos592GammaThree`. The
remaining pipeline from a completed play to the partition relation —
the dichotomy (paper step 3), the Builder branch (step 4), the
Erdős–Milner reduction (step 6), and the `σ`-strategy interface that
turns a completed play into TSAL-3's colour-`1` triangle — does not
exist in Lean yet (only `otW_three`, the representation step 1, is
proved). Those are the next phase of brick 7, not a wiring detail. -/
theorem IterState.exists_complete_sched_state
    {B : ℕ} {s₀ : ℕ} {ss' : List ℕ} (hlen : ss'.length = B + s₀ + 2)
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund) :
    ∃ G', Relation.ReflTransGen IterState.AnyStep
        (IterState.initial (schedTree B (s₀ :: ss')) fund hfund
          (schedTree_memW hlen) (schedTab B (s₀ :: ss'))
          (fun q n hat h0 => schedTab_spec hlen hfund hat h0)) G' ∧
      G'.play.Complete ∧ G'.Inv ∧ G'.build.pending = ∅ ∧
      G'.strong.StrongInvariant ∧ G'.region.Exact G'.fund := by
  have hG₀inv := IterState.initial_inv (schedTree B (s₀ :: ss')) fund hfund
    (schedTree_memW hlen) (schedTab B (s₀ :: ss'))
    (fun q n hat h0 => schedTab_spec hlen hfund hat h0)
  have hG₀closed := IterState.lexClosed_initial (schedTree B (s₀ :: ss'))
    fund hfund (schedTree_memW hlen) (schedTab B (s₀ :: ss'))
    (fun q n hat h0 => schedTab_spec hlen hfund hat h0)
  have hplus₀ := IterState.schedInvPlus_initial hlen hfund (schedTree_memW hlen)
  obtain ⟨G', hchain, hcomp, hG'⟩ :=
    IterState.exists_chain_to_complete_of_schedPlus hlen _ hG₀inv hG₀closed hplus₀
  obtain ⟨hpend, hSI, hExact⟩ := IterState.complete_collapse hG' hcomp
  exact ⟨G', hchain, hcomp, hG', hpend, hSI, hExact⟩

end SchedAssembly

end Erdos592
