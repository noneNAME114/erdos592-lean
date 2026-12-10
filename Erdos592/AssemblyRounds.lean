/-
Erdos592/AssemblyRounds.lean — E3 focus round 11 and the E3 leaf rounds.

Split out of `Erdos592/Assembly.lean` on 2026-12-10: the single Assembly.lean
file (43,217 lines) had grown past the VM's memory ceiling for one `lake
build` elaboration (Lean killed with exit 137 at the E3EleventhRound table
theorem, twice at the same point). The split is purely organisational — no
statement changes, no new declarations, no reordering. Contents, in order:
`E3EleventhRound` (focus round 11), `E3TwelfthRound` … (leaf rounds; the
round theorems `bfsLeafRound_*`). Leaf-round stages C (step lemmas, the
`E3*NineteenthRound` sections) and D (round theorems) land here; stages A
(API) and B (designation) land in `Erdos592/Assembly.lean`.
-/

import Erdos592.Assembly
import Erdos592.AssemblyBfsOrder
import Erdos592.AssemblyBfsOrderLeaf
import Erdos592.AssemblyBfsOrderLeaf2
import Erdos592.AssemblyBfsOrderLeaf3
import Erdos592.AssemblyBfsOrderLeaf4
import Erdos592.AssemblySteps

open Ordinal Erdos592

namespace Erdos592

section E3EleventhRound

/-- The focus step at `[1, 6]` after round 10: the mirror of
`bfsStepFocusTableAt_of_e3Tree_one_five` for the seventh leaf list of
group `1`, under BFS designation. The state `G` is the post-round-10
state (created `{[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5]}`, next slot `6` at `[1]`,
quota positive at `[1]`); room is
`bound + 1 < (e3TripleNodeOneSix t ht).children.length` (`33`
on tree `0`), which holds at tree `0`'s turn in round 11
(bound 31 against `C = 33`). -/
theorem bfsStepFocusTableAt_of_e3Tree_one_six
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3) (ht : t.val < 1)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5]})
    (hns : (G.trees t).build.nextSlot [1] = 6)
    (hquota : 0 < (G.trees t).build.quota [1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 6])
    (htab : (G.trees t).tab [1, 6] = some (e3TripleDatumOneSix t ht))
    (hat : (G.trees t).region.tree.atPath [1, 6] = some (e3TripleNodeOneSix t ht))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeOneSix t ht).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeOneSix t ht).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [1] (sigmaGenData T.σ G t (e3TripleDatumOneSix t ht)) Tp
          (e3TripleNodeOneSix t ht) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumOneSix t ht).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumOneSix t ht).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumOneSix t ht).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumOneSix t ht).pos.1 = e3TripleNodeOneSix t ht :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeOneSix t ht).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeOneSix t ht).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumOneSix t ht) with hFdef
  have hgen : T.genData G t [t.val, 1, 6] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_one_six hTtab t ht
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeOneSix t ht := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumOneSix t ht).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeOneSix t ht).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeOneSix t ht) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeOneSix t ht).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumOneSix t ht } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumOneSix t ht := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumOneSix t ht).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumOneSix t ht).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumOneSix t ht).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumOneSix t ht).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeOneSix t ht) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeOneSix t ht) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [1] F Tp (e3TripleNodeOneSix t ht) Xi Xj =
      (G.trees t).step [1] (e3TripleDatumOneSix t ht) Tp₂
        (e3TripleNodeOneSix t ht) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[1], [t.val, 1, 6], F, Tp, e3TripleNodeOneSix t ht, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[1], e3TripleDatumOneSix t ht, Tp₂, e3TripleNodeOneSix t ht, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- The focus step at `[1, 5]` after round 10: the ten-create version of
`bfsStepFocusTableAt_of_e3Tree_one_five` for the sixth leaf list of
group `1`, under BFS designation. The state `G` is the post-round-10
state (created `{[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4]}`, next slot `5` at `[1]`,
quota positive at `[1]`); room is
`bound + 1 < (e3TripleNodeOneFive t ht).children.length` (`29, 34`
on trees `0, 1`), which holds at tree `1`'s turn in round 11
(bound 32 against `C = 34`). -/
theorem bfsStepFocusTableAt_of_e3Tree_one_five_ten
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3) (ht : t.val < 2)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4]})
    (hns : (G.trees t).build.nextSlot [1] = 5)
    (hquota : 0 < (G.trees t).build.quota [1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 5])
    (htab : (G.trees t).tab [1, 5] = some (e3TripleDatumOneFive t ht))
    (hat : (G.trees t).region.tree.atPath [1, 5] = some (e3TripleNodeOneFive t ht))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeOneFive t ht).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeOneFive t ht).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [1] (sigmaGenData T.σ G t (e3TripleDatumOneFive t ht)) Tp
          (e3TripleNodeOneFive t ht) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumOneFive t ht).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumOneFive t ht).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumOneFive t ht).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumOneFive t ht).pos.1 = e3TripleNodeOneFive t ht :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeOneFive t ht).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeOneFive t ht).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumOneFive t ht) with hFdef
  have hgen : T.genData G t [t.val, 1, 5] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_one_five hTtab t ht
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeOneFive t ht := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumOneFive t ht).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeOneFive t ht).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeOneFive t ht) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeOneFive t ht).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumOneFive t ht } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumOneFive t ht := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumOneFive t ht).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumOneFive t ht).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumOneFive t ht).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumOneFive t ht).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeOneFive t ht) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeOneFive t ht) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [1] F Tp (e3TripleNodeOneFive t ht) Xi Xj =
      (G.trees t).step [1] (e3TripleDatumOneFive t ht) Tp₂
        (e3TripleNodeOneFive t ht) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[1], [t.val, 1, 5], F, Tp, e3TripleNodeOneFive t ht, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[1], e3TripleDatumOneFive t ht, Tp₂, e3TripleNodeOneFive t ht, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

/-- The focus step at `[1, 4]` after round 10: the ten-create version of
`bfsStepFocusTableAt_of_e3Tree_one_four_nine` for the fifth leaf list of
group `1`, under BFS designation. The state `G` is the post-round-10
state (created `{[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3]}`, next slot `4` at `[1]`,
quota positive at `[1]`); room is
`bound + 1 < (e3TripleNodeOneFour t).children.length` (`28, 30, 32`
on trees `0, 1, 2`), which holds at tree `2`'s turn in round 11
(bound 30 against `C = 32`). -/
theorem bfsStepFocusTableAt_of_e3Tree_one_four_ten
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting)
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3]})
    (hns : (G.trees t).build.nextSlot [1] = 4)
    (hquota : 0 < (G.trees t).build.quota [1])
    (hdes : (G.trees t).build.IsBfsDesignated [1, 4])
    (htab : (G.trees t).tab [1, 4] = some (e3TripleDatumOneFour t))
    (hat : (G.trees t).region.tree.atPath [1, 4] = some (e3TripleNodeOneFour t))
    (hroom : (G.trees t).strong.bound + 1 < (e3TripleNodeOneFour t).children.length)
    (hfundt : (G.trees t).fund = fund) :
    ∃ (Tp : FocusStep) (hT : Tp.IsLegal G.bound) (Xi Xj : Finset ℕ),
      Tp.label.commonMax = (e3TripleNodeOneFour t).children.length - 1 ∧
      ThreeIterState.BfsStepFocusTableAt T G
        (G.stepFocus t [1] (sigmaGenData T.σ G t (e3TripleDatumOneFour t)) Tp
          (e3TripleNodeOneFour t) Xi Xj hG hT) t := by
  have hF₂bA : (e3TripleDatumOneFour t).boundA = 0 := schedDatum_boundA _ _ _ _
  have hF₂bB : (e3TripleDatumOneFour t).boundB = 0 := schedDatum_boundB _ _ _ _
  have hF₂legal : (e3TripleDatumOneFour t).Legal := schedDatum_legal _ _ _ _
  have hF₂pos : (e3TripleDatumOneFour t).pos.1 = e3TripleNodeOneFour t :=
    schedDatum_pos _ _ _ _
  have hnqlab : (e3TripleNodeOneFour t).label = 1 := label_levelOne _
  have hnq0 : (e3TripleNodeOneFour t).label ≠ 0 := by
    rw [hnqlab]
    exact one_ne_zero
  set F := sigmaGenData T.σ G t (e3TripleDatumOneFour t) with hFdef
  have hgen : T.genData G t [t.val, 1, 4] = some F := by
    rw [hFdef]
    exact SigmaGenTable.genData_e3TripleTab_one_four hTtab t
  have hFlegal : F.Legal := by
    rw [hFdef]
    exact sigmaGenData_legal_of_forced_empty T.σ G t _ rfl rfl
  have hFbA : F.boundA = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundA_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFbB : F.boundB = 0 := by
    rw [hFdef]
    exact sigmaGenData_boundB_eq_zero_of_boundRespecting hσ G t _ rfl
  have hFpos : F.pos.1 = e3TripleNodeOneFour t := by
    rw [hFdef, sigmaGenData_pos]
    exact hF₂pos
  have hFlab : F.label = (e3TripleDatumOneFour t).label :=
    sigmaGenData_label _ _ _ _
  have h10 : (e3TripleNodeOneFour t).label = (0 : Ordinal.{0}) + 1 := by
    rw [hnqlab, zero_add]
  have hmemW : MemW fund ((0 : Ordinal.{0}) + 1) (e3TripleNodeOneFour t) := by
    have h := memW_atPath (G.trees t).htree hat
    rw [h10, hfundt] at h
    exact h
  have hroomF : (G.trees t).strong.bound + F.boundA + F.boundB + 1 <
      (e3TripleNodeOneFour t).children.length := by
    rw [hFbA, hFbB]
    omega
  obtain ⟨Xi, Xj, Tp, hTpdata, hTpLegal, hTpExact, hTpMax, hTpDi, hTpDj⟩ :=
    exists_succStep_realizing hmemW F hFlegal (G.trees t).strong.bound hroomF
  have hT : Tp.IsLegal G.bound := by
    rw [← ThreeIterState.bound_eq G t]
    exact hTpLegal
  set Tp₂ := { Tp with data := e3TripleDatumOneFour t } with hTp₂def
  have hTp₂data : Tp₂.data = e3TripleDatumOneFour t := rfl
  have hTp₂lab : Tp₂.label = Tp.label := rfl
  have hcardA : F.cardA = (e3TripleDatumOneFour t).cardA := by
    rw [← FocusData.boundA_add_one, ← FocusData.boundA_add_one, hFbA, hF₂bA]
  have hcardB : F.cardB = (e3TripleDatumOneFour t).cardB := by
    rw [← FocusData.boundB_add_one, ← FocusData.boundB_add_one, hFbB, hF₂bB]
  have hF₂Fi : (e3TripleDatumOneFour t).Fi = ∅ := rfl
  have hF₂Fj : (e3TripleDatumOneFour t).Fj = ∅ := rfl
  have hTp₂legal : Tp₂.IsLegal (G.trees t).strong.bound := by
    obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := hTpLegal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hTp₂lab, hTp₂data, hcI, hTpdata]
      exact hcardA
    · rw [hTp₂lab, hTp₂data, hcJ, hTpdata]
      exact hcardB
    · rw [hTp₂lab]
      exact hmax
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
    · rw [hTp₂lab]
      exact hsep
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · intro x hx y hy _
      rw [hTp₂data, hF₂Fj] at hx
      simp at hx
  have hTp₂exact : Tp₂.Exact (G.trees t).strong.bound := by
    obtain ⟨hφi, hφj, hfI, hfJ⟩ := hTpExact
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hTp₂data, hF₂Fi] at hx
      simp at hx
    · intro y hy
      rw [hTp₂data, hF₂Fj] at hy
      simp at hy
    · rw [hTp₂lab]
      exact hfI
    · rw [hTp₂lab]
      exact hfJ
  have hΔi : (↑Tp₂.label.Δi : Set ℕ) =
      deltaLabel (G.trees t).fund Xi (e3TripleNodeOneFour t) := by
    rw [hTp₂lab, hTpDi]
    exact (deltaLabel_of_label_succ h10).symm
  have hΔj : (↑Tp₂.label.Δj : Set ℕ) =
      deltaLabel (G.trees t).fund Xj (e3TripleNodeOneFour t) := by
    rw [hTp₂lab, hTpDj]
    exact (deltaLabel_of_label_succ h10).symm
  have hpos : Tp.data.pos.1 = Tp₂.data.pos.1 := by
    rw [hTpdata, hTp₂data, hFpos, hF₂pos]
  have hTplab : Tp.label = Tp₂.label := hTp₂lab.symm
  have hstep_eq : (G.trees t).step [1] F Tp (e3TripleNodeOneFour t) Xi Xj =
      (G.trees t).step [1] (e3TripleDatumOneFour t) Tp₂
        (e3TripleNodeOneFour t) Xi Xj := by
    simp only [IterState.step, StrongPlay.extend, hpos, hTplab, hFlab]
  refine ⟨Tp, hT, Xi, Xj, hTpMax, ?_⟩
  refine ⟨[1], [t.val, 1, 4], F, Tp, e3TripleNodeOneFour t, Xi, Xj, hG, hT, hgen,
    hTpdata, ?_, rfl⟩
  refine ⟨[1], e3TripleDatumOneFour t, Tp₂, e3TripleNodeOneFour t, Xi, Xj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcreated]
    simp
  · exact hquota
  · rw [hns]
    exact hdes
  · rw [hns]
    exact htab
  · exact hF₂legal
  · rw [hns]
    exact hat
  · exact hnq0
  · exact hF₂pos
  · exact hTp₂data
  · exact hTp₂legal
  · exact hTp₂exact
  · exact hΔi
  · exact hΔj
  · exact hstep_eq

theorem bfsBalancedRound_eleven
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      G₃₃.bound = 33 ∧
      (G₃₃.trees 0).play.entries = [(1, 10), (1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33)] ∧
      ¬ G₃₃.Complete ∧
      (G₃₃.trees 0).build =
        ((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 0).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 0).children.length).create [1] [1, 4]
          (e3TripleNodeOneFour 0).children.length).create [1] [1, 5]
          (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6]
          (e3TripleNodeOneSix 0 (by decide)).children.length ∧
      (G₃₃.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6]} ∧
      (G₃₃.trees 0).build.nextSlot [] = 2 ∧
      (G₃₃.trees 0).build.quota [] = 0 ∧
      (G₃₃.trees 0).build.nextSlot [0] = 2 ∧
      (G₃₃.trees 0).build.quota [0] = 0 ∧
      (G₃₃.trees 0).build.nextSlot [1] = 7 ∧
      (G₃₃.trees 0).build.quota [1] = 0 ∧
      (G₃₃.trees 1).build =
        ((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 1).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 1).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 1).children.length).create [1] [1, 4]
          (e3TripleNodeOneFour 1).children.length).create [1] [1, 5]
          (e3TripleNodeOneFive 1 (by decide)).children.length ∧
      (G₃₃.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5]} ∧
      (G₃₃.trees 1).build.nextSlot [] = 2 ∧
      (G₃₃.trees 1).build.quota [] = 0 ∧
      (G₃₃.trees 1).build.nextSlot [0] = 3 ∧
      (G₃₃.trees 1).build.quota [0] = 0 ∧
      (G₃₃.trees 1).build.nextSlot [1] = 6 ∧
      (G₃₃.trees 1).build.quota [1] = 0 ∧
      (G₃₃.trees 2).build =
        ((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3]
          (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 2).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 2).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 2).children.length).create [1] [1, 4]
          (e3TripleNodeOneFour 2).children.length ∧
      (G₃₃.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4]} ∧
      (G₃₃.trees 2).build.nextSlot [] = 2 ∧
      (G₃₃.trees 2).build.quota [] = 0 ∧
      (G₃₃.trees 2).build.nextSlot [0] = 4 ∧
      (G₃₃.trees 2).build.quota [0] = 0 ∧
      (G₃₃.trees 2).build.nextSlot [1] = 5 ∧
      (G₃₃.trees 2).build.quota [1] = 0 ∧
      (G₃₃.trees 0).tab [1, 6] = some (e3TripleDatumOneSix 0 (by decide)) ∧
      (G₃₃.trees 0).region.tree.atPath [1, 6] = some (e3TripleNodeOneSix 0 (by decide)) ∧
      (G₃₃.trees 0).tab [1, 5] = some (e3TripleDatumOneFive 0 (by decide)) ∧
      (G₃₃.trees 0).region.tree.atPath [1, 5] = some (e3TripleNodeOneFive 0 (by decide)) ∧
      (G₃₃.trees 1).tab [1, 5] = some (e3TripleDatumOneFive 1 (by decide)) ∧
      (G₃₃.trees 1).region.tree.atPath [1, 5] = some (e3TripleNodeOneFive 1 (by decide)) ∧
      ∀ t : Fin 3,
        (G₃₃.trees t).tab [1, 4] = some (e3TripleDatumOneFour t) ∧
        (G₃₃.trees t).region.tree.atPath [1, 4] = some (e3TripleNodeOneFour t) ∧
        (G₃₃.trees t).fund = fund ∧
        (G₃₃.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, hround₁, hround₂, hround₃, hround₄, hround₅,
      hround₆, hround₇, hround₈, hround₉, hround₁₀, hb₃₀, hent₃₀, _, hb₃₀₀, hcr₃₀₀, hnsR₃₀₀, hqR₃₀₀, hns0₃₀₀, hq0₃₀₀,
      hns1₃₀₀, hq1₃₀₀, hb₃₀₁, hcr₃₀₁, hnsR₃₀₁, hqR₃₀₁, hns0₃₀₁, hq0₃₀₁, hns1₃₀₁,
      hq1₃₀₁, hb₃₀₂, hcr₃₀₂, hnsR₃₀₂, hqR₃₀₂, hns0₃₀₂, hq0₃₀₂, hns1₃₀₂, hq1₃₀₂,
      _, _, _, _, hpost₃₀⟩ :=
    bfsBalancedRound_ten hfund hTtab hσ
  have hround₁₀' := hround₁₀
  have hround₉' := hround₉
  have hround₈' := hround₈
  have hround₇' := hround₇
  have hround₆' := hround₆
  have hround₅' := hround₅
  have hround₄' := hround₄
  have hround₃' := hround₃
  have hround₂' := hround₂
  have hround₁' := hround₁
  obtain ⟨t₁, _, _, U₁, U₂, _, _, _, _, _, hstep₁, hstep₂, hstep₃⟩ := hround₁
  have hU₂ : U₂ = U₁ := hstep₂.1
  have hT₁ : T₁ = U₂ := hstep₃.1
  rcases hstep₁ with ⟨hU₁T, -⟩ | hleaf₁
  · have hT₁tab : T₁.tab = e3TripleTab := by
      rw [hT₁, hU₂, hU₁T]
      exact hTtab
    have hT₁σ : T₁.σ.BoundRespecting := by
      rw [hT₁, hU₂, hU₁T]
      exact hσ
    have hG₃₀ : G₃₀.ThreeInv := ThreeIterState.bfsBalancedRound_threeInv hround₁₀'
    -- Post-round-10 preservation helpers (needed by steps 1, 2 and 3, whose
    -- positions are not all in round 10's conclusion).
    have htabG₃₀ : ∀ t : Fin 3,
        (G₃₀.trees t).tab = ((bfsTripleInitial fund hfund).trees t).tab := by
      intro t
      rw [ThreeIterState.bfsBalancedRound_tab hround₁₀',
        ThreeIterState.bfsBalancedRound_tab hround₉',
        ThreeIterState.bfsBalancedRound_tab hround₈',
        ThreeIterState.bfsBalancedRound_tab hround₇',
        ThreeIterState.bfsBalancedRound_tab hround₆',
        ThreeIterState.bfsBalancedRound_tab hround₅',
        ThreeIterState.bfsBalancedRound_tab hround₄',
        ThreeIterState.bfsBalancedRound_tab hround₃',
        ThreeIterState.bfsBalancedRound_tab hround₂',
        ThreeIterState.balancedRound_tab hround₁']
    have htreeG₃₀ : ∀ t : Fin 3,
        (G₃₀.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      exact (hpost₃₀ t).2.2.2
    have hfG₃₀ : ∀ t : Fin 3,
        (G₃₀.trees t).fund = ((bfsTripleInitial fund hfund).trees t).fund := by
      intro t
      rw [(hpost₃₀ t).2.2.1]
      exact (bfsTripleInitial_trees_fund hfund t).symm
    -- Step 1: tree 2 at `[1, 4]` (bound 30, room `31 < 32`, `commonMax 31`).
    have hq₂ : 0 < (G₃₀.trees 2).build.quota [1] := by
      rw [hq1₃₀₂]
      decide
    have hdes₂ : (G₃₀.trees 2).build.IsBfsDesignated [1, 4] := by
      rw [hb₃₀₂]
      exact BuildState.isBfsDesignated_one_four_of_ten_creates
        ((2 : Fin 3).val + 2) (7 - (2 : Fin 3).val)
        (e3TripleNodeZeroZero 2).children.length
        (e3TripleNodeZeroOne 2).children.length
        (e3TripleNodeZeroTwo 2 (by decide)).children.length
        (e3TripleNodeZeroThree 2 (by decide)).children.length
        (e3TripleNodeOneZero 2).children.length
        (e3TripleNodeOneOne 2).children.length
        (e3TripleNodeOneTwo 2).children.length
        (e3TripleNodeOneThree 2).children.length (by decide) (by decide)
        (bfsTripleInitial_trees_created hfund 2)
        (bfsTripleInitial_trees_nextSlot hfund 2)
        (bfsTripleInitial_trees_quota hfund 2)
    have htab₂ : (G₃₀.trees 2).tab [1, 4] = some (e3TripleDatumOneFour 2) := by
      rw [htabG₃₀ 2]
      exact bfsTripleInitial_trees_tab_one_four hfund 2
    have hat₂ : (G₃₀.trees 2).region.tree.atPath [1, 4] =
        some (e3TripleNodeOneFour 2) := by
      rw [htreeG₃₀ 2]
      exact bfsTripleInitial_trees_atPath_one_four hfund 2
    have hf₂ : (G₃₀.trees 2).fund = fund := by
      rw [hfG₃₀ 2]
      exact bfsTripleInitial_trees_fund hfund 2
    have hroom₂ : (G₃₀.trees 2).strong.bound + 1 <
        (e3TripleNodeOneFour 2).children.length := by
      have hbb : (G₃₀.trees 2).strong.bound = G₃₀.bound :=
        ThreeIterState.bound_eq G₃₀ 2
      rw [hbb, hb₃₀, e3TripleNodeOneFour_children_length_two]
      decide
    obtain ⟨Tp₂, hTs₂, Xi₂, Xj₂, hmax₂, hfs₂⟩ :=
      bfsStepFocusTableAt_of_e3Tree_one_four_ten hfund hT₁tab hT₁σ hG₃₀ 2
        hcr₃₀₂ hns1₃₀₂ hq₂ hdes₂ htab₂ hat₂ hroom₂ hf₂
    set G₃₁ := G₃₀.stepFocus 2 [1]
        (sigmaGenData T₁.σ G₃₀ 2 (e3TripleDatumOneFour 2)) Tp₂
        (e3TripleNodeOneFour 2) Xi₂ Xj₂ hG₃₀ hTs₂ with hG₃₁def
    have hG₃₁ : G₃₁.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₂
    have hb₃₁ : G₃₁.bound = 31 := by
      have h := ThreeIterState.stepFocus_bound G₃₀ 2 [1]
        (sigmaGenData T₁.σ G₃₀ 2 (e3TripleDatumOneFour 2)) Tp₂
        (e3TripleNodeOneFour 2) Xi₂ Xj₂ hG₃₀ hTs₂
      rw [hb₃₀, hmax₂, e3TripleNodeOneFour_children_length_two] at h
      exact h
    have hent₃₁ : (G₃₁.trees 0).play.entries =
        [(1, 10), (1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (2, 1), (1, 29)] := by
      rw [hG₃₁def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      exact hent₃₀
    -- Step 2: tree 0 at `[1, 6]` (bound 31, room `32 < 33`, `commonMax 32`).
    have hb₃₁₀ : (G₃₁.trees 0).build = (G₃₀.trees 0).build := by
      rw [hG₃₁def]
      exact ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)
    have hcr₃₁₀ : (G₃₁.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5]} := by
      rw [hb₃₁₀]
      exact hcr₃₀₀
    have hns₃₁₀ : (G₃₁.trees 0).build.nextSlot [1] = 6 := by
      rw [hb₃₁₀]
      exact hns1₃₀₀
    have hq₀ : 0 < (G₃₁.trees 0).build.quota [1] := by
      rw [hb₃₁₀]
      omega
    have hdes₀ : (G₃₁.trees 0).build.IsBfsDesignated [1, 6] := by
      rw [hb₃₁₀, hb₃₀₀]
      exact BuildState.isBfsDesignated_one_six_of_ten_creates
        ((0 : Fin 3).val + 2) (7 - (0 : Fin 3).val)
        (e3TripleNodeZeroZero 0).children.length
        (e3TripleNodeZeroOne 0).children.length
        (e3TripleNodeOneZero 0).children.length
        (e3TripleNodeOneOne 0).children.length
        (e3TripleNodeOneTwo 0).children.length
        (e3TripleNodeOneThree 0).children.length
        (e3TripleNodeOneFour 0).children.length
        (e3TripleNodeOneFive 0 (by decide)).children.length (by decide) (by decide)
        (bfsTripleInitial_trees_created hfund 0)
        (bfsTripleInitial_trees_nextSlot hfund 0)
        (bfsTripleInitial_trees_quota hfund 0)
    have htab₃₁₀ : (G₃₁.trees 0).tab [1, 6] = some (e3TripleDatumOneSix 0 (by decide)) := by
      have htab : (G₃₁.trees 0).tab = (G₃₀.trees 0).tab := by
        rw [hG₃₁def]
        exact ThreeIterState.stepFocus_tab_all G₃₀ 2 [1]
          (sigmaGenData T₁.σ G₃₀ 2 (e3TripleDatumOneFour 2)) Tp₂
          (e3TripleNodeOneFour 2) Xi₂ Xj₂ hG₃₀ hTs₂ 0
      rw [htab, htabG₃₀ 0]
      exact bfsTripleInitial_trees_tab_one_six hfund 0 (by decide)
    have htree₃₁₀ : (G₃₁.trees 0).region.tree = (G₃₀.trees 0).region.tree := by
      rw [hG₃₁def]
      exact ThreeIterState.stepFocus_region_tree G₃₀ 2 [1]
        (sigmaGenData T₁.σ G₃₀ 2 (e3TripleDatumOneFour 2)) Tp₂
        (e3TripleNodeOneFour 2) Xi₂ Xj₂ hG₃₀ hTs₂ 0
    have hat₃₁₀ : (G₃₁.trees 0).region.tree.atPath [1, 6] =
        some (e3TripleNodeOneSix 0 (by decide)) := by
      rw [htree₃₁₀, htreeG₃₀ 0]
      exact bfsTripleInitial_trees_atPath_one_six hfund 0 (by decide)
    have hf₃₁₀ : (G₃₁.trees 0).fund = fund := by
      have hf : (G₃₁.trees 0).fund = (G₃₀.trees 0).fund := by
        rw [hG₃₁def]
        exact ThreeIterState.stepFocus_fund G₃₀ 2 [1]
          (sigmaGenData T₁.σ G₃₀ 2 (e3TripleDatumOneFour 2)) Tp₂
          (e3TripleNodeOneFour 2) Xi₂ Xj₂ hG₃₀ hTs₂ 0
      rw [hf, hfG₃₀ 0]
      exact bfsTripleInitial_trees_fund hfund 0
    have hroom₀ : (G₃₁.trees 0).strong.bound + 1 <
        (e3TripleNodeOneSix 0 (by decide)).children.length := by
      have hbb : (G₃₁.trees 0).strong.bound = G₃₁.bound :=
        ThreeIterState.bound_eq G₃₁ 0
      rw [hbb, hb₃₁, e3TripleNodeOneSix_children_length_zero]
      decide
    obtain ⟨Tp₀, hTs₀, Xi₀, Xj₀, hmax₀, hfs₀⟩ :=
      bfsStepFocusTableAt_of_e3Tree_one_six hfund hT₁tab hT₁σ hG₃₁ 0 (by decide)
        hcr₃₁₀ hns₃₁₀ hq₀ hdes₀ htab₃₁₀ hat₃₁₀ hroom₀ hf₃₁₀
    set G₃₂ := G₃₁.stepFocus 0 [1]
        (sigmaGenData T₁.σ G₃₁ 0 (e3TripleDatumOneSix 0 (by decide))) Tp₀
        (e3TripleNodeOneSix 0 (by decide)) Xi₀ Xj₀ hG₃₁ hTs₀ with hG₃₂def
    have hG₃₂ : G₃₂.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₀
    have hb₃₂ : G₃₂.bound = 32 := by
      have h := ThreeIterState.stepFocus_bound G₃₁ 0 [1]
        (sigmaGenData T₁.σ G₃₁ 0 (e3TripleDatumOneSix 0 (by decide))) Tp₀
        (e3TripleNodeOneSix 0 (by decide)) Xi₀ Xj₀ hG₃₁ hTs₀
      rw [hb₃₁, hmax₀, e3TripleNodeOneSix_children_length_zero] at h
      exact h
    have hlab₃₁ : (G₃₁.trees 0).region.labelAt [1] = 2 := by
      have hat : (G₃₁.trees 0).region.tree.atPath [1] = some (e3TripleNodeOne 0) := by
        rw [htree₃₁₀, htreeG₃₀ 0]
        exact bfsTripleInitial_trees_atPath_one hfund 0
      rw [Region.labelAt_of_atPath hat]
      exact label_levelTwo _
    have hqval₃₁ : (G₃₁.trees 0).build.quota [1] = 1 := by
      rw [hb₃₁₀]
      exact hq1₃₀₀
    have hent₃₂ : (G₃₂.trees 0).play.entries =
        [(1, 10), (1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33)] := by
      rw [hG₃₂def]
      rw [ThreeIterState.stepFocus_play_entries_of_eq]
      show ledgerStep (G₃₁.trees 0).play.entries
          ((G₃₁.trees 0).region.labelAt [1])
          ((G₃₁.trees 0).build.quota [1] - 1)
          (e3TripleNodeOneSix 0 (by decide)).children.length
          ((sigmaGenData T₁.σ G₃₁ 0 (e3TripleDatumOneSix 0 (by decide))).label : Ordinal) =
        [(1, 10), (1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33)]
      rw [hent₃₁, hlab₃₁, hqval₃₁]
      have hchild : (e3TripleNodeOneSix (0 : Fin 3) (by decide)).children.length = 33 := by
        simpa using e3TripleNodeOneSix_children_length_zero
      have hFlab : (sigmaGenData T₁.σ G₃₁ 0 (e3TripleDatumOneSix 0 (by decide))).label = 1 := by
        rw [sigmaGenData_label]
        rfl
      rw [hchild, hFlab]
      simp [ledgerStep]
    -- Step 3: tree 1 at `[1, 5]` (bound 32, room `33 < 34`, `commonMax 33`).
    have hb₃₂₁ : (G₃₂.trees 1).build = (G₃₀.trees 1).build := by
      rw [hG₃₂def]
      rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      rw [hG₃₁def]
      rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have hcr₃₂₁ : (G₃₂.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4]} := by
      rw [hb₃₂₁]
      exact hcr₃₀₁
    have hns₃₂₁ : (G₃₂.trees 1).build.nextSlot [1] = 5 := by
      rw [hb₃₂₁]
      exact hns1₃₀₁
    have hq₁ : 0 < (G₃₂.trees 1).build.quota [1] := by
      rw [hb₃₂₁]
      omega
    have hdes₁ : (G₃₂.trees 1).build.IsBfsDesignated [1, 5] := by
      rw [hb₃₂₁, hb₃₀₁]
      exact BuildState.isBfsDesignated_one_five_of_ten_creates
        ((1 : Fin 3).val + 2) (7 - (1 : Fin 3).val)
        (e3TripleNodeZeroZero 1).children.length
        (e3TripleNodeZeroOne 1).children.length
        (e3TripleNodeZeroTwo 1 (by decide)).children.length
        (e3TripleNodeOneZero 1).children.length
        (e3TripleNodeOneOne 1).children.length
        (e3TripleNodeOneTwo 1).children.length
        (e3TripleNodeOneThree 1).children.length
        (e3TripleNodeOneFour 1).children.length (by decide) (by decide)
        (bfsTripleInitial_trees_created hfund 1)
        (bfsTripleInitial_trees_nextSlot hfund 1)
        (bfsTripleInitial_trees_quota hfund 1)
    have htab₃₂₁ : (G₃₂.trees 1).tab [1, 5] = some (e3TripleDatumOneFive 1 (by decide)) := by
      have htab : (G₃₂.trees 1).tab = (G₃₀.trees 1).tab := by
        rw [hG₃₂def]
        rw [ThreeIterState.stepFocus_tab_all G₃₁ 0 [1]
          (sigmaGenData T₁.σ G₃₁ 0 (e3TripleDatumOneSix 0 (by decide))) Tp₀
          (e3TripleNodeOneSix 0 (by decide)) Xi₀ Xj₀ hG₃₁ hTs₀ 1]
        rw [hG₃₁def]
        rw [ThreeIterState.stepFocus_tab_all G₃₀ 2 [1]
          (sigmaGenData T₁.σ G₃₀ 2 (e3TripleDatumOneFour 2)) Tp₂
          (e3TripleNodeOneFour 2) Xi₂ Xj₂ hG₃₀ hTs₂ 1]
      rw [htab, htabG₃₀ 1]
      exact bfsTripleInitial_trees_tab_one_five hfund 1 (by decide)
    have htree₃₂₁ : (G₃₂.trees 1).region.tree = (G₃₀.trees 1).region.tree := by
      rw [hG₃₂def]
      rw [ThreeIterState.stepFocus_region_tree G₃₁ 0 [1]
        (sigmaGenData T₁.σ G₃₁ 0 (e3TripleDatumOneSix 0 (by decide))) Tp₀
        (e3TripleNodeOneSix 0 (by decide)) Xi₀ Xj₀ hG₃₁ hTs₀ 1]
      rw [hG₃₁def]
      rw [ThreeIterState.stepFocus_region_tree G₃₀ 2 [1]
        (sigmaGenData T₁.σ G₃₀ 2 (e3TripleDatumOneFour 2)) Tp₂
        (e3TripleNodeOneFour 2) Xi₂ Xj₂ hG₃₀ hTs₂ 1]
    have hat₃₂₁ : (G₃₂.trees 1).region.tree.atPath [1, 5] =
        some (e3TripleNodeOneFive 1 (by decide)) := by
      rw [htree₃₂₁, htreeG₃₀ 1]
      exact bfsTripleInitial_trees_atPath_one_five hfund 1 (by decide)
    have hf₃₂₁ : (G₃₂.trees 1).fund = fund := by
      have hf : (G₃₂.trees 1).fund = (G₃₀.trees 1).fund := by
        rw [hG₃₂def]
        rw [ThreeIterState.stepFocus_fund G₃₁ 0 [1]
          (sigmaGenData T₁.σ G₃₁ 0 (e3TripleDatumOneSix 0 (by decide))) Tp₀
          (e3TripleNodeOneSix 0 (by decide)) Xi₀ Xj₀ hG₃₁ hTs₀ 1]
        rw [hG₃₁def]
        rw [ThreeIterState.stepFocus_fund G₃₀ 2 [1]
          (sigmaGenData T₁.σ G₃₀ 2 (e3TripleDatumOneFour 2)) Tp₂
          (e3TripleNodeOneFour 2) Xi₂ Xj₂ hG₃₀ hTs₂ 1]
      rw [hf, hfG₃₀ 1]
      exact bfsTripleInitial_trees_fund hfund 1
    have hroom₁ : (G₃₂.trees 1).strong.bound + 1 <
        (e3TripleNodeOneFive 1 (by decide)).children.length := by
      have hbb : (G₃₂.trees 1).strong.bound = G₃₂.bound :=
        ThreeIterState.bound_eq G₃₂ 1
      rw [hbb, hb₃₂, e3TripleNodeOneFive_children_length_one]
      decide
    obtain ⟨Tp₁, hTs₁, Xi₁, Xj₁, hmax₁, hfs₁⟩ :=
      bfsStepFocusTableAt_of_e3Tree_one_five_ten hfund hT₁tab hT₁σ hG₃₂ 1 (by decide)
        hcr₃₂₁ hns₃₂₁ hq₁ hdes₁ htab₃₂₁ hat₃₂₁ hroom₁ hf₃₂₁
    set G₃₃ := G₃₂.stepFocus 1 [1]
        (sigmaGenData T₁.σ G₃₂ 1 (e3TripleDatumOneFive 1 (by decide))) Tp₁
        (e3TripleNodeOneFive 1 (by decide)) Xi₁ Xj₁ hG₃₂ hTs₁ with hG₃₃def
    have hG₃₃ : G₃₃.ThreeInv := ThreeIterState.bfsStepFocusTableAt_threeInv hfs₁
    have hb₃₃ : G₃₃.bound = 33 := by
      have h := ThreeIterState.stepFocus_bound G₃₂ 1 [1]
        (sigmaGenData T₁.σ G₃₂ 1 (e3TripleDatumOneFive 1 (by decide))) Tp₁
        (e3TripleNodeOneFive 1 (by decide)) Xi₁ Xj₁ hG₃₂ hTs₁
      rw [hb₃₂, hmax₁, e3TripleNodeOneFive_children_length_one] at h
      exact h
    have hent₃₃ : (G₃₃.trees 0).play.entries =
        [(1, 10), (1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33)] := by
      rw [hG₃₃def]
      rw [ThreeIterState.stepFocus_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      exact hent₃₂
    have hentries₃₃ : (G₃₃.trees 0).play.entries =
        [(1, 10), (1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33)] := by
      exact hent₃₃
    -- Post-round-11 preservation facts.
    have htabG₃₃ : ∀ t : Fin 3,
        (G₃₃.trees t).tab = ((bfsTripleInitial fund hfund).trees t).tab := by
      intro t
      rw [hG₃₃def, ThreeIterState.stepFocus_tab_all, hG₃₂def,
        ThreeIterState.stepFocus_tab_all, hG₃₁def,
        ThreeIterState.stepFocus_tab_all, htabG₃₀ t]
    have htreeG₃₃ : ∀ t : Fin 3,
        (G₃₃.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      obtain ⟨_, _, _, htree₃₀⟩ := hpost₃₀ t
      rw [hG₃₃def, ThreeIterState.stepFocus_region_tree, hG₃₂def,
        ThreeIterState.stepFocus_region_tree, hG₃₁def,
        ThreeIterState.stepFocus_region_tree, htree₃₀]
    have hfG₃₃ : ∀ t : Fin 3,
        (G₃₃.trees t).fund = ((bfsTripleInitial fund hfund).trees t).fund := by
      intro t
      obtain ⟨_, _, hf₃₀, _⟩ := hpost₃₀ t
      rw [hG₃₃def, ThreeIterState.stepFocus_fund, hG₃₂def,
        ThreeIterState.stepFocus_fund, hG₃₁def,
        ThreeIterState.stepFocus_fund, bfsTripleInitial_trees_fund hfund t]
      exact hf₃₀
    have hpost₃₃ : ∀ t : Fin 3,
        (G₃₃.trees t).tab [1, 4] = some (e3TripleDatumOneFour t) ∧
        (G₃₃.trees t).region.tree.atPath [1, 4] = some (e3TripleNodeOneFour t) ∧
        (G₃₃.trees t).fund = fund ∧
        (G₃₃.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
      intro t
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [htabG₃₃ t]
        exact bfsTripleInitial_trees_tab_one_four hfund t
      · rw [htreeG₃₃ t]
        exact bfsTripleInitial_trees_atPath_one_four hfund t
      · rw [hfG₃₃ t]
        exact bfsTripleInitial_trees_fund hfund t
      · exact htreeG₃₃ t
    have htab15₀ : (G₃₃.trees 0).tab [1, 5] = some (e3TripleDatumOneFive 0 (by decide)) := by
      rw [htabG₃₃ 0]
      exact bfsTripleInitial_trees_tab_one_five hfund 0 (by decide)
    have hat15₀ : (G₃₃.trees 0).region.tree.atPath [1, 5] =
        some (e3TripleNodeOneFive 0 (by decide)) := by
      rw [htreeG₃₃ 0]
      exact bfsTripleInitial_trees_atPath_one_five hfund 0 (by decide)
    have htab15₁ : (G₃₃.trees 1).tab [1, 5] = some (e3TripleDatumOneFive 1 (by decide)) := by
      rw [htabG₃₃ 1]
      exact bfsTripleInitial_trees_tab_one_five hfund 1 (by decide)
    have hat15₁ : (G₃₃.trees 1).region.tree.atPath [1, 5] =
        some (e3TripleNodeOneFive 1 (by decide)) := by
      rw [htreeG₃₃ 1]
      exact bfsTripleInitial_trees_atPath_one_five hfund 1 (by decide)
    have htab16₀ : (G₃₃.trees 0).tab [1, 6] = some (e3TripleDatumOneSix 0 (by decide)) := by
      rw [htabG₃₃ 0]
      exact bfsTripleInitial_trees_tab_one_six hfund 0 (by decide)
    have hat16₀ : (G₃₃.trees 0).region.tree.atPath [1, 6] =
        some (e3TripleNodeOneSix 0 (by decide)) := by
      rw [htreeG₃₃ 0]
      exact bfsTripleInitial_trees_atPath_one_six hfund 0 (by decide)
    have hunf₃₃ : ¬ G₃₃.Complete := by
      intro hcomp
      have hunf : (G₃₃.trees 0).play.Unfinished :=
        ⟨(1, 33), by rw [hentries₃₃]; simp, by decide⟩
      exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
    -- Post-round-11 build facts, tree 0 (round-11 create at `[1, 6]`).
    have hb₃₃₀ : (G₃₃.trees 0).build =
        ((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 0).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 0).children.length).create [1] [1, 4]
          (e3TripleNodeOneFour 0).children.length).create [1] [1, 5]
          (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6]
          (e3TripleNodeOneSix 0 (by decide)).children.length := by
      have h1 : (G₃₃.trees 0).build = (G₃₂.trees 0).build := by
        rw [hG₃₃def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      have h2 : (G₃₂.trees 0).build =
          (G₃₁.trees 0).build.create [1] [1, 6]
            (e3TripleNodeOneSix 0 (by decide)).children.length := by
        rw [hG₃₂def]
        rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
          hns₃₁₀, List.cons_append, List.nil_append]
      have h3 : (G₃₁.trees 0).build = (G₃₀.trees 0).build := by
        rw [hG₃₁def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      rw [h1, h2, h3, hb₃₀₀]
    have hcr₃₃₀ : (G₃₃.trees 0).build.created =
        {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6]} := by
      rw [hb₃₃₀]
      ext x
      simp only [BuildState.create_mem_created,
        bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    have hnsR₃₃₀ : (G₃₃.trees 0).build.nextSlot [] = 2 := by
      show Nat.find (exists_missing_slot (G₃₃.trees 0).build []) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₃₃₀]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₃₃₀]
    have hqR₃₃₀ : (G₃₃.trees 0).build.quota [] = 0 := by
      rw [hb₃₃₀]
      have h2 := BuildState.create_quota_other
        (B := ((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 0).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 0).children.length).create [1] [1, 4]
          (e3TripleNodeOneFour 0).children.length).create [1] [1, 5]
          (e3TripleNodeOneFive 0 (by decide)).children.length))
        (p := [1]) (q := [1, 6]) (x := []) (qq := (e3TripleNodeOneSix 0 (by decide)).children.length)
        (by decide) (by decide)
      rw [h2, ← hb₃₀₀]
      exact hqR₃₀₀
    have hns0₃₃₀ : (G₃₃.trees 0).build.nextSlot [0] = 2 := by
      show Nat.find (exists_missing_slot (G₃₃.trees 0).build [0]) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₃₃₀]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₃₃₀]
    have hq0₃₃₀ : (G₃₃.trees 0).build.quota [0] = 0 := by
      rw [hb₃₃₀]
      have h1 := BuildState.create_quota_other
        (B := ((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 0).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 0).children.length).create [1] [1, 4]
          (e3TripleNodeOneFour 0).children.length).create [1] [1, 5]
          (e3TripleNodeOneFive 0 (by decide)).children.length))
        (p := [1]) (q := [1, 6]) (x := [0]) (qq := (e3TripleNodeOneSix 0 (by decide)).children.length)
        (by decide) (by decide)
      rw [h1, ← hb₃₀₀]
      omega
    have hns1₃₃₀ : (G₃₃.trees 0).build.nextSlot [1] = 7 := by
      show Nat.find (exists_missing_slot (G₃₃.trees 0).build [1]) = 7
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₃₃₀]
        decide
      · intro m hm
        have hm0123456 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
        rcases hm0123456 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₃₃₀]
    have hq1₃₃₀ : (G₃₃.trees 0).build.quota [1] = 0 := by
      rw [hb₃₃₀]
      have h1 := BuildState.create_quota_parent
        (B := ((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0]
          ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 0).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 0).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 0).children.length).create [1] [1, 4]
          (e3TripleNodeOneFour 0).children.length).create [1] [1, 5]
          (e3TripleNodeOneFive 0 (by decide)).children.length))
        (p := [1]) (q := [1, 6]) (qq := (e3TripleNodeOneSix 0 (by decide)).children.length)
        (by simp)
      rw [h1, ← hb₃₀₀]
      omega
    -- Post-round-11 build facts, tree 1 (round-11 create at `[1, 5]`).
    have hb₃₃₁ : (G₃₃.trees 1).build =
        ((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 1).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 1).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 1).children.length).create [1] [1, 4]
          (e3TripleNodeOneFour 1).children.length).create [1] [1, 5]
          (e3TripleNodeOneFive 1 (by decide)).children.length := by
      have h1 : (G₃₃.trees 1).build =
          (G₃₂.trees 1).build.create [1] [1, 5]
            (e3TripleNodeOneFive 1 (by decide)).children.length := by
        rw [hG₃₃def]
        rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
          hns₃₂₁, List.cons_append, List.nil_append]
      have h2 : (G₃₂.trees 1).build = (G₃₀.trees 1).build := by
        rw [hG₃₂def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
        rw [hG₃₁def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      rw [h1, h2, hb₃₀₁]
    have hcr₃₃₁ : (G₃₃.trees 1).build.created =
        {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5]} := by
      rw [hb₃₃₁]
      ext x
      simp only [BuildState.create_mem_created,
        bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    have hnsR₃₃₁ : (G₃₃.trees 1).build.nextSlot [] = 2 := by
      show Nat.find (exists_missing_slot (G₃₃.trees 1).build []) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₃₃₁]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₃₃₁]
    have hqR₃₃₁ : (G₃₃.trees 1).build.quota [] = 0 := by
      rw [hb₃₃₁]
      have h2 := BuildState.create_quota_other
        (B := ((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 1).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 1).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 1).children.length).create [1] [1, 4]
          (e3TripleNodeOneFour 1).children.length))
        (p := [1]) (q := [1, 5]) (x := []) (qq := (e3TripleNodeOneFive 1 (by decide)).children.length)
        (by decide) (by decide)
      rw [h2, ← hb₃₀₁]
      exact hqR₃₀₁
    have hns0₃₃₁ : (G₃₃.trees 1).build.nextSlot [0] = 3 := by
      show Nat.find (exists_missing_slot (G₃₃.trees 1).build [0]) = 3
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₃₃₁]
        decide
      · intro m hm
        have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases hm012 with rfl | rfl | rfl <;> simp [hcr₃₃₁]
    have hq0₃₃₁ : (G₃₃.trees 1).build.quota [0] = 0 := by
      rw [hb₃₃₁]
      have h1 := BuildState.create_quota_other
        (B := ((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 1).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 1).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 1).children.length).create [1] [1, 4]
          (e3TripleNodeOneFour 1).children.length))
        (p := [1]) (q := [1, 5]) (x := [0]) (qq := (e3TripleNodeOneFive 1 (by decide)).children.length)
        (by decide) (by decide)
      rw [h1, ← hb₃₀₁]
      omega
    have hns1₃₃₁ : (G₃₃.trees 1).build.nextSlot [1] = 6 := by
      show Nat.find (exists_missing_slot (G₃₃.trees 1).build [1]) = 6
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₃₃₁]
        decide
      · intro m hm
        have hm012345 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
        rcases hm012345 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₃₃₁]
    have hq1₃₃₁ : (G₃₃.trees 1).build.quota [1] = 0 := by
      rw [hb₃₃₁]
      have h1 := BuildState.create_quota_parent
        (B := ((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0]
          ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 1).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 1).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 1).children.length).create [1] [1, 4]
          (e3TripleNodeOneFour 1).children.length))
        (p := [1]) (q := [1, 5]) (qq := (e3TripleNodeOneFive 1 (by decide)).children.length)
        (by simp)
      rw [h1, ← hb₃₀₁]
      omega
    -- Post-round-11 build facts, tree 2 (round-11 create at `[1, 4]`).
    have hb₃₃₂ : (G₃₃.trees 2).build =
        ((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3]
          (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 2).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 2).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 2).children.length).create [1] [1, 4]
          (e3TripleNodeOneFour 2).children.length := by
      have h1 : (G₃₃.trees 2).build = (G₃₂.trees 2).build := by
        rw [hG₃₃def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      have h2 : (G₃₂.trees 2).build = (G₃₁.trees 2).build := by
        rw [hG₃₂def]
        rw [ThreeIterState.stepFocus_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      have h3 : (G₃₁.trees 2).build =
          (G₃₀.trees 2).build.create [1] [1, 4]
            (e3TripleNodeOneFour 2).children.length := by
        rw [hG₃₁def]
        rw [ThreeIterState.stepFocus_build_of_eq, IterState.step_build,
          hns1₃₀₂, List.cons_append, List.nil_append]
      rw [h1, h2, h3, hb₃₀₂]
    have hcr₃₃₂ : (G₃₃.trees 2).build.created =
        {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4]} := by
      rw [hb₃₃₂]
      ext x
      simp only [BuildState.create_mem_created,
        bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    have hnsR₃₃₂ : (G₃₃.trees 2).build.nextSlot [] = 2 := by
      show Nat.find (exists_missing_slot (G₃₃.trees 2).build []) = 2
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₃₃₂]
        decide
      · intro m hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp [hcr₃₃₂]
    have hqR₃₃₂ : (G₃₃.trees 2).build.quota [] = 0 := by
      rw [hb₃₃₂]
      have h2 := BuildState.create_quota_other
        (B := ((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3]
          (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 2).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 2).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 2).children.length))
        (p := [1]) (q := [1, 4]) (x := []) (qq := (e3TripleNodeOneFour 2).children.length)
        (by decide) (by decide)
      rw [h2, ← hb₃₀₂]
      exact hqR₃₀₂
    have hns0₃₃₂ : (G₃₃.trees 2).build.nextSlot [0] = 4 := by
      show Nat.find (exists_missing_slot (G₃₃.trees 2).build [0]) = 4
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₃₃₂]
        decide
      · intro m hm
        have hm0123 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hm0123 with rfl | rfl | rfl | rfl <;> simp [hcr₃₃₂]
    have hq0₃₃₂ : (G₃₃.trees 2).build.quota [0] = 0 := by
      rw [hb₃₃₂]
      have h1 := BuildState.create_quota_other
        (B := ((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3]
          (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 2).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 2).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 2).children.length))
        (p := [1]) (q := [1, 4]) (x := [0]) (qq := (e3TripleNodeOneFour 2).children.length)
        (by decide) (by decide)
      rw [h1, ← hb₃₀₂]
      omega
    have hns1₃₃₂ : (G₃₃.trees 2).build.nextSlot [1] = 5 := by
      show Nat.find (exists_missing_slot (G₃₃.trees 2).build [1]) = 5
      rw [Nat.find_eq_iff]
      constructor
      · rw [hcr₃₃₂]
        decide
      · intro m hm
        have hm01234 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
        rcases hm01234 with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₃₃₂]
    have hq1₃₃₂ : (G₃₃.trees 2).build.quota [1] = 0 := by
      rw [hb₃₃₂]
      have h1 := BuildState.create_quota_parent
        (B := ((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0]
          ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0]
          (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1]
          (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2]
          (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3]
          (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0]
          (e3TripleNodeOneZero 2).children.length).create [1] [1, 1]
          (e3TripleNodeOneOne 2).children.length).create [1] [1, 2]
          (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3]
          (e3TripleNodeOneThree 2).children.length))
        (p := [1]) (q := [1, 4]) (qq := (e3TripleNodeOneFour 2).children.length)
        (by simp)
      rw [h1, ← hb₃₀₂]
      omega
    exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, hround₁', hround₂, hround₃,
      hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, ⟨2, 0, 1, T₁, T₁, G₃₁, G₃₂, by decide, by decide, by decide,
        Or.inl ⟨rfl, hfs₂⟩, ⟨rfl, hfs₀⟩, ⟨rfl, hfs₁⟩⟩,
      hb₃₃, hentries₃₃, hunf₃₃,
      hb₃₃₀, hcr₃₃₀, hnsR₃₃₀, hqR₃₃₀, hns0₃₃₀, hq0₃₃₀, hns1₃₃₀, hq1₃₃₀,
      hb₃₃₁, hcr₃₃₁, hnsR₃₃₁, hqR₃₃₁, hns0₃₃₁, hq0₃₃₁, hns1₃₃₁, hq1₃₃₁,
      hb₃₃₂, hcr₃₃₂, hnsR₃₃₂, hqR₃₃₂, hns0₃₃₂, hq0₃₃₂, hns1₃₃₂, hq1₃₃₂,
      htab16₀, hat16₀, htab15₀, hat15₀, htab15₁, hat15₁, hpost₃₃⟩
  · -- Round 1's first step cannot be a leaf step: at the initial
    -- state the designated position `[0]` holds a level-two node
    -- (label `2`), not a leaf node (label `0`).
    obtain ⟨p, n, nq, hG, hfresh, hT', hleaf, -⟩ := hleaf₁
    obtain ⟨p₂, n₂, nq₂, hp₂, hq₂, hdes₂, hat₂, hnq₂, -⟩ := hleaf
    have hp0 : p₂ = [] := by
      have hc := bfsTripleInitial_trees_created hfund t₁
      rw [hc, Finset.mem_singleton] at hp₂
      exact hp₂
    have hns0 : ((bfsTripleInitial fund hfund).trees t₁).build.nextSlot [] = 0 :=
      bfsTripleInitial_trees_nextSlot hfund t₁
    rw [hp0, hns0, List.nil_append] at hat₂
    have hat0 := bfsTripleInitial_trees_atPath_zero hfund t₁
    have heq : nq₂ = e3TripleNode t₁ := Option.some.inj (hat₂.symm.trans hat0)
    have hlab : (e3TripleNode t₁).label = 0 := by
      rw [← heq]
      exact congrArg WTree.label hnq₂
    have hlab2 : (e3TripleNode t₁).label = 2 := label_levelTwo _
    rw [hlab] at hlab2
    exact absurd hlab2 two_ne_zero.symm

end E3EleventhRound

section E3TwelfthRound

/-- The leaf step at `[0, 0, 0]` on tree `0` after round 11: the first leaf step of the E3 family (round 12, `r = 11`), value `3 * 11 + 0 + 1 = 34`, parent `[0, 0]` created with positive quota and BFS-designated next slot `0`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_zero_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 0)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 0])
    (hat : (G.trees t).region.tree.atPath [0, 0, 0] =
      some (WTree.node 0 (some (3 * 11 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 11 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 11 + t.val + 1)
        (WTree.node 0 (some (3 * 11 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 11 + t.val + 1,
    WTree.node 0 (some (3 * 11 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 11 + t.val + 1,
      WTree.node 0 (some (3 * 11 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 0]` on tree `1` after round 11: the first leaf step of the E3 family (round 12, `r = 11`), value `3 * 11 + 1 + 1 = 35`, parent `[0, 0]` created with positive quota and BFS-designated next slot `0`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_zero_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 0)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 0])
    (hat : (G.trees t).region.tree.atPath [0, 0, 0] =
      some (WTree.node 0 (some (3 * 11 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 11 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 11 + t.val + 1)
        (WTree.node 0 (some (3 * 11 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 11 + t.val + 1,
    WTree.node 0 (some (3 * 11 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 11 + t.val + 1,
      WTree.node 0 (some (3 * 11 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 0]` on tree `2` after round 11: the first leaf step of the E3 family (round 12, `r = 11`), value `3 * 11 + 2 + 1 = 36`, parent `[0, 0]` created with positive quota and BFS-designated next slot `0`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_zero_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 0)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 0])
    (hat : (G.trees t).region.tree.atPath [0, 0, 0] =
      some (WTree.node 0 (some (3 * 11 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 11 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 11 + t.val + 1)
        (WTree.node 0 (some (3 * 11 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 11 + t.val + 1,
    WTree.node 0 (some (3 * 11 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 11 + t.val + 1,
      WTree.node 0 (some (3 * 11 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- Round 12: the first leaf round (`r = 11`). After the focus phase
(`bfsBalancedRound_eleven`), the three trees take leaf steps at
`[0, 0, 0]` in order `0, 1, 2` (values `34, 35, 36`; bounds `33 < 34`,
`34 < 35`, `35 < 36`), ending at bound `36`. The conclusion carries
the per-tree build equations (twelve creates), the updated
nextSlot/quota at `[0, 0]` (`1` / `C₂ - 1`), and the fund +
region-tree preservation block for the next round. -/
theorem bfsLeafRound_twelve
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      G₃₆.bound = 36 ∧
      (G₃₆.trees 0).play.entries = [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (1, 9), (0, 0)] ∧
      ¬ G₃₆.Complete ∧
      (G₃₆.trees 0).build =
        ((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0) ∧
      (G₃₆.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0]} ∧
      (G₃₆.trees 0).build.nextSlot [] = 2 ∧
      (G₃₆.trees 0).build.quota [] = 0 ∧
      (G₃₆.trees 0).build.nextSlot [0] = 2 ∧
      (G₃₆.trees 0).build.quota [0] = 0 ∧
      (G₃₆.trees 0).build.nextSlot [1] = 7 ∧
      (G₃₆.trees 0).build.quota [1] = 0 ∧
      (G₃₆.trees 0).build.nextSlot [0, 0] = 1 ∧
      (G₃₆.trees 0).build.quota [0, 0] = 9 ∧
      (G₃₆.trees 1).build =
        ((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0) ∧
      (G₃₆.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0]} ∧
      (G₃₆.trees 1).build.nextSlot [] = 2 ∧
      (G₃₆.trees 1).build.quota [] = 0 ∧
      (G₃₆.trees 1).build.nextSlot [0] = 3 ∧
      (G₃₆.trees 1).build.quota [0] = 0 ∧
      (G₃₆.trees 1).build.nextSlot [1] = 6 ∧
      (G₃₆.trees 1).build.quota [1] = 0 ∧
      (G₃₆.trees 1).build.nextSlot [0, 0] = 1 ∧
      (G₃₆.trees 1).build.quota [0, 0] = 7 ∧
      (G₃₆.trees 2).build =
        ((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0) ∧
      (G₃₆.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0]} ∧
      (G₃₆.trees 2).build.nextSlot [] = 2 ∧
      (G₃₆.trees 2).build.quota [] = 0 ∧
      (G₃₆.trees 2).build.nextSlot [0] = 4 ∧
      (G₃₆.trees 2).build.quota [0] = 0 ∧
      (G₃₆.trees 2).build.nextSlot [1] = 5 ∧
      (G₃₆.trees 2).build.quota [1] = 0 ∧
      (G₃₆.trees 2).build.nextSlot [0, 0] = 1 ∧
      (G₃₆.trees 2).build.quota [0, 0] = 8 ∧
      ∀ (t : Fin 3),
        (G₃₆.trees t).fund = fund ∧
        (G₃₆.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 11 gives the whole focus phase; the leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁,
      hb₃₃, hent₃₃, _, hb₃₃₀, hcr₃₃₀, hnsR₃₃₀, hqR₃₃₀, hns0₃₃₀, hq0₃₃₀, hns1₃₃₀, hq1₃₃₀,
      hb₃₃₁, hcr₃₃₁, hnsR₃₃₁, hqR₃₃₁, hns0₃₃₁, hq0₃₃₁, hns1₃₃₁, hq1₃₃₁,
      hb₃₃₂, hcr₃₃₂, hnsR₃₃₂, hqR₃₃₂, hns0₃₃₂, hq0₃₃₂, hns1₃₃₂, hq1₃₃₂,
      htab16₀, hat16₀, htab15₀, hat15₀, htab15₁, hat15₁, hpost₃₃⟩ :=
    bfsBalancedRound_eleven hfund hTtab hσ
  have hG₃₃ : G₃₃.ThreeInv := ThreeIterState.bfsBalancedRound_threeInv hround₁₁
  have htreeG₃₃ : ∀ t : Fin 3,
      (G₃₃.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₃₃ t).2.2.2
  have hq00₃₃₀ : (G₃₃.trees 0).build.quota [0, 0] = 10 := by
    rw [hb₃₃₀]
    have h1 : ((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length)).quota [0, 0] = (e3TripleNodeZeroZero 0).children.length :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length))
      (p := [0]) (q := [0, 1]) (x := [0, 0]) (qq := (e3TripleNodeZeroOne 0).children.length) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length))
      (p := [1]) (q := [1, 0]) (x := [0, 0]) (qq := (e3TripleNodeOneZero 0).children.length) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length))
      (p := [1]) (q := [1, 1]) (x := [0, 0]) (qq := (e3TripleNodeOneOne 0).children.length) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length))
      (p := [1]) (q := [1, 2]) (x := [0, 0]) (qq := (e3TripleNodeOneTwo 0).children.length) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length))
      (p := [1]) (q := [1, 3]) (x := [0, 0]) (qq := (e3TripleNodeOneThree 0).children.length) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length))
      (p := [1]) (q := [1, 4]) (x := [0, 0]) (qq := (e3TripleNodeOneFour 0).children.length) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length))
      (p := [1]) (q := [1, 5]) (x := [0, 0]) (qq := (e3TripleNodeOneFive 0 (by decide)).children.length) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length))
      (p := [1]) (q := [1, 6]) (x := [0, 0]) (qq := (e3TripleNodeOneSix 0 (by decide)).children.length) (by decide) (by decide)
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1, e3TripleNodeZeroZero_children_length_zero]
  have hns00₃₃₀ : (G₃₃.trees 0).build.nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot (G₃₃.trees 0).build [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₃₀]
      decide
    · intro m hm
      omega
  have hq00₃₃₁ : (G₃₃.trees 1).build.quota [0, 0] = 8 := by
    rw [hb₃₃₁]
    have h1 : ((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length)).quota [0, 0] = (e3TripleNodeZeroZero 1).children.length :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length))
      (p := [0]) (q := [0, 1]) (x := [0, 0]) (qq := (e3TripleNodeZeroOne 1).children.length) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length))
      (p := [0]) (q := [0, 2]) (x := [0, 0]) (qq := (e3TripleNodeZeroTwo 1 (by decide)).children.length) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length))
      (p := [1]) (q := [1, 0]) (x := [0, 0]) (qq := (e3TripleNodeOneZero 1).children.length) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length))
      (p := [1]) (q := [1, 1]) (x := [0, 0]) (qq := (e3TripleNodeOneOne 1).children.length) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length))
      (p := [1]) (q := [1, 2]) (x := [0, 0]) (qq := (e3TripleNodeOneTwo 1).children.length) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length))
      (p := [1]) (q := [1, 3]) (x := [0, 0]) (qq := (e3TripleNodeOneThree 1).children.length) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length))
      (p := [1]) (q := [1, 4]) (x := [0, 0]) (qq := (e3TripleNodeOneFour 1).children.length) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length))
      (p := [1]) (q := [1, 5]) (x := [0, 0]) (qq := (e3TripleNodeOneFive 1 (by decide)).children.length) (by decide) (by decide)
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1, e3TripleNodeZeroZero_children_length_one]
  have hns00₃₃₁ : (G₃₃.trees 1).build.nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot (G₃₃.trees 1).build [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₃₁]
      decide
    · intro m hm
      omega
  have hq00₃₃₂ : (G₃₃.trees 2).build.quota [0, 0] = 9 := by
    rw [hb₃₃₂]
    have h1 : ((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length)).quota [0, 0] = (e3TripleNodeZeroZero 2).children.length :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := (((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length))
      (p := [0]) (q := [0, 1]) (x := [0, 0]) (qq := (e3TripleNodeZeroOne 2).children.length) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := ((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length))
      (p := [0]) (q := [0, 2]) (x := [0, 0]) (qq := (e3TripleNodeZeroTwo 2 (by decide)).children.length) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := (((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length))
      (p := [0]) (q := [0, 3]) (x := [0, 0]) (qq := (e3TripleNodeZeroThree 2 (by decide)).children.length) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := ((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length))
      (p := [1]) (q := [1, 0]) (x := [0, 0]) (qq := (e3TripleNodeOneZero 2).children.length) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := (((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length))
      (p := [1]) (q := [1, 1]) (x := [0, 0]) (qq := (e3TripleNodeOneOne 2).children.length) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := ((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length))
      (p := [1]) (q := [1, 2]) (x := [0, 0]) (qq := (e3TripleNodeOneTwo 2).children.length) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := (((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length))
      (p := [1]) (q := [1, 3]) (x := [0, 0]) (qq := (e3TripleNodeOneThree 2).children.length) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := ((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length))
      (p := [1]) (q := [1, 4]) (x := [0, 0]) (qq := (e3TripleNodeOneFour 2).children.length) (by decide) (by decide)
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1, e3TripleNodeZeroZero_children_length_two]
  have hns00₃₃₂ : (G₃₃.trees 2).build.nextSlot [0, 0] = 0 := by
    show Nat.find (exists_missing_slot (G₃₃.trees 2).build [0, 0]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₃₂]
      decide
    · intro m hm
      omega
  -- Step 1: tree 0 at `[0, 0, 0]` (bound 33, value 34).
  have hlab00_0 : (G₃₃.trees 0).region.labelAt [0, 0] = 1 := by
    have hat : (G₃₃.trees 0).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 0) := by
      rw [htreeG₃₃ 0]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₃₃.trees 0).build.quota [0, 0] := by
    rw [hq00₃₃₀]
    decide
  have hdes_0 : (G₃₃.trees 0).build.IsBfsDesignated [0, 0, 0] := by
    rw [hb₃₃₀]
    exact BuildState.isBfsDesignated_zero_zero_zero_of_eleven_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat00_0 : (G₃₃.trees 0).region.tree.atPath [0, 0, 0] =
      some (WTree.node 0 (some (3 * 11 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₃₃ 0]
    exact bfsTripleInitial_trees_atPath_zero_zero_zero hfund 0
  have hfresh_0 : G₃₃.bound < 3 * 11 + (0 : Fin 3).val + 1 := by
    rw [hb₃₃]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_zero_zero_t0
    hG₃₃ 0 hcr₃₃₀ hns00₃₃₀ hq_0 hdes_0 hat00_0 hfresh_0
  set G₃₄ := G₃₃.stepLeaf 0 [0, 0] (3 * 11 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 11 + (0 : Fin 3).val + 1)) []) hG₃₃ hfresh_0 with hG₃₄def
  have hG₃₄ : G₃₄.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₃₄ : G₃₄.bound = 34 := by
    have h := ThreeIterState.stepLeaf_bound G₃₃ 0 [0, 0] (3 * 11 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 11 + (0 : Fin 3).val + 1)) []) hG₃₃ hfresh_0
    rw [hb₃₃] at h
    exact h
  have hent₃₄ : (G₃₄.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (1, 9), (0, 0)] := by
    rw [hG₃₄def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₃₃.trees 0).play.entries
        ((G₃₃.trees 0).region.labelAt [0, 0])
        ((G₃₃.trees 0).build.quota [0, 0] - 1) 0 0 =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (1, 9), (0, 0)]
    rw [hent₃₃, hlab00_0, hq00₃₃₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₃₄₁ : (G₃₄.trees 1).build = (G₃₃.trees 1).build := by
    rw [hG₃₄def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₃₄₁ : (G₃₄.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5]} := by
    rw [hb₃₄₁]
    exact hcr₃₃₁
  have htreeG₃₄ : ∀ t : Fin 3,
      (G₃₄.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₃₄def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₃₃ t
  have hq00₃₄₁ : (G₃₄.trees 1).build.quota [0, 0] = 8 := by
    rw [hb₃₄₁]
    exact hq00₃₃₁
  have hns00₃₄₁ : (G₃₄.trees 1).build.nextSlot [0, 0] = 0 := by
    rw [hb₃₄₁]
    exact hns00₃₃₁
  -- Step 2: tree 1 at `[0, 0, 0]` (bound 34, value 35).
  have hlab00_1 : (G₃₄.trees 1).region.labelAt [0, 0] = 1 := by
    have hat : (G₃₄.trees 1).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 1) := by
      rw [htreeG₃₄ 1]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₃₄.trees 1).build.quota [0, 0] := by
    rw [hq00₃₄₁]
    decide
  have hdes_1 : (G₃₄.trees 1).build.IsBfsDesignated [0, 0, 0] := by
    rw [hb₃₄₁, hb₃₃₁]
    exact BuildState.isBfsDesignated_zero_zero_zero_of_eleven_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat00_1 : (G₃₄.trees 1).region.tree.atPath [0, 0, 0] =
      some (WTree.node 0 (some (3 * 11 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₃₄ 1]
    exact bfsTripleInitial_trees_atPath_zero_zero_zero hfund 1
  have hfresh_1 : G₃₄.bound < 3 * 11 + (1 : Fin 3).val + 1 := by
    rw [hb₃₄]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_zero_zero_t1
    hG₃₄ 1 hcr₃₄₁ hns00₃₄₁ hq_1 hdes_1 hat00_1 hfresh_1
  set G₃₅ := G₃₄.stepLeaf 1 [0, 0] (3 * 11 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 11 + (1 : Fin 3).val + 1)) []) hG₃₄ hfresh_1 with hG₃₅def
  have hG₃₅ : G₃₅.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₃₅ : G₃₅.bound = 35 := by
    have h := ThreeIterState.stepLeaf_bound G₃₄ 1 [0, 0] (3 * 11 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 11 + (1 : Fin 3).val + 1)) []) hG₃₄ hfresh_1
    rw [hb₃₄] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₃₄₂ : (G₃₄.trees 2).build = (G₃₃.trees 2).build := by
    rw [hG₃₄def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₃₅₂ : (G₃₅.trees 2).build = (G₃₄.trees 2).build := by
    rw [hG₃₅def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₃₅₂ : (G₃₅.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4]} := by
    rw [hb₃₅₂, hb₃₄₂]
    exact hcr₃₃₂
  have htreeG₃₅ : ∀ t : Fin 3,
      (G₃₅.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₃₅def, ThreeIterState.stepLeaf_region_tree, hG₃₄def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₃₃ t
  have hq00₃₅₂ : (G₃₅.trees 2).build.quota [0, 0] = 9 := by
    rw [hb₃₅₂, hb₃₄₂]
    exact hq00₃₃₂
  have hns00₃₅₂ : (G₃₅.trees 2).build.nextSlot [0, 0] = 0 := by
    rw [hb₃₅₂, hb₃₄₂]
    exact hns00₃₃₂
  -- Step 3: tree 2 at `[0, 0, 0]` (bound 35, value 36).
  have hlab00_2 : (G₃₅.trees 2).region.labelAt [0, 0] = 1 := by
    have hat : (G₃₅.trees 2).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 2) := by
      rw [htreeG₃₅ 2]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₃₅.trees 2).build.quota [0, 0] := by
    rw [hq00₃₅₂]
    decide
  have hdes_2 : (G₃₅.trees 2).build.IsBfsDesignated [0, 0, 0] := by
    rw [hb₃₅₂, hb₃₄₂, hb₃₃₂]
    exact BuildState.isBfsDesignated_zero_zero_zero_of_eleven_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat00_2 : (G₃₅.trees 2).region.tree.atPath [0, 0, 0] =
      some (WTree.node 0 (some (3 * 11 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₃₅ 2]
    exact bfsTripleInitial_trees_atPath_zero_zero_zero hfund 2
  have hfresh_2 : G₃₅.bound < 3 * 11 + (2 : Fin 3).val + 1 := by
    rw [hb₃₅]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_zero_zero_t2
    hG₃₅ 2 hcr₃₅₂ hns00₃₅₂ hq_2 hdes_2 hat00_2 hfresh_2
  set G₃₆ := G₃₅.stepLeaf 2 [0, 0] (3 * 11 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 11 + (2 : Fin 3).val + 1)) []) hG₃₅ hfresh_2 with hG₃₆def
  have hG₃₆ : G₃₆.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₃₆ : G₃₆.bound = 36 := by
    have h := ThreeIterState.stepLeaf_bound G₃₅ 2 [0, 0] (3 * 11 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 11 + (2 : Fin 3).val + 1)) []) hG₃₅ hfresh_2
    rw [hb₃₅] at h
    exact h
  -- Post-round-12 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₃₆ : (G₃₆.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (1, 9), (0, 0)] := by
    rw [hG₃₆def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₃₅def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₃₄
  have hunf₃₆ : ¬ G₃₆.Complete := by
    intro hcomp
    have hunf : (G₃₆.trees 0).play.Unfinished :=
      ⟨(1, 9), by rw [hentries₃₆]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₃₆ : ∀ t : Fin 3,
      (G₃₆.trees t).fund = fund ∧
      (G₃₆.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₃₆def, ThreeIterState.stepLeaf_fund, hG₃₅def,
        ThreeIterState.stepLeaf_fund, hG₃₄def, ThreeIterState.stepLeaf_fund]
      exact (hpost₃₃ t).2.2.1
    · rw [hG₃₆def, ThreeIterState.stepLeaf_region_tree, hG₃₅def,
        ThreeIterState.stepLeaf_region_tree, hG₃₄def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₃₃ t).2.2.2
  -- Post-round-12 build facts, tree 0 (round-12 leaf create at `[0, 0, 0]`).
  have hb₃₆₀ : (G₃₆.trees 0).build =
      ((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0) := by
    have h1 : (G₃₆.trees 0).build = (G₃₅.trees 0).build := by
      rw [hG₃₆def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₃₅.trees 0).build = (G₃₄.trees 0).build := by
      rw [hG₃₅def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₃₄.trees 0).build =
        (G₃₃.trees 0).build.create [0, 0] [0, 0, 0] 0 := by
      rw [hG₃₄def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₃₃₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₃₃₀]
  have hcr₃₆₀ : (G₃₆.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0]} := by
    rw [hb₃₆₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₃₆₀ : (G₃₆.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₃₆.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₆₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₃₆₀]
  have hqR₃₆₀ : (G₃₆.trees 0).build.quota [] = 0 := by
    rw [hb₃₆₀, ← hb₃₃₀]
    have h2 := BuildState.create_quota_other
      (B := (G₃₃.trees 0).build) (p := [0, 0]) (q := [0, 0, 0]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₃₃₀
  have hns0₃₆₀ : (G₃₆.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₃₆.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₆₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₃₆₀]
  have hq0₃₆₀ : (G₃₆.trees 0).build.quota [0] = 0 := by
    rw [hb₃₆₀, ← hb₃₃₀]
    have h2 := BuildState.create_quota_other
      (B := (G₃₃.trees 0).build) (p := [0, 0]) (q := [0, 0, 0]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₃₃₀
  have hns1₃₆₀ : (G₃₆.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₃₆.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₆₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₃₆₀]
  have hq1₃₆₀ : (G₃₆.trees 0).build.quota [1] = 0 := by
    rw [hb₃₆₀, ← hb₃₃₀]
    have h2 := BuildState.create_quota_other
      (B := (G₃₃.trees 0).build) (p := [0, 0]) (q := [0, 0, 0]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₃₃₀
  have hns00₃₆₀ : (G₃₆.trees 0).build.nextSlot [0, 0] = 1 := by
    show Nat.find (exists_missing_slot (G₃₆.trees 0).build [0, 0]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₆₀]
      decide
    · intro m hm
      have hm0 : m = 0 := by omega
      rcases hm0 with rfl
      simp [hcr₃₆₀]
  have hq00₃₆₀ : (G₃₆.trees 0).build.quota [0, 0] = 9 := by
    rw [hb₃₆₀, ← hb₃₃₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₃₃.trees 0).build) (p := [0, 0]) (q := [0, 0, 0]) (qq := 0)
      (by decide)
    rw [h1, hq00₃₃₀]
  -- Post-round-12 build facts, tree 1 (round-12 leaf create at `[0, 0, 0]`).
  have hb₃₆₁ : (G₃₆.trees 1).build =
      ((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0) := by
    have h1 : (G₃₆.trees 1).build = (G₃₅.trees 1).build := by
      rw [hG₃₆def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₃₄.trees 1).build = (G₃₃.trees 1).build := by
      rw [hG₃₄def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₃₅.trees 1).build =
        (G₃₄.trees 1).build.create [0, 0] [0, 0, 0] 0 := by
      rw [hG₃₅def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₃₄₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₃₃₁]
  have hcr₃₆₁ : (G₃₆.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0]} := by
    rw [hb₃₆₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₃₆₁ : (G₃₆.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₃₆.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₆₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₃₆₁]
  have hqR₃₆₁ : (G₃₆.trees 1).build.quota [] = 0 := by
    rw [hb₃₆₁, ← hb₃₃₁]
    have h2 := BuildState.create_quota_other
      (B := (G₃₃.trees 1).build) (p := [0, 0]) (q := [0, 0, 0]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₃₃₁
  have hns0₃₆₁ : (G₃₆.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₃₆.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₆₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₃₆₁]
  have hq0₃₆₁ : (G₃₆.trees 1).build.quota [0] = 0 := by
    rw [hb₃₆₁, ← hb₃₃₁]
    have h2 := BuildState.create_quota_other
      (B := (G₃₃.trees 1).build) (p := [0, 0]) (q := [0, 0, 0]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₃₃₁
  have hns1₃₆₁ : (G₃₆.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₃₆.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₆₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₃₆₁]
  have hq1₃₆₁ : (G₃₆.trees 1).build.quota [1] = 0 := by
    rw [hb₃₆₁, ← hb₃₃₁]
    have h2 := BuildState.create_quota_other
      (B := (G₃₃.trees 1).build) (p := [0, 0]) (q := [0, 0, 0]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₃₃₁
  have hns00₃₆₁ : (G₃₆.trees 1).build.nextSlot [0, 0] = 1 := by
    show Nat.find (exists_missing_slot (G₃₆.trees 1).build [0, 0]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₆₁]
      decide
    · intro m hm
      have hm0 : m = 0 := by omega
      rcases hm0 with rfl
      simp [hcr₃₆₁]
  have hq00₃₆₁ : (G₃₆.trees 1).build.quota [0, 0] = 7 := by
    rw [hb₃₆₁, ← hb₃₃₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₃₃.trees 1).build) (p := [0, 0]) (q := [0, 0, 0]) (qq := 0)
      (by decide)
    rw [h1, hq00₃₃₁]
  -- Post-round-12 build facts, tree 2 (round-12 leaf create at `[0, 0, 0]`).
  have hb₃₆₂ : (G₃₆.trees 2).build =
      ((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0) := by
    have h2 : (G₃₅.trees 2).build = (G₃₄.trees 2).build := by
      rw [hG₃₅def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₃₄.trees 2).build = (G₃₃.trees 2).build := by
      rw [hG₃₄def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₃₆.trees 2).build =
        (G₃₅.trees 2).build.create [0, 0] [0, 0, 0] 0 := by
      rw [hG₃₆def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₃₅₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₃₃₂]
  have hcr₃₆₂ : (G₃₆.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0]} := by
    rw [hb₃₆₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₃₆₂ : (G₃₆.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₃₆.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₆₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₃₆₂]
  have hqR₃₆₂ : (G₃₆.trees 2).build.quota [] = 0 := by
    rw [hb₃₆₂, ← hb₃₃₂]
    have h2 := BuildState.create_quota_other
      (B := (G₃₃.trees 2).build) (p := [0, 0]) (q := [0, 0, 0]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₃₃₂
  have hns0₃₆₂ : (G₃₆.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₃₆.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₆₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₃₆₂]
  have hq0₃₆₂ : (G₃₆.trees 2).build.quota [0] = 0 := by
    rw [hb₃₆₂, ← hb₃₃₂]
    have h2 := BuildState.create_quota_other
      (B := (G₃₃.trees 2).build) (p := [0, 0]) (q := [0, 0, 0]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₃₃₂
  have hns1₃₆₂ : (G₃₆.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₃₆.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₆₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₃₆₂]
  have hq1₃₆₂ : (G₃₆.trees 2).build.quota [1] = 0 := by
    rw [hb₃₆₂, ← hb₃₃₂]
    have h2 := BuildState.create_quota_other
      (B := (G₃₃.trees 2).build) (p := [0, 0]) (q := [0, 0, 0]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₃₃₂
  have hns00₃₆₂ : (G₃₆.trees 2).build.nextSlot [0, 0] = 1 := by
    show Nat.find (exists_missing_slot (G₃₆.trees 2).build [0, 0]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₆₂]
      decide
    · intro m hm
      have hm0 : m = 0 := by omega
      rcases hm0 with rfl
      simp [hcr₃₆₂]
  have hq00₃₆₂ : (G₃₆.trees 2).build.quota [0, 0] = 8 := by
    rw [hb₃₆₂, ← hb₃₃₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₃₃.trees 2).build) (p := [0, 0]) (q := [0, 0, 0]) (qq := 0)
      (by decide)
    rw [h1, hq00₃₃₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁,
    ⟨0, 1, 2, G₃₄, G₃₅, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₃₆, hentries₃₆, hunf₃₆,
    hb₃₆₀, hcr₃₆₀, hnsR₃₆₀, hqR₃₆₀, hns0₃₆₀, hq0₃₆₀, hns1₃₆₀, hq1₃₆₀, hns00₃₆₀, hq00₃₆₀,
    hb₃₆₁, hcr₃₆₁, hnsR₃₆₁, hqR₃₆₁, hns0₃₆₁, hq0₃₆₁, hns1₃₆₁, hq1₃₆₁, hns00₃₆₁, hq00₃₆₁,
    hb₃₆₂, hcr₃₆₂, hnsR₃₆₂, hqR₃₆₂, hns0₃₆₂, hq0₃₆₂, hns1₃₆₂, hq1₃₆₂, hns00₃₆₂, hq00₃₆₂,
    hpost₃₆⟩

end E3TwelfthRound

section E3ThirteenthRound

/-- The leaf step at `[0, 0, 1]` on tree `0` after round 12: the second leaf step of the E3 family (round 13, `r = 12`), value `3 * 12 + 0 + 1 = 37`, parent `[0, 0]` created with positive quota and BFS-designated next slot `1`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_one_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 1)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 1])
    (hat : (G.trees t).region.tree.atPath [0, 0, 1] =
      some (WTree.node 0 (some (3 * 12 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 12 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 12 + t.val + 1)
        (WTree.node 0 (some (3 * 12 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 12 + t.val + 1,
    WTree.node 0 (some (3 * 12 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 12 + t.val + 1,
      WTree.node 0 (some (3 * 12 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 1]` on tree `1` after round 12: the second leaf step of the E3 family (round 13, `r = 12`), value `3 * 12 + 1 + 1 = 38`, parent `[0, 0]` created with positive quota and BFS-designated next slot `1`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_one_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 1)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 1])
    (hat : (G.trees t).region.tree.atPath [0, 0, 1] =
      some (WTree.node 0 (some (3 * 12 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 12 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 12 + t.val + 1)
        (WTree.node 0 (some (3 * 12 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 12 + t.val + 1,
    WTree.node 0 (some (3 * 12 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 12 + t.val + 1,
      WTree.node 0 (some (3 * 12 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 1]` on tree `2` after round 12: the second leaf step of the E3 family (round 13, `r = 12`), value `3 * 12 + 2 + 1 = 39`, parent `[0, 0]` created with positive quota and BFS-designated next slot `1`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_one_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 1)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 1])
    (hat : (G.trees t).region.tree.atPath [0, 0, 1] =
      some (WTree.node 0 (some (3 * 12 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 12 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 12 + t.val + 1)
        (WTree.node 0 (some (3 * 12 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 12 + t.val + 1,
    WTree.node 0 (some (3 * 12 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 12 + t.val + 1,
      WTree.node 0 (some (3 * 12 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- Round 13: the second leaf round (`r = 12`). After the first leaf
round (`bfsLeafRound_twelve`), the three trees take leaf steps at
`[0, 0, 1]` in order `0, 1, 2` (values `37, 38, 39`; bounds `36 < 37`,
`37 < 38`, `38 < 39`), ending at bound `39`. The conclusion carries
the per-tree build equations (thirteen creates), the updated
nextSlot/quota at `[0, 0]` (`2` / `C₂ - 2`), and the fund +
region-tree preservation block for the next round. -/
theorem bfsLeafRound_thirteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      G₃₉.bound = 39 ∧
      (G₃₉.trees 0).play.entries = [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (1, 8), (0, 0)] ∧
      ¬ G₃₉.Complete ∧
      (G₃₉.trees 0).build =
        ((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0 ∧
      (G₃₉.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1]} ∧
      (G₃₉.trees 0).build.nextSlot [] = 2 ∧
      (G₃₉.trees 0).build.quota [] = 0 ∧
      (G₃₉.trees 0).build.nextSlot [0] = 2 ∧
      (G₃₉.trees 0).build.quota [0] = 0 ∧
      (G₃₉.trees 0).build.nextSlot [1] = 7 ∧
      (G₃₉.trees 0).build.quota [1] = 0 ∧
      (G₃₉.trees 0).build.nextSlot [0, 0] = 2 ∧
      (G₃₉.trees 0).build.quota [0, 0] = 8 ∧
      (G₃₉.trees 1).build =
        ((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0 ∧
      (G₃₉.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1]} ∧
      (G₃₉.trees 1).build.nextSlot [] = 2 ∧
      (G₃₉.trees 1).build.quota [] = 0 ∧
      (G₃₉.trees 1).build.nextSlot [0] = 3 ∧
      (G₃₉.trees 1).build.quota [0] = 0 ∧
      (G₃₉.trees 1).build.nextSlot [1] = 6 ∧
      (G₃₉.trees 1).build.quota [1] = 0 ∧
      (G₃₉.trees 1).build.nextSlot [0, 0] = 2 ∧
      (G₃₉.trees 1).build.quota [0, 0] = 6 ∧
      (G₃₉.trees 2).build =
        ((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0 ∧
      (G₃₉.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1]} ∧
      (G₃₉.trees 2).build.nextSlot [] = 2 ∧
      (G₃₉.trees 2).build.quota [] = 0 ∧
      (G₃₉.trees 2).build.nextSlot [0] = 4 ∧
      (G₃₉.trees 2).build.quota [0] = 0 ∧
      (G₃₉.trees 2).build.nextSlot [1] = 5 ∧
      (G₃₉.trees 2).build.quota [1] = 0 ∧
      (G₃₉.trees 2).build.nextSlot [0, 0] = 2 ∧
      (G₃₉.trees 2).build.quota [0, 0] = 7 ∧
      ∀ (t : Fin 3),
        (G₃₉.trees t).fund = fund ∧
        (G₃₉.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 12 gives the focus phase plus the first leaf round; the second leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂,
      hb₃₆, hent₃₆, _, hb₃₆₀, hcr₃₆₀, hnsR₃₆₀, hqR₃₆₀, hns0₃₆₀, hq0₃₆₀, hns1₃₆₀, hq1₃₆₀, hns00₃₆₀, hq00₃₆₀,
      hb₃₆₁, hcr₃₆₁, hnsR₃₆₁, hqR₃₆₁, hns0₃₆₁, hq0₃₆₁, hns1₃₆₁, hq1₃₆₁, hns00₃₆₁, hq00₃₆₁,
      hb₃₆₂, hcr₃₆₂, hnsR₃₆₂, hqR₃₆₂, hns0₃₆₂, hq0₃₆₂, hns1₃₆₂, hq1₃₆₂, hns00₃₆₂, hq00₃₆₂,
      hpost₃₆⟩ :=
    bfsLeafRound_twelve hfund hTtab hσ
  have hG₃₆ : G₃₆.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₁₂
  have htreeG₃₆ : ∀ t : Fin 3,
      (G₃₆.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₃₆ t).2
  -- Step 1: tree 0 at `[0, 0, 1]` (bound 36, value 37).
  have hlab00_0 : (G₃₆.trees 0).region.labelAt [0, 0] = 1 := by
    have hat : (G₃₆.trees 0).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 0) := by
      rw [htreeG₃₆ 0]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₃₆.trees 0).build.quota [0, 0] := by
    rw [hq00₃₆₀]
    decide
  have hdes_0 : (G₃₆.trees 0).build.IsBfsDesignated [0, 0, 1] := by
    rw [hb₃₆₀]
    exact BuildState.isBfsDesignated_zero_zero_one_of_twelve_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat00_0 : (G₃₆.trees 0).region.tree.atPath [0, 0, 1] =
      some (WTree.node 0 (some (3 * 12 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₃₆ 0]
    exact bfsTripleInitial_trees_atPath_zero_zero_one hfund 0
  have hfresh_0 : G₃₆.bound < 3 * 12 + (0 : Fin 3).val + 1 := by
    rw [hb₃₆]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_zero_one_t0
    hG₃₆ 0 hcr₃₆₀ hns00₃₆₀ hq_0 hdes_0 hat00_0 hfresh_0
  set G₃₇ := G₃₆.stepLeaf 0 [0, 0] (3 * 12 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 12 + (0 : Fin 3).val + 1)) []) hG₃₆ hfresh_0 with hG₃₇def
  have hG₃₇ : G₃₇.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₃₇ : G₃₇.bound = 37 := by
    have h := ThreeIterState.stepLeaf_bound G₃₆ 0 [0, 0] (3 * 12 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 12 + (0 : Fin 3).val + 1)) []) hG₃₆ hfresh_0
    rw [hb₃₆] at h
    exact h
  have hent₃₇ : (G₃₇.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (1, 8), (0, 0)] := by
    rw [hG₃₇def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₃₆.trees 0).play.entries
        ((G₃₆.trees 0).region.labelAt [0, 0])
        ((G₃₆.trees 0).build.quota [0, 0] - 1) 0 0 =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (1, 8), (0, 0)]
    rw [hent₃₆, hlab00_0, hq00₃₆₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₃₇₁ : (G₃₇.trees 1).build = (G₃₆.trees 1).build := by
    rw [hG₃₇def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₃₇₁ : (G₃₇.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0]} := by
    rw [hb₃₇₁]
    exact hcr₃₆₁
  have htreeG₃₇ : ∀ t : Fin 3,
      (G₃₇.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₃₇def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₃₆ t
  have hq00₃₇₁ : (G₃₇.trees 1).build.quota [0, 0] = 7 := by
    rw [hb₃₇₁]
    exact hq00₃₆₁
  have hns00₃₇₁ : (G₃₇.trees 1).build.nextSlot [0, 0] = 1 := by
    rw [hb₃₇₁]
    exact hns00₃₆₁
  -- Step 2: tree 1 at `[0, 0, 1]` (bound 37, value 38).
  have hlab00_1 : (G₃₇.trees 1).region.labelAt [0, 0] = 1 := by
    have hat : (G₃₇.trees 1).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 1) := by
      rw [htreeG₃₇ 1]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₃₇.trees 1).build.quota [0, 0] := by
    rw [hq00₃₇₁]
    decide
  have hdes_1 : (G₃₇.trees 1).build.IsBfsDesignated [0, 0, 1] := by
    rw [hb₃₇₁, hb₃₆₁]
    exact BuildState.isBfsDesignated_zero_zero_one_of_twelve_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat00_1 : (G₃₇.trees 1).region.tree.atPath [0, 0, 1] =
      some (WTree.node 0 (some (3 * 12 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₃₇ 1]
    exact bfsTripleInitial_trees_atPath_zero_zero_one hfund 1
  have hfresh_1 : G₃₇.bound < 3 * 12 + (1 : Fin 3).val + 1 := by
    rw [hb₃₇]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_zero_one_t1
    hG₃₇ 1 hcr₃₇₁ hns00₃₇₁ hq_1 hdes_1 hat00_1 hfresh_1
  set G₃₈ := G₃₇.stepLeaf 1 [0, 0] (3 * 12 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 12 + (1 : Fin 3).val + 1)) []) hG₃₇ hfresh_1 with hG₃₈def
  have hG₃₈ : G₃₈.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₃₈ : G₃₈.bound = 38 := by
    have h := ThreeIterState.stepLeaf_bound G₃₇ 1 [0, 0] (3 * 12 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 12 + (1 : Fin 3).val + 1)) []) hG₃₇ hfresh_1
    rw [hb₃₇] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₃₇₂ : (G₃₇.trees 2).build = (G₃₆.trees 2).build := by
    rw [hG₃₇def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₃₈₂ : (G₃₈.trees 2).build = (G₃₇.trees 2).build := by
    rw [hG₃₈def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₃₈₂ : (G₃₈.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0]} := by
    rw [hb₃₈₂, hb₃₇₂]
    exact hcr₃₆₂
  have htreeG₃₈ : ∀ t : Fin 3,
      (G₃₈.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₃₈def, ThreeIterState.stepLeaf_region_tree, hG₃₇def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₃₆ t
  have hq00₃₈₂ : (G₃₈.trees 2).build.quota [0, 0] = 8 := by
    rw [hb₃₈₂, hb₃₇₂]
    exact hq00₃₆₂
  have hns00₃₈₂ : (G₃₈.trees 2).build.nextSlot [0, 0] = 1 := by
    rw [hb₃₈₂, hb₃₇₂]
    exact hns00₃₆₂
  -- Step 3: tree 2 at `[0, 0, 1]` (bound 38, value 39).
  have hlab00_2 : (G₃₈.trees 2).region.labelAt [0, 0] = 1 := by
    have hat : (G₃₈.trees 2).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 2) := by
      rw [htreeG₃₈ 2]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₃₈.trees 2).build.quota [0, 0] := by
    rw [hq00₃₈₂]
    decide
  have hdes_2 : (G₃₈.trees 2).build.IsBfsDesignated [0, 0, 1] := by
    rw [hb₃₈₂, hb₃₇₂, hb₃₆₂]
    exact BuildState.isBfsDesignated_zero_zero_one_of_twelve_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat00_2 : (G₃₈.trees 2).region.tree.atPath [0, 0, 1] =
      some (WTree.node 0 (some (3 * 12 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₃₈ 2]
    exact bfsTripleInitial_trees_atPath_zero_zero_one hfund 2
  have hfresh_2 : G₃₈.bound < 3 * 12 + (2 : Fin 3).val + 1 := by
    rw [hb₃₈]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_zero_one_t2
    hG₃₈ 2 hcr₃₈₂ hns00₃₈₂ hq_2 hdes_2 hat00_2 hfresh_2
  set G₃₉ := G₃₈.stepLeaf 2 [0, 0] (3 * 12 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 12 + (2 : Fin 3).val + 1)) []) hG₃₈ hfresh_2 with hG₃₉def
  have hG₃₉ : G₃₉.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₃₉ : G₃₉.bound = 39 := by
    have h := ThreeIterState.stepLeaf_bound G₃₈ 2 [0, 0] (3 * 12 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 12 + (2 : Fin 3).val + 1)) []) hG₃₈ hfresh_2
    rw [hb₃₈] at h
    exact h
  -- Post-round-13 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₃₉ : (G₃₉.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (1, 8), (0, 0)] := by
    rw [hG₃₉def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₃₈def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₃₇
  have hunf₃₉ : ¬ G₃₉.Complete := by
    intro hcomp
    have hunf : (G₃₉.trees 0).play.Unfinished :=
      ⟨(1, 8), by rw [hentries₃₉]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₃₉ : ∀ t : Fin 3,
      (G₃₉.trees t).fund = fund ∧
      (G₃₉.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₃₉def, ThreeIterState.stepLeaf_fund, hG₃₈def,
        ThreeIterState.stepLeaf_fund, hG₃₇def, ThreeIterState.stepLeaf_fund]
      exact (hpost₃₆ t).1
    · rw [hG₃₉def, ThreeIterState.stepLeaf_region_tree, hG₃₈def,
        ThreeIterState.stepLeaf_region_tree, hG₃₇def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₃₆ t).2
  -- Post-round-13 build facts, tree 0 (round-13 leaf create at `[0, 0, 1]`).
  have hb₃₉₀ : (G₃₉.trees 0).build =
      ((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0 := by
    have h1 : (G₃₉.trees 0).build = (G₃₈.trees 0).build := by
      rw [hG₃₉def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₃₈.trees 0).build = (G₃₇.trees 0).build := by
      rw [hG₃₈def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₃₇.trees 0).build =
        (G₃₆.trees 0).build.create [0, 0] [0, 0, 1] 0 := by
      rw [hG₃₇def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₃₆₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₃₆₀]
  have hcr₃₉₀ : (G₃₉.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1]} := by
    rw [hb₃₉₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₃₉₀ : (G₃₉.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₃₉.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₉₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₃₉₀]
  have hqR₃₉₀ : (G₃₉.trees 0).build.quota [] = 0 := by
    rw [hb₃₉₀, ← hb₃₆₀]
    have h2 := BuildState.create_quota_other
      (B := (G₃₆.trees 0).build) (p := [0, 0]) (q := [0, 0, 1]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₃₆₀
  have hns0₃₉₀ : (G₃₉.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₃₉.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₉₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₃₉₀]
  have hq0₃₉₀ : (G₃₉.trees 0).build.quota [0] = 0 := by
    rw [hb₃₉₀, ← hb₃₆₀]
    have h2 := BuildState.create_quota_other
      (B := (G₃₆.trees 0).build) (p := [0, 0]) (q := [0, 0, 1]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₃₆₀
  have hns1₃₉₀ : (G₃₉.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₃₉.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₉₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₃₉₀]
  have hq1₃₉₀ : (G₃₉.trees 0).build.quota [1] = 0 := by
    rw [hb₃₉₀, ← hb₃₆₀]
    have h2 := BuildState.create_quota_other
      (B := (G₃₆.trees 0).build) (p := [0, 0]) (q := [0, 0, 1]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₃₆₀
  have hns00₃₉₀ : (G₃₉.trees 0).build.nextSlot [0, 0] = 2 := by
    show Nat.find (exists_missing_slot (G₃₉.trees 0).build [0, 0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₉₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₃₉₀]
  have hq00₃₉₀ : (G₃₉.trees 0).build.quota [0, 0] = 8 := by
    rw [hb₃₉₀, ← hb₃₆₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₃₆.trees 0).build) (p := [0, 0]) (q := [0, 0, 1]) (qq := 0)
      (by decide)
    rw [h1, hq00₃₆₀]
  -- Post-round-13 build facts, tree 1 (round-13 leaf create at `[0, 0, 1]`).
  have hb₃₉₁ : (G₃₉.trees 1).build =
      ((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0 := by
    have h1 : (G₃₉.trees 1).build = (G₃₈.trees 1).build := by
      rw [hG₃₉def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₃₇.trees 1).build = (G₃₆.trees 1).build := by
      rw [hG₃₇def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₃₈.trees 1).build =
        (G₃₇.trees 1).build.create [0, 0] [0, 0, 1] 0 := by
      rw [hG₃₈def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₃₇₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₃₆₁]
  have hcr₃₉₁ : (G₃₉.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1]} := by
    rw [hb₃₉₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₃₉₁ : (G₃₉.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₃₉.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₉₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₃₉₁]
  have hqR₃₉₁ : (G₃₉.trees 1).build.quota [] = 0 := by
    rw [hb₃₉₁, ← hb₃₆₁]
    have h2 := BuildState.create_quota_other
      (B := (G₃₆.trees 1).build) (p := [0, 0]) (q := [0, 0, 1]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₃₆₁
  have hns0₃₉₁ : (G₃₉.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₃₉.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₉₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₃₉₁]
  have hq0₃₉₁ : (G₃₉.trees 1).build.quota [0] = 0 := by
    rw [hb₃₉₁, ← hb₃₆₁]
    have h2 := BuildState.create_quota_other
      (B := (G₃₆.trees 1).build) (p := [0, 0]) (q := [0, 0, 1]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₃₆₁
  have hns1₃₉₁ : (G₃₉.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₃₉.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₉₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₃₉₁]
  have hq1₃₉₁ : (G₃₉.trees 1).build.quota [1] = 0 := by
    rw [hb₃₉₁, ← hb₃₆₁]
    have h2 := BuildState.create_quota_other
      (B := (G₃₆.trees 1).build) (p := [0, 0]) (q := [0, 0, 1]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₃₆₁
  have hns00₃₉₁ : (G₃₉.trees 1).build.nextSlot [0, 0] = 2 := by
    show Nat.find (exists_missing_slot (G₃₉.trees 1).build [0, 0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₉₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₃₉₁]
  have hq00₃₉₁ : (G₃₉.trees 1).build.quota [0, 0] = 6 := by
    rw [hb₃₉₁, ← hb₃₆₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₃₆.trees 1).build) (p := [0, 0]) (q := [0, 0, 1]) (qq := 0)
      (by decide)
    rw [h1, hq00₃₆₁]
  -- Post-round-13 build facts, tree 2 (round-13 leaf create at `[0, 0, 1]`).
  have hb₃₉₂ : (G₃₉.trees 2).build =
      ((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0 := by
    have h2 : (G₃₈.trees 2).build = (G₃₇.trees 2).build := by
      rw [hG₃₈def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₃₇.trees 2).build = (G₃₆.trees 2).build := by
      rw [hG₃₇def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₃₉.trees 2).build =
        (G₃₈.trees 2).build.create [0, 0] [0, 0, 1] 0 := by
      rw [hG₃₉def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₃₈₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₃₆₂]
  have hcr₃₉₂ : (G₃₉.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1]} := by
    rw [hb₃₉₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₃₉₂ : (G₃₉.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₃₉.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₉₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₃₉₂]
  have hqR₃₉₂ : (G₃₉.trees 2).build.quota [] = 0 := by
    rw [hb₃₉₂, ← hb₃₆₂]
    have h2 := BuildState.create_quota_other
      (B := (G₃₆.trees 2).build) (p := [0, 0]) (q := [0, 0, 1]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₃₆₂
  have hns0₃₉₂ : (G₃₉.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₃₉.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₉₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₃₉₂]
  have hq0₃₉₂ : (G₃₉.trees 2).build.quota [0] = 0 := by
    rw [hb₃₉₂, ← hb₃₆₂]
    have h2 := BuildState.create_quota_other
      (B := (G₃₆.trees 2).build) (p := [0, 0]) (q := [0, 0, 1]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₃₆₂
  have hns1₃₉₂ : (G₃₉.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₃₉.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₉₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₃₉₂]
  have hq1₃₉₂ : (G₃₉.trees 2).build.quota [1] = 0 := by
    rw [hb₃₉₂, ← hb₃₆₂]
    have h2 := BuildState.create_quota_other
      (B := (G₃₆.trees 2).build) (p := [0, 0]) (q := [0, 0, 1]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₃₆₂
  have hns00₃₉₂ : (G₃₉.trees 2).build.nextSlot [0, 0] = 2 := by
    show Nat.find (exists_missing_slot (G₃₉.trees 2).build [0, 0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₃₉₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₃₉₂]
  have hq00₃₉₂ : (G₃₉.trees 2).build.quota [0, 0] = 7 := by
    rw [hb₃₉₂, ← hb₃₆₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₃₆.trees 2).build) (p := [0, 0]) (q := [0, 0, 1]) (qq := 0)
      (by decide)
    rw [h1, hq00₃₆₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂,
    ⟨0, 1, 2, G₃₇, G₃₈, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₃₉, hentries₃₉, hunf₃₉,
    hb₃₉₀, hcr₃₉₀, hnsR₃₉₀, hqR₃₉₀, hns0₃₉₀, hq0₃₉₀, hns1₃₉₀, hq1₃₉₀, hns00₃₉₀, hq00₃₉₀,
    hb₃₉₁, hcr₃₉₁, hnsR₃₉₁, hqR₃₉₁, hns0₃₉₁, hq0₃₉₁, hns1₃₉₁, hq1₃₉₁, hns00₃₉₁, hq00₃₉₁,
    hb₃₉₂, hcr₃₉₂, hnsR₃₉₂, hqR₃₉₂, hns0₃₉₂, hq0₃₉₂, hns1₃₉₂, hq1₃₉₂, hns00₃₉₂, hq00₃₉₂,
    hpost₃₉⟩

end E3ThirteenthRound

section E3FourteenthRound

/-- The leaf step at `[0, 0, 2]` on tree `0` after round 13: the third leaf step of the E3 family (round 14, `r = 13`), value `3 * 13 + 0 + 1 = 40`, parent `[0, 0]` created with positive quota and BFS-designated next slot `2`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_two_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 2)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 2])
    (hat : (G.trees t).region.tree.atPath [0, 0, 2] =
      some (WTree.node 0 (some (3 * 13 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 13 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 13 + t.val + 1)
        (WTree.node 0 (some (3 * 13 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 13 + t.val + 1,
    WTree.node 0 (some (3 * 13 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 13 + t.val + 1,
      WTree.node 0 (some (3 * 13 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 2]` on tree `1` after round 13: the third leaf step of the E3 family (round 14, `r = 13`), value `3 * 13 + 1 + 1 = 41`, parent `[0, 0]` created with positive quota and BFS-designated next slot `2`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_two_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 2)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 2])
    (hat : (G.trees t).region.tree.atPath [0, 0, 2] =
      some (WTree.node 0 (some (3 * 13 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 13 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 13 + t.val + 1)
        (WTree.node 0 (some (3 * 13 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 13 + t.val + 1,
    WTree.node 0 (some (3 * 13 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 13 + t.val + 1,
      WTree.node 0 (some (3 * 13 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 2]` on tree `2` after round 13: the third leaf step of the E3 family (round 14, `r = 13`), value `3 * 13 + 2 + 1 = 42`, parent `[0, 0]` created with positive quota and BFS-designated next slot `2`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_two_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 2)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 2])
    (hat : (G.trees t).region.tree.atPath [0, 0, 2] =
      some (WTree.node 0 (some (3 * 13 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 13 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 13 + t.val + 1)
        (WTree.node 0 (some (3 * 13 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 13 + t.val + 1,
    WTree.node 0 (some (3 * 13 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 13 + t.val + 1,
      WTree.node 0 (some (3 * 13 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- Round 14: the third leaf round (`r = 13`). After the second leaf
round (`bfsLeafRound_thirteen`), the three trees take leaf steps at
`[0, 0, 2]` in order `0, 1, 2` (values `40, 41, 42`; bounds `39 < 40`,
`40 < 41`, `41 < 42`), ending at bound `42`. The conclusion carries
the per-tree build equations (fourteen creates), the updated
nextSlot/quota at `[0, 0]` (`3` / `C₂ - 3`), and the fund +
region-tree preservation block for the next round. -/
theorem bfsLeafRound_fourteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      G₄₂.bound = 42 ∧
      (G₄₂.trees 0).play.entries = [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (1, 7), (0, 0)] ∧
      ¬ G₄₂.Complete ∧
      (G₄₂.trees 0).build =
        (((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0 ∧
      (G₄₂.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2]} ∧
      (G₄₂.trees 0).build.nextSlot [] = 2 ∧
      (G₄₂.trees 0).build.quota [] = 0 ∧
      (G₄₂.trees 0).build.nextSlot [0] = 2 ∧
      (G₄₂.trees 0).build.quota [0] = 0 ∧
      (G₄₂.trees 0).build.nextSlot [1] = 7 ∧
      (G₄₂.trees 0).build.quota [1] = 0 ∧
      (G₄₂.trees 0).build.nextSlot [0, 0] = 3 ∧
      (G₄₂.trees 0).build.quota [0, 0] = 7 ∧
      (G₄₂.trees 1).build =
        (((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0 ∧
      (G₄₂.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2]} ∧
      (G₄₂.trees 1).build.nextSlot [] = 2 ∧
      (G₄₂.trees 1).build.quota [] = 0 ∧
      (G₄₂.trees 1).build.nextSlot [0] = 3 ∧
      (G₄₂.trees 1).build.quota [0] = 0 ∧
      (G₄₂.trees 1).build.nextSlot [1] = 6 ∧
      (G₄₂.trees 1).build.quota [1] = 0 ∧
      (G₄₂.trees 1).build.nextSlot [0, 0] = 3 ∧
      (G₄₂.trees 1).build.quota [0, 0] = 5 ∧
      (G₄₂.trees 2).build =
        (((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0 ∧
      (G₄₂.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2]} ∧
      (G₄₂.trees 2).build.nextSlot [] = 2 ∧
      (G₄₂.trees 2).build.quota [] = 0 ∧
      (G₄₂.trees 2).build.nextSlot [0] = 4 ∧
      (G₄₂.trees 2).build.quota [0] = 0 ∧
      (G₄₂.trees 2).build.nextSlot [1] = 5 ∧
      (G₄₂.trees 2).build.quota [1] = 0 ∧
      (G₄₂.trees 2).build.nextSlot [0, 0] = 3 ∧
      (G₄₂.trees 2).build.quota [0, 0] = 6 ∧
      ∀ (t : Fin 3),
        (G₄₂.trees t).fund = fund ∧
        (G₄₂.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 13 gives the focus phase plus the first two leaf rounds; the third leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃,
      hb₃₉, hent₃₉, _, hb₃₉₀, hcr₃₉₀, hnsR₃₉₀, hqR₃₉₀, hns0₃₉₀, hq0₃₉₀, hns1₃₉₀, hq1₃₉₀, hns00₃₉₀, hq00₃₉₀,
      hb₃₉₁, hcr₃₉₁, hnsR₃₉₁, hqR₃₉₁, hns0₃₉₁, hq0₃₉₁, hns1₃₉₁, hq1₃₉₁, hns00₃₉₁, hq00₃₉₁,
      hb₃₉₂, hcr₃₉₂, hnsR₃₉₂, hqR₃₉₂, hns0₃₉₂, hq0₃₉₂, hns1₃₉₂, hq1₃₉₂, hns00₃₉₂, hq00₃₉₂,
      hpost₃₉⟩ :=
    bfsLeafRound_thirteen hfund hTtab hσ
  have hG₃₉ : G₃₉.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₁₃
  have htreeG₃₉ : ∀ t : Fin 3,
      (G₃₉.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₃₉ t).2
  -- Step 1: tree 0 at `[0, 0, 2]` (bound 39, value 40).
  have hlab00_0 : (G₃₉.trees 0).region.labelAt [0, 0] = 1 := by
    have hat : (G₃₉.trees 0).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 0) := by
      rw [htreeG₃₉ 0]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₃₉.trees 0).build.quota [0, 0] := by
    rw [hq00₃₉₀]
    decide
  have hdes_0 : (G₃₉.trees 0).build.IsBfsDesignated [0, 0, 2] := by
    rw [hb₃₉₀]
    exact BuildState.isBfsDesignated_zero_zero_two_of_thirteen_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat00_0 : (G₃₉.trees 0).region.tree.atPath [0, 0, 2] =
      some (WTree.node 0 (some (3 * 13 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₃₉ 0]
    exact bfsTripleInitial_trees_atPath_zero_zero_two hfund 0
  have hfresh_0 : G₃₉.bound < 3 * 13 + (0 : Fin 3).val + 1 := by
    rw [hb₃₉]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_zero_two_t0
    hG₃₉ 0 hcr₃₉₀ hns00₃₉₀ hq_0 hdes_0 hat00_0 hfresh_0
  set G₄₀ := G₃₉.stepLeaf 0 [0, 0] (3 * 13 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 13 + (0 : Fin 3).val + 1)) []) hG₃₉ hfresh_0 with hG₄₀def
  have hG₄₀ : G₄₀.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₄₀ : G₄₀.bound = 40 := by
    have h := ThreeIterState.stepLeaf_bound G₃₉ 0 [0, 0] (3 * 13 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 13 + (0 : Fin 3).val + 1)) []) hG₃₉ hfresh_0
    rw [hb₃₉] at h
    exact h
  have hent₄₀ : (G₄₀.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (1, 7), (0, 0)] := by
    rw [hG₄₀def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₃₉.trees 0).play.entries
        ((G₃₉.trees 0).region.labelAt [0, 0])
        ((G₃₉.trees 0).build.quota [0, 0] - 1) 0 0 =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (1, 7), (0, 0)]
    rw [hent₃₉, hlab00_0, hq00₃₉₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₄₀₁ : (G₄₀.trees 1).build = (G₃₉.trees 1).build := by
    rw [hG₄₀def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₄₀₁ : (G₄₀.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1]} := by
    rw [hb₄₀₁]
    exact hcr₃₉₁
  have htreeG₄₀ : ∀ t : Fin 3,
      (G₄₀.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₄₀def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₃₉ t
  have hq00₄₀₁ : (G₄₀.trees 1).build.quota [0, 0] = 6 := by
    rw [hb₄₀₁]
    exact hq00₃₉₁
  have hns00₄₀₁ : (G₄₀.trees 1).build.nextSlot [0, 0] = 2 := by
    rw [hb₄₀₁]
    exact hns00₃₉₁
  -- Step 2: tree 1 at `[0, 0, 2]` (bound 40, value 41).
  have hlab00_1 : (G₄₀.trees 1).region.labelAt [0, 0] = 1 := by
    have hat : (G₄₀.trees 1).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 1) := by
      rw [htreeG₄₀ 1]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₄₀.trees 1).build.quota [0, 0] := by
    rw [hq00₄₀₁]
    decide
  have hdes_1 : (G₄₀.trees 1).build.IsBfsDesignated [0, 0, 2] := by
    rw [hb₄₀₁, hb₃₉₁]
    exact BuildState.isBfsDesignated_zero_zero_two_of_thirteen_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat00_1 : (G₄₀.trees 1).region.tree.atPath [0, 0, 2] =
      some (WTree.node 0 (some (3 * 13 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₄₀ 1]
    exact bfsTripleInitial_trees_atPath_zero_zero_two hfund 1
  have hfresh_1 : G₄₀.bound < 3 * 13 + (1 : Fin 3).val + 1 := by
    rw [hb₄₀]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_zero_two_t1
    hG₄₀ 1 hcr₄₀₁ hns00₄₀₁ hq_1 hdes_1 hat00_1 hfresh_1
  set G₄₁ := G₄₀.stepLeaf 1 [0, 0] (3 * 13 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 13 + (1 : Fin 3).val + 1)) []) hG₄₀ hfresh_1 with hG₄₁def
  have hG₄₁ : G₄₁.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₄₁ : G₄₁.bound = 41 := by
    have h := ThreeIterState.stepLeaf_bound G₄₀ 1 [0, 0] (3 * 13 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 13 + (1 : Fin 3).val + 1)) []) hG₄₀ hfresh_1
    rw [hb₄₀] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₄₀₂ : (G₄₀.trees 2).build = (G₃₉.trees 2).build := by
    rw [hG₄₀def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₄₁₂ : (G₄₁.trees 2).build = (G₄₀.trees 2).build := by
    rw [hG₄₁def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₄₁₂ : (G₄₁.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1]} := by
    rw [hb₄₁₂, hb₄₀₂]
    exact hcr₃₉₂
  have htreeG₄₁ : ∀ t : Fin 3,
      (G₄₁.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₄₁def, ThreeIterState.stepLeaf_region_tree, hG₄₀def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₃₉ t
  have hq00₄₁₂ : (G₄₁.trees 2).build.quota [0, 0] = 7 := by
    rw [hb₄₁₂, hb₄₀₂]
    exact hq00₃₉₂
  have hns00₄₁₂ : (G₄₁.trees 2).build.nextSlot [0, 0] = 2 := by
    rw [hb₄₁₂, hb₄₀₂]
    exact hns00₃₉₂
  -- Step 3: tree 2 at `[0, 0, 2]` (bound 41, value 42).
  have hlab00_2 : (G₄₁.trees 2).region.labelAt [0, 0] = 1 := by
    have hat : (G₄₁.trees 2).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 2) := by
      rw [htreeG₄₁ 2]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₄₁.trees 2).build.quota [0, 0] := by
    rw [hq00₄₁₂]
    decide
  have hdes_2 : (G₄₁.trees 2).build.IsBfsDesignated [0, 0, 2] := by
    rw [hb₄₁₂, hb₄₀₂, hb₃₉₂]
    exact BuildState.isBfsDesignated_zero_zero_two_of_thirteen_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat00_2 : (G₄₁.trees 2).region.tree.atPath [0, 0, 2] =
      some (WTree.node 0 (some (3 * 13 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₄₁ 2]
    exact bfsTripleInitial_trees_atPath_zero_zero_two hfund 2
  have hfresh_2 : G₄₁.bound < 3 * 13 + (2 : Fin 3).val + 1 := by
    rw [hb₄₁]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_zero_two_t2
    hG₄₁ 2 hcr₄₁₂ hns00₄₁₂ hq_2 hdes_2 hat00_2 hfresh_2
  set G₄₂ := G₄₁.stepLeaf 2 [0, 0] (3 * 13 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 13 + (2 : Fin 3).val + 1)) []) hG₄₁ hfresh_2 with hG₄₂def
  have hG₄₂ : G₄₂.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₄₂ : G₄₂.bound = 42 := by
    have h := ThreeIterState.stepLeaf_bound G₄₁ 2 [0, 0] (3 * 13 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 13 + (2 : Fin 3).val + 1)) []) hG₄₁ hfresh_2
    rw [hb₄₁] at h
    exact h
  -- Post-round-14 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₄₂ : (G₄₂.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (1, 7), (0, 0)] := by
    rw [hG₄₂def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₄₁def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₄₀
  have hunf₄₂ : ¬ G₄₂.Complete := by
    intro hcomp
    have hunf : (G₄₂.trees 0).play.Unfinished :=
      ⟨(1, 7), by rw [hentries₄₂]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₄₂ : ∀ t : Fin 3,
      (G₄₂.trees t).fund = fund ∧
      (G₄₂.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₄₂def, ThreeIterState.stepLeaf_fund, hG₄₁def,
        ThreeIterState.stepLeaf_fund, hG₄₀def, ThreeIterState.stepLeaf_fund]
      exact (hpost₃₉ t).1
    · rw [hG₄₂def, ThreeIterState.stepLeaf_region_tree, hG₄₁def,
        ThreeIterState.stepLeaf_region_tree, hG₄₀def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₃₉ t).2
  -- Post-round-14 build facts, tree 0 (round-14 leaf create at `[0, 0, 2]`).
  have hb₄₂₀ : (G₄₂.trees 0).build =
      (((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0 := by
    have h1 : (G₄₂.trees 0).build = (G₄₁.trees 0).build := by
      rw [hG₄₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₄₁.trees 0).build = (G₄₀.trees 0).build := by
      rw [hG₄₁def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₄₀.trees 0).build =
        (G₃₉.trees 0).build.create [0, 0] [0, 0, 2] 0 := by
      rw [hG₄₀def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₃₉₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₃₉₀]
  have hcr₄₂₀ : (G₄₂.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2]} := by
    rw [hb₄₂₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₄₂₀ : (G₄₂.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₄₂.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₄₂₀]
  have hqR₄₂₀ : (G₄₂.trees 0).build.quota [] = 0 := by
    rw [hb₄₂₀, ← hb₃₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₃₉.trees 0).build) (p := [0, 0]) (q := [0, 0, 2]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₃₉₀
  have hns0₄₂₀ : (G₄₂.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₄₂.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₄₂₀]
  have hq0₄₂₀ : (G₄₂.trees 0).build.quota [0] = 0 := by
    rw [hb₄₂₀, ← hb₃₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₃₉.trees 0).build) (p := [0, 0]) (q := [0, 0, 2]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₃₉₀
  have hns1₄₂₀ : (G₄₂.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₄₂.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₄₂₀]
  have hq1₄₂₀ : (G₄₂.trees 0).build.quota [1] = 0 := by
    rw [hb₄₂₀, ← hb₃₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₃₉.trees 0).build) (p := [0, 0]) (q := [0, 0, 2]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₃₉₀
  have hns00₄₂₀ : (G₄₂.trees 0).build.nextSlot [0, 0] = 3 := by
    show Nat.find (exists_missing_slot (G₄₂.trees 0).build [0, 0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₄₂₀]
  have hq00₄₂₀ : (G₄₂.trees 0).build.quota [0, 0] = 7 := by
    rw [hb₄₂₀, ← hb₃₉₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₃₉.trees 0).build) (p := [0, 0]) (q := [0, 0, 2]) (qq := 0)
      (by decide)
    rw [h1, hq00₃₉₀]
  -- Post-round-14 build facts, tree 1 (round-14 leaf create at `[0, 0, 2]`).
  have hb₄₂₁ : (G₄₂.trees 1).build =
      (((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0 := by
    have h1 : (G₄₂.trees 1).build = (G₄₁.trees 1).build := by
      rw [hG₄₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₄₀.trees 1).build = (G₃₉.trees 1).build := by
      rw [hG₄₀def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₄₁.trees 1).build =
        (G₄₀.trees 1).build.create [0, 0] [0, 0, 2] 0 := by
      rw [hG₄₁def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₄₀₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₃₉₁]
  have hcr₄₂₁ : (G₄₂.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2]} := by
    rw [hb₄₂₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₄₂₁ : (G₄₂.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₄₂.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₄₂₁]
  have hqR₄₂₁ : (G₄₂.trees 1).build.quota [] = 0 := by
    rw [hb₄₂₁, ← hb₃₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₃₉.trees 1).build) (p := [0, 0]) (q := [0, 0, 2]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₃₉₁
  have hns0₄₂₁ : (G₄₂.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₄₂.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₄₂₁]
  have hq0₄₂₁ : (G₄₂.trees 1).build.quota [0] = 0 := by
    rw [hb₄₂₁, ← hb₃₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₃₉.trees 1).build) (p := [0, 0]) (q := [0, 0, 2]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₃₉₁
  have hns1₄₂₁ : (G₄₂.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₄₂.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₄₂₁]
  have hq1₄₂₁ : (G₄₂.trees 1).build.quota [1] = 0 := by
    rw [hb₄₂₁, ← hb₃₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₃₉.trees 1).build) (p := [0, 0]) (q := [0, 0, 2]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₃₉₁
  have hns00₄₂₁ : (G₄₂.trees 1).build.nextSlot [0, 0] = 3 := by
    show Nat.find (exists_missing_slot (G₄₂.trees 1).build [0, 0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₄₂₁]
  have hq00₄₂₁ : (G₄₂.trees 1).build.quota [0, 0] = 5 := by
    rw [hb₄₂₁, ← hb₃₉₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₃₉.trees 1).build) (p := [0, 0]) (q := [0, 0, 2]) (qq := 0)
      (by decide)
    rw [h1, hq00₃₉₁]
  -- Post-round-14 build facts, tree 2 (round-14 leaf create at `[0, 0, 2]`).
  have hb₄₂₂ : (G₄₂.trees 2).build =
      (((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0 := by
    have h2 : (G₄₁.trees 2).build = (G₄₀.trees 2).build := by
      rw [hG₄₁def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₄₀.trees 2).build = (G₃₉.trees 2).build := by
      rw [hG₄₀def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₄₂.trees 2).build =
        (G₄₁.trees 2).build.create [0, 0] [0, 0, 2] 0 := by
      rw [hG₄₂def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₄₁₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₃₉₂]
  have hcr₄₂₂ : (G₄₂.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2]} := by
    rw [hb₄₂₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₄₂₂ : (G₄₂.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₄₂.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₄₂₂]
  have hqR₄₂₂ : (G₄₂.trees 2).build.quota [] = 0 := by
    rw [hb₄₂₂, ← hb₃₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₃₉.trees 2).build) (p := [0, 0]) (q := [0, 0, 2]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₃₉₂
  have hns0₄₂₂ : (G₄₂.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₄₂.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₄₂₂]
  have hq0₄₂₂ : (G₄₂.trees 2).build.quota [0] = 0 := by
    rw [hb₄₂₂, ← hb₃₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₃₉.trees 2).build) (p := [0, 0]) (q := [0, 0, 2]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₃₉₂
  have hns1₄₂₂ : (G₄₂.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₄₂.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₄₂₂]
  have hq1₄₂₂ : (G₄₂.trees 2).build.quota [1] = 0 := by
    rw [hb₄₂₂, ← hb₃₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₃₉.trees 2).build) (p := [0, 0]) (q := [0, 0, 2]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₃₉₂
  have hns00₄₂₂ : (G₄₂.trees 2).build.nextSlot [0, 0] = 3 := by
    show Nat.find (exists_missing_slot (G₄₂.trees 2).build [0, 0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₄₂₂]
  have hq00₄₂₂ : (G₄₂.trees 2).build.quota [0, 0] = 6 := by
    rw [hb₄₂₂, ← hb₃₉₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₃₉.trees 2).build) (p := [0, 0]) (q := [0, 0, 2]) (qq := 0)
      (by decide)
    rw [h1, hq00₃₉₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃,
    ⟨0, 1, 2, G₄₀, G₄₁, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₄₂, hentries₄₂, hunf₄₂,
    hb₄₂₀, hcr₄₂₀, hnsR₄₂₀, hqR₄₂₀, hns0₄₂₀, hq0₄₂₀, hns1₄₂₀, hq1₄₂₀, hns00₄₂₀, hq00₄₂₀,
    hb₄₂₁, hcr₄₂₁, hnsR₄₂₁, hqR₄₂₁, hns0₄₂₁, hq0₄₂₁, hns1₄₂₁, hq1₄₂₁, hns00₄₂₁, hq00₄₂₁,
    hb₄₂₂, hcr₄₂₂, hnsR₄₂₂, hqR₄₂₂, hns0₄₂₂, hq0₄₂₂, hns1₄₂₂, hq1₄₂₂, hns00₄₂₂, hq00₄₂₂,
    hpost₄₂⟩

end E3FourteenthRound

section E3FifteenthRound

/-- The leaf step at `[0, 0, 3]` on tree `0` after round 14: the fourth leaf step of the E3 family (round 15, `r = 14`), value `3 * 14 + 0 + 1 = 43`, parent `[0, 0]` created with positive quota and BFS-designated next slot `3`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_three_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 3)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 3])
    (hat : (G.trees t).region.tree.atPath [0, 0, 3] =
      some (WTree.node 0 (some (3 * 14 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 14 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 14 + t.val + 1)
        (WTree.node 0 (some (3 * 14 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 14 + t.val + 1,
    WTree.node 0 (some (3 * 14 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 14 + t.val + 1,
      WTree.node 0 (some (3 * 14 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 3]` on tree `1` after round 14: the fourth leaf step of the E3 family (round 15, `r = 14`), value `3 * 14 + 1 + 1 = 44`, parent `[0, 0]` created with positive quota and BFS-designated next slot `3`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_three_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 3)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 3])
    (hat : (G.trees t).region.tree.atPath [0, 0, 3] =
      some (WTree.node 0 (some (3 * 14 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 14 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 14 + t.val + 1)
        (WTree.node 0 (some (3 * 14 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 14 + t.val + 1,
    WTree.node 0 (some (3 * 14 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 14 + t.val + 1,
      WTree.node 0 (some (3 * 14 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 3]` on tree `2` after round 14: the fourth leaf step of the E3 family (round 15, `r = 14`), value `3 * 14 + 2 + 1 = 45`, parent `[0, 0]` created with positive quota and BFS-designated next slot `3`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_three_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 3)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 3])
    (hat : (G.trees t).region.tree.atPath [0, 0, 3] =
      some (WTree.node 0 (some (3 * 14 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 14 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 14 + t.val + 1)
        (WTree.node 0 (some (3 * 14 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 14 + t.val + 1,
    WTree.node 0 (some (3 * 14 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 14 + t.val + 1,
      WTree.node 0 (some (3 * 14 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- Round 15: the fourth leaf round (`r = 14`). After the third leaf
round (`bfsLeafRound_fourteen`), the three trees take leaf steps at
`[0, 0, 3]` in order `0, 1, 2` (values `43, 44, 45`; bounds `42 < 43`,
`43 < 44`, `44 < 45`), ending at bound `45`. The conclusion carries
the per-tree build equations (fifteen creates), the updated
nextSlot/quota at `[0, 0]` (`4` / `C₂ - 4`), and the fund +
region-tree preservation block for the next round. -/
theorem bfsLeafRound_fifteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      G₄₅.bound = 45 ∧
      (G₄₅.trees 0).play.entries = [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (1, 6), (0, 0)] ∧
      ¬ G₄₅.Complete ∧
      (G₄₅.trees 0).build =
        ((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0 ∧
      (G₄₅.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3]} ∧
      (G₄₅.trees 0).build.nextSlot [] = 2 ∧
      (G₄₅.trees 0).build.quota [] = 0 ∧
      (G₄₅.trees 0).build.nextSlot [0] = 2 ∧
      (G₄₅.trees 0).build.quota [0] = 0 ∧
      (G₄₅.trees 0).build.nextSlot [1] = 7 ∧
      (G₄₅.trees 0).build.quota [1] = 0 ∧
      (G₄₅.trees 0).build.nextSlot [0, 0] = 4 ∧
      (G₄₅.trees 0).build.quota [0, 0] = 6 ∧
      (G₄₅.trees 1).build =
        ((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0 ∧
      (G₄₅.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3]} ∧
      (G₄₅.trees 1).build.nextSlot [] = 2 ∧
      (G₄₅.trees 1).build.quota [] = 0 ∧
      (G₄₅.trees 1).build.nextSlot [0] = 3 ∧
      (G₄₅.trees 1).build.quota [0] = 0 ∧
      (G₄₅.trees 1).build.nextSlot [1] = 6 ∧
      (G₄₅.trees 1).build.quota [1] = 0 ∧
      (G₄₅.trees 1).build.nextSlot [0, 0] = 4 ∧
      (G₄₅.trees 1).build.quota [0, 0] = 4 ∧
      (G₄₅.trees 2).build =
        ((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0 ∧
      (G₄₅.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3]} ∧
      (G₄₅.trees 2).build.nextSlot [] = 2 ∧
      (G₄₅.trees 2).build.quota [] = 0 ∧
      (G₄₅.trees 2).build.nextSlot [0] = 4 ∧
      (G₄₅.trees 2).build.quota [0] = 0 ∧
      (G₄₅.trees 2).build.nextSlot [1] = 5 ∧
      (G₄₅.trees 2).build.quota [1] = 0 ∧
      (G₄₅.trees 2).build.nextSlot [0, 0] = 4 ∧
      (G₄₅.trees 2).build.quota [0, 0] = 5 ∧
      ∀ (t : Fin 3),
        (G₄₅.trees t).fund = fund ∧
        (G₄₅.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 14 gives the focus phase plus the first three leaf rounds; the fourth leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄,
      hb₄₂, hent₄₂, _, hb₄₂₀, hcr₄₂₀, hnsR₄₂₀, hqR₄₂₀, hns0₄₂₀, hq0₄₂₀, hns1₄₂₀, hq1₄₂₀, hns00₄₂₀, hq00₄₂₀,
      hb₄₂₁, hcr₄₂₁, hnsR₄₂₁, hqR₄₂₁, hns0₄₂₁, hq0₄₂₁, hns1₄₂₁, hq1₄₂₁, hns00₄₂₁, hq00₄₂₁,
      hb₄₂₂, hcr₄₂₂, hnsR₄₂₂, hqR₄₂₂, hns0₄₂₂, hq0₄₂₂, hns1₄₂₂, hq1₄₂₂, hns00₄₂₂, hq00₄₂₂,
      hpost₄₂⟩ :=
    bfsLeafRound_fourteen hfund hTtab hσ
  have hG₄₂ : G₄₂.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₁₄
  have htreeG₄₂ : ∀ t : Fin 3,
      (G₄₂.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₄₂ t).2
  -- Step 1: tree 0 at `[0, 0, 3]` (bound 42, value 43).
  have hlab00_0 : (G₄₂.trees 0).region.labelAt [0, 0] = 1 := by
    have hat : (G₄₂.trees 0).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 0) := by
      rw [htreeG₄₂ 0]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₄₂.trees 0).build.quota [0, 0] := by
    rw [hq00₄₂₀]
    decide
  have hdes_0 : (G₄₂.trees 0).build.IsBfsDesignated [0, 0, 3] := by
    rw [hb₄₂₀]
    exact BuildState.isBfsDesignated_zero_zero_three_of_fourteen_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat00_0 : (G₄₂.trees 0).region.tree.atPath [0, 0, 3] =
      some (WTree.node 0 (some (3 * 14 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₄₂ 0]
    exact bfsTripleInitial_trees_atPath_zero_zero_three hfund 0
  have hfresh_0 : G₄₂.bound < 3 * 14 + (0 : Fin 3).val + 1 := by
    rw [hb₄₂]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_zero_three_t0
    hG₄₂ 0 hcr₄₂₀ hns00₄₂₀ hq_0 hdes_0 hat00_0 hfresh_0
  set G₄₃ := G₄₂.stepLeaf 0 [0, 0] (3 * 14 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 14 + (0 : Fin 3).val + 1)) []) hG₄₂ hfresh_0 with hG₄₃def
  have hG₄₃ : G₄₃.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₄₃ : G₄₃.bound = 43 := by
    have h := ThreeIterState.stepLeaf_bound G₄₂ 0 [0, 0] (3 * 14 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 14 + (0 : Fin 3).val + 1)) []) hG₄₂ hfresh_0
    rw [hb₄₂] at h
    exact h
  have hent₄₃ : (G₄₃.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (1, 6), (0, 0)] := by
    rw [hG₄₃def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₄₂.trees 0).play.entries
        ((G₄₂.trees 0).region.labelAt [0, 0])
        ((G₄₂.trees 0).build.quota [0, 0] - 1) 0 0 =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (1, 6), (0, 0)]
    rw [hent₄₂, hlab00_0, hq00₄₂₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₄₃₁ : (G₄₃.trees 1).build = (G₄₂.trees 1).build := by
    rw [hG₄₃def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₄₃₁ : (G₄₃.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2]} := by
    rw [hb₄₃₁]
    exact hcr₄₂₁
  have htreeG₄₃ : ∀ t : Fin 3,
      (G₄₃.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₄₃def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₄₂ t
  have hq00₄₃₁ : (G₄₃.trees 1).build.quota [0, 0] = 5 := by
    rw [hb₄₃₁]
    exact hq00₄₂₁
  have hns00₄₃₁ : (G₄₃.trees 1).build.nextSlot [0, 0] = 3 := by
    rw [hb₄₃₁]
    exact hns00₄₂₁
  -- Step 2: tree 1 at `[0, 0, 3]` (bound 43, value 44).
  have hlab00_1 : (G₄₃.trees 1).region.labelAt [0, 0] = 1 := by
    have hat : (G₄₃.trees 1).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 1) := by
      rw [htreeG₄₃ 1]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₄₃.trees 1).build.quota [0, 0] := by
    rw [hq00₄₃₁]
    decide
  have hdes_1 : (G₄₃.trees 1).build.IsBfsDesignated [0, 0, 3] := by
    rw [hb₄₃₁, hb₄₂₁]
    exact BuildState.isBfsDesignated_zero_zero_three_of_fourteen_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat00_1 : (G₄₃.trees 1).region.tree.atPath [0, 0, 3] =
      some (WTree.node 0 (some (3 * 14 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₄₃ 1]
    exact bfsTripleInitial_trees_atPath_zero_zero_three hfund 1
  have hfresh_1 : G₄₃.bound < 3 * 14 + (1 : Fin 3).val + 1 := by
    rw [hb₄₃]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_zero_three_t1
    hG₄₃ 1 hcr₄₃₁ hns00₄₃₁ hq_1 hdes_1 hat00_1 hfresh_1
  set G₄₄ := G₄₃.stepLeaf 1 [0, 0] (3 * 14 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 14 + (1 : Fin 3).val + 1)) []) hG₄₃ hfresh_1 with hG₄₄def
  have hG₄₄ : G₄₄.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₄₄ : G₄₄.bound = 44 := by
    have h := ThreeIterState.stepLeaf_bound G₄₃ 1 [0, 0] (3 * 14 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 14 + (1 : Fin 3).val + 1)) []) hG₄₃ hfresh_1
    rw [hb₄₃] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₄₃₂ : (G₄₃.trees 2).build = (G₄₂.trees 2).build := by
    rw [hG₄₃def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₄₄₂ : (G₄₄.trees 2).build = (G₄₃.trees 2).build := by
    rw [hG₄₄def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₄₄₂ : (G₄₄.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2]} := by
    rw [hb₄₄₂, hb₄₃₂]
    exact hcr₄₂₂
  have htreeG₄₄ : ∀ t : Fin 3,
      (G₄₄.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₄₄def, ThreeIterState.stepLeaf_region_tree, hG₄₃def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₄₂ t
  have hq00₄₄₂ : (G₄₄.trees 2).build.quota [0, 0] = 6 := by
    rw [hb₄₄₂, hb₄₃₂]
    exact hq00₄₂₂
  have hns00₄₄₂ : (G₄₄.trees 2).build.nextSlot [0, 0] = 3 := by
    rw [hb₄₄₂, hb₄₃₂]
    exact hns00₄₂₂
  -- Step 3: tree 2 at `[0, 0, 3]` (bound 44, value 45).
  have hlab00_2 : (G₄₄.trees 2).region.labelAt [0, 0] = 1 := by
    have hat : (G₄₄.trees 2).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 2) := by
      rw [htreeG₄₄ 2]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₄₄.trees 2).build.quota [0, 0] := by
    rw [hq00₄₄₂]
    decide
  have hdes_2 : (G₄₄.trees 2).build.IsBfsDesignated [0, 0, 3] := by
    rw [hb₄₄₂, hb₄₃₂, hb₄₂₂]
    exact BuildState.isBfsDesignated_zero_zero_three_of_fourteen_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat00_2 : (G₄₄.trees 2).region.tree.atPath [0, 0, 3] =
      some (WTree.node 0 (some (3 * 14 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₄₄ 2]
    exact bfsTripleInitial_trees_atPath_zero_zero_three hfund 2
  have hfresh_2 : G₄₄.bound < 3 * 14 + (2 : Fin 3).val + 1 := by
    rw [hb₄₄]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_zero_three_t2
    hG₄₄ 2 hcr₄₄₂ hns00₄₄₂ hq_2 hdes_2 hat00_2 hfresh_2
  set G₄₅ := G₄₄.stepLeaf 2 [0, 0] (3 * 14 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 14 + (2 : Fin 3).val + 1)) []) hG₄₄ hfresh_2 with hG₄₅def
  have hG₄₅ : G₄₅.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₄₅ : G₄₅.bound = 45 := by
    have h := ThreeIterState.stepLeaf_bound G₄₄ 2 [0, 0] (3 * 14 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 14 + (2 : Fin 3).val + 1)) []) hG₄₄ hfresh_2
    rw [hb₄₄] at h
    exact h
  -- Post-round-15 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₄₅ : (G₄₅.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (1, 6), (0, 0)] := by
    rw [hG₄₅def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₄₄def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₄₃
  have hunf₄₅ : ¬ G₄₅.Complete := by
    intro hcomp
    have hunf : (G₄₅.trees 0).play.Unfinished :=
      ⟨(1, 6), by rw [hentries₄₅]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₄₅ : ∀ t : Fin 3,
      (G₄₅.trees t).fund = fund ∧
      (G₄₅.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₄₅def, ThreeIterState.stepLeaf_fund, hG₄₄def,
        ThreeIterState.stepLeaf_fund, hG₄₃def, ThreeIterState.stepLeaf_fund]
      exact (hpost₄₂ t).1
    · rw [hG₄₅def, ThreeIterState.stepLeaf_region_tree, hG₄₄def,
        ThreeIterState.stepLeaf_region_tree, hG₄₃def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₄₂ t).2
  -- Post-round-15 build facts, tree 0 (round-15 leaf create at `[0, 0, 3]`).
  have hb₄₅₀ : (G₄₅.trees 0).build =
      ((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0 := by
    have h1 : (G₄₅.trees 0).build = (G₄₄.trees 0).build := by
      rw [hG₄₅def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₄₄.trees 0).build = (G₄₃.trees 0).build := by
      rw [hG₄₄def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₄₃.trees 0).build =
        (G₄₂.trees 0).build.create [0, 0] [0, 0, 3] 0 := by
      rw [hG₄₃def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₄₂₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₄₂₀]
  have hcr₄₅₀ : (G₄₅.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3]} := by
    rw [hb₄₅₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₄₅₀ : (G₄₅.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₄₅.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₅₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₄₅₀]
  have hqR₄₅₀ : (G₄₅.trees 0).build.quota [] = 0 := by
    rw [hb₄₅₀, ← hb₄₂₀]
    have h2 := BuildState.create_quota_other
      (B := (G₄₂.trees 0).build) (p := [0, 0]) (q := [0, 0, 3]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₄₂₀
  have hns0₄₅₀ : (G₄₅.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₄₅.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₅₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₄₅₀]
  have hq0₄₅₀ : (G₄₅.trees 0).build.quota [0] = 0 := by
    rw [hb₄₅₀, ← hb₄₂₀]
    have h2 := BuildState.create_quota_other
      (B := (G₄₂.trees 0).build) (p := [0, 0]) (q := [0, 0, 3]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₄₂₀
  have hns1₄₅₀ : (G₄₅.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₄₅.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₅₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₄₅₀]
  have hq1₄₅₀ : (G₄₅.trees 0).build.quota [1] = 0 := by
    rw [hb₄₅₀, ← hb₄₂₀]
    have h2 := BuildState.create_quota_other
      (B := (G₄₂.trees 0).build) (p := [0, 0]) (q := [0, 0, 3]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₄₂₀
  have hns00₄₅₀ : (G₄₅.trees 0).build.nextSlot [0, 0] = 4 := by
    show Nat.find (exists_missing_slot (G₄₅.trees 0).build [0, 0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₅₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₄₅₀]
  have hq00₄₅₀ : (G₄₅.trees 0).build.quota [0, 0] = 6 := by
    rw [hb₄₅₀, ← hb₄₂₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₄₂.trees 0).build) (p := [0, 0]) (q := [0, 0, 3]) (qq := 0)
      (by decide)
    rw [h1, hq00₄₂₀]
  -- Post-round-15 build facts, tree 1 (round-15 leaf create at `[0, 0, 3]`).
  have hb₄₅₁ : (G₄₅.trees 1).build =
      ((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0 := by
    have h1 : (G₄₅.trees 1).build = (G₄₄.trees 1).build := by
      rw [hG₄₅def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₄₃.trees 1).build = (G₄₂.trees 1).build := by
      rw [hG₄₃def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₄₄.trees 1).build =
        (G₄₃.trees 1).build.create [0, 0] [0, 0, 3] 0 := by
      rw [hG₄₄def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₄₃₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₄₂₁]
  have hcr₄₅₁ : (G₄₅.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3]} := by
    rw [hb₄₅₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₄₅₁ : (G₄₅.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₄₅.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₅₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₄₅₁]
  have hqR₄₅₁ : (G₄₅.trees 1).build.quota [] = 0 := by
    rw [hb₄₅₁, ← hb₄₂₁]
    have h2 := BuildState.create_quota_other
      (B := (G₄₂.trees 1).build) (p := [0, 0]) (q := [0, 0, 3]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₄₂₁
  have hns0₄₅₁ : (G₄₅.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₄₅.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₅₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₄₅₁]
  have hq0₄₅₁ : (G₄₅.trees 1).build.quota [0] = 0 := by
    rw [hb₄₅₁, ← hb₄₂₁]
    have h2 := BuildState.create_quota_other
      (B := (G₄₂.trees 1).build) (p := [0, 0]) (q := [0, 0, 3]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₄₂₁
  have hns1₄₅₁ : (G₄₅.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₄₅.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₅₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₄₅₁]
  have hq1₄₅₁ : (G₄₅.trees 1).build.quota [1] = 0 := by
    rw [hb₄₅₁, ← hb₄₂₁]
    have h2 := BuildState.create_quota_other
      (B := (G₄₂.trees 1).build) (p := [0, 0]) (q := [0, 0, 3]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₄₂₁
  have hns00₄₅₁ : (G₄₅.trees 1).build.nextSlot [0, 0] = 4 := by
    show Nat.find (exists_missing_slot (G₄₅.trees 1).build [0, 0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₅₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₄₅₁]
  have hq00₄₅₁ : (G₄₅.trees 1).build.quota [0, 0] = 4 := by
    rw [hb₄₅₁, ← hb₄₂₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₄₂.trees 1).build) (p := [0, 0]) (q := [0, 0, 3]) (qq := 0)
      (by decide)
    rw [h1, hq00₄₂₁]
  -- Post-round-15 build facts, tree 2 (round-15 leaf create at `[0, 0, 3]`).
  have hb₄₅₂ : (G₄₅.trees 2).build =
      ((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0 := by
    have h2 : (G₄₄.trees 2).build = (G₄₃.trees 2).build := by
      rw [hG₄₄def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₄₃.trees 2).build = (G₄₂.trees 2).build := by
      rw [hG₄₃def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₄₅.trees 2).build =
        (G₄₄.trees 2).build.create [0, 0] [0, 0, 3] 0 := by
      rw [hG₄₅def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₄₄₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₄₂₂]
  have hcr₄₅₂ : (G₄₅.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3]} := by
    rw [hb₄₅₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₄₅₂ : (G₄₅.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₄₅.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₅₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₄₅₂]
  have hqR₄₅₂ : (G₄₅.trees 2).build.quota [] = 0 := by
    rw [hb₄₅₂, ← hb₄₂₂]
    have h2 := BuildState.create_quota_other
      (B := (G₄₂.trees 2).build) (p := [0, 0]) (q := [0, 0, 3]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₄₂₂
  have hns0₄₅₂ : (G₄₅.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₄₅.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₅₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₄₅₂]
  have hq0₄₅₂ : (G₄₅.trees 2).build.quota [0] = 0 := by
    rw [hb₄₅₂, ← hb₄₂₂]
    have h2 := BuildState.create_quota_other
      (B := (G₄₂.trees 2).build) (p := [0, 0]) (q := [0, 0, 3]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₄₂₂
  have hns1₄₅₂ : (G₄₅.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₄₅.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₅₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₄₅₂]
  have hq1₄₅₂ : (G₄₅.trees 2).build.quota [1] = 0 := by
    rw [hb₄₅₂, ← hb₄₂₂]
    have h2 := BuildState.create_quota_other
      (B := (G₄₂.trees 2).build) (p := [0, 0]) (q := [0, 0, 3]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₄₂₂
  have hns00₄₅₂ : (G₄₅.trees 2).build.nextSlot [0, 0] = 4 := by
    show Nat.find (exists_missing_slot (G₄₅.trees 2).build [0, 0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₅₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₄₅₂]
  have hq00₄₅₂ : (G₄₅.trees 2).build.quota [0, 0] = 5 := by
    rw [hb₄₅₂, ← hb₄₂₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₄₂.trees 2).build) (p := [0, 0]) (q := [0, 0, 3]) (qq := 0)
      (by decide)
    rw [h1, hq00₄₂₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄,
    ⟨0, 1, 2, G₄₃, G₄₄, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₄₅, hentries₄₅, hunf₄₅,
    hb₄₅₀, hcr₄₅₀, hnsR₄₅₀, hqR₄₅₀, hns0₄₅₀, hq0₄₅₀, hns1₄₅₀, hq1₄₅₀, hns00₄₅₀, hq00₄₅₀,
    hb₄₅₁, hcr₄₅₁, hnsR₄₅₁, hqR₄₅₁, hns0₄₅₁, hq0₄₅₁, hns1₄₅₁, hq1₄₅₁, hns00₄₅₁, hq00₄₅₁,
    hb₄₅₂, hcr₄₅₂, hnsR₄₅₂, hqR₄₅₂, hns0₄₅₂, hq0₄₅₂, hns1₄₅₂, hq1₄₅₂, hns00₄₅₂, hq00₄₅₂,
    hpost₄₅⟩

end E3FifteenthRound

section E3SixteenthRound

/-- The leaf step at `[0, 0, 4]` on tree `0` after round 15: the fifth leaf step of the E3 family (round 16, `r = 15`), value `3 * 15 + 0 + 1 = 46`, parent `[0, 0]` created with positive quota and BFS-designated next slot `4`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_four_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 4)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 4])
    (hat : (G.trees t).region.tree.atPath [0, 0, 4] =
      some (WTree.node 0 (some (3 * 15 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 15 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 15 + t.val + 1)
        (WTree.node 0 (some (3 * 15 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 15 + t.val + 1,
    WTree.node 0 (some (3 * 15 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 15 + t.val + 1,
      WTree.node 0 (some (3 * 15 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 4]` on tree `1` after round 15: the fifth leaf step of the E3 family (round 16, `r = 15`), value `3 * 15 + 1 + 1 = 47`, parent `[0, 0]` created with positive quota and BFS-designated next slot `4`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_four_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 4)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 4])
    (hat : (G.trees t).region.tree.atPath [0, 0, 4] =
      some (WTree.node 0 (some (3 * 15 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 15 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 15 + t.val + 1)
        (WTree.node 0 (some (3 * 15 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 15 + t.val + 1,
    WTree.node 0 (some (3 * 15 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 15 + t.val + 1,
      WTree.node 0 (some (3 * 15 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 4]` on tree `2` after round 15: the fifth leaf step of the E3 family (round 16, `r = 15`), value `3 * 15 + 2 + 1 = 48`, parent `[0, 0]` created with positive quota and BFS-designated next slot `4`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_four_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 4)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 4])
    (hat : (G.trees t).region.tree.atPath [0, 0, 4] =
      some (WTree.node 0 (some (3 * 15 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 15 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 15 + t.val + 1)
        (WTree.node 0 (some (3 * 15 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 15 + t.val + 1,
    WTree.node 0 (some (3 * 15 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 15 + t.val + 1,
      WTree.node 0 (some (3 * 15 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 400000 in
/-- Round 16: the fifth leaf round (`r = 15`). After the fourth leaf
round (`bfsLeafRound_fifteen`), the three trees take leaf steps at
`[0, 0, 4]` in order `0, 1, 2` (values `46, 47, 48`; bounds `45 < 46`,
`46 < 47`, `47 < 48`), ending at bound `48`. The conclusion carries
the per-tree build equations (sixteen creates), the updated
nextSlot/quota at `[0, 0]` (`5` / `C₂ - 5`), and the fund +
region-tree preservation block for the next round. -/
theorem bfsLeafRound_sixteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      G₄₈.bound = 48 ∧
      (G₄₈.trees 0).play.entries = [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (1, 5), (0, 0)] ∧
      ¬ G₄₈.Complete ∧
      (G₄₈.trees 0).build =
        (((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0 ∧
      (G₄₈.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]} ∧
      (G₄₈.trees 0).build.nextSlot [] = 2 ∧
      (G₄₈.trees 0).build.quota [] = 0 ∧
      (G₄₈.trees 0).build.nextSlot [0] = 2 ∧
      (G₄₈.trees 0).build.quota [0] = 0 ∧
      (G₄₈.trees 0).build.nextSlot [1] = 7 ∧
      (G₄₈.trees 0).build.quota [1] = 0 ∧
      (G₄₈.trees 0).build.nextSlot [0, 0] = 5 ∧
      (G₄₈.trees 0).build.quota [0, 0] = 5 ∧
      (G₄₈.trees 1).build =
        (((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0 ∧
      (G₄₈.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]} ∧
      (G₄₈.trees 1).build.nextSlot [] = 2 ∧
      (G₄₈.trees 1).build.quota [] = 0 ∧
      (G₄₈.trees 1).build.nextSlot [0] = 3 ∧
      (G₄₈.trees 1).build.quota [0] = 0 ∧
      (G₄₈.trees 1).build.nextSlot [1] = 6 ∧
      (G₄₈.trees 1).build.quota [1] = 0 ∧
      (G₄₈.trees 1).build.nextSlot [0, 0] = 5 ∧
      (G₄₈.trees 1).build.quota [0, 0] = 3 ∧
      (G₄₈.trees 2).build =
        (((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0 ∧
      (G₄₈.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]} ∧
      (G₄₈.trees 2).build.nextSlot [] = 2 ∧
      (G₄₈.trees 2).build.quota [] = 0 ∧
      (G₄₈.trees 2).build.nextSlot [0] = 4 ∧
      (G₄₈.trees 2).build.quota [0] = 0 ∧
      (G₄₈.trees 2).build.nextSlot [1] = 5 ∧
      (G₄₈.trees 2).build.quota [1] = 0 ∧
      (G₄₈.trees 2).build.nextSlot [0, 0] = 5 ∧
      (G₄₈.trees 2).build.quota [0, 0] = 4 ∧
      ∀ (t : Fin 3),
        (G₄₈.trees t).fund = fund ∧
        (G₄₈.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 15 gives the focus phase plus the first four leaf rounds; the fifth leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅,
      hb₄₅, hent₄₅, _, hb₄₅₀, hcr₄₅₀, hnsR₄₅₀, hqR₄₅₀, hns0₄₅₀, hq0₄₅₀, hns1₄₅₀, hq1₄₅₀, hns00₄₅₀, hq00₄₅₀,
      hb₄₅₁, hcr₄₅₁, hnsR₄₅₁, hqR₄₅₁, hns0₄₅₁, hq0₄₅₁, hns1₄₅₁, hq1₄₅₁, hns00₄₅₁, hq00₄₅₁,
      hb₄₅₂, hcr₄₅₂, hnsR₄₅₂, hqR₄₅₂, hns0₄₅₂, hq0₄₅₂, hns1₄₅₂, hq1₄₅₂, hns00₄₅₂, hq00₄₅₂,
      hpost₄₅⟩ :=
    bfsLeafRound_fifteen hfund hTtab hσ
  have hG₄₅ : G₄₅.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₁₅
  have htreeG₄₅ : ∀ t : Fin 3,
      (G₄₅.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₄₅ t).2
  -- Step 1: tree 0 at `[0, 0, 4]` (bound 45, value 46).
  have hlab00_0 : (G₄₅.trees 0).region.labelAt [0, 0] = 1 := by
    have hat : (G₄₅.trees 0).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 0) := by
      rw [htreeG₄₅ 0]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₄₅.trees 0).build.quota [0, 0] := by
    rw [hq00₄₅₀]
    decide
  have hdes_0 : (G₄₅.trees 0).build.IsBfsDesignated [0, 0, 4] := by
    rw [hb₄₅₀]
    exact BuildState.isBfsDesignated_zero_zero_four_of_fifteen_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat00_0 : (G₄₅.trees 0).region.tree.atPath [0, 0, 4] =
      some (WTree.node 0 (some (3 * 15 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₄₅ 0]
    exact bfsTripleInitial_trees_atPath_zero_zero_four hfund 0
  have hfresh_0 : G₄₅.bound < 3 * 15 + (0 : Fin 3).val + 1 := by
    rw [hb₄₅]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_zero_four_t0
    hG₄₅ 0 hcr₄₅₀ hns00₄₅₀ hq_0 hdes_0 hat00_0 hfresh_0
  set G₄₆ := G₄₅.stepLeaf 0 [0, 0] (3 * 15 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 15 + (0 : Fin 3).val + 1)) []) hG₄₅ hfresh_0 with hG₄₆def
  have hG₄₆ : G₄₆.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₄₆ : G₄₆.bound = 46 := by
    have h := ThreeIterState.stepLeaf_bound G₄₅ 0 [0, 0] (3 * 15 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 15 + (0 : Fin 3).val + 1)) []) hG₄₅ hfresh_0
    rw [hb₄₅] at h
    exact h
  have hent₄₆ : (G₄₆.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (1, 5), (0, 0)] := by
    rw [hG₄₆def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₄₅.trees 0).play.entries
        ((G₄₅.trees 0).region.labelAt [0, 0])
        ((G₄₅.trees 0).build.quota [0, 0] - 1) 0 0 =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (1, 5), (0, 0)]
    rw [hent₄₅, hlab00_0, hq00₄₅₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₄₆₁ : (G₄₆.trees 1).build = (G₄₅.trees 1).build := by
    rw [hG₄₆def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₄₆₁ : (G₄₆.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3]} := by
    rw [hb₄₆₁]
    exact hcr₄₅₁
  have htreeG₄₆ : ∀ t : Fin 3,
      (G₄₆.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₄₆def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₄₅ t
  have hq00₄₆₁ : (G₄₆.trees 1).build.quota [0, 0] = 4 := by
    rw [hb₄₆₁]
    exact hq00₄₅₁
  have hns00₄₆₁ : (G₄₆.trees 1).build.nextSlot [0, 0] = 4 := by
    rw [hb₄₆₁]
    exact hns00₄₅₁
  -- Step 2: tree 1 at `[0, 0, 4]` (bound 46, value 47).
  have hlab00_1 : (G₄₆.trees 1).region.labelAt [0, 0] = 1 := by
    have hat : (G₄₆.trees 1).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 1) := by
      rw [htreeG₄₆ 1]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₄₆.trees 1).build.quota [0, 0] := by
    rw [hq00₄₆₁]
    decide
  have hdes_1 : (G₄₆.trees 1).build.IsBfsDesignated [0, 0, 4] := by
    rw [hb₄₆₁, hb₄₅₁]
    exact BuildState.isBfsDesignated_zero_zero_four_of_fifteen_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat00_1 : (G₄₆.trees 1).region.tree.atPath [0, 0, 4] =
      some (WTree.node 0 (some (3 * 15 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₄₆ 1]
    exact bfsTripleInitial_trees_atPath_zero_zero_four hfund 1
  have hfresh_1 : G₄₆.bound < 3 * 15 + (1 : Fin 3).val + 1 := by
    rw [hb₄₆]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_zero_four_t1
    hG₄₆ 1 hcr₄₆₁ hns00₄₆₁ hq_1 hdes_1 hat00_1 hfresh_1
  set G₄₇ := G₄₆.stepLeaf 1 [0, 0] (3 * 15 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 15 + (1 : Fin 3).val + 1)) []) hG₄₆ hfresh_1 with hG₄₇def
  have hG₄₇ : G₄₇.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₄₇ : G₄₇.bound = 47 := by
    have h := ThreeIterState.stepLeaf_bound G₄₆ 1 [0, 0] (3 * 15 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 15 + (1 : Fin 3).val + 1)) []) hG₄₆ hfresh_1
    rw [hb₄₆] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₄₆₂ : (G₄₆.trees 2).build = (G₄₅.trees 2).build := by
    rw [hG₄₆def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₄₇₂ : (G₄₇.trees 2).build = (G₄₆.trees 2).build := by
    rw [hG₄₇def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₄₇₂ : (G₄₇.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3]} := by
    rw [hb₄₇₂, hb₄₆₂]
    exact hcr₄₅₂
  have htreeG₄₇ : ∀ t : Fin 3,
      (G₄₇.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₄₇def, ThreeIterState.stepLeaf_region_tree, hG₄₆def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₄₅ t
  have hq00₄₇₂ : (G₄₇.trees 2).build.quota [0, 0] = 5 := by
    rw [hb₄₇₂, hb₄₆₂]
    exact hq00₄₅₂
  have hns00₄₇₂ : (G₄₇.trees 2).build.nextSlot [0, 0] = 4 := by
    rw [hb₄₇₂, hb₄₆₂]
    exact hns00₄₅₂
  -- Step 3: tree 2 at `[0, 0, 4]` (bound 47, value 48).
  have hlab00_2 : (G₄₇.trees 2).region.labelAt [0, 0] = 1 := by
    have hat : (G₄₇.trees 2).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 2) := by
      rw [htreeG₄₇ 2]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₄₇.trees 2).build.quota [0, 0] := by
    rw [hq00₄₇₂]
    decide
  have hdes_2 : (G₄₇.trees 2).build.IsBfsDesignated [0, 0, 4] := by
    rw [hb₄₇₂, hb₄₆₂, hb₄₅₂]
    exact BuildState.isBfsDesignated_zero_zero_four_of_fifteen_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat00_2 : (G₄₇.trees 2).region.tree.atPath [0, 0, 4] =
      some (WTree.node 0 (some (3 * 15 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₄₇ 2]
    exact bfsTripleInitial_trees_atPath_zero_zero_four hfund 2
  have hfresh_2 : G₄₇.bound < 3 * 15 + (2 : Fin 3).val + 1 := by
    rw [hb₄₇]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_zero_four_t2
    hG₄₇ 2 hcr₄₇₂ hns00₄₇₂ hq_2 hdes_2 hat00_2 hfresh_2
  set G₄₈ := G₄₇.stepLeaf 2 [0, 0] (3 * 15 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 15 + (2 : Fin 3).val + 1)) []) hG₄₇ hfresh_2 with hG₄₈def
  have hG₄₈ : G₄₈.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₄₈ : G₄₈.bound = 48 := by
    have h := ThreeIterState.stepLeaf_bound G₄₇ 2 [0, 0] (3 * 15 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 15 + (2 : Fin 3).val + 1)) []) hG₄₇ hfresh_2
    rw [hb₄₇] at h
    exact h
  -- Post-round-16 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₄₈ : (G₄₈.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (1, 5), (0, 0)] := by
    rw [hG₄₈def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₄₇def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₄₆
  have hunf₄₈ : ¬ G₄₈.Complete := by
    intro hcomp
    have hunf : (G₄₈.trees 0).play.Unfinished :=
      ⟨(1, 5), by rw [hentries₄₈]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₄₈ : ∀ t : Fin 3,
      (G₄₈.trees t).fund = fund ∧
      (G₄₈.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₄₈def, ThreeIterState.stepLeaf_fund, hG₄₇def,
        ThreeIterState.stepLeaf_fund, hG₄₆def, ThreeIterState.stepLeaf_fund]
      exact (hpost₄₅ t).1
    · rw [hG₄₈def, ThreeIterState.stepLeaf_region_tree, hG₄₇def,
        ThreeIterState.stepLeaf_region_tree, hG₄₆def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₄₅ t).2
  -- Post-round-16 build facts, tree 0 (round-16 leaf create at `[0, 0, 4]`).
  have hb₄₈₀ : (G₄₈.trees 0).build =
      (((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0 := by
    have h1 : (G₄₈.trees 0).build = (G₄₇.trees 0).build := by
      rw [hG₄₈def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₄₇.trees 0).build = (G₄₆.trees 0).build := by
      rw [hG₄₇def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₄₆.trees 0).build =
        (G₄₅.trees 0).build.create [0, 0] [0, 0, 4] 0 := by
      rw [hG₄₆def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₄₅₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₄₅₀]
  have hcr₄₈₀ : (G₄₈.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]} := by
    rw [hb₄₈₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₄₈₀ : (G₄₈.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₄₈.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₄₈₀]
  have hqR₄₈₀ : (G₄₈.trees 0).build.quota [] = 0 := by
    rw [hb₄₈₀, ← hb₄₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₄₅.trees 0).build) (p := [0, 0]) (q := [0, 0, 4]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₄₅₀
  have hns0₄₈₀ : (G₄₈.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₄₈.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₄₈₀]
  have hq0₄₈₀ : (G₄₈.trees 0).build.quota [0] = 0 := by
    rw [hb₄₈₀, ← hb₄₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₄₅.trees 0).build) (p := [0, 0]) (q := [0, 0, 4]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₄₅₀
  have hns1₄₈₀ : (G₄₈.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₄₈.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₄₈₀]
  have hq1₄₈₀ : (G₄₈.trees 0).build.quota [1] = 0 := by
    rw [hb₄₈₀, ← hb₄₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₄₅.trees 0).build) (p := [0, 0]) (q := [0, 0, 4]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₄₅₀
  have hns00₄₈₀ : (G₄₈.trees 0).build.nextSlot [0, 0] = 5 := by
    show Nat.find (exists_missing_slot (G₄₈.trees 0).build [0, 0]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₄₈₀]
  have hq00₄₈₀ : (G₄₈.trees 0).build.quota [0, 0] = 5 := by
    rw [hb₄₈₀, ← hb₄₅₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₄₅.trees 0).build) (p := [0, 0]) (q := [0, 0, 4]) (qq := 0)
      (by decide)
    rw [h1, hq00₄₅₀]
  -- Post-round-16 build facts, tree 1 (round-16 leaf create at `[0, 0, 4]`).
  have hb₄₈₁ : (G₄₈.trees 1).build =
      (((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0 := by
    have h1 : (G₄₈.trees 1).build = (G₄₇.trees 1).build := by
      rw [hG₄₈def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₄₆.trees 1).build = (G₄₅.trees 1).build := by
      rw [hG₄₆def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₄₇.trees 1).build =
        (G₄₆.trees 1).build.create [0, 0] [0, 0, 4] 0 := by
      rw [hG₄₇def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₄₆₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₄₅₁]
  have hcr₄₈₁ : (G₄₈.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]} := by
    rw [hb₄₈₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₄₈₁ : (G₄₈.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₄₈.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₄₈₁]
  have hqR₄₈₁ : (G₄₈.trees 1).build.quota [] = 0 := by
    rw [hb₄₈₁, ← hb₄₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₄₅.trees 1).build) (p := [0, 0]) (q := [0, 0, 4]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₄₅₁
  have hns0₄₈₁ : (G₄₈.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₄₈.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₄₈₁]
  have hq0₄₈₁ : (G₄₈.trees 1).build.quota [0] = 0 := by
    rw [hb₄₈₁, ← hb₄₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₄₅.trees 1).build) (p := [0, 0]) (q := [0, 0, 4]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₄₅₁
  have hns1₄₈₁ : (G₄₈.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₄₈.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₄₈₁]
  have hq1₄₈₁ : (G₄₈.trees 1).build.quota [1] = 0 := by
    rw [hb₄₈₁, ← hb₄₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₄₅.trees 1).build) (p := [0, 0]) (q := [0, 0, 4]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₄₅₁
  have hns00₄₈₁ : (G₄₈.trees 1).build.nextSlot [0, 0] = 5 := by
    show Nat.find (exists_missing_slot (G₄₈.trees 1).build [0, 0]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₄₈₁]
  have hq00₄₈₁ : (G₄₈.trees 1).build.quota [0, 0] = 3 := by
    rw [hb₄₈₁, ← hb₄₅₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₄₅.trees 1).build) (p := [0, 0]) (q := [0, 0, 4]) (qq := 0)
      (by decide)
    rw [h1, hq00₄₅₁]
  -- Post-round-16 build facts, tree 2 (round-16 leaf create at `[0, 0, 4]`).
  have hb₄₈₂ : (G₄₈.trees 2).build =
      (((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0 := by
    have h2 : (G₄₇.trees 2).build = (G₄₆.trees 2).build := by
      rw [hG₄₇def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₄₆.trees 2).build = (G₄₅.trees 2).build := by
      rw [hG₄₆def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₄₈.trees 2).build =
        (G₄₇.trees 2).build.create [0, 0] [0, 0, 4] 0 := by
      rw [hG₄₈def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₄₇₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₄₅₂]
  have hcr₄₈₂ : (G₄₈.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]} := by
    rw [hb₄₈₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₄₈₂ : (G₄₈.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₄₈.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₄₈₂]
  have hqR₄₈₂ : (G₄₈.trees 2).build.quota [] = 0 := by
    rw [hb₄₈₂, ← hb₄₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₄₅.trees 2).build) (p := [0, 0]) (q := [0, 0, 4]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₄₅₂
  have hns0₄₈₂ : (G₄₈.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₄₈.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₄₈₂]
  have hq0₄₈₂ : (G₄₈.trees 2).build.quota [0] = 0 := by
    rw [hb₄₈₂, ← hb₄₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₄₅.trees 2).build) (p := [0, 0]) (q := [0, 0, 4]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₄₅₂
  have hns1₄₈₂ : (G₄₈.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₄₈.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₄₈₂]
  have hq1₄₈₂ : (G₄₈.trees 2).build.quota [1] = 0 := by
    rw [hb₄₈₂, ← hb₄₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₄₅.trees 2).build) (p := [0, 0]) (q := [0, 0, 4]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₄₅₂
  have hns00₄₈₂ : (G₄₈.trees 2).build.nextSlot [0, 0] = 5 := by
    show Nat.find (exists_missing_slot (G₄₈.trees 2).build [0, 0]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₄₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₄₈₂]
  have hq00₄₈₂ : (G₄₈.trees 2).build.quota [0, 0] = 4 := by
    rw [hb₄₈₂, ← hb₄₅₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₄₅.trees 2).build) (p := [0, 0]) (q := [0, 0, 4]) (qq := 0)
      (by decide)
    rw [h1, hq00₄₅₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅,
    ⟨0, 1, 2, G₄₆, G₄₇, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₄₈, hentries₄₈, hunf₄₈,
    hb₄₈₀, hcr₄₈₀, hnsR₄₈₀, hqR₄₈₀, hns0₄₈₀, hq0₄₈₀, hns1₄₈₀, hq1₄₈₀, hns00₄₈₀, hq00₄₈₀,
    hb₄₈₁, hcr₄₈₁, hnsR₄₈₁, hqR₄₈₁, hns0₄₈₁, hq0₄₈₁, hns1₄₈₁, hq1₄₈₁, hns00₄₈₁, hq00₄₈₁,
    hb₄₈₂, hcr₄₈₂, hnsR₄₈₂, hqR₄₈₂, hns0₄₈₂, hq0₄₈₂, hns1₄₈₂, hq1₄₈₂, hns00₄₈₂, hq00₄₈₂,
    hpost₄₈⟩

end E3SixteenthRound

section E3SeventeenthRound

/-- The leaf step at `[0, 0, 5]` on tree `0` after round 16: the sixth leaf step of the E3 family (round 17, `r = 16`), value `3 * 16 + 0 + 1 = 49`, parent `[0, 0]` created with positive quota and BFS-designated next slot `5`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_five_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 5)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 5])
    (hat : (G.trees t).region.tree.atPath [0, 0, 5] =
      some (WTree.node 0 (some (3 * 16 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 16 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 16 + t.val + 1)
        (WTree.node 0 (some (3 * 16 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 16 + t.val + 1,
    WTree.node 0 (some (3 * 16 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 16 + t.val + 1,
      WTree.node 0 (some (3 * 16 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 5]` on tree `1` after round 16: the sixth leaf step of the E3 family (round 17, `r = 16`), value `3 * 16 + 1 + 1 = 50`, parent `[0, 0]` created with positive quota and BFS-designated next slot `5`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_five_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 5)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 5])
    (hat : (G.trees t).region.tree.atPath [0, 0, 5] =
      some (WTree.node 0 (some (3 * 16 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 16 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 16 + t.val + 1)
        (WTree.node 0 (some (3 * 16 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 16 + t.val + 1,
    WTree.node 0 (some (3 * 16 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 16 + t.val + 1,
      WTree.node 0 (some (3 * 16 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 5]` on tree `2` after round 16: the sixth leaf step of the E3 family (round 17, `r = 16`), value `3 * 16 + 2 + 1 = 51`, parent `[0, 0]` created with positive quota and BFS-designated next slot `5`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_five_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 5)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 5])
    (hat : (G.trees t).region.tree.atPath [0, 0, 5] =
      some (WTree.node 0 (some (3 * 16 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 16 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 16 + t.val + 1)
        (WTree.node 0 (some (3 * 16 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 16 + t.val + 1,
    WTree.node 0 (some (3 * 16 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 16 + t.val + 1,
      WTree.node 0 (some (3 * 16 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 400000 in
/-- Round 17: the sixth leaf round (`r = 16`). After the fifth leaf
round (`bfsLeafRound_sixteen`), the three trees take leaf steps at
`[0, 0, 5]` in order `0, 1, 2` (values `49, 50, 51`; bounds `48 < 49`,
`49 < 50`, `50 < 51`), ending at bound `51`. The conclusion carries
the per-tree build equations (seventeen creates), the updated
nextSlot/quota at `[0, 0]` (`6` / `C₂ - 6`), and the fund +
region-tree preservation block for the next round. -/
theorem bfsLeafRound_seventeen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₈.plays k), T₁.tab⟩ G₄₈ G₅₁ ∧
      G₅₁.bound = 51 ∧
      (G₅₁.trees 0).play.entries = [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 4), (0, 0)] ∧
      ¬ G₅₁.Complete ∧
      (G₅₁.trees 0).build =
        ((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0 ∧
      (G₅₁.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5]} ∧
      (G₅₁.trees 0).build.nextSlot [] = 2 ∧
      (G₅₁.trees 0).build.quota [] = 0 ∧
      (G₅₁.trees 0).build.nextSlot [0] = 2 ∧
      (G₅₁.trees 0).build.quota [0] = 0 ∧
      (G₅₁.trees 0).build.nextSlot [1] = 7 ∧
      (G₅₁.trees 0).build.quota [1] = 0 ∧
      (G₅₁.trees 0).build.nextSlot [0, 0] = 6 ∧
      (G₅₁.trees 0).build.quota [0, 0] = 4 ∧
      (G₅₁.trees 1).build =
        ((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0 ∧
      (G₅₁.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5]} ∧
      (G₅₁.trees 1).build.nextSlot [] = 2 ∧
      (G₅₁.trees 1).build.quota [] = 0 ∧
      (G₅₁.trees 1).build.nextSlot [0] = 3 ∧
      (G₅₁.trees 1).build.quota [0] = 0 ∧
      (G₅₁.trees 1).build.nextSlot [1] = 6 ∧
      (G₅₁.trees 1).build.quota [1] = 0 ∧
      (G₅₁.trees 1).build.nextSlot [0, 0] = 6 ∧
      (G₅₁.trees 1).build.quota [0, 0] = 2 ∧
      (G₅₁.trees 2).build =
        ((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0 ∧
      (G₅₁.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5]} ∧
      (G₅₁.trees 2).build.nextSlot [] = 2 ∧
      (G₅₁.trees 2).build.quota [] = 0 ∧
      (G₅₁.trees 2).build.nextSlot [0] = 4 ∧
      (G₅₁.trees 2).build.quota [0] = 0 ∧
      (G₅₁.trees 2).build.nextSlot [1] = 5 ∧
      (G₅₁.trees 2).build.quota [1] = 0 ∧
      (G₅₁.trees 2).build.nextSlot [0, 0] = 6 ∧
      (G₅₁.trees 2).build.quota [0, 0] = 3 ∧
      ∀ (t : Fin 3),
        (G₅₁.trees t).fund = fund ∧
        (G₅₁.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 16 gives the focus phase plus the first five leaf rounds; the sixth leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆,
      hb₄₈, hent₄₈, _, hb₄₈₀, hcr₄₈₀, hnsR₄₈₀, hqR₄₈₀, hns0₄₈₀, hq0₄₈₀, hns1₄₈₀, hq1₄₈₀, hns00₄₈₀, hq00₄₈₀,
      hb₄₈₁, hcr₄₈₁, hnsR₄₈₁, hqR₄₈₁, hns0₄₈₁, hq0₄₈₁, hns1₄₈₁, hq1₄₈₁, hns00₄₈₁, hq00₄₈₁,
      hb₄₈₂, hcr₄₈₂, hnsR₄₈₂, hqR₄₈₂, hns0₄₈₂, hq0₄₈₂, hns1₄₈₂, hq1₄₈₂, hns00₄₈₂, hq00₄₈₂,
      hpost₄₈⟩ :=
    bfsLeafRound_sixteen hfund hTtab hσ
  have hG₄₈ : G₄₈.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₁₆
  have htreeG₄₈ : ∀ t : Fin 3,
      (G₄₈.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₄₈ t).2
  -- Step 1: tree 0 at `[0, 0, 5]` (bound 48, value 49).
  have hlab00_0 : (G₄₈.trees 0).region.labelAt [0, 0] = 1 := by
    have hat : (G₄₈.trees 0).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 0) := by
      rw [htreeG₄₈ 0]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₄₈.trees 0).build.quota [0, 0] := by
    rw [hq00₄₈₀]
    decide
  have hdes_0 : (G₄₈.trees 0).build.IsBfsDesignated [0, 0, 5] := by
    rw [hb₄₈₀]
    exact BuildState.isBfsDesignated_zero_zero_five_of_sixteen_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat00_0 : (G₄₈.trees 0).region.tree.atPath [0, 0, 5] =
      some (WTree.node 0 (some (3 * 16 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₄₈ 0]
    exact bfsTripleInitial_trees_atPath_zero_zero_five hfund 0
  have hfresh_0 : G₄₈.bound < 3 * 16 + (0 : Fin 3).val + 1 := by
    rw [hb₄₈]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_zero_five_t0
    hG₄₈ 0 hcr₄₈₀ hns00₄₈₀ hq_0 hdes_0 hat00_0 hfresh_0
  set G₄₉ := G₄₈.stepLeaf 0 [0, 0] (3 * 16 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 16 + (0 : Fin 3).val + 1)) []) hG₄₈ hfresh_0 with hG₄₉def
  have hG₄₉ : G₄₉.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₄₉ : G₄₉.bound = 49 := by
    have h := ThreeIterState.stepLeaf_bound G₄₈ 0 [0, 0] (3 * 16 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 16 + (0 : Fin 3).val + 1)) []) hG₄₈ hfresh_0
    rw [hb₄₈] at h
    exact h
  have hent₄₉ : (G₄₉.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 4), (0, 0)] := by
    rw [hG₄₉def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₄₈.trees 0).play.entries
        ((G₄₈.trees 0).region.labelAt [0, 0])
        ((G₄₈.trees 0).build.quota [0, 0] - 1) 0 0 =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 4), (0, 0)]
    rw [hent₄₈, hlab00_0, hq00₄₈₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₄₉₁ : (G₄₉.trees 1).build = (G₄₈.trees 1).build := by
    rw [hG₄₉def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₄₉₁ : (G₄₉.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]} := by
    rw [hb₄₉₁]
    exact hcr₄₈₁
  have htreeG₄₉ : ∀ t : Fin 3,
      (G₄₉.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₄₉def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₄₈ t
  have hq00₄₉₁ : (G₄₉.trees 1).build.quota [0, 0] = 3 := by
    rw [hb₄₉₁]
    exact hq00₄₈₁
  have hns00₄₉₁ : (G₄₉.trees 1).build.nextSlot [0, 0] = 5 := by
    rw [hb₄₉₁]
    exact hns00₄₈₁
  -- Step 2: tree 1 at `[0, 0, 5]` (bound 49, value 50).
  have hlab00_1 : (G₄₉.trees 1).region.labelAt [0, 0] = 1 := by
    have hat : (G₄₉.trees 1).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 1) := by
      rw [htreeG₄₉ 1]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₄₉.trees 1).build.quota [0, 0] := by
    rw [hq00₄₉₁]
    decide
  have hdes_1 : (G₄₉.trees 1).build.IsBfsDesignated [0, 0, 5] := by
    rw [hb₄₉₁, hb₄₈₁]
    exact BuildState.isBfsDesignated_zero_zero_five_of_sixteen_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat00_1 : (G₄₉.trees 1).region.tree.atPath [0, 0, 5] =
      some (WTree.node 0 (some (3 * 16 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₄₉ 1]
    exact bfsTripleInitial_trees_atPath_zero_zero_five hfund 1
  have hfresh_1 : G₄₉.bound < 3 * 16 + (1 : Fin 3).val + 1 := by
    rw [hb₄₉]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_zero_five_t1
    hG₄₉ 1 hcr₄₉₁ hns00₄₉₁ hq_1 hdes_1 hat00_1 hfresh_1
  set G₅₀ := G₄₉.stepLeaf 1 [0, 0] (3 * 16 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 16 + (1 : Fin 3).val + 1)) []) hG₄₉ hfresh_1 with hG₅₀def
  have hG₅₀ : G₅₀.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₅₀ : G₅₀.bound = 50 := by
    have h := ThreeIterState.stepLeaf_bound G₄₉ 1 [0, 0] (3 * 16 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 16 + (1 : Fin 3).val + 1)) []) hG₄₉ hfresh_1
    rw [hb₄₉] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₄₉₂ : (G₄₉.trees 2).build = (G₄₈.trees 2).build := by
    rw [hG₄₉def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₅₀₂ : (G₅₀.trees 2).build = (G₄₉.trees 2).build := by
    rw [hG₅₀def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₅₀₂ : (G₅₀.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]} := by
    rw [hb₅₀₂, hb₄₉₂]
    exact hcr₄₈₂
  have htreeG₅₀ : ∀ t : Fin 3,
      (G₅₀.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₅₀def, ThreeIterState.stepLeaf_region_tree, hG₄₉def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₄₈ t
  have hq00₅₀₂ : (G₅₀.trees 2).build.quota [0, 0] = 4 := by
    rw [hb₅₀₂, hb₄₉₂]
    exact hq00₄₈₂
  have hns00₅₀₂ : (G₅₀.trees 2).build.nextSlot [0, 0] = 5 := by
    rw [hb₅₀₂, hb₄₉₂]
    exact hns00₄₈₂
  -- Step 3: tree 2 at `[0, 0, 5]` (bound 50, value 51).
  have hlab00_2 : (G₅₀.trees 2).region.labelAt [0, 0] = 1 := by
    have hat : (G₅₀.trees 2).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 2) := by
      rw [htreeG₅₀ 2]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₅₀.trees 2).build.quota [0, 0] := by
    rw [hq00₅₀₂]
    decide
  have hdes_2 : (G₅₀.trees 2).build.IsBfsDesignated [0, 0, 5] := by
    rw [hb₅₀₂, hb₄₉₂, hb₄₈₂]
    exact BuildState.isBfsDesignated_zero_zero_five_of_sixteen_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat00_2 : (G₅₀.trees 2).region.tree.atPath [0, 0, 5] =
      some (WTree.node 0 (some (3 * 16 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₅₀ 2]
    exact bfsTripleInitial_trees_atPath_zero_zero_five hfund 2
  have hfresh_2 : G₅₀.bound < 3 * 16 + (2 : Fin 3).val + 1 := by
    rw [hb₅₀]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_zero_five_t2
    hG₅₀ 2 hcr₅₀₂ hns00₅₀₂ hq_2 hdes_2 hat00_2 hfresh_2
  set G₅₁ := G₅₀.stepLeaf 2 [0, 0] (3 * 16 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 16 + (2 : Fin 3).val + 1)) []) hG₅₀ hfresh_2 with hG₅₁def
  have hG₅₁ : G₅₁.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₅₁ : G₅₁.bound = 51 := by
    have h := ThreeIterState.stepLeaf_bound G₅₀ 2 [0, 0] (3 * 16 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 16 + (2 : Fin 3).val + 1)) []) hG₅₀ hfresh_2
    rw [hb₅₀] at h
    exact h
  -- Post-round-17 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₅₁ : (G₅₁.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 4), (0, 0)] := by
    rw [hG₅₁def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₅₀def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₄₉
  have hunf₅₁ : ¬ G₅₁.Complete := by
    intro hcomp
    have hunf : (G₅₁.trees 0).play.Unfinished :=
      ⟨(1, 4), by rw [hentries₅₁]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₅₁ : ∀ t : Fin 3,
      (G₅₁.trees t).fund = fund ∧
      (G₅₁.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₅₁def, ThreeIterState.stepLeaf_fund, hG₅₀def,
        ThreeIterState.stepLeaf_fund, hG₄₉def, ThreeIterState.stepLeaf_fund]
      exact (hpost₄₈ t).1
    · rw [hG₅₁def, ThreeIterState.stepLeaf_region_tree, hG₅₀def,
        ThreeIterState.stepLeaf_region_tree, hG₄₉def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₄₈ t).2
  -- Post-round-17 build facts, tree 0 (round-17 leaf create at `[0, 0, 5]`).
  have hb₅₁₀ : (G₅₁.trees 0).build =
      ((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0 := by
    have h1 : (G₅₁.trees 0).build = (G₅₀.trees 0).build := by
      rw [hG₅₁def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₅₀.trees 0).build = (G₄₉.trees 0).build := by
      rw [hG₅₀def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₄₉.trees 0).build =
        (G₄₈.trees 0).build.create [0, 0] [0, 0, 5] 0 := by
      rw [hG₄₉def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₄₈₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₄₈₀]
  have hcr₅₁₀ : (G₅₁.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5]} := by
    rw [hb₅₁₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₅₁₀ : (G₅₁.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₅₁.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₁₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₅₁₀]
  have hqR₅₁₀ : (G₅₁.trees 0).build.quota [] = 0 := by
    rw [hb₅₁₀, ← hb₄₈₀]
    have h2 := BuildState.create_quota_other
      (B := (G₄₈.trees 0).build) (p := [0, 0]) (q := [0, 0, 5]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₄₈₀
  have hns0₅₁₀ : (G₅₁.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₅₁.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₁₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₅₁₀]
  have hq0₅₁₀ : (G₅₁.trees 0).build.quota [0] = 0 := by
    rw [hb₅₁₀, ← hb₄₈₀]
    have h2 := BuildState.create_quota_other
      (B := (G₄₈.trees 0).build) (p := [0, 0]) (q := [0, 0, 5]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₄₈₀
  have hns1₅₁₀ : (G₅₁.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₅₁.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₁₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₁₀]
  have hq1₅₁₀ : (G₅₁.trees 0).build.quota [1] = 0 := by
    rw [hb₅₁₀, ← hb₄₈₀]
    have h2 := BuildState.create_quota_other
      (B := (G₄₈.trees 0).build) (p := [0, 0]) (q := [0, 0, 5]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₄₈₀
  have hns00₅₁₀ : (G₅₁.trees 0).build.nextSlot [0, 0] = 6 := by
    show Nat.find (exists_missing_slot (G₅₁.trees 0).build [0, 0]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₁₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₁₀]
  have hq00₅₁₀ : (G₅₁.trees 0).build.quota [0, 0] = 4 := by
    rw [hb₅₁₀, ← hb₄₈₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₄₈.trees 0).build) (p := [0, 0]) (q := [0, 0, 5]) (qq := 0)
      (by decide)
    rw [h1, hq00₄₈₀]
  -- Post-round-17 build facts, tree 1 (round-17 leaf create at `[0, 0, 5]`).
  have hb₅₁₁ : (G₅₁.trees 1).build =
      ((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0 := by
    have h1 : (G₅₁.trees 1).build = (G₅₀.trees 1).build := by
      rw [hG₅₁def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₄₉.trees 1).build = (G₄₈.trees 1).build := by
      rw [hG₄₉def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₅₀.trees 1).build =
        (G₄₉.trees 1).build.create [0, 0] [0, 0, 5] 0 := by
      rw [hG₅₀def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₄₉₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₄₈₁]
  have hcr₅₁₁ : (G₅₁.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5]} := by
    rw [hb₅₁₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₅₁₁ : (G₅₁.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₅₁.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₁₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₅₁₁]
  have hqR₅₁₁ : (G₅₁.trees 1).build.quota [] = 0 := by
    rw [hb₅₁₁, ← hb₄₈₁]
    have h2 := BuildState.create_quota_other
      (B := (G₄₈.trees 1).build) (p := [0, 0]) (q := [0, 0, 5]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₄₈₁
  have hns0₅₁₁ : (G₅₁.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₅₁.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₁₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₅₁₁]
  have hq0₅₁₁ : (G₅₁.trees 1).build.quota [0] = 0 := by
    rw [hb₅₁₁, ← hb₄₈₁]
    have h2 := BuildState.create_quota_other
      (B := (G₄₈.trees 1).build) (p := [0, 0]) (q := [0, 0, 5]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₄₈₁
  have hns1₅₁₁ : (G₅₁.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₅₁.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₁₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₁₁]
  have hq1₅₁₁ : (G₅₁.trees 1).build.quota [1] = 0 := by
    rw [hb₅₁₁, ← hb₄₈₁]
    have h2 := BuildState.create_quota_other
      (B := (G₄₈.trees 1).build) (p := [0, 0]) (q := [0, 0, 5]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₄₈₁
  have hns00₅₁₁ : (G₅₁.trees 1).build.nextSlot [0, 0] = 6 := by
    show Nat.find (exists_missing_slot (G₅₁.trees 1).build [0, 0]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₁₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₁₁]
  have hq00₅₁₁ : (G₅₁.trees 1).build.quota [0, 0] = 2 := by
    rw [hb₅₁₁, ← hb₄₈₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₄₈.trees 1).build) (p := [0, 0]) (q := [0, 0, 5]) (qq := 0)
      (by decide)
    rw [h1, hq00₄₈₁]
  -- Post-round-17 build facts, tree 2 (round-17 leaf create at `[0, 0, 5]`).
  have hb₅₁₂ : (G₅₁.trees 2).build =
      ((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0 := by
    have h2 : (G₅₀.trees 2).build = (G₄₉.trees 2).build := by
      rw [hG₅₀def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₄₉.trees 2).build = (G₄₈.trees 2).build := by
      rw [hG₄₉def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₅₁.trees 2).build =
        (G₅₀.trees 2).build.create [0, 0] [0, 0, 5] 0 := by
      rw [hG₅₁def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₅₀₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₄₈₂]
  have hcr₅₁₂ : (G₅₁.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5]} := by
    rw [hb₅₁₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₅₁₂ : (G₅₁.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₅₁.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₁₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₅₁₂]
  have hqR₅₁₂ : (G₅₁.trees 2).build.quota [] = 0 := by
    rw [hb₅₁₂, ← hb₄₈₂]
    have h2 := BuildState.create_quota_other
      (B := (G₄₈.trees 2).build) (p := [0, 0]) (q := [0, 0, 5]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₄₈₂
  have hns0₅₁₂ : (G₅₁.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₅₁.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₁₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₅₁₂]
  have hq0₅₁₂ : (G₅₁.trees 2).build.quota [0] = 0 := by
    rw [hb₅₁₂, ← hb₄₈₂]
    have h2 := BuildState.create_quota_other
      (B := (G₄₈.trees 2).build) (p := [0, 0]) (q := [0, 0, 5]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₄₈₂
  have hns1₅₁₂ : (G₅₁.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₅₁.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₁₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₁₂]
  have hq1₅₁₂ : (G₅₁.trees 2).build.quota [1] = 0 := by
    rw [hb₅₁₂, ← hb₄₈₂]
    have h2 := BuildState.create_quota_other
      (B := (G₄₈.trees 2).build) (p := [0, 0]) (q := [0, 0, 5]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₄₈₂
  have hns00₅₁₂ : (G₅₁.trees 2).build.nextSlot [0, 0] = 6 := by
    show Nat.find (exists_missing_slot (G₅₁.trees 2).build [0, 0]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₁₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₁₂]
  have hq00₅₁₂ : (G₅₁.trees 2).build.quota [0, 0] = 3 := by
    rw [hb₅₁₂, ← hb₄₈₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₄₈.trees 2).build) (p := [0, 0]) (q := [0, 0, 5]) (qq := 0)
      (by decide)
    rw [h1, hq00₄₈₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆,
    ⟨0, 1, 2, G₄₉, G₅₀, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₅₁, hentries₅₁, hunf₅₁,
    hb₅₁₀, hcr₅₁₀, hnsR₅₁₀, hqR₅₁₀, hns0₅₁₀, hq0₅₁₀, hns1₅₁₀, hq1₅₁₀, hns00₅₁₀, hq00₅₁₀,
    hb₅₁₁, hcr₅₁₁, hnsR₅₁₁, hqR₅₁₁, hns0₅₁₁, hq0₅₁₁, hns1₅₁₁, hq1₅₁₁, hns00₅₁₁, hq00₅₁₁,
    hb₅₁₂, hcr₅₁₂, hnsR₅₁₂, hqR₅₁₂, hns0₅₁₂, hq0₅₁₂, hns1₅₁₂, hq1₅₁₂, hns00₅₁₂, hq00₅₁₂,
    hpost₅₁⟩

end E3SeventeenthRound

section E3EighteenthRound

/-- The leaf step at `[0, 0, 6]` on tree `0` after round 17: the seventh leaf step of the E3 family (round 18, `r = 17`), value `3 * 17 + 0 + 1 = 52`, parent `[0, 0]` created with positive quota and BFS-designated next slot `6`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_six_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 6)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 6])
    (hat : (G.trees t).region.tree.atPath [0, 0, 6] =
      some (WTree.node 0 (some (3 * 17 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 17 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 17 + t.val + 1)
        (WTree.node 0 (some (3 * 17 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 17 + t.val + 1,
    WTree.node 0 (some (3 * 17 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 17 + t.val + 1,
      WTree.node 0 (some (3 * 17 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 6]` on tree `1` after round 17: the seventh leaf step of the E3 family (round 18, `r = 17`), value `3 * 17 + 1 + 1 = 53`, parent `[0, 0]` created with positive quota and BFS-designated next slot `6`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_six_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 6)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 6])
    (hat : (G.trees t).region.tree.atPath [0, 0, 6] =
      some (WTree.node 0 (some (3 * 17 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 17 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 17 + t.val + 1)
        (WTree.node 0 (some (3 * 17 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 17 + t.val + 1,
    WTree.node 0 (some (3 * 17 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 17 + t.val + 1,
      WTree.node 0 (some (3 * 17 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 6]` on tree `2` after round 17: the seventh leaf step of the E3 family (round 18, `r = 17`), value `3 * 17 + 2 + 1 = 54`, parent `[0, 0]` created with positive quota and BFS-designated next slot `6`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_six_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 6)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 6])
    (hat : (G.trees t).region.tree.atPath [0, 0, 6] =
      some (WTree.node 0 (some (3 * 17 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 17 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 17 + t.val + 1)
        (WTree.node 0 (some (3 * 17 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 17 + t.val + 1,
    WTree.node 0 (some (3 * 17 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 17 + t.val + 1,
      WTree.node 0 (some (3 * 17 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 400000 in
/-- Round 18: the seventh leaf round (`r = 17`). After the sixth leaf
round (`bfsLeafRound_seventeen`), the three trees take leaf steps at
`[0, 0, 6]` in order `0, 1, 2` (values `52, 53, 54`; bounds `51 < 52`,
`52 < 53`, `53 < 54`), ending at bound `54`. The conclusion carries
the per-tree build equations (eighteen creates), the updated
nextSlot/quota at `[0, 0]` (`7` / `C₂ - 7`), and the fund +
region-tree preservation block for the next round. -/
theorem bfsLeafRound_eighteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₈.plays k), T₁.tab⟩ G₄₈ G₅₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₁.plays k), T₁.tab⟩ G₅₁ G₅₄ ∧
      G₅₄.bound = 54 ∧
      (G₅₄.trees 0).play.entries = [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 3), (0, 0)] ∧
      ¬ G₅₄.Complete ∧
      (G₅₄.trees 0).build =
        (((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0 ∧
      (G₅₄.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6]} ∧
      (G₅₄.trees 0).build.nextSlot [] = 2 ∧
      (G₅₄.trees 0).build.quota [] = 0 ∧
      (G₅₄.trees 0).build.nextSlot [0] = 2 ∧
      (G₅₄.trees 0).build.quota [0] = 0 ∧
      (G₅₄.trees 0).build.nextSlot [1] = 7 ∧
      (G₅₄.trees 0).build.quota [1] = 0 ∧
      (G₅₄.trees 0).build.nextSlot [0, 0] = 7 ∧
      (G₅₄.trees 0).build.quota [0, 0] = 3 ∧
      (G₅₄.trees 1).build =
        (((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0 ∧
      (G₅₄.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6]} ∧
      (G₅₄.trees 1).build.nextSlot [] = 2 ∧
      (G₅₄.trees 1).build.quota [] = 0 ∧
      (G₅₄.trees 1).build.nextSlot [0] = 3 ∧
      (G₅₄.trees 1).build.quota [0] = 0 ∧
      (G₅₄.trees 1).build.nextSlot [1] = 6 ∧
      (G₅₄.trees 1).build.quota [1] = 0 ∧
      (G₅₄.trees 1).build.nextSlot [0, 0] = 7 ∧
      (G₅₄.trees 1).build.quota [0, 0] = 1 ∧
      (G₅₄.trees 2).build =
        (((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0 ∧
      (G₅₄.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6]} ∧
      (G₅₄.trees 2).build.nextSlot [] = 2 ∧
      (G₅₄.trees 2).build.quota [] = 0 ∧
      (G₅₄.trees 2).build.nextSlot [0] = 4 ∧
      (G₅₄.trees 2).build.quota [0] = 0 ∧
      (G₅₄.trees 2).build.nextSlot [1] = 5 ∧
      (G₅₄.trees 2).build.quota [1] = 0 ∧
      (G₅₄.trees 2).build.nextSlot [0, 0] = 7 ∧
      (G₅₄.trees 2).build.quota [0, 0] = 2 ∧
      ∀ (t : Fin 3),
        (G₅₄.trees t).fund = fund ∧
        (G₅₄.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 17 gives the focus phase plus the first six leaf rounds; the seventh leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇,
      hb₅₁, hent₅₁, _, hb₅₁₀, hcr₅₁₀, hnsR₅₁₀, hqR₅₁₀, hns0₅₁₀, hq0₅₁₀, hns1₅₁₀, hq1₅₁₀, hns00₅₁₀, hq00₅₁₀,
      hb₅₁₁, hcr₅₁₁, hnsR₅₁₁, hqR₅₁₁, hns0₅₁₁, hq0₅₁₁, hns1₅₁₁, hq1₅₁₁, hns00₅₁₁, hq00₅₁₁,
      hb₅₁₂, hcr₅₁₂, hnsR₅₁₂, hqR₅₁₂, hns0₅₁₂, hq0₅₁₂, hns1₅₁₂, hq1₅₁₂, hns00₅₁₂, hq00₅₁₂,
      hpost₅₁⟩ :=
    bfsLeafRound_seventeen hfund hTtab hσ
  have hG₅₁ : G₅₁.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₁₇
  have htreeG₅₁ : ∀ t : Fin 3,
      (G₅₁.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₅₁ t).2
  -- Step 1: tree 0 at `[0, 0, 6]` (bound 51, value 52).
  have hlab00_0 : (G₅₁.trees 0).region.labelAt [0, 0] = 1 := by
    have hat : (G₅₁.trees 0).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 0) := by
      rw [htreeG₅₁ 0]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₅₁.trees 0).build.quota [0, 0] := by
    rw [hq00₅₁₀]
    decide
  have hdes_0 : (G₅₁.trees 0).build.IsBfsDesignated [0, 0, 6] := by
    rw [hb₅₁₀]
    exact BuildState.isBfsDesignated_zero_zero_six_of_seventeen_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat00_0 : (G₅₁.trees 0).region.tree.atPath [0, 0, 6] =
      some (WTree.node 0 (some (3 * 17 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₅₁ 0]
    exact bfsTripleInitial_trees_atPath_zero_zero_six hfund 0
  have hfresh_0 : G₅₁.bound < 3 * 17 + (0 : Fin 3).val + 1 := by
    rw [hb₅₁]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_zero_six_t0
    hG₅₁ 0 hcr₅₁₀ hns00₅₁₀ hq_0 hdes_0 hat00_0 hfresh_0
  set G₅₂ := G₅₁.stepLeaf 0 [0, 0] (3 * 17 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 17 + (0 : Fin 3).val + 1)) []) hG₅₁ hfresh_0 with hG₅₂def
  have hG₅₂ : G₅₂.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₅₂ : G₅₂.bound = 52 := by
    have h := ThreeIterState.stepLeaf_bound G₅₁ 0 [0, 0] (3 * 17 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 17 + (0 : Fin 3).val + 1)) []) hG₅₁ hfresh_0
    rw [hb₅₁] at h
    exact h
  have hent₅₂ : (G₅₂.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 3), (0, 0)] := by
    rw [hG₅₂def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₅₁.trees 0).play.entries
        ((G₅₁.trees 0).region.labelAt [0, 0])
        ((G₅₁.trees 0).build.quota [0, 0] - 1) 0 0 =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 3), (0, 0)]
    rw [hent₅₁, hlab00_0, hq00₅₁₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₅₂₁ : (G₅₂.trees 1).build = (G₅₁.trees 1).build := by
    rw [hG₅₂def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₅₂₁ : (G₅₂.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5]} := by
    rw [hb₅₂₁]
    exact hcr₅₁₁
  have htreeG₅₂ : ∀ t : Fin 3,
      (G₅₂.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₅₂def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₅₁ t
  have hq00₅₂₁ : (G₅₂.trees 1).build.quota [0, 0] = 2 := by
    rw [hb₅₂₁]
    exact hq00₅₁₁
  have hns00₅₂₁ : (G₅₂.trees 1).build.nextSlot [0, 0] = 6 := by
    rw [hb₅₂₁]
    exact hns00₅₁₁
  -- Step 2: tree 1 at `[0, 0, 6]` (bound 52, value 53).
  have hlab00_1 : (G₅₂.trees 1).region.labelAt [0, 0] = 1 := by
    have hat : (G₅₂.trees 1).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 1) := by
      rw [htreeG₅₂ 1]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₅₂.trees 1).build.quota [0, 0] := by
    rw [hq00₅₂₁]
    decide
  have hdes_1 : (G₅₂.trees 1).build.IsBfsDesignated [0, 0, 6] := by
    rw [hb₅₂₁, hb₅₁₁]
    exact BuildState.isBfsDesignated_zero_zero_six_of_seventeen_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat00_1 : (G₅₂.trees 1).region.tree.atPath [0, 0, 6] =
      some (WTree.node 0 (some (3 * 17 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₅₂ 1]
    exact bfsTripleInitial_trees_atPath_zero_zero_six hfund 1
  have hfresh_1 : G₅₂.bound < 3 * 17 + (1 : Fin 3).val + 1 := by
    rw [hb₅₂]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_zero_six_t1
    hG₅₂ 1 hcr₅₂₁ hns00₅₂₁ hq_1 hdes_1 hat00_1 hfresh_1
  set G₅₃ := G₅₂.stepLeaf 1 [0, 0] (3 * 17 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 17 + (1 : Fin 3).val + 1)) []) hG₅₂ hfresh_1 with hG₅₃def
  have hG₅₃ : G₅₃.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₅₃ : G₅₃.bound = 53 := by
    have h := ThreeIterState.stepLeaf_bound G₅₂ 1 [0, 0] (3 * 17 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 17 + (1 : Fin 3).val + 1)) []) hG₅₂ hfresh_1
    rw [hb₅₂] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₅₂₂ : (G₅₂.trees 2).build = (G₅₁.trees 2).build := by
    rw [hG₅₂def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₅₃₂ : (G₅₃.trees 2).build = (G₅₂.trees 2).build := by
    rw [hG₅₃def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₅₃₂ : (G₅₃.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5]} := by
    rw [hb₅₃₂, hb₅₂₂]
    exact hcr₅₁₂
  have htreeG₅₃ : ∀ t : Fin 3,
      (G₅₃.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₅₃def, ThreeIterState.stepLeaf_region_tree, hG₅₂def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₅₁ t
  have hq00₅₃₂ : (G₅₃.trees 2).build.quota [0, 0] = 3 := by
    rw [hb₅₃₂, hb₅₂₂]
    exact hq00₅₁₂
  have hns00₅₃₂ : (G₅₃.trees 2).build.nextSlot [0, 0] = 6 := by
    rw [hb₅₃₂, hb₅₂₂]
    exact hns00₅₁₂
  -- Step 3: tree 2 at `[0, 0, 6]` (bound 53, value 54).
  have hlab00_2 : (G₅₃.trees 2).region.labelAt [0, 0] = 1 := by
    have hat : (G₅₃.trees 2).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 2) := by
      rw [htreeG₅₃ 2]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₅₃.trees 2).build.quota [0, 0] := by
    rw [hq00₅₃₂]
    decide
  have hdes_2 : (G₅₃.trees 2).build.IsBfsDesignated [0, 0, 6] := by
    rw [hb₅₃₂, hb₅₂₂, hb₅₁₂]
    exact BuildState.isBfsDesignated_zero_zero_six_of_seventeen_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat00_2 : (G₅₃.trees 2).region.tree.atPath [0, 0, 6] =
      some (WTree.node 0 (some (3 * 17 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₅₃ 2]
    exact bfsTripleInitial_trees_atPath_zero_zero_six hfund 2
  have hfresh_2 : G₅₃.bound < 3 * 17 + (2 : Fin 3).val + 1 := by
    rw [hb₅₃]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_zero_six_t2
    hG₅₃ 2 hcr₅₃₂ hns00₅₃₂ hq_2 hdes_2 hat00_2 hfresh_2
  set G₅₄ := G₅₃.stepLeaf 2 [0, 0] (3 * 17 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 17 + (2 : Fin 3).val + 1)) []) hG₅₃ hfresh_2 with hG₅₄def
  have hG₅₄ : G₅₄.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₅₄ : G₅₄.bound = 54 := by
    have h := ThreeIterState.stepLeaf_bound G₅₃ 2 [0, 0] (3 * 17 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 17 + (2 : Fin 3).val + 1)) []) hG₅₃ hfresh_2
    rw [hb₅₃] at h
    exact h
  -- Post-round-18 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₅₄ : (G₅₄.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 3), (0, 0)] := by
    rw [hG₅₄def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₅₃def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₅₂
  have hunf₅₄ : ¬ G₅₄.Complete := by
    intro hcomp
    have hunf : (G₅₄.trees 0).play.Unfinished :=
      ⟨(1, 3), by rw [hentries₅₄]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₅₄ : ∀ t : Fin 3,
      (G₅₄.trees t).fund = fund ∧
      (G₅₄.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₅₄def, ThreeIterState.stepLeaf_fund, hG₅₃def,
        ThreeIterState.stepLeaf_fund, hG₅₂def, ThreeIterState.stepLeaf_fund]
      exact (hpost₅₁ t).1
    · rw [hG₅₄def, ThreeIterState.stepLeaf_region_tree, hG₅₃def,
        ThreeIterState.stepLeaf_region_tree, hG₅₂def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₅₁ t).2
  -- Post-round-18 build facts, tree 0 (round-18 leaf create at `[0, 0, 6]`).
  have hb₅₄₀ : (G₅₄.trees 0).build =
      (((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0 := by
    have h1 : (G₅₄.trees 0).build = (G₅₃.trees 0).build := by
      rw [hG₅₄def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₅₃.trees 0).build = (G₅₂.trees 0).build := by
      rw [hG₅₃def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₅₂.trees 0).build =
        (G₅₁.trees 0).build.create [0, 0] [0, 0, 6] 0 := by
      rw [hG₅₂def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₅₁₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₅₁₀]
  have hcr₅₄₀ : (G₅₄.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6]} := by
    rw [hb₅₄₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₅₄₀ : (G₅₄.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₅₄.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₅₄₀]
  have hqR₅₄₀ : (G₅₄.trees 0).build.quota [] = 0 := by
    rw [hb₅₄₀, ← hb₅₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₅₁.trees 0).build) (p := [0, 0]) (q := [0, 0, 6]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₅₁₀
  have hns0₅₄₀ : (G₅₄.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₅₄.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₅₄₀]
  have hq0₅₄₀ : (G₅₄.trees 0).build.quota [0] = 0 := by
    rw [hb₅₄₀, ← hb₅₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₅₁.trees 0).build) (p := [0, 0]) (q := [0, 0, 6]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₅₁₀
  have hns1₅₄₀ : (G₅₄.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₅₄.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₄₀]
  have hq1₅₄₀ : (G₅₄.trees 0).build.quota [1] = 0 := by
    rw [hb₅₄₀, ← hb₅₁₀]
    have h2 := BuildState.create_quota_other
      (B := (G₅₁.trees 0).build) (p := [0, 0]) (q := [0, 0, 6]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₅₁₀
  have hns00₅₄₀ : (G₅₄.trees 0).build.nextSlot [0, 0] = 7 := by
    show Nat.find (exists_missing_slot (G₅₄.trees 0).build [0, 0]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₄₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₄₀]
  have hq00₅₄₀ : (G₅₄.trees 0).build.quota [0, 0] = 3 := by
    rw [hb₅₄₀, ← hb₅₁₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₅₁.trees 0).build) (p := [0, 0]) (q := [0, 0, 6]) (qq := 0)
      (by decide)
    rw [h1, hq00₅₁₀]
  -- Post-round-18 build facts, tree 1 (round-18 leaf create at `[0, 0, 6]`).
  have hb₅₄₁ : (G₅₄.trees 1).build =
      (((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0 := by
    have h1 : (G₅₄.trees 1).build = (G₅₃.trees 1).build := by
      rw [hG₅₄def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₅₂.trees 1).build = (G₅₁.trees 1).build := by
      rw [hG₅₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₅₃.trees 1).build =
        (G₅₂.trees 1).build.create [0, 0] [0, 0, 6] 0 := by
      rw [hG₅₃def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₅₂₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₅₁₁]
  have hcr₅₄₁ : (G₅₄.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6]} := by
    rw [hb₅₄₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₅₄₁ : (G₅₄.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₅₄.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₅₄₁]
  have hqR₅₄₁ : (G₅₄.trees 1).build.quota [] = 0 := by
    rw [hb₅₄₁, ← hb₅₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₅₁.trees 1).build) (p := [0, 0]) (q := [0, 0, 6]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₅₁₁
  have hns0₅₄₁ : (G₅₄.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₅₄.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₅₄₁]
  have hq0₅₄₁ : (G₅₄.trees 1).build.quota [0] = 0 := by
    rw [hb₅₄₁, ← hb₅₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₅₁.trees 1).build) (p := [0, 0]) (q := [0, 0, 6]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₅₁₁
  have hns1₅₄₁ : (G₅₄.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₅₄.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₄₁]
  have hq1₅₄₁ : (G₅₄.trees 1).build.quota [1] = 0 := by
    rw [hb₅₄₁, ← hb₅₁₁]
    have h2 := BuildState.create_quota_other
      (B := (G₅₁.trees 1).build) (p := [0, 0]) (q := [0, 0, 6]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₅₁₁
  have hns00₅₄₁ : (G₅₄.trees 1).build.nextSlot [0, 0] = 7 := by
    show Nat.find (exists_missing_slot (G₅₄.trees 1).build [0, 0]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₄₁]
  have hq00₅₄₁ : (G₅₄.trees 1).build.quota [0, 0] = 1 := by
    rw [hb₅₄₁, ← hb₅₁₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₅₁.trees 1).build) (p := [0, 0]) (q := [0, 0, 6]) (qq := 0)
      (by decide)
    rw [h1, hq00₅₁₁]
  -- Post-round-18 build facts, tree 2 (round-18 leaf create at `[0, 0, 6]`).
  have hb₅₄₂ : (G₅₄.trees 2).build =
      (((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0 := by
    have h2 : (G₅₃.trees 2).build = (G₅₂.trees 2).build := by
      rw [hG₅₃def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₅₂.trees 2).build = (G₅₁.trees 2).build := by
      rw [hG₅₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₅₄.trees 2).build =
        (G₅₃.trees 2).build.create [0, 0] [0, 0, 6] 0 := by
      rw [hG₅₄def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₅₃₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₅₁₂]
  have hcr₅₄₂ : (G₅₄.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6]} := by
    rw [hb₅₄₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₅₄₂ : (G₅₄.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₅₄.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₅₄₂]
  have hqR₅₄₂ : (G₅₄.trees 2).build.quota [] = 0 := by
    rw [hb₅₄₂, ← hb₅₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₅₁.trees 2).build) (p := [0, 0]) (q := [0, 0, 6]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₅₁₂
  have hns0₅₄₂ : (G₅₄.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₅₄.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₅₄₂]
  have hq0₅₄₂ : (G₅₄.trees 2).build.quota [0] = 0 := by
    rw [hb₅₄₂, ← hb₅₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₅₁.trees 2).build) (p := [0, 0]) (q := [0, 0, 6]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₅₁₂
  have hns1₅₄₂ : (G₅₄.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₅₄.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₄₂]
  have hq1₅₄₂ : (G₅₄.trees 2).build.quota [1] = 0 := by
    rw [hb₅₄₂, ← hb₅₁₂]
    have h2 := BuildState.create_quota_other
      (B := (G₅₁.trees 2).build) (p := [0, 0]) (q := [0, 0, 6]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₅₁₂
  have hns00₅₄₂ : (G₅₄.trees 2).build.nextSlot [0, 0] = 7 := by
    show Nat.find (exists_missing_slot (G₅₄.trees 2).build [0, 0]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₄₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₄₂]
  have hq00₅₄₂ : (G₅₄.trees 2).build.quota [0, 0] = 2 := by
    rw [hb₅₄₂, ← hb₅₁₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₅₁.trees 2).build) (p := [0, 0]) (q := [0, 0, 6]) (qq := 0)
      (by decide)
    rw [h1, hq00₅₁₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇,
    ⟨0, 1, 2, G₅₂, G₅₃, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₅₄, hentries₅₄, hunf₅₄,
    hb₅₄₀, hcr₅₄₀, hnsR₅₄₀, hqR₅₄₀, hns0₅₄₀, hq0₅₄₀, hns1₅₄₀, hq1₅₄₀, hns00₅₄₀, hq00₅₄₀,
    hb₅₄₁, hcr₅₄₁, hnsR₅₄₁, hqR₅₄₁, hns0₅₄₁, hq0₅₄₁, hns1₅₄₁, hq1₅₄₁, hns00₅₄₁, hq00₅₄₁,
    hb₅₄₂, hcr₅₄₂, hnsR₅₄₂, hqR₅₄₂, hns0₅₄₂, hq0₅₄₂, hns1₅₄₂, hq1₅₄₂, hns00₅₄₂, hq00₅₄₂,
    hpost₅₄⟩

end E3EighteenthRound

section E3NineteenthRound

/-- The leaf step at `[0, 0, 7]` on tree `0` after round 18: the eighth leaf step of the E3 family (round 19, `r = 18`), value `3 * 18 + 0 + 1 = 55`, parent `[0, 0]` created with positive quota and BFS-designated next slot `7`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_seven_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 7)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 7])
    (hat : (G.trees t).region.tree.atPath [0, 0, 7] =
      some (WTree.node 0 (some (3 * 18 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 18 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 18 + t.val + 1)
        (WTree.node 0 (some (3 * 18 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 18 + t.val + 1,
    WTree.node 0 (some (3 * 18 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 18 + t.val + 1,
      WTree.node 0 (some (3 * 18 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 7]` on tree `1` after round 18: the eighth leaf step of the E3 family (round 19, `r = 18`), value `3 * 18 + 1 + 1 = 56`, parent `[0, 0]` created with positive quota and BFS-designated next slot `7`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_seven_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 7)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 7])
    (hat : (G.trees t).region.tree.atPath [0, 0, 7] =
      some (WTree.node 0 (some (3 * 18 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 18 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 18 + t.val + 1)
        (WTree.node 0 (some (3 * 18 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 18 + t.val + 1,
    WTree.node 0 (some (3 * 18 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 18 + t.val + 1,
      WTree.node 0 (some (3 * 18 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 7]` on tree `2` after round 18: the eighth leaf step of the E3 family (round 19, `r = 18`), value `3 * 18 + 2 + 1 = 57`, parent `[0, 0]` created with positive quota and BFS-designated next slot `7`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_seven_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 7)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 7])
    (hat : (G.trees t).region.tree.atPath [0, 0, 7] =
      some (WTree.node 0 (some (3 * 18 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 18 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 18 + t.val + 1)
        (WTree.node 0 (some (3 * 18 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 18 + t.val + 1,
    WTree.node 0 (some (3 * 18 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 18 + t.val + 1,
      WTree.node 0 (some (3 * 18 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 400000 in
/-- Round 19: the eighth leaf round (`r = 18`). After the seventh leaf
round (`bfsLeafRound_eighteen`), the three trees take leaf steps at
`[0, 0, 7]` in order `0, 1, 2` (values `55, 56, 57`; bounds `54 < 55`,
`55 < 56`, `56 < 57`), ending at bound `57`. The conclusion carries
the per-tree build equations (nineteen creates), the updated
nextSlot/quota at `[0, 0]` (`8` / `C₂ - 8`), and the fund +
region-tree preservation block for the next round. -/
theorem bfsLeafRound_nineteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₈.plays k), T₁.tab⟩ G₄₈ G₅₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₁.plays k), T₁.tab⟩ G₅₁ G₅₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₄.plays k), T₁.tab⟩ G₅₄ G₅₇ ∧
      G₅₇.bound = 57 ∧
      (G₅₇.trees 0).play.entries = [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 2), (0, 0)] ∧
      ¬ G₅₇.Complete ∧
      (G₅₇.trees 0).build =
        ((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0 ∧
      (G₅₇.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7]} ∧
      (G₅₇.trees 0).build.nextSlot [] = 2 ∧
      (G₅₇.trees 0).build.quota [] = 0 ∧
      (G₅₇.trees 0).build.nextSlot [0] = 2 ∧
      (G₅₇.trees 0).build.quota [0] = 0 ∧
      (G₅₇.trees 0).build.nextSlot [1] = 7 ∧
      (G₅₇.trees 0).build.quota [1] = 0 ∧
      (G₅₇.trees 0).build.nextSlot [0, 0] = 8 ∧
      (G₅₇.trees 0).build.quota [0, 0] = 2 ∧
      (G₅₇.trees 1).build =
        ((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0 ∧
      (G₅₇.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7]} ∧
      (G₅₇.trees 1).build.nextSlot [] = 2 ∧
      (G₅₇.trees 1).build.quota [] = 0 ∧
      (G₅₇.trees 1).build.nextSlot [0] = 3 ∧
      (G₅₇.trees 1).build.quota [0] = 0 ∧
      (G₅₇.trees 1).build.nextSlot [1] = 6 ∧
      (G₅₇.trees 1).build.quota [1] = 0 ∧
      (G₅₇.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₅₇.trees 1).build.quota [0, 0] = 0 ∧
      (G₅₇.trees 2).build =
        ((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0 ∧
      (G₅₇.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7]} ∧
      (G₅₇.trees 2).build.nextSlot [] = 2 ∧
      (G₅₇.trees 2).build.quota [] = 0 ∧
      (G₅₇.trees 2).build.nextSlot [0] = 4 ∧
      (G₅₇.trees 2).build.quota [0] = 0 ∧
      (G₅₇.trees 2).build.nextSlot [1] = 5 ∧
      (G₅₇.trees 2).build.quota [1] = 0 ∧
      (G₅₇.trees 2).build.nextSlot [0, 0] = 8 ∧
      (G₅₇.trees 2).build.quota [0, 0] = 1 ∧
      ∀ (t : Fin 3),
        (G₅₇.trees t).fund = fund ∧
        (G₅₇.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 18 gives the focus phase plus the first seven leaf rounds; the eighth leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈,
      hb₅₄, hent₅₄, _, hb₅₄₀, hcr₅₄₀, hnsR₅₄₀, hqR₅₄₀, hns0₅₄₀, hq0₅₄₀, hns1₅₄₀, hq1₅₄₀, hns00₅₄₀, hq00₅₄₀,
      hb₅₄₁, hcr₅₄₁, hnsR₅₄₁, hqR₅₄₁, hns0₅₄₁, hq0₅₄₁, hns1₅₄₁, hq1₅₄₁, hns00₅₄₁, hq00₅₄₁,
      hb₅₄₂, hcr₅₄₂, hnsR₅₄₂, hqR₅₄₂, hns0₅₄₂, hq0₅₄₂, hns1₅₄₂, hq1₅₄₂, hns00₅₄₂, hq00₅₄₂,
      hpost₅₄⟩ :=
    bfsLeafRound_eighteen hfund hTtab hσ
  have hG₅₄ : G₅₄.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₁₈
  have htreeG₅₄ : ∀ t : Fin 3,
      (G₅₄.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₅₄ t).2
  -- Step 1: tree 0 at `[0, 0, 7]` (bound 54, value 55).
  have hlab00_0 : (G₅₄.trees 0).region.labelAt [0, 0] = 1 := by
    have hat : (G₅₄.trees 0).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 0) := by
      rw [htreeG₅₄ 0]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₅₄.trees 0).build.quota [0, 0] := by
    rw [hq00₅₄₀]
    decide
  have hdes_0 : (G₅₄.trees 0).build.IsBfsDesignated [0, 0, 7] := by
    rw [hb₅₄₀]
    exact BuildState.isBfsDesignated_zero_zero_seven_of_eighteen_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat00_0 : (G₅₄.trees 0).region.tree.atPath [0, 0, 7] =
      some (WTree.node 0 (some (3 * 18 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₅₄ 0]
    exact bfsTripleInitial_trees_atPath_zero_zero_seven hfund 0
  have hfresh_0 : G₅₄.bound < 3 * 18 + (0 : Fin 3).val + 1 := by
    rw [hb₅₄]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_zero_seven_t0
    hG₅₄ 0 hcr₅₄₀ hns00₅₄₀ hq_0 hdes_0 hat00_0 hfresh_0
  set G₅₅ := G₅₄.stepLeaf 0 [0, 0] (3 * 18 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 18 + (0 : Fin 3).val + 1)) []) hG₅₄ hfresh_0 with hG₅₅def
  have hG₅₅ : G₅₅.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₅₅ : G₅₅.bound = 55 := by
    have h := ThreeIterState.stepLeaf_bound G₅₄ 0 [0, 0] (3 * 18 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 18 + (0 : Fin 3).val + 1)) []) hG₅₄ hfresh_0
    rw [hb₅₄] at h
    exact h
  have hent₅₅ : (G₅₅.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 2), (0, 0)] := by
    rw [hG₅₅def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₅₄.trees 0).play.entries
        ((G₅₄.trees 0).region.labelAt [0, 0])
        ((G₅₄.trees 0).build.quota [0, 0] - 1) 0 0 =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 2), (0, 0)]
    rw [hent₅₄, hlab00_0, hq00₅₄₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₅₅₁ : (G₅₅.trees 1).build = (G₅₄.trees 1).build := by
    rw [hG₅₅def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₅₅₁ : (G₅₅.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6]} := by
    rw [hb₅₅₁]
    exact hcr₅₄₁
  have htreeG₅₅ : ∀ t : Fin 3,
      (G₅₅.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₅₅def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₅₄ t
  have hq00₅₅₁ : (G₅₅.trees 1).build.quota [0, 0] = 1 := by
    rw [hb₅₅₁]
    exact hq00₅₄₁
  have hns00₅₅₁ : (G₅₅.trees 1).build.nextSlot [0, 0] = 7 := by
    rw [hb₅₅₁]
    exact hns00₅₄₁
  -- Step 2: tree 1 at `[0, 0, 7]` (bound 55, value 56).
  have hlab00_1 : (G₅₅.trees 1).region.labelAt [0, 0] = 1 := by
    have hat : (G₅₅.trees 1).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 1) := by
      rw [htreeG₅₅ 1]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₅₅.trees 1).build.quota [0, 0] := by
    rw [hq00₅₅₁]
    decide
  have hdes_1 : (G₅₅.trees 1).build.IsBfsDesignated [0, 0, 7] := by
    rw [hb₅₅₁, hb₅₄₁]
    exact BuildState.isBfsDesignated_zero_zero_seven_of_eighteen_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat00_1 : (G₅₅.trees 1).region.tree.atPath [0, 0, 7] =
      some (WTree.node 0 (some (3 * 18 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₅₅ 1]
    exact bfsTripleInitial_trees_atPath_zero_zero_seven hfund 1
  have hfresh_1 : G₅₅.bound < 3 * 18 + (1 : Fin 3).val + 1 := by
    rw [hb₅₅]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_zero_seven_t1
    hG₅₅ 1 hcr₅₅₁ hns00₅₅₁ hq_1 hdes_1 hat00_1 hfresh_1
  set G₅₆ := G₅₅.stepLeaf 1 [0, 0] (3 * 18 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 18 + (1 : Fin 3).val + 1)) []) hG₅₅ hfresh_1 with hG₅₆def
  have hG₅₆ : G₅₆.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₅₆ : G₅₆.bound = 56 := by
    have h := ThreeIterState.stepLeaf_bound G₅₅ 1 [0, 0] (3 * 18 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 18 + (1 : Fin 3).val + 1)) []) hG₅₅ hfresh_1
    rw [hb₅₅] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₅₅₂ : (G₅₅.trees 2).build = (G₅₄.trees 2).build := by
    rw [hG₅₅def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₅₆₂ : (G₅₆.trees 2).build = (G₅₅.trees 2).build := by
    rw [hG₅₆def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₅₆₂ : (G₅₆.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6]} := by
    rw [hb₅₆₂, hb₅₅₂]
    exact hcr₅₄₂
  have htreeG₅₆ : ∀ t : Fin 3,
      (G₅₆.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₅₆def, ThreeIterState.stepLeaf_region_tree, hG₅₅def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₅₄ t
  have hq00₅₆₂ : (G₅₆.trees 2).build.quota [0, 0] = 2 := by
    rw [hb₅₆₂, hb₅₅₂]
    exact hq00₅₄₂
  have hns00₅₆₂ : (G₅₆.trees 2).build.nextSlot [0, 0] = 7 := by
    rw [hb₅₆₂, hb₅₅₂]
    exact hns00₅₄₂
  -- Step 3: tree 2 at `[0, 0, 7]` (bound 56, value 57).
  have hlab00_2 : (G₅₆.trees 2).region.labelAt [0, 0] = 1 := by
    have hat : (G₅₆.trees 2).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 2) := by
      rw [htreeG₅₆ 2]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₅₆.trees 2).build.quota [0, 0] := by
    rw [hq00₅₆₂]
    decide
  have hdes_2 : (G₅₆.trees 2).build.IsBfsDesignated [0, 0, 7] := by
    rw [hb₅₆₂, hb₅₅₂, hb₅₄₂]
    exact BuildState.isBfsDesignated_zero_zero_seven_of_eighteen_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat00_2 : (G₅₆.trees 2).region.tree.atPath [0, 0, 7] =
      some (WTree.node 0 (some (3 * 18 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₅₆ 2]
    exact bfsTripleInitial_trees_atPath_zero_zero_seven hfund 2
  have hfresh_2 : G₅₆.bound < 3 * 18 + (2 : Fin 3).val + 1 := by
    rw [hb₅₆]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_zero_seven_t2
    hG₅₆ 2 hcr₅₆₂ hns00₅₆₂ hq_2 hdes_2 hat00_2 hfresh_2
  set G₅₇ := G₅₆.stepLeaf 2 [0, 0] (3 * 18 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 18 + (2 : Fin 3).val + 1)) []) hG₅₆ hfresh_2 with hG₅₇def
  have hG₅₇ : G₅₇.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₅₇ : G₅₇.bound = 57 := by
    have h := ThreeIterState.stepLeaf_bound G₅₆ 2 [0, 0] (3 * 18 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 18 + (2 : Fin 3).val + 1)) []) hG₅₆ hfresh_2
    rw [hb₅₆] at h
    exact h
  -- Post-round-19 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₅₇ : (G₅₇.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 2), (0, 0)] := by
    rw [hG₅₇def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₅₆def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₅₅
  have hunf₅₇ : ¬ G₅₇.Complete := by
    intro hcomp
    have hunf : (G₅₇.trees 0).play.Unfinished :=
      ⟨(1, 2), by rw [hentries₅₇]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₅₇ : ∀ t : Fin 3,
      (G₅₇.trees t).fund = fund ∧
      (G₅₇.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₅₇def, ThreeIterState.stepLeaf_fund, hG₅₆def,
        ThreeIterState.stepLeaf_fund, hG₅₅def, ThreeIterState.stepLeaf_fund]
      exact (hpost₅₄ t).1
    · rw [hG₅₇def, ThreeIterState.stepLeaf_region_tree, hG₅₆def,
        ThreeIterState.stepLeaf_region_tree, hG₅₅def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₅₄ t).2
  -- Post-round-19 build facts, tree 0 (round-19 leaf create at `[0, 0, 7]`).
  have hb₅₇₀ : (G₅₇.trees 0).build =
      ((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0 := by
    have h1 : (G₅₇.trees 0).build = (G₅₆.trees 0).build := by
      rw [hG₅₇def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₅₆.trees 0).build = (G₅₅.trees 0).build := by
      rw [hG₅₆def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₅₅.trees 0).build =
        (G₅₄.trees 0).build.create [0, 0] [0, 0, 7] 0 := by
      rw [hG₅₅def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₅₄₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₅₄₀]
  have hcr₅₇₀ : (G₅₇.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7]} := by
    rw [hb₅₇₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₅₇₀ : (G₅₇.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₅₇.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₇₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₅₇₀]
  have hqR₅₇₀ : (G₅₇.trees 0).build.quota [] = 0 := by
    rw [hb₅₇₀, ← hb₅₄₀]
    have h2 := BuildState.create_quota_other
      (B := (G₅₄.trees 0).build) (p := [0, 0]) (q := [0, 0, 7]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₅₄₀
  have hns0₅₇₀ : (G₅₇.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₅₇.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₇₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₅₇₀]
  have hq0₅₇₀ : (G₅₇.trees 0).build.quota [0] = 0 := by
    rw [hb₅₇₀, ← hb₅₄₀]
    have h2 := BuildState.create_quota_other
      (B := (G₅₄.trees 0).build) (p := [0, 0]) (q := [0, 0, 7]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₅₄₀
  have hns1₅₇₀ : (G₅₇.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₅₇.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₇₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₇₀]
  have hq1₅₇₀ : (G₅₇.trees 0).build.quota [1] = 0 := by
    rw [hb₅₇₀, ← hb₅₄₀]
    have h2 := BuildState.create_quota_other
      (B := (G₅₄.trees 0).build) (p := [0, 0]) (q := [0, 0, 7]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₅₄₀
  have hns00₅₇₀ : (G₅₇.trees 0).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₅₇.trees 0).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₇₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₇₀]
  have hq00₅₇₀ : (G₅₇.trees 0).build.quota [0, 0] = 2 := by
    rw [hb₅₇₀, ← hb₅₄₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₅₄.trees 0).build) (p := [0, 0]) (q := [0, 0, 7]) (qq := 0)
      (by decide)
    rw [h1, hq00₅₄₀]
  -- Post-round-19 build facts, tree 1 (round-19 leaf create at `[0, 0, 7]`).
  have hb₅₇₁ : (G₅₇.trees 1).build =
      ((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0 := by
    have h1 : (G₅₇.trees 1).build = (G₅₆.trees 1).build := by
      rw [hG₅₇def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₅₅.trees 1).build = (G₅₄.trees 1).build := by
      rw [hG₅₅def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₅₆.trees 1).build =
        (G₅₅.trees 1).build.create [0, 0] [0, 0, 7] 0 := by
      rw [hG₅₆def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₅₅₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₅₄₁]
  have hcr₅₇₁ : (G₅₇.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7]} := by
    rw [hb₅₇₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₅₇₁ : (G₅₇.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₅₇.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₇₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₅₇₁]
  have hqR₅₇₁ : (G₅₇.trees 1).build.quota [] = 0 := by
    rw [hb₅₇₁, ← hb₅₄₁]
    have h2 := BuildState.create_quota_other
      (B := (G₅₄.trees 1).build) (p := [0, 0]) (q := [0, 0, 7]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₅₄₁
  have hns0₅₇₁ : (G₅₇.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₅₇.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₇₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₅₇₁]
  have hq0₅₇₁ : (G₅₇.trees 1).build.quota [0] = 0 := by
    rw [hb₅₇₁, ← hb₅₄₁]
    have h2 := BuildState.create_quota_other
      (B := (G₅₄.trees 1).build) (p := [0, 0]) (q := [0, 0, 7]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₅₄₁
  have hns1₅₇₁ : (G₅₇.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₅₇.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₇₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₇₁]
  have hq1₅₇₁ : (G₅₇.trees 1).build.quota [1] = 0 := by
    rw [hb₅₇₁, ← hb₅₄₁]
    have h2 := BuildState.create_quota_other
      (B := (G₅₄.trees 1).build) (p := [0, 0]) (q := [0, 0, 7]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₅₄₁
  have hns00₅₇₁ : (G₅₇.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₅₇.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₇₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₇₁]
  have hq00₅₇₁ : (G₅₇.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₅₇₁, ← hb₅₄₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₅₄.trees 1).build) (p := [0, 0]) (q := [0, 0, 7]) (qq := 0)
      (by decide)
    rw [h1, hq00₅₄₁]
  -- Post-round-19 build facts, tree 2 (round-19 leaf create at `[0, 0, 7]`).
  have hb₅₇₂ : (G₅₇.trees 2).build =
      ((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0 := by
    have h2 : (G₅₆.trees 2).build = (G₅₅.trees 2).build := by
      rw [hG₅₆def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₅₅.trees 2).build = (G₅₄.trees 2).build := by
      rw [hG₅₅def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₅₇.trees 2).build =
        (G₅₆.trees 2).build.create [0, 0] [0, 0, 7] 0 := by
      rw [hG₅₇def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₅₆₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₅₄₂]
  have hcr₅₇₂ : (G₅₇.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7]} := by
    rw [hb₅₇₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₅₇₂ : (G₅₇.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₅₇.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₇₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₅₇₂]
  have hqR₅₇₂ : (G₅₇.trees 2).build.quota [] = 0 := by
    rw [hb₅₇₂, ← hb₅₄₂]
    have h2 := BuildState.create_quota_other
      (B := (G₅₄.trees 2).build) (p := [0, 0]) (q := [0, 0, 7]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₅₄₂
  have hns0₅₇₂ : (G₅₇.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₅₇.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₇₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₅₇₂]
  have hq0₅₇₂ : (G₅₇.trees 2).build.quota [0] = 0 := by
    rw [hb₅₇₂, ← hb₅₄₂]
    have h2 := BuildState.create_quota_other
      (B := (G₅₄.trees 2).build) (p := [0, 0]) (q := [0, 0, 7]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₅₄₂
  have hns1₅₇₂ : (G₅₇.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₅₇.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₇₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₇₂]
  have hq1₅₇₂ : (G₅₇.trees 2).build.quota [1] = 0 := by
    rw [hb₅₇₂, ← hb₅₄₂]
    have h2 := BuildState.create_quota_other
      (B := (G₅₄.trees 2).build) (p := [0, 0]) (q := [0, 0, 7]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₅₄₂
  have hns00₅₇₂ : (G₅₇.trees 2).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₅₇.trees 2).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₇₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₅₇₂]
  have hq00₅₇₂ : (G₅₇.trees 2).build.quota [0, 0] = 1 := by
    rw [hb₅₇₂, ← hb₅₄₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₅₄.trees 2).build) (p := [0, 0]) (q := [0, 0, 7]) (qq := 0)
      (by decide)
    rw [h1, hq00₅₄₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈,
    ⟨0, 1, 2, G₅₅, G₅₆, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₅₇, hentries₅₇, hunf₅₇,
    hb₅₇₀, hcr₅₇₀, hnsR₅₇₀, hqR₅₇₀, hns0₅₇₀, hq0₅₇₀, hns1₅₇₀, hq1₅₇₀, hns00₅₇₀, hq00₅₇₀,
    hb₅₇₁, hcr₅₇₁, hnsR₅₇₁, hqR₅₇₁, hns0₅₇₁, hq0₅₇₁, hns1₅₇₁, hq1₅₇₁, hns00₅₇₁, hq00₅₇₁,
    hb₅₇₂, hcr₅₇₂, hnsR₅₇₂, hqR₅₇₂, hns0₅₇₂, hq0₅₇₂, hns1₅₇₂, hq1₅₇₂, hns00₅₇₂, hq00₅₇₂,
    hpost₅₇⟩

end E3NineteenthRound

section E3TwentiethRound

/-- The leaf step at `[0, 0, 8]` on tree `0` after round 19: the ninth leaf step of the E3 family (round 20, `r = 19`), value `3 * 19 + 0 + 1 = 58`, parent `[0, 0]` created with positive quota and BFS-designated next slot `8`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_eight_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 8)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 8])
    (hat : (G.trees t).region.tree.atPath [0, 0, 8] =
      some (WTree.node 0 (some (3 * 19 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 19 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 19 + t.val + 1)
        (WTree.node 0 (some (3 * 19 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 19 + t.val + 1,
    WTree.node 0 (some (3 * 19 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 19 + t.val + 1,
      WTree.node 0 (some (3 * 19 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 0]` on tree `1` after round 19: the ninth leaf step of the E3 family (round 20, `r = 19`), value `3 * 19 + 1 + 1 = 59`, parent `[0, 1]` created with positive quota and BFS-designated next slot `0` (tree `1`'s `[0, 0]` quota is spent, so the walk moves to `[0, 1]`). -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_zero_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 0)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 0])
    (hat : (G.trees t).region.tree.atPath [0, 1, 0] =
      some (WTree.node 0 (some (3 * 19 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 19 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 19 + t.val + 1)
        (WTree.node 0 (some (3 * 19 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 19 + t.val + 1,
    WTree.node 0 (some (3 * 19 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 19 + t.val + 1,
      WTree.node 0 (some (3 * 19 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 0, 8]` on tree `2` after round 19: the ninth leaf step of the E3 family (round 20, `r = 19`), value `3 * 19 + 2 + 1 = 60`, parent `[0, 0]` created with positive quota and BFS-designated next slot `8`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_eight_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 8)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 8])
    (hat : (G.trees t).region.tree.atPath [0, 0, 8] =
      some (WTree.node 0 (some (3 * 19 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 19 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 19 + t.val + 1)
        (WTree.node 0 (some (3 * 19 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 19 + t.val + 1,
    WTree.node 0 (some (3 * 19 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 19 + t.val + 1,
      WTree.node 0 (some (3 * 19 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 800000 in
/-- Round 20: the ninth leaf round (`r = 19`), the first non-uniform
one. After the eighth leaf round (`bfsLeafRound_nineteen`), tree `1`
steps at `[0, 1, 0]` (its `[0, 0]` quota is spent) while trees `0` and
`2` step at `[0, 0, 8]`, in order `0, 1, 2` (values `58, 59, 60`; bounds
`57 < 58`, `58 < 59`, `59 < 60`), ending at bound `60`. The conclusion
carries the per-tree build equations (twenty creates), the updated
nextSlot/quota at `[0, 0]` and `[0, 1]`, and the fund + region-tree
preservation block for the next round. -/
theorem bfsLeafRound_twenty
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₈.plays k), T₁.tab⟩ G₄₈ G₅₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₁.plays k), T₁.tab⟩ G₅₁ G₅₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₄.plays k), T₁.tab⟩ G₅₄ G₅₇ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₇.plays k), T₁.tab⟩ G₅₇ G₆₀ ∧
      G₆₀.bound = 60 ∧
      (G₆₀.trees 0).play.entries = [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0)] ∧
      ¬ G₆₀.Complete ∧
      (G₆₀.trees 0).build =
        (((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0 ∧
      (G₆₀.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8]} ∧
      (G₆₀.trees 0).build.nextSlot [] = 2 ∧
      (G₆₀.trees 0).build.quota [] = 0 ∧
      (G₆₀.trees 0).build.nextSlot [0] = 2 ∧
      (G₆₀.trees 0).build.quota [0] = 0 ∧
      (G₆₀.trees 0).build.nextSlot [1] = 7 ∧
      (G₆₀.trees 0).build.quota [1] = 0 ∧
      (G₆₀.trees 0).build.nextSlot [0, 0] = 9 ∧
      (G₆₀.trees 0).build.quota [0, 0] = 1 ∧
      (G₆₀.trees 0).build.nextSlot [0, 1] = 0 ∧
      (G₆₀.trees 0).build.quota [0, 1] = 11 ∧
      (G₆₀.trees 1).build =
        (((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0 ∧
      (G₆₀.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0]} ∧
      (G₆₀.trees 1).build.nextSlot [] = 2 ∧
      (G₆₀.trees 1).build.quota [] = 0 ∧
      (G₆₀.trees 1).build.nextSlot [0] = 3 ∧
      (G₆₀.trees 1).build.quota [0] = 0 ∧
      (G₆₀.trees 1).build.nextSlot [1] = 6 ∧
      (G₆₀.trees 1).build.quota [1] = 0 ∧
      (G₆₀.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₆₀.trees 1).build.quota [0, 0] = 0 ∧
      (G₆₀.trees 1).build.nextSlot [0, 1] = 1 ∧
      (G₆₀.trees 1).build.quota [0, 1] = 11 ∧
      (G₆₀.trees 2).build =
        (((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0 ∧
      (G₆₀.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8]} ∧
      (G₆₀.trees 2).build.nextSlot [] = 2 ∧
      (G₆₀.trees 2).build.quota [] = 0 ∧
      (G₆₀.trees 2).build.nextSlot [0] = 4 ∧
      (G₆₀.trees 2).build.quota [0] = 0 ∧
      (G₆₀.trees 2).build.nextSlot [1] = 5 ∧
      (G₆₀.trees 2).build.quota [1] = 0 ∧
      (G₆₀.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₆₀.trees 2).build.quota [0, 0] = 0 ∧
      (G₆₀.trees 2).build.nextSlot [0, 1] = 0 ∧
      (G₆₀.trees 2).build.quota [0, 1] = 13 ∧
      ∀ (t : Fin 3),
        (G₆₀.trees t).fund = fund ∧
        (G₆₀.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 19 gives the focus phase plus the first eight leaf rounds; the ninth leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉,
      hb₅₇, hent₅₇, _, hb₅₇₀, hcr₅₇₀, hnsR₅₇₀, hqR₅₇₀, hns0₅₇₀, hq0₅₇₀, hns1₅₇₀, hq1₅₇₀, hns00₅₇₀, hq00₅₇₀,
      hb₅₇₁, hcr₅₇₁, hnsR₅₇₁, hqR₅₇₁, hns0₅₇₁, hq0₅₇₁, hns1₅₇₁, hq1₅₇₁, hns00₅₇₁, hq00₅₇₁,
      hb₅₇₂, hcr₅₇₂, hnsR₅₇₂, hqR₅₇₂, hns0₅₇₂, hq0₅₇₂, hns1₅₇₂, hq1₅₇₂, hns00₅₇₂, hq00₅₇₂,
      hpost₅₇⟩ :=
    bfsLeafRound_nineteen hfund hTtab hσ
  have hG₅₇ : G₅₇.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₁₉
  have htreeG₅₇ : ∀ t : Fin 3,
      (G₅₇.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₅₇ t).2
  have hq01₅₇₀ : (G₅₇.trees 0).build.quota [0, 1] = 11 := by
    rw [hb₅₇₀]
    have h1 : (((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length)).quota [0, 1] = (e3TripleNodeZeroOne 0).children.length :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length))
      (p := [1]) (q := [1, 0]) (x := [0, 1]) (qq := (e3TripleNodeOneZero 0).children.length) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length))
      (p := [1]) (q := [1, 1]) (x := [0, 1]) (qq := (e3TripleNodeOneOne 0).children.length) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length))
      (p := [1]) (q := [1, 2]) (x := [0, 1]) (qq := (e3TripleNodeOneTwo 0).children.length) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length))
      (p := [1]) (q := [1, 3]) (x := [0, 1]) (qq := (e3TripleNodeOneThree 0).children.length) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length))
      (p := [1]) (q := [1, 4]) (x := [0, 1]) (qq := (e3TripleNodeOneFour 0).children.length) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length))
      (p := [1]) (q := [1, 5]) (x := [0, 1]) (qq := (e3TripleNodeOneFive 0 (by decide)).children.length) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length))
      (p := [1]) (q := [1, 6]) (x := [0, 1]) (qq := (e3TripleNodeOneSix 0 (by decide)).children.length) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length))
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0))
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0))
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0))
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0))
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0))
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0))
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0))
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    rw [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    decide
  have hq01₅₇₁ : (G₅₇.trees 1).build.quota [0, 1] = 12 := by
    rw [hb₅₇₁]
    have h1 : (((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length)).quota [0, 1] = (e3TripleNodeZeroOne 1).children.length :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length))
      (p := [0]) (q := [0, 2]) (x := [0, 1]) (qq := (e3TripleNodeZeroTwo 1 (by decide)).children.length) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length))
      (p := [1]) (q := [1, 0]) (x := [0, 1]) (qq := (e3TripleNodeOneZero 1).children.length) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length))
      (p := [1]) (q := [1, 1]) (x := [0, 1]) (qq := (e3TripleNodeOneOne 1).children.length) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length))
      (p := [1]) (q := [1, 2]) (x := [0, 1]) (qq := (e3TripleNodeOneTwo 1).children.length) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length))
      (p := [1]) (q := [1, 3]) (x := [0, 1]) (qq := (e3TripleNodeOneThree 1).children.length) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length))
      (p := [1]) (q := [1, 4]) (x := [0, 1]) (qq := (e3TripleNodeOneFour 1).children.length) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length))
      (p := [1]) (q := [1, 5]) (x := [0, 1]) (qq := (e3TripleNodeOneFive 1 (by decide)).children.length) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length))
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0))
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0))
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0))
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0))
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0))
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0))
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0))
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    rw [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    decide
  have hq01₅₇₂ : (G₅₇.trees 2).build.quota [0, 1] = 13 := by
    rw [hb₅₇₂]
    have h1 : (((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length)).quota [0, 1] = (e3TripleNodeZeroOne 2).children.length :=
      BuildState.create_quota_new
    have h2 := BuildState.create_quota_other
      (B := ((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length))
      (p := [0]) (q := [0, 2]) (x := [0, 1]) (qq := (e3TripleNodeZeroTwo 2 (by decide)).children.length) (by decide) (by decide)
    have h3 := BuildState.create_quota_other
      (B := (((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length))
      (p := [0]) (q := [0, 3]) (x := [0, 1]) (qq := (e3TripleNodeZeroThree 2 (by decide)).children.length) (by decide) (by decide)
    have h4 := BuildState.create_quota_other
      (B := ((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length))
      (p := [1]) (q := [1, 0]) (x := [0, 1]) (qq := (e3TripleNodeOneZero 2).children.length) (by decide) (by decide)
    have h5 := BuildState.create_quota_other
      (B := (((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length))
      (p := [1]) (q := [1, 1]) (x := [0, 1]) (qq := (e3TripleNodeOneOne 2).children.length) (by decide) (by decide)
    have h6 := BuildState.create_quota_other
      (B := ((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length))
      (p := [1]) (q := [1, 2]) (x := [0, 1]) (qq := (e3TripleNodeOneTwo 2).children.length) (by decide) (by decide)
    have h7 := BuildState.create_quota_other
      (B := (((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length))
      (p := [1]) (q := [1, 3]) (x := [0, 1]) (qq := (e3TripleNodeOneThree 2).children.length) (by decide) (by decide)
    have h8 := BuildState.create_quota_other
      (B := ((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length))
      (p := [1]) (q := [1, 4]) (x := [0, 1]) (qq := (e3TripleNodeOneFour 2).children.length) (by decide) (by decide)
    have h9 := BuildState.create_quota_other
      (B := (((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length))
      (p := [0, 0]) (q := [0, 0, 0]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h10 := BuildState.create_quota_other
      (B := ((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0))
      (p := [0, 0]) (q := [0, 0, 1]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h11 := BuildState.create_quota_other
      (B := (((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0))
      (p := [0, 0]) (q := [0, 0, 2]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h12 := BuildState.create_quota_other
      (B := ((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0))
      (p := [0, 0]) (q := [0, 0, 3]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h13 := BuildState.create_quota_other
      (B := (((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0))
      (p := [0, 0]) (q := [0, 0, 4]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h14 := BuildState.create_quota_other
      (B := ((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0))
      (p := [0, 0]) (q := [0, 0, 5]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h15 := BuildState.create_quota_other
      (B := (((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0))
      (p := [0, 0]) (q := [0, 0, 6]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    have h16 := BuildState.create_quota_other
      (B := ((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0))
      (p := [0, 0]) (q := [0, 0, 7]) (x := [0, 1]) (qq := 0) (by decide) (by decide)
    rw [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
    decide
  -- Step 1: tree 0 at `[0, 0, 8]` (bound 57, value 58).
  have hlab00_0 : (G₅₇.trees 0).region.labelAt [0, 0] = 1 := by
    have hat : (G₅₇.trees 0).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 0) := by
      rw [htreeG₅₇ 0]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₅₇.trees 0).build.quota [0, 0] := by
    rw [hq00₅₇₀]
    decide
  have hdes_0 : (G₅₇.trees 0).build.IsBfsDesignated [0, 0, 8] := by
    rw [hb₅₇₀]
    exact BuildState.isBfsDesignated_zero_zero_eight_of_nineteen_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat00_0 : (G₅₇.trees 0).region.tree.atPath [0, 0, 8] =
      some (WTree.node 0 (some (3 * 19 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₅₇ 0]
    exact bfsTripleInitial_trees_atPath_zero_zero_eight hfund 0 (Or.inl rfl)
  have hfresh_0 : G₅₇.bound < 3 * 19 + (0 : Fin 3).val + 1 := by
    rw [hb₅₇]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_zero_eight_t0
    hG₅₇ 0 hcr₅₇₀ hns00₅₇₀ hq_0 hdes_0 hat00_0 hfresh_0
  set G₅₈ := G₅₇.stepLeaf 0 [0, 0] (3 * 19 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 19 + (0 : Fin 3).val + 1)) []) hG₅₇ hfresh_0 with hG₅₈def
  have hG₅₈ : G₅₈.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₅₈ : G₅₈.bound = 58 := by
    have h := ThreeIterState.stepLeaf_bound G₅₇ 0 [0, 0] (3 * 19 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 19 + (0 : Fin 3).val + 1)) []) hG₅₇ hfresh_0
    rw [hb₅₇] at h
    exact h
  have hent₅₈ : (G₅₈.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0)] := by
    rw [hG₅₈def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₅₇.trees 0).play.entries
        ((G₅₇.trees 0).region.labelAt [0, 0])
        ((G₅₇.trees 0).build.quota [0, 0] - 1) 0 0 =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0)]
    rw [hent₅₇, hlab00_0, hq00₅₇₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₅₈₁ : (G₅₈.trees 1).build = (G₅₇.trees 1).build := by
    rw [hG₅₈def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₅₈₁ : (G₅₈.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7]} := by
    rw [hb₅₈₁]
    exact hcr₅₇₁
  have htreeG₅₈ : ∀ t : Fin 3,
      (G₅₈.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₅₈def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₅₇ t
  -- Tree 1 steps at `[0, 1, 0]`: quota/nextSlot at `[0, 1]` at G58.
  have hq01₅₈₁ : (G₅₈.trees 1).build.quota [0, 1] = 12 := by
    rw [hb₅₈₁]
    exact hq01₅₇₁
  have hns01₅₈₁ : (G₅₈.trees 1).build.nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot (G₅₈.trees 1).build [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₅₈₁]
      decide
    · intro m hm
      omega
  -- Step 2: tree 1 at `[0, 1, 0]` (bound 58, value 59).
  have hlab01_1 : (G₅₈.trees 1).region.labelAt [0, 1] = 1 := by
    have hat : (G₅₈.trees 1).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 1) := by
      rw [htreeG₅₈ 1]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₅₈.trees 1).build.quota [0, 1] := by
    rw [hq01₅₈₁]
    decide
  have hdes_1 : (G₅₈.trees 1).build.IsBfsDesignated [0, 1, 0] := by
    rw [hb₅₈₁, hb₅₇₁]
    exact BuildState.isBfsDesignated_zero_one_zero_of_nineteen_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat01_1 : (G₅₈.trees 1).region.tree.atPath [0, 1, 0] =
      some (WTree.node 0 (some (3 * 19 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₅₈ 1]
    exact bfsTripleInitial_trees_atPath_zero_one_zero hfund
  have hfresh_1 : G₅₈.bound < 3 * 19 + (1 : Fin 3).val + 1 := by
    rw [hb₅₈]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_one_zero_t1
    hG₅₈ 1 hcr₅₈₁ hns01₅₈₁ hq_1 hdes_1 hat01_1 hfresh_1
  set G₅₉ := G₅₈.stepLeaf 1 [0, 1] (3 * 19 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 19 + (1 : Fin 3).val + 1)) []) hG₅₈ hfresh_1 with hG₅₉def
  have hG₅₉ : G₅₉.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₅₉ : G₅₉.bound = 59 := by
    have h := ThreeIterState.stepLeaf_bound G₅₈ 1 [0, 1] (3 * 19 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 19 + (1 : Fin 3).val + 1)) []) hG₅₈ hfresh_1
    rw [hb₅₈] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₅₈₂ : (G₅₈.trees 2).build = (G₅₇.trees 2).build := by
    rw [hG₅₈def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₅₉₂ : (G₅₉.trees 2).build = (G₅₈.trees 2).build := by
    rw [hG₅₉def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₅₉₂ : (G₅₉.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7]} := by
    rw [hb₅₉₂, hb₅₈₂]
    exact hcr₅₇₂
  have htreeG₅₉ : ∀ t : Fin 3,
      (G₅₉.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₅₉def, ThreeIterState.stepLeaf_region_tree, hG₅₈def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₅₇ t
  have hq00₅₉₂ : (G₅₉.trees 2).build.quota [0, 0] = 1 := by
    rw [hb₅₉₂, hb₅₈₂]
    exact hq00₅₇₂
  have hns00₅₉₂ : (G₅₉.trees 2).build.nextSlot [0, 0] = 8 := by
    rw [hb₅₉₂, hb₅₈₂]
    exact hns00₅₇₂
  -- Step 3: tree 2 at `[0, 0, 8]` (bound 59, value 60).
  have hlab00_2 : (G₅₉.trees 2).region.labelAt [0, 0] = 1 := by
    have hat : (G₅₉.trees 2).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 2) := by
      rw [htreeG₅₉ 2]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₅₉.trees 2).build.quota [0, 0] := by
    rw [hq00₅₉₂]
    decide
  have hdes_2 : (G₅₉.trees 2).build.IsBfsDesignated [0, 0, 8] := by
    rw [hb₅₉₂, hb₅₈₂, hb₅₇₂]
    exact BuildState.isBfsDesignated_zero_zero_eight_of_nineteen_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat00_2 : (G₅₉.trees 2).region.tree.atPath [0, 0, 8] =
      some (WTree.node 0 (some (3 * 19 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₅₉ 2]
    exact bfsTripleInitial_trees_atPath_zero_zero_eight hfund 2 (Or.inr rfl)
  have hfresh_2 : G₅₉.bound < 3 * 19 + (2 : Fin 3).val + 1 := by
    rw [hb₅₉]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_zero_eight_t2
    hG₅₉ 2 hcr₅₉₂ hns00₅₉₂ hq_2 hdes_2 hat00_2 hfresh_2
  set G₆₀ := G₅₉.stepLeaf 2 [0, 0] (3 * 19 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 19 + (2 : Fin 3).val + 1)) []) hG₅₉ hfresh_2 with hG₆₀def
  have hG₆₀ : G₆₀.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₆₀ : G₆₀.bound = 60 := by
    have h := ThreeIterState.stepLeaf_bound G₅₉ 2 [0, 0] (3 * 19 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 19 + (2 : Fin 3).val + 1)) []) hG₅₉ hfresh_2
    rw [hb₅₉] at h
    exact h
  -- Post-round-20 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₆₀ : (G₆₀.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0)] := by
    rw [hG₆₀def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₅₉def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₅₈
  have hunf₆₀ : ¬ G₆₀.Complete := by
    intro hcomp
    have hunf : (G₆₀.trees 0).play.Unfinished :=
      ⟨(1, 1), by rw [hentries₆₀]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₆₀ : ∀ t : Fin 3,
      (G₆₀.trees t).fund = fund ∧
      (G₆₀.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₆₀def, ThreeIterState.stepLeaf_fund, hG₅₉def,
        ThreeIterState.stepLeaf_fund, hG₅₈def, ThreeIterState.stepLeaf_fund]
      exact (hpost₅₇ t).1
    · rw [hG₆₀def, ThreeIterState.stepLeaf_region_tree, hG₅₉def,
        ThreeIterState.stepLeaf_region_tree, hG₅₈def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₅₇ t).2
  -- Post-round-20 build facts, tree 0 (round-20 leaf create at `[0, 0, 8]`).
  have hb₆₀₀ : (G₆₀.trees 0).build =
      (((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0 := by
    have h1 : (G₆₀.trees 0).build = (G₅₉.trees 0).build := by
      rw [hG₆₀def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₅₉.trees 0).build = (G₅₈.trees 0).build := by
      rw [hG₅₉def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₅₈.trees 0).build =
        (G₅₇.trees 0).build.create [0, 0] [0, 0, 8] 0 := by
      rw [hG₅₈def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₅₇₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₅₇₀]
  have hcr₆₀₀ : (G₆₀.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8]} := by
    rw [hb₆₀₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₆₀₀ : (G₆₀.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₀₀]
  have hqR₆₀₀ : (G₆₀.trees 0).build.quota [] = 0 := by
    rw [hb₆₀₀, ← hb₅₇₀]
    have h2 := BuildState.create_quota_other
      (B := (G₅₇.trees 0).build) (p := [0, 0]) (q := [0, 0, 8]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₅₇₀
  have hns0₆₀₀ : (G₆₀.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₀₀]
  have hq0₆₀₀ : (G₆₀.trees 0).build.quota [0] = 0 := by
    rw [hb₆₀₀, ← hb₅₇₀]
    have h2 := BuildState.create_quota_other
      (B := (G₅₇.trees 0).build) (p := [0, 0]) (q := [0, 0, 8]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₅₇₀
  have hns1₆₀₀ : (G₆₀.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₀₀]
  have hq1₆₀₀ : (G₆₀.trees 0).build.quota [1] = 0 := by
    rw [hb₆₀₀, ← hb₅₇₀]
    have h2 := BuildState.create_quota_other
      (B := (G₅₇.trees 0).build) (p := [0, 0]) (q := [0, 0, 8]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₅₇₀
  have hns00₆₀₀ : (G₆₀.trees 0).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 0).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₀₀]
  have hq00₆₀₀ : (G₆₀.trees 0).build.quota [0, 0] = 1 := by
    rw [hb₆₀₀, ← hb₅₇₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₅₇.trees 0).build) (p := [0, 0]) (q := [0, 0, 8]) (qq := 0)
      (by decide)
    rw [h1, hq00₅₇₀]
  have hns01₆₀₀ : (G₆₀.trees 0).build.nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 0).build [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₀]
      decide
    · intro m hm
      omega
  have hq01₆₀₀ : (G₆₀.trees 0).build.quota [0, 1] = 11 := by
    rw [hb₆₀₀, ← hb₅₇₀]
    have h2 := BuildState.create_quota_other
      (B := (G₅₇.trees 0).build) (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₅₇₀
  -- Post-round-20 build facts, tree 1 (round-20 leaf create at `[0, 1, 0]`).
  have hb₆₀₁ : (G₆₀.trees 1).build =
      (((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0 := by
    have h1 : (G₆₀.trees 1).build = (G₅₉.trees 1).build := by
      rw [hG₆₀def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₅₈.trees 1).build = (G₅₇.trees 1).build := by
      rw [hG₅₈def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₅₉.trees 1).build =
        (G₅₈.trees 1).build.create [0, 1] [0, 1, 0] 0 := by
      rw [hG₅₉def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₅₈₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₅₇₁]
  have hcr₆₀₁ : (G₆₀.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0]} := by
    rw [hb₆₀₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₆₀₁ : (G₆₀.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₀₁]
  have hqR₆₀₁ : (G₆₀.trees 1).build.quota [] = 0 := by
    rw [hb₆₀₁, ← hb₅₇₁]
    have h2 := BuildState.create_quota_other
      (B := (G₅₇.trees 1).build) (p := [0, 1]) (q := [0, 1, 0]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₅₇₁
  have hns0₆₀₁ : (G₆₀.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₆₀₁]
  have hq0₆₀₁ : (G₆₀.trees 1).build.quota [0] = 0 := by
    rw [hb₆₀₁, ← hb₅₇₁]
    have h2 := BuildState.create_quota_other
      (B := (G₅₇.trees 1).build) (p := [0, 1]) (q := [0, 1, 0]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₅₇₁
  have hns1₆₀₁ : (G₆₀.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₀₁]
  have hq1₆₀₁ : (G₆₀.trees 1).build.quota [1] = 0 := by
    rw [hb₆₀₁, ← hb₅₇₁]
    have h2 := BuildState.create_quota_other
      (B := (G₅₇.trees 1).build) (p := [0, 1]) (q := [0, 1, 0]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₅₇₁
  have hns00₆₀₁ : (G₆₀.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₀₁]
  have hq00₆₀₁ : (G₆₀.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₆₀₁, ← hb₅₇₁]
    have h2 := BuildState.create_quota_other
      (B := (G₅₇.trees 1).build) (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₅₇₁
  have hns01₆₀₁ : (G₆₀.trees 1).build.nextSlot [0, 1] = 1 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 1).build [0, 1]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₁]
      decide
    · intro m hm
      have hm : m = 0 := by omega
      rcases hm with rfl <;> simp [hcr₆₀₁]
  have hq01₆₀₁ : (G₆₀.trees 1).build.quota [0, 1] = 11 := by
    rw [hb₆₀₁, ← hb₅₇₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₅₇.trees 1).build) (p := [0, 1]) (q := [0, 1, 0]) (qq := 0)
      (by decide)
    rw [h1, hq01₅₇₁]
  -- Post-round-20 build facts, tree 2 (round-20 leaf create at `[0, 0, 8]`).
  have hb₆₀₂ : (G₆₀.trees 2).build =
      (((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0 := by
    have h2 : (G₅₉.trees 2).build = (G₅₈.trees 2).build := by
      rw [hG₅₉def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₅₈.trees 2).build = (G₅₇.trees 2).build := by
      rw [hG₅₈def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₆₀.trees 2).build =
        (G₅₉.trees 2).build.create [0, 0] [0, 0, 8] 0 := by
      rw [hG₆₀def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₅₉₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₅₇₂]
  have hcr₆₀₂ : (G₆₀.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8]} := by
    rw [hb₆₀₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₆₀₂ : (G₆₀.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₀₂]
  have hqR₆₀₂ : (G₆₀.trees 2).build.quota [] = 0 := by
    rw [hb₆₀₂, ← hb₅₇₂]
    have h2 := BuildState.create_quota_other
      (B := (G₅₇.trees 2).build) (p := [0, 0]) (q := [0, 0, 8]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₅₇₂
  have hns0₆₀₂ : (G₆₀.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₆₀₂]
  have hq0₆₀₂ : (G₆₀.trees 2).build.quota [0] = 0 := by
    rw [hb₆₀₂, ← hb₅₇₂]
    have h2 := BuildState.create_quota_other
      (B := (G₅₇.trees 2).build) (p := [0, 0]) (q := [0, 0, 8]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₅₇₂
  have hns1₆₀₂ : (G₆₀.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₀₂]
  have hq1₆₀₂ : (G₆₀.trees 2).build.quota [1] = 0 := by
    rw [hb₆₀₂, ← hb₅₇₂]
    have h2 := BuildState.create_quota_other
      (B := (G₅₇.trees 2).build) (p := [0, 0]) (q := [0, 0, 8]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₅₇₂
  have hns00₆₀₂ : (G₆₀.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₀₂]
  have hq00₆₀₂ : (G₆₀.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₆₀₂, ← hb₅₇₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₅₇.trees 2).build) (p := [0, 0]) (q := [0, 0, 8]) (qq := 0)
      (by decide)
    rw [h1, hq00₅₇₂]
  have hns01₆₀₂ : (G₆₀.trees 2).build.nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot (G₆₀.trees 2).build [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₀₂]
      decide
    · intro m hm
      omega
  have hq01₆₀₂ : (G₆₀.trees 2).build.quota [0, 1] = 13 := by
    rw [hb₆₀₂, ← hb₅₇₂]
    have h2 := BuildState.create_quota_other
      (B := (G₅₇.trees 2).build) (p := [0, 0]) (q := [0, 0, 8]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₅₇₂
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉,
    ⟨0, 1, 2, G₅₈, G₅₉, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₆₀, hentries₆₀, hunf₆₀,
    hb₆₀₀, hcr₆₀₀, hnsR₆₀₀, hqR₆₀₀, hns0₆₀₀, hq0₆₀₀, hns1₆₀₀, hq1₆₀₀, hns00₆₀₀, hq00₆₀₀, hns01₆₀₀, hq01₆₀₀,
    hb₆₀₁, hcr₆₀₁, hnsR₆₀₁, hqR₆₀₁, hns0₆₀₁, hq0₆₀₁, hns1₆₀₁, hq1₆₀₁, hns00₆₀₁, hq00₆₀₁, hns01₆₀₁, hq01₆₀₁,
    hb₆₀₂, hcr₆₀₂, hnsR₆₀₂, hqR₆₀₂, hns0₆₀₂, hq0₆₀₂, hns1₆₀₂, hq1₆₀₂, hns00₆₀₂, hq00₆₀₂, hns01₆₀₂, hq01₆₀₂,
    hpost₆₀⟩

end E3TwentiethRound

section E3TwentyFirstRound

/-- The leaf step at `[0, 0, 9]` on tree `0` after round 20: the tenth leaf step of the E3 family (round 21, `r = 20`), value `3 * 20 + 0 + 1 = 61`, parent `[0, 0]` created with positive quota and BFS-designated next slot `9`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_zero_nine_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8]})
    (hns : (G.trees t).build.nextSlot [0, 0] = 9)
    (hquota : 0 < (G.trees t).build.quota [0, 0])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 0, 9])
    (hat : (G.trees t).region.tree.atPath [0, 0, 9] =
      some (WTree.node 0 (some (3 * 20 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 20 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 0] (3 * 20 + t.val + 1)
        (WTree.node 0 (some (3 * 20 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 0], 3 * 20 + t.val + 1,
    WTree.node 0 (some (3 * 20 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 0], 3 * 20 + t.val + 1,
      WTree.node 0 (some (3 * 20 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 1]` on tree `1` after round 20: the tenth leaf step of the E3 family (round 21, `r = 20`), value `3 * 20 + 1 + 1 = 62`, parent `[0, 1]` created with positive quota and BFS-designated next slot `1`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_one_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 1)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 1])
    (hat : (G.trees t).region.tree.atPath [0, 1, 1] =
      some (WTree.node 0 (some (3 * 20 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 20 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 20 + t.val + 1)
        (WTree.node 0 (some (3 * 20 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 20 + t.val + 1,
    WTree.node 0 (some (3 * 20 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 20 + t.val + 1,
      WTree.node 0 (some (3 * 20 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 0]` on tree `2` after round 20: the tenth leaf step of the E3 family (round 21, `r = 20`), value `3 * 20 + 2 + 1 = 63`, parent `[0, 1]` created with positive quota and BFS-designated next slot `0`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_zero_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 0)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 0])
    (hat : (G.trees t).region.tree.atPath [0, 1, 0] =
      some (WTree.node 0 (some (3 * 20 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 20 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 20 + t.val + 1)
        (WTree.node 0 (some (3 * 20 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 20 + t.val + 1,
    WTree.node 0 (some (3 * 20 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 20 + t.val + 1,
      WTree.node 0 (some (3 * 20 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 800000 in
/-- Round 21: the tenth leaf round (`r = 20`). After the ninth leaf round (`bfsLeafRound_twenty`), tree `0`
steps at `[0, 0, 9]` (its `[0, 0]` quota is down to 1), tree `1` at `[0, 1, 1]`, and tree `2` at `[0, 1, 0]`, in order `0, 1, 2` (values `61, 62, 63`; bounds
`60 < 61`, `61 < 62`, `62 < 63`), ending at bound `63`. The conclusion
carries the per-tree build equations (twenty-one creates), the updated
nextSlot/quota at `[0, 0]` and `[0, 1]`, and the fund + region-tree
preservation block for the next round. -/
theorem bfsLeafRound_twenty_one
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ G₆₃ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₈.plays k), T₁.tab⟩ G₄₈ G₅₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₁.plays k), T₁.tab⟩ G₅₁ G₅₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₄.plays k), T₁.tab⟩ G₅₄ G₅₇ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₇.plays k), T₁.tab⟩ G₅₇ G₆₀ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₀.plays k), T₁.tab⟩ G₆₀ G₆₃ ∧
      G₆₃.bound = 63 ∧
      (G₆₃.trees 0).play.entries = [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] ∧
      ¬ G₆₃.Complete ∧
      (G₆₃.trees 0).build =
        ((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0 ∧
      (G₆₃.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9]} ∧
      (G₆₃.trees 0).build.nextSlot [] = 2 ∧
      (G₆₃.trees 0).build.quota [] = 0 ∧
      (G₆₃.trees 0).build.nextSlot [0] = 2 ∧
      (G₆₃.trees 0).build.quota [0] = 0 ∧
      (G₆₃.trees 0).build.nextSlot [1] = 7 ∧
      (G₆₃.trees 0).build.quota [1] = 0 ∧
      (G₆₃.trees 0).build.nextSlot [0, 0] = 10 ∧
      (G₆₃.trees 0).build.quota [0, 0] = 0 ∧
      (G₆₃.trees 0).build.nextSlot [0, 1] = 0 ∧
      (G₆₃.trees 0).build.quota [0, 1] = 11 ∧
      (G₆₃.trees 1).build =
        ((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0 ∧
      (G₆₃.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1]} ∧
      (G₆₃.trees 1).build.nextSlot [] = 2 ∧
      (G₆₃.trees 1).build.quota [] = 0 ∧
      (G₆₃.trees 1).build.nextSlot [0] = 3 ∧
      (G₆₃.trees 1).build.quota [0] = 0 ∧
      (G₆₃.trees 1).build.nextSlot [1] = 6 ∧
      (G₆₃.trees 1).build.quota [1] = 0 ∧
      (G₆₃.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₆₃.trees 1).build.quota [0, 0] = 0 ∧
      (G₆₃.trees 1).build.nextSlot [0, 1] = 2 ∧
      (G₆₃.trees 1).build.quota [0, 1] = 10 ∧
      (G₆₃.trees 2).build =
        ((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0 ∧
      (G₆₃.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0]} ∧
      (G₆₃.trees 2).build.nextSlot [] = 2 ∧
      (G₆₃.trees 2).build.quota [] = 0 ∧
      (G₆₃.trees 2).build.nextSlot [0] = 4 ∧
      (G₆₃.trees 2).build.quota [0] = 0 ∧
      (G₆₃.trees 2).build.nextSlot [1] = 5 ∧
      (G₆₃.trees 2).build.quota [1] = 0 ∧
      (G₆₃.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₆₃.trees 2).build.quota [0, 0] = 0 ∧
      (G₆₃.trees 2).build.nextSlot [0, 1] = 1 ∧
      (G₆₃.trees 2).build.quota [0, 1] = 12 ∧
      ∀ (t : Fin 3),
        (G₆₃.trees t).fund = fund ∧
        (G₆₃.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 20 gives the focus phase plus the first nine leaf rounds; the tenth leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀,
      hb₆₀, hent₆₀, _, hb₆₀₀, hcr₆₀₀, hnsR₆₀₀, hqR₆₀₀, hns0₆₀₀, hq0₆₀₀, hns1₆₀₀, hq1₆₀₀, hns00₆₀₀, hq00₆₀₀, hns01₆₀₀, hq01₆₀₀,
      hb₆₀₁, hcr₆₀₁, hnsR₆₀₁, hqR₆₀₁, hns0₆₀₁, hq0₆₀₁, hns1₆₀₁, hq1₆₀₁, hns00₆₀₁, hq00₆₀₁, hns01₆₀₁, hq01₆₀₁,
      hb₆₀₂, hcr₆₀₂, hnsR₆₀₂, hqR₆₀₂, hns0₆₀₂, hq0₆₀₂, hns1₆₀₂, hq1₆₀₂, hns00₆₀₂, hq00₆₀₂, hns01₆₀₂, hq01₆₀₂,
      hpost₆₀⟩ :=
    bfsLeafRound_twenty hfund hTtab hσ
  have hG₆₀ : G₆₀.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₂₀
  have htreeG₆₀ : ∀ t : Fin 3,
      (G₆₀.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₆₀ t).2
  -- Step 1: tree 0 at `[0, 0, 9]` (bound 60, value 61).
  have hlab00_0 : (G₆₀.trees 0).region.labelAt [0, 0] = 1 := by
    have hat : (G₆₀.trees 0).region.tree.atPath [0, 0] = some (e3TripleNodeZeroZero 0) := by
      rw [htreeG₆₀ 0]
      exact bfsTripleInitial_trees_atPath_zero_zero hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₆₀.trees 0).build.quota [0, 0] := by
    rw [hq00₆₀₀]
    decide
  have hdes_0 : (G₆₀.trees 0).build.IsBfsDesignated [0, 0, 9] := by
    rw [hb₆₀₀]
    exact BuildState.isBfsDesignated_zero_zero_nine_of_twenty_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat00_0 : (G₆₀.trees 0).region.tree.atPath [0, 0, 9] =
      some (WTree.node 0 (some (3 * 20 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₆₀ 0]
    exact bfsTripleInitial_trees_atPath_zero_zero_nine hfund
  have hfresh_0 : G₆₀.bound < 3 * 20 + (0 : Fin 3).val + 1 := by
    rw [hb₆₀]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_zero_nine_t0
    hG₆₀ 0 hcr₆₀₀ hns00₆₀₀ hq_0 hdes_0 hat00_0 hfresh_0
  set G₆₁ := G₆₀.stepLeaf 0 [0, 0] (3 * 20 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 20 + (0 : Fin 3).val + 1)) []) hG₆₀ hfresh_0 with hG₆₁def
  have hG₆₁ : G₆₁.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₆₁ : G₆₁.bound = 61 := by
    have h := ThreeIterState.stepLeaf_bound G₆₀ 0 [0, 0] (3 * 20 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 20 + (0 : Fin 3).val + 1)) []) hG₆₀ hfresh_0
    rw [hb₆₀] at h
    exact h
  have hent₆₁ : (G₆₁.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] := by
    rw [hG₆₁def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₆₀.trees 0).play.entries
        ((G₆₀.trees 0).region.labelAt [0, 0])
        ((G₆₀.trees 0).build.quota [0, 0] - 1) 0 0 =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
    rw [hent₆₀, hlab00_0, hq00₆₀₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₆₁₁ : (G₆₁.trees 1).build = (G₆₀.trees 1).build := by
    rw [hG₆₁def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₆₁₁ : (G₆₁.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0]} := by
    rw [hb₆₁₁]
    exact hcr₆₀₁
  have htreeG₆₁ : ∀ t : Fin 3,
      (G₆₁.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₆₁def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₆₀ t
  -- Tree 1 steps at `[0, 1, 1]`: quota/nextSlot at `[0, 1]` at G61.
  have hq01₆₁₁ : (G₆₁.trees 1).build.quota [0, 1] = 11 := by
    rw [hb₆₁₁]
    exact hq01₆₀₁
  have hns01₆₁₁ : (G₆₁.trees 1).build.nextSlot [0, 1] = 1 := by
    show Nat.find (exists_missing_slot (G₆₁.trees 1).build [0, 1]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₁₁]
      decide
    · intro m hm
      have hm : m = 0 := by omega
      rcases hm with rfl <;> simp [hcr₆₁₁]
  -- Step 2: tree 1 at `[0, 1, 1]` (bound 61, value 62).
  have hlab01_1 : (G₆₁.trees 1).region.labelAt [0, 1] = 1 := by
    have hat : (G₆₁.trees 1).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 1) := by
      rw [htreeG₆₁ 1]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₆₁.trees 1).build.quota [0, 1] := by
    rw [hq01₆₁₁]
    decide
  have hdes_1 : (G₆₁.trees 1).build.IsBfsDesignated [0, 1, 1] := by
    rw [hb₆₁₁, hb₆₀₁]
    exact BuildState.isBfsDesignated_zero_one_one_of_twenty_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat01_1 : (G₆₁.trees 1).region.tree.atPath [0, 1, 1] =
      some (WTree.node 0 (some (3 * 20 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₆₁ 1]
    exact bfsTripleInitial_trees_atPath_zero_one_one hfund
  have hfresh_1 : G₆₁.bound < 3 * 20 + (1 : Fin 3).val + 1 := by
    rw [hb₆₁]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_one_one_t1
    hG₆₁ 1 hcr₆₁₁ hns01₆₁₁ hq_1 hdes_1 hat01_1 hfresh_1
  set G₆₂ := G₆₁.stepLeaf 1 [0, 1] (3 * 20 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 20 + (1 : Fin 3).val + 1)) []) hG₆₁ hfresh_1 with hG₆₂def
  have hG₆₂ : G₆₂.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₆₂ : G₆₂.bound = 62 := by
    have h := ThreeIterState.stepLeaf_bound G₆₁ 1 [0, 1] (3 * 20 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 20 + (1 : Fin 3).val + 1)) []) hG₆₁ hfresh_1
    rw [hb₆₁] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₆₁₂ : (G₆₁.trees 2).build = (G₆₀.trees 2).build := by
    rw [hG₆₁def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₆₂₂ : (G₆₂.trees 2).build = (G₆₁.trees 2).build := by
    rw [hG₆₂def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₆₂₂ : (G₆₂.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8]} := by
    rw [hb₆₂₂, hb₆₁₂]
    exact hcr₆₀₂
  have htreeG₆₂ : ∀ t : Fin 3,
      (G₆₂.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₆₂def, ThreeIterState.stepLeaf_region_tree, hG₆₁def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₆₀ t
  have hq01₆₂₂ : (G₆₂.trees 2).build.quota [0, 1] = 13 := by
    rw [hb₆₂₂, hb₆₁₂]
    exact hq01₆₀₂
  have hns01₆₂₂ : (G₆₂.trees 2).build.nextSlot [0, 1] = 0 := by
    rw [hb₆₂₂, hb₆₁₂]
    exact hns01₆₀₂
  -- Step 3: tree 2 at `[0, 1, 0]` (bound 62, value 63).
  have hlab01_2 : (G₆₂.trees 2).region.labelAt [0, 1] = 1 := by
    have hat : (G₆₂.trees 2).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 2) := by
      rw [htreeG₆₂ 2]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₆₂.trees 2).build.quota [0, 1] := by
    rw [hq01₆₂₂]
    decide
  have hdes_2 : (G₆₂.trees 2).build.IsBfsDesignated [0, 1, 0] := by
    rw [hb₆₂₂, hb₆₁₂, hb₆₀₂]
    exact BuildState.isBfsDesignated_zero_one_zero_of_twenty_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat01_2 : (G₆₂.trees 2).region.tree.atPath [0, 1, 0] =
      some (WTree.node 0 (some (3 * 20 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₆₂ 2]
    exact bfsTripleInitial_trees_atPath_zero_one_zero_t2 hfund
  have hfresh_2 : G₆₂.bound < 3 * 20 + (2 : Fin 3).val + 1 := by
    rw [hb₆₂]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_one_zero_t2
    hG₆₂ 2 hcr₆₂₂ hns01₆₂₂ hq_2 hdes_2 hat01_2 hfresh_2
  set G₆₃ := G₆₂.stepLeaf 2 [0, 1] (3 * 20 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 20 + (2 : Fin 3).val + 1)) []) hG₆₂ hfresh_2 with hG₆₃def
  have hG₆₃ : G₆₃.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₆₃ : G₆₃.bound = 63 := by
    have h := ThreeIterState.stepLeaf_bound G₆₂ 2 [0, 1] (3 * 20 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 20 + (2 : Fin 3).val + 1)) []) hG₆₂ hfresh_2
    rw [hb₆₂] at h
    exact h
  -- Post-round-21 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₆₃ : (G₆₃.trees 0).play.entries =
      [(1, 11), (1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] := by
    rw [hG₆₃def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₆₂def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₆₁
  have hunf₆₃ : ¬ G₆₃.Complete := by
    intro hcomp
    have hunf : (G₆₃.trees 0).play.Unfinished :=
      ⟨(1, 11), by rw [hentries₆₃]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₆₃ : ∀ t : Fin 3,
      (G₆₃.trees t).fund = fund ∧
      (G₆₃.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₆₃def, ThreeIterState.stepLeaf_fund, hG₆₂def,
        ThreeIterState.stepLeaf_fund, hG₆₁def, ThreeIterState.stepLeaf_fund]
      exact (hpost₆₀ t).1
    · rw [hG₆₃def, ThreeIterState.stepLeaf_region_tree, hG₆₂def,
        ThreeIterState.stepLeaf_region_tree, hG₆₁def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₆₀ t).2
  -- Post-round-21 build facts, tree 0 (round-21 leaf create at `[0, 0, 9]`).
  have hb₆₃₀ : (G₆₃.trees 0).build =
      ((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0 := by
    have h1 : (G₆₃.trees 0).build = (G₆₂.trees 0).build := by
      rw [hG₆₃def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₆₂.trees 0).build = (G₆₁.trees 0).build := by
      rw [hG₆₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₆₁.trees 0).build =
        (G₆₀.trees 0).build.create [0, 0] [0, 0, 9] 0 := by
      rw [hG₆₁def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns00₆₀₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₆₀₀]
  have hcr₆₃₀ : (G₆₃.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9]} := by
    rw [hb₆₃₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₆₃₀ : (G₆₃.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₃₀]
  have hqR₆₃₀ : (G₆₃.trees 0).build.quota [] = 0 := by
    rw [hb₆₃₀, ← hb₆₀₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₀.trees 0).build) (p := [0, 0]) (q := [0, 0, 9]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₆₀₀
  have hns0₆₃₀ : (G₆₃.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₃₀]
  have hq0₆₃₀ : (G₆₃.trees 0).build.quota [0] = 0 := by
    rw [hb₆₃₀, ← hb₆₀₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₀.trees 0).build) (p := [0, 0]) (q := [0, 0, 9]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₆₀₀
  have hns1₆₃₀ : (G₆₃.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₃₀]
  have hq1₆₃₀ : (G₆₃.trees 0).build.quota [1] = 0 := by
    rw [hb₆₃₀, ← hb₆₀₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₀.trees 0).build) (p := [0, 0]) (q := [0, 0, 9]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₆₀₀
  have hns00₆₃₀ : (G₆₃.trees 0).build.nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 0).build [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₃₀]
  have hq00₆₃₀ : (G₆₃.trees 0).build.quota [0, 0] = 0 := by
    rw [hb₆₃₀, ← hb₆₀₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₆₀.trees 0).build) (p := [0, 0]) (q := [0, 0, 9]) (qq := 0)
      (by decide)
    rw [h1, hq00₆₀₀]
  have hns01₆₃₀ : (G₆₃.trees 0).build.nextSlot [0, 1] = 0 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 0).build [0, 1]) = 0
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₀]
      decide
    · intro m hm
      omega
  have hq01₆₃₀ : (G₆₃.trees 0).build.quota [0, 1] = 11 := by
    rw [hb₆₃₀, ← hb₆₀₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₀.trees 0).build) (p := [0, 0]) (q := [0, 0, 9]) (x := [0, 1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq01₆₀₀
  -- Post-round-21 build facts, tree 1 (round-21 leaf create at `[0, 1, 1]`).
  have hb₆₃₁ : (G₆₃.trees 1).build =
      ((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0 := by
    have h1 : (G₆₃.trees 1).build = (G₆₂.trees 1).build := by
      rw [hG₆₃def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₆₁.trees 1).build = (G₆₀.trees 1).build := by
      rw [hG₆₁def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₆₂.trees 1).build =
        (G₆₁.trees 1).build.create [0, 1] [0, 1, 1] 0 := by
      rw [hG₆₂def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₆₁₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₆₀₁]
  have hcr₆₃₁ : (G₆₃.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1]} := by
    rw [hb₆₃₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₆₃₁ : (G₆₃.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₃₁]
  have hqR₆₃₁ : (G₆₃.trees 1).build.quota [] = 0 := by
    rw [hb₆₃₁, ← hb₆₀₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₀.trees 1).build) (p := [0, 1]) (q := [0, 1, 1]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₆₀₁
  have hns0₆₃₁ : (G₆₃.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₆₃₁]
  have hq0₆₃₁ : (G₆₃.trees 1).build.quota [0] = 0 := by
    rw [hb₆₃₁, ← hb₆₀₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₀.trees 1).build) (p := [0, 1]) (q := [0, 1, 1]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₆₀₁
  have hns1₆₃₁ : (G₆₃.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₃₁]
  have hq1₆₃₁ : (G₆₃.trees 1).build.quota [1] = 0 := by
    rw [hb₆₃₁, ← hb₆₀₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₀.trees 1).build) (p := [0, 1]) (q := [0, 1, 1]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₆₀₁
  have hns00₆₃₁ : (G₆₃.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₃₁]
  have hq00₆₃₁ : (G₆₃.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₆₃₁, ← hb₆₀₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₀.trees 1).build) (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₆₀₁
  have hns01₆₃₁ : (G₆₃.trees 1).build.nextSlot [0, 1] = 2 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 1).build [0, 1]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₃₁]
  have hq01₆₃₁ : (G₆₃.trees 1).build.quota [0, 1] = 10 := by
    rw [hb₆₃₁, ← hb₆₀₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₆₀.trees 1).build) (p := [0, 1]) (q := [0, 1, 1]) (qq := 0)
      (by decide)
    rw [h1, hq01₆₀₁]
  -- Post-round-21 build facts, tree 2 (round-21 leaf create at `[0, 1, 0]`).
  have hb₆₃₂ : (G₆₃.trees 2).build =
      ((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0 := by
    have h2 : (G₆₂.trees 2).build = (G₆₁.trees 2).build := by
      rw [hG₆₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₆₁.trees 2).build = (G₆₀.trees 2).build := by
      rw [hG₆₁def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₆₃.trees 2).build =
        (G₆₂.trees 2).build.create [0, 1] [0, 1, 0] 0 := by
      rw [hG₆₃def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₆₂₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₆₀₂]
  have hcr₆₃₂ : (G₆₃.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0]} := by
    rw [hb₆₃₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₆₃₂ : (G₆₃.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₃₂]
  have hqR₆₃₂ : (G₆₃.trees 2).build.quota [] = 0 := by
    rw [hb₆₃₂, ← hb₆₀₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₀.trees 2).build) (p := [0, 1]) (q := [0, 1, 0]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₆₀₂
  have hns0₆₃₂ : (G₆₃.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₆₃₂]
  have hq0₆₃₂ : (G₆₃.trees 2).build.quota [0] = 0 := by
    rw [hb₆₃₂, ← hb₆₀₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₀.trees 2).build) (p := [0, 1]) (q := [0, 1, 0]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₆₀₂
  have hns1₆₃₂ : (G₆₃.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₃₂]
  have hq1₆₃₂ : (G₆₃.trees 2).build.quota [1] = 0 := by
    rw [hb₆₃₂, ← hb₆₀₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₀.trees 2).build) (p := [0, 1]) (q := [0, 1, 0]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₆₀₂
  have hns00₆₃₂ : (G₆₃.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₃₂]
  have hq00₆₃₂ : (G₆₃.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₆₃₂, ← hb₆₀₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₀.trees 2).build) (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₆₀₂
  have hns01₆₃₂ : (G₆₃.trees 2).build.nextSlot [0, 1] = 1 := by
    show Nat.find (exists_missing_slot (G₆₃.trees 2).build [0, 1]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₃₂]
      decide
    · intro m hm
      have hm : m = 0 := by omega
      rcases hm with rfl <;> simp [hcr₆₃₂]
  have hq01₆₃₂ : (G₆₃.trees 2).build.quota [0, 1] = 12 := by
    rw [hb₆₃₂, ← hb₆₀₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₆₀.trees 2).build) (p := [0, 1]) (q := [0, 1, 0]) (qq := 0)
      (by decide)
    rw [h1, hq01₆₀₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀,
    ⟨0, 1, 2, G₆₁, G₆₂, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₆₃, hentries₆₃, hunf₆₃,
    hb₆₃₀, hcr₆₃₀, hnsR₆₃₀, hqR₆₃₀, hns0₆₃₀, hq0₆₃₀, hns1₆₃₀, hq1₆₃₀, hns00₆₃₀, hq00₆₃₀, hns01₆₃₀, hq01₆₃₀,
    hb₆₃₁, hcr₆₃₁, hnsR₆₃₁, hqR₆₃₁, hns0₆₃₁, hq0₆₃₁, hns1₆₃₁, hq1₆₃₁, hns00₆₃₁, hq00₆₃₁, hns01₆₃₁, hq01₆₃₁,
    hb₆₃₂, hcr₆₃₂, hnsR₆₃₂, hqR₆₃₂, hns0₆₃₂, hq0₆₃₂, hns1₆₃₂, hq1₆₃₂, hns00₆₃₂, hq00₆₃₂, hns01₆₃₂, hq01₆₃₂,
    hpost₆₃⟩

end E3TwentyFirstRound

section E3TwentySecondRound

/-- The leaf step at `[0, 1, 0]` on tree `0` after round 21: the eleventh leaf step of the E3 family (round 22, `r = 21`), value `3 * 21 + 0 + 1 = 64`, parent `[0, 1]` created with positive quota and BFS-designated next slot `0`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_zero_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 0)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 0])
    (hat : (G.trees t).region.tree.atPath [0, 1, 0] =
      some (WTree.node 0 (some (3 * 21 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 21 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 21 + t.val + 1)
        (WTree.node 0 (some (3 * 21 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 21 + t.val + 1,
    WTree.node 0 (some (3 * 21 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 21 + t.val + 1,
      WTree.node 0 (some (3 * 21 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 2]` on tree `1` after round 21: the eleventh leaf step of the E3 family (round 22, `r = 21`), value `3 * 21 + 1 + 1 = 65`, parent `[0, 1]` created with positive quota and BFS-designated next slot `2`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_two_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 2)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 2])
    (hat : (G.trees t).region.tree.atPath [0, 1, 2] =
      some (WTree.node 0 (some (3 * 21 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 21 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 21 + t.val + 1)
        (WTree.node 0 (some (3 * 21 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 21 + t.val + 1,
    WTree.node 0 (some (3 * 21 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 21 + t.val + 1,
      WTree.node 0 (some (3 * 21 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 1]` on tree `2` after round 21: the eleventh leaf step of the E3 family (round 22, `r = 21`), value `3 * 21 + 2 + 1 = 66`, parent `[0, 1]` created with positive quota and BFS-designated next slot `1`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_one_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 1)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 1])
    (hat : (G.trees t).region.tree.atPath [0, 1, 1] =
      some (WTree.node 0 (some (3 * 21 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 21 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 21 + t.val + 1)
        (WTree.node 0 (some (3 * 21 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 21 + t.val + 1,
    WTree.node 0 (some (3 * 21 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 21 + t.val + 1,
      WTree.node 0 (some (3 * 21 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 800000 in
/-- Round 22: the eleventh leaf round (`r = 21`). After the tenth leaf round (`bfsLeafRound_twenty_one`), tree `0`
steps at `[0, 1, 0]` (its `[0, 1]` quota is down to 10), tree `1` at `[0, 1, 2]`, and tree `2` at `[0, 1, 1]`, in order `0, 1, 2` (values `64, 65, 66`; bounds
`63 < 64`, `64 < 65`, `65 < 66`), ending at bound `66`. The conclusion
carries the per-tree build equations (twenty-two creates), the updated
nextSlot/quota at `[0, 0]` and `[0, 1]`, and the fund + region-tree
preservation block for the next round. -/
theorem bfsLeafRound_twenty_two
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ G₆₃ G₆₆ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₈.plays k), T₁.tab⟩ G₄₈ G₅₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₁.plays k), T₁.tab⟩ G₅₁ G₅₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₄.plays k), T₁.tab⟩ G₅₄ G₅₇ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₇.plays k), T₁.tab⟩ G₅₇ G₆₀ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₀.plays k), T₁.tab⟩ G₆₀ G₆₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₃.plays k), T₁.tab⟩ G₆₃ G₆₆ ∧
      G₆₆.bound = 66 ∧
      (G₆₆.trees 0).play.entries = [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 10), (0, 0)] ∧
      ¬ G₆₆.Complete ∧
      (G₆₆.trees 0).build =
        (((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0 ∧
      (G₆₆.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0]} ∧
      (G₆₆.trees 0).build.nextSlot [] = 2 ∧
      (G₆₆.trees 0).build.quota [] = 0 ∧
      (G₆₆.trees 0).build.nextSlot [0] = 2 ∧
      (G₆₆.trees 0).build.quota [0] = 0 ∧
      (G₆₆.trees 0).build.nextSlot [1] = 7 ∧
      (G₆₆.trees 0).build.quota [1] = 0 ∧
      (G₆₆.trees 0).build.nextSlot [0, 0] = 10 ∧
      (G₆₆.trees 0).build.quota [0, 0] = 0 ∧
      (G₆₆.trees 0).build.nextSlot [0, 1] = 1 ∧
      (G₆₆.trees 0).build.quota [0, 1] = 10 ∧
      (G₆₆.trees 1).build =
        (((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0 ∧
      (G₆₆.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2]} ∧
      (G₆₆.trees 1).build.nextSlot [] = 2 ∧
      (G₆₆.trees 1).build.quota [] = 0 ∧
      (G₆₆.trees 1).build.nextSlot [0] = 3 ∧
      (G₆₆.trees 1).build.quota [0] = 0 ∧
      (G₆₆.trees 1).build.nextSlot [1] = 6 ∧
      (G₆₆.trees 1).build.quota [1] = 0 ∧
      (G₆₆.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₆₆.trees 1).build.quota [0, 0] = 0 ∧
      (G₆₆.trees 1).build.nextSlot [0, 1] = 3 ∧
      (G₆₆.trees 1).build.quota [0, 1] = 9 ∧
      (G₆₆.trees 2).build =
        (((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0 ∧
      (G₆₆.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1]} ∧
      (G₆₆.trees 2).build.nextSlot [] = 2 ∧
      (G₆₆.trees 2).build.quota [] = 0 ∧
      (G₆₆.trees 2).build.nextSlot [0] = 4 ∧
      (G₆₆.trees 2).build.quota [0] = 0 ∧
      (G₆₆.trees 2).build.nextSlot [1] = 5 ∧
      (G₆₆.trees 2).build.quota [1] = 0 ∧
      (G₆₆.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₆₆.trees 2).build.quota [0, 0] = 0 ∧
      (G₆₆.trees 2).build.nextSlot [0, 1] = 2 ∧
      (G₆₆.trees 2).build.quota [0, 1] = 11 ∧
      ∀ (t : Fin 3),
        (G₆₆.trees t).fund = fund ∧
        (G₆₆.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 21 gives the focus phase plus the first ten leaf rounds; the eleventh leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁,
      hb₆₃, hent₆₃, _, hb₆₃₀, hcr₆₃₀, hnsR₆₃₀, hqR₆₃₀, hns0₆₃₀, hq0₆₃₀, hns1₆₃₀, hq1₆₃₀, hns00₆₃₀, hq00₆₃₀, hns01₆₃₀, hq01₆₃₀,
      hb₆₃₁, hcr₆₃₁, hnsR₆₃₁, hqR₆₃₁, hns0₆₃₁, hq0₆₃₁, hns1₆₃₁, hq1₆₃₁, hns00₆₃₁, hq00₆₃₁, hns01₆₃₁, hq01₆₃₁,
      hb₆₃₂, hcr₆₃₂, hnsR₆₃₂, hqR₆₃₂, hns0₆₃₂, hq0₆₃₂, hns1₆₃₂, hq1₆₃₂, hns00₆₃₂, hq00₆₃₂, hns01₆₃₂, hq01₆₃₂,
      hpost₆₃⟩ :=
    bfsLeafRound_twenty_one hfund hTtab hσ
  have hG₆₃ : G₆₃.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₂₁
  have htreeG₆₃ : ∀ t : Fin 3,
      (G₆₃.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₆₃ t).2
  -- Step 1: tree 0 at `[0, 1, 0]` (bound 63, value 64).
  have hlab01_0 : (G₆₃.trees 0).region.labelAt [0, 1] = 1 := by
    have hat : (G₆₃.trees 0).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 0) := by
      rw [htreeG₆₃ 0]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₆₃.trees 0).build.quota [0, 1] := by
    rw [hq01₆₃₀]
    decide
  have hdes_0 : (G₆₃.trees 0).build.IsBfsDesignated [0, 1, 0] := by
    rw [hb₆₃₀]
    exact BuildState.isBfsDesignated_zero_one_zero_of_twenty_one_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat01_0 : (G₆₃.trees 0).region.tree.atPath [0, 1, 0] =
      some (WTree.node 0 (some (3 * 21 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₆₃ 0]
    exact bfsTripleInitial_trees_atPath_zero_one_zero_t0 hfund
  have hfresh_0 : G₆₃.bound < 3 * 21 + (0 : Fin 3).val + 1 := by
    rw [hb₆₃]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_one_zero_t0
    hG₆₃ 0 hcr₆₃₀ hns01₆₃₀ hq_0 hdes_0 hat01_0 hfresh_0
  set G₆₄ := G₆₃.stepLeaf 0 [0, 1] (3 * 21 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 21 + (0 : Fin 3).val + 1)) []) hG₆₃ hfresh_0 with hG₆₄def
  have hG₆₄ : G₆₄.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₆₄ : G₆₄.bound = 64 := by
    have h := ThreeIterState.stepLeaf_bound G₆₃ 0 [0, 1] (3 * 21 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 21 + (0 : Fin 3).val + 1)) []) hG₆₃ hfresh_0
    rw [hb₆₃] at h
    exact h
  have hent₆₄ : (G₆₄.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 10), (0, 0)] := by
    rw [hG₆₄def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₆₃.trees 0).play.entries
        ((G₆₃.trees 0).region.labelAt [0, 1])
        ((G₆₃.trees 0).build.quota [0, 1] - 1) 0 0 =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 10), (0, 0)]
    rw [hent₆₃, hlab01_0, hq01₆₃₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₆₄₁ : (G₆₄.trees 1).build = (G₆₃.trees 1).build := by
    rw [hG₆₄def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₆₄₁ : (G₆₄.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1]} := by
    rw [hb₆₄₁]
    exact hcr₆₃₁
  have htreeG₆₄ : ∀ t : Fin 3,
      (G₆₄.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₆₄def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₆₃ t
  -- Tree 1 steps at `[0, 1, 2]`: quota/nextSlot at `[0, 1]` at G64.
  have hq01₆₄₁ : (G₆₄.trees 1).build.quota [0, 1] = 10 := by
    rw [hb₆₄₁]
    exact hq01₆₃₁
  have hns01₆₄₁ : (G₆₄.trees 1).build.nextSlot [0, 1] = 2 := by
    show Nat.find (exists_missing_slot (G₆₄.trees 1).build [0, 1]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₄₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₄₁]
  -- Step 2: tree 1 at `[0, 1, 2]` (bound 64, value 65).
  have hlab01_1 : (G₆₄.trees 1).region.labelAt [0, 1] = 1 := by
    have hat : (G₆₄.trees 1).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 1) := by
      rw [htreeG₆₄ 1]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₆₄.trees 1).build.quota [0, 1] := by
    rw [hq01₆₄₁]
    decide
  have hdes_1 : (G₆₄.trees 1).build.IsBfsDesignated [0, 1, 2] := by
    rw [hb₆₄₁, hb₆₃₁]
    exact BuildState.isBfsDesignated_zero_one_two_of_twenty_one_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat01_1 : (G₆₄.trees 1).region.tree.atPath [0, 1, 2] =
      some (WTree.node 0 (some (3 * 21 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₆₄ 1]
    exact bfsTripleInitial_trees_atPath_zero_one_two hfund
  have hfresh_1 : G₆₄.bound < 3 * 21 + (1 : Fin 3).val + 1 := by
    rw [hb₆₄]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_one_two_t1
    hG₆₄ 1 hcr₆₄₁ hns01₆₄₁ hq_1 hdes_1 hat01_1 hfresh_1
  set G₆₅ := G₆₄.stepLeaf 1 [0, 1] (3 * 21 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 21 + (1 : Fin 3).val + 1)) []) hG₆₄ hfresh_1 with hG₆₅def
  have hG₆₅ : G₆₅.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₆₅ : G₆₅.bound = 65 := by
    have h := ThreeIterState.stepLeaf_bound G₆₄ 1 [0, 1] (3 * 21 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 21 + (1 : Fin 3).val + 1)) []) hG₆₄ hfresh_1
    rw [hb₆₄] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₆₄₂ : (G₆₄.trees 2).build = (G₆₃.trees 2).build := by
    rw [hG₆₄def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₆₅₂ : (G₆₅.trees 2).build = (G₆₄.trees 2).build := by
    rw [hG₆₅def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₆₅₂ : (G₆₅.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0]} := by
    rw [hb₆₅₂, hb₆₄₂]
    exact hcr₆₃₂
  have htreeG₆₅ : ∀ t : Fin 3,
      (G₆₅.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₆₅def, ThreeIterState.stepLeaf_region_tree, hG₆₄def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₆₃ t
  have hq01₆₅₂ : (G₆₅.trees 2).build.quota [0, 1] = 12 := by
    rw [hb₆₅₂, hb₆₄₂]
    exact hq01₆₃₂
  have hns01₆₅₂ : (G₆₅.trees 2).build.nextSlot [0, 1] = 1 := by
    rw [hb₆₅₂, hb₆₄₂]
    exact hns01₆₃₂
  -- Step 3: tree 2 at `[0, 1, 1]` (bound 65, value 66).
  have hlab01_2 : (G₆₅.trees 2).region.labelAt [0, 1] = 1 := by
    have hat : (G₆₅.trees 2).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 2) := by
      rw [htreeG₆₅ 2]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₆₅.trees 2).build.quota [0, 1] := by
    rw [hq01₆₅₂]
    decide
  have hdes_2 : (G₆₅.trees 2).build.IsBfsDesignated [0, 1, 1] := by
    rw [hb₆₅₂, hb₆₄₂, hb₆₃₂]
    exact BuildState.isBfsDesignated_zero_one_one_of_twenty_one_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat01_2 : (G₆₅.trees 2).region.tree.atPath [0, 1, 1] =
      some (WTree.node 0 (some (3 * 21 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₆₅ 2]
    exact bfsTripleInitial_trees_atPath_zero_one_one_t2 hfund
  have hfresh_2 : G₆₅.bound < 3 * 21 + (2 : Fin 3).val + 1 := by
    rw [hb₆₅]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_one_one_t2
    hG₆₅ 2 hcr₆₅₂ hns01₆₅₂ hq_2 hdes_2 hat01_2 hfresh_2
  set G₆₆ := G₆₅.stepLeaf 2 [0, 1] (3 * 21 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 21 + (2 : Fin 3).val + 1)) []) hG₆₅ hfresh_2 with hG₆₆def
  have hG₆₆ : G₆₆.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₆₆ : G₆₆.bound = 66 := by
    have h := ThreeIterState.stepLeaf_bound G₆₅ 2 [0, 1] (3 * 21 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 21 + (2 : Fin 3).val + 1)) []) hG₆₅ hfresh_2
    rw [hb₆₅] at h
    exact h
  -- Post-round-22 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₆₆ : (G₆₆.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 10), (0, 0)] := by
    rw [hG₆₆def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₆₅def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₆₄
  have hunf₆₆ : ¬ G₆₆.Complete := by
    intro hcomp
    have hunf : (G₆₆.trees 0).play.Unfinished :=
      ⟨(1, 10), by rw [hentries₆₆]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₆₆ : ∀ t : Fin 3,
      (G₆₆.trees t).fund = fund ∧
      (G₆₆.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₆₆def, ThreeIterState.stepLeaf_fund, hG₆₅def,
        ThreeIterState.stepLeaf_fund, hG₆₄def, ThreeIterState.stepLeaf_fund]
      exact (hpost₆₃ t).1
    · rw [hG₆₆def, ThreeIterState.stepLeaf_region_tree, hG₆₅def,
        ThreeIterState.stepLeaf_region_tree, hG₆₄def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₆₃ t).2
  -- Post-round-21 build facts, tree 0 (round-21 leaf create at `[0, 1, 0]`).
  have hb₆₆₀ : (G₆₆.trees 0).build =
      (((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0 := by
    have h1 : (G₆₆.trees 0).build = (G₆₅.trees 0).build := by
      rw [hG₆₆def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₆₅.trees 0).build = (G₆₄.trees 0).build := by
      rw [hG₆₅def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₆₄.trees 0).build =
        (G₆₃.trees 0).build.create [0, 1] [0, 1, 0] 0 := by
      rw [hG₆₄def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₆₃₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₆₃₀]
  have hcr₆₆₀ : (G₆₆.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0]} := by
    rw [hb₆₆₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₆₆₀ : (G₆₆.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₆₀]
  have hqR₆₆₀ : (G₆₆.trees 0).build.quota [] = 0 := by
    rw [hb₆₆₀, ← hb₆₃₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₃.trees 0).build) (p := [0, 1]) (q := [0, 1, 0]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₆₃₀
  have hns0₆₆₀ : (G₆₆.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₆₀]
  have hq0₆₆₀ : (G₆₆.trees 0).build.quota [0] = 0 := by
    rw [hb₆₆₀, ← hb₆₃₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₃.trees 0).build) (p := [0, 1]) (q := [0, 1, 0]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₆₃₀
  have hns1₆₆₀ : (G₆₆.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₆₀]
  have hq1₆₆₀ : (G₆₆.trees 0).build.quota [1] = 0 := by
    rw [hb₆₆₀, ← hb₆₃₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₃.trees 0).build) (p := [0, 1]) (q := [0, 1, 0]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₆₃₀
  have hns00₆₆₀ : (G₆₆.trees 0).build.nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 0).build [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₆₀]
  have hq00₆₆₀ : (G₆₆.trees 0).build.quota [0, 0] = 0 := by
    rw [hb₆₆₀, ← hb₆₃₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₃.trees 0).build) (p := [0, 1]) (q := [0, 1, 0]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₆₃₀
  have hns01₆₆₀ : (G₆₆.trees 0).build.nextSlot [0, 1] = 1 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 0).build [0, 1]) = 1
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₀]
      decide
    · intro m hm
      have hm : m = 0 := by omega
      rcases hm with rfl <;> simp [hcr₆₆₀]
  have hq01₆₆₀ : (G₆₆.trees 0).build.quota [0, 1] = 10 := by
    rw [hb₆₆₀, ← hb₆₃₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₆₃.trees 0).build) (p := [0, 1]) (q := [0, 1, 0]) (qq := 0)
      (by decide)
    rw [h1, hq01₆₃₀]
  -- Post-round-21 build facts, tree 1 (round-21 leaf create at `[0, 1, 2]`).
  have hb₆₆₁ : (G₆₆.trees 1).build =
      (((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0 := by
    have h1 : (G₆₆.trees 1).build = (G₆₅.trees 1).build := by
      rw [hG₆₆def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₆₄.trees 1).build = (G₆₃.trees 1).build := by
      rw [hG₆₄def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₆₅.trees 1).build =
        (G₆₄.trees 1).build.create [0, 1] [0, 1, 2] 0 := by
      rw [hG₆₅def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₆₄₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₆₃₁]
  have hcr₆₆₁ : (G₆₆.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2]} := by
    rw [hb₆₆₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₆₆₁ : (G₆₆.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₆₁]
  have hqR₆₆₁ : (G₆₆.trees 1).build.quota [] = 0 := by
    rw [hb₆₆₁, ← hb₆₃₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₃.trees 1).build) (p := [0, 1]) (q := [0, 1, 2]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₆₃₁
  have hns0₆₆₁ : (G₆₆.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₆₆₁]
  have hq0₆₆₁ : (G₆₆.trees 1).build.quota [0] = 0 := by
    rw [hb₆₆₁, ← hb₆₃₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₃.trees 1).build) (p := [0, 1]) (q := [0, 1, 2]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₆₃₁
  have hns1₆₆₁ : (G₆₆.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₆₁]
  have hq1₆₆₁ : (G₆₆.trees 1).build.quota [1] = 0 := by
    rw [hb₆₆₁, ← hb₆₃₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₃.trees 1).build) (p := [0, 1]) (q := [0, 1, 2]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₆₃₁
  have hns00₆₆₁ : (G₆₆.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₆₁]
  have hq00₆₆₁ : (G₆₆.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₆₆₁, ← hb₆₃₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₃.trees 1).build) (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₆₃₁
  have hns01₆₆₁ : (G₆₆.trees 1).build.nextSlot [0, 1] = 3 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 1).build [0, 1]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₆₆₁]
  have hq01₆₆₁ : (G₆₆.trees 1).build.quota [0, 1] = 9 := by
    rw [hb₆₆₁, ← hb₆₃₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₆₃.trees 1).build) (p := [0, 1]) (q := [0, 1, 2]) (qq := 0)
      (by decide)
    rw [h1, hq01₆₃₁]
  -- Post-round-21 build facts, tree 2 (round-21 leaf create at `[0, 1, 1]`).
  have hb₆₆₂ : (G₆₆.trees 2).build =
      (((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0 := by
    have h2 : (G₆₅.trees 2).build = (G₆₄.trees 2).build := by
      rw [hG₆₅def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₆₄.trees 2).build = (G₆₃.trees 2).build := by
      rw [hG₆₄def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₆₆.trees 2).build =
        (G₆₅.trees 2).build.create [0, 1] [0, 1, 1] 0 := by
      rw [hG₆₆def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₆₅₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₆₃₂]
  have hcr₆₆₂ : (G₆₆.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1]} := by
    rw [hb₆₆₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₆₆₂ : (G₆₆.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₆₂]
  have hqR₆₆₂ : (G₆₆.trees 2).build.quota [] = 0 := by
    rw [hb₆₆₂, ← hb₆₃₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₃.trees 2).build) (p := [0, 1]) (q := [0, 1, 1]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₆₃₂
  have hns0₆₆₂ : (G₆₆.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₆₆₂]
  have hq0₆₆₂ : (G₆₆.trees 2).build.quota [0] = 0 := by
    rw [hb₆₆₂, ← hb₆₃₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₃.trees 2).build) (p := [0, 1]) (q := [0, 1, 1]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₆₃₂
  have hns1₆₆₂ : (G₆₆.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₆₂]
  have hq1₆₆₂ : (G₆₆.trees 2).build.quota [1] = 0 := by
    rw [hb₆₆₂, ← hb₆₃₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₃.trees 2).build) (p := [0, 1]) (q := [0, 1, 1]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₆₃₂
  have hns00₆₆₂ : (G₆₆.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₆₂]
  have hq00₆₆₂ : (G₆₆.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₆₆₂, ← hb₆₃₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₃.trees 2).build) (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₆₃₂
  have hns01₆₆₂ : (G₆₆.trees 2).build.nextSlot [0, 1] = 2 := by
    show Nat.find (exists_missing_slot (G₆₆.trees 2).build [0, 1]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₆₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₆₂]
  have hq01₆₆₂ : (G₆₆.trees 2).build.quota [0, 1] = 11 := by
    rw [hb₆₆₂, ← hb₆₃₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₆₃.trees 2).build) (p := [0, 1]) (q := [0, 1, 1]) (qq := 0)
      (by decide)
    rw [h1, hq01₆₃₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁,
    ⟨0, 1, 2, G₆₄, G₆₅, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₆₆, hentries₆₆, hunf₆₆,
    hb₆₆₀, hcr₆₆₀, hnsR₆₆₀, hqR₆₆₀, hns0₆₆₀, hq0₆₆₀, hns1₆₆₀, hq1₆₆₀, hns00₆₆₀, hq00₆₆₀, hns01₆₆₀, hq01₆₆₀,
    hb₆₆₁, hcr₆₆₁, hnsR₆₆₁, hqR₆₆₁, hns0₆₆₁, hq0₆₆₁, hns1₆₆₁, hq1₆₆₁, hns00₆₆₁, hq00₆₆₁, hns01₆₆₁, hq01₆₆₁,
    hb₆₆₂, hcr₆₆₂, hnsR₆₆₂, hqR₆₆₂, hns0₆₆₂, hq0₆₆₂, hns1₆₆₂, hq1₆₆₂, hns00₆₆₂, hq00₆₆₂, hns01₆₆₂, hq01₆₆₂,
    hpost₆₆⟩

end E3TwentySecondRound

section E3TwentyThirdRound

/-- The leaf step at `[0, 1, 1]` on tree `0` after round 22: the twelfth leaf step of the E3 family (round 23, `r = 22`), value `3 * 22 + 0 + 1 = 67`, parent `[0, 1]` created with positive quota and BFS-designated next slot `1`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_one_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 1)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 1])
    (hat : (G.trees t).region.tree.atPath [0, 1, 1] =
      some (WTree.node 0 (some (3 * 22 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 22 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 22 + t.val + 1)
        (WTree.node 0 (some (3 * 22 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 22 + t.val + 1,
    WTree.node 0 (some (3 * 22 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 22 + t.val + 1,
      WTree.node 0 (some (3 * 22 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 3]` on tree `1` after round 22: the twelfth leaf step of the E3 family (round 23, `r = 22`), value `3 * 22 + 1 + 1 = 68`, parent `[0, 1]` created with positive quota and BFS-designated next slot `3`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_three_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 3)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 3])
    (hat : (G.trees t).region.tree.atPath [0, 1, 3] =
      some (WTree.node 0 (some (3 * 22 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 22 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 22 + t.val + 1)
        (WTree.node 0 (some (3 * 22 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 22 + t.val + 1,
    WTree.node 0 (some (3 * 22 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 22 + t.val + 1,
      WTree.node 0 (some (3 * 22 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 2]` on tree `2` after round 22: the twelfth leaf step of the E3 family (round 23, `r = 22`), value `3 * 22 + 2 + 1 = 69`, parent `[0, 1]` created with positive quota and BFS-designated next slot `2`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_two_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 2)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 2])
    (hat : (G.trees t).region.tree.atPath [0, 1, 2] =
      some (WTree.node 0 (some (3 * 22 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 22 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 22 + t.val + 1)
        (WTree.node 0 (some (3 * 22 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 22 + t.val + 1,
    WTree.node 0 (some (3 * 22 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 22 + t.val + 1,
      WTree.node 0 (some (3 * 22 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 800000 in
/-- Round 23: the twelfth leaf round (`r = 22`). After the eleventh leaf round (`bfsLeafRound_twenty_two`), tree `0`
steps at `[0, 1, 1]` (its `[0, 1]` quota is down to 9), tree `1` at `[0, 1, 3]`, and tree `2` at `[0, 1, 2]`, in order `0, 1, 2` (values `67, 68, 69`; bounds
`66 < 67`, `67 < 68`, `68 < 69`), ending at bound `69`. The conclusion
carries the per-tree build equations (twenty-three creates), the updated
nextSlot/quota at `[0, 0]` and `[0, 1]`, and the fund + region-tree
preservation block for the next round. -/
theorem bfsLeafRound_twenty_three
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ G₆₃ G₆₆ G₆₉ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₈.plays k), T₁.tab⟩ G₄₈ G₅₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₁.plays k), T₁.tab⟩ G₅₁ G₅₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₄.plays k), T₁.tab⟩ G₅₄ G₅₇ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₇.plays k), T₁.tab⟩ G₅₇ G₆₀ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₀.plays k), T₁.tab⟩ G₆₀ G₆₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₃.plays k), T₁.tab⟩ G₆₃ G₆₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₆.plays k), T₁.tab⟩ G₆₆ G₆₉ ∧
      G₆₉.bound = 69 ∧
      (G₆₉.trees 0).play.entries = [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 9), (0, 0)] ∧
      ¬ G₆₉.Complete ∧
      (G₆₉.trees 0).build =
        ((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0 ∧
      (G₆₉.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1]} ∧
      (G₆₉.trees 0).build.nextSlot [] = 2 ∧
      (G₆₉.trees 0).build.quota [] = 0 ∧
      (G₆₉.trees 0).build.nextSlot [0] = 2 ∧
      (G₆₉.trees 0).build.quota [0] = 0 ∧
      (G₆₉.trees 0).build.nextSlot [1] = 7 ∧
      (G₆₉.trees 0).build.quota [1] = 0 ∧
      (G₆₉.trees 0).build.nextSlot [0, 0] = 10 ∧
      (G₆₉.trees 0).build.quota [0, 0] = 0 ∧
      (G₆₉.trees 0).build.nextSlot [0, 1] = 2 ∧
      (G₆₉.trees 0).build.quota [0, 1] = 9 ∧
      (G₆₉.trees 1).build =
        ((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0 ∧
      (G₆₉.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3]} ∧
      (G₆₉.trees 1).build.nextSlot [] = 2 ∧
      (G₆₉.trees 1).build.quota [] = 0 ∧
      (G₆₉.trees 1).build.nextSlot [0] = 3 ∧
      (G₆₉.trees 1).build.quota [0] = 0 ∧
      (G₆₉.trees 1).build.nextSlot [1] = 6 ∧
      (G₆₉.trees 1).build.quota [1] = 0 ∧
      (G₆₉.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₆₉.trees 1).build.quota [0, 0] = 0 ∧
      (G₆₉.trees 1).build.nextSlot [0, 1] = 4 ∧
      (G₆₉.trees 1).build.quota [0, 1] = 8 ∧
      (G₆₉.trees 2).build =
        ((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0 ∧
      (G₆₉.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2]} ∧
      (G₆₉.trees 2).build.nextSlot [] = 2 ∧
      (G₆₉.trees 2).build.quota [] = 0 ∧
      (G₆₉.trees 2).build.nextSlot [0] = 4 ∧
      (G₆₉.trees 2).build.quota [0] = 0 ∧
      (G₆₉.trees 2).build.nextSlot [1] = 5 ∧
      (G₆₉.trees 2).build.quota [1] = 0 ∧
      (G₆₉.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₆₉.trees 2).build.quota [0, 0] = 0 ∧
      (G₆₉.trees 2).build.nextSlot [0, 1] = 3 ∧
      (G₆₉.trees 2).build.quota [0, 1] = 10 ∧
      ∀ (t : Fin 3),
        (G₆₉.trees t).fund = fund ∧
        (G₆₉.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 22 gives the focus phase plus the first eleven leaf rounds; the twelfth leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂,
      hb₆₆, hent₆₆, _, hb₆₆₀, hcr₆₆₀, hnsR₆₆₀, hqR₆₆₀, hns0₆₆₀, hq0₆₆₀, hns1₆₆₀, hq1₆₆₀, hns00₆₆₀, hq00₆₆₀, hns01₆₆₀, hq01₆₆₀,
      hb₆₆₁, hcr₆₆₁, hnsR₆₆₁, hqR₆₆₁, hns0₆₆₁, hq0₆₆₁, hns1₆₆₁, hq1₆₆₁, hns00₆₆₁, hq00₆₆₁, hns01₆₆₁, hq01₆₆₁,
      hb₆₆₂, hcr₆₆₂, hnsR₆₆₂, hqR₆₆₂, hns0₆₆₂, hq0₆₆₂, hns1₆₆₂, hq1₆₆₂, hns00₆₆₂, hq00₆₆₂, hns01₆₆₂, hq01₆₆₂,
      hpost₆₆⟩ :=
    bfsLeafRound_twenty_two hfund hTtab hσ
  have hG₆₆ : G₆₆.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₂₂
  have htreeG₆₆ : ∀ t : Fin 3,
      (G₆₆.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₆₆ t).2
  -- Step 1: tree 0 at `[0, 1, 1]` (bound 66, value 67).
  have hlab01_0 : (G₆₆.trees 0).region.labelAt [0, 1] = 1 := by
    have hat : (G₆₆.trees 0).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 0) := by
      rw [htreeG₆₆ 0]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₆₆.trees 0).build.quota [0, 1] := by
    rw [hq01₆₆₀]
    decide
  have hdes_0 : (G₆₆.trees 0).build.IsBfsDesignated [0, 1, 1] := by
    rw [hb₆₆₀]
    exact BuildState.isBfsDesignated_zero_one_one_of_twenty_two_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat01_0 : (G₆₆.trees 0).region.tree.atPath [0, 1, 1] =
      some (WTree.node 0 (some (3 * 22 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₆₆ 0]
    exact bfsTripleInitial_trees_atPath_zero_one_one_t0 hfund
  have hfresh_0 : G₆₆.bound < 3 * 22 + (0 : Fin 3).val + 1 := by
    rw [hb₆₆]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_one_one_t0
    hG₆₆ 0 hcr₆₆₀ hns01₆₆₀ hq_0 hdes_0 hat01_0 hfresh_0
  set G₆₇ := G₆₆.stepLeaf 0 [0, 1] (3 * 22 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 22 + (0 : Fin 3).val + 1)) []) hG₆₆ hfresh_0 with hG₆₇def
  have hG₆₇ : G₆₇.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₆₇ : G₆₇.bound = 67 := by
    have h := ThreeIterState.stepLeaf_bound G₆₆ 0 [0, 1] (3 * 22 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 22 + (0 : Fin 3).val + 1)) []) hG₆₆ hfresh_0
    rw [hb₆₆] at h
    exact h
  have hent₆₇ : (G₆₇.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 9), (0, 0)] := by
    rw [hG₆₇def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₆₆.trees 0).play.entries
        ((G₆₆.trees 0).region.labelAt [0, 1])
        ((G₆₆.trees 0).build.quota [0, 1] - 1) 0 0 =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 9), (0, 0)]
    rw [hent₆₆, hlab01_0, hq01₆₆₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₆₇₁ : (G₆₇.trees 1).build = (G₆₆.trees 1).build := by
    rw [hG₆₇def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₆₇₁ : (G₆₇.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2]} := by
    rw [hb₆₇₁]
    exact hcr₆₆₁
  have htreeG₆₇ : ∀ t : Fin 3,
      (G₆₇.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₆₇def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₆₆ t
  -- Tree 1 steps at `[0, 1, 2]`: quota/nextSlot at `[0, 1]` at G64.
  have hq01₆₇₁ : (G₆₇.trees 1).build.quota [0, 1] = 9 := by
    rw [hb₆₇₁]
    exact hq01₆₆₁
  have hns01₆₇₁ : (G₆₇.trees 1).build.nextSlot [0, 1] = 3 := by
    show Nat.find (exists_missing_slot (G₆₇.trees 1).build [0, 1]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₇₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₆₇₁]
  -- Step 2: tree 1 at `[0, 1, 3]` (bound 67, value 68).
  have hlab01_1 : (G₆₇.trees 1).region.labelAt [0, 1] = 1 := by
    have hat : (G₆₇.trees 1).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 1) := by
      rw [htreeG₆₇ 1]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₆₇.trees 1).build.quota [0, 1] := by
    rw [hq01₆₇₁]
    decide
  have hdes_1 : (G₆₇.trees 1).build.IsBfsDesignated [0, 1, 3] := by
    rw [hb₆₇₁, hb₆₆₁]
    exact BuildState.isBfsDesignated_zero_one_three_of_twenty_two_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat01_1 : (G₆₇.trees 1).region.tree.atPath [0, 1, 3] =
      some (WTree.node 0 (some (3 * 22 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₆₇ 1]
    exact bfsTripleInitial_trees_atPath_zero_one_three hfund
  have hfresh_1 : G₆₇.bound < 3 * 22 + (1 : Fin 3).val + 1 := by
    rw [hb₆₇]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_one_three_t1
    hG₆₇ 1 hcr₆₇₁ hns01₆₇₁ hq_1 hdes_1 hat01_1 hfresh_1
  set G₆₈ := G₆₇.stepLeaf 1 [0, 1] (3 * 22 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 22 + (1 : Fin 3).val + 1)) []) hG₆₇ hfresh_1 with hG₆₈def
  have hG₆₈ : G₆₈.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₆₈ : G₆₈.bound = 68 := by
    have h := ThreeIterState.stepLeaf_bound G₆₇ 1 [0, 1] (3 * 22 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 22 + (1 : Fin 3).val + 1)) []) hG₆₇ hfresh_1
    rw [hb₆₇] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₆₇₂ : (G₆₇.trees 2).build = (G₆₆.trees 2).build := by
    rw [hG₆₇def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₆₈₂ : (G₆₈.trees 2).build = (G₆₇.trees 2).build := by
    rw [hG₆₈def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₆₈₂ : (G₆₈.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1]} := by
    rw [hb₆₈₂, hb₆₇₂]
    exact hcr₆₆₂
  have htreeG₆₈ : ∀ t : Fin 3,
      (G₆₈.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₆₈def, ThreeIterState.stepLeaf_region_tree, hG₆₇def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₆₆ t
  have hq01₆₈₂ : (G₆₈.trees 2).build.quota [0, 1] = 11 := by
    rw [hb₆₈₂, hb₆₇₂]
    exact hq01₆₆₂
  have hns01₆₈₂ : (G₆₈.trees 2).build.nextSlot [0, 1] = 2 := by
    rw [hb₆₈₂, hb₆₇₂]
    exact hns01₆₆₂
  -- Step 3: tree 2 at `[0, 1, 2]` (bound 68, value 69).
  have hlab01_2 : (G₆₈.trees 2).region.labelAt [0, 1] = 1 := by
    have hat : (G₆₈.trees 2).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 2) := by
      rw [htreeG₆₈ 2]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₆₈.trees 2).build.quota [0, 1] := by
    rw [hq01₆₈₂]
    decide
  have hdes_2 : (G₆₈.trees 2).build.IsBfsDesignated [0, 1, 2] := by
    rw [hb₆₈₂, hb₆₇₂, hb₆₆₂]
    exact BuildState.isBfsDesignated_zero_one_two_of_twenty_two_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat01_2 : (G₆₈.trees 2).region.tree.atPath [0, 1, 2] =
      some (WTree.node 0 (some (3 * 22 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₆₈ 2]
    exact bfsTripleInitial_trees_atPath_zero_one_two_t2 hfund
  have hfresh_2 : G₆₈.bound < 3 * 22 + (2 : Fin 3).val + 1 := by
    rw [hb₆₈]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_one_two_t2
    hG₆₈ 2 hcr₆₈₂ hns01₆₈₂ hq_2 hdes_2 hat01_2 hfresh_2
  set G₆₉ := G₆₈.stepLeaf 2 [0, 1] (3 * 22 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 22 + (2 : Fin 3).val + 1)) []) hG₆₈ hfresh_2 with hG₆₉def
  have hG₆₉ : G₆₉.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₆₉ : G₆₉.bound = 69 := by
    have h := ThreeIterState.stepLeaf_bound G₆₈ 2 [0, 1] (3 * 22 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 22 + (2 : Fin 3).val + 1)) []) hG₆₈ hfresh_2
    rw [hb₆₈] at h
    exact h
  -- Post-round-23 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₆₉ : (G₆₉.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 9), (0, 0)] := by
    rw [hG₆₉def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₆₈def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₆₇
  have hunf₆₉ : ¬ G₆₉.Complete := by
    intro hcomp
    have hunf : (G₆₉.trees 0).play.Unfinished :=
      ⟨(1, 9), by rw [hentries₆₉]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₆₉ : ∀ t : Fin 3,
      (G₆₉.trees t).fund = fund ∧
      (G₆₉.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₆₉def, ThreeIterState.stepLeaf_fund, hG₆₈def,
        ThreeIterState.stepLeaf_fund, hG₆₇def, ThreeIterState.stepLeaf_fund]
      exact (hpost₆₆ t).1
    · rw [hG₆₉def, ThreeIterState.stepLeaf_region_tree, hG₆₈def,
        ThreeIterState.stepLeaf_region_tree, hG₆₇def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₆₆ t).2
  -- Post-round-22 build facts, tree 0 (round-22 leaf create at `[0, 1, 1]`).
  have hb₆₉₀ : (G₆₉.trees 0).build =
      ((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0 := by
    have h1 : (G₆₉.trees 0).build = (G₆₈.trees 0).build := by
      rw [hG₆₉def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₆₈.trees 0).build = (G₆₇.trees 0).build := by
      rw [hG₆₈def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₆₇.trees 0).build =
        (G₆₆.trees 0).build.create [0, 1] [0, 1, 1] 0 := by
      rw [hG₆₇def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₆₆₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₆₆₀]
  have hcr₆₉₀ : (G₆₉.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1]} := by
    rw [hb₆₉₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₆₉₀ : (G₆₉.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₉₀]
  have hqR₆₉₀ : (G₆₉.trees 0).build.quota [] = 0 := by
    rw [hb₆₉₀, ← hb₆₆₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₆.trees 0).build) (p := [0, 1]) (q := [0, 1, 1]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₆₆₀
  have hns0₆₉₀ : (G₆₉.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₉₀]
  have hq0₆₉₀ : (G₆₉.trees 0).build.quota [0] = 0 := by
    rw [hb₆₉₀, ← hb₆₆₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₆.trees 0).build) (p := [0, 1]) (q := [0, 1, 1]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₆₆₀
  have hns1₆₉₀ : (G₆₉.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₉₀]
  have hq1₆₉₀ : (G₆₉.trees 0).build.quota [1] = 0 := by
    rw [hb₆₉₀, ← hb₆₆₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₆.trees 0).build) (p := [0, 1]) (q := [0, 1, 1]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₆₆₀
  have hns00₆₉₀ : (G₆₉.trees 0).build.nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 0).build [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₉₀]
  have hq00₆₉₀ : (G₆₉.trees 0).build.quota [0, 0] = 0 := by
    rw [hb₆₉₀, ← hb₆₆₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₆.trees 0).build) (p := [0, 1]) (q := [0, 1, 1]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₆₆₀
  have hns01₆₉₀ : (G₆₉.trees 0).build.nextSlot [0, 1] = 2 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 0).build [0, 1]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₉₀]
  have hq01₆₉₀ : (G₆₉.trees 0).build.quota [0, 1] = 9 := by
    rw [hb₆₉₀, ← hb₆₆₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₆₆.trees 0).build) (p := [0, 1]) (q := [0, 1, 1]) (qq := 0)
      (by decide)
    rw [h1, hq01₆₆₀]
  -- Post-round-22 build facts, tree 1 (round-22 leaf create at `[0, 1, 3]`).
  have hb₆₉₁ : (G₆₉.trees 1).build =
      ((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0 := by
    have h1 : (G₆₉.trees 1).build = (G₆₈.trees 1).build := by
      rw [hG₆₉def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₆₇.trees 1).build = (G₆₆.trees 1).build := by
      rw [hG₆₇def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₆₈.trees 1).build =
        (G₆₇.trees 1).build.create [0, 1] [0, 1, 3] 0 := by
      rw [hG₆₈def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₆₇₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₆₆₁]
  have hcr₆₉₁ : (G₆₉.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3]} := by
    rw [hb₆₉₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₆₉₁ : (G₆₉.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₉₁]
  have hqR₆₉₁ : (G₆₉.trees 1).build.quota [] = 0 := by
    rw [hb₆₉₁, ← hb₆₆₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₆.trees 1).build) (p := [0, 1]) (q := [0, 1, 3]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₆₆₁
  have hns0₆₉₁ : (G₆₉.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₆₉₁]
  have hq0₆₉₁ : (G₆₉.trees 1).build.quota [0] = 0 := by
    rw [hb₆₉₁, ← hb₆₆₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₆.trees 1).build) (p := [0, 1]) (q := [0, 1, 3]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₆₆₁
  have hns1₆₉₁ : (G₆₉.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₉₁]
  have hq1₆₉₁ : (G₆₉.trees 1).build.quota [1] = 0 := by
    rw [hb₆₉₁, ← hb₆₆₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₆.trees 1).build) (p := [0, 1]) (q := [0, 1, 3]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₆₆₁
  have hns00₆₉₁ : (G₆₉.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₉₁]
  have hq00₆₉₁ : (G₆₉.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₆₉₁, ← hb₆₆₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₆.trees 1).build) (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₆₆₁
  have hns01₆₉₁ : (G₆₉.trees 1).build.nextSlot [0, 1] = 4 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 1).build [0, 1]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₆₉₁]
  have hq01₆₉₁ : (G₆₉.trees 1).build.quota [0, 1] = 8 := by
    rw [hb₆₉₁, ← hb₆₆₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₆₆.trees 1).build) (p := [0, 1]) (q := [0, 1, 3]) (qq := 0)
      (by decide)
    rw [h1, hq01₆₆₁]
  -- Post-round-22 build facts, tree 2 (round-22 leaf create at `[0, 1, 2]`).
  have hb₆₉₂ : (G₆₉.trees 2).build =
      ((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0 := by
    have h2 : (G₆₈.trees 2).build = (G₆₇.trees 2).build := by
      rw [hG₆₈def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₆₇.trees 2).build = (G₆₆.trees 2).build := by
      rw [hG₆₇def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₆₉.trees 2).build =
        (G₆₈.trees 2).build.create [0, 1] [0, 1, 2] 0 := by
      rw [hG₆₉def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₆₈₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₆₆₂]
  have hcr₆₉₂ : (G₆₉.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2]} := by
    rw [hb₆₉₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₆₉₂ : (G₆₉.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₆₉₂]
  have hqR₆₉₂ : (G₆₉.trees 2).build.quota [] = 0 := by
    rw [hb₆₉₂, ← hb₆₆₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₆.trees 2).build) (p := [0, 1]) (q := [0, 1, 2]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₆₆₂
  have hns0₆₉₂ : (G₆₉.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₆₉₂]
  have hq0₆₉₂ : (G₆₉.trees 2).build.quota [0] = 0 := by
    rw [hb₆₉₂, ← hb₆₆₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₆.trees 2).build) (p := [0, 1]) (q := [0, 1, 2]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₆₆₂
  have hns1₆₉₂ : (G₆₉.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₉₂]
  have hq1₆₉₂ : (G₆₉.trees 2).build.quota [1] = 0 := by
    rw [hb₆₉₂, ← hb₆₆₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₆.trees 2).build) (p := [0, 1]) (q := [0, 1, 2]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₆₆₂
  have hns00₆₉₂ : (G₆₉.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₆₉₂]
  have hq00₆₉₂ : (G₆₉.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₆₉₂, ← hb₆₆₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₆.trees 2).build) (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₆₆₂
  have hns01₆₉₂ : (G₆₉.trees 2).build.nextSlot [0, 1] = 3 := by
    show Nat.find (exists_missing_slot (G₆₉.trees 2).build [0, 1]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₆₉₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₆₉₂]
  have hq01₆₉₂ : (G₆₉.trees 2).build.quota [0, 1] = 10 := by
    rw [hb₆₉₂, ← hb₆₆₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₆₆.trees 2).build) (p := [0, 1]) (q := [0, 1, 2]) (qq := 0)
      (by decide)
    rw [h1, hq01₆₆₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂,
    ⟨0, 1, 2, G₆₇, G₆₈, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₆₉, hentries₆₉, hunf₆₉,
    hb₆₉₀, hcr₆₉₀, hnsR₆₉₀, hqR₆₉₀, hns0₆₉₀, hq0₆₉₀, hns1₆₉₀, hq1₆₉₀, hns00₆₉₀, hq00₆₉₀, hns01₆₉₀, hq01₆₉₀,
    hb₆₉₁, hcr₆₉₁, hnsR₆₉₁, hqR₆₉₁, hns0₆₉₁, hq0₆₉₁, hns1₆₉₁, hq1₆₉₁, hns00₆₉₁, hq00₆₉₁, hns01₆₉₁, hq01₆₉₁,
    hb₆₉₂, hcr₆₉₂, hnsR₆₉₂, hqR₆₉₂, hns0₆₉₂, hq0₆₉₂, hns1₆₉₂, hq1₆₉₂, hns00₆₉₂, hq00₆₉₂, hns01₆₉₂, hq01₆₉₂,
    hpost₆₉⟩

end E3TwentyThirdRound

section E3TwentyFourthRound

/-- The leaf step at `[0, 1, 2]` on tree `0` after round 23: the thirteenth leaf step of the E3 family (round 24, `r = 23`), value `3 * 23 + 0 + 1 = 70`, parent `[0, 1]` created with positive quota and BFS-designated next slot `2`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_two_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 2)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 2])
    (hat : (G.trees t).region.tree.atPath [0, 1, 2] =
      some (WTree.node 0 (some (3 * 23 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 23 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 23 + t.val + 1)
        (WTree.node 0 (some (3 * 23 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 23 + t.val + 1,
    WTree.node 0 (some (3 * 23 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 23 + t.val + 1,
      WTree.node 0 (some (3 * 23 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 4]` on tree `1` after round 23: the thirteenth leaf step of the E3 family (round 24, `r = 23`), value `3 * 23 + 1 + 1 = 71`, parent `[0, 1]` created with positive quota and BFS-designated next slot `4`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_four_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 4)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 4])
    (hat : (G.trees t).region.tree.atPath [0, 1, 4] =
      some (WTree.node 0 (some (3 * 23 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 23 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 23 + t.val + 1)
        (WTree.node 0 (some (3 * 23 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 23 + t.val + 1,
    WTree.node 0 (some (3 * 23 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 23 + t.val + 1,
      WTree.node 0 (some (3 * 23 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 3]` on tree `2` after round 23: the thirteenth leaf step of the E3 family (round 24, `r = 23`), value `3 * 23 + 2 + 1 = 72`, parent `[0, 1]` created with positive quota and BFS-designated next slot `3`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_three_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 3)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 3])
    (hat : (G.trees t).region.tree.atPath [0, 1, 3] =
      some (WTree.node 0 (some (3 * 23 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 23 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 23 + t.val + 1)
        (WTree.node 0 (some (3 * 23 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 23 + t.val + 1,
    WTree.node 0 (some (3 * 23 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 23 + t.val + 1,
      WTree.node 0 (some (3 * 23 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 800000 in
/-- Round 24: the thirteenth leaf round (`r = 23`). After the twelfth leaf round (`bfsLeafRound_twenty_three`), tree `0`
steps at `[0, 1, 2]` (its `[0, 1]` quota is down to 8), tree `1` at `[0, 1, 4]`, and tree `2` at `[0, 1, 3]`, in order `0, 1, 2` (values `70, 71, 72`; bounds
`69 < 70`, `70 < 71`, `71 < 72`), ending at bound `72`. The conclusion
carries the per-tree build equations (twenty-four creates), the updated
nextSlot/quota at `[0, 0]` and `[0, 1]`, and the fund + region-tree
preservation block for the next round. -/
theorem bfsLeafRound_twenty_four
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ G₆₃ G₆₆ G₆₉ G₇₂ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₈.plays k), T₁.tab⟩ G₄₈ G₅₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₁.plays k), T₁.tab⟩ G₅₁ G₅₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₄.plays k), T₁.tab⟩ G₅₄ G₅₇ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₇.plays k), T₁.tab⟩ G₅₇ G₆₀ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₀.plays k), T₁.tab⟩ G₆₀ G₆₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₃.plays k), T₁.tab⟩ G₆₃ G₆₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₆.plays k), T₁.tab⟩ G₆₆ G₆₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₉.plays k), T₁.tab⟩ G₆₉ G₇₂ ∧
      G₇₂.bound = 72 ∧
      (G₇₂.trees 0).play.entries = [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 8), (0, 0)] ∧
      ¬ G₇₂.Complete ∧
      (G₇₂.trees 0).build =
        (((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0 ∧
      (G₇₂.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2]} ∧
      (G₇₂.trees 0).build.nextSlot [] = 2 ∧
      (G₇₂.trees 0).build.quota [] = 0 ∧
      (G₇₂.trees 0).build.nextSlot [0] = 2 ∧
      (G₇₂.trees 0).build.quota [0] = 0 ∧
      (G₇₂.trees 0).build.nextSlot [1] = 7 ∧
      (G₇₂.trees 0).build.quota [1] = 0 ∧
      (G₇₂.trees 0).build.nextSlot [0, 0] = 10 ∧
      (G₇₂.trees 0).build.quota [0, 0] = 0 ∧
      (G₇₂.trees 0).build.nextSlot [0, 1] = 3 ∧
      (G₇₂.trees 0).build.quota [0, 1] = 8 ∧
      (G₇₂.trees 1).build =
        (((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0 ∧
      (G₇₂.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4]} ∧
      (G₇₂.trees 1).build.nextSlot [] = 2 ∧
      (G₇₂.trees 1).build.quota [] = 0 ∧
      (G₇₂.trees 1).build.nextSlot [0] = 3 ∧
      (G₇₂.trees 1).build.quota [0] = 0 ∧
      (G₇₂.trees 1).build.nextSlot [1] = 6 ∧
      (G₇₂.trees 1).build.quota [1] = 0 ∧
      (G₇₂.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₇₂.trees 1).build.quota [0, 0] = 0 ∧
      (G₇₂.trees 1).build.nextSlot [0, 1] = 5 ∧
      (G₇₂.trees 1).build.quota [0, 1] = 7 ∧
      (G₇₂.trees 2).build =
        (((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0 ∧
      (G₇₂.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3]} ∧
      (G₇₂.trees 2).build.nextSlot [] = 2 ∧
      (G₇₂.trees 2).build.quota [] = 0 ∧
      (G₇₂.trees 2).build.nextSlot [0] = 4 ∧
      (G₇₂.trees 2).build.quota [0] = 0 ∧
      (G₇₂.trees 2).build.nextSlot [1] = 5 ∧
      (G₇₂.trees 2).build.quota [1] = 0 ∧
      (G₇₂.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₇₂.trees 2).build.quota [0, 0] = 0 ∧
      (G₇₂.trees 2).build.nextSlot [0, 1] = 4 ∧
      (G₇₂.trees 2).build.quota [0, 1] = 9 ∧
      ∀ (t : Fin 3),
        (G₇₂.trees t).fund = fund ∧
        (G₇₂.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 23 gives the focus phase plus the first twelve leaf rounds; the thirteenth leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃,
      hb₆₉, hent₆₉, _, hb₆₉₀, hcr₆₉₀, hnsR₆₉₀, hqR₆₉₀, hns0₆₉₀, hq0₆₉₀, hns1₆₉₀, hq1₆₉₀, hns00₆₉₀, hq00₆₉₀, hns01₆₉₀, hq01₆₉₀,
      hb₆₉₁, hcr₆₉₁, hnsR₆₉₁, hqR₆₉₁, hns0₆₉₁, hq0₆₉₁, hns1₆₉₁, hq1₆₉₁, hns00₆₉₁, hq00₆₉₁, hns01₆₉₁, hq01₆₉₁,
      hb₆₉₂, hcr₆₉₂, hnsR₆₉₂, hqR₆₉₂, hns0₆₉₂, hq0₆₉₂, hns1₆₉₂, hq1₆₉₂, hns00₆₉₂, hq00₆₉₂, hns01₆₉₂, hq01₆₉₂,
      hpost₆₉⟩ :=
    bfsLeafRound_twenty_three hfund hTtab hσ
  have hG₆₉ : G₆₉.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₂₃
  have htreeG₆₉ : ∀ t : Fin 3,
      (G₆₉.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₆₉ t).2
  -- Step 1: tree 0 at `[0, 1, 2]` (bound 69, value 70).
  have hlab01_0 : (G₆₉.trees 0).region.labelAt [0, 1] = 1 := by
    have hat : (G₆₉.trees 0).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 0) := by
      rw [htreeG₆₉ 0]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₆₉.trees 0).build.quota [0, 1] := by
    rw [hq01₆₉₀]
    decide
  have hdes_0 : (G₆₉.trees 0).build.IsBfsDesignated [0, 1, 2] := by
    rw [hb₆₉₀]
    exact BuildState.isBfsDesignated_zero_one_two_of_twenty_three_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat01_0 : (G₆₉.trees 0).region.tree.atPath [0, 1, 2] =
      some (WTree.node 0 (some (3 * 23 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₆₉ 0]
    exact bfsTripleInitial_trees_atPath_zero_one_two_t0 hfund
  have hfresh_0 : G₆₉.bound < 3 * 23 + (0 : Fin 3).val + 1 := by
    rw [hb₆₉]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_one_two_t0
    hG₆₉ 0 hcr₆₉₀ hns01₆₉₀ hq_0 hdes_0 hat01_0 hfresh_0
  set G₇₀ := G₆₉.stepLeaf 0 [0, 1] (3 * 23 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 23 + (0 : Fin 3).val + 1)) []) hG₆₉ hfresh_0 with hG₇₀def
  have hG₇₀ : G₇₀.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₇₀ : G₇₀.bound = 70 := by
    have h := ThreeIterState.stepLeaf_bound G₆₉ 0 [0, 1] (3 * 23 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 23 + (0 : Fin 3).val + 1)) []) hG₆₉ hfresh_0
    rw [hb₆₉] at h
    exact h
  have hent₇₀ : (G₇₀.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 8), (0, 0)] := by
    rw [hG₇₀def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₆₉.trees 0).play.entries
        ((G₆₉.trees 0).region.labelAt [0, 1])
        ((G₆₉.trees 0).build.quota [0, 1] - 1) 0 0 =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 8), (0, 0)]
    rw [hent₆₉, hlab01_0, hq01₆₉₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₇₀₁ : (G₇₀.trees 1).build = (G₆₉.trees 1).build := by
    rw [hG₇₀def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₇₀₁ : (G₇₀.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3]} := by
    rw [hb₇₀₁]
    exact hcr₆₉₁
  have htreeG₇₀ : ∀ t : Fin 3,
      (G₇₀.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₇₀def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₆₉ t
  -- Tree 1 steps at `[0, 1, 4]`: quota/nextSlot at `[0, 1]` at G70.
  have hq01₇₀₁ : (G₇₀.trees 1).build.quota [0, 1] = 8 := by
    rw [hb₇₀₁]
    exact hq01₆₉₁
  have hns01₇₀₁ : (G₇₀.trees 1).build.nextSlot [0, 1] = 4 := by
    show Nat.find (exists_missing_slot (G₇₀.trees 1).build [0, 1]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₀₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₇₀₁]
  -- Step 2: tree 1 at `[0, 1, 4]` (bound 70, value 71).
  have hlab01_1 : (G₇₀.trees 1).region.labelAt [0, 1] = 1 := by
    have hat : (G₇₀.trees 1).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 1) := by
      rw [htreeG₇₀ 1]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₇₀.trees 1).build.quota [0, 1] := by
    rw [hq01₇₀₁]
    decide
  have hdes_1 : (G₇₀.trees 1).build.IsBfsDesignated [0, 1, 4] := by
    rw [hb₇₀₁, hb₆₉₁]
    exact BuildState.isBfsDesignated_zero_one_four_of_twenty_three_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat01_1 : (G₇₀.trees 1).region.tree.atPath [0, 1, 4] =
      some (WTree.node 0 (some (3 * 23 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₇₀ 1]
    exact bfsTripleInitial_trees_atPath_zero_one_four hfund
  have hfresh_1 : G₇₀.bound < 3 * 23 + (1 : Fin 3).val + 1 := by
    rw [hb₇₀]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_one_four_t1
    hG₇₀ 1 hcr₇₀₁ hns01₇₀₁ hq_1 hdes_1 hat01_1 hfresh_1
  set G₇₁ := G₇₀.stepLeaf 1 [0, 1] (3 * 23 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 23 + (1 : Fin 3).val + 1)) []) hG₇₀ hfresh_1 with hG₇₁def
  have hG₇₁ : G₇₁.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₇₁ : G₇₁.bound = 71 := by
    have h := ThreeIterState.stepLeaf_bound G₇₀ 1 [0, 1] (3 * 23 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 23 + (1 : Fin 3).val + 1)) []) hG₇₀ hfresh_1
    rw [hb₇₀] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₇₀₂ : (G₇₀.trees 2).build = (G₆₉.trees 2).build := by
    rw [hG₇₀def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₇₁₂ : (G₇₁.trees 2).build = (G₇₀.trees 2).build := by
    rw [hG₇₁def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₇₁₂ : (G₇₁.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2]} := by
    rw [hb₇₁₂, hb₇₀₂]
    exact hcr₆₉₂
  have htreeG₇₁ : ∀ t : Fin 3,
      (G₇₁.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₇₁def, ThreeIterState.stepLeaf_region_tree, hG₇₀def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₆₉ t
  have hq01₇₁₂ : (G₇₁.trees 2).build.quota [0, 1] = 10 := by
    rw [hb₇₁₂, hb₇₀₂]
    exact hq01₆₉₂
  have hns01₇₁₂ : (G₇₁.trees 2).build.nextSlot [0, 1] = 3 := by
    rw [hb₇₁₂, hb₇₀₂]
    exact hns01₆₉₂
  -- Step 3: tree 2 at `[0, 1, 3]` (bound 71, value 72).
  have hlab01_2 : (G₇₁.trees 2).region.labelAt [0, 1] = 1 := by
    have hat : (G₇₁.trees 2).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 2) := by
      rw [htreeG₇₁ 2]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₇₁.trees 2).build.quota [0, 1] := by
    rw [hq01₇₁₂]
    decide
  have hdes_2 : (G₇₁.trees 2).build.IsBfsDesignated [0, 1, 3] := by
    rw [hb₇₁₂, hb₇₀₂, hb₆₉₂]
    exact BuildState.isBfsDesignated_zero_one_three_of_twenty_three_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat01_2 : (G₇₁.trees 2).region.tree.atPath [0, 1, 3] =
      some (WTree.node 0 (some (3 * 23 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₇₁ 2]
    exact bfsTripleInitial_trees_atPath_zero_one_three_t2 hfund
  have hfresh_2 : G₇₁.bound < 3 * 23 + (2 : Fin 3).val + 1 := by
    rw [hb₇₁]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_one_three_t2
    hG₇₁ 2 hcr₇₁₂ hns01₇₁₂ hq_2 hdes_2 hat01_2 hfresh_2
  set G₇₂ := G₇₁.stepLeaf 2 [0, 1] (3 * 23 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 23 + (2 : Fin 3).val + 1)) []) hG₇₁ hfresh_2 with hG₇₂def
  have hG₇₂ : G₇₂.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₇₂ : G₇₂.bound = 72 := by
    have h := ThreeIterState.stepLeaf_bound G₇₁ 2 [0, 1] (3 * 23 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 23 + (2 : Fin 3).val + 1)) []) hG₇₁ hfresh_2
    rw [hb₇₁] at h
    exact h
  -- Post-round-24 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₇₂ : (G₇₂.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 8), (0, 0)] := by
    rw [hG₇₂def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₇₁def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₇₀
  have hunf₇₂ : ¬ G₇₂.Complete := by
    intro hcomp
    have hunf : (G₇₂.trees 0).play.Unfinished :=
      ⟨(1, 8), by rw [hentries₇₂]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₇₂ : ∀ t : Fin 3,
      (G₇₂.trees t).fund = fund ∧
      (G₇₂.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₇₂def, ThreeIterState.stepLeaf_fund, hG₇₁def,
        ThreeIterState.stepLeaf_fund, hG₇₀def, ThreeIterState.stepLeaf_fund]
      exact (hpost₆₉ t).1
    · rw [hG₇₂def, ThreeIterState.stepLeaf_region_tree, hG₇₁def,
        ThreeIterState.stepLeaf_region_tree, hG₇₀def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₆₉ t).2
  -- Post-round-23 build facts, tree 0 (round-23 leaf create at `[0, 1, 2]`).
  have hb₇₂₀ : (G₇₂.trees 0).build =
      (((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0 := by
    have h1 : (G₇₂.trees 0).build = (G₇₁.trees 0).build := by
      rw [hG₇₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₇₁.trees 0).build = (G₇₀.trees 0).build := by
      rw [hG₇₁def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₇₀.trees 0).build =
        (G₆₉.trees 0).build.create [0, 1] [0, 1, 2] 0 := by
      rw [hG₇₀def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₆₉₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₆₉₀]
  have hcr₇₂₀ : (G₇₂.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2]} := by
    rw [hb₇₂₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₇₂₀ : (G₇₂.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₇₂₀]
  have hqR₇₂₀ : (G₇₂.trees 0).build.quota [] = 0 := by
    rw [hb₇₂₀, ← hb₆₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₉.trees 0).build) (p := [0, 1]) (q := [0, 1, 2]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₆₉₀
  have hns0₇₂₀ : (G₇₂.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₇₂₀]
  have hq0₇₂₀ : (G₇₂.trees 0).build.quota [0] = 0 := by
    rw [hb₇₂₀, ← hb₆₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₉.trees 0).build) (p := [0, 1]) (q := [0, 1, 2]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₆₉₀
  have hns1₇₂₀ : (G₇₂.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₂₀]
  have hq1₇₂₀ : (G₇₂.trees 0).build.quota [1] = 0 := by
    rw [hb₇₂₀, ← hb₆₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₉.trees 0).build) (p := [0, 1]) (q := [0, 1, 2]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₆₉₀
  have hns00₇₂₀ : (G₇₂.trees 0).build.nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 0).build [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₂₀]
  have hq00₇₂₀ : (G₇₂.trees 0).build.quota [0, 0] = 0 := by
    rw [hb₇₂₀, ← hb₆₉₀]
    have h2 := BuildState.create_quota_other
      (B := (G₆₉.trees 0).build) (p := [0, 1]) (q := [0, 1, 2]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₆₉₀
  have hns01₇₂₀ : (G₇₂.trees 0).build.nextSlot [0, 1] = 3 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 0).build [0, 1]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₇₂₀]
  have hq01₇₂₀ : (G₇₂.trees 0).build.quota [0, 1] = 8 := by
    rw [hb₇₂₀, ← hb₆₉₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₆₉.trees 0).build) (p := [0, 1]) (q := [0, 1, 2]) (qq := 0)
      (by decide)
    rw [h1, hq01₆₉₀]
  -- Post-round-23 build facts, tree 1 (round-23 leaf create at `[0, 1, 4]`).
  have hb₇₂₁ : (G₇₂.trees 1).build =
      (((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0 := by
    have h1 : (G₇₂.trees 1).build = (G₇₁.trees 1).build := by
      rw [hG₇₂def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₇₀.trees 1).build = (G₆₉.trees 1).build := by
      rw [hG₇₀def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₇₁.trees 1).build =
        (G₇₀.trees 1).build.create [0, 1] [0, 1, 4] 0 := by
      rw [hG₇₁def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₇₀₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₆₉₁]
  have hcr₇₂₁ : (G₇₂.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4]} := by
    rw [hb₇₂₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₇₂₁ : (G₇₂.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₇₂₁]
  have hqR₇₂₁ : (G₇₂.trees 1).build.quota [] = 0 := by
    rw [hb₇₂₁, ← hb₆₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₉.trees 1).build) (p := [0, 1]) (q := [0, 1, 4]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₆₉₁
  have hns0₇₂₁ : (G₇₂.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₇₂₁]
  have hq0₇₂₁ : (G₇₂.trees 1).build.quota [0] = 0 := by
    rw [hb₇₂₁, ← hb₆₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₉.trees 1).build) (p := [0, 1]) (q := [0, 1, 4]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₆₉₁
  have hns1₇₂₁ : (G₇₂.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₂₁]
  have hq1₇₂₁ : (G₇₂.trees 1).build.quota [1] = 0 := by
    rw [hb₇₂₁, ← hb₆₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₉.trees 1).build) (p := [0, 1]) (q := [0, 1, 4]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₆₉₁
  have hns00₇₂₁ : (G₇₂.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₂₁]
  have hq00₇₂₁ : (G₇₂.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₇₂₁, ← hb₆₉₁]
    have h2 := BuildState.create_quota_other
      (B := (G₆₉.trees 1).build) (p := [0, 1]) (q := [0, 1, 4]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₆₉₁
  have hns01₇₂₁ : (G₇₂.trees 1).build.nextSlot [0, 1] = 5 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 1).build [0, 1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₂₁]
  have hq01₇₂₁ : (G₇₂.trees 1).build.quota [0, 1] = 7 := by
    rw [hb₇₂₁, ← hb₆₉₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₆₉.trees 1).build) (p := [0, 1]) (q := [0, 1, 4]) (qq := 0)
      (by decide)
    rw [h1, hq01₆₉₁]
  -- Post-round-23 build facts, tree 2 (round-23 leaf create at `[0, 1, 3]`).
  have hb₇₂₂ : (G₇₂.trees 2).build =
      (((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0 := by
    have h2 : (G₇₁.trees 2).build = (G₇₀.trees 2).build := by
      rw [hG₇₁def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₇₀.trees 2).build = (G₆₉.trees 2).build := by
      rw [hG₇₀def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₇₂.trees 2).build =
        (G₇₁.trees 2).build.create [0, 1] [0, 1, 3] 0 := by
      rw [hG₇₂def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₇₁₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₆₉₂]
  have hcr₇₂₂ : (G₇₂.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3]} := by
    rw [hb₇₂₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₇₂₂ : (G₇₂.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₇₂₂]
  have hqR₇₂₂ : (G₇₂.trees 2).build.quota [] = 0 := by
    rw [hb₇₂₂, ← hb₆₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₉.trees 2).build) (p := [0, 1]) (q := [0, 1, 3]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₆₉₂
  have hns0₇₂₂ : (G₇₂.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₇₂₂]
  have hq0₇₂₂ : (G₇₂.trees 2).build.quota [0] = 0 := by
    rw [hb₇₂₂, ← hb₆₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₉.trees 2).build) (p := [0, 1]) (q := [0, 1, 3]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₆₉₂
  have hns1₇₂₂ : (G₇₂.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₂₂]
  have hq1₇₂₂ : (G₇₂.trees 2).build.quota [1] = 0 := by
    rw [hb₇₂₂, ← hb₆₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₉.trees 2).build) (p := [0, 1]) (q := [0, 1, 3]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₆₉₂
  have hns00₇₂₂ : (G₇₂.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₂₂]
  have hq00₇₂₂ : (G₇₂.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₇₂₂, ← hb₆₉₂]
    have h2 := BuildState.create_quota_other
      (B := (G₆₉.trees 2).build) (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₆₉₂
  have hns01₇₂₂ : (G₇₂.trees 2).build.nextSlot [0, 1] = 4 := by
    show Nat.find (exists_missing_slot (G₇₂.trees 2).build [0, 1]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₂₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₇₂₂]
  have hq01₇₂₂ : (G₇₂.trees 2).build.quota [0, 1] = 9 := by
    rw [hb₇₂₂, ← hb₆₉₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₆₉.trees 2).build) (p := [0, 1]) (q := [0, 1, 3]) (qq := 0)
      (by decide)
    rw [h1, hq01₆₉₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃,
    ⟨0, 1, 2, G₇₀, G₇₁, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₇₂, hentries₇₂, hunf₇₂,
    hb₇₂₀, hcr₇₂₀, hnsR₇₂₀, hqR₇₂₀, hns0₇₂₀, hq0₇₂₀, hns1₇₂₀, hq1₇₂₀, hns00₇₂₀, hq00₇₂₀, hns01₇₂₀, hq01₇₂₀,
    hb₇₂₁, hcr₇₂₁, hnsR₇₂₁, hqR₇₂₁, hns0₇₂₁, hq0₇₂₁, hns1₇₂₁, hq1₇₂₁, hns00₇₂₁, hq00₇₂₁, hns01₇₂₁, hq01₇₂₁,
    hb₇₂₂, hcr₇₂₂, hnsR₇₂₂, hqR₇₂₂, hns0₇₂₂, hq0₇₂₂, hns1₇₂₂, hq1₇₂₂, hns00₇₂₂, hq00₇₂₂, hns01₇₂₂, hq01₇₂₂,
    hpost₇₂⟩

end E3TwentyFourthRound

section E3TwentyFifthRound

/-- The leaf step at `[0, 1, 3]` on tree `0` after round 24: the fourteenth leaf step of the E3 family (round 25, `r = 24`), value `3 * 24 + 0 + 1 = 73`, parent `[0, 1]` created with positive quota and BFS-designated next slot `3`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_three_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 3)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 3])
    (hat : (G.trees t).region.tree.atPath [0, 1, 3] =
      some (WTree.node 0 (some (3 * 24 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 24 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 24 + t.val + 1)
        (WTree.node 0 (some (3 * 24 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 24 + t.val + 1,
    WTree.node 0 (some (3 * 24 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 24 + t.val + 1,
      WTree.node 0 (some (3 * 24 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 5]` on tree `1` after round 24: the fourteenth leaf step of the E3 family (round 25, `r = 24`), value `3 * 24 + 1 + 1 = 74`, parent `[0, 1]` created with positive quota and BFS-designated next slot `5`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_five_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 5)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 5])
    (hat : (G.trees t).region.tree.atPath [0, 1, 5] =
      some (WTree.node 0 (some (3 * 24 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 24 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 24 + t.val + 1)
        (WTree.node 0 (some (3 * 24 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 24 + t.val + 1,
    WTree.node 0 (some (3 * 24 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 24 + t.val + 1,
      WTree.node 0 (some (3 * 24 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 4]` on tree `2` after round 24: the fourteenth leaf step of the E3 family (round 25, `r = 24`), value `3 * 24 + 2 + 1 = 75`, parent `[0, 1]` created with positive quota and BFS-designated next slot `4`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_four_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 4)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 4])
    (hat : (G.trees t).region.tree.atPath [0, 1, 4] =
      some (WTree.node 0 (some (3 * 24 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 24 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 24 + t.val + 1)
        (WTree.node 0 (some (3 * 24 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 24 + t.val + 1,
    WTree.node 0 (some (3 * 24 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 24 + t.val + 1,
      WTree.node 0 (some (3 * 24 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 1600000 in
/-- Round 25: the fourteenth leaf round (`r = 24`). After the thirteenth leaf round (`bfsLeafRound_twenty_four`), tree `0`
steps at `[0, 1, 3]` (its `[0, 1]` quota is down to 7), tree `1` at `[0, 1, 5]`, and tree `2` at `[0, 1, 4]`, in order `0, 1, 2` (values `73, 74, 75`; bounds
`72 < 73`, `73 < 74`, `74 < 75`), ending at bound `75`. The conclusion
carries the per-tree build equations (twenty-five creates), the updated
nextSlot/quota at `[0, 0]` and `[0, 1]`, and the fund + region-tree
preservation block for the next round. -/
theorem bfsLeafRound_twenty_five
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ G₆₃ G₆₆ G₆₉ G₇₂ G₇₅ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₈.plays k), T₁.tab⟩ G₄₈ G₅₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₁.plays k), T₁.tab⟩ G₅₁ G₅₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₄.plays k), T₁.tab⟩ G₅₄ G₅₇ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₇.plays k), T₁.tab⟩ G₅₇ G₆₀ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₀.plays k), T₁.tab⟩ G₆₀ G₆₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₃.plays k), T₁.tab⟩ G₆₃ G₆₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₆.plays k), T₁.tab⟩ G₆₆ G₆₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₉.plays k), T₁.tab⟩ G₆₉ G₇₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₂.plays k), T₁.tab⟩ G₇₂ G₇₅ ∧
      G₇₅.bound = 75 ∧
      (G₇₅.trees 0).play.entries = [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 7), (0, 0)] ∧
      ¬ G₇₅.Complete ∧
      (G₇₅.trees 0).build =
        ((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0 ∧
      (G₇₅.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3]} ∧
      (G₇₅.trees 0).build.nextSlot [] = 2 ∧
      (G₇₅.trees 0).build.quota [] = 0 ∧
      (G₇₅.trees 0).build.nextSlot [0] = 2 ∧
      (G₇₅.trees 0).build.quota [0] = 0 ∧
      (G₇₅.trees 0).build.nextSlot [1] = 7 ∧
      (G₇₅.trees 0).build.quota [1] = 0 ∧
      (G₇₅.trees 0).build.nextSlot [0, 0] = 10 ∧
      (G₇₅.trees 0).build.quota [0, 0] = 0 ∧
      (G₇₅.trees 0).build.nextSlot [0, 1] = 4 ∧
      (G₇₅.trees 0).build.quota [0, 1] = 7 ∧
      (G₇₅.trees 1).build =
        ((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0 ∧
      (G₇₅.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5]} ∧
      (G₇₅.trees 1).build.nextSlot [] = 2 ∧
      (G₇₅.trees 1).build.quota [] = 0 ∧
      (G₇₅.trees 1).build.nextSlot [0] = 3 ∧
      (G₇₅.trees 1).build.quota [0] = 0 ∧
      (G₇₅.trees 1).build.nextSlot [1] = 6 ∧
      (G₇₅.trees 1).build.quota [1] = 0 ∧
      (G₇₅.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₇₅.trees 1).build.quota [0, 0] = 0 ∧
      (G₇₅.trees 1).build.nextSlot [0, 1] = 6 ∧
      (G₇₅.trees 1).build.quota [0, 1] = 6 ∧
      (G₇₅.trees 2).build =
        ((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0 ∧
      (G₇₅.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4]} ∧
      (G₇₅.trees 2).build.nextSlot [] = 2 ∧
      (G₇₅.trees 2).build.quota [] = 0 ∧
      (G₇₅.trees 2).build.nextSlot [0] = 4 ∧
      (G₇₅.trees 2).build.quota [0] = 0 ∧
      (G₇₅.trees 2).build.nextSlot [1] = 5 ∧
      (G₇₅.trees 2).build.quota [1] = 0 ∧
      (G₇₅.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₇₅.trees 2).build.quota [0, 0] = 0 ∧
      (G₇₅.trees 2).build.nextSlot [0, 1] = 5 ∧
      (G₇₅.trees 2).build.quota [0, 1] = 8 ∧
      ∀ (t : Fin 3),
        (G₇₅.trees t).fund = fund ∧
        (G₇₅.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 24 gives the focus phase plus the first thirteen leaf rounds; the fourteenth leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄,
      hb₇₂, hent₇₂, _, hb₇₂₀, hcr₇₂₀, hnsR₇₂₀, hqR₇₂₀, hns0₇₂₀, hq0₇₂₀, hns1₇₂₀, hq1₇₂₀, hns00₇₂₀, hq00₇₂₀, hns01₇₂₀, hq01₇₂₀,
      hb₇₂₁, hcr₇₂₁, hnsR₇₂₁, hqR₇₂₁, hns0₇₂₁, hq0₇₂₁, hns1₇₂₁, hq1₇₂₁, hns00₇₂₁, hq00₇₂₁, hns01₇₂₁, hq01₇₂₁,
      hb₇₂₂, hcr₇₂₂, hnsR₇₂₂, hqR₇₂₂, hns0₇₂₂, hq0₇₂₂, hns1₇₂₂, hq1₇₂₂, hns00₇₂₂, hq00₇₂₂, hns01₇₂₂, hq01₇₂₂,
      hpost₇₂⟩ :=
    bfsLeafRound_twenty_four hfund hTtab hσ
  have hG₇₂ : G₇₂.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₂₄
  have htreeG₇₂ : ∀ t : Fin 3,
      (G₇₂.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₇₂ t).2
  -- Step 1: tree 0 at `[0, 1, 3]` (bound 72, value 73).
  have hlab01_0 : (G₇₂.trees 0).region.labelAt [0, 1] = 1 := by
    have hat : (G₇₂.trees 0).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 0) := by
      rw [htreeG₇₂ 0]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₇₂.trees 0).build.quota [0, 1] := by
    rw [hq01₇₂₀]
    decide
  have hdes_0 : (G₇₂.trees 0).build.IsBfsDesignated [0, 1, 3] := by
    rw [hb₇₂₀]
    exact BuildState.isBfsDesignated_zero_one_three_of_twenty_four_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat01_0 : (G₇₂.trees 0).region.tree.atPath [0, 1, 3] =
      some (WTree.node 0 (some (3 * 24 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₇₂ 0]
    exact bfsTripleInitial_trees_atPath_zero_one_three_t0 hfund
  have hfresh_0 : G₇₂.bound < 3 * 24 + (0 : Fin 3).val + 1 := by
    rw [hb₇₂]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_one_three_t0
    hG₇₂ 0 hcr₇₂₀ hns01₇₂₀ hq_0 hdes_0 hat01_0 hfresh_0
  set G₇₃ := G₇₂.stepLeaf 0 [0, 1] (3 * 24 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 24 + (0 : Fin 3).val + 1)) []) hG₇₂ hfresh_0 with hG₇₃def
  have hG₇₃ : G₇₃.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₇₃ : G₇₃.bound = 73 := by
    have h := ThreeIterState.stepLeaf_bound G₇₂ 0 [0, 1] (3 * 24 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 24 + (0 : Fin 3).val + 1)) []) hG₇₂ hfresh_0
    rw [hb₇₂] at h
    exact h
  have hent₇₃ : (G₇₃.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 7), (0, 0)] := by
    rw [hG₇₃def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₇₂.trees 0).play.entries
        ((G₇₂.trees 0).region.labelAt [0, 1])
        ((G₇₂.trees 0).build.quota [0, 1] - 1) 0 0 =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 7), (0, 0)]
    rw [hent₇₂, hlab01_0, hq01₇₂₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₇₃₁ : (G₇₃.trees 1).build = (G₇₂.trees 1).build := by
    rw [hG₇₃def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₇₃₁ : (G₇₃.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4]} := by
    rw [hb₇₃₁]
    exact hcr₇₂₁
  have htreeG₇₃ : ∀ t : Fin 3,
      (G₇₃.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₇₃def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₇₂ t
  -- Tree 1 steps at `[0, 1, 5]`: quota/nextSlot at `[0, 1]` at G73.
  have hq01₇₃₁ : (G₇₃.trees 1).build.quota [0, 1] = 7 := by
    rw [hb₇₃₁]
    exact hq01₇₂₁
  have hns01₇₃₁ : (G₇₃.trees 1).build.nextSlot [0, 1] = 5 := by
    show Nat.find (exists_missing_slot (G₇₃.trees 1).build [0, 1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₃₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₃₁]
  -- Step 2: tree 1 at `[0, 1, 5]` (bound 73, value 74).
  have hlab01_1 : (G₇₃.trees 1).region.labelAt [0, 1] = 1 := by
    have hat : (G₇₃.trees 1).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 1) := by
      rw [htreeG₇₃ 1]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₇₃.trees 1).build.quota [0, 1] := by
    rw [hq01₇₃₁]
    decide
  have hdes_1 : (G₇₃.trees 1).build.IsBfsDesignated [0, 1, 5] := by
    rw [hb₇₃₁, hb₇₂₁]
    exact BuildState.isBfsDesignated_zero_one_five_of_twenty_four_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat01_1 : (G₇₃.trees 1).region.tree.atPath [0, 1, 5] =
      some (WTree.node 0 (some (3 * 24 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₇₃ 1]
    exact bfsTripleInitial_trees_atPath_zero_one_five hfund
  have hfresh_1 : G₇₃.bound < 3 * 24 + (1 : Fin 3).val + 1 := by
    rw [hb₇₃]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_one_five_t1
    hG₇₃ 1 hcr₇₃₁ hns01₇₃₁ hq_1 hdes_1 hat01_1 hfresh_1
  set G₇₄ := G₇₃.stepLeaf 1 [0, 1] (3 * 24 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 24 + (1 : Fin 3).val + 1)) []) hG₇₃ hfresh_1 with hG₇₄def
  have hG₇₄ : G₇₄.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₇₄ : G₇₄.bound = 74 := by
    have h := ThreeIterState.stepLeaf_bound G₇₃ 1 [0, 1] (3 * 24 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 24 + (1 : Fin 3).val + 1)) []) hG₇₃ hfresh_1
    rw [hb₇₃] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₇₃₂ : (G₇₃.trees 2).build = (G₇₂.trees 2).build := by
    rw [hG₇₃def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₇₄₂ : (G₇₄.trees 2).build = (G₇₃.trees 2).build := by
    rw [hG₇₄def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₇₄₂ : (G₇₄.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3]} := by
    rw [hb₇₄₂, hb₇₃₂]
    exact hcr₇₂₂
  have htreeG₇₄ : ∀ t : Fin 3,
      (G₇₄.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₇₄def, ThreeIterState.stepLeaf_region_tree, hG₇₃def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₇₂ t
  have hq01₇₄₂ : (G₇₄.trees 2).build.quota [0, 1] = 9 := by
    rw [hb₇₄₂, hb₇₃₂]
    exact hq01₇₂₂
  have hns01₇₄₂ : (G₇₄.trees 2).build.nextSlot [0, 1] = 4 := by
    rw [hb₇₄₂, hb₇₃₂]
    exact hns01₇₂₂
  -- Step 3: tree 2 at `[0, 1, 4]` (bound 74, value 75).
  have hlab01_2 : (G₇₄.trees 2).region.labelAt [0, 1] = 1 := by
    have hat : (G₇₄.trees 2).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 2) := by
      rw [htreeG₇₄ 2]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₇₄.trees 2).build.quota [0, 1] := by
    rw [hq01₇₄₂]
    decide
  have hdes_2 : (G₇₄.trees 2).build.IsBfsDesignated [0, 1, 4] := by
    rw [hb₇₄₂, hb₇₃₂, hb₇₂₂]
    exact BuildState.isBfsDesignated_zero_one_four_of_twenty_four_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat01_2 : (G₇₄.trees 2).region.tree.atPath [0, 1, 4] =
      some (WTree.node 0 (some (3 * 24 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₇₄ 2]
    exact bfsTripleInitial_trees_atPath_zero_one_four_t2 hfund
  have hfresh_2 : G₇₄.bound < 3 * 24 + (2 : Fin 3).val + 1 := by
    rw [hb₇₄]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_one_four_t2
    hG₇₄ 2 hcr₇₄₂ hns01₇₄₂ hq_2 hdes_2 hat01_2 hfresh_2
  set G₇₅ := G₇₄.stepLeaf 2 [0, 1] (3 * 24 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 24 + (2 : Fin 3).val + 1)) []) hG₇₄ hfresh_2 with hG₇₅def
  have hG₇₅ : G₇₅.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₇₅ : G₇₅.bound = 75 := by
    have h := ThreeIterState.stepLeaf_bound G₇₄ 2 [0, 1] (3 * 24 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 24 + (2 : Fin 3).val + 1)) []) hG₇₄ hfresh_2
    rw [hb₇₄] at h
    exact h
  -- Post-round-25 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₇₅ : (G₇₅.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 7), (0, 0)] := by
    rw [hG₇₅def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₇₄def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₇₃
  have hunf₇₅ : ¬ G₇₅.Complete := by
    intro hcomp
    have hunf : (G₇₅.trees 0).play.Unfinished :=
      ⟨(1, 7), by rw [hentries₇₅]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₇₅ : ∀ t : Fin 3,
      (G₇₅.trees t).fund = fund ∧
      (G₇₅.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₇₅def, ThreeIterState.stepLeaf_fund, hG₇₄def,
        ThreeIterState.stepLeaf_fund, hG₇₃def, ThreeIterState.stepLeaf_fund]
      exact (hpost₇₂ t).1
    · rw [hG₇₅def, ThreeIterState.stepLeaf_region_tree, hG₇₄def,
        ThreeIterState.stepLeaf_region_tree, hG₇₃def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₇₂ t).2
  -- Post-round-24 build facts, tree 0 (round-24 leaf create at `[0, 1, 3]`).
  have hb₇₅₀ : (G₇₅.trees 0).build =
      ((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0 := by
    have h1 : (G₇₅.trees 0).build = (G₇₄.trees 0).build := by
      rw [hG₇₅def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₇₄.trees 0).build = (G₇₃.trees 0).build := by
      rw [hG₇₄def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₇₃.trees 0).build =
        (G₇₂.trees 0).build.create [0, 1] [0, 1, 3] 0 := by
      rw [hG₇₃def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₇₂₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₇₂₀]
  have hcr₇₅₀ : (G₇₅.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3]} := by
    rw [hb₇₅₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₇₅₀ : (G₇₅.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₇₅₀]
  have hqR₇₅₀ : (G₇₅.trees 0).build.quota [] = 0 := by
    rw [hb₇₅₀, ← hb₇₂₀]
    have h2 := BuildState.create_quota_other
      (B := (G₇₂.trees 0).build) (p := [0, 1]) (q := [0, 1, 3]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₇₂₀
  have hns0₇₅₀ : (G₇₅.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₇₅₀]
  have hq0₇₅₀ : (G₇₅.trees 0).build.quota [0] = 0 := by
    rw [hb₇₅₀, ← hb₇₂₀]
    have h2 := BuildState.create_quota_other
      (B := (G₇₂.trees 0).build) (p := [0, 1]) (q := [0, 1, 3]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₇₂₀
  have hns1₇₅₀ : (G₇₅.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₅₀]
  have hq1₇₅₀ : (G₇₅.trees 0).build.quota [1] = 0 := by
    rw [hb₇₅₀, ← hb₇₂₀]
    have h2 := BuildState.create_quota_other
      (B := (G₇₂.trees 0).build) (p := [0, 1]) (q := [0, 1, 3]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₇₂₀
  have hns00₇₅₀ : (G₇₅.trees 0).build.nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 0).build [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₅₀]
  have hq00₇₅₀ : (G₇₅.trees 0).build.quota [0, 0] = 0 := by
    rw [hb₇₅₀, ← hb₇₂₀]
    have h2 := BuildState.create_quota_other
      (B := (G₇₂.trees 0).build) (p := [0, 1]) (q := [0, 1, 3]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₇₂₀
  have hns01₇₅₀ : (G₇₅.trees 0).build.nextSlot [0, 1] = 4 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 0).build [0, 1]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₇₅₀]
  have hq01₇₅₀ : (G₇₅.trees 0).build.quota [0, 1] = 7 := by
    rw [hb₇₅₀, ← hb₇₂₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₇₂.trees 0).build) (p := [0, 1]) (q := [0, 1, 3]) (qq := 0)
      (by decide)
    rw [h1, hq01₇₂₀]
  -- Post-round-24 build facts, tree 1 (round-24 leaf create at `[0, 1, 5]`).
  have hb₇₅₁ : (G₇₅.trees 1).build =
      ((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0 := by
    have h1 : (G₇₅.trees 1).build = (G₇₄.trees 1).build := by
      rw [hG₇₅def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₇₃.trees 1).build = (G₇₂.trees 1).build := by
      rw [hG₇₃def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₇₄.trees 1).build =
        (G₇₃.trees 1).build.create [0, 1] [0, 1, 5] 0 := by
      rw [hG₇₄def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₇₃₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₇₂₁]
  have hcr₇₅₁ : (G₇₅.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5]} := by
    rw [hb₇₅₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₇₅₁ : (G₇₅.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₇₅₁]
  have hqR₇₅₁ : (G₇₅.trees 1).build.quota [] = 0 := by
    rw [hb₇₅₁, ← hb₇₂₁]
    have h2 := BuildState.create_quota_other
      (B := (G₇₂.trees 1).build) (p := [0, 1]) (q := [0, 1, 5]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₇₂₁
  have hns0₇₅₁ : (G₇₅.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₇₅₁]
  have hq0₇₅₁ : (G₇₅.trees 1).build.quota [0] = 0 := by
    rw [hb₇₅₁, ← hb₇₂₁]
    have h2 := BuildState.create_quota_other
      (B := (G₇₂.trees 1).build) (p := [0, 1]) (q := [0, 1, 5]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₇₂₁
  have hns1₇₅₁ : (G₇₅.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₅₁]
  have hq1₇₅₁ : (G₇₅.trees 1).build.quota [1] = 0 := by
    rw [hb₇₅₁, ← hb₇₂₁]
    have h2 := BuildState.create_quota_other
      (B := (G₇₂.trees 1).build) (p := [0, 1]) (q := [0, 1, 5]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₇₂₁
  have hns00₇₅₁ : (G₇₅.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₅₁]
  have hq00₇₅₁ : (G₇₅.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₇₅₁, ← hb₇₂₁]
    have h2 := BuildState.create_quota_other
      (B := (G₇₂.trees 1).build) (p := [0, 1]) (q := [0, 1, 5]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₇₂₁
  have hns01₇₅₁ : (G₇₅.trees 1).build.nextSlot [0, 1] = 6 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 1).build [0, 1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₅₁]
  have hq01₇₅₁ : (G₇₅.trees 1).build.quota [0, 1] = 6 := by
    rw [hb₇₅₁, ← hb₇₂₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₇₂.trees 1).build) (p := [0, 1]) (q := [0, 1, 5]) (qq := 0)
      (by decide)
    rw [h1, hq01₇₂₁]
  -- Post-round-24 build facts, tree 2 (round-24 leaf create at `[0, 1, 4]`).
  have hb₇₅₂ : (G₇₅.trees 2).build =
      ((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0 := by
    have h2 : (G₇₄.trees 2).build = (G₇₃.trees 2).build := by
      rw [hG₇₄def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₇₃.trees 2).build = (G₇₂.trees 2).build := by
      rw [hG₇₃def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₇₅.trees 2).build =
        (G₇₄.trees 2).build.create [0, 1] [0, 1, 4] 0 := by
      rw [hG₇₅def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₇₄₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₇₂₂]
  have hcr₇₅₂ : (G₇₅.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4]} := by
    rw [hb₇₅₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₇₅₂ : (G₇₅.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₇₅₂]
  have hqR₇₅₂ : (G₇₅.trees 2).build.quota [] = 0 := by
    rw [hb₇₅₂, ← hb₇₂₂]
    have h2 := BuildState.create_quota_other
      (B := (G₇₂.trees 2).build) (p := [0, 1]) (q := [0, 1, 4]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₇₂₂
  have hns0₇₅₂ : (G₇₅.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₇₅₂]
  have hq0₇₅₂ : (G₇₅.trees 2).build.quota [0] = 0 := by
    rw [hb₇₅₂, ← hb₇₂₂]
    have h2 := BuildState.create_quota_other
      (B := (G₇₂.trees 2).build) (p := [0, 1]) (q := [0, 1, 4]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₇₂₂
  have hns1₇₅₂ : (G₇₅.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₅₂]
  have hq1₇₅₂ : (G₇₅.trees 2).build.quota [1] = 0 := by
    rw [hb₇₅₂, ← hb₇₂₂]
    have h2 := BuildState.create_quota_other
      (B := (G₇₂.trees 2).build) (p := [0, 1]) (q := [0, 1, 4]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₇₂₂
  have hns00₇₅₂ : (G₇₅.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₅₂]
  have hq00₇₅₂ : (G₇₅.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₇₅₂, ← hb₇₂₂]
    have h2 := BuildState.create_quota_other
      (B := (G₇₂.trees 2).build) (p := [0, 1]) (q := [0, 1, 4]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₇₂₂
  have hns01₇₅₂ : (G₇₅.trees 2).build.nextSlot [0, 1] = 5 := by
    show Nat.find (exists_missing_slot (G₇₅.trees 2).build [0, 1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₅₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₅₂]
  have hq01₇₅₂ : (G₇₅.trees 2).build.quota [0, 1] = 8 := by
    rw [hb₇₅₂, ← hb₇₂₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₇₂.trees 2).build) (p := [0, 1]) (q := [0, 1, 4]) (qq := 0)
      (by decide)
    rw [h1, hq01₇₂₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄,
    ⟨0, 1, 2, G₇₃, G₇₄, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₇₅, hentries₇₅, hunf₇₅,
    hb₇₅₀, hcr₇₅₀, hnsR₇₅₀, hqR₇₅₀, hns0₇₅₀, hq0₇₅₀, hns1₇₅₀, hq1₇₅₀, hns00₇₅₀, hq00₇₅₀, hns01₇₅₀, hq01₇₅₀,
    hb₇₅₁, hcr₇₅₁, hnsR₇₅₁, hqR₇₅₁, hns0₇₅₁, hq0₇₅₁, hns1₇₅₁, hq1₇₅₁, hns00₇₅₁, hq00₇₅₁, hns01₇₅₁, hq01₇₅₁,
    hb₇₅₂, hcr₇₅₂, hnsR₇₅₂, hqR₇₅₂, hns0₇₅₂, hq0₇₅₂, hns1₇₅₂, hq1₇₅₂, hns00₇₅₂, hq00₇₅₂, hns01₇₅₂, hq01₇₅₂,
    hpost₇₅⟩

end E3TwentyFifthRound

section E3TwentySixthRound

/-- The leaf step at `[0, 1, 4]` on tree `0` after round 25: the fifteenth leaf step of the E3 family (round 26, `r = 25`), value `3 * 25 + 0 + 1 = 76`, parent `[0, 1]` created with positive quota and BFS-designated next slot `4`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_four_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 4)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 4])
    (hat : (G.trees t).region.tree.atPath [0, 1, 4] =
      some (WTree.node 0 (some (3 * 25 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 25 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 25 + t.val + 1)
        (WTree.node 0 (some (3 * 25 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 25 + t.val + 1,
    WTree.node 0 (some (3 * 25 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 25 + t.val + 1,
      WTree.node 0 (some (3 * 25 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 6]` on tree `1` after round 25: the fifteenth leaf step of the E3 family (round 26, `r = 25`), value `3 * 25 + 1 + 1 = 77`, parent `[0, 1]` created with positive quota and BFS-designated next slot `6`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_six_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 6)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 6])
    (hat : (G.trees t).region.tree.atPath [0, 1, 6] =
      some (WTree.node 0 (some (3 * 25 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 25 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 25 + t.val + 1)
        (WTree.node 0 (some (3 * 25 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 25 + t.val + 1,
    WTree.node 0 (some (3 * 25 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 25 + t.val + 1,
      WTree.node 0 (some (3 * 25 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 5]` on tree `2` after round 25: the fifteenth leaf step of the E3 family (round 26, `r = 25`), value `3 * 25 + 2 + 1 = 78`, parent `[0, 1]` created with positive quota and BFS-designated next slot `5`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_five_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 5)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 5])
    (hat : (G.trees t).region.tree.atPath [0, 1, 5] =
      some (WTree.node 0 (some (3 * 25 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 25 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 25 + t.val + 1)
        (WTree.node 0 (some (3 * 25 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 25 + t.val + 1,
    WTree.node 0 (some (3 * 25 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 25 + t.val + 1,
      WTree.node 0 (some (3 * 25 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 1600000 in
/-- Round 26: the fifteenth leaf round (`r = 25`). After the fourteenth leaf round (`bfsLeafRound_twenty_five`), tree `0`
steps at `[0, 1, 4]` (its `[0, 1]` quota is down to 6), tree `1` at `[0, 1, 6]`, and tree `2` at `[0, 1, 5]`, in order `0, 1, 2` (values `76, 77, 78`; bounds
`75 < 76`, `76 < 77`, `77 < 78`), ending at bound `78`. The conclusion
carries the per-tree build equations (twenty-six creates), the updated
nextSlot/quota at `[0, 0]` and `[0, 1]`, and the fund + region-tree
preservation block for the next round. -/
theorem bfsLeafRound_twenty_six
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ G₆₃ G₆₆ G₆₉ G₇₂ G₇₅ G₇₈ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₈.plays k), T₁.tab⟩ G₄₈ G₅₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₁.plays k), T₁.tab⟩ G₅₁ G₅₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₄.plays k), T₁.tab⟩ G₅₄ G₅₇ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₇.plays k), T₁.tab⟩ G₅₇ G₆₀ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₀.plays k), T₁.tab⟩ G₆₀ G₆₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₃.plays k), T₁.tab⟩ G₆₃ G₆₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₆.plays k), T₁.tab⟩ G₆₆ G₆₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₉.plays k), T₁.tab⟩ G₆₉ G₇₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₂.plays k), T₁.tab⟩ G₇₂ G₇₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₅.plays k), T₁.tab⟩ G₇₅ G₇₈ ∧
      G₇₈.bound = 78 ∧
      (G₇₈.trees 0).play.entries = [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 6), (0, 0)] ∧
      ¬ G₇₈.Complete ∧
      (G₇₈.trees 0).build =
        (((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0 ∧
      (G₇₈.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4]} ∧
      (G₇₈.trees 0).build.nextSlot [] = 2 ∧
      (G₇₈.trees 0).build.quota [] = 0 ∧
      (G₇₈.trees 0).build.nextSlot [0] = 2 ∧
      (G₇₈.trees 0).build.quota [0] = 0 ∧
      (G₇₈.trees 0).build.nextSlot [1] = 7 ∧
      (G₇₈.trees 0).build.quota [1] = 0 ∧
      (G₇₈.trees 0).build.nextSlot [0, 0] = 10 ∧
      (G₇₈.trees 0).build.quota [0, 0] = 0 ∧
      (G₇₈.trees 0).build.nextSlot [0, 1] = 5 ∧
      (G₇₈.trees 0).build.quota [0, 1] = 6 ∧
      (G₇₈.trees 1).build =
        (((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0 ∧
      (G₇₈.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6]} ∧
      (G₇₈.trees 1).build.nextSlot [] = 2 ∧
      (G₇₈.trees 1).build.quota [] = 0 ∧
      (G₇₈.trees 1).build.nextSlot [0] = 3 ∧
      (G₇₈.trees 1).build.quota [0] = 0 ∧
      (G₇₈.trees 1).build.nextSlot [1] = 6 ∧
      (G₇₈.trees 1).build.quota [1] = 0 ∧
      (G₇₈.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₇₈.trees 1).build.quota [0, 0] = 0 ∧
      (G₇₈.trees 1).build.nextSlot [0, 1] = 7 ∧
      (G₇₈.trees 1).build.quota [0, 1] = 5 ∧
      (G₇₈.trees 2).build =
        (((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0 ∧
      (G₇₈.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5]} ∧
      (G₇₈.trees 2).build.nextSlot [] = 2 ∧
      (G₇₈.trees 2).build.quota [] = 0 ∧
      (G₇₈.trees 2).build.nextSlot [0] = 4 ∧
      (G₇₈.trees 2).build.quota [0] = 0 ∧
      (G₇₈.trees 2).build.nextSlot [1] = 5 ∧
      (G₇₈.trees 2).build.quota [1] = 0 ∧
      (G₇₈.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₇₈.trees 2).build.quota [0, 0] = 0 ∧
      (G₇₈.trees 2).build.nextSlot [0, 1] = 6 ∧
      (G₇₈.trees 2).build.quota [0, 1] = 7 ∧
      ∀ (t : Fin 3),
        (G₇₈.trees t).fund = fund ∧
        (G₇₈.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 25 gives the focus phase plus the first fourteen leaf rounds; the fifteenth leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅,
      hb₇₅, hent₇₅, _, hb₇₅₀, hcr₇₅₀, hnsR₇₅₀, hqR₇₅₀, hns0₇₅₀, hq0₇₅₀, hns1₇₅₀, hq1₇₅₀, hns00₇₅₀, hq00₇₅₀, hns01₇₅₀, hq01₇₅₀,
      hb₇₅₁, hcr₇₅₁, hnsR₇₅₁, hqR₇₅₁, hns0₇₅₁, hq0₇₅₁, hns1₇₅₁, hq1₇₅₁, hns00₇₅₁, hq00₇₅₁, hns01₇₅₁, hq01₇₅₁,
      hb₇₅₂, hcr₇₅₂, hnsR₇₅₂, hqR₇₅₂, hns0₇₅₂, hq0₇₅₂, hns1₇₅₂, hq1₇₅₂, hns00₇₅₂, hq00₇₅₂, hns01₇₅₂, hq01₇₅₂,
      hpost₇₅⟩ :=
    bfsLeafRound_twenty_five hfund hTtab hσ
  have hG₇₅ : G₇₅.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₂₅
  have htreeG₇₅ : ∀ t : Fin 3,
      (G₇₅.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₇₅ t).2
  -- Step 1: tree 0 at `[0, 1, 4]` (bound 75, value 76).
  have hlab01_0 : (G₇₅.trees 0).region.labelAt [0, 1] = 1 := by
    have hat : (G₇₅.trees 0).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 0) := by
      rw [htreeG₇₅ 0]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₇₅.trees 0).build.quota [0, 1] := by
    rw [hq01₇₅₀]
    decide
  have hdes_0 : (G₇₅.trees 0).build.IsBfsDesignated [0, 1, 4] := by
    rw [hb₇₅₀]
    exact BuildState.isBfsDesignated_zero_one_four_of_twenty_five_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat01_0 : (G₇₅.trees 0).region.tree.atPath [0, 1, 4] =
      some (WTree.node 0 (some (3 * 25 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₇₅ 0]
    exact bfsTripleInitial_trees_atPath_zero_one_four_t0 hfund
  have hfresh_0 : G₇₅.bound < 3 * 25 + (0 : Fin 3).val + 1 := by
    rw [hb₇₅]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_one_four_t0
    hG₇₅ 0 hcr₇₅₀ hns01₇₅₀ hq_0 hdes_0 hat01_0 hfresh_0
  set G₇₆ := G₇₅.stepLeaf 0 [0, 1] (3 * 25 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 25 + (0 : Fin 3).val + 1)) []) hG₇₅ hfresh_0 with hG₇₆def
  have hG₇₆ : G₇₆.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₇₆ : G₇₆.bound = 76 := by
    have h := ThreeIterState.stepLeaf_bound G₇₅ 0 [0, 1] (3 * 25 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 25 + (0 : Fin 3).val + 1)) []) hG₇₅ hfresh_0
    rw [hb₇₅] at h
    exact h
  have hent₇₆ : (G₇₆.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 6), (0, 0)] := by
    rw [hG₇₆def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₇₅.trees 0).play.entries
        ((G₇₅.trees 0).region.labelAt [0, 1])
        ((G₇₅.trees 0).build.quota [0, 1] - 1) 0 0 =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 6), (0, 0)]
    rw [hent₇₅, hlab01_0, hq01₇₅₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₇₆₁ : (G₇₆.trees 1).build = (G₇₅.trees 1).build := by
    rw [hG₇₆def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₇₆₁ : (G₇₆.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5]} := by
    rw [hb₇₆₁]
    exact hcr₇₅₁
  have htreeG₇₆ : ∀ t : Fin 3,
      (G₇₆.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₇₆def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₇₅ t
  -- Tree 1 steps at `[0, 1, 6]`: quota/nextSlot at `[0, 1]` at G76.
  have hq01₇₆₁ : (G₇₆.trees 1).build.quota [0, 1] = 6 := by
    rw [hb₇₆₁]
    exact hq01₇₅₁
  have hns01₇₆₁ : (G₇₆.trees 1).build.nextSlot [0, 1] = 6 := by
    show Nat.find (exists_missing_slot (G₇₆.trees 1).build [0, 1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₆₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₆₁]
  -- Step 2: tree 1 at `[0, 1, 6]` (bound 76, value 77).
  have hlab01_1 : (G₇₆.trees 1).region.labelAt [0, 1] = 1 := by
    have hat : (G₇₆.trees 1).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 1) := by
      rw [htreeG₇₆ 1]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₇₆.trees 1).build.quota [0, 1] := by
    rw [hq01₇₆₁]
    decide
  have hdes_1 : (G₇₆.trees 1).build.IsBfsDesignated [0, 1, 6] := by
    rw [hb₇₆₁, hb₇₅₁]
    exact BuildState.isBfsDesignated_zero_one_six_of_twenty_five_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat01_1 : (G₇₆.trees 1).region.tree.atPath [0, 1, 6] =
      some (WTree.node 0 (some (3 * 25 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₇₆ 1]
    exact bfsTripleInitial_trees_atPath_zero_one_six hfund
  have hfresh_1 : G₇₆.bound < 3 * 25 + (1 : Fin 3).val + 1 := by
    rw [hb₇₆]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_one_six_t1
    hG₇₆ 1 hcr₇₆₁ hns01₇₆₁ hq_1 hdes_1 hat01_1 hfresh_1
  set G₇₇ := G₇₆.stepLeaf 1 [0, 1] (3 * 25 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 25 + (1 : Fin 3).val + 1)) []) hG₇₆ hfresh_1 with hG₇₇def
  have hG₇₇ : G₇₇.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₇₇ : G₇₇.bound = 77 := by
    have h := ThreeIterState.stepLeaf_bound G₇₆ 1 [0, 1] (3 * 25 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 25 + (1 : Fin 3).val + 1)) []) hG₇₆ hfresh_1
    rw [hb₇₆] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₇₆₂ : (G₇₆.trees 2).build = (G₇₅.trees 2).build := by
    rw [hG₇₆def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₇₇₂ : (G₇₇.trees 2).build = (G₇₆.trees 2).build := by
    rw [hG₇₇def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₇₇₂ : (G₇₇.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4]} := by
    rw [hb₇₇₂, hb₇₆₂]
    exact hcr₇₅₂
  have htreeG₇₇ : ∀ t : Fin 3,
      (G₇₇.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₇₇def, ThreeIterState.stepLeaf_region_tree, hG₇₆def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₇₅ t
  have hq01₇₇₂ : (G₇₇.trees 2).build.quota [0, 1] = 8 := by
    rw [hb₇₇₂, hb₇₆₂]
    exact hq01₇₅₂
  have hns01₇₇₂ : (G₇₇.trees 2).build.nextSlot [0, 1] = 5 := by
    rw [hb₇₇₂, hb₇₆₂]
    exact hns01₇₅₂
  -- Step 3: tree 2 at `[0, 1, 5]` (bound 77, value 78).
  have hlab01_2 : (G₇₇.trees 2).region.labelAt [0, 1] = 1 := by
    have hat : (G₇₇.trees 2).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 2) := by
      rw [htreeG₇₇ 2]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₇₇.trees 2).build.quota [0, 1] := by
    rw [hq01₇₇₂]
    decide
  have hdes_2 : (G₇₇.trees 2).build.IsBfsDesignated [0, 1, 5] := by
    rw [hb₇₇₂, hb₇₆₂, hb₇₅₂]
    exact BuildState.isBfsDesignated_zero_one_five_of_twenty_five_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat01_2 : (G₇₇.trees 2).region.tree.atPath [0, 1, 5] =
      some (WTree.node 0 (some (3 * 25 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₇₇ 2]
    exact bfsTripleInitial_trees_atPath_zero_one_five_t2 hfund
  have hfresh_2 : G₇₇.bound < 3 * 25 + (2 : Fin 3).val + 1 := by
    rw [hb₇₇]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_one_five_t2
    hG₇₇ 2 hcr₇₇₂ hns01₇₇₂ hq_2 hdes_2 hat01_2 hfresh_2
  set G₇₈ := G₇₇.stepLeaf 2 [0, 1] (3 * 25 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 25 + (2 : Fin 3).val + 1)) []) hG₇₇ hfresh_2 with hG₇₈def
  have hG₇₈ : G₇₈.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₇₈ : G₇₈.bound = 78 := by
    have h := ThreeIterState.stepLeaf_bound G₇₇ 2 [0, 1] (3 * 25 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 25 + (2 : Fin 3).val + 1)) []) hG₇₇ hfresh_2
    rw [hb₇₇] at h
    exact h
  -- Post-round-26 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₇₈ : (G₇₈.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 6), (0, 0)] := by
    rw [hG₇₈def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₇₇def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₇₆
  have hunf₇₈ : ¬ G₇₈.Complete := by
    intro hcomp
    have hunf : (G₇₈.trees 0).play.Unfinished :=
      ⟨(1, 6), by rw [hentries₇₈]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₇₈ : ∀ t : Fin 3,
      (G₇₈.trees t).fund = fund ∧
      (G₇₈.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₇₈def, ThreeIterState.stepLeaf_fund, hG₇₇def,
        ThreeIterState.stepLeaf_fund, hG₇₆def, ThreeIterState.stepLeaf_fund]
      exact (hpost₇₅ t).1
    · rw [hG₇₈def, ThreeIterState.stepLeaf_region_tree, hG₇₇def,
        ThreeIterState.stepLeaf_region_tree, hG₇₆def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₇₅ t).2
  -- Post-round-25 build facts, tree 0 (round-25 leaf create at `[0, 1, 4]`).
  have hb₇₈₀ : (G₇₈.trees 0).build =
      (((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0 := by
    have h1 : (G₇₈.trees 0).build = (G₇₇.trees 0).build := by
      rw [hG₇₈def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₇₇.trees 0).build = (G₇₆.trees 0).build := by
      rw [hG₇₇def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₇₆.trees 0).build =
        (G₇₅.trees 0).build.create [0, 1] [0, 1, 4] 0 := by
      rw [hG₇₆def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₇₅₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₇₅₀]
  have hcr₇₈₀ : (G₇₈.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4]} := by
    rw [hb₇₈₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₇₈₀ : (G₇₈.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₇₈₀]
  have hqR₇₈₀ : (G₇₈.trees 0).build.quota [] = 0 := by
    rw [hb₇₈₀, ← hb₇₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₇₅.trees 0).build) (p := [0, 1]) (q := [0, 1, 4]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₇₅₀
  have hns0₇₈₀ : (G₇₈.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₇₈₀]
  have hq0₇₈₀ : (G₇₈.trees 0).build.quota [0] = 0 := by
    rw [hb₇₈₀, ← hb₇₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₇₅.trees 0).build) (p := [0, 1]) (q := [0, 1, 4]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₇₅₀
  have hns1₇₈₀ : (G₇₈.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₈₀]
  have hq1₇₈₀ : (G₇₈.trees 0).build.quota [1] = 0 := by
    rw [hb₇₈₀, ← hb₇₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₇₅.trees 0).build) (p := [0, 1]) (q := [0, 1, 4]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₇₅₀
  have hns00₇₈₀ : (G₇₈.trees 0).build.nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 0).build [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₈₀]
  have hq00₇₈₀ : (G₇₈.trees 0).build.quota [0, 0] = 0 := by
    rw [hb₇₈₀, ← hb₇₅₀]
    have h2 := BuildState.create_quota_other
      (B := (G₇₅.trees 0).build) (p := [0, 1]) (q := [0, 1, 4]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₇₅₀
  have hns01₇₈₀ : (G₇₈.trees 0).build.nextSlot [0, 1] = 5 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 0).build [0, 1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₈₀]
  have hq01₇₈₀ : (G₇₈.trees 0).build.quota [0, 1] = 6 := by
    rw [hb₇₈₀, ← hb₇₅₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₇₅.trees 0).build) (p := [0, 1]) (q := [0, 1, 4]) (qq := 0)
      (by decide)
    rw [h1, hq01₇₅₀]
  -- Post-round-25 build facts, tree 1 (round-25 leaf create at `[0, 1, 6]`).
  have hb₇₈₁ : (G₇₈.trees 1).build =
      (((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0 := by
    have h1 : (G₇₈.trees 1).build = (G₇₇.trees 1).build := by
      rw [hG₇₈def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₇₆.trees 1).build = (G₇₅.trees 1).build := by
      rw [hG₇₆def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₇₇.trees 1).build =
        (G₇₆.trees 1).build.create [0, 1] [0, 1, 6] 0 := by
      rw [hG₇₇def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₇₆₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₇₅₁]
  have hcr₇₈₁ : (G₇₈.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6]} := by
    rw [hb₇₈₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₇₈₁ : (G₇₈.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₇₈₁]
  have hqR₇₈₁ : (G₇₈.trees 1).build.quota [] = 0 := by
    rw [hb₇₈₁, ← hb₇₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₇₅.trees 1).build) (p := [0, 1]) (q := [0, 1, 6]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₇₅₁
  have hns0₇₈₁ : (G₇₈.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₇₈₁]
  have hq0₇₈₁ : (G₇₈.trees 1).build.quota [0] = 0 := by
    rw [hb₇₈₁, ← hb₇₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₇₅.trees 1).build) (p := [0, 1]) (q := [0, 1, 6]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₇₅₁
  have hns1₇₈₁ : (G₇₈.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₈₁]
  have hq1₇₈₁ : (G₇₈.trees 1).build.quota [1] = 0 := by
    rw [hb₇₈₁, ← hb₇₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₇₅.trees 1).build) (p := [0, 1]) (q := [0, 1, 6]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₇₅₁
  have hns00₇₈₁ : (G₇₈.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₈₁]
  have hq00₇₈₁ : (G₇₈.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₇₈₁, ← hb₇₅₁]
    have h2 := BuildState.create_quota_other
      (B := (G₇₅.trees 1).build) (p := [0, 1]) (q := [0, 1, 6]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₇₅₁
  have hns01₇₈₁ : (G₇₈.trees 1).build.nextSlot [0, 1] = 7 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 1).build [0, 1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₈₁]
  have hq01₇₈₁ : (G₇₈.trees 1).build.quota [0, 1] = 5 := by
    rw [hb₇₈₁, ← hb₇₅₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₇₅.trees 1).build) (p := [0, 1]) (q := [0, 1, 6]) (qq := 0)
      (by decide)
    rw [h1, hq01₇₅₁]
  -- Post-round-25 build facts, tree 2 (round-25 leaf create at `[0, 1, 5]`).
  have hb₇₈₂ : (G₇₈.trees 2).build =
      (((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0 := by
    have h2 : (G₇₇.trees 2).build = (G₇₆.trees 2).build := by
      rw [hG₇₇def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₇₆.trees 2).build = (G₇₅.trees 2).build := by
      rw [hG₇₆def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₇₈.trees 2).build =
        (G₇₇.trees 2).build.create [0, 1] [0, 1, 5] 0 := by
      rw [hG₇₈def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₇₇₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₇₅₂]
  have hcr₇₈₂ : (G₇₈.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5]} := by
    rw [hb₇₈₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₇₈₂ : (G₇₈.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₇₈₂]
  have hqR₇₈₂ : (G₇₈.trees 2).build.quota [] = 0 := by
    rw [hb₇₈₂, ← hb₇₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₇₅.trees 2).build) (p := [0, 1]) (q := [0, 1, 5]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₇₅₂
  have hns0₇₈₂ : (G₇₈.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₇₈₂]
  have hq0₇₈₂ : (G₇₈.trees 2).build.quota [0] = 0 := by
    rw [hb₇₈₂, ← hb₇₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₇₅.trees 2).build) (p := [0, 1]) (q := [0, 1, 5]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₇₅₂
  have hns1₇₈₂ : (G₇₈.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₈₂]
  have hq1₇₈₂ : (G₇₈.trees 2).build.quota [1] = 0 := by
    rw [hb₇₈₂, ← hb₇₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₇₅.trees 2).build) (p := [0, 1]) (q := [0, 1, 5]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₇₅₂
  have hns00₇₈₂ : (G₇₈.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₈₂]
  have hq00₇₈₂ : (G₇₈.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₇₈₂, ← hb₇₅₂]
    have h2 := BuildState.create_quota_other
      (B := (G₇₅.trees 2).build) (p := [0, 1]) (q := [0, 1, 5]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₇₅₂
  have hns01₇₈₂ : (G₇₈.trees 2).build.nextSlot [0, 1] = 6 := by
    show Nat.find (exists_missing_slot (G₇₈.trees 2).build [0, 1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₈₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₈₂]
  have hq01₇₈₂ : (G₇₈.trees 2).build.quota [0, 1] = 7 := by
    rw [hb₇₈₂, ← hb₇₅₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₇₅.trees 2).build) (p := [0, 1]) (q := [0, 1, 5]) (qq := 0)
      (by decide)
    rw [h1, hq01₇₅₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅,
    ⟨0, 1, 2, G₇₆, G₇₇, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₇₈, hentries₇₈, hunf₇₈,
    hb₇₈₀, hcr₇₈₀, hnsR₇₈₀, hqR₇₈₀, hns0₇₈₀, hq0₇₈₀, hns1₇₈₀, hq1₇₈₀, hns00₇₈₀, hq00₇₈₀, hns01₇₈₀, hq01₇₈₀,
    hb₇₈₁, hcr₇₈₁, hnsR₇₈₁, hqR₇₈₁, hns0₇₈₁, hq0₇₈₁, hns1₇₈₁, hq1₇₈₁, hns00₇₈₁, hq00₇₈₁, hns01₇₈₁, hq01₇₈₁,
    hb₇₈₂, hcr₇₈₂, hnsR₇₈₂, hqR₇₈₂, hns0₇₈₂, hq0₇₈₂, hns1₇₈₂, hq1₇₈₂, hns00₇₈₂, hq00₇₈₂, hns01₇₈₂, hq01₇₈₂,
    hpost₇₈⟩

end E3TwentySixthRound

section E3TwentySeventhRound

/-- The leaf step at `[0, 1, 5]` on tree `0` after round 26: the sixteenth leaf step of the E3 family (round 27, `r = 26`), value `3 * 26 + 0 + 1 = 79`, parent `[0, 1]` created with positive quota and BFS-designated next slot `5`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_five_t0
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 5)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 5])
    (hat : (G.trees t).region.tree.atPath [0, 1, 5] =
      some (WTree.node 0 (some (3 * 26 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 26 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 26 + t.val + 1)
        (WTree.node 0 (some (3 * 26 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 26 + t.val + 1,
    WTree.node 0 (some (3 * 26 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 26 + t.val + 1,
      WTree.node 0 (some (3 * 26 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 7]` on tree `1` after round 26: the sixteenth leaf step of the E3 family (round 27, `r = 26`), value `3 * 26 + 1 + 1 = 80`, parent `[0, 1]` created with positive quota and BFS-designated next slot `7`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_seven_t1
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 7)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 7])
    (hat : (G.trees t).region.tree.atPath [0, 1, 7] =
      some (WTree.node 0 (some (3 * 26 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 26 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 26 + t.val + 1)
        (WTree.node 0 (some (3 * 26 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 26 + t.val + 1,
    WTree.node 0 (some (3 * 26 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 26 + t.val + 1,
      WTree.node 0 (some (3 * 26 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

/-- The leaf step at `[0, 1, 6]` on tree `2` after round 26: the sixteenth leaf step of the E3 family (round 27, `r = 26`), value `3 * 26 + 2 + 1 = 81`, parent `[0, 1]` created with positive quota and BFS-designated next slot `6`. -/
theorem bfsStepLeafAt_of_e3Tree_zero_one_six_t2
    {G : ThreeIterState} (hG : G.ThreeInv) (t : Fin 3)
    (hcreated : (G.trees t).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5]})
    (hns : (G.trees t).build.nextSlot [0, 1] = 6)
    (hquota : 0 < (G.trees t).build.quota [0, 1])
    (hdes : (G.trees t).build.IsBfsDesignated [0, 1, 6])
    (hat : (G.trees t).region.tree.atPath [0, 1, 6] =
      some (WTree.node 0 (some (3 * 26 + t.val + 1)) []))
    (hfresh : G.bound < 3 * 26 + t.val + 1) :
    ThreeIterState.BfsStepLeafAt G
      (G.stepLeaf t [0, 1] (3 * 26 + t.val + 1)
        (WTree.node 0 (some (3 * 26 + t.val + 1)) []) hG hfresh) t := by
  exact ⟨[0, 1], 3 * 26 + t.val + 1,
    WTree.node 0 (some (3 * 26 + t.val + 1)) [], hG, hfresh,
    ⟨[0, 1], 3 * 26 + t.val + 1,
      WTree.node 0 (some (3 * 26 + t.val + 1)) [],
      by rw [hcreated]; simp, hquota, by rw [hns]; exact hdes,
      by rw [hns]; exact hat, rfl, rfl⟩,
    rfl⟩

set_option maxHeartbeats 1600000 in
/-- Round 27: the sixteenth leaf round (`r = 26`). After the fifteenth leaf round (`bfsLeafRound_twenty_six`), tree `0`
steps at `[0, 1, 5]` (its `[0, 1]` quota is down to 5), tree `1` at `[0, 1, 7]`, and tree `2` at `[0, 1, 6]`, in order `0, 1, 2` (values `79, 80, 81`; bounds
`78 < 79`, `79 < 80`, `80 < 81`), ending at bound `81`. The conclusion
carries the per-tree build equations (twenty-seven creates), the updated
nextSlot/quota at `[0, 0]` and `[0, 1]`, and the fund + region-tree
preservation block for the next round. -/
theorem bfsLeafRound_twenty_seven
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T : SigmaGenTable} (hTtab : T.tab = e3TripleTab)
    (hσ : T.σ.BoundRespecting) :
    ∃ (T₁ T₂ : SigmaGenTable) (G₃ G₆ G₉ G₁₂ G₁₅ G₁₈ G₂₁ G₂₄ G₂₇ G₃₀ G₃₃ G₃₆ G₃₉ G₄₂ G₄₅ G₄₈ G₅₁ G₅₄ G₅₇ G₆₀ G₆₃ G₆₆ G₆₉ G₇₂ G₇₅ G₇₈ G₈₁ : ThreeIterState),
      ThreeIterState.BalancedRound T T₁ (bfsTripleInitial fund hfund) G₃ ∧
      ThreeIterState.BfsBalancedRound T₁ T₂ G₃ G₆ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₆ G₉ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₉ G₁₂ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₂ G₁₅ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₅ G₁₈ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₁₈ G₂₁ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₁ G₂₄ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₄ G₂₇ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₂₇ G₃₀ ∧
      ThreeIterState.BfsBalancedRound T₁ T₁ G₃₀ G₃₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₃.plays k), T₁.tab⟩ G₃₃ G₃₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₆.plays k), T₁.tab⟩ G₃₆ G₃₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₃₉.plays k), T₁.tab⟩ G₃₉ G₄₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₂.plays k), T₁.tab⟩ G₄₂ G₄₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₅.plays k), T₁.tab⟩ G₄₅ G₄₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₄₈.plays k), T₁.tab⟩ G₄₈ G₅₁ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₁.plays k), T₁.tab⟩ G₅₁ G₅₄ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₄.plays k), T₁.tab⟩ G₅₄ G₅₇ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₅₇.plays k), T₁.tab⟩ G₅₇ G₆₀ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₀.plays k), T₁.tab⟩ G₆₀ G₆₃ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₃.plays k), T₁.tab⟩ G₆₃ G₆₆ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₆.plays k), T₁.tab⟩ G₆₆ G₆₉ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₆₉.plays k), T₁.tab⟩ G₆₉ G₇₂ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₂.plays k), T₁.tab⟩ G₇₂ G₇₅ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₅.plays k), T₁.tab⟩ G₇₅ G₇₈ ∧
      ThreeIterState.BfsLeafRound T₁ ⟨T₁.σ.refineSilentLeaf (fun k => G₇₈.plays k), T₁.tab⟩ G₇₈ G₈₁ ∧
      G₈₁.bound = 81 ∧
      (G₈₁.trees 0).play.entries = [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 5), (0, 0)] ∧
      ¬ G₈₁.Complete ∧
      (G₈₁.trees 0).build =
        ((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0 ∧
      (G₈₁.trees 0).build.created = {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5]} ∧
      (G₈₁.trees 0).build.nextSlot [] = 2 ∧
      (G₈₁.trees 0).build.quota [] = 0 ∧
      (G₈₁.trees 0).build.nextSlot [0] = 2 ∧
      (G₈₁.trees 0).build.quota [0] = 0 ∧
      (G₈₁.trees 0).build.nextSlot [1] = 7 ∧
      (G₈₁.trees 0).build.quota [1] = 0 ∧
      (G₈₁.trees 0).build.nextSlot [0, 0] = 10 ∧
      (G₈₁.trees 0).build.quota [0, 0] = 0 ∧
      (G₈₁.trees 0).build.nextSlot [0, 1] = 6 ∧
      (G₈₁.trees 0).build.quota [0, 1] = 5 ∧
      (G₈₁.trees 1).build =
        ((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0 ∧
      (G₈₁.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7]} ∧
      (G₈₁.trees 1).build.nextSlot [] = 2 ∧
      (G₈₁.trees 1).build.quota [] = 0 ∧
      (G₈₁.trees 1).build.nextSlot [0] = 3 ∧
      (G₈₁.trees 1).build.quota [0] = 0 ∧
      (G₈₁.trees 1).build.nextSlot [1] = 6 ∧
      (G₈₁.trees 1).build.quota [1] = 0 ∧
      (G₈₁.trees 1).build.nextSlot [0, 0] = 8 ∧
      (G₈₁.trees 1).build.quota [0, 0] = 0 ∧
      (G₈₁.trees 1).build.nextSlot [0, 1] = 8 ∧
      (G₈₁.trees 1).build.quota [0, 1] = 4 ∧
      (G₈₁.trees 2).build =
        ((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0 ∧
      (G₈₁.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6]} ∧
      (G₈₁.trees 2).build.nextSlot [] = 2 ∧
      (G₈₁.trees 2).build.quota [] = 0 ∧
      (G₈₁.trees 2).build.nextSlot [0] = 4 ∧
      (G₈₁.trees 2).build.quota [0] = 0 ∧
      (G₈₁.trees 2).build.nextSlot [1] = 5 ∧
      (G₈₁.trees 2).build.quota [1] = 0 ∧
      (G₈₁.trees 2).build.nextSlot [0, 0] = 9 ∧
      (G₈₁.trees 2).build.quota [0, 0] = 0 ∧
      (G₈₁.trees 2).build.nextSlot [0, 1] = 7 ∧
      (G₈₁.trees 2).build.quota [0, 1] = 6 ∧
      ∀ (t : Fin 3),
        (G₈₁.trees t).fund = fund ∧
        (G₈₁.trees t).region.tree =
          ((bfsTripleInitial fund hfund).trees t).region.tree := by
  -- Round 26 gives the focus phase plus the first fifteen leaf rounds; the sixteenth leaf round is built on top.
  obtain ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈,
      hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆,
      hb₇₈, hent₇₈, _, hb₇₈₀, hcr₇₈₀, hnsR₇₈₀, hqR₇₈₀, hns0₇₈₀, hq0₇₈₀, hns1₇₈₀, hq1₇₈₀, hns00₇₈₀, hq00₇₈₀, hns01₇₈₀, hq01₇₈₀,
      hb₇₈₁, hcr₇₈₁, hnsR₇₈₁, hqR₇₈₁, hns0₇₈₁, hq0₇₈₁, hns1₇₈₁, hq1₇₈₁, hns00₇₈₁, hq00₇₈₁, hns01₇₈₁, hq01₇₈₁,
      hb₇₈₂, hcr₇₈₂, hnsR₇₈₂, hqR₇₈₂, hns0₇₈₂, hq0₇₈₂, hns1₇₈₂, hq1₇₈₂, hns00₇₈₂, hq00₇₈₂, hns01₇₈₂, hq01₇₈₂,
      hpost₇₈⟩ :=
    bfsLeafRound_twenty_six hfund hTtab hσ
  have hG₇₈ : G₇₈.ThreeInv := ThreeIterState.bfsLeafRound_threeInv hround₂₆
  have htreeG₇₈ : ∀ t : Fin 3,
      (G₇₈.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    exact (hpost₇₈ t).2
  -- Step 1: tree 0 at `[0, 1, 5]` (bound 78, value 79).
  have hlab01_0 : (G₇₈.trees 0).region.labelAt [0, 1] = 1 := by
    have hat : (G₇₈.trees 0).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 0) := by
      rw [htreeG₇₈ 0]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 0
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_0 : 0 < (G₇₈.trees 0).build.quota [0, 1] := by
    rw [hq01₇₈₀]
    decide
  have hdes_0 : (G₇₈.trees 0).build.IsBfsDesignated [0, 1, 5] := by
    rw [hb₇₈₀]
    exact BuildState.isBfsDesignated_zero_one_five_of_twenty_six_creates_t0
      ((0 : Fin 3).val + 2)
      (7 - (0 : Fin 3).val)
      (e3TripleNodeZeroZero 0).children.length
      (e3TripleNodeZeroOne 0).children.length
      (e3TripleNodeOneZero 0).children.length
      (e3TripleNodeOneOne 0).children.length
      (e3TripleNodeOneTwo 0).children.length
      (e3TripleNodeOneThree 0).children.length
      (e3TripleNodeOneFour 0).children.length
      (e3TripleNodeOneFive 0 (by decide)).children.length
      (e3TripleNodeOneSix 0 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 0)
      (bfsTripleInitial_trees_nextSlot hfund 0)
      (bfsTripleInitial_trees_quota hfund 0)
  have hat01_0 : (G₇₈.trees 0).region.tree.atPath [0, 1, 5] =
      some (WTree.node 0 (some (3 * 26 + (0 : Fin 3).val + 1)) []) := by
    rw [htreeG₇₈ 0]
    exact bfsTripleInitial_trees_atPath_zero_one_five_t0 hfund
  have hfresh_0 : G₇₈.bound < 3 * 26 + (0 : Fin 3).val + 1 := by
    rw [hb₇₈]
    decide
  have hleaf₀ := bfsStepLeafAt_of_e3Tree_zero_one_five_t0
    hG₇₈ 0 hcr₇₈₀ hns01₇₈₀ hq_0 hdes_0 hat01_0 hfresh_0
  set G₇₉ := G₇₈.stepLeaf 0 [0, 1] (3 * 26 + (0 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 26 + (0 : Fin 3).val + 1)) []) hG₇₈ hfresh_0 with hG₇₉def
  have hG₇₉ : G₇₉.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₀
  have hb₇₉ : G₇₉.bound = 79 := by
    have h := ThreeIterState.stepLeaf_bound G₇₈ 0 [0, 1] (3 * 26 + (0 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 26 + (0 : Fin 3).val + 1)) []) hG₇₈ hfresh_0
    rw [hb₇₈] at h
    exact h
  have hent₇₉ : (G₇₉.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 5), (0, 0)] := by
    rw [hG₇₉def]
    rw [ThreeIterState.stepLeaf_play_entries_of_eq]
    show ledgerStep (G₇₈.trees 0).play.entries
        ((G₇₈.trees 0).region.labelAt [0, 1])
        ((G₇₈.trees 0).build.quota [0, 1] - 1) 0 0 =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 5), (0, 0)]
    rw [hent₇₈, hlab01_0, hq01₇₈₀]
    simp [ledgerStep]
  -- Tree 1 is untouched by step 1, so its build facts carry over.
  have hb₇₉₁ : (G₇₉.trees 1).build = (G₇₈.trees 1).build := by
    rw [hG₇₉def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)
  have hcr₇₉₁ : (G₇₉.trees 1).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6]} := by
    rw [hb₇₉₁]
    exact hcr₇₈₁
  have htreeG₇₉ : ∀ t : Fin 3,
      (G₇₉.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₇₉def, ThreeIterState.stepLeaf_region_tree]
    exact htreeG₇₈ t
  -- Tree 1 steps at `[0, 1, 7]`: quota/nextSlot at `[0, 1]` at G79.
  have hq01₇₉₁ : (G₇₉.trees 1).build.quota [0, 1] = 5 := by
    rw [hb₇₉₁]
    exact hq01₇₈₁
  have hns01₇₉₁ : (G₇₉.trees 1).build.nextSlot [0, 1] = 7 := by
    show Nat.find (exists_missing_slot (G₇₉.trees 1).build [0, 1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₇₉₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₇₉₁]
  -- Step 2: tree 1 at `[0, 1, 7]` (bound 79, value 80).
  have hlab01_1 : (G₇₉.trees 1).region.labelAt [0, 1] = 1 := by
    have hat : (G₇₉.trees 1).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 1) := by
      rw [htreeG₇₉ 1]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 1
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_1 : 0 < (G₇₉.trees 1).build.quota [0, 1] := by
    rw [hq01₇₉₁]
    decide
  have hdes_1 : (G₇₉.trees 1).build.IsBfsDesignated [0, 1, 7] := by
    rw [hb₇₉₁, hb₇₈₁]
    exact BuildState.isBfsDesignated_zero_one_seven_of_twenty_six_creates_t1
      ((1 : Fin 3).val + 2)
      (7 - (1 : Fin 3).val)
      (e3TripleNodeZeroZero 1).children.length
      (e3TripleNodeZeroOne 1).children.length
      (e3TripleNodeZeroTwo 1 (by decide)).children.length
      (e3TripleNodeOneZero 1).children.length
      (e3TripleNodeOneOne 1).children.length
      (e3TripleNodeOneTwo 1).children.length
      (e3TripleNodeOneThree 1).children.length
      (e3TripleNodeOneFour 1).children.length
      (e3TripleNodeOneFive 1 (by decide)).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 1)
      (bfsTripleInitial_trees_nextSlot hfund 1)
      (bfsTripleInitial_trees_quota hfund 1)
  have hat01_1 : (G₇₉.trees 1).region.tree.atPath [0, 1, 7] =
      some (WTree.node 0 (some (3 * 26 + (1 : Fin 3).val + 1)) []) := by
    rw [htreeG₇₉ 1]
    exact bfsTripleInitial_trees_atPath_zero_one_seven hfund
  have hfresh_1 : G₇₉.bound < 3 * 26 + (1 : Fin 3).val + 1 := by
    rw [hb₇₉]
    decide
  have hleaf₁ := bfsStepLeafAt_of_e3Tree_zero_one_seven_t1
    hG₇₉ 1 hcr₇₉₁ hns01₇₉₁ hq_1 hdes_1 hat01_1 hfresh_1
  set G₈₀ := G₇₉.stepLeaf 1 [0, 1] (3 * 26 + (1 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 26 + (1 : Fin 3).val + 1)) []) hG₇₉ hfresh_1 with hG₈₀def
  have hG₈₀ : G₈₀.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₁
  have hb₈₀ : G₈₀.bound = 80 := by
    have h := ThreeIterState.stepLeaf_bound G₇₉ 1 [0, 1] (3 * 26 + (1 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 26 + (1 : Fin 3).val + 1)) []) hG₇₉ hfresh_1
    rw [hb₇₉] at h
    exact h
  -- Tree 2 is untouched by steps 1 and 2, so its build facts carry over.
  have hb₇₉₂ : (G₇₉.trees 2).build = (G₇₈.trees 2).build := by
    rw [hG₇₉def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)
  have hb₈₀₂ : (G₈₀.trees 2).build = (G₇₉.trees 2).build := by
    rw [hG₈₀def]
    exact ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)
  have hcr₈₀₂ : (G₈₀.trees 2).build.created = {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5]} := by
    rw [hb₈₀₂, hb₇₉₂]
    exact hcr₇₈₂
  have htreeG₈₀ : ∀ t : Fin 3,
      (G₈₀.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    rw [hG₈₀def, ThreeIterState.stepLeaf_region_tree, hG₇₉def,
      ThreeIterState.stepLeaf_region_tree]
    exact htreeG₇₈ t
  have hq01₈₀₂ : (G₈₀.trees 2).build.quota [0, 1] = 7 := by
    rw [hb₈₀₂, hb₇₉₂]
    exact hq01₇₈₂
  have hns01₈₀₂ : (G₈₀.trees 2).build.nextSlot [0, 1] = 6 := by
    rw [hb₈₀₂, hb₇₉₂]
    exact hns01₇₈₂
  -- Step 3: tree 2 at `[0, 1, 6]` (bound 80, value 81).
  have hlab01_2 : (G₈₀.trees 2).region.labelAt [0, 1] = 1 := by
    have hat : (G₈₀.trees 2).region.tree.atPath [0, 1] = some (e3TripleNodeZeroOne 2) := by
      rw [htreeG₈₀ 2]
      exact bfsTripleInitial_trees_atPath_zero_one hfund 2
    rw [Region.labelAt_of_atPath hat]
    exact label_levelOne _
  have hq_2 : 0 < (G₈₀.trees 2).build.quota [0, 1] := by
    rw [hq01₈₀₂]
    decide
  have hdes_2 : (G₈₀.trees 2).build.IsBfsDesignated [0, 1, 6] := by
    rw [hb₈₀₂, hb₇₉₂, hb₇₈₂]
    exact BuildState.isBfsDesignated_zero_one_six_of_twenty_six_creates_t2
      ((2 : Fin 3).val + 2)
      (7 - (2 : Fin 3).val)
      (e3TripleNodeZeroZero 2).children.length
      (e3TripleNodeZeroOne 2).children.length
      (e3TripleNodeZeroTwo 2 (by decide)).children.length
      (e3TripleNodeZeroThree 2 (by decide)).children.length
      (e3TripleNodeOneZero 2).children.length
      (e3TripleNodeOneOne 2).children.length
      (e3TripleNodeOneTwo 2).children.length
      (e3TripleNodeOneThree 2).children.length
      (e3TripleNodeOneFour 2).children.length
      (by decide) (by decide) (by decide) (by decide)
      (bfsTripleInitial_trees_created hfund 2)
      (bfsTripleInitial_trees_nextSlot hfund 2)
      (bfsTripleInitial_trees_quota hfund 2)
  have hat01_2 : (G₈₀.trees 2).region.tree.atPath [0, 1, 6] =
      some (WTree.node 0 (some (3 * 26 + (2 : Fin 3).val + 1)) []) := by
    rw [htreeG₈₀ 2]
    exact bfsTripleInitial_trees_atPath_zero_one_six_t2 hfund
  have hfresh_2 : G₈₀.bound < 3 * 26 + (2 : Fin 3).val + 1 := by
    rw [hb₈₀]
    decide
  have hleaf₂ := bfsStepLeafAt_of_e3Tree_zero_one_six_t2
    hG₈₀ 2 hcr₈₀₂ hns01₈₀₂ hq_2 hdes_2 hat01_2 hfresh_2
  set G₈₁ := G₈₀.stepLeaf 2 [0, 1] (3 * 26 + (2 : Fin 3).val + 1)
    (WTree.node 0 (some (3 * 26 + (2 : Fin 3).val + 1)) []) hG₈₀ hfresh_2 with hG₈₁def
  have hG₈₁ : G₈₁.ThreeInv := ThreeIterState.bfsStepLeafAt_threeInv hleaf₂
  have hb₈₁ : G₈₁.bound = 81 := by
    have h := ThreeIterState.stepLeaf_bound G₈₀ 2 [0, 1] (3 * 26 + (2 : Fin 3).val + 1)
      (WTree.node 0 (some (3 * 26 + (2 : Fin 3).val + 1)) []) hG₈₀ hfresh_2
    rw [hb₈₀] at h
    exact h
  -- Post-round-27 facts: entries (tree 0 untouched by steps 2 and 3),
  -- non-completion, and the fund + region-tree block.
  have hentries₈₁ : (G₈₁.trees 0).play.entries =
      [(1, 15), (1, 19), (1, 20), (1, 24), (1, 28), (1, 29), (1, 33), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 5), (0, 0)] := by
    rw [hG₈₁def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 2),
      hG₈₀def, ThreeIterState.stepLeaf_play_entries_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    exact hent₇₉
  have hunf₈₁ : ¬ G₈₁.Complete := by
    intro hcomp
    have hunf : (G₈₁.trees 0).play.Unfinished :=
      ⟨(1, 5), by rw [hentries₈₁]; simp, by decide⟩
    exact (PlayState.complete_iff_not_unfinished _).mp (hcomp 0) hunf
  have hpost₈₁ : ∀ t : Fin 3,
      (G₈₁.trees t).fund = fund ∧
      (G₈₁.trees t).region.tree =
        ((bfsTripleInitial fund hfund).trees t).region.tree := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hG₈₁def, ThreeIterState.stepLeaf_fund, hG₈₀def,
        ThreeIterState.stepLeaf_fund, hG₇₉def, ThreeIterState.stepLeaf_fund]
      exact (hpost₇₈ t).1
    · rw [hG₈₁def, ThreeIterState.stepLeaf_region_tree, hG₈₀def,
        ThreeIterState.stepLeaf_region_tree, hG₇₉def,
        ThreeIterState.stepLeaf_region_tree]
      exact (hpost₇₈ t).2
  -- Post-round-26 build facts, tree 0 (round-26 leaf create at `[0, 1, 5]`).
  have hb₈₁₀ : (G₈₁.trees 0).build =
      ((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 0).build.create [] [0] ((0 : Fin 3).val + 2)).create [] [1] (7 - (0 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 0).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 0).children.length).create [1] [1, 0] (e3TripleNodeOneZero 0).children.length).create [1] [1, 1] (e3TripleNodeOneOne 0).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 0).children.length).create [1] [1, 3] (e3TripleNodeOneThree 0).children.length).create [1] [1, 4] (e3TripleNodeOneFour 0).children.length).create [1] [1, 5] (e3TripleNodeOneFive 0 (by decide)).children.length).create [1] [1, 6] (e3TripleNodeOneSix 0 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 0] [0, 0, 9] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0 := by
    have h1 : (G₈₁.trees 0).build = (G₈₀.trees 0).build := by
      rw [hG₈₁def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    have h2 : (G₈₀.trees 0).build = (G₇₉.trees 0).build := by
      rw [hG₈₀def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    have h3 : (G₇₉.trees 0).build =
        (G₇₈.trees 0).build.create [0, 1] [0, 1, 5] 0 := by
      rw [hG₇₉def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₇₈₀, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₇₈₀]
  have hcr₈₁₀ : (G₈₁.trees 0).build.created =
      {[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5]} := by
    rw [hb₈₁₀]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₈₁₀ : (G₈₁.trees 0).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 0).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₈₁₀]
  have hqR₈₁₀ : (G₈₁.trees 0).build.quota [] = 0 := by
    rw [hb₈₁₀, ← hb₇₈₀]
    have h2 := BuildState.create_quota_other
      (B := (G₇₈.trees 0).build) (p := [0, 1]) (q := [0, 1, 5]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₇₈₀
  have hns0₈₁₀ : (G₈₁.trees 0).build.nextSlot [0] = 2 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 0).build [0]) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₈₁₀]
  have hq0₈₁₀ : (G₈₁.trees 0).build.quota [0] = 0 := by
    rw [hb₈₁₀, ← hb₇₈₀]
    have h2 := BuildState.create_quota_other
      (B := (G₇₈.trees 0).build) (p := [0, 1]) (q := [0, 1, 5]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₇₈₀
  have hns1₈₁₀ : (G₈₁.trees 0).build.nextSlot [1] = 7 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 0).build [1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₁₀]
  have hq1₈₁₀ : (G₈₁.trees 0).build.quota [1] = 0 := by
    rw [hb₈₁₀, ← hb₇₈₀]
    have h2 := BuildState.create_quota_other
      (B := (G₇₈.trees 0).build) (p := [0, 1]) (q := [0, 1, 5]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₇₈₀
  have hns00₈₁₀ : (G₈₁.trees 0).build.nextSlot [0, 0] = 10 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 0).build [0, 0]) = 10
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₁₀]
  have hq00₈₁₀ : (G₈₁.trees 0).build.quota [0, 0] = 0 := by
    rw [hb₈₁₀, ← hb₇₈₀]
    have h2 := BuildState.create_quota_other
      (B := (G₇₈.trees 0).build) (p := [0, 1]) (q := [0, 1, 5]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₇₈₀
  have hns01₈₁₀ : (G₈₁.trees 0).build.nextSlot [0, 1] = 6 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 0).build [0, 1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₀]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₁₀]
  have hq01₈₁₀ : (G₈₁.trees 0).build.quota [0, 1] = 5 := by
    rw [hb₈₁₀, ← hb₇₈₀]
    have h1 := BuildState.create_quota_parent
      (B := (G₇₈.trees 0).build) (p := [0, 1]) (q := [0, 1, 5]) (qq := 0)
      (by decide)
    rw [h1, hq01₇₈₀]
  -- Post-round-26 build facts, tree 1 (round-26 leaf create at `[0, 1, 7]`).
  have hb₈₁₁ : (G₈₁.trees 1).build =
      ((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 1).build.create [] [0] ((1 : Fin 3).val + 2)).create [] [1] (7 - (1 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 1).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 1).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 1 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 1).children.length).create [1] [1, 1] (e3TripleNodeOneOne 1).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 1).children.length).create [1] [1, 3] (e3TripleNodeOneThree 1).children.length).create [1] [1, 4] (e3TripleNodeOneFour 1).children.length).create [1] [1, 5] (e3TripleNodeOneFive 1 (by decide)).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0).create [0, 1] [0, 1, 7] 0 := by
    have h1 : (G₈₁.trees 1).build = (G₈₀.trees 1).build := by
      rw [hG₈₁def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have h3 : (G₇₉.trees 1).build = (G₇₈.trees 1).build := by
      rw [hG₇₉def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    have h2 : (G₈₀.trees 1).build =
        (G₇₉.trees 1).build.create [0, 1] [0, 1, 7] 0 := by
      rw [hG₈₀def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₇₉₁, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₇₈₁]
  have hcr₈₁₁ : (G₈₁.trees 1).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7]} := by
    rw [hb₈₁₁]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 1, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₈₁₁ : (G₈₁.trees 1).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 1).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₈₁₁]
  have hqR₈₁₁ : (G₈₁.trees 1).build.quota [] = 0 := by
    rw [hb₈₁₁, ← hb₇₈₁]
    have h2 := BuildState.create_quota_other
      (B := (G₇₈.trees 1).build) (p := [0, 1]) (q := [0, 1, 7]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₇₈₁
  have hns0₈₁₁ : (G₈₁.trees 1).build.nextSlot [0] = 3 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 1).build [0]) = 3
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl | rfl <;> simp [hcr₈₁₁]
  have hq0₈₁₁ : (G₈₁.trees 1).build.quota [0] = 0 := by
    rw [hb₈₁₁, ← hb₇₈₁]
    have h2 := BuildState.create_quota_other
      (B := (G₇₈.trees 1).build) (p := [0, 1]) (q := [0, 1, 7]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₇₈₁
  have hns1₈₁₁ : (G₈₁.trees 1).build.nextSlot [1] = 6 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 1).build [1]) = 6
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₁₁]
  have hq1₈₁₁ : (G₈₁.trees 1).build.quota [1] = 0 := by
    rw [hb₈₁₁, ← hb₇₈₁]
    have h2 := BuildState.create_quota_other
      (B := (G₇₈.trees 1).build) (p := [0, 1]) (q := [0, 1, 7]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₇₈₁
  have hns00₈₁₁ : (G₈₁.trees 1).build.nextSlot [0, 0] = 8 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 1).build [0, 0]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₁₁]
  have hq00₈₁₁ : (G₈₁.trees 1).build.quota [0, 0] = 0 := by
    rw [hb₈₁₁, ← hb₇₈₁]
    have h2 := BuildState.create_quota_other
      (B := (G₇₈.trees 1).build) (p := [0, 1]) (q := [0, 1, 7]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₇₈₁
  have hns01₈₁₁ : (G₈₁.trees 1).build.nextSlot [0, 1] = 8 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 1).build [0, 1]) = 8
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₁]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₁₁]
  have hq01₈₁₁ : (G₈₁.trees 1).build.quota [0, 1] = 4 := by
    rw [hb₈₁₁, ← hb₇₈₁]
    have h1 := BuildState.create_quota_parent
      (B := (G₇₈.trees 1).build) (p := [0, 1]) (q := [0, 1, 7]) (qq := 0)
      (by decide)
    rw [h1, hq01₇₈₁]
  -- Post-round-26 build facts, tree 2 (round-26 leaf create at `[0, 1, 6]`).
  have hb₈₁₂ : (G₈₁.trees 2).build =
      ((((((((((((((((((((((((((((bfsTripleInitial fund hfund).trees 2).build.create [] [0] ((2 : Fin 3).val + 2)).create [] [1] (7 - (2 : Fin 3).val)).create [0] [0, 0] (e3TripleNodeZeroZero 2).children.length).create [0] [0, 1] (e3TripleNodeZeroOne 2).children.length).create [0] [0, 2] (e3TripleNodeZeroTwo 2 (by decide)).children.length).create [0] [0, 3] (e3TripleNodeZeroThree 2 (by decide)).children.length).create [1] [1, 0] (e3TripleNodeOneZero 2).children.length).create [1] [1, 1] (e3TripleNodeOneOne 2).children.length).create [1] [1, 2] (e3TripleNodeOneTwo 2).children.length).create [1] [1, 3] (e3TripleNodeOneThree 2).children.length).create [1] [1, 4] (e3TripleNodeOneFour 2).children.length).create [0, 0] [0, 0, 0] 0).create [0, 0] [0, 0, 1] 0).create [0, 0] [0, 0, 2] 0).create [0, 0] [0, 0, 3] 0).create [0, 0] [0, 0, 4] 0).create [0, 0] [0, 0, 5] 0).create [0, 0] [0, 0, 6] 0).create [0, 0] [0, 0, 7] 0).create [0, 0] [0, 0, 8] 0).create [0, 1] [0, 1, 0] 0).create [0, 1] [0, 1, 1] 0).create [0, 1] [0, 1, 2] 0).create [0, 1] [0, 1, 3] 0).create [0, 1] [0, 1, 4] 0).create [0, 1] [0, 1, 5] 0).create [0, 1] [0, 1, 6] 0 := by
    have h2 : (G₈₀.trees 2).build = (G₇₉.trees 2).build := by
      rw [hG₈₀def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have h3 : (G₇₉.trees 2).build = (G₇₈.trees 2).build := by
      rw [hG₇₉def]
      rw [ThreeIterState.stepLeaf_build_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have h1 : (G₈₁.trees 2).build =
        (G₈₀.trees 2).build.create [0, 1] [0, 1, 6] 0 := by
      rw [hG₈₁def]
      rw [ThreeIterState.stepLeaf_build_of_eq, IterState.leafStep_build,
        hns01₈₀₂, List.cons_append, List.cons_append, List.nil_append]
    rw [h1, h2, h3, hb₇₈₂]
  have hcr₈₁₂ : (G₈₁.trees 2).build.created =
      {[], [0], [1], [0, 0], [0, 1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6]} := by
    rw [hb₈₁₂]
    ext x
    simp only [BuildState.create_mem_created,
      bfsTripleInitial_trees_created hfund 2, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hnsR₈₁₂ : (G₈₁.trees 2).build.nextSlot [] = 2 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 2).build []) = 2
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl <;> simp [hcr₈₁₂]
  have hqR₈₁₂ : (G₈₁.trees 2).build.quota [] = 0 := by
    rw [hb₈₁₂, ← hb₇₈₂]
    have h2 := BuildState.create_quota_other
      (B := (G₇₈.trees 2).build) (p := [0, 1]) (q := [0, 1, 6]) (x := []) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hqR₇₈₂
  have hns0₈₁₂ : (G₈₁.trees 2).build.nextSlot [0] = 4 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 2).build [0]) = 4
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm with rfl | rfl | rfl | rfl <;> simp [hcr₈₁₂]
  have hq0₈₁₂ : (G₈₁.trees 2).build.quota [0] = 0 := by
    rw [hb₈₁₂, ← hb₇₈₂]
    have h2 := BuildState.create_quota_other
      (B := (G₇₈.trees 2).build) (p := [0, 1]) (q := [0, 1, 6]) (x := [0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq0₇₈₂
  have hns1₈₁₂ : (G₈₁.trees 2).build.nextSlot [1] = 5 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 2).build [1]) = 5
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₁₂]
  have hq1₈₁₂ : (G₈₁.trees 2).build.quota [1] = 0 := by
    rw [hb₈₁₂, ← hb₇₈₂]
    have h2 := BuildState.create_quota_other
      (B := (G₇₈.trees 2).build) (p := [0, 1]) (q := [0, 1, 6]) (x := [1]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq1₇₈₂
  have hns00₈₁₂ : (G₈₁.trees 2).build.nextSlot [0, 0] = 9 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 2).build [0, 0]) = 9
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₁₂]
  have hq00₈₁₂ : (G₈₁.trees 2).build.quota [0, 0] = 0 := by
    rw [hb₈₁₂, ← hb₇₈₂]
    have h2 := BuildState.create_quota_other
      (B := (G₇₈.trees 2).build) (p := [0, 1]) (q := [0, 1, 6]) (x := [0, 0]) (qq := 0)
      (by decide) (by decide)
    rw [h2]
    exact hq00₇₈₂
  have hns01₈₁₂ : (G₈₁.trees 2).build.nextSlot [0, 1] = 7 := by
    show Nat.find (exists_missing_slot (G₈₁.trees 2).build [0, 1]) = 7
    rw [Nat.find_eq_iff]
    constructor
    · rw [hcr₈₁₂]
      decide
    · intro m hm
      have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hcr₈₁₂]
  have hq01₈₁₂ : (G₈₁.trees 2).build.quota [0, 1] = 6 := by
    rw [hb₈₁₂, ← hb₇₈₂]
    have h1 := BuildState.create_quota_parent
      (B := (G₇₈.trees 2).build) (p := [0, 1]) (q := [0, 1, 6]) (qq := 0)
      (by decide)
    rw [h1, hq01₇₈₂]
  exact ⟨T₁, T₂, G₃, G₆, G₉, G₁₂, G₁₅, G₁₈, G₂₁, G₂₄, G₂₇, G₃₀, G₃₃, G₃₆, G₃₉, G₄₂, G₄₅, G₄₈, G₅₁, G₅₄, G₅₇, G₆₀, G₆₃, G₆₆, G₆₉, G₇₂, G₇₅, G₇₈, G₈₁,
    hround₁, hround₂, hround₃, hround₄, hround₅, hround₆, hround₇, hround₈, hround₉, hround₁₀, hround₁₁, hround₁₂, hround₁₃, hround₁₄, hround₁₅, hround₁₆, hround₁₇, hround₁₈, hround₁₉, hround₂₀, hround₂₁, hround₂₂, hround₂₃, hround₂₄, hround₂₅, hround₂₆,
    ⟨0, 1, 2, G₇₉, G₈₀, by decide, by decide, by decide, rfl, hleaf₀, hleaf₁, hleaf₂⟩,
    hb₈₁, hentries₈₁, hunf₈₁,
    hb₈₁₀, hcr₈₁₀, hnsR₈₁₀, hqR₈₁₀, hns0₈₁₀, hq0₈₁₀, hns1₈₁₀, hq1₈₁₀, hns00₈₁₀, hq00₈₁₀, hns01₈₁₀, hq01₈₁₀,
    hb₈₁₁, hcr₈₁₁, hnsR₈₁₁, hqR₈₁₁, hns0₈₁₁, hq0₈₁₁, hns1₈₁₁, hq1₈₁₁, hns00₈₁₁, hq00₈₁₁, hns01₈₁₁, hq01₈₁₁,
    hb₈₁₂, hcr₈₁₂, hnsR₈₁₂, hqR₈₁₂, hns0₈₁₂, hq0₈₁₂, hns1₈₁₂, hq1₈₁₂, hns00₈₁₂, hq00₈₁₂, hns01₈₁₂, hq01₈₁₂,
    hpost₈₁⟩

end E3TwentySeventhRound

end Erdos592
