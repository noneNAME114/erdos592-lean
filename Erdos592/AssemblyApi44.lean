/-
Erdos592/AssemblyApi44.lean — leaf round 44 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneZeroElevenApi

/-- The leaf at `[1, 0, 11]` of tree `0` carries value `130` (round 44,
`r = 43`: `leafOffset` is 21, hence
`3 * (11 + 21 + 11) + 0 + 1 = 130`). -/
theorem e3Tree_atPath_one_zero_eleven :
    (e3Tree 0).atPath [1, 0, 11] =
      some (WTree.node 0 (some 130) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 0 < ((e3Groups 0)[1]'hm).length := by
    show (0 : ℕ) < 7
    decide
  have hi : 11 < (((e3Groups 0)[1]'hm)[0]'hj).length := by
    show (11 : ℕ) < 15
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 0) (i := 11) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 0, 11]` leaf,
with value `130`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_eleven
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 0, 11] =
      some (WTree.node 0 (some 130) []) :=
  e3Tree_atPath_one_zero_eleven

end E3LeafOneZeroElevenApi

section E3LeafZeroTwoTwelveApi

/-- The leaf at `[0, 2, 12]` of tree `1` carries value `131` (round 44,
`r = 43`: `leafOffset` is 20, hence
`3 * (11 + 20 + 12) + 1 + 1 = 131`). -/
theorem e3Tree_atPath_zero_two_twelve :
    (e3Tree 1).atPath [0, 2, 12] =
      some (WTree.node 0 (some 131) []) := by
  have hm : 0 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 2 < ((e3Groups 1)[0]'hm).length := by
    show (2 : ℕ) < 3
    decide
  have hi : 12 < (((e3Groups 1)[0]'hm)[2]'hj).length := by
    show (12 : ℕ) < 16
    decide
  have hat := e3Tree_atPath_triple 1 (m := 0) (j := 2) (i := 12) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[0, 2, 12]` leaf,
with value `131`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_twelve
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [0, 2, 12] =
      some (WTree.node 0 (some 131) []) :=
  e3Tree_atPath_zero_two_twelve

end E3LeafZeroTwoTwelveApi

section E3LeafZeroTwoTenT2Api

/-- The leaf at `[0, 2, 10]` of tree `2` carries value `132` (round 44,
`r = 43`: `leafOffset` is 22, hence
`3 * (11 + 22 + 10) + 2 + 1 = 132`). -/
theorem e3Tree_atPath_zero_two_ten_t2 :
    (e3Tree 2).atPath [0, 2, 10] =
      some (WTree.node 0 (some 132) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 2 < ((e3Groups 2)[0]'hm).length := by
    show (2 : ℕ) < 4
    decide
  have hi : 10 < (((e3Groups 2)[0]'hm)[2]'hj).length := by
    show (10 : ℕ) < 14
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 2) (i := 10) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 2, 10]` leaf,
with value `132`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_ten_t2
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 2, 10] =
      some (WTree.node 0 (some 132) []) :=
  e3Tree_atPath_zero_two_ten_t2

end E3LeafZeroTwoTenT2Api

end Erdos592
