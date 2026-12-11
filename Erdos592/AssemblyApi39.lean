/-
Erdos592/AssemblyApi39.lean — leaf round 39 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneZeroSixApi

/-- The leaf at `[1, 0, 6]` of tree `0` carries value `115` (round 39,
`r = 38`: `leafOffset` is 21, hence
`3 * (11 + 21 + 6) + 0 + 1 = 115`). -/
theorem e3Tree_atPath_one_zero_six :
    (e3Tree 0).atPath [1, 0, 6] =
      some (WTree.node 0 (some 115) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 0 < ((e3Groups 0)[1]'hm).length := by
    show (0 : ℕ) < 7
    decide
  have hi : 6 < (((e3Groups 0)[1]'hm)[0]'hj).length := by
    show (6 : ℕ) < 15
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 0) (i := 6) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 0, 6]` leaf,
with value `115`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_six
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 0, 6] =
      some (WTree.node 0 (some 115) []) :=
  e3Tree_atPath_one_zero_six

end E3LeafOneZeroSixApi

section E3LeafZeroTwoSevenApi

/-- The leaf at `[0, 2, 7]` of tree `1` carries value `116` (round 39,
`r = 38`: `leafOffset` is 20, hence
`3 * (11 + 20 + 7) + 1 + 1 = 116`). -/
theorem e3Tree_atPath_zero_two_seven :
    (e3Tree 1).atPath [0, 2, 7] =
      some (WTree.node 0 (some 116) []) := by
  have hm : 0 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 2 < ((e3Groups 1)[0]'hm).length := by
    show (2 : ℕ) < 3
    decide
  have hi : 7 < (((e3Groups 1)[0]'hm)[2]'hj).length := by
    show (7 : ℕ) < 16
    decide
  have hat := e3Tree_atPath_triple 1 (m := 0) (j := 2) (i := 7) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[0, 2, 7]` leaf,
with value `116`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_seven
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [0, 2, 7] =
      some (WTree.node 0 (some 116) []) :=
  e3Tree_atPath_zero_two_seven

end E3LeafZeroTwoSevenApi

section E3LeafZeroTwoFiveT2Api

/-- The leaf at `[0, 2, 5]` of tree `2` carries value `117` (round 39,
`r = 38`: `leafOffset` is 22, hence
`3 * (11 + 22 + 5) + 2 + 1 = 117`). -/
theorem e3Tree_atPath_zero_two_five_t2 :
    (e3Tree 2).atPath [0, 2, 5] =
      some (WTree.node 0 (some 117) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 2 < ((e3Groups 2)[0]'hm).length := by
    show (2 : ℕ) < 4
    decide
  have hi : 5 < (((e3Groups 2)[0]'hm)[2]'hj).length := by
    show (5 : ℕ) < 14
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 2) (i := 5) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 2, 5]` leaf,
with value `117`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_five_t2
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 2, 5] =
      some (WTree.node 0 (some 117) []) :=
  e3Tree_atPath_zero_two_five_t2

end E3LeafZeroTwoFiveT2Api

end Erdos592
