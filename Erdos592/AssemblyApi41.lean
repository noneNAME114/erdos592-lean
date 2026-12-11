/-
Erdos592/AssemblyApi41.lean — leaf round 41 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneZeroEightApi

/-- The leaf at `[1, 0, 8]` of tree `0` carries value `121` (round 41,
`r = 40`: `leafOffset` is 21, hence
`3 * (11 + 21 + 8) + 0 + 1 = 121`). -/
theorem e3Tree_atPath_one_zero_eight :
    (e3Tree 0).atPath [1, 0, 8] =
      some (WTree.node 0 (some 121) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 0 < ((e3Groups 0)[1]'hm).length := by
    show (0 : ℕ) < 7
    decide
  have hi : 8 < (((e3Groups 0)[1]'hm)[0]'hj).length := by
    show (8 : ℕ) < 15
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 0) (i := 8) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 0, 8]` leaf,
with value `121`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_eight
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 0, 8] =
      some (WTree.node 0 (some 121) []) :=
  e3Tree_atPath_one_zero_eight

end E3LeafOneZeroEightApi

section E3LeafZeroTwoNineApi

/-- The leaf at `[0, 2, 9]` of tree `1` carries value `122` (round 41,
`r = 40`: `leafOffset` is 20, hence
`3 * (11 + 20 + 9) + 1 + 1 = 122`). -/
theorem e3Tree_atPath_zero_two_nine :
    (e3Tree 1).atPath [0, 2, 9] =
      some (WTree.node 0 (some 122) []) := by
  have hm : 0 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 2 < ((e3Groups 1)[0]'hm).length := by
    show (2 : ℕ) < 3
    decide
  have hi : 9 < (((e3Groups 1)[0]'hm)[2]'hj).length := by
    show (9 : ℕ) < 16
    decide
  have hat := e3Tree_atPath_triple 1 (m := 0) (j := 2) (i := 9) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[0, 2, 9]` leaf,
with value `122`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_nine
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [0, 2, 9] =
      some (WTree.node 0 (some 122) []) :=
  e3Tree_atPath_zero_two_nine

end E3LeafZeroTwoNineApi

section E3LeafZeroTwoSevenT2Api

/-- The leaf at `[0, 2, 7]` of tree `2` carries value `123` (round 41,
`r = 40`: `leafOffset` is 22, hence
`3 * (11 + 22 + 7) + 2 + 1 = 123`). -/
theorem e3Tree_atPath_zero_two_seven_t2 :
    (e3Tree 2).atPath [0, 2, 7] =
      some (WTree.node 0 (some 123) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 2 < ((e3Groups 2)[0]'hm).length := by
    show (2 : ℕ) < 4
    decide
  have hi : 7 < (((e3Groups 2)[0]'hm)[2]'hj).length := by
    show (7 : ℕ) < 14
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 2) (i := 7) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 2, 7]` leaf,
with value `123`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_seven_t2
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 2, 7] =
      some (WTree.node 0 (some 123) []) :=
  e3Tree_atPath_zero_two_seven_t2

end E3LeafZeroTwoSevenT2Api

end Erdos592
