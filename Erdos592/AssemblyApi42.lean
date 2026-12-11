/-
Erdos592/AssemblyApi42.lean — leaf round 42 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneZeroNineApi

/-- The leaf at `[1, 0, 9]` of tree `0` carries value `124` (round 42,
`r = 41`: `leafOffset` is 21, hence
`3 * (11 + 21 + 9) + 0 + 1 = 124`). -/
theorem e3Tree_atPath_one_zero_nine :
    (e3Tree 0).atPath [1, 0, 9] =
      some (WTree.node 0 (some 124) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 0 < ((e3Groups 0)[1]'hm).length := by
    show (0 : ℕ) < 7
    decide
  have hi : 9 < (((e3Groups 0)[1]'hm)[0]'hj).length := by
    show (9 : ℕ) < 15
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 0) (i := 9) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 0, 9]` leaf,
with value `124`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_nine
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 0, 9] =
      some (WTree.node 0 (some 124) []) :=
  e3Tree_atPath_one_zero_nine

end E3LeafOneZeroNineApi

section E3LeafZeroTwoTenApi

/-- The leaf at `[0, 2, 10]` of tree `1` carries value `125` (round 42,
`r = 41`: `leafOffset` is 20, hence
`3 * (11 + 20 + 10) + 1 + 1 = 125`). -/
theorem e3Tree_atPath_zero_two_ten :
    (e3Tree 1).atPath [0, 2, 10] =
      some (WTree.node 0 (some 125) []) := by
  have hm : 0 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 2 < ((e3Groups 1)[0]'hm).length := by
    show (2 : ℕ) < 3
    decide
  have hi : 10 < (((e3Groups 1)[0]'hm)[2]'hj).length := by
    show (10 : ℕ) < 16
    decide
  have hat := e3Tree_atPath_triple 1 (m := 0) (j := 2) (i := 10) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[0, 2, 10]` leaf,
with value `125`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_ten
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [0, 2, 10] =
      some (WTree.node 0 (some 125) []) :=
  e3Tree_atPath_zero_two_ten

end E3LeafZeroTwoTenApi

section E3LeafZeroTwoEightT2Api

/-- The leaf at `[0, 2, 8]` of tree `2` carries value `126` (round 42,
`r = 41`: `leafOffset` is 22, hence
`3 * (11 + 22 + 8) + 2 + 1 = 126`). -/
theorem e3Tree_atPath_zero_two_eight_t2 :
    (e3Tree 2).atPath [0, 2, 8] =
      some (WTree.node 0 (some 126) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 2 < ((e3Groups 2)[0]'hm).length := by
    show (2 : ℕ) < 4
    decide
  have hi : 8 < (((e3Groups 2)[0]'hm)[2]'hj).length := by
    show (8 : ℕ) < 14
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 2) (i := 8) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 2, 8]` leaf,
with value `126`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_eight_t2
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 2, 8] =
      some (WTree.node 0 (some 126) []) :=
  e3Tree_atPath_zero_two_eight_t2

end E3LeafZeroTwoEightT2Api

end Erdos592
