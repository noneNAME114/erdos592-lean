/-
Erdos592/AssemblyApi46.lean — leaf round 46 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneZeroThirteenApi

/-- The leaf at `[1, 0, 13]` of tree `0` carries value `136` (round 46,
`r = 45`: `leafOffset` is 21, hence
`3 * (11 + 21 + 13) + 0 + 1 = 136`). -/
theorem e3Tree_atPath_one_zero_thirteen :
    (e3Tree 0).atPath [1, 0, 13] =
      some (WTree.node 0 (some 136) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 0 < ((e3Groups 0)[1]'hm).length := by
    show (0 : ℕ) < 7
    decide
  have hi : 13 < (((e3Groups 0)[1]'hm)[0]'hj).length := by
    show (13 : ℕ) < 15
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 0) (i := 13) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 0, 13]` leaf,
with value `136`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_thirteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 0, 13] =
      some (WTree.node 0 (some 136) []) :=
  e3Tree_atPath_one_zero_thirteen

end E3LeafOneZeroThirteenApi

section E3LeafZeroTwoFourteenApi

/-- The leaf at `[0, 2, 14]` of tree `1` carries value `137` (round 46,
`r = 45`: `leafOffset` is 20, hence
`3 * (11 + 20 + 14) + 1 + 1 = 137`). -/
theorem e3Tree_atPath_zero_two_fourteen :
    (e3Tree 1).atPath [0, 2, 14] =
      some (WTree.node 0 (some 137) []) := by
  have hm : 0 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 2 < ((e3Groups 1)[0]'hm).length := by
    show (2 : ℕ) < 3
    decide
  have hi : 14 < (((e3Groups 1)[0]'hm)[2]'hj).length := by
    show (14 : ℕ) < 16
    decide
  have hat := e3Tree_atPath_triple 1 (m := 0) (j := 2) (i := 14) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[0, 2, 14]` leaf,
with value `137`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_fourteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [0, 2, 14] =
      some (WTree.node 0 (some 137) []) :=
  e3Tree_atPath_zero_two_fourteen

end E3LeafZeroTwoFourteenApi

section E3LeafZeroTwoTwelveT2Api

/-- The leaf at `[0, 2, 12]` of tree `2` carries value `138` (round 46,
`r = 45`: `leafOffset` is 22, hence
`3 * (11 + 22 + 12) + 2 + 1 = 138`). -/
theorem e3Tree_atPath_zero_two_twelve_t2 :
    (e3Tree 2).atPath [0, 2, 12] =
      some (WTree.node 0 (some 138) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 2 < ((e3Groups 2)[0]'hm).length := by
    show (2 : ℕ) < 4
    decide
  have hi : 12 < (((e3Groups 2)[0]'hm)[2]'hj).length := by
    show (12 : ℕ) < 14
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 2) (i := 12) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 2, 12]` leaf,
with value `138`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_twelve_t2
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 2, 12] =
      some (WTree.node 0 (some 138) []) :=
  e3Tree_atPath_zero_two_twelve_t2

end E3LeafZeroTwoTwelveT2Api

end Erdos592
