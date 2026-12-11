/-
Erdos592/AssemblyApi45.lean — leaf round 45 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneZeroTwelveApi

/-- The leaf at `[1, 0, 12]` of tree `0` carries value `133` (round 45,
`r = 44`: `leafOffset` is 21, hence
`3 * (11 + 21 + 12) + 0 + 1 = 133`). -/
theorem e3Tree_atPath_one_zero_twelve :
    (e3Tree 0).atPath [1, 0, 12] =
      some (WTree.node 0 (some 133) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 0 < ((e3Groups 0)[1]'hm).length := by
    show (0 : ℕ) < 7
    decide
  have hi : 12 < (((e3Groups 0)[1]'hm)[0]'hj).length := by
    show (12 : ℕ) < 15
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 0) (i := 12) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 0, 12]` leaf,
with value `133`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_twelve
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 0, 12] =
      some (WTree.node 0 (some 133) []) :=
  e3Tree_atPath_one_zero_twelve

end E3LeafOneZeroTwelveApi

section E3LeafZeroTwoThirteenApi

/-- The leaf at `[0, 2, 13]` of tree `1` carries value `134` (round 45,
`r = 44`: `leafOffset` is 20, hence
`3 * (11 + 20 + 13) + 1 + 1 = 134`). -/
theorem e3Tree_atPath_zero_two_thirteen :
    (e3Tree 1).atPath [0, 2, 13] =
      some (WTree.node 0 (some 134) []) := by
  have hm : 0 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 2 < ((e3Groups 1)[0]'hm).length := by
    show (2 : ℕ) < 3
    decide
  have hi : 13 < (((e3Groups 1)[0]'hm)[2]'hj).length := by
    show (13 : ℕ) < 16
    decide
  have hat := e3Tree_atPath_triple 1 (m := 0) (j := 2) (i := 13) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[0, 2, 13]` leaf,
with value `134`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_thirteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [0, 2, 13] =
      some (WTree.node 0 (some 134) []) :=
  e3Tree_atPath_zero_two_thirteen

end E3LeafZeroTwoThirteenApi

section E3LeafZeroTwoElevenT2Api

/-- The leaf at `[0, 2, 11]` of tree `2` carries value `135` (round 45,
`r = 44`: `leafOffset` is 22, hence
`3 * (11 + 22 + 11) + 2 + 1 = 135`). -/
theorem e3Tree_atPath_zero_two_eleven_t2 :
    (e3Tree 2).atPath [0, 2, 11] =
      some (WTree.node 0 (some 135) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 2 < ((e3Groups 2)[0]'hm).length := by
    show (2 : ℕ) < 4
    decide
  have hi : 11 < (((e3Groups 2)[0]'hm)[2]'hj).length := by
    show (11 : ℕ) < 14
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 2) (i := 11) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 2, 11]` leaf,
with value `135`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_eleven_t2
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 2, 11] =
      some (WTree.node 0 (some 135) []) :=
  e3Tree_atPath_zero_two_eleven_t2

end E3LeafZeroTwoElevenT2Api

end Erdos592
