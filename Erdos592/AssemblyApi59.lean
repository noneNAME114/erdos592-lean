/-
Erdos592/AssemblyApi59.lean — leaf round 59 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneOneElevenApi

/-- The leaf at `[1, 1, 11]` of tree `0` carries value `175` (round 59,
`r = 58`: `leafOffset` is 36, hence
`3 * (11 + 36 + 11) + 0 + 1 = 175`). -/
theorem e3Tree_atPath_one_one_eleven :
    (e3Tree 0).atPath [1, 1, 11] =
      some (WTree.node 0 (some 175) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 1 < ((e3Groups 0)[1]'hm).length := by
    show (1 : ℕ) < 7
    decide
  have hi : 11 < (((e3Groups 0)[1]'hm)[1]'hj).length := by
    show (11 : ℕ) < 19
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 1) (i := 11) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 1, 11]` leaf,
with value `175`. -/
theorem bfsTripleInitial_trees_atPath_one_one_eleven
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 1, 11] =
      some (WTree.node 0 (some 175) []) :=
  e3Tree_atPath_one_one_eleven

end E3LeafOneOneElevenApi

section E3LeafOneZeroElevenApi

/-- The leaf at `[1, 0, 11]` of tree `1` carries value `176` (round 59,
`r = 58`: `leafOffset` is 36, hence
`3 * (11 + 36 + 11) + 1 + 1 = 176`). -/
theorem e3Tree_atPath_one_zero_eleven_t1 :
    (e3Tree 1).atPath [1, 0, 11] =
      some (WTree.node 0 (some 176) []) := by
  have hm : 1 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 0 < ((e3Groups 1)[1]'hm).length := by
    show (0 : ℕ) < 6
    decide
  have hi : 11 < (((e3Groups 1)[1]'hm)[0]'hj).length := by
    show (11 : ℕ) < 17
    decide
  have hat := e3Tree_atPath_triple 1 (m := 1) (j := 0) (i := 11) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[1, 0, 11]` leaf,
with value `176`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_eleven_t1
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [1, 0, 11] =
      some (WTree.node 0 (some 176) []) :=
  e3Tree_atPath_one_zero_eleven_t1

end E3LeafOneZeroElevenApi

section E3LeafZeroThreeElevenApi

/-- The leaf at `[0, 3, 11]` of tree `2` carries value `177` (round 59,
`r = 58`: `leafOffset` is 36, hence
`3 * (11 + 36 + 11) + 2 + 1 = 177`). -/
theorem e3Tree_atPath_zero_three_eleven :
    (e3Tree 2).atPath [0, 3, 11] =
      some (WTree.node 0 (some 177) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 3 < ((e3Groups 2)[0]'hm).length := by
    show (3 : ℕ) < 4
    decide
  have hi : 11 < (((e3Groups 2)[0]'hm)[3]'hj).length := by
    show (11 : ℕ) < 18
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 3) (i := 11) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 3, 11]` leaf,
with value `177`. -/
theorem bfsTripleInitial_trees_atPath_zero_three_eleven
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 3, 11] =
      some (WTree.node 0 (some 177) []) :=
  e3Tree_atPath_zero_three_eleven

end E3LeafZeroThreeElevenApi

end Erdos592
