/-
Erdos592/AssemblyApi62.lean — leaf round 62 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneOneFourteenApi

/-- The leaf at `[1, 1, 14]` of tree `0` carries value `184` (round 62,
`r = 61`: `leafOffset` is 36, hence
`3 * (11 + 36 + 14) + 0 + 1 = 184`). -/
theorem e3Tree_atPath_one_one_fourteen :
    (e3Tree 0).atPath [1, 1, 14] =
      some (WTree.node 0 (some 184) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 1 < ((e3Groups 0)[1]'hm).length := by
    show (1 : ℕ) < 7
    decide
  have hi : 14 < (((e3Groups 0)[1]'hm)[1]'hj).length := by
    show (14 : ℕ) < 19
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 1) (i := 14) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 1, 14]` leaf,
with value `184`. -/
theorem bfsTripleInitial_trees_atPath_one_one_fourteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 1, 14] =
      some (WTree.node 0 (some 184) []) :=
  e3Tree_atPath_one_one_fourteen

end E3LeafOneOneFourteenApi

section E3LeafOneZeroFourteenApi

/-- The leaf at `[1, 0, 14]` of tree `1` carries value `185` (round 62,
`r = 61`: `leafOffset` is 36, hence
`3 * (11 + 36 + 14) + 1 + 1 = 185`). -/
theorem e3Tree_atPath_one_zero_fourteen_t1 :
    (e3Tree 1).atPath [1, 0, 14] =
      some (WTree.node 0 (some 185) []) := by
  have hm : 1 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 0 < ((e3Groups 1)[1]'hm).length := by
    show (0 : ℕ) < 6
    decide
  have hi : 14 < (((e3Groups 1)[1]'hm)[0]'hj).length := by
    show (14 : ℕ) < 17
    decide
  have hat := e3Tree_atPath_triple 1 (m := 1) (j := 0) (i := 14) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[1, 0, 14]` leaf,
with value `185`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_fourteen_t1
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [1, 0, 14] =
      some (WTree.node 0 (some 185) []) :=
  e3Tree_atPath_one_zero_fourteen_t1

end E3LeafOneZeroFourteenApi

section E3LeafZeroThreeFourteenApi

/-- The leaf at `[0, 3, 14]` of tree `2` carries value `186` (round 62,
`r = 61`: `leafOffset` is 36, hence
`3 * (11 + 36 + 14) + 2 + 1 = 186`). -/
theorem e3Tree_atPath_zero_three_fourteen :
    (e3Tree 2).atPath [0, 3, 14] =
      some (WTree.node 0 (some 186) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 3 < ((e3Groups 2)[0]'hm).length := by
    show (3 : ℕ) < 4
    decide
  have hi : 14 < (((e3Groups 2)[0]'hm)[3]'hj).length := by
    show (14 : ℕ) < 18
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 3) (i := 14) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 3, 14]` leaf,
with value `186`. -/
theorem bfsTripleInitial_trees_atPath_zero_three_fourteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 3, 14] =
      some (WTree.node 0 (some 186) []) :=
  e3Tree_atPath_zero_three_fourteen

end E3LeafZeroThreeFourteenApi

end Erdos592
