/-
Erdos592/AssemblyApi63.lean — leaf round 63 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneOneFifteenApi

/-- The leaf at `[1, 1, 15]` of tree `0` carries value `187` (round 63,
`r = 62`: `leafOffset` is 36, hence
`3 * (11 + 36 + 15) + 0 + 1 = 187`). -/
theorem e3Tree_atPath_one_one_fifteen :
    (e3Tree 0).atPath [1, 1, 15] =
      some (WTree.node 0 (some 187) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 1 < ((e3Groups 0)[1]'hm).length := by
    show (1 : ℕ) < 7
    decide
  have hi : 15 < (((e3Groups 0)[1]'hm)[1]'hj).length := by
    show (15 : ℕ) < 19
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 1) (i := 15) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 1, 15]` leaf,
with value `187`. -/
theorem bfsTripleInitial_trees_atPath_one_one_fifteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 1, 15] =
      some (WTree.node 0 (some 187) []) :=
  e3Tree_atPath_one_one_fifteen

end E3LeafOneOneFifteenApi

section E3LeafOneZeroFifteenApi

/-- The leaf at `[1, 0, 15]` of tree `1` carries value `188` (round 63,
`r = 62`: `leafOffset` is 36, hence
`3 * (11 + 36 + 15) + 1 + 1 = 188`). -/
theorem e3Tree_atPath_one_zero_fifteen_t1 :
    (e3Tree 1).atPath [1, 0, 15] =
      some (WTree.node 0 (some 188) []) := by
  have hm : 1 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 0 < ((e3Groups 1)[1]'hm).length := by
    show (0 : ℕ) < 6
    decide
  have hi : 15 < (((e3Groups 1)[1]'hm)[0]'hj).length := by
    show (15 : ℕ) < 17
    decide
  have hat := e3Tree_atPath_triple 1 (m := 1) (j := 0) (i := 15) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[1, 0, 15]` leaf,
with value `188`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_fifteen_t1
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [1, 0, 15] =
      some (WTree.node 0 (some 188) []) :=
  e3Tree_atPath_one_zero_fifteen_t1

end E3LeafOneZeroFifteenApi

section E3LeafZeroThreeFifteenApi

/-- The leaf at `[0, 3, 15]` of tree `2` carries value `189` (round 63,
`r = 62`: `leafOffset` is 36, hence
`3 * (11 + 36 + 15) + 2 + 1 = 189`). -/
theorem e3Tree_atPath_zero_three_fifteen :
    (e3Tree 2).atPath [0, 3, 15] =
      some (WTree.node 0 (some 189) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 3 < ((e3Groups 2)[0]'hm).length := by
    show (3 : ℕ) < 4
    decide
  have hi : 15 < (((e3Groups 2)[0]'hm)[3]'hj).length := by
    show (15 : ℕ) < 18
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 3) (i := 15) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 3, 15]` leaf,
with value `189`. -/
theorem bfsTripleInitial_trees_atPath_zero_three_fifteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 3, 15] =
      some (WTree.node 0 (some 189) []) :=
  e3Tree_atPath_zero_three_fifteen

end E3LeafZeroThreeFifteenApi

end Erdos592
