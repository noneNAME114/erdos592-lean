/-
Erdos592/AssemblyApi55.lean — leaf round 55 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneOneSevenApi

/-- The leaf at `[1, 1, 7]` of tree `0` carries value `163` (round 55,
`r = 54`: `leafOffset` is 36, hence
`3 * (11 + 36 + 7) + 0 + 1 = 163`). -/
theorem e3Tree_atPath_one_one_seven :
    (e3Tree 0).atPath [1, 1, 7] =
      some (WTree.node 0 (some 163) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 1 < ((e3Groups 0)[1]'hm).length := by
    show (1 : ℕ) < 7
    decide
  have hi : 7 < (((e3Groups 0)[1]'hm)[1]'hj).length := by
    show (7 : ℕ) < 19
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 1) (i := 7) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 1, 7]` leaf,
with value `163`. -/
theorem bfsTripleInitial_trees_atPath_one_one_seven
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 1, 7] =
      some (WTree.node 0 (some 163) []) :=
  e3Tree_atPath_one_one_seven

end E3LeafOneOneSevenApi

section E3LeafOneZeroSevenApi

/-- The leaf at `[1, 0, 7]` of tree `1` carries value `164` (round 55,
`r = 54`: `leafOffset` is 36, hence
`3 * (11 + 36 + 7) + 1 + 1 = 164`). -/
theorem e3Tree_atPath_one_zero_seven_t1 :
    (e3Tree 1).atPath [1, 0, 7] =
      some (WTree.node 0 (some 164) []) := by
  have hm : 1 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 0 < ((e3Groups 1)[1]'hm).length := by
    show (0 : ℕ) < 6
    decide
  have hi : 7 < (((e3Groups 1)[1]'hm)[0]'hj).length := by
    show (7 : ℕ) < 17
    decide
  have hat := e3Tree_atPath_triple 1 (m := 1) (j := 0) (i := 7) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[1, 0, 7]` leaf,
with value `164`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_seven_t1
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [1, 0, 7] =
      some (WTree.node 0 (some 164) []) :=
  e3Tree_atPath_one_zero_seven_t1

end E3LeafOneZeroSevenApi

section E3LeafZeroThreeSevenApi

/-- The leaf at `[0, 3, 7]` of tree `2` carries value `165` (round 55,
`r = 54`: `leafOffset` is 36, hence
`3 * (11 + 36 + 7) + 2 + 1 = 165`). -/
theorem e3Tree_atPath_zero_three_seven :
    (e3Tree 2).atPath [0, 3, 7] =
      some (WTree.node 0 (some 165) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 3 < ((e3Groups 2)[0]'hm).length := by
    show (3 : ℕ) < 4
    decide
  have hi : 7 < (((e3Groups 2)[0]'hm)[3]'hj).length := by
    show (7 : ℕ) < 18
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 3) (i := 7) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 3, 7]` leaf,
with value `165`. -/
theorem bfsTripleInitial_trees_atPath_zero_three_seven
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 3, 7] =
      some (WTree.node 0 (some 165) []) :=
  e3Tree_atPath_zero_three_seven

end E3LeafZeroThreeSevenApi

end Erdos592
