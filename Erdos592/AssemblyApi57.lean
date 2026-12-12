/-
Erdos592/AssemblyApi57.lean — leaf round 57 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneOneNineApi

/-- The leaf at `[1, 1, 9]` of tree `0` carries value `169` (round 57,
`r = 56`: `leafOffset` is 36, hence
`3 * (11 + 36 + 9) + 0 + 1 = 169`). -/
theorem e3Tree_atPath_one_one_nine :
    (e3Tree 0).atPath [1, 1, 9] =
      some (WTree.node 0 (some 169) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 1 < ((e3Groups 0)[1]'hm).length := by
    show (1 : ℕ) < 7
    decide
  have hi : 9 < (((e3Groups 0)[1]'hm)[1]'hj).length := by
    show (9 : ℕ) < 19
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 1) (i := 9) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 1, 9]` leaf,
with value `169`. -/
theorem bfsTripleInitial_trees_atPath_one_one_nine
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 1, 9] =
      some (WTree.node 0 (some 169) []) :=
  e3Tree_atPath_one_one_nine

end E3LeafOneOneNineApi

section E3LeafOneZeroNineApi

/-- The leaf at `[1, 0, 9]` of tree `1` carries value `170` (round 57,
`r = 56`: `leafOffset` is 36, hence
`3 * (11 + 36 + 9) + 1 + 1 = 170`). -/
theorem e3Tree_atPath_one_zero_nine_t1 :
    (e3Tree 1).atPath [1, 0, 9] =
      some (WTree.node 0 (some 170) []) := by
  have hm : 1 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 0 < ((e3Groups 1)[1]'hm).length := by
    show (0 : ℕ) < 6
    decide
  have hi : 9 < (((e3Groups 1)[1]'hm)[0]'hj).length := by
    show (9 : ℕ) < 17
    decide
  have hat := e3Tree_atPath_triple 1 (m := 1) (j := 0) (i := 9) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[1, 0, 9]` leaf,
with value `170`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_nine_t1
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [1, 0, 9] =
      some (WTree.node 0 (some 170) []) :=
  e3Tree_atPath_one_zero_nine_t1

end E3LeafOneZeroNineApi

section E3LeafZeroThreeNineApi

/-- The leaf at `[0, 3, 9]` of tree `2` carries value `171` (round 57,
`r = 56`: `leafOffset` is 36, hence
`3 * (11 + 36 + 9) + 2 + 1 = 171`). -/
theorem e3Tree_atPath_zero_three_nine :
    (e3Tree 2).atPath [0, 3, 9] =
      some (WTree.node 0 (some 171) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 3 < ((e3Groups 2)[0]'hm).length := by
    show (3 : ℕ) < 4
    decide
  have hi : 9 < (((e3Groups 2)[0]'hm)[3]'hj).length := by
    show (9 : ℕ) < 18
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 3) (i := 9) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 3, 9]` leaf,
with value `171`. -/
theorem bfsTripleInitial_trees_atPath_zero_three_nine
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 3, 9] =
      some (WTree.node 0 (some 171) []) :=
  e3Tree_atPath_zero_three_nine

end E3LeafZeroThreeNineApi

end Erdos592
