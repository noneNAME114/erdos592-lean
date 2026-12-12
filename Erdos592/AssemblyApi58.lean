/-
Erdos592/AssemblyApi58.lean — leaf round 58 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneOneTenApi

/-- The leaf at `[1, 1, 10]` of tree `0` carries value `172` (round 58,
`r = 57`: `leafOffset` is 36, hence
`3 * (11 + 36 + 10) + 0 + 1 = 172`). -/
theorem e3Tree_atPath_one_one_ten :
    (e3Tree 0).atPath [1, 1, 10] =
      some (WTree.node 0 (some 172) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 1 < ((e3Groups 0)[1]'hm).length := by
    show (1 : ℕ) < 7
    decide
  have hi : 10 < (((e3Groups 0)[1]'hm)[1]'hj).length := by
    show (10 : ℕ) < 19
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 1) (i := 10) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 1, 10]` leaf,
with value `172`. -/
theorem bfsTripleInitial_trees_atPath_one_one_ten
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 1, 10] =
      some (WTree.node 0 (some 172) []) :=
  e3Tree_atPath_one_one_ten

end E3LeafOneOneTenApi

section E3LeafOneZeroTenApi

/-- The leaf at `[1, 0, 10]` of tree `1` carries value `173` (round 58,
`r = 57`: `leafOffset` is 36, hence
`3 * (11 + 36 + 10) + 1 + 1 = 173`). -/
theorem e3Tree_atPath_one_zero_ten_t1 :
    (e3Tree 1).atPath [1, 0, 10] =
      some (WTree.node 0 (some 173) []) := by
  have hm : 1 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 0 < ((e3Groups 1)[1]'hm).length := by
    show (0 : ℕ) < 6
    decide
  have hi : 10 < (((e3Groups 1)[1]'hm)[0]'hj).length := by
    show (10 : ℕ) < 17
    decide
  have hat := e3Tree_atPath_triple 1 (m := 1) (j := 0) (i := 10) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[1, 0, 10]` leaf,
with value `173`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_ten_t1
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [1, 0, 10] =
      some (WTree.node 0 (some 173) []) :=
  e3Tree_atPath_one_zero_ten_t1

end E3LeafOneZeroTenApi

section E3LeafZeroThreeTenApi

/-- The leaf at `[0, 3, 10]` of tree `2` carries value `174` (round 58,
`r = 57`: `leafOffset` is 36, hence
`3 * (11 + 36 + 10) + 2 + 1 = 174`). -/
theorem e3Tree_atPath_zero_three_ten :
    (e3Tree 2).atPath [0, 3, 10] =
      some (WTree.node 0 (some 174) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 3 < ((e3Groups 2)[0]'hm).length := by
    show (3 : ℕ) < 4
    decide
  have hi : 10 < (((e3Groups 2)[0]'hm)[3]'hj).length := by
    show (10 : ℕ) < 18
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 3) (i := 10) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 3, 10]` leaf,
with value `174`. -/
theorem bfsTripleInitial_trees_atPath_zero_three_ten
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 3, 10] =
      some (WTree.node 0 (some 174) []) :=
  e3Tree_atPath_zero_three_ten

end E3LeafZeroThreeTenApi

end Erdos592
