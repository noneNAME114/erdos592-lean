/-
Erdos592/AssemblyApi50.lean — leaf round 50 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneOneTwoApi

/-- The leaf at `[1, 1, 2]` of tree `0` carries value `148` (round 50,
`r = 49`: `leafOffset` is 36, hence
`3 * (11 + 36 + 2) + 0 + 1 = 148`). -/
theorem e3Tree_atPath_one_one_two :
    (e3Tree 0).atPath [1, 1, 2] =
      some (WTree.node 0 (some 148) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 1 < ((e3Groups 0)[1]'hm).length := by
    show (1 : ℕ) < 7
    decide
  have hi : 2 < (((e3Groups 0)[1]'hm)[1]'hj).length := by
    show (2 : ℕ) < 19
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 1) (i := 2) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 1, 2]` leaf,
with value `148`. -/
theorem bfsTripleInitial_trees_atPath_one_one_two
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 1, 2] =
      some (WTree.node 0 (some 148) []) :=
  e3Tree_atPath_one_one_two

end E3LeafOneOneTwoApi

section E3LeafOneZeroTwoApi

/-- The leaf at `[1, 0, 2]` of tree `1` carries value `149` (round 50,
`r = 49`: `leafOffset` is 36, hence
`3 * (11 + 36 + 2) + 1 + 1 = 149`). -/
theorem e3Tree_atPath_one_zero_two_t1 :
    (e3Tree 1).atPath [1, 0, 2] =
      some (WTree.node 0 (some 149) []) := by
  have hm : 1 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 0 < ((e3Groups 1)[1]'hm).length := by
    show (0 : ℕ) < 6
    decide
  have hi : 2 < (((e3Groups 1)[1]'hm)[0]'hj).length := by
    show (2 : ℕ) < 17
    decide
  have hat := e3Tree_atPath_triple 1 (m := 1) (j := 0) (i := 2) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[1, 0, 2]` leaf,
with value `149`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_two_t1
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [1, 0, 2] =
      some (WTree.node 0 (some 149) []) :=
  e3Tree_atPath_one_zero_two_t1

end E3LeafOneZeroTwoApi

section E3LeafZeroThreeTwoApi

/-- The leaf at `[0, 3, 2]` of tree `2` carries value `150` (round 50,
`r = 49`: `leafOffset` is 36, hence
`3 * (11 + 36 + 2) + 2 + 1 = 150`). -/
theorem e3Tree_atPath_zero_three_two :
    (e3Tree 2).atPath [0, 3, 2] =
      some (WTree.node 0 (some 150) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 3 < ((e3Groups 2)[0]'hm).length := by
    show (3 : ℕ) < 4
    decide
  have hi : 2 < (((e3Groups 2)[0]'hm)[3]'hj).length := by
    show (2 : ℕ) < 18
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 3) (i := 2) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 3, 2]` leaf,
with value `150`. -/
theorem bfsTripleInitial_trees_atPath_zero_three_two
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 3, 2] =
      some (WTree.node 0 (some 150) []) :=
  e3Tree_atPath_zero_three_two

end E3LeafZeroThreeTwoApi

end Erdos592
