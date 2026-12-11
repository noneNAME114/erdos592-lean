/-
Erdos592/AssemblyApi35.lean — leaf round 35 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneZeroTwoApi

/-- The leaf at `[1, 0, 2]` of tree `0` carries value `103` (round 35,
`r = 34`: `leafOffset` is 21, hence
`3 * (11 + 21 + 2) + 0 + 1 = 103`). -/
theorem e3Tree_atPath_one_zero_two :
    (e3Tree 0).atPath [1, 0, 2] =
      some (WTree.node 0 (some 103) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 0 < ((e3Groups 0)[1]'hm).length := by
    show (0 : ℕ) < 7
    decide
  have hi : 2 < (((e3Groups 0)[1]'hm)[0]'hj).length := by
    show (2 : ℕ) < 15
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 0) (i := 2) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 0, 2]` leaf,
with value `103`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_two
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 0, 2] =
      some (WTree.node 0 (some 103) []) :=
  e3Tree_atPath_one_zero_two

end E3LeafOneZeroTwoApi

section E3LeafZeroTwoThreeApi

/-- The leaf at `[0, 2, 3]` of tree `1` carries value `104` (round 35,
`r = 34`: `leafOffset` is 20, hence
`3 * (11 + 20 + 3) + 1 + 1 = 104`). -/
theorem e3Tree_atPath_zero_two_three :
    (e3Tree 1).atPath [0, 2, 3] =
      some (WTree.node 0 (some 104) []) := by
  have hm : 0 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 2 < ((e3Groups 1)[0]'hm).length := by
    show (2 : ℕ) < 3
    decide
  have hi : 3 < (((e3Groups 1)[0]'hm)[2]'hj).length := by
    show (3 : ℕ) < 16
    decide
  have hat := e3Tree_atPath_triple 1 (m := 0) (j := 2) (i := 3) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[0, 2, 3]` leaf,
with value `104`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_three
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [0, 2, 3] =
      some (WTree.node 0 (some 104) []) :=
  e3Tree_atPath_zero_two_three

end E3LeafZeroTwoThreeApi

section E3LeafZeroTwoOneT2Api

/-- The leaf at `[0, 2, 1]` of tree `2` carries value `105` (round 35,
`r = 34`: `leafOffset` is 22, hence
`3 * (11 + 22 + 1) + 2 + 1 = 105`). -/
theorem e3Tree_atPath_zero_two_one_t2 :
    (e3Tree 2).atPath [0, 2, 1] =
      some (WTree.node 0 (some 105) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 2 < ((e3Groups 2)[0]'hm).length := by
    show (2 : ℕ) < 4
    decide
  have hi : 1 < (((e3Groups 2)[0]'hm)[2]'hj).length := by
    show (1 : ℕ) < 14
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 2) (i := 1) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 2, 1]` leaf,
with value `105`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_one_t2
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 2, 1] =
      some (WTree.node 0 (some 105) []) :=
  e3Tree_atPath_zero_two_one_t2

end E3LeafZeroTwoOneT2Api

end Erdos592
