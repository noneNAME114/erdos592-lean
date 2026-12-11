/-
Erdos592/AssemblyApi36.lean — leaf round 36 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneZeroThreeApi

/-- The leaf at `[1, 0, 3]` of tree `0` carries value `106` (round 36,
`r = 35`: `leafOffset` is 21, hence
`3 * (11 + 21 + 3) + 0 + 1 = 106`). -/
theorem e3Tree_atPath_one_zero_three :
    (e3Tree 0).atPath [1, 0, 3] =
      some (WTree.node 0 (some 106) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 0 < ((e3Groups 0)[1]'hm).length := by
    show (0 : ℕ) < 7
    decide
  have hi : 3 < (((e3Groups 0)[1]'hm)[0]'hj).length := by
    show (3 : ℕ) < 15
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 0) (i := 3) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 0, 3]` leaf,
with value `106`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_three
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 0, 3] =
      some (WTree.node 0 (some 106) []) :=
  e3Tree_atPath_one_zero_three

end E3LeafOneZeroThreeApi

section E3LeafZeroTwoFourApi

/-- The leaf at `[0, 2, 4]` of tree `1` carries value `107` (round 36,
`r = 35`: `leafOffset` is 20, hence
`3 * (11 + 20 + 4) + 1 + 1 = 107`). -/
theorem e3Tree_atPath_zero_two_four :
    (e3Tree 1).atPath [0, 2, 4] =
      some (WTree.node 0 (some 107) []) := by
  have hm : 0 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 2 < ((e3Groups 1)[0]'hm).length := by
    show (2 : ℕ) < 3
    decide
  have hi : 4 < (((e3Groups 1)[0]'hm)[2]'hj).length := by
    show (4 : ℕ) < 16
    decide
  have hat := e3Tree_atPath_triple 1 (m := 0) (j := 2) (i := 4) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[0, 2, 4]` leaf,
with value `107`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_four
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [0, 2, 4] =
      some (WTree.node 0 (some 107) []) :=
  e3Tree_atPath_zero_two_four

end E3LeafZeroTwoFourApi

section E3LeafZeroTwoTwoT2Api

/-- The leaf at `[0, 2, 2]` of tree `2` carries value `108` (round 36,
`r = 35`: `leafOffset` is 22, hence
`3 * (11 + 22 + 2) + 2 + 1 = 108`). -/
theorem e3Tree_atPath_zero_two_two_t2 :
    (e3Tree 2).atPath [0, 2, 2] =
      some (WTree.node 0 (some 108) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 2 < ((e3Groups 2)[0]'hm).length := by
    show (2 : ℕ) < 4
    decide
  have hi : 2 < (((e3Groups 2)[0]'hm)[2]'hj).length := by
    show (2 : ℕ) < 14
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 2) (i := 2) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 2, 2]` leaf,
with value `108`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_two_t2
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 2, 2] =
      some (WTree.node 0 (some 108) []) :=
  e3Tree_atPath_zero_two_two_t2

end E3LeafZeroTwoTwoT2Api

end Erdos592
