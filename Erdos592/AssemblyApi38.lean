/-
Erdos592/AssemblyApi38.lean — leaf round 38 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneZeroFiveApi

/-- The leaf at `[1, 0, 5]` of tree `0` carries value `112` (round 38,
`r = 37`: `leafOffset` is 21, hence
`3 * (11 + 21 + 5) + 0 + 1 = 112`). -/
theorem e3Tree_atPath_one_zero_five :
    (e3Tree 0).atPath [1, 0, 5] =
      some (WTree.node 0 (some 112) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 0 < ((e3Groups 0)[1]'hm).length := by
    show (0 : ℕ) < 7
    decide
  have hi : 5 < (((e3Groups 0)[1]'hm)[0]'hj).length := by
    show (5 : ℕ) < 15
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 0) (i := 5) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 0, 5]` leaf,
with value `112`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_five
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 0, 5] =
      some (WTree.node 0 (some 112) []) :=
  e3Tree_atPath_one_zero_five

end E3LeafOneZeroFiveApi

section E3LeafZeroTwoSixApi

/-- The leaf at `[0, 2, 6]` of tree `1` carries value `113` (round 38,
`r = 37`: `leafOffset` is 20, hence
`3 * (11 + 20 + 6) + 1 + 1 = 113`). -/
theorem e3Tree_atPath_zero_two_six :
    (e3Tree 1).atPath [0, 2, 6] =
      some (WTree.node 0 (some 113) []) := by
  have hm : 0 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 2 < ((e3Groups 1)[0]'hm).length := by
    show (2 : ℕ) < 3
    decide
  have hi : 6 < (((e3Groups 1)[0]'hm)[2]'hj).length := by
    show (6 : ℕ) < 16
    decide
  have hat := e3Tree_atPath_triple 1 (m := 0) (j := 2) (i := 6) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[0, 2, 6]` leaf,
with value `113`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_six
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [0, 2, 6] =
      some (WTree.node 0 (some 113) []) :=
  e3Tree_atPath_zero_two_six

end E3LeafZeroTwoSixApi

section E3LeafZeroTwoFourT2Api

/-- The leaf at `[0, 2, 4]` of tree `2` carries value `114` (round 38,
`r = 37`: `leafOffset` is 22, hence
`3 * (11 + 22 + 4) + 2 + 1 = 114`). -/
theorem e3Tree_atPath_zero_two_four_t2 :
    (e3Tree 2).atPath [0, 2, 4] =
      some (WTree.node 0 (some 114) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 2 < ((e3Groups 2)[0]'hm).length := by
    show (2 : ℕ) < 4
    decide
  have hi : 4 < (((e3Groups 2)[0]'hm)[2]'hj).length := by
    show (4 : ℕ) < 14
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 2) (i := 4) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 2, 4]` leaf,
with value `114`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_four_t2
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 2, 4] =
      some (WTree.node 0 (some 114) []) :=
  e3Tree_atPath_zero_two_four_t2

end E3LeafZeroTwoFourT2Api

end Erdos592
