/-
Erdos592/AssemblyApi40.lean — leaf round 40 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneZeroSevenApi

/-- The leaf at `[1, 0, 7]` of tree `0` carries value `118` (round 40,
`r = 39`: `leafOffset` is 21, hence
`3 * (11 + 21 + 7) + 0 + 1 = 118`). -/
theorem e3Tree_atPath_one_zero_seven :
    (e3Tree 0).atPath [1, 0, 7] =
      some (WTree.node 0 (some 118) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 0 < ((e3Groups 0)[1]'hm).length := by
    show (0 : ℕ) < 7
    decide
  have hi : 7 < (((e3Groups 0)[1]'hm)[0]'hj).length := by
    show (7 : ℕ) < 15
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 0) (i := 7) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 0, 7]` leaf,
with value `118`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_seven
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 0, 7] =
      some (WTree.node 0 (some 118) []) :=
  e3Tree_atPath_one_zero_seven

end E3LeafOneZeroSevenApi

section E3LeafZeroTwoEightApi

/-- The leaf at `[0, 2, 8]` of tree `1` carries value `119` (round 40,
`r = 39`: `leafOffset` is 20, hence
`3 * (11 + 20 + 8) + 1 + 1 = 119`). -/
theorem e3Tree_atPath_zero_two_eight :
    (e3Tree 1).atPath [0, 2, 8] =
      some (WTree.node 0 (some 119) []) := by
  have hm : 0 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 2 < ((e3Groups 1)[0]'hm).length := by
    show (2 : ℕ) < 3
    decide
  have hi : 8 < (((e3Groups 1)[0]'hm)[2]'hj).length := by
    show (8 : ℕ) < 16
    decide
  have hat := e3Tree_atPath_triple 1 (m := 0) (j := 2) (i := 8) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[0, 2, 8]` leaf,
with value `119`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_eight
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [0, 2, 8] =
      some (WTree.node 0 (some 119) []) :=
  e3Tree_atPath_zero_two_eight

end E3LeafZeroTwoEightApi

section E3LeafZeroTwoSixT2Api

/-- The leaf at `[0, 2, 6]` of tree `2` carries value `120` (round 40,
`r = 39`: `leafOffset` is 22, hence
`3 * (11 + 22 + 6) + 2 + 1 = 120`). -/
theorem e3Tree_atPath_zero_two_six_t2 :
    (e3Tree 2).atPath [0, 2, 6] =
      some (WTree.node 0 (some 120) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 2 < ((e3Groups 2)[0]'hm).length := by
    show (2 : ℕ) < 4
    decide
  have hi : 6 < (((e3Groups 2)[0]'hm)[2]'hj).length := by
    show (6 : ℕ) < 14
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 2) (i := 6) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 2, 6]` leaf,
with value `120`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_six_t2
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 2, 6] =
      some (WTree.node 0 (some 120) []) :=
  e3Tree_atPath_zero_two_six_t2

end E3LeafZeroTwoSixT2Api

end Erdos592
