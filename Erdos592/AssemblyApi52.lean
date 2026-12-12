/-
Erdos592/AssemblyApi52.lean — leaf round 52 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneOneFourApi

/-- The leaf at `[1, 1, 4]` of tree `0` carries value `154` (round 52,
`r = 51`: `leafOffset` is 36, hence
`3 * (11 + 36 + 4) + 0 + 1 = 154`). -/
theorem e3Tree_atPath_one_one_four :
    (e3Tree 0).atPath [1, 1, 4] =
      some (WTree.node 0 (some 154) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 1 < ((e3Groups 0)[1]'hm).length := by
    show (1 : ℕ) < 7
    decide
  have hi : 4 < (((e3Groups 0)[1]'hm)[1]'hj).length := by
    show (4 : ℕ) < 19
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 1) (i := 4) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 1, 4]` leaf,
with value `154`. -/
theorem bfsTripleInitial_trees_atPath_one_one_four
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 1, 4] =
      some (WTree.node 0 (some 154) []) :=
  e3Tree_atPath_one_one_four

end E3LeafOneOneFourApi

section E3LeafOneZeroFourApi

/-- The leaf at `[1, 0, 4]` of tree `1` carries value `155` (round 52,
`r = 51`: `leafOffset` is 36, hence
`3 * (11 + 36 + 4) + 1 + 1 = 155`). -/
theorem e3Tree_atPath_one_zero_four_t1 :
    (e3Tree 1).atPath [1, 0, 4] =
      some (WTree.node 0 (some 155) []) := by
  have hm : 1 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 0 < ((e3Groups 1)[1]'hm).length := by
    show (0 : ℕ) < 6
    decide
  have hi : 4 < (((e3Groups 1)[1]'hm)[0]'hj).length := by
    show (4 : ℕ) < 17
    decide
  have hat := e3Tree_atPath_triple 1 (m := 1) (j := 0) (i := 4) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[1, 0, 4]` leaf,
with value `155`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_four_t1
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [1, 0, 4] =
      some (WTree.node 0 (some 155) []) :=
  e3Tree_atPath_one_zero_four_t1

end E3LeafOneZeroFourApi

section E3LeafZeroThreeFourApi

/-- The leaf at `[0, 3, 4]` of tree `2` carries value `156` (round 52,
`r = 51`: `leafOffset` is 36, hence
`3 * (11 + 36 + 4) + 2 + 1 = 156`). -/
theorem e3Tree_atPath_zero_three_four :
    (e3Tree 2).atPath [0, 3, 4] =
      some (WTree.node 0 (some 156) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 3 < ((e3Groups 2)[0]'hm).length := by
    show (3 : ℕ) < 4
    decide
  have hi : 4 < (((e3Groups 2)[0]'hm)[3]'hj).length := by
    show (4 : ℕ) < 18
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 3) (i := 4) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 3, 4]` leaf,
with value `156`. -/
theorem bfsTripleInitial_trees_atPath_zero_three_four
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 3, 4] =
      some (WTree.node 0 (some 156) []) :=
  e3Tree_atPath_zero_three_four

end E3LeafZeroThreeFourApi

end Erdos592
