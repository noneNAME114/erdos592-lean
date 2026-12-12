/-
Erdos592/AssemblyApi56.lean — leaf round 56 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneOneEightApi

/-- The leaf at `[1, 1, 8]` of tree `0` carries value `166` (round 56,
`r = 55`: `leafOffset` is 36, hence
`3 * (11 + 36 + 8) + 0 + 1 = 166`). -/
theorem e3Tree_atPath_one_one_eight :
    (e3Tree 0).atPath [1, 1, 8] =
      some (WTree.node 0 (some 166) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 1 < ((e3Groups 0)[1]'hm).length := by
    show (1 : ℕ) < 7
    decide
  have hi : 8 < (((e3Groups 0)[1]'hm)[1]'hj).length := by
    show (8 : ℕ) < 19
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 1) (i := 8) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 1, 8]` leaf,
with value `166`. -/
theorem bfsTripleInitial_trees_atPath_one_one_eight
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 1, 8] =
      some (WTree.node 0 (some 166) []) :=
  e3Tree_atPath_one_one_eight

end E3LeafOneOneEightApi

section E3LeafOneZeroEightApi

/-- The leaf at `[1, 0, 8]` of tree `1` carries value `167` (round 56,
`r = 55`: `leafOffset` is 36, hence
`3 * (11 + 36 + 8) + 1 + 1 = 167`). -/
theorem e3Tree_atPath_one_zero_eight_t1 :
    (e3Tree 1).atPath [1, 0, 8] =
      some (WTree.node 0 (some 167) []) := by
  have hm : 1 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 0 < ((e3Groups 1)[1]'hm).length := by
    show (0 : ℕ) < 6
    decide
  have hi : 8 < (((e3Groups 1)[1]'hm)[0]'hj).length := by
    show (8 : ℕ) < 17
    decide
  have hat := e3Tree_atPath_triple 1 (m := 1) (j := 0) (i := 8) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[1, 0, 8]` leaf,
with value `167`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_eight_t1
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [1, 0, 8] =
      some (WTree.node 0 (some 167) []) :=
  e3Tree_atPath_one_zero_eight_t1

end E3LeafOneZeroEightApi

section E3LeafZeroThreeEightApi

/-- The leaf at `[0, 3, 8]` of tree `2` carries value `168` (round 56,
`r = 55`: `leafOffset` is 36, hence
`3 * (11 + 36 + 8) + 2 + 1 = 168`). -/
theorem e3Tree_atPath_zero_three_eight :
    (e3Tree 2).atPath [0, 3, 8] =
      some (WTree.node 0 (some 168) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 3 < ((e3Groups 2)[0]'hm).length := by
    show (3 : ℕ) < 4
    decide
  have hi : 8 < (((e3Groups 2)[0]'hm)[3]'hj).length := by
    show (8 : ℕ) < 18
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 3) (i := 8) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 3, 8]` leaf,
with value `168`. -/
theorem bfsTripleInitial_trees_atPath_zero_three_eight
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 3, 8] =
      some (WTree.node 0 (some 168) []) :=
  e3Tree_atPath_zero_three_eight

end E3LeafZeroThreeEightApi

end Erdos592
