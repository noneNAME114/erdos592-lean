/-
Erdos592/AssemblyApi51.lean — leaf round 51 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneOneThreeApi

/-- The leaf at `[1, 1, 3]` of tree `0` carries value `151` (round 51,
`r = 50`: `leafOffset` is 36, hence
`3 * (11 + 36 + 3) + 0 + 1 = 151`). -/
theorem e3Tree_atPath_one_one_three :
    (e3Tree 0).atPath [1, 1, 3] =
      some (WTree.node 0 (some 151) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 1 < ((e3Groups 0)[1]'hm).length := by
    show (1 : ℕ) < 7
    decide
  have hi : 3 < (((e3Groups 0)[1]'hm)[1]'hj).length := by
    show (3 : ℕ) < 19
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 1) (i := 3) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 1, 3]` leaf,
with value `151`. -/
theorem bfsTripleInitial_trees_atPath_one_one_three
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 1, 3] =
      some (WTree.node 0 (some 151) []) :=
  e3Tree_atPath_one_one_three

end E3LeafOneOneThreeApi

section E3LeafOneZeroThreeApi

/-- The leaf at `[1, 0, 3]` of tree `1` carries value `152` (round 51,
`r = 50`: `leafOffset` is 36, hence
`3 * (11 + 36 + 3) + 1 + 1 = 152`). -/
theorem e3Tree_atPath_one_zero_three_t1 :
    (e3Tree 1).atPath [1, 0, 3] =
      some (WTree.node 0 (some 152) []) := by
  have hm : 1 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 0 < ((e3Groups 1)[1]'hm).length := by
    show (0 : ℕ) < 6
    decide
  have hi : 3 < (((e3Groups 1)[1]'hm)[0]'hj).length := by
    show (3 : ℕ) < 17
    decide
  have hat := e3Tree_atPath_triple 1 (m := 1) (j := 0) (i := 3) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[1, 0, 3]` leaf,
with value `152`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_three_t1
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [1, 0, 3] =
      some (WTree.node 0 (some 152) []) :=
  e3Tree_atPath_one_zero_three_t1

end E3LeafOneZeroThreeApi

section E3LeafZeroThreeThreeApi

/-- The leaf at `[0, 3, 3]` of tree `2` carries value `153` (round 51,
`r = 50`: `leafOffset` is 36, hence
`3 * (11 + 36 + 3) + 2 + 1 = 153`). -/
theorem e3Tree_atPath_zero_three_three :
    (e3Tree 2).atPath [0, 3, 3] =
      some (WTree.node 0 (some 153) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 3 < ((e3Groups 2)[0]'hm).length := by
    show (3 : ℕ) < 4
    decide
  have hi : 3 < (((e3Groups 2)[0]'hm)[3]'hj).length := by
    show (3 : ℕ) < 18
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 3) (i := 3) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 3, 3]` leaf,
with value `153`. -/
theorem bfsTripleInitial_trees_atPath_zero_three_three
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 3, 3] =
      some (WTree.node 0 (some 153) []) :=
  e3Tree_atPath_zero_three_three

end E3LeafZeroThreeThreeApi

end Erdos592
