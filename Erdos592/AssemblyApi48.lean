/-
Erdos592/AssemblyApi48.lean — leaf round 48 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneOneZeroApi

/-- The leaf at `[1, 1, 0]` of tree `0` carries value `142` (round 48,
`r = 47`: `leafOffset` is 36, hence
`3 * (11 + 36 + 0) + 0 + 1 = 142`). -/
theorem e3Tree_atPath_one_one_zero :
    (e3Tree 0).atPath [1, 1, 0] =
      some (WTree.node 0 (some 142) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 1 < ((e3Groups 0)[1]'hm).length := by
    show (1 : ℕ) < 7
    decide
  have hi : 0 < (((e3Groups 0)[1]'hm)[1]'hj).length := by
    show (0 : ℕ) < 19
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 1) (i := 0) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 1, 0]` leaf,
with value `142`. -/
theorem bfsTripleInitial_trees_atPath_one_one_zero
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 1, 0] =
      some (WTree.node 0 (some 142) []) :=
  e3Tree_atPath_one_one_zero

end E3LeafOneOneZeroApi

section E3LeafOneZeroZeroApi

/-- The leaf at `[1, 0, 0]` of tree `1` carries value `143` (round 48,
`r = 47`: `leafOffset` is 36, hence
`3 * (11 + 36 + 0) + 1 + 1 = 143`). -/
theorem e3Tree_atPath_one_zero_zero_t1 :
    (e3Tree 1).atPath [1, 0, 0] =
      some (WTree.node 0 (some 143) []) := by
  have hm : 1 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 0 < ((e3Groups 1)[1]'hm).length := by
    show (0 : ℕ) < 6
    decide
  have hi : 0 < (((e3Groups 1)[1]'hm)[0]'hj).length := by
    show (0 : ℕ) < 17
    decide
  have hat := e3Tree_atPath_triple 1 (m := 1) (j := 0) (i := 0) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[1, 0, 0]` leaf,
with value `143`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_zero_t1
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [1, 0, 0] =
      some (WTree.node 0 (some 143) []) :=
  e3Tree_atPath_one_zero_zero_t1

end E3LeafOneZeroZeroApi

section E3LeafZeroThreeZeroApi

/-- The leaf at `[0, 3, 0]` of tree `2` carries value `144` (round 48,
`r = 47`: `leafOffset` is 36, hence
`3 * (11 + 36 + 0) + 2 + 1 = 144`). -/
theorem e3Tree_atPath_zero_three_zero :
    (e3Tree 2).atPath [0, 3, 0] =
      some (WTree.node 0 (some 144) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 3 < ((e3Groups 2)[0]'hm).length := by
    show (3 : ℕ) < 4
    decide
  have hi : 0 < (((e3Groups 2)[0]'hm)[3]'hj).length := by
    show (0 : ℕ) < 18
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 3) (i := 0) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 3, 0]` leaf,
with value `144`. -/
theorem bfsTripleInitial_trees_atPath_zero_three_zero
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 3, 0] =
      some (WTree.node 0 (some 144) []) :=
  e3Tree_atPath_zero_three_zero

end E3LeafZeroThreeZeroApi

end Erdos592
