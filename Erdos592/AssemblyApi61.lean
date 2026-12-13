/-
Erdos592/AssemblyApi61.lean — leaf round 61 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneOneThirteenApi

/-- The leaf at `[1, 1, 13]` of tree `0` carries value `181` (round 61,
`r = 60`: `leafOffset` is 36, hence
`3 * (11 + 36 + 13) + 0 + 1 = 181`). -/
theorem e3Tree_atPath_one_one_thirteen :
    (e3Tree 0).atPath [1, 1, 13] =
      some (WTree.node 0 (some 181) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 1 < ((e3Groups 0)[1]'hm).length := by
    show (1 : ℕ) < 7
    decide
  have hi : 13 < (((e3Groups 0)[1]'hm)[1]'hj).length := by
    show (13 : ℕ) < 19
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 1) (i := 13) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 1, 13]` leaf,
with value `181`. -/
theorem bfsTripleInitial_trees_atPath_one_one_thirteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 1, 13] =
      some (WTree.node 0 (some 181) []) :=
  e3Tree_atPath_one_one_thirteen

end E3LeafOneOneThirteenApi

section E3LeafOneZeroThirteenApi

/-- The leaf at `[1, 0, 13]` of tree `1` carries value `182` (round 61,
`r = 60`: `leafOffset` is 36, hence
`3 * (11 + 36 + 13) + 1 + 1 = 182`). -/
theorem e3Tree_atPath_one_zero_thirteen_t1 :
    (e3Tree 1).atPath [1, 0, 13] =
      some (WTree.node 0 (some 182) []) := by
  have hm : 1 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 0 < ((e3Groups 1)[1]'hm).length := by
    show (0 : ℕ) < 6
    decide
  have hi : 13 < (((e3Groups 1)[1]'hm)[0]'hj).length := by
    show (13 : ℕ) < 17
    decide
  have hat := e3Tree_atPath_triple 1 (m := 1) (j := 0) (i := 13) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[1, 0, 13]` leaf,
with value `182`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_thirteen_t1
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [1, 0, 13] =
      some (WTree.node 0 (some 182) []) :=
  e3Tree_atPath_one_zero_thirteen_t1

end E3LeafOneZeroThirteenApi

section E3LeafZeroThreeThirteenApi

/-- The leaf at `[0, 3, 13]` of tree `2` carries value `183` (round 61,
`r = 60`: `leafOffset` is 36, hence
`3 * (11 + 36 + 13) + 2 + 1 = 183`). -/
theorem e3Tree_atPath_zero_three_thirteen :
    (e3Tree 2).atPath [0, 3, 13] =
      some (WTree.node 0 (some 183) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 3 < ((e3Groups 2)[0]'hm).length := by
    show (3 : ℕ) < 4
    decide
  have hi : 13 < (((e3Groups 2)[0]'hm)[3]'hj).length := by
    show (13 : ℕ) < 18
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 3) (i := 13) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 3, 13]` leaf,
with value `183`. -/
theorem bfsTripleInitial_trees_atPath_zero_three_thirteen
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 3, 13] =
      some (WTree.node 0 (some 183) []) :=
  e3Tree_atPath_zero_three_thirteen

end E3LeafZeroThreeThirteenApi

end Erdos592
