/-
Erdos592/AssemblyApi60.lean — leaf round 60 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneOneTwelveApi

/-- The leaf at `[1, 1, 12]` of tree `0` carries value `178` (round 60,
`r = 59`: `leafOffset` is 36, hence
`3 * (11 + 36 + 12) + 0 + 1 = 178`). -/
theorem e3Tree_atPath_one_one_twelve :
    (e3Tree 0).atPath [1, 1, 12] =
      some (WTree.node 0 (some 178) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 1 < ((e3Groups 0)[1]'hm).length := by
    show (1 : ℕ) < 7
    decide
  have hi : 12 < (((e3Groups 0)[1]'hm)[1]'hj).length := by
    show (12 : ℕ) < 19
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 1) (i := 12) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 1, 12]` leaf,
with value `178`. -/
theorem bfsTripleInitial_trees_atPath_one_one_twelve
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 1, 12] =
      some (WTree.node 0 (some 178) []) :=
  e3Tree_atPath_one_one_twelve

end E3LeafOneOneTwelveApi

section E3LeafOneZeroTwelveApi

/-- The leaf at `[1, 0, 12]` of tree `1` carries value `179` (round 60,
`r = 59`: `leafOffset` is 36, hence
`3 * (11 + 36 + 12) + 1 + 1 = 179`). -/
theorem e3Tree_atPath_one_zero_twelve_t1 :
    (e3Tree 1).atPath [1, 0, 12] =
      some (WTree.node 0 (some 179) []) := by
  have hm : 1 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 0 < ((e3Groups 1)[1]'hm).length := by
    show (0 : ℕ) < 6
    decide
  have hi : 12 < (((e3Groups 1)[1]'hm)[0]'hj).length := by
    show (12 : ℕ) < 17
    decide
  have hat := e3Tree_atPath_triple 1 (m := 1) (j := 0) (i := 12) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[1, 0, 12]` leaf,
with value `179`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_twelve_t1
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [1, 0, 12] =
      some (WTree.node 0 (some 179) []) :=
  e3Tree_atPath_one_zero_twelve_t1

end E3LeafOneZeroTwelveApi

section E3LeafZeroThreeTwelveApi

/-- The leaf at `[0, 3, 12]` of tree `2` carries value `180` (round 60,
`r = 59`: `leafOffset` is 36, hence
`3 * (11 + 36 + 12) + 2 + 1 = 180`). -/
theorem e3Tree_atPath_zero_three_twelve :
    (e3Tree 2).atPath [0, 3, 12] =
      some (WTree.node 0 (some 180) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 3 < ((e3Groups 2)[0]'hm).length := by
    show (3 : ℕ) < 4
    decide
  have hi : 12 < (((e3Groups 2)[0]'hm)[3]'hj).length := by
    show (12 : ℕ) < 18
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 3) (i := 12) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 3, 12]` leaf,
with value `180`. -/
theorem bfsTripleInitial_trees_atPath_zero_three_twelve
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 3, 12] =
      some (WTree.node 0 (some 180) []) :=
  e3Tree_atPath_zero_three_twelve

end E3LeafZeroThreeTwelveApi

end Erdos592
