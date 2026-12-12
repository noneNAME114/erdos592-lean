/-
Erdos592/AssemblyApi53.lean — leaf round 53 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneOneFiveApi

/-- The leaf at `[1, 1, 5]` of tree `0` carries value `157` (round 53,
`r = 52`: `leafOffset` is 36, hence
`3 * (11 + 36 + 5) + 0 + 1 = 157`). -/
theorem e3Tree_atPath_one_one_five :
    (e3Tree 0).atPath [1, 1, 5] =
      some (WTree.node 0 (some 157) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 1 < ((e3Groups 0)[1]'hm).length := by
    show (1 : ℕ) < 7
    decide
  have hi : 5 < (((e3Groups 0)[1]'hm)[1]'hj).length := by
    show (5 : ℕ) < 19
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 1) (i := 5) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 1, 5]` leaf,
with value `157`. -/
theorem bfsTripleInitial_trees_atPath_one_one_five
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 1, 5] =
      some (WTree.node 0 (some 157) []) :=
  e3Tree_atPath_one_one_five

end E3LeafOneOneFiveApi

section E3LeafOneZeroFiveApi

/-- The leaf at `[1, 0, 5]` of tree `1` carries value `158` (round 53,
`r = 52`: `leafOffset` is 36, hence
`3 * (11 + 36 + 5) + 1 + 1 = 158`). -/
theorem e3Tree_atPath_one_zero_five_t1 :
    (e3Tree 1).atPath [1, 0, 5] =
      some (WTree.node 0 (some 158) []) := by
  have hm : 1 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 0 < ((e3Groups 1)[1]'hm).length := by
    show (0 : ℕ) < 6
    decide
  have hi : 5 < (((e3Groups 1)[1]'hm)[0]'hj).length := by
    show (5 : ℕ) < 17
    decide
  have hat := e3Tree_atPath_triple 1 (m := 1) (j := 0) (i := 5) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[1, 0, 5]` leaf,
with value `158`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_five_t1
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [1, 0, 5] =
      some (WTree.node 0 (some 158) []) :=
  e3Tree_atPath_one_zero_five_t1

end E3LeafOneZeroFiveApi

section E3LeafZeroThreeFiveApi

/-- The leaf at `[0, 3, 5]` of tree `2` carries value `159` (round 53,
`r = 52`: `leafOffset` is 36, hence
`3 * (11 + 36 + 5) + 2 + 1 = 159`). -/
theorem e3Tree_atPath_zero_three_five :
    (e3Tree 2).atPath [0, 3, 5] =
      some (WTree.node 0 (some 159) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 3 < ((e3Groups 2)[0]'hm).length := by
    show (3 : ℕ) < 4
    decide
  have hi : 5 < (((e3Groups 2)[0]'hm)[3]'hj).length := by
    show (5 : ℕ) < 18
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 3) (i := 5) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 3, 5]` leaf,
with value `159`. -/
theorem bfsTripleInitial_trees_atPath_zero_three_five
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 3, 5] =
      some (WTree.node 0 (some 159) []) :=
  e3Tree_atPath_zero_three_five

end E3LeafZeroThreeFiveApi

end Erdos592
