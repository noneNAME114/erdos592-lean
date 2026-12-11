/-
Erdos592/AssemblyApi43.lean — leaf round 43 Stage A API (frozen).
-/

import Erdos592.Assembly

open Ordinal Erdos592

namespace Erdos592
section E3LeafOneZeroTenApi

/-- The leaf at `[1, 0, 10]` of tree `0` carries value `127` (round 43,
`r = 42`: `leafOffset` is 21, hence
`3 * (11 + 21 + 10) + 0 + 1 = 127`). -/
theorem e3Tree_atPath_one_zero_ten :
    (e3Tree 0).atPath [1, 0, 10] =
      some (WTree.node 0 (some 127) []) := by
  have hm : 1 < (e3Groups 0).length := by
    rw [e3Groups_length 0 (by decide)]
    decide
  have hj : 0 < ((e3Groups 0)[1]'hm).length := by
    show (0 : ℕ) < 7
    decide
  have hi : 10 < (((e3Groups 0)[1]'hm)[0]'hj).length := by
    show (10 : ℕ) < 15
    decide
  have hat := e3Tree_atPath_triple 0 (m := 1) (j := 0) (i := 10) hm hj hi
  rw [hat]
  congr 1

/-- Tree `0` of the E3 initial state sits on its `[1, 0, 10]` leaf,
with value `127`. -/
theorem bfsTripleInitial_trees_atPath_one_zero_ten
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 0).region.tree.atPath [1, 0, 10] =
      some (WTree.node 0 (some 127) []) :=
  e3Tree_atPath_one_zero_ten

end E3LeafOneZeroTenApi

section E3LeafZeroTwoElevenApi

/-- The leaf at `[0, 2, 11]` of tree `1` carries value `128` (round 43,
`r = 42`: `leafOffset` is 20, hence
`3 * (11 + 20 + 11) + 1 + 1 = 128`). -/
theorem e3Tree_atPath_zero_two_eleven :
    (e3Tree 1).atPath [0, 2, 11] =
      some (WTree.node 0 (some 128) []) := by
  have hm : 0 < (e3Groups 1).length := by
    rw [e3Groups_length 1 (by decide)]
    decide
  have hj : 2 < ((e3Groups 1)[0]'hm).length := by
    show (2 : ℕ) < 3
    decide
  have hi : 11 < (((e3Groups 1)[0]'hm)[2]'hj).length := by
    show (11 : ℕ) < 16
    decide
  have hat := e3Tree_atPath_triple 1 (m := 0) (j := 2) (i := 11) hm hj hi
  rw [hat]
  congr 1

/-- Tree `1` of the E3 initial state sits on its `[0, 2, 11]` leaf,
with value `128`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_eleven
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 1).region.tree.atPath [0, 2, 11] =
      some (WTree.node 0 (some 128) []) :=
  e3Tree_atPath_zero_two_eleven

end E3LeafZeroTwoElevenApi

section E3LeafZeroTwoNineT2Api

/-- The leaf at `[0, 2, 9]` of tree `2` carries value `129` (round 43,
`r = 42`: `leafOffset` is 22, hence
`3 * (11 + 22 + 9) + 2 + 1 = 129`). -/
theorem e3Tree_atPath_zero_two_nine_t2 :
    (e3Tree 2).atPath [0, 2, 9] =
      some (WTree.node 0 (some 129) []) := by
  have hm : 0 < (e3Groups 2).length := by
    rw [e3Groups_length 2 (by decide)]
    decide
  have hj : 2 < ((e3Groups 2)[0]'hm).length := by
    show (2 : ℕ) < 4
    decide
  have hi : 9 < (((e3Groups 2)[0]'hm)[2]'hj).length := by
    show (9 : ℕ) < 14
    decide
  have hat := e3Tree_atPath_triple 2 (m := 0) (j := 2) (i := 9) hm hj hi
  rw [hat]
  congr 1

/-- Tree `2` of the E3 initial state sits on its `[0, 2, 9]` leaf,
with value `129`. -/
theorem bfsTripleInitial_trees_atPath_zero_two_nine_t2
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) :
    ((bfsTripleInitial fund hfund).trees 2).region.tree.atPath [0, 2, 9] =
      some (WTree.node 0 (some 129) []) :=
  e3Tree_atPath_zero_two_nine_t2

end E3LeafZeroTwoNineT2Api

end Erdos592
