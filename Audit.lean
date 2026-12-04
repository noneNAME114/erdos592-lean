import Erdos592.Statement
import Erdos592.Basic
import Erdos592.InfiniteRamsey
import Erdos592.Bridge

-- Axiom audit for bricks 0 and 1: the equivalence of the two
-- formulations of the partition relation, the trivial positive cases
-- at `α = 0` and `α = 1`, the counting lemma, the failure of the
-- partition relation at every finite ordinal `n ≥ 2`, weak
-- monotonicity (a red `α`-set contains a red `β`-set for `β ≤ α`),
-- infinite Ramsey on `ℕ`, Chang's positive case `PartitionRel ω`,
-- and the bridge to the formal-conjectures encodings
-- (`OrdinalCardinalRamsey α α 3`,
-- `OrdinalMultiColorRamsey α α 3 1`, and `OrdinalRamsey α α 3`).
-- Expected: exactly [propext, Classical.choice, Quot.sound] for each.
#print axioms Erdos592.partitionRel_iff_partitionRelColoring
#print axioms Erdos592.partitionRel_zero
#print axioms Erdos592.partitionRel_one
#print axioms Erdos592.eq_univ_of_typeLT_eq_natCast
#print axioms Erdos592.not_partitionRel_of_natCast_two_le
#print axioms Erdos592.partitionRel_weak_mono
#print axioms Erdos592.nat_ramsey
#print axioms Erdos592.partitionRel_omega
#print axioms Erdos592.partitionRel_iff_ordinalCardinalRamsey
#print axioms Erdos592.partitionRel_iff_ordinalMultiColorRamsey_one
#print axioms Erdos592.typeLT_eq_of_card_eq
#print axioms Erdos592.card_eq_of_typeLT_eq
#print axioms Erdos592.typeLT_three_of_card_three
#print axioms Erdos592.card_three_of_typeLT_three
#print axioms Erdos592.partitionRel_iff_ordinalRamsey
