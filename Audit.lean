import Erdos592.Statement

-- Axiom audit for brick 0: the only proved declaration is the
-- equivalence of the two formulations of the partition relation.
-- Expected: exactly [propext, Classical.choice, Quot.sound].
#print axioms Erdos592.partitionRel_iff_partitionRelColoring
