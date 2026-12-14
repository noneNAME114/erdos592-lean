import Erdos592.Statement
import Erdos592.Basic
import Erdos592.InfiniteRamsey
import Erdos592.Bridge
import Erdos592.WTree
import Erdos592.WOrder
import Erdos592.WOrderTotal
import Erdos592.WOrderType
import Erdos592.WOrderSucc
import Erdos592.WDelta
import Erdos592.WLex
import Erdos592.WGame
import Erdos592.Phi
import Erdos592.PlayLedger
import Erdos592.Completion
import Erdos592.GameIter
import Erdos592.Realize
import Erdos592.Assembly
import Erdos592.AssemblyEM
import Erdos592.AssemblyApi34
import Erdos592.AssemblyApi35
import Erdos592.AssemblyApi36
import Erdos592.AssemblyApi37
import Erdos592.AssemblyApi38
import Erdos592.AssemblyApi39
import Erdos592.AssemblyApi40
import Erdos592.AssemblyApi41
import Erdos592.AssemblyApi42
import Erdos592.AssemblyApi43
import Erdos592.AssemblyApi44
import Erdos592.AssemblyApi45
import Erdos592.AssemblyApi46
import Erdos592.AssemblyApi47
import Erdos592.AssemblyApi48
import Erdos592.AssemblyApi49
import Erdos592.AssemblyApi50
import Erdos592.AssemblyApi51
import Erdos592.AssemblyApi52
import Erdos592.AssemblyApi53
import Erdos592.AssemblyApi54
import Erdos592.AssemblyApi55
import Erdos592.AssemblyApi56
import Erdos592.AssemblyApi57
import Erdos592.AssemblyApi58
import Erdos592.AssemblyApi59
import Erdos592.AssemblyApi60
import Erdos592.AssemblyApi61
import Erdos592.AssemblyApi62
import Erdos592.AssemblyApi63
import Erdos592.AssemblyBfsOrder
import Erdos592.AssemblyBfsOrderLeaf
import Erdos592.AssemblyBfsOrderLeaf2
import Erdos592.AssemblyBfsOrderLeaf3
import Erdos592.AssemblyBfsOrderLeaf4
import Erdos592.AssemblyBfsOrderLeaf5
import Erdos592.AssemblyBfsOrderLeaf6
import Erdos592.AssemblyBfsOrderLeaf7
import Erdos592.AssemblyBfsOrderLeaf8
import Erdos592.AssemblyBfsOrderTemplate
import Erdos592.AssemblyBfsOrderLeaf9
import Erdos592.AssemblyBfsOrderLeaf10
import Erdos592.AssemblyBfsOrderLeaf11
import Erdos592.AssemblyBfsOrderLeaf12
import Erdos592.AssemblyBfsOrderLeaf13
import Erdos592.AssemblyBfsOrderLeaf14
import Erdos592.AssemblyBfsOrderLeaf15
import Erdos592.AssemblyBfsOrderLeaf16
import Erdos592.AssemblyBfsOrderLeaf17
import Erdos592.AssemblyBfsOrderLeaf18
import Erdos592.AssemblyBfsOrderLeaf19
import Erdos592.AssemblyBfsOrderLeaf20
import Erdos592.AssemblyBfsOrderLeaf21
import Erdos592.AssemblyBfsOrderLeaf22
import Erdos592.AssemblyBfsOrderLeaf23
import Erdos592.AssemblyBfsOrderLeaf24
import Erdos592.AssemblyBfsOrderLeaf25
import Erdos592.AssemblyBfsOrderLeaf26
import Erdos592.AssemblyBfsOrderLeaf27
import Erdos592.AssemblyBfsOrderLeaf28
import Erdos592.AssemblyBfsOrderLeaf29
import Erdos592.AssemblyBfsOrderLeaf30
import Erdos592.AssemblyBfsOrderLeaf31
import Erdos592.AssemblyBfsOrderLeaf32
import Erdos592.AssemblyBfsOrderLeaf33
import Erdos592.AssemblyBfsOrderLeaf34
import Erdos592.AssemblyBfsOrderLeaf35
import Erdos592.AssemblyBfsOrderLeaf36
import Erdos592.AssemblyBfsOrderLeaf37
import Erdos592.AssemblyBfsOrderLeaf38
import Erdos592.AssemblySteps
import Erdos592.AssemblyRounds
import Erdos592.AssemblyRounds2
import Erdos592.AssemblyRounds3
import Erdos592.AssemblyRounds4
import Erdos592.AssemblyRounds5
import Erdos592.AssemblyRounds6
import Erdos592.AssemblyRounds7
import Erdos592.AssemblyRounds8
import Erdos592.AssemblyRounds9
import Erdos592.AssemblyRounds10
import Erdos592.AssemblyRounds11
import Erdos592.AssemblyRounds12
import Erdos592.AssemblyRounds13
import Erdos592.AssemblyRounds14
import Erdos592.AssemblyRounds15
import Erdos592.AssemblyRounds16
import Erdos592.AssemblyRounds17
import Erdos592.AssemblyRounds18
import Erdos592.AssemblyRounds19
import Erdos592.AssemblyRounds20
import Erdos592.AssemblyRounds21
import Erdos592.AssemblyRounds22
import Erdos592.AssemblyRounds23
import Erdos592.AssemblyRounds24
import Erdos592.AssemblyRounds25
import Erdos592.AssemblyRounds26
import Erdos592.AssemblyRounds27
import Erdos592.AssemblyRounds28
import Erdos592.AssemblyRounds29
import Erdos592.AssemblyRounds30
import Erdos592.AssemblyRounds31
import Erdos592.AssemblyRounds32
import Erdos592.AssemblyRounds33
import Erdos592.Dichotomy

-- Axiom audit for bricks 0 and 1: the equivalence of the two
-- formulations of the partition relation, the trivial positive cases
-- at `α = 0` and `α = 1`, the counting lemma, the failure of the
-- partition relation at every finite ordinal `n ≥ 2`, weak
-- monotonicity (a red `α`-set contains a red `β`-set for `β ≤ α`),
-- infinite Ramsey on `ℕ`, Chang's positive case `PartitionRel ω`,
-- and the bridge to the formal-conjectures encodings
-- (`OrdinalCardinalRamsey α α 3`,
-- `OrdinalMultiColorRamsey α α 3 1`, and `OrdinalRamsey α α 3`), and the
-- brick-2 `W_γ` tree API: the case analysis on `IsWTree`, the three
-- inversion lemmas (`W_0`, `W_{γ+1}`, limit `W_γ`), the subtree lemma
-- (`T_x ∈ W_{α_x}`), the `W_0` characterisation, `Seq` of a `W_0` tree,
-- and the terminal-count lemma; and the brick-2 `W_γ` order: the
-- lexicographic-list lemmas (`ListLex` irreflexivity, transitivity,
-- trichotomy) and their membership-restricted variants, the case
-- analysis of `WLT` at γ = 0, γ = ζ + 1 and limit γ, the strict total
-- order on `W_0`, and the strict total order on general `W_γ`
-- (irreflexivity, transitivity, totality by transfinite induction,
-- packaged as a `LinearOrder` on `{T // MemW fund γ T}`); and the
-- brick-2 order type: well-foundedness of `WLT` (by transfinite
-- induction on `γ`, via length-first-then-lex on successor lists and
-- `Sigma.Lex` at limits), the `IsWellOrder` instance, the order type
-- `ot(W_γ)`, the order isomorphism `W_0 ≃o ULift ℕ`, and
-- `ot(W_0) = ω`.
-- Expected: exactly [propext, Classical.choice, Quot.sound] for each.
-- Brick 2, order-type formula (tenth chunk): the absorption law for
-- powers of `ω`, continuity of `ω ^ ·` along a strictly monotone
-- `ℕ`-sequence, the rung-`0` initial segment, the telescoping of the
-- finite rung initial segments onto the top rung, cofinality of the
-- lifted ladder, and the assembled formula
-- `ot(W_γ) = ω ^ (ω ^ γ)` (transfinite induction: `otW_zero`,
-- `otW_succ`, and the limit formula). Expected: exactly
-- [propext, Classical.choice, Quot.sound] for each.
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
#print axioms Erdos592.isWTree_root_label
#print axioms Erdos592.isWTree_cases
#print axioms Erdos592.isWTree_zero
#print axioms Erdos592.isWTree_succ
#print axioms Erdos592.isWTree_lim
#print axioms Erdos592.terminals_sublist_of_mem_children
#print axioms Erdos592.memW_child
#print axioms Erdos592.memW_zero
#print axioms Erdos592.memW_zero_iff
#print axioms Erdos592.seq_zero
#print axioms Erdos592.seq_card_eq_terminals_length
#print axioms Erdos592.memW_succ
#print axioms Erdos592.mem_WSetH
#print axioms Erdos592.listLex_irrefl
#print axioms Erdos592.listLex_trans
#print axioms Erdos592.listLex_trichotomy
#print axioms Erdos592.wlt_root_label
#print axioms Erdos592.wlt_cases
#print axioms Erdos592.wlt_leaf_iff
#print axioms Erdos592.wlt_succ_iff
#print axioms Erdos592.wlt_lim_iff
#print axioms Erdos592.wlt_zero_irrefl
#print axioms Erdos592.wlt_zero_trans
#print axioms Erdos592.wlt_zero_total
#print axioms Erdos592.listLex_irrefl_mem
#print axioms Erdos592.listLex_trans_mem
#print axioms Erdos592.listLex_trichotomy_mem
#print axioms Erdos592.wlt_irrefl
#print axioms Erdos592.wlt_trans
#print axioms Erdos592.wlt_total
#print axioms Erdos592.wltLinearOrder
#print axioms Erdos592.listLex_cons_iff
#print axioms Erdos592.listLex_head_iff
#print axioms Erdos592.listLex_map
#print axioms Erdos592.sigmaLex_wf
#print axioms Erdos592.eqRec_list_fst
#print axioms Erdos592.listLex_wf_fixed
#print axioms Erdos592.listLengthLex_wf
#print axioms Erdos592.wlt_wf
#print axioms Erdos592.wlt_isWellOrder
#print axioms Erdos592.otW
#print axioms Erdos592.zeroOrderIso
#print axioms Erdos592.otW_zero
#print axioms Erdos592.wtree_induction
#print axioms Erdos592.relabelTerminals
#print axioms Erdos592.relabelTerminals_label
#print axioms Erdos592.relabelTerminals_delta
#print axioms Erdos592.relabelTerminals_children
#print axioms Erdos592.relabelTerminals_terminals
#print axioms Erdos592.relabelTerminals_isWTree
#print axioms Erdos592.pairwise_map_of
#print axioms Erdos592.relabelTerminals_memW_of
#print axioms Erdos592.list_map_eq_of_injOn
#print axioms Erdos592.listLex_map_iff_of
#print axioms Erdos592.relabelTerminals_inj_of
#print axioms Erdos592.relabelTerminals_wlt_of
#print axioms Erdos592.list_map_id_of
#print axioms Erdos592.relabelTerminals_comp_of
#print axioms Erdos592.maxTerm
#print axioms Erdos592.le_foldr_max
#print axioms Erdos592.le_maxTerm
#print axioms Erdos592.terminals_nonempty
#print axioms Erdos592.listLex_singleton
#print axioms Erdos592.listLex_append_singleton
#print axioms Erdos592.V
#print axioms Erdos592.vLinearOrder
#print axioms Erdos592.vIsWellOrder
#print axioms Erdos592.otV
#print axioms Erdos592.splitLast_joinLast
#print axioms Erdos592.joinLast_splitLast
#print axioms Erdos592.wlt_iff_splitLast
#print axioms Erdos592.vSuccOrderIso
#print axioms Erdos592.otV_one
#print axioms Erdos592.otV_succ
#print axioms Erdos592.otV_pow
#print axioms Erdos592.exists_wlt_pair
#print axioms Erdos592.one_lt_otW
#print axioms Erdos592.Wle
#print axioms Erdos592.wleIsWellOrder
#print axioms Erdos592.otWle
#print axioms Erdos592.otV_zero
#print axioms Erdos592.otWle_zero
#print axioms Erdos592.wlt_succ_iff'
#print axioms Erdos592.wlt_of_length_lt
#print axioms Erdos592.not_wlt_of_length_lt
#print axioms Erdos592.wlt_iff_of_length_eq
#print axioms Erdos592.sumLex_inl_iff
#print axioms Erdos592.sumLex_inr_iff
#print axioms Erdos592.otWle_succ
#print axioms Erdos592.otV_le_otWle
#print axioms Erdos592.otWle_le_pow_succ
#print axioms Erdos592.typein_le_otWle
#print axioms Erdos592.otWle_le_otW
#print axioms Erdos592.otWle_lt_succ
#print axioms Erdos592.otW_eq_iSup_otWle
#print axioms Erdos592.iSup_otWle_eq_opow
#print axioms Erdos592.otW_succ
#print axioms Erdos592.limV
#print axioms Erdos592.limV_child
#print axioms Erdos592.memW_node_lim
#print axioms Erdos592.limVChild
#print axioms Erdos592.limVChild_spec
#print axioms Erdos592.limVMk
#print axioms Erdos592.limVIsWellOrder
#print axioms Erdos592.otLimV
#print axioms Erdos592.limV_relIso
#print axioms Erdos592.otLimV_eq
#print axioms Erdos592.wlt_lim_of_label_lt
#print axioms Erdos592.not_wlt_lim_of_label_lt
#print axioms Erdos592.WlimLe
#print axioms Erdos592.wlimLeIsWellOrder
#print axioms Erdos592.otWlimLe
#print axioms Erdos592.otWlimLe_succ
#print axioms Erdos592.otWlimLe_mono
#print axioms Erdos592.otWlimLe_lt_succ
#print axioms Erdos592.typein_le_otWlimLe
#print axioms Erdos592.otWlimLe_le_otW
#print axioms Erdos592.otW_eq_iSup_otWlimLe
#print axioms Erdos592.add_opow_omega_eq_of_lt
#print axioms Erdos592.iSup_omega_opow_of_strictMono
#print axioms Erdos592.wlimLe_zero_relIso
#print axioms Erdos592.otWlimLe_zero
#print axioms Erdos592.otWlimLe_eq_otW_of_forall
#print axioms Erdos592.iSup_lift_of_cofinal
#print axioms Erdos592.otW_eq_opow_opow
#print axioms Erdos592.otW_three

-- Brick 3, part 1: convex partitions of `Seq T`, the `X`-values, the
-- subtree relation and `G`-membership, splitting nodes, the successor
-- `Δ`-labels, and the uniform `Δ`-label / `Full` definitions.
-- Expected: exactly [propext, Classical.choice, Quot.sound] for each.
#print axioms Erdos592.IsConvexPartition
#print axioms Erdos592.IsConvexPartition.subset
#print axioms Erdos592.IsConvexPartition.exists_class
#print axioms Erdos592.IsConvexPartition.exists_unique_class
#print axioms Erdos592.isClassMax
#print axioms Erdos592.Xvals
#print axioms Erdos592.mem_Xvals_iff
#print axioms Erdos592.Xvals_subset
#print axioms Erdos592.max'_not_mem_Xvals
#print axioms Erdos592.IsSubtreeOf
#print axioms Erdos592.IsSubtreeOf.child_mem
#print axioms Erdos592.IsSubtreeOf.trans
#print axioms Erdos592.seq_subset_of_mem_children
#print axioms Erdos592.IsSubtreeOf.seq_subset
#print axioms Erdos592.IsStrictSubtree
#print axioms Erdos592.IsStrictSubtree.isSubtreeOf
#print axioms Erdos592.WTree.nnodes
#print axioms Erdos592.nnodes_lt_of_mem_children
#print axioms Erdos592.nnodes_le_of_isSubtreeOf
#print axioms Erdos592.isStrictSubtree_of_mem_children_of_isSubtreeOf
#print axioms Erdos592.Gmem
#print axioms Erdos592.gmem_iff
#print axioms Erdos592.Gmem_of_mem_children
#print axioms Erdos592.exists_Gmem_child_of_Gmem
#print axioms Erdos592.Gmem_leaf_iff
#print axioms Erdos592.Gmem_node_iff
#print axioms Erdos592.IsSplitting
#print axioms Erdos592.isSplitting_iff
#print axioms Erdos592.IsSplitting.gmem
#print axioms Erdos592.IsSplitting.two_le_children_length
#print axioms Erdos592.isSplitting_label_succ
#print axioms Erdos592.succDelta
#print axioms Erdos592.mem_succDelta_iff
#print axioms Erdos592.last_mem_succDelta
#print axioms Erdos592.succDelta_max
#print axioms Erdos592.mem_succDelta_of_Gmem_child
#print axioms Erdos592.Gmem_child_of_mem_succDelta
#print axioms Erdos592.deltaSet
#print axioms Erdos592.mem_deltaSet_iff
#print axioms Erdos592.deltaLabel
#print axioms Erdos592.deltaLabel_of_label_zero
#print axioms Erdos592.deltaLabel_of_label_succ
#print axioms Erdos592.deltaLabel_of_label_lim
#print axioms Erdos592.deltaLabel_leaf
#print axioms Erdos592.FullSet
#print axioms Erdos592.mem_FullSet_iff
#print axioms Erdos592.deltaLabel_subset_FullSet

-- Brick 3, part 2: the lexicographic order `<_lex` on the nodes of a
-- tree (ancestor-first, child order across subtrees; on terminal nodes
-- the order of the terminal values), the `good` partitions (conditions
-- i–iii), and the reconstruction propositions: at a successor node the
-- `G`-successors are the `Δ`-indices other than the terminal index, and
-- at a limit node `δ_x` is `Δ_x` minus the ladder positions of the
-- unique successor.
-- Expected: exactly [propext, Classical.choice, Quot.sound] for each.
#print axioms Erdos592.LexLt
#print axioms Erdos592.lexLt_isSubtreeOf_left
#print axioms Erdos592.lexLt_isSubtreeOf_right
#print axioms Erdos592.lexLt_of_isStrictSubtree
#print axioms Erdos592.lexLt_child
#print axioms Erdos592.lexLt_split
#print axioms Erdos592.isSubtreeOf_leaf
#print axioms Erdos592.mem_terminals_of_isSubtreeOf_leaf
#print axioms Erdos592.pairwise_terminals_of_mem_children
#print axioms Erdos592.terminals_lt_of_child_index
#print axioms Erdos592.terminals_lt_of_child_index'
#print axioms Erdos592.lexLt_leaf_terminal_lt
#print axioms Erdos592.IsGood
#print axioms Erdos592.IsGoodPartition
#print axioms Erdos592.isGoodPartition_iff
#print axioms Erdos592.good_succ_Gmem_iff
#print axioms Erdos592.good_lim_deltaSet_eq
#print axioms Erdos592.good_lim_deltaSet_eq_of_strictMono

-- Brick 3, part 3 (first half): finiteness of `δ_x(D)` under a
-- strictly monotone ladder — the gap of a label is unique
-- (`gap_unique`), the subtrees of a finite tree are finitely many
-- (`finite_isSubtreeOf`), hence `δ_x(D)` is finite
-- (`deltaSet_finite`). Cofinality is not needed for finiteness.
-- Expected: exactly [propext, Classical.choice, Quot.sound] for each.
#print axioms Erdos592.gap_unique
#print axioms Erdos592.finite_isSubtreeOf
#print axioms Erdos592.deltaSet_finite

-- Brick 3, part 3 (second half): `G` determines `D` — two convex
-- partitions of the same finite set with the same `X`-values are
-- equal. The classes are determined by their maxima
-- (`isClassMax_iff`: class maxima are exactly `X`-values plus the
-- largest element of `S`; `no_classMax_between`: no class maximum
-- lies strictly between a point of a class and its maximum;
-- `class_subset_of_shared_max`: classes sharing a maximum coincide
-- one way, applied both ways in `convexPartition_eq_of_Xvals_eq`).
-- Expected: exactly [propext, Classical.choice, Quot.sound] for each.
#print axioms Erdos592.no_classMax_between
#print axioms Erdos592.isClassMax_iff
#print axioms Erdos592.class_subset_of_shared_max
#print axioms Erdos592.convexPartition_eq_of_Xvals_eq

-- Brick 4, part 1: the simultaneous game frame — the Architect move forms
-- and the cardinality rule (`prescribedCard`), the demand trichotomy
-- (J0/J1/J2, `demandForm` and its `iff` lemmas), `H`-big plays
-- (`IsHBig`, maxima strictly increase, appending a fresh round preserves
-- `H`-bigness), the round cardinality rule, and simultaneous labels with
-- a common maximum (C1′), including the combinatorial core of the
-- one-step construction (`exists_simLabel_of_cards`: prescribed
-- cardinalities, a fresh common maximum, fresh non-maximum values in
-- separated blocks, and forced subsets realised in relative order).
-- Expected: exactly [propext, Classical.choice, Quot.sound] for each.
#print axioms Erdos592.demandForm_eq_J1_iff
#print axioms Erdos592.demandForm_eq_J0_iff
#print axioms Erdos592.demandForm_eq_J2_iff
#print axioms Erdos592.demandForm_cases
#print axioms Erdos592.prescribedCard_pos
#print axioms Erdos592.prescribedCard_arch
#print axioms Erdos592.prescribedCard_silent_succ
#print axioms Erdos592.prescribedCard_silent_nonsucc
#print axioms Erdos592.isHBig_nil
#print axioms Erdos592.isHBig_singleton
#print axioms Erdos592.isHBig_append
#print axioms Erdos592.isHBig_max'_lt_of_cons
#print axioms Erdos592.GameRound.card_eq_of_movesArch
#print axioms Erdos592.GameRound.card_eq_of_silent_succ
#print axioms Erdos592.GameRound.card_eq_of_silent_nonsucc
#print axioms Erdos592.GameRound.card_pos
#print axioms Erdos592.GamePlay.isHBig_snoc
#print axioms Erdos592.SimLabel
#print axioms Erdos592.SimLabel.commonMax_mem_i
#print axioms Erdos592.SimLabel.commonMax_mem_j
#print axioms Erdos592.SimLabel.le_commonMax_i
#print axioms Erdos592.SimLabel.le_commonMax_j
#print axioms Erdos592.SimLabel.union_max
#print axioms Erdos592.SimLabel.terminal
#print axioms Erdos592.SimLabel.leafLabel
#print axioms Erdos592.SimLabel.leafLabel_i
#print axioms Erdos592.SimLabel.leafLabel_j
#print axioms Erdos592.SimLabel.leafLabel_commonMax
#print axioms Erdos592.stepLabelI_card
#print axioms Erdos592.stepLabelI_max'
#print axioms Erdos592.stepLabelI_mem
#print axioms Erdos592.stepLabelI_fresh
#print axioms Erdos592.stepLabelJ_card
#print axioms Erdos592.stepLabelJ_max'
#print axioms Erdos592.stepLabelJ_mem
#print axioms Erdos592.stepLabelJ_fresh
#print axioms Erdos592.stepLabels_separate
#print axioms Erdos592.stepLabelI_forced
#print axioms Erdos592.stepLabelJ_forced
#print axioms Erdos592.exists_simLabel_of_cards
#print axioms Erdos592.FocusData
#print axioms Erdos592.GameState.ofBool_eq_archMoves_iff
#print axioms Erdos592.GameState.ofBool_eq_silent_iff
#print axioms Erdos592.FocusData.boundA_add_one
#print axioms Erdos592.FocusData.boundB_add_one
#print axioms Erdos592.FocusData.demand_eq_J1_iff
#print axioms Erdos592.FocusData.demand_eq_J0_iff
#print axioms Erdos592.FocusData.demand_eq_J2_iff
#print axioms Erdos592.FocusData.demand_cases
#print axioms Erdos592.FocusData.declCount_le_two
#print axioms Erdos592.FocusData.reservation_le
#print axioms Erdos592.exists_strictMono_map_of_card_eq
#print axioms Erdos592.exists_simLabel_realizing_forced
#print axioms Erdos592.FocusStep
#print axioms Erdos592.FocusStep.IsLegal
#print axioms Erdos592.exists_legal_focusStep
#print axioms Erdos592.PartialPlay
#print axioms Erdos592.PartialPlay.commonMax_eq
#print axioms Erdos592.PosLt
#print axioms Erdos592.posLt_ne
#print axioms Erdos592.posLt_irrefl
#print axioms Erdos592.posLt_trans
#print axioms Erdos592.posLt_trichotomy
#print axioms Erdos592.posLt_of_strictPrefix
#print axioms Erdos592.posLt_append_cons_of_lt
#print axioms Erdos592.exists_min_of_trichotomy
#print axioms Erdos592.exists_lexMin
#print axioms Erdos592.exists_lexMax
#print axioms Erdos592.isPrefix_total_of_isPrefix
#print axioms Erdos592.BuildState
#print axioms Erdos592.BuildState.PrefixClosed
#print axioms Erdos592.BuildState.ChildrenInitial
#print axioms Erdos592.BuildState.ChainInv
#print axioms Erdos592.exists_missing_slot
#print axioms Erdos592.BuildState.nextSlot
#print axioms Erdos592.BuildState.nextSlot_not_mem
#print axioms Erdos592.BuildState.nextSlot_mem_of_lt
#print axioms Erdos592.BuildState.lt_nextSlot_of_mem
#print axioms Erdos592.BuildState.pending
#print axioms Erdos592.BuildState.mem_pending
#print axioms Erdos592.BuildState.IsDesignated
#print axioms Erdos592.BuildState.exists_designated
#print axioms Erdos592.BuildState.designated_unique
#print axioms Erdos592.BuildState.posAncestors
#print axioms Erdos592.BuildState.mem_posAncestors
#print axioms Erdos592.BuildState.exists_deepest_posAncestor
#print axioms Erdos592.BuildState.designated_of_last_pos
#print axioms Erdos592.BuildState.designated_of_deepest
#print axioms Erdos592.Prescription
#print axioms Erdos592.Prescription.QFeasible
#print axioms Erdos592.Prescription.qfeasible
#print axioms Erdos592.Prescription.settle
#print axioms Erdos592.Prescription.settle_slots_card
#print axioms Erdos592.Prescription.filter_demands_eq_erase_of_hit
#print axioms Erdos592.Prescription.settle_demands_card_of_hit
#print axioms Erdos592.Prescription.demands_lt_slots_of_unhit
#print axioms Erdos592.Prescription.settle_preserves_q
#print axioms Erdos592.FocusData.newPrescription
#print axioms Erdos592.FocusData.newPrescription_qfeasible
#print axioms Erdos592.FocusStep.Exact
#print axioms Erdos592.FocusStep.exact_of_legal
#print axioms Erdos592.FocusStep.no_old_values
#print axioms Erdos592.StrongPlay
#print axioms Erdos592.StrongPlay.E
#print axioms Erdos592.StrongPlay.Q
#print axioms Erdos592.StrongPlay.StrongInvariant
#print axioms Erdos592.StrongPlay.empty
#print axioms Erdos592.StrongPlay.empty_strongInvariant
#print axioms Erdos592.StrongPlay.extend
#print axioms Erdos592.StrongPlay.extend_preserves
#print axioms Erdos592.StrongPlay.extendLeaf
#print axioms Erdos592.StrongPlay.extendLeaf_preserves
#print axioms Erdos592.strongPlay_step
#print axioms Erdos592.pairIdx
#print axioms Erdos592.pairIdx_symm
#print axioms Erdos592.pairIdx_zero_one
#print axioms Erdos592.pairIdx_zero_two
#print axioms Erdos592.pairIdx_one_two
#print axioms Erdos592.FocusStep.roundI
#print axioms Erdos592.FocusStep.roundJ
#print axioms Erdos592.FocusStep.roundI_fresh
#print axioms Erdos592.FocusStep.roundJ_fresh
#print axioms Erdos592.leafRound
#print axioms Erdos592.leafRound_fresh
#print axioms Erdos592.PartialPlay.Bounded
#print axioms Erdos592.PartialPlay.bounded_empty
#print axioms Erdos592.PartialPlay.appendRound
#print axioms Erdos592.PartialPlay.appendRound_nodes
#print axioms Erdos592.PartialPlay.appendRound_plays_self
#print axioms Erdos592.PartialPlay.appendRound_plays_of_ne
#print axioms Erdos592.PartialPlay.appendRound_bounded
#print axioms Erdos592.treeGamePair
#print axioms Erdos592.treeGamePair_ne
#print axioms Erdos592.treeGamePair_covers
#print axioms Erdos592.pairIdx_mem_of_ne
#print axioms Erdos592.PartialPlay.appendTwoRounds
#print axioms Erdos592.PartialPlay.appendTwoRounds_nodes
#print axioms Erdos592.PartialPlay.appendTwoRounds_plays_self₁
#print axioms Erdos592.PartialPlay.appendTwoRounds_plays_self₂
#print axioms Erdos592.PartialPlay.appendTwoRounds_plays_of_ne
#print axioms Erdos592.PartialPlay.appendTwoRounds_bounded
#print axioms Erdos592.StrongPlay.PlayBounded
#print axioms Erdos592.StrongPlay.playBounded_empty
#print axioms Erdos592.dm_lt_of_oneStep
#print axioms Erdos592.dm_lt_of_erase_add
#print axioms Erdos592.dm_add_right
#print axioms Erdos592.dm_add_left
#print axioms Erdos592.dm_wellFounded
#print axioms Erdos592.no_descending_chain_of_acc
#print axioms Erdos592.dm_no_descending_chain
#print axioms Erdos592.phiOf
#print axioms Erdos592.phiOf_zero
#print axioms Erdos592.phiOf_add
#print axioms Erdos592.phiOf_singleton
#print axioms Erdos592.phiOf_cons
#print axioms Erdos592.phiOf_erase_succ
#print axioms Erdos592.mem_phiOf_of_mem
#print axioms Erdos592.stepLedger
#print axioms Erdos592.phiOf_stepLedger
#print axioms Erdos592.phi_step_decrease
#print axioms Erdos592.phi_count_step_self
#print axioms Erdos592.phi_count_step_new
#print axioms Erdos592.phi_count_step_other
#print axioms Erdos592.phiOf_eq_zero_iff
#print axioms Erdos592.phi_no_infinite_chain
#print axioms Erdos592.countVec3
#print axioms Erdos592.countVecLT
#print axioms Erdos592.Supported3
#print axioms Erdos592.filter_split
#print axioms Erdos592.filter_gt_eq_of_count_eq
#print axioms Erdos592.dm_lt_of_count_lt_of_count_eq_above
#print axioms Erdos592.exists_count_lt_of_dm
#print axioms Erdos592.ord_natCast_lt
#print axioms Erdos592.ord_le_three_cases
#print axioms Erdos592.count_eq_above_of_supported
#print axioms Erdos592.ord_small_lt
#print axioms Erdos592.dm_iff_countVecLT
#print axioms Erdos592.supported3_phiOf_stepLedger
#print axioms Erdos592.countVecLT_stepLedger
-- Brick 6, play ledger attachment (part 1): the Φ ledger read off a
-- partial play (`PlayState`, the ledger step and its Φ-account, strict
-- decrease, completeness, well-formedness, the γ=3 count-vector form)
-- and the accounting half of Lemma `lem:nested` (`reservedTargets`).
-- Expected: exactly [propext, Classical.choice, Quot.sound] for each,
-- or a subset, or no axioms.
#print axioms Erdos592.PlayState
#print axioms Erdos592.PlayState.ledger
#print axioms Erdos592.PlayState.phi
#print axioms Erdos592.PlayState.WF
#print axioms Erdos592.ledgerStep
#print axioms Erdos592.PlayState.step
#print axioms Erdos592.list_coe_append
#print axioms Erdos592.ledgerStep_coe
#print axioms Erdos592.PlayState.step_ledger
#print axioms Erdos592.PlayState.phi_step
#print axioms Erdos592.PlayState.phi_step_decrease
#print axioms Erdos592.PlayState.phi_count_step_self
#print axioms Erdos592.PlayState.phi_count_step_new
#print axioms Erdos592.PlayState.phi_count_step_other
#print axioms Erdos592.PlayState.phi_eq_zero_iff
#print axioms Erdos592.PlayState.mem_phi_of_mem
#print axioms Erdos592.PlayState.mem_step_entries
#print axioms Erdos592.PlayState.empty
#print axioms Erdos592.PlayState.phi_empty
#print axioms Erdos592.PlayState.step_wf
#print axioms Erdos592.PlayState.supported3_phi_step
#print axioms Erdos592.PlayState.countVecLT_step
#print axioms Erdos592.FocusData.reservedTargets
#print axioms Erdos592.FocusData.reservedTargets_card_le_declCount
#print axioms Erdos592.FocusData.reservation_le_targets
-- Brick 6 (part 2): the position-level half of Lemma `lem:nested`
-- (`childToward`, nested targets share one slot, ancestor-first
-- reservation, charged slots bounded by the declaration count), the (S5)
-- data attachment and the complete (EXT) at the state layer
-- (`WTree.atPath`, `DataTable`, `exists_step_at_designated`), and the
-- recovery bridge in its focus-data half (`FocusData.inducedLabel` and
-- the canonical step writing exactly it). Expected: exactly
-- [propext, Classical.choice, Quot.sound] for each, or a subset, or no
-- axioms.
#print axioms Erdos592.childToward
#print axioms Erdos592.childToward_eq_some_of_prefix
#print axioms Erdos592.nested_share_slot
#print axioms Erdos592.prefix_cons_of_get?
#print axioms Erdos592.reserved_slot_leads_to_descendant
#print axioms Erdos592.FocusData.reservedSlots
#print axioms Erdos592.FocusData.reservedSlots_card_le_declCount
#print axioms Erdos592.FocusData.nested_declarations_single_slot
#print axioms Erdos592.FocusData.nested_declarations_card_le_one
#print axioms Erdos592.WTree.atPath
#print axioms Erdos592.WTree.atPath_nil
#print axioms Erdos592.WTree.atPath_cons
#print axioms Erdos592.isSome_bind_iff
#print axioms Erdos592.WTree.atPath_some_of_prefix
#print axioms Erdos592.DataTable
#print axioms Erdos592.BuildState.Incomplete
#print axioms Erdos592.exists_step_at_designated
-- Brick 7 (part 3, B′): the `atPath` API for the level constructors
-- (`atPath_succNode`, the `[i]` / `[i, j]` / `[i, j, k]` equations, the
-- `of_getElem?` forms, the labels read off a position, and the
-- `IsWTree` / `MemW` forms of the node at a position). Expected: exactly
-- [propext, Classical.choice, Quot.sound] for each, or a subset, or no
-- axioms.
#print axioms Erdos592.atPath_succNode
#print axioms Erdos592.atPath_levelOne
#print axioms Erdos592.atPath_levelTwo
#print axioms Erdos592.atPath_levelThree
#print axioms Erdos592.atPath_levelTwo_pair
#print axioms Erdos592.atPath_levelThree_pair
#print axioms Erdos592.atPath_levelThree_triple
#print axioms Erdos592.atPath_levelOne_of_getElem?
#print axioms Erdos592.atPath_levelTwo_of_getElem?
#print axioms Erdos592.atPath_levelTwo_pair_of_getElem?
#print axioms Erdos592.atPath_levelThree_of_getElem?
#print axioms Erdos592.atPath_levelThree_pair_of_getElem?
#print axioms Erdos592.atPath_levelThree_triple_of_getElem?
#print axioms Erdos592.label_atPath_levelOne
#print axioms Erdos592.label_atPath_levelTwo
#print axioms Erdos592.label_atPath_levelTwo_pair
#print axioms Erdos592.label_atPath_levelThree
#print axioms Erdos592.label_atPath_levelThree_pair
#print axioms Erdos592.label_atPath_levelThree_triple
#print axioms Erdos592.isWTree_atPath_levelOne
#print axioms Erdos592.isWTree_atPath_levelTwo
#print axioms Erdos592.isWTree_atPath_levelTwo_pair
#print axioms Erdos592.isWTree_atPath_levelThree
#print axioms Erdos592.isWTree_atPath_levelThree_pair
#print axioms Erdos592.isWTree_atPath_levelThree_triple
#print axioms Erdos592.memW_atPath_levelOne
#print axioms Erdos592.memW_atPath_levelTwo
#print axioms Erdos592.memW_atPath_levelTwo_pair
#print axioms Erdos592.memW_atPath_levelThree
#print axioms Erdos592.memW_atPath_levelThree_pair
#print axioms Erdos592.memW_atPath_levelThree_triple
#print axioms Erdos592.FocusData.inducedLabel
#print axioms Erdos592.FocusData.inducedLabel_card_i
#print axioms Erdos592.FocusData.inducedLabel_card_j
#print axioms Erdos592.FocusData.inducedLabel_commonMax
#print axioms Erdos592.FocusData.inducedLabel_fresh_i
#print axioms Erdos592.FocusData.inducedLabel_fresh_j
#print axioms Erdos592.FocusData.inducedLabel_sep
#print axioms Erdos592.FocusData.inducedLabel_realizes_forced
#print axioms Erdos592.FocusData.exists_step_writing_induced
#print axioms Erdos592.Region
#print axioms Erdos592.Region.Exact
#print axioms Erdos592.Region.exact_empty
#print axioms Erdos592.Region.exact_leaf
#print axioms Erdos592.Region.exact_succ
#print axioms Erdos592.Region.exact_lim
#print axioms Erdos592.Region.exact_succ_max
#print axioms Erdos592.succDelta_empty
#print axioms Erdos592.Region.exact_singleton_of_emptyX
#print axioms Erdos592.Region.exact_congr_lab
#print axioms Erdos592.PlayState.Unfinished
#print axioms Erdos592.PlayState.unfinished_iff_phi_ne_zero
#print axioms Erdos592.PlayState.step_unfinished_of_new_quota
#print axioms Erdos592.BuildState.incomplete_iff_exists_pos_quota
#print axioms Erdos592.PlayState.posQuotas
#print axioms Erdos592.BuildState.posQuotas
#print axioms Erdos592.PlayState.TracksBuild
#print axioms Erdos592.PlayState.unfinished_iff_posQuotas_ne_zero
#print axioms Erdos592.BuildState.incomplete_iff_posQuotas_ne_zero
#print axioms Erdos592.PlayState.unfinished_iff_incomplete_of_tracksBuild
#print axioms Erdos592.PlayState.Complete
#print axioms Erdos592.PlayState.complete_iff_not_unfinished
#print axioms Erdos592.PlayState.complete_iff_forall_quota_zero
#print axioms Erdos592.PlayState.no_pending_of_complete_of_tracksBuild
#print axioms Erdos592.PlayState.StepRel
#print axioms Erdos592.PlayState.stepRel_of_step
#print axioms Erdos592.PlayState.stepRel_phi_decrease
#print axioms Erdos592.PlayState.stepRel_wf
#print axioms Erdos592.PlayState.exists_step_of_unfinished
#print axioms Erdos592.PlayState.exists_chain_to_complete_aux
#print axioms Erdos592.PlayState.exists_chain_to_complete
#print axioms Erdos592.PlayState.no_infinite_step_chain

-- Brick 7 (part 2): the game-layer iteration — the tree helpers and the
-- build-state creation API, the ledger/build positive-entry
-- correspondence, the build accounting under creation, the ledger-step
-- relation (play may grow) with its Φ decrease and WF preservation, the
-- iteration state with its nine invariants, the next-slot lemmas and the
-- (S4) maintenance under creation, the one-step preservation of every
-- invariant, the finite chain to a complete state conditional on a
-- step-availability oracle, the (C2) collapse, and the initial state.
-- Expected: exactly [propext, Classical.choice, Quot.sound] for each,
-- or a subset, or no axioms.
#print axioms Erdos592.Region.labelAt
#print axioms Erdos592.Region.labelAt_of_atPath
#print axioms Erdos592.label_lt_of_mem_children
#print axioms Erdos592.bind_eq_some
#print axioms Erdos592.WTree.mem_children_of_atPath_snoc
#print axioms Erdos592.memW_atPath
#print axioms Erdos592.BuildState.create
#print axioms Erdos592.BuildState.create_quota_parent
#print axioms Erdos592.BuildState.create_quota_new
#print axioms Erdos592.BuildState.create_quota_other
#print axioms Erdos592.BuildState.create_mem_created
#print axioms Erdos592.PlayState.posEntries
#print axioms Erdos592.BuildState.posEntries
#print axioms Erdos592.Multiset.filter_erase_of
#print axioms Erdos592.PlayState.posEntries_step
#print axioms Erdos592.PlayState.posQuotas_eq_map_posEntries
#print axioms Erdos592.BuildState.posQuotas_eq_map_posEntries
#print axioms Erdos592.PlayState.tracksBuild_of_posEntries
#print axioms Erdos592.BuildState.create_quota
#print axioms Erdos592.BuildState.create_filter_pos
#print axioms Erdos592.BuildState.posEntries_map_create_of_pos
#print axioms Erdos592.BuildState.posEntries_map_erase_create
#print axioms Erdos592.BuildState.posEntries_create
#print axioms Erdos592.PlayState.LedgerStep
#print axioms Erdos592.PlayState.ledgerStep_phi_decrease
#print axioms Erdos592.PlayState.ledgerStep_wf
#print axioms Erdos592.IterState
#print axioms Erdos592.IterState.TreeLinked
#print axioms Erdos592.IterState.Inv
#print axioms Erdos592.IterState.step
#print axioms Erdos592.IterState.Step
#print axioms Erdos592.List.append_singleton_inj_left
#print axioms Erdos592.List.isPrefix_append_singleton
#print axioms Erdos592.BuildState.nextSlot_create_parent
#print axioms Erdos592.BuildState.nextSlot_create_other
#print axioms Erdos592.BuildState.nextSlot_create_new
#print axioms Erdos592.BuildState.create_prefixClosed
#print axioms Erdos592.BuildState.create_childrenInitial
#print axioms Erdos592.IterState.step_ledgerStep
#print axioms Erdos592.IterState.step_of_step
#print axioms Erdos592.IterState.leafStep
#print axioms Erdos592.IterState.LeafStep
#print axioms Erdos592.IterState.leafStep_ledgerStep
#print axioms Erdos592.IterState.leafStep_of_leafStep
#print axioms Erdos592.IterState.exists_chain_to_complete_aux
#print axioms Erdos592.IterState.exists_chain_to_complete
#print axioms Erdos592.IterState.complete_collapse
#print axioms Erdos592.IterState.initial
#print axioms Erdos592.IterState.initial_inv
#print axioms Erdos592.IterState.plays_empty_of_chain
#print axioms Erdos592.IterState.initial_plays_empty
#print axioms Erdos592.IterState.plays_empty_of_initial_chain
#print axioms Erdos592.IterState.syncTwoRounds
#print axioms Erdos592.IterState.syncTwoRounds_inv
#print axioms Erdos592.IterState.syncTwoRounds_playBounded
#print axioms Erdos592.IterState.syncTwoRounds_fund
#print axioms Erdos592.IterState.syncTwoRounds_plays
#print axioms Erdos592.IterState.syncTwoRounds_bound
#print axioms Erdos592.FocusStep.roundI_max'
#print axioms Erdos592.FocusStep.roundJ_max'
#print axioms Erdos592.leafRound_max'
#print axioms Erdos592.IterState.step_fund
#print axioms Erdos592.IterState.leafStep_fund
#print axioms Erdos592.IterState.step_bound
#print axioms Erdos592.IterState.step_plays
#print axioms Erdos592.IterState.leafStep_bound
#print axioms Erdos592.IterState.leafStep_plays
#print axioms Erdos592.IterState.step_playBounded
#print axioms Erdos592.IterState.leafStep_playBounded
#print axioms Erdos592.fin_three_eq
#print axioms Erdos592.ThreeIterState
#print axioms Erdos592.ThreeIterState.plays
#print axioms Erdos592.ThreeIterState.bound
#print axioms Erdos592.ThreeIterState.plays_eq
#print axioms Erdos592.ThreeIterState.bound_eq
#print axioms Erdos592.ThreeIterState.ThreeInv
#print axioms Erdos592.ThreeIterState.plays_hbig
#print axioms Erdos592.ThreeIterState.initial
#print axioms Erdos592.ThreeIterState.initial_threeInv
#print axioms Erdos592.ThreeIterState.stepFocusTrees
#print axioms Erdos592.ThreeIterState.stepFocusTrees_fund
#print axioms Erdos592.ThreeIterState.stepFocusTrees_plays
#print axioms Erdos592.ThreeIterState.stepFocusTrees_bound
#print axioms Erdos592.ThreeIterState.stepFocus
#print axioms Erdos592.ThreeIterState.stepFocus_plays
#print axioms Erdos592.ThreeIterState.stepFocus_bound
#print axioms Erdos592.ThreeIterState.stepFocus_threeInv
#print axioms Erdos592.ThreeIterState.StepFocus
#print axioms Erdos592.ThreeIterState.stepFocus_of_stepFocus
#print axioms Erdos592.ThreeIterState.stepLeafTrees
#print axioms Erdos592.ThreeIterState.stepLeafTrees_fund
#print axioms Erdos592.ThreeIterState.stepLeafTrees_plays
#print axioms Erdos592.ThreeIterState.stepLeafTrees_bound
#print axioms Erdos592.ThreeIterState.stepLeaf
#print axioms Erdos592.ThreeIterState.stepLeaf_plays
#print axioms Erdos592.ThreeIterState.stepLeaf_bound
#print axioms Erdos592.ThreeIterState.stepLeaf_threeInv
#print axioms Erdos592.ThreeIterState.StepLeaf
#print axioms Erdos592.ThreeIterState.stepLeaf_of_stepLeaf
#print axioms Erdos592.pairwise_lt_append_disjoint
#print axioms Erdos592.seq_disjoint_of_getElem?
#print axioms Erdos592.seq_disjoint_of_mem_children
#print axioms Erdos592.seq_disjoint_of_children_get
#print axioms Erdos592.exists_succDelta_eq
#print axioms Erdos592.succStepLabelI
#print axioms Erdos592.succStepLabelJ
#print axioms Erdos592.succStepLabelI_card
#print axioms Erdos592.succStepLabelJ_card
#print axioms Erdos592.succStepLabelI_max
#print axioms Erdos592.succStepLabelJ_max
#print axioms Erdos592.exists_succStep_realizing
#print axioms Erdos592.exists_leaf_atPath
#print axioms Erdos592.WTree.atPath_snoc_some_of_lt
#print axioms Erdos592.IterState.AnyStep
#print axioms Erdos592.IterState.anyStep_ledgerStep
#print axioms Erdos592.IterState.exists_chain_to_complete_any_aux
#print axioms Erdos592.IterState.exists_chain_to_complete_any
#print axioms Erdos592.IterState.Room
#print axioms Erdos592.IterState.RoomAtDesignated
#print axioms Erdos592.IterState.Room.roomAtDesignated
#print axioms Erdos592.IterState.exists_anyStep_of_unfinished
#print axioms Erdos592.IterState.exists_chain_to_complete_any_aux_of_room
#print axioms Erdos592.IterState.exists_chain_to_complete_of_room
#print axioms Erdos592.room_necessary_of_step
#print axioms Erdos592.IterState.room_of_step
#print axioms Erdos592.succNode
#print axioms Erdos592.levelOne
#print axioms Erdos592.levelTwo
#print axioms Erdos592.levelThree
#print axioms Erdos592.natCast_one_eq_zero_add_one
#print axioms Erdos592.natCast_two_eq_one_add_one
#print axioms Erdos592.terminals_succNode
#print axioms Erdos592.terminals_levelOne
#print axioms Erdos592.terminals_levelTwo
#print axioms Erdos592.terminals_levelThree
#print axioms Erdos592.children_levelOne
#print axioms Erdos592.children_levelTwo
#print axioms Erdos592.children_levelThree
#print axioms Erdos592.children_length_levelOne
#print axioms Erdos592.children_length_levelTwo
#print axioms Erdos592.children_length_levelThree
#print axioms Erdos592.label_levelOne
#print axioms Erdos592.label_levelTwo
#print axioms Erdos592.label_levelThree
#print axioms Erdos592.isWTree_succNode
#print axioms Erdos592.isWTree_levelOne
#print axioms Erdos592.isWTree_levelTwo
#print axioms Erdos592.isWTree_levelThree
#print axioms Erdos592.memW_levelOne
#print axioms Erdos592.memW_levelTwo
#print axioms Erdos592.memW_levelThree
#print axioms Erdos592.seq_levelOne
#print axioms Erdos592.seq_levelTwo
#print axioms Erdos592.seq_levelThree
#print axioms Erdos592.roomCounts
#print axioms Erdos592.roomSums
#print axioms Erdos592.roomCounts_length
#print axioms Erdos592.roomSums_length
#print axioms Erdos592.roomCounts_lt_length
#print axioms Erdos592.roomSums_lt_length
#print axioms Erdos592.roomCounts_cons_succ
#print axioms Erdos592.roomSums_cons_succ
#print axioms Erdos592.list_cons_succ
#print axioms Erdos592.roomCounts_cons_zero
#print axioms Erdos592.roomSums_cons_zero
#print axioms Erdos592.list_cons_zero
#print axioms Erdos592.roomCounts_getElem_eq
#print axioms Erdos592.roomCounts_room
#print axioms Erdos592.roomSums_ge
#print axioms Erdos592.roomSums_head
#print axioms Erdos592.roomSums_succ
#print axioms Erdos592.roomCounts_le_roomSums_of_lt
#print axioms Erdos592.roomCounts_exceeds_prev
#print axioms Erdos592.roomCounts_strictMono
#print axioms Erdos592.roomCounts_room_focusData
#print axioms Erdos592.step_bound_eq
#print axioms Erdos592.step_bound_eq_of_terminal
#print axioms Erdos592.leafStep_bound_eq
#print axioms Erdos592.leafStep_bound_eq_of_le
#print axioms Erdos592.leafStep_bound_le_of_le
#print axioms Erdos592.step_bound_scheduled
#print axioms Erdos592.commonMax_eq_of_realized
#print axioms Erdos592.step_bound_eq_of_realized
#print axioms Erdos592.schedBound
#print axioms Erdos592.schedBound_eq_of_lt
#print axioms Erdos592.schedBound_final
#print axioms Erdos592.schedBound_succ_last
#print axioms Erdos592.IterState.SchedInv
#print axioms Erdos592.IterState.schedInv_roomAtDesignated
#print axioms Erdos592.IterState.exists_chain_to_complete_sched_aux
#print axioms Erdos592.IterState.exists_chain_to_complete_of_sched
#print axioms Erdos592.WTree.lt_children_length_of_atPath_snoc
#print axioms Erdos592.BuildState.designated_lexMin_created
#print axioms Erdos592.BuildState.lexMin_uncreated_pending
#print axioms Erdos592.BuildState.designated_of_lexMin_uncreated
#print axioms Erdos592.IterState.LexClosed
#print axioms Erdos592.BuildState.lexClosed_create
#print axioms Erdos592.IterState.lexClosed_step
#print axioms Erdos592.IterState.lexClosed_leafStep
#print axioms Erdos592.IterState.lexClosed_anyStep
#print axioms Erdos592.IterState.lexClosed_initial
#print axioms Erdos592.WTree.nodeCount
#print axioms Erdos592.WTree.nodeCount_lt_of_getElem
#print axioms Erdos592.WTree.positions
#print axioms Erdos592.WTree.mem_positions_aux
#print axioms Erdos592.WTree.mem_positions
#print axioms Erdos592.WTree.succPositions
#print axioms Erdos592.WTree.mem_succPositions
#print axioms Erdos592.WTree.succRank
#print axioms Erdos592.BuildState.createdSuccCount
#print axioms Erdos592.BuildState.designated_succRank
#print axioms Erdos592.IterState.designated_succRank
#print axioms Erdos592.BuildState.createdSuccCount_create
#print axioms Erdos592.BuildState.createdSuccCount_create_of_notSucc
#print axioms Erdos592.WTree.label_le_root_of_memW
#print axioms Erdos592.WTree.label_ne_zero_isSucc_of_memW_three
#print axioms Erdos592.range_add_map
#print axioms Erdos592.schedLeafListsGo
#print axioms Erdos592.schedLeafLists
#print axioms Erdos592.schedGroups
#print axioms Erdos592.schedTree
#print axioms Erdos592.schedLeafListsGo_length
#print axioms Erdos592.schedLeafListsGo_flatten
#print axioms Erdos592.schedLeafLists_flatten
#print axioms Erdos592.schedLeafLists_length
#print axioms Erdos592.schedLeafListsGo_mem_nonempty
#print axioms Erdos592.schedLeafLists_mem_nonempty
#print axioms Erdos592.roomCounts_pos
#print axioms Erdos592.pairwise_range
#print axioms Erdos592.schedTree_memW
#print axioms Erdos592.ordinal_zero_ne_add_one
#print axioms Erdos592.schedTree_atPath_zero
#print axioms Erdos592.schedTree_atPath_pair
#print axioms Erdos592.schedTree_atPath_triple
#print axioms Erdos592.schedTree_atPath_none_of_long
#print axioms Erdos592.schedTree_succPositions
#print axioms Erdos592.posLt_zero_pair
#print axioms Erdos592.posLt_pair_pair
#print axioms Erdos592.schedTree_succRank_zero
#print axioms Erdos592.schedTree_succRank_pair
#print axioms Erdos592.schedLeafListsGo_getElem?_length
#print axioms Erdos592.schedLeafLists_getElem?_length
#print axioms Erdos592.schedTree_children_length_zero
#print axioms Erdos592.schedTree_children_length_pair
#print axioms Erdos592.list_take_succ_sum
#print axioms Erdos592.roomSums_eq_sum
#print axioms Erdos592.schedLeafListsGo_getElem?
#print axioms Erdos592.schedLeafLists_getElem?
#print axioms Erdos592.schedTree_leafLists_length
#print axioms Erdos592.schedTree_leafIndex_lt_length
#print axioms Erdos592.schedLeafLists_getElem_of_schedTree
#print axioms Erdos592.schedTree_leafValue_eq
#print axioms Erdos592.schedTree_leafIndex_lt
#print axioms Erdos592.schedTree_leafValue_lt
#print axioms Erdos592.schedTree_leafValue_lt_schedBound
#print axioms Erdos592.schedTree_leafTerminal_lt_schedBound
#print axioms Erdos592.schedDatum
#print axioms Erdos592.schedDatum_boundA
#print axioms Erdos592.schedDatum_boundB
#print axioms Erdos592.schedDatum_legal
#print axioms Erdos592.schedDatum_pos
#print axioms Erdos592.schedDatum_label
#print axioms Erdos592.schedTab
#print axioms Erdos592.schedTab_root
#print axioms Erdos592.schedTab_zero
#print axioms Erdos592.schedTab_pair
#print axioms Erdos592.schedTab_spec
#print axioms Erdos592.schedTab_schedInv_table
#print axioms Erdos592.posLt_pair_triple
#print axioms Erdos592.schedTree_nonrootSuccPositions_card
#print axioms Erdos592.BuildState.createdSuccCount_eq_filter_lt_of_designated
#print axioms Erdos592.IterState.createdSuccCount_lt_of_succDesignated
#print axioms Erdos592.IterState.SchedInvPlus
#print axioms Erdos592.BuildState.createdSuccCount_of_leafDesignated
#print axioms Erdos592.IterState.schedInvPlus_succRank
#print axioms Erdos592.IterState.schedInvPlus_lt_of_succDesignated
#print axioms Erdos592.schedTree_leaf_of_label_zero
#print axioms Erdos592.IterState.schedInvPlus_table
#print axioms Erdos592.schedOracle
#print axioms Erdos592.IterState.exists_chain_to_complete_schedPlus_aux
#print axioms Erdos592.IterState.exists_chain_to_complete_of_schedPlus
#print axioms Erdos592.IterState.schedInvPlus_initial
#print axioms Erdos592.IterState.exists_complete_sched_state
#print axioms Erdos592.lift_iSup_01
#print axioms Erdos592.iSup_Iio_lift_01
#print axioms Erdos592.lift_omega_opow_01
#print axioms Erdos592.lift_omega_tower
#print axioms Erdos592.w3OrderIso
#print axioms Erdos592.treeColoring
#print axioms Erdos592.wlt_isWellOrder_subtype
#print axioms Erdos592.typeW3
#print axioms Erdos592.homogSet_of_treeHomog
#print axioms Erdos592.triangle_of_treeTriangle
#print axioms Erdos592.Blk
#print axioms Erdos592.OscillationPartition
#print axioms Erdos592.GoodPair
#print axioms Erdos592.goodPair_of_blk_eq
#print axioms Erdos592.ArchitectStrategy
#print axioms Erdos592.GamePlay.Follows
#print axioms Erdos592.GamePlay.follows_nil
#print axioms Erdos592.CompleteStateReading
#print axioms Erdos592.IsWinningArchitect
#print axioms Erdos592.IterState.fund_step
#print axioms Erdos592.IterState.fund_leafStep
#print axioms Erdos592.IterState.fund_eq_of_reflTransGen
#print axioms Erdos592.Triangle
#print axioms Erdos592.BuilderBranch
#print axioms Erdos592.EMReduction
#print axioms Erdos592.tsal3_of_complete_state
#print axioms Erdos592.gammaThree_of_treeAssembly
#print axioms Erdos592.erdos592GammaThree_of_conditional
#print axioms Erdos592.FocusData.SigmaCompatible
#print axioms Erdos592.GamePlay.follows_snoc
#print axioms Erdos592.ThreeIterState.stepFocus_follows
#print axioms Erdos592.ThreeIterState.stepLeaf_follows

-- Axiom audit for brick 7 part 6 step 2: the σ-generation table
-- (`sigmaGenData` and its API, the legality preservation lemmas, the
-- `SigmaGenTable` structure and its generation API, the σ refinement
-- for leaf steps, and the three-tree focus/leaf step wrappers that keep
-- every pair play σ-following)
#print axioms Erdos592.sigmaGenData
#print axioms Erdos592.sigmaGenData_moves₁
#print axioms Erdos592.sigmaGenData_d₁
#print axioms Erdos592.sigmaGenData_moves₂
#print axioms Erdos592.sigmaGenData_d₂
#print axioms Erdos592.sigmaGenData_pos
#print axioms Erdos592.sigmaGenData_label
#print axioms Erdos592.sigmaGenData_gSucc₁
#print axioms Erdos592.sigmaGenData_gSucc₂
#print axioms Erdos592.sigmaGenData_Fi
#print axioms Erdos592.sigmaGenData_Fj
#print axioms Erdos592.sigmaGenData_sigmaCompatible
#print axioms Erdos592.FocusData.boundA_le_of
#print axioms Erdos592.FocusData.boundB_le_of
#print axioms Erdos592.sigmaGenData_legal_of
#print axioms Erdos592.sigmaGenData_legal_of_forced_empty
#print axioms Erdos592.schedDatum_forced_empty
#print axioms Erdos592.sigmaGenData_schedDatum_legal
#print axioms Erdos592.SigmaGenTable
#print axioms Erdos592.SigmaGenTable.genData
#print axioms Erdos592.SigmaGenTable.genData_of_tab
#print axioms Erdos592.SigmaGenTable.genData_sigmaCompatible
#print axioms Erdos592.SigmaGenTable.genData_legal_of_forced_empty
#print axioms Erdos592.ArchitectStrategy.refineSilent
#print axioms Erdos592.ArchitectStrategy.refineSilent_apply_left
#print axioms Erdos592.ArchitectStrategy.refineSilent_apply_right
#print axioms Erdos592.ArchitectStrategy.refineSilent_apply_of_ne
#print axioms Erdos592.GamePlay.follows_refineSilent
#print axioms Erdos592.ThreeIterState.stepFocusGen_follows
#print axioms Erdos592.ThreeIterState.stepFocusTable_follows
#print axioms Erdos592.ThreeIterState.stepLeafRefined_follows

-- Axiom audit for brick 7 part 6 step 3: the table-wired step relations
-- (`StepFocusTable` / `StepLeafTable` / `TableStep` with the table carried
-- as state, the play-separation predicate `Separated` with its
-- equal-length discharge, and the table chain with its invariant and
-- σ-following preservation)
#print axioms Erdos592.ThreeIterState.StepFocusTable
#print axioms Erdos592.ThreeIterState.stepFocusTable_threeInv
#print axioms Erdos592.ThreeIterState.stepFocusTable_follows_rel
#print axioms Erdos592.ThreeIterState.StepLeafTable
#print axioms Erdos592.ThreeIterState.stepLeafTable_threeInv
#print axioms Erdos592.ThreeIterState.stepLeafTable_follows_refined
#print axioms Erdos592.ThreeIterState.Separated
#print axioms Erdos592.ThreeIterState.prefix_sep_of_plays_length_eq
#print axioms Erdos592.ThreeIterState.TableStep
#print axioms Erdos592.ThreeIterState.tableStep_threeInv
#print axioms Erdos592.ThreeIterState.tableStep_follows
#print axioms Erdos592.ThreeIterState.TableStepPair
#print axioms Erdos592.ThreeIterState.TableChain
#print axioms Erdos592.ThreeIterState.tableChain_threeInv_aux
#print axioms Erdos592.ThreeIterState.tableChain_threeInv
#print axioms Erdos592.ThreeIterState.tableChain_follows_aux
#print axioms Erdos592.ThreeIterState.tableChain_follows

-- Axiom audit for brick 7 part 6 step 4: the balanced-round discipline
-- (tree-indexed table steps, three steps one per tree with at most one
-- leaf step as the first step, equal play lengths restored at every
-- round boundary, separation at every round boundary, and the balanced
-- chain with its invariant, length and σ-following preservation —
-- discharging (R-σ-leaf-prefix) for balanced iterations)
#print axioms Erdos592.ThreeIterState.StepFocusTableAt
#print axioms Erdos592.ThreeIterState.stepFocusTableAt_stepFocusTable
#print axioms Erdos592.ThreeIterState.stepFocusTableAt_threeInv
#print axioms Erdos592.ThreeIterState.stepFocusTableAt_follows
#print axioms Erdos592.ThreeIterState.stepFocusTableAt_plays_length
#print axioms Erdos592.ThreeIterState.TableStepAt
#print axioms Erdos592.ThreeIterState.tableStepAt_tableStep
#print axioms Erdos592.ThreeIterState.tableStepAt_threeInv
#print axioms Erdos592.ThreeIterState.tableStepAt_follows
#print axioms Erdos592.ThreeIterState.tableStepAt_plays_length
#print axioms Erdos592.touched_count_eq_two
#print axioms Erdos592.ThreeIterState.BalancedRound
#print axioms Erdos592.ThreeIterState.balancedRound_plays_length
#print axioms Erdos592.ThreeIterState.balancedRound_threeInv
#print axioms Erdos592.ThreeIterState.balancedRound_length_eq
#print axioms Erdos592.ThreeIterState.balancedRound_separated
#print axioms Erdos592.ThreeIterState.balancedRound_follows
#print axioms Erdos592.ThreeIterState.BalancedRoundPair
#print axioms Erdos592.ThreeIterState.BalancedChain
#print axioms Erdos592.ThreeIterState.balancedChain_threeInv_aux
#print axioms Erdos592.ThreeIterState.balancedChain_threeInv
#print axioms Erdos592.ThreeIterState.balancedChain_length_eq_aux
#print axioms Erdos592.ThreeIterState.balancedChain_length_eq
#print axioms Erdos592.ThreeIterState.balancedChain_separated
#print axioms Erdos592.ThreeIterState.balancedChain_follows_aux
#print axioms Erdos592.ThreeIterState.balancedChain_follows
#print axioms Erdos592.ThreeIterState.initial_plays_empty
#print axioms Erdos592.ThreeIterState.initial_plays_length_eq
#print axioms Erdos592.IterState.syncTwoRounds_region_tree
#print axioms Erdos592.IterState.step_region_tree
#print axioms Erdos592.IterState.leafStep_region_tree
#print axioms Erdos592.ThreeIterState.initial_trees_fund
#print axioms Erdos592.ThreeIterState.initial_trees_region_tree
#print axioms Erdos592.ThreeIterState.stepFocusTrees_region_tree
#print axioms Erdos592.ThreeIterState.stepFocus_region_tree
#print axioms Erdos592.ThreeIterState.stepFocus_fund
#print axioms Erdos592.ThreeIterState.stepLeafTrees_region_tree
#print axioms Erdos592.ThreeIterState.stepLeaf_region_tree
#print axioms Erdos592.ThreeIterState.stepLeaf_fund
#print axioms Erdos592.ThreeIterState.Complete
#print axioms Erdos592.ThreeTreeReading
#print axioms Erdos592.ThreeIterState.treeW3
#print axioms Erdos592.threeTreeReading_of_complete
#print axioms Erdos592.chainTree
#print axioms Erdos592.chainTree_terminals
#print axioms Erdos592.chainTree_memW
#print axioms Erdos592.chainTree_wlt
#print axioms Erdos592.chainTree_blk
#print axioms Erdos592.chainTree_goodPair
#print axioms Erdos592.threeTreeReading_chainTriple
#print axioms Erdos592.ThreeIterState.stepFocusTableAt_region_tree
#print axioms Erdos592.ThreeIterState.stepFocusTableAt_fund
#print axioms Erdos592.ThreeIterState.tableStepAt_region_tree
#print axioms Erdos592.ThreeIterState.tableStepAt_fund
#print axioms Erdos592.ThreeIterState.balancedRound_region_tree
#print axioms Erdos592.ThreeIterState.balancedRound_fund
#print axioms Erdos592.ThreeIterState.balancedChain_region_tree_aux
#print axioms Erdos592.ThreeIterState.balancedChain_region_tree
#print axioms Erdos592.ThreeIterState.balancedChain_fund_aux
#print axioms Erdos592.ThreeIterState.balancedChain_fund
#print axioms Erdos592.threeTreeReading_of_balancedChain
#print axioms Erdos592.threeTreeReading_of_initial_balancedChain
#print axioms Erdos592.completeStateReading_plays_of_chain
#print axioms Erdos592.IterState.syncTwoRounds_phi
#print axioms Erdos592.ThreeIterState.stepFocusTrees_phi_of_ne
#print axioms Erdos592.ThreeIterState.stepFocusTrees_phi_of_eq
#print axioms Erdos592.ThreeIterState.stepFocus_phi_of_ne
#print axioms Erdos592.ThreeIterState.stepFocus_phi_of_eq
#print axioms Erdos592.ThreeIterState.stepFocus_phi_decrease
#print axioms Erdos592.ThreeIterState.stepLeafTrees_phi_of_ne
#print axioms Erdos592.ThreeIterState.stepLeafTrees_phi_of_eq
#print axioms Erdos592.ThreeIterState.stepLeaf_phi_of_ne
#print axioms Erdos592.ThreeIterState.stepLeaf_phi_of_eq
#print axioms Erdos592.ThreeIterState.stepLeaf_phi_decrease
#print axioms Erdos592.ThreeIterState.totalPhi
#print axioms Erdos592.ThreeIterState.stepFocus_totalPhi_decrease
#print axioms Erdos592.ThreeIterState.stepLeaf_totalPhi_decrease
#print axioms Erdos592.ThreeIterState.stepFocusTableAt_totalPhi_decrease
#print axioms Erdos592.ThreeIterState.tableStepAt_totalPhi_decrease
#print axioms Erdos592.ThreeIterState.balancedRound_totalPhi_decrease
#print axioms Erdos592.ThreeIterState.exists_balancedChain_to_complete_aux
#print axioms Erdos592.ThreeIterState.exists_balancedChain_to_complete
#print axioms Erdos592.chainTree_children_length
#print axioms Erdos592.ThreeIterState.initial_phi
#print axioms Erdos592.chainTriple_initial_phi
#print axioms Erdos592.IsWinningArchitectThree
#print axioms Erdos592.tsal3_of_threeTreeReading
#print axioms Erdos592.mem_succDelta_lt
#print axioms Erdos592.IterState.step_needs_room
#print axioms Erdos592.no_step_of_initial_chainTree
#print axioms Erdos592.no_leafStep_of_initial_chainTree
#print axioms Erdos592.no_step_of_initial_chainTriple
#print axioms Erdos592.no_leafStep_of_initial_chainTriple
#print axioms Erdos592.no_balancedRound_of_initial_chainTriple
#print axioms Erdos592.chainTriple_oracle_false
#print axioms Erdos592.wlt_levelTwo_of_length_lt
#print axioms Erdos592.wlt_levelThree_singleton
#print axioms Erdos592.schedTree_blk
#print axioms Erdos592.schedTree_wlt
#print axioms Erdos592.schedTree_goodPair
#print axioms Erdos592.schedTreeVar
#print axioms Erdos592.schedTreeVar_len
#print axioms Erdos592.schedTreeVar_memW
#print axioms Erdos592.schedTreeVar_blk
#print axioms Erdos592.schedTreeVar_wlt
#print axioms Erdos592.schedTreeVar_goodPair
#print axioms Erdos592.threeTreeReading_schedTriple
#print axioms Erdos592.schedTriple_initial_phi
#print axioms Erdos592.schedTree_initial_roomAtDesignated
#print axioms Erdos592.schedTreeVar_initial_roomAtDesignated
#print axioms Erdos592.schedTriple_roomAtDesignated
#print axioms Erdos592.schedTripleInitial
#print axioms Erdos592.schedTripleInitial_threeInv
#print axioms Erdos592.schedTripleInitial_plays_empty
#print axioms Erdos592.schedTripleInitial_unfinished
#print axioms Erdos592.schedTripleInitial_trees_created
#print axioms Erdos592.schedTripleInitial_trees_nextSlot
#print axioms Erdos592.schedTripleInitial_trees_tab_zero
#print axioms Erdos592.schedTripleInitial_trees_atPath_zero
#print axioms Erdos592.no_stepFocusTableAt_of_schedTab_initial
#print axioms Erdos592.no_leafStep_of_schedTab_initial
#print axioms Erdos592.no_balancedRound_of_schedTab_initial
#print axioms Erdos592.schedTriple_oracle_false
#print axioms Erdos592.ArchitectStrategy.BoundRespecting
#print axioms Erdos592.ArchitectStrategy.boundRespecting_refineSilent
#print axioms Erdos592.boundRespecting_const_true
#print axioms Erdos592.boundRespecting_const_false
#print axioms Erdos592.ThreeIterState.balancedRound_boundRespecting
#print axioms Erdos592.schedTripleNode
#print axioms Erdos592.schedTripleDatum
#print axioms Erdos592.schedTripleTab
#print axioms Erdos592.schedTripleTab_cons
#print axioms Erdos592.schedTripleTab_zero
#print axioms Erdos592.SigmaGenTable.genData_schedTripleTab
#print axioms Erdos592.sigmaGenData_boundA_eq_zero_of_boundRespecting
#print axioms Erdos592.sigmaGenData_boundB_eq_zero_of_boundRespecting
#print axioms Erdos592.BuildState.isDesignated_zero_of_initial
#print axioms Erdos592.ThreeIterState.stepFocus_build_of_ne
#print axioms Erdos592.ThreeIterState.stepFocus_tab_of_ne
#print axioms Erdos592.schedTripleInitial_trees_quota
#print axioms Erdos592.schedTripleInitial_trees_bound
#print axioms Erdos592.schedTripleInitial_trees_fund
#print axioms Erdos592.stepFocusTableAt_of_schedTreeVar
#print axioms Erdos592.stepFocusTableAt_of_boundRespecting_initial
#print axioms Erdos592.balancedRound_of_boundRespecting_initial
#print axioms Erdos592.ThreeIterState.stepLeaf_build_of_ne
#print axioms Erdos592.ThreeIterState.stepFocus_build_of_eq
#print axioms Erdos592.ThreeIterState.stepFocus_play_entries_of_eq
#print axioms Erdos592.ThreeIterState.stepFocus_play_entries_of_ne
#print axioms Erdos592.IterState.step_build
#print axioms Erdos592.BuildState.isDesignated_zero_zero_of_initial
#print axioms Erdos592.schedTreeVar_zero_atPath_pair
#print axioms Erdos592.tree0_facts_of_tableStepAt_ne
#print axioms Erdos592.no_stepFocusTableAt_of_tree0_stuck
#print axioms Erdos592.no_balancedRound_of_tree0_stuck
#print axioms Erdos592.balancedRound_of_boundRespecting_initial_data
#print axioms Erdos592.schedTriple_boundRespecting_oracle_false
#print axioms Erdos592.ThreeIterState.exists_balancedChain_to_complete_of_boundRespecting_aux
#print axioms Erdos592.ThreeIterState.exists_balancedChain_to_complete_of_boundRespecting
#print axioms Erdos592.ThreeIterState.countFocusCreated
#print axioms Erdos592.BuildState.createdLeafCount
#print axioms Erdos592.ThreeIterState.countLeafCreated
#print axioms Erdos592.BuildState.createdLeafCount_create_of_leaf
#print axioms Erdos592.BuildState.createdLeafCount_create_of_notLeaf
#print axioms Erdos592.WTree.not_mem_succPositions_of_leaf
#print axioms Erdos592.WTree.not_isLeaf_of_mem_succPositions
#print axioms Erdos592.IterState.step_createdPos
#print axioms Erdos592.IterState.leafStep_createdPos
#print axioms Erdos592.ThreeIterState.stepLeaf_build_of_eq
#print axioms Erdos592.IterState.leafStep_build
#print axioms Erdos592.ThreeIterState.countFocusCreated_stepFocus
#print axioms Erdos592.ThreeIterState.countFocusCreated_stepLeaf
#print axioms Erdos592.ThreeIterState.countLeafCreated_stepFocus
#print axioms Erdos592.ThreeIterState.countLeafCreated_stepLeaf
#print axioms Erdos592.ThreeIterState.countFocusCreated_stepFocusTableAt
#print axioms Erdos592.ThreeIterState.countLeafCreated_stepFocusTableAt
#print axioms Erdos592.ThreeIterState.countFocusCreated_tableStepAt
#print axioms Erdos592.ThreeIterState.countLeafCreated_tableStepAt
#print axioms Erdos592.ThreeIterState.created_subset_stepFocusTableAt
#print axioms Erdos592.ThreeIterState.created_subset_tableStepAt
#print axioms Erdos592.ThreeIterState.created_subset_balancedRound
#print axioms Erdos592.ThreeIterState.countFocusCreated_balancedRound
#print axioms Erdos592.ThreeIterState.countLeafCreated_balancedRound
#print axioms Erdos592.ThreeIterState.countChain_aux
#print axioms Erdos592.ThreeIterState.countChain
#print axioms Erdos592.ThreeIterState.root_mem_created_of_balancedChain_aux
#print axioms Erdos592.ThreeIterState.root_mem_created_of_balancedChain
#print axioms Erdos592.BuildState.createdSuccCount_of_created_eq_singleton
#print axioms Erdos592.BuildState.createdLeafCount_of_created_eq_singleton
#print axioms Erdos592.schedTripleInitial_trees_region_tree
#print axioms Erdos592.ThreeIterState.countFocusCreated_schedTripleInitial
#print axioms Erdos592.ThreeIterState.countLeafCreated_schedTripleInitial
#print axioms Erdos592.schedTreeVar_two_atPath_pair
#print axioms Erdos592.schedTreeVar_succPositions_card
#print axioms Erdos592.BuildState.createdSuccCount_le_schedTreeVar
#print axioms Erdos592.ThreeIterState.countFocusCreated_le_twelve
#print axioms Erdos592.ThreeIterState.complete_leafCreated_ge_eight
#print axioms Erdos592.no_balancedChain_to_complete_schedTriple
#print axioms Erdos592.schedTriple_boundRespecting_oracle_false_of_counting
#print axioms Erdos592.atPath_snoc_lt_of_ne_none
#print axioms Erdos592.complete_all_positions_created
#print axioms Erdos592.ThreeIterState.treeSuccCount_stepFocusTableAt
#print axioms Erdos592.ThreeIterState.treeLeafCount_stepFocusTableAt
#print axioms Erdos592.ThreeIterState.treeSuccCount_stepLeafAt
#print axioms Erdos592.ThreeIterState.treeLeafCount_stepLeafAt
#print axioms Erdos592.ThreeIterState.treeSuccLeafSum_stepFocusTableAt
#print axioms Erdos592.ThreeIterState.treeSuccLeafSum_stepLeafAt
#print axioms Erdos592.ThreeIterState.treeSuccLeafSum_tableStepAt
#print axioms Erdos592.mem_three_distinct
#print axioms Erdos592.ThreeIterState.treeSuccLeafSum_balancedRound
#print axioms Erdos592.ThreeIterState.treeSuccLeafSum_leafRound
#print axioms Erdos592.ThreeIterState.treeSuccLeafSum_mixedRound
#print axioms Erdos592.ThreeIterState.treeSuccLeafSum_mixedChainCounted
#print axioms Erdos592.ThreeIterState.mixedChain_counted_aux
#print axioms Erdos592.ThreeIterState.mixedChain_counted
#print axioms Erdos592.schedLeafPos
#print axioms Erdos592.mem_schedLeafPos
#print axioms Erdos592.sum_range_getD_length
#print axioms Erdos592.card_schedLeafPos
#print axioms Erdos592.schedTree_isLeaf_pos
#print axioms Erdos592.getD_length_eq_getElem_length
#print axioms Erdos592.complete_succLeafCounts
#print axioms Erdos592.no_mixedChain_to_complete_schedTriple
#print axioms Erdos592.IsInitSeg
#print axioms Erdos592.isInitSeg_empty
#print axioms Erdos592.isInitSeg_refl
#print axioms Erdos592.isInitSeg_trans
#print axioms Erdos592.isInitSeg_antisymm
#print axioms Erdos592.isInitSeg_subset
#print axioms Erdos592.isInitSeg_card_le
#print axioms Erdos592.isInitSeg_eq_of_card_eq
#print axioms Erdos592.isInitSeg_ssubset_of_ne
#print axioms Erdos592.isInitSeg_card_lt_of_ne
#print axioms Erdos592.isInitSeg_total
#print axioms Erdos592.isInitSeg_insert_right
#print axioms Erdos592.Block
#print axioms Erdos592.block_empty
#print axioms Erdos592.block_singleton
#print axioms Erdos592.Block.mono
#print axioms Erdos592.Block.restrict
#print axioms Erdos592.block_of_uniform_card
#print axioms Erdos592.Block.section
#print axioms Erdos592.NashWilliams
#print axioms Erdos592.nashWilliams_empty
#print axioms Erdos592.nashWilliams_mono
#print axioms Erdos592.diagSeq
#print axioms Erdos592.diagSeq_zero
#print axioms Erdos592.diagSeq_succ
#print axioms Erdos592.diagSeq_mem
#print axioms Erdos592.diagSeq_lt_succ
#print axioms Erdos592.diagSeq_strictMono
#print axioms Erdos592.diagSet
#print axioms Erdos592.diagSet_infinite
#print axioms Erdos592.diagSeq_mem_of_le
#print axioms Erdos592.diagSet_tail_subset
#print axioms Erdos592.exists_diagonal
#print axioms Erdos592.ArchitectStrategy.refineSilentLeaf
#print axioms Erdos592.ArchitectStrategy.refineSilentLeaf_apply_boundary
#print axioms Erdos592.ArchitectStrategy.refineSilentLeaf_apply_ext
#print axioms Erdos592.ArchitectStrategy.refineSilentLeaf_apply_ext₂
#print axioms Erdos592.ArchitectStrategy.refineSilentLeaf_apply_of_ne
#print axioms Erdos592.GamePlay.follows_refineSilentLeaf
#print axioms Erdos592.ArchitectStrategy.boundRespecting_refineSilentLeaf
#print axioms Erdos592.ThreeIterState.StepLeafAt
#print axioms Erdos592.ThreeIterState.stepLeafAt_threeInv
#print axioms Erdos592.ThreeIterState.stepLeafAt_region_tree
#print axioms Erdos592.ThreeIterState.stepLeafAt_fund
#print axioms Erdos592.ThreeIterState.stepLeafAt_plays_length
#print axioms Erdos592.ThreeIterState.stepLeafAt_follows
#print axioms Erdos592.ThreeIterState.stepLeafAt_totalPhi_decrease
#print axioms Erdos592.ThreeIterState.countFocusCreated_stepLeafAt
#print axioms Erdos592.ThreeIterState.countLeafCreated_stepLeafAt
#print axioms Erdos592.ThreeIterState.created_subset_stepLeafAt
#print axioms Erdos592.ThreeIterState.stepLeafAt_plays_shape
#print axioms Erdos592.ThreeIterState.LeafRound
#print axioms Erdos592.ThreeIterState.leafRound_plays_length
#print axioms Erdos592.ThreeIterState.leafRound_threeInv
#print axioms Erdos592.ThreeIterState.leafRound_region_tree
#print axioms Erdos592.ThreeIterState.leafRound_fund
#print axioms Erdos592.ThreeIterState.leafRound_totalPhi_decrease
#print axioms Erdos592.ThreeIterState.leafRound_boundRespecting
#print axioms Erdos592.ThreeIterState.countFocusCreated_leafRound
#print axioms Erdos592.ThreeIterState.countLeafCreated_leafRound
#print axioms Erdos592.ThreeIterState.created_subset_leafRound
#print axioms Erdos592.ThreeIterState.leafRound_follows
#print axioms Erdos592.ThreeIterState.MixedRound
#print axioms Erdos592.ThreeIterState.mixedRound_plays_length
#print axioms Erdos592.ThreeIterState.mixedRound_threeInv
#print axioms Erdos592.ThreeIterState.mixedRound_region_tree
#print axioms Erdos592.ThreeIterState.mixedRound_fund
#print axioms Erdos592.ThreeIterState.mixedRound_length_eq
#print axioms Erdos592.ThreeIterState.mixedRound_separated
#print axioms Erdos592.ThreeIterState.mixedRound_follows
#print axioms Erdos592.ThreeIterState.created_subset_mixedRound
#print axioms Erdos592.ThreeIterState.mixedRound_totalPhi_decrease
#print axioms Erdos592.ThreeIterState.mixedRound_boundRespecting
#print axioms Erdos592.ThreeIterState.MixedRoundPair
#print axioms Erdos592.ThreeIterState.MixedChain
#print axioms Erdos592.ThreeIterState.mixedChain_threeInv_aux
#print axioms Erdos592.ThreeIterState.mixedChain_threeInv
#print axioms Erdos592.ThreeIterState.mixedChain_length_eq_aux
#print axioms Erdos592.ThreeIterState.mixedChain_length_eq
#print axioms Erdos592.ThreeIterState.mixedChain_separated
#print axioms Erdos592.ThreeIterState.mixedChain_follows_aux
#print axioms Erdos592.ThreeIterState.mixedChain_follows
#print axioms Erdos592.ThreeIterState.mixedChain_region_tree_aux
#print axioms Erdos592.ThreeIterState.mixedChain_region_tree
#print axioms Erdos592.ThreeIterState.mixedChain_fund_aux
#print axioms Erdos592.ThreeIterState.mixedChain_fund
#print axioms Erdos592.ThreeIterState.root_mem_created_of_mixedChain_aux
#print axioms Erdos592.ThreeIterState.root_mem_created_of_mixedChain
#print axioms Erdos592.ThreeIterState.exists_mixedChain_to_complete_aux
#print axioms Erdos592.ThreeIterState.exists_mixedChain_to_complete
#print axioms Erdos592.ThreeIterState.MixedChainCounted
#print axioms Erdos592.ThreeIterState.mixedChainCounted_to_mixedChain
#print axioms Erdos592.ThreeIterState.countMixedChainCounted
#print axioms Erdos592.mixedChainCounted_complete_needs_leafRound
#print axioms Erdos592.leafRound_counts_feasible

-- Axiom audit for brick 7 part 7 step 3: the first leaf round on the
-- scheduled triple does NOT exist — tree `0` stuck after the first
-- balanced round (no mixed round of either kind), leaf freshness
-- blocked at the value-`0` first leaf, and the triple
-- synchronisation counts fail (level-two `2, 3, 4`, total leaves
-- `12, 42, 120`).
#print axioms Erdos592.tree0_facts_of_stepLeafAt_ne
#print axioms Erdos592.no_stepLeafAt_of_tree0_stuck
#print axioms Erdos592.no_leafRound_of_tree0_stuck
#print axioms Erdos592.no_mixedRound_of_tree0_stuck
#print axioms Erdos592.no_mixedRound_after_first_balanced
#print axioms Erdos592.IterState.leafStep_terminal_value
#print axioms Erdos592.no_stepLeafAt_of_designated_leaf_zero
#print axioms Erdos592.schedTreeVar_leaf_zero_zero_zero
#print axioms Erdos592.schedTreeVar_levelTwo_succ_count
#print axioms Erdos592.schedTriple_levelTwo_counts
#print axioms Erdos592.schedTriple_totalLeaves
#print axioms Erdos592.schedTriple_sync_fails

-- Axiom audit for brick 7 part 7 step 2 (continued): the front
-- Nash–Williams theorem — fronts, sections, the fusion lemma
-- (`nashWilliamsOn_of_sections`), and the well-founded induction on
-- the tree of a front block (`nashWilliams_of_front`).
-- Expected: exactly [propext, Classical.choice, Quot.sound] or a subset.
#print axioms Erdos592.IsFrontOn
#print axioms Erdos592.IsFront
#print axioms Erdos592.sectionAt
#print axioms Erdos592.NashWilliamsOn
#print axioms Erdos592.sectionAt_empty
#print axioms Erdos592.nashWilliams_iff_nashWilliamsOn_univ
#print axioms Erdos592.Block.sectionAt
#print axioms Erdos592.isFrontOn_section
#print axioms Erdos592.nashWilliamsOn_empty
#print axioms Erdos592.nashWilliamsOn_of_subset_singleton_empty
#print axioms Erdos592.nashWilliamsOn_of_mem_empty
#print axioms Erdos592.fusStep
#print axioms Erdos592.fusStep_spec
#print axioms Erdos592.fusSeq
#print axioms Erdos592.fusSeq_invariants
#print axioms Erdos592.fusSeq_step_mono
#print axioms Erdos592.fusSeq_mono
#print axioms Erdos592.fusSeq_sInf_strictMono
#print axioms Erdos592.exists_infinite_colour
#print axioms Erdos592.nashWilliamsOn_of_sections
#print axioms Erdos592.TreeOf
#print axioms Erdos592.isStrictOrder_initSeg
#print axioms Erdos592.no_chain_of_front
#print axioms Erdos592.tree_wellFoundedOn
#print axioms Erdos592.nashWilliams_of_front

-- Axiom audit for (R-dich) step 2 (continued): the Open Ramsey
-- reduction — Ellentuck-open sets, the Galvin–Prikry statement as a
-- `def`, and `nashWilliams_of_openRamsey` (thin Nash–Williams from
-- open Ramsey). Expected: exactly [propext, Classical.choice,
-- Quot.sound] or a subset.
#print axioms Erdos592.IsInitSegOf
#print axioms Erdos592.EllentuckOpen
#print axioms Erdos592.OpenRamsey
#print axioms Erdos592.exists_infinite_initSegOf_extension
#print axioms Erdos592.initSegOf_total
#print axioms Erdos592.nashWilliams_of_openRamsey

-- Axiom audit for brick 7 part 7 step 4: the (C) superincreasing-chain
-- tree family — static API. The S1 count vectors `[7, 671]`,
-- `[39, 127, 511]`, `[7, 31, 127, 511]` (common step total `T = 681`),
-- the closed-form interleaved leaf values
-- `7 + 3 * D_j + 3 * j + 3 * i + k`, lengths, non-emptiness, the
-- strictly increasing flattened terminal lists (`MemW`), block type
-- `1`, `WLT` order `2 < 3 < 4`, and pairwise `GoodPair`.
-- Expected: exactly [propext, Classical.choice, Quot.sound] or a subset.
#print axioms Erdos592.cVec
#print axioms Erdos592.cLeafListsGo
#print axioms Erdos592.cLeafLists
#print axioms Erdos592.cTree
#print axioms Erdos592.cVec_length
#print axioms Erdos592.cVec_pos
#print axioms Erdos592.cLeafListsGo_length
#print axioms Erdos592.cLeafLists_length
#print axioms Erdos592.cLeafListsGo_lengths
#print axioms Erdos592.cLeafLists_length_getElem
#print axioms Erdos592.cLeafListsGo_flatten_length
#print axioms Erdos592.cLeafLists_flatten_length
#print axioms Erdos592.cVec_sum
#print axioms Erdos592.cLeafListsGo_mem_nonempty
#print axioms Erdos592.cLeafLists_mem_nonempty
#print axioms Erdos592.cLeafListsGo_flatten_ge
#print axioms Erdos592.cLeafListsGo_flatten_pairwise
#print axioms Erdos592.cLeafLists_flatten_pairwise
#print axioms Erdos592.cTree_memW
#print axioms Erdos592.cTree_blk
#print axioms Erdos592.cTree_wlt
#print axioms Erdos592.cTree_goodPair

-- Axiom audit for brick 7 part 7 step 4 (continued): the (C) zero-bound
-- table and triple — the (C) table (all bounds `0`), the atPath API,
-- successor positions, the table spec, the combined triple table,
-- the initial state over the (C) triple (equal Φ's), and the reading
-- discharge for the (C) triple.
-- Expected: exactly [propext, Classical.choice, Quot.sound] or a subset.
#print axioms Erdos592.cTab
#print axioms Erdos592.cTab_root
#print axioms Erdos592.cTab_zero
#print axioms Erdos592.cTab_pair
#print axioms Erdos592.cTree_atPath_zero
#print axioms Erdos592.cTree_atPath_pair
#print axioms Erdos592.cTree_atPath_triple
#print axioms Erdos592.cTree_atPath_none_of_long
#print axioms Erdos592.cTree_succPositions
#print axioms Erdos592.cTab_spec
#print axioms Erdos592.cTripleTab
#print axioms Erdos592.cTripleTab_cons
#print axioms Erdos592.cTripleNode
#print axioms Erdos592.cTripleDatum
#print axioms Erdos592.cTripleTab_zero
#print axioms Erdos592.cTripleInitial
#print axioms Erdos592.cTriple_initial_phi
#print axioms Erdos592.threeTreeReading_cTriple

-- Axiom audit for brick 7 part 7 step 5 (2026-12-07 18:xx): the (C)
-- chain construction, first round + step/round index API — the initial
-- state mirrors, the round-1 focus helper and first balanced round,
-- and the per-tree step order / boundary rounds / room / freshness API
-- for the S1 family. Expected: exactly [propext, Classical.choice,
-- Quot.sound] or a subset.
#print axioms Erdos592.cTripleInitial_threeInv
#print axioms Erdos592.cTripleInitial_trees_created
#print axioms Erdos592.cTripleInitial_trees_nextSlot
#print axioms Erdos592.cTripleInitial_trees_quota
#print axioms Erdos592.cTripleInitial_trees_tab_zero
#print axioms Erdos592.cTripleInitial_trees_atPath_zero
#print axioms Erdos592.cTripleInitial_trees_bound
#print axioms Erdos592.cTripleInitial_trees_fund
#print axioms Erdos592.cTripleInitial_unfinished
#print axioms Erdos592.cTree_zero_atPath_pair
#print axioms Erdos592.SigmaGenTable.genData_cTripleTab
#print axioms Erdos592.stepFocusTableAt_of_cTree
#print axioms Erdos592.cBalancedRound_one
#print axioms Erdos592.cBalancedRound_of_boundRespecting_initial
#print axioms Erdos592.CStep
#print axioms Erdos592.cStepsGo
#print axioms Erdos592.cSteps
#print axioms Erdos592.cSteps_cons
#print axioms Erdos592.cStepsGo_length
#print axioms Erdos592.cSteps_length
#print axioms Erdos592.cStepsGo_step?
#print axioms Erdos592.cSteps_getElem?_succ_succ
#print axioms Erdos592.cSteps_head
#print axioms Erdos592.cSteps_step?
#print axioms Erdos592.cBoundarySteps
#print axioms Erdos592.cSteps_isFocus_iff
#print axioms Erdos592.cSteps_leaf_value
#print axioms Erdos592.cStep_room
#print axioms Erdos592.cStep_fresh
#print axioms Erdos592.cIsFocus
#print axioms Erdos592.cIsFocus_spec
#print axioms Erdos592.CRoundKind
#print axioms Erdos592.cRoundKind
#print axioms Erdos592.cRoundKind_spec
#print axioms Erdos592.cRound_focus_pattern

-- Axiom audit for (R-dich) step 3 (2026-12-07 20:xx): the pair game —
-- silent Builder rounds, the silent extension of a position by a
-- finite value set (positions monotone in initial segments,
-- `H`-bigness preserved by fresh extensions), the decision sets and
-- the game block lemma, and the dichotomy's Ramsey step in interface
-- form (thin Nash–Williams on the decision block, conditional on
-- `OpenRamsey`). Expected: exactly [propext, Classical.choice,
-- Quot.sound] or a subset.
#print axioms Erdos592.sort_insert_min'
#print axioms Erdos592.sort_prefix_of_isInitSeg_aux
#print axioms Erdos592.sort_prefix_of_isInitSeg
#print axioms Erdos592.isHBig_sort_singletons_aux
#print axioms Erdos592.isHBig_sort_singletons
#print axioms Erdos592.silentRound
#print axioms Erdos592.silentRound_movesArch
#print axioms Erdos592.silentRound_Δ
#print axioms Erdos592.extendSilent
#print axioms Erdos592.extendSilent_empty
#print axioms Erdos592.extendSilent_prefix_of_isInitSeg
#print axioms Erdos592.extendSilent_isHBig
#print axioms Erdos592.DecisionSet
#print axioms Erdos592.mem_decisionSet
#print axioms Erdos592.pairGameBlock
#print axioms Erdos592.pairGame_dichotomy

-- Axiom audit for (R-dich) step 4 (2026-12-07 21:xx): the finite-cover
-- corollary — the dichotomy theorem itself as a `def` (`RamseyDichotomy`,
-- at the completed-state level: `IsWinningArchitectOn` / `BuilderWinsOn`,
-- both monotone in the reservoir), the auxiliary colourings
-- `coverColoring`, the successive-dichotomy lemma
-- `exists_determined_shrinking`, and the corollary
-- `finite_cover_corollary` (a winning `σ₀` on `H₀` plus a finite cover
-- of the pairs gives an infinite `H ⊆ H₀` and a class with a strategy
-- winning for `χᵢ` on `H`). Expected: exactly [propext,
-- Classical.choice, Quot.sound] or a subset.
#print axioms Erdos592.PlaysIn
#print axioms Erdos592.CompleteStateReadingFree
#print axioms Erdos592.completeStateReading_free
#print axioms Erdos592.IsWinningArchitectOn
#print axioms Erdos592.isWinningArchitectOn_of_isWinningArchitect
#print axioms Erdos592.isWinningArchitectOn_mono
#print axioms Erdos592.BuilderWinsOn
#print axioms Erdos592.builderWinsOn_mono
#print axioms Erdos592.RamseyDichotomy
#print axioms Erdos592.coverColoring
#print axioms Erdos592.coverColoring_eq_one
#print axioms Erdos592.coverColoring_eq_zero_of_chi_ne_one
#print axioms Erdos592.coverColoring_eq_zero_of_notMem
#print axioms Erdos592.exists_determined_shrinking
#print axioms Erdos592.finite_cover_corollary

-- Axiom audit for (R-dich) step 5 (2026-12-07 22:xx): the position
-- induction's combination layer — the prefix toolkit
-- (`isPrefix_take_eq`, `take_isPrefix_take`, `isPrefix_total_gen`,
-- `isPrefix_take_of_le`, `map_injective_of_injective`,
-- `isPrefix_map_of_injective`), the sort-prefix converse
-- (`isInitSeg_insert_both`, `isInitSeg_of_sort_prefix_aux`,
-- `isInitSeg_of_sort_prefix`, `silentRound_injective`,
-- `extendSilent_prefix_iff`), the declaration blocks
-- (`DeclBlock`, `declBlock_isBlock`, `decisionSet_eq_declBlock`,
-- `declBlock_dichotomy`), suffix following
-- (`GamePlay.FollowsFrom`, `GamePlay.followsFrom_mono`,
-- `GamePlay.followsFrom_transfer`), and the two strategy-combination
-- lemmas (`combine_architect_winning`, `combine_builder_winning`).
-- Expected: exactly [propext, Classical.choice, Quot.sound] or a subset.
#print axioms Erdos592.isPrefix_take_eq
#print axioms Erdos592.take_isPrefix_take
#print axioms Erdos592.isPrefix_total_gen
#print axioms Erdos592.isPrefix_take_of_le
#print axioms Erdos592.map_injective_of_injective
#print axioms Erdos592.isPrefix_map_of_injective
#print axioms Erdos592.isInitSeg_insert_both
#print axioms Erdos592.isInitSeg_of_sort_prefix_aux
#print axioms Erdos592.isInitSeg_of_sort_prefix
#print axioms Erdos592.silentRound_injective
#print axioms Erdos592.extendSilent_prefix_iff
#print axioms Erdos592.DeclBlock
#print axioms Erdos592.declBlock_isBlock
#print axioms Erdos592.decisionSet_eq_declBlock
#print axioms Erdos592.declBlock_dichotomy
#print axioms Erdos592.GamePlay.FollowsFrom
#print axioms Erdos592.GamePlay.followsFrom_mono
#print axioms Erdos592.GamePlay.followsFrom_transfer
#print axioms Erdos592.combine_architect_winning
#print axioms Erdos592.combine_builder_winning

-- Axiom audit for (R-dich) step 6 (2026-12-07 23:xx): the per-move
-- assembly's uniform-winner step — the values of a play
-- (`GamePlay.vals`, with the decision set among the values of its
-- silent extension) and `uniform_winner_of_local_winners` (colouring
-- each decision set by its winner and applying thin Nash–Williams
-- inside the reservoir, via the relative `OpenRamsey H`, gives one
-- infinite `H' ⊆ H` and one uniform winner, through the two
-- strategy-combination lemmas). The relativization of `OpenRamsey`
-- to a reservoir (this round) is recorded in `Dichotomy.lean`'s
-- header; the statements it changed (`nashWilliams_of_openRamsey`,
-- `pairGame_dichotomy`, `declBlock_dichotomy`) keep their audit
-- entries above. Expected: exactly [propext, Classical.choice,
-- Quot.sound] or a subset.
#print axioms Erdos592.GamePlay.vals
#print axioms Erdos592.GamePlay.vals_nil
#print axioms Erdos592.GamePlay.vals_cons
#print axioms Erdos592.GamePlay.vals_append
#print axioms Erdos592.GamePlay.mem_vals
#print axioms Erdos592.GamePlay.vals_mono_of_prefix
#print axioms Erdos592.GamePlay.vals_extendSilent
#print axioms Erdos592.uniform_winner_of_local_winners

-- Axiom audit for (R-dich) step 7 (2026-12-07 23:xx): the diagonal
-- alignment lemma `diagonal_alignment` — given a determination
-- predicate monotone in the reservoir and shrinkable at every
-- decision point, one infinite diagonal `D ⊆ K` on whose tail beyond
-- `max u` every nonempty decision set `u ⊆ D` is determined. The
-- restriction to `u ⊆ D` is essential (then `max u` is a diagonal
-- element); see the design record in PROGRESS.md. Expected: exactly
-- [propext, Classical.choice, Quot.sound] or a subset.
#print axioms Erdos592.diagonal_alignment

-- Axiom audit for (R-dich) step 8 (2026-12-08 00:xx): the
-- per-position determination `determined_of_locally_determined` —
-- locally shrinkable determination at every decision point above `p`
-- (the position induction's input) plus the diagonal alignment plus
-- thin Nash–Williams inside the diagonal gives determination at `p`
-- itself on one infinite `H' ⊆ K`. Supporting pieces:
-- `DeterminedAt` (determination at a position, reservoir constraining
-- only the values beyond the position), `determinedAt_mono`
-- (monotone in the reservoir), and `vals_subset_prefix_union_tail`
-- (in an `H`-big play, post-decision-point values lie in the tail
-- beyond `max s`, which is what makes the diagonal tail usable).
-- Expected: exactly [propext, Classical.choice, Quot.sound] or a subset.
#print axioms Erdos592.DeterminedAt
#print axioms Erdos592.determinedAt_mono
#print axioms Erdos592.vals_subset_prefix_union_tail
#print axioms Erdos592.determined_of_locally_determined

-- Axiom audit for (R-dich) step 9 (2026-12-08 01:xx): the
-- per-position determination in reservoir form
-- `determinedAt_of_locally_determined` — the same assembly as step 8
-- (diagonal alignment + thin Nash–Williams inside the diagonal), but
-- concluding `DeterminedAt p H'` (the reservoir constrains only the
-- values beyond `p`) instead of the strong form (all values in `H'`,
-- vacuous when the position's own values are not in `H'`). The
-- reservoir form is what the position induction's `hshrink` consumes.
-- Supporting pieces: `mem_silent_gt_prefix` (silent values exceed the
-- position's values in an `H`-big play, so a decision set factoring a
-- play with values in `vals p ∪ H'` lies inside `H'`) and
-- `uniform_winner_of_local_winners_res` (the colouring + Ramsey +
-- combination argument in reservoir form; local winners only required
-- on decision sets inside the reservoir). `vals_subset_prefix_union_tail`
-- was generalized to the reservoir-form hypothesis (values beyond the
-- position in `D`).
-- Expected: exactly [propext, Classical.choice, Quot.sound] or a subset.
#print axioms Erdos592.mem_silent_gt_prefix
#print axioms Erdos592.uniform_winner_of_local_winners_res
#print axioms Erdos592.determinedAt_of_locally_determined

-- Axiom audit for (R-dich) step 10 (2026-12-08 02:xx): the move step
-- `determinedAt_of_move_step` (one Architect-turn position: reply
-- labels of cardinality `d + 1` form a block, diagonal alignment over
-- them, winner colouring on the diagonal tail, thin Nash–Williams
-- inside the diagonal, one-move combination) and the abstract
-- position induction `determinedAt_of_position_induction`
-- (well-founded induction on `InductionSuccessor`, across one
-- Architect move and the Builder's replies to the next decision
-- point; the measure and the game-structure inputs are hypotheses for
-- the production function to discharge). Supporting pieces:
-- `replyRound` (the reply round for a fixed move `d` and label `Δ`),
-- `mem_round_gt_prefix` / `vals_subset_round_union_tail` (round forms
-- of the silent-extension tail lemmas), `reply_Δ_subset_of_vals`
-- (a reply round's label lies in the reservoir), and
-- `combine_one_move_architect` / `combine_one_move_builder` (strategy
-- combination across one Architect move).
-- Expected: exactly [propext, Classical.choice, Quot.sound] or a subset.
#print axioms Erdos592.replyRound
#print axioms Erdos592.replyRound_movesArch
#print axioms Erdos592.replyRound_d
#print axioms Erdos592.replyRound_gSucc
#print axioms Erdos592.replyRound_Δ
#print axioms Erdos592.replyRound_eq_of_card
#print axioms Erdos592.GameRound.eq_of_fields
#print axioms Erdos592.mem_round_gt_prefix
#print axioms Erdos592.vals_subset_round_union_tail
#print axioms Erdos592.reply_Δ_subset_of_vals
#print axioms Erdos592.combine_one_move_architect
#print axioms Erdos592.combine_one_move_builder
#print axioms Erdos592.determinedAt_of_move_step
#print axioms Erdos592.InductionSuccessor
#print axioms Erdos592.determinedAt_of_position_induction
-- Pair-level dichotomy, conditional form (`pair_dichotomy_of_position_induction`:
-- the position induction at the empty position), and the replay step
-- (`PairStep` with its play / Φ / other-play API and the well-founded
-- measure order on three-tree states).
-- Expected: exactly [propext, Classical.choice, Quot.sound] or a subset.
#print axioms Erdos592.pair_dichotomy_of_position_induction
#print axioms Erdos592.PairStep
#print axioms Erdos592.pairStep_plays
#print axioms Erdos592.pairStep_totalPhi_decrease
#print axioms Erdos592.pairStep_plays_third
#print axioms Erdos592.pairStep_other_play
#print axioms Erdos592.pairStep_phi_wellFounded
-- Replay measure foundation (2026-12-08 04:xx round): Φ label-independence
-- (a step's Φ depends only on its tree-side data), step-position
-- uniqueness, the balanced-round parity assignment (round-to-step),
-- and the label-free ledger step / Φ decrease.
-- Expected: exactly [propext, Classical.choice, Quot.sound] or a subset.
#print axioms Erdos592.IterState.step_play_phi_indep
#print axioms Erdos592.IterState.leafStep_play_phi_indep
#print axioms Erdos592.ThreeIterState.stepFocus_trees_phi_indep
#print axioms Erdos592.ThreeIterState.stepFocus_totalPhi_indep
#print axioms Erdos592.ThreeIterState.stepLeaf_trees_phi_indep
#print axioms Erdos592.ThreeIterState.stepLeaf_totalPhi_indep
#print axioms Erdos592.IterState.step_parent_unique
#print axioms Erdos592.ThreeIterState.stepFocusTableAt_pairStep
#print axioms Erdos592.ThreeIterState.tableStepAt_pairStep
#print axioms Erdos592.ThreeIterState.stepFocusTableAt_plays_of_notMem
#print axioms Erdos592.ThreeIterState.tableStepAt_plays_of_notMem
#print axioms Erdos592.ThreeIterState.balancedRound_plays_pair
#print axioms Erdos592.IterState.step_ledgerStep_nolabel
#print axioms Erdos592.ThreeIterState.stepFocus_totalPhi_decrease_nolabel
-- Replay chains (2026-12-08 05:xx round): the relation-level replay —
-- `PairStep` folded over a whole play, with the play / Φ measure API
-- (never increases, strictly decreases on a nonempty chain),
-- composition, inversion, and the split at a concatenation point.
-- Expected: exactly [propext, Classical.choice, Quot.sound] or a subset.
#print axioms Erdos592.ReplayChain
#print axioms Erdos592.replayChain_plays
#print axioms Erdos592.replayChain_totalPhi_le
#print axioms Erdos592.replayChain_totalPhi_lt
#print axioms Erdos592.replayChain_single
#print axioms Erdos592.replayChain_append
#print axioms Erdos592.replayChain_snoc_inv
#print axioms Erdos592.replayChain_of_append
-- Reachability (2026-12-08 06:xx round): the reachability restriction
-- for fake successors — `PlayReachable` (state-indexed inductive) with
-- the `SilentInsert` relation (the state's pair play is the
-- step-round subsequence of the position) and the chain-extraction
-- API (a reachable position's step rounds form a replay chain from an
-- empty-play state; the total Φ never increases from that start),
-- plus the initial-state base case. Expected: exactly
-- [propext, Classical.choice, Quot.sound] or a subset.
#print axioms Erdos592.SilentInsert
#print axioms Erdos592.silentInsert_refl
#print axioms Erdos592.silentInsert_append_silentRound
#print axioms Erdos592.silentInsert_nil_of_all_silent
#print axioms Erdos592.silentInsert_append_silentList
#print axioms Erdos592.silentInsert_extendSilent
#print axioms Erdos592.silentInsert_append
#print axioms Erdos592.PlayReachable
#print axioms Erdos592.playReachable_chain
#print axioms Erdos592.playReachable_plays
#print axioms Erdos592.playReachable_totalPhi_le
#print axioms Erdos592.playReachable_nil_initial
-- RoundToChain (2026-12-08 07:xx round, step 15): the balanced-round-to-chain
-- exchange — bound monotonicity of focus-step legality/exactness, the
-- single-tree step transfer across synchronised states, recovery of the
-- step data a step value records, the non-stepping tree's field/bound
-- lemmas (focus and leaf), the σ-matching interface `MatchedAt`, the
-- step pullback across another tree's step, the table-step field/bound
-- lemmas, the pullback wrapper, and the main theorem that every balanced
-- round is a replay chain under `MatchedAt`. Expected: exactly
-- [propext, Classical.choice, Quot.sound] or a subset.
#print axioms Erdos592.FocusStep.isLegal_mono
#print axioms Erdos592.FocusStep.exact_mono
#print axioms Erdos592.IterState.step_transfer
#print axioms Erdos592.IterState.step_eq_recover
#print axioms Erdos592.ThreeIterState.stepFocus_trees_build_of_ne
#print axioms Erdos592.ThreeIterState.stepFocus_trees_tab_of_ne
#print axioms Erdos592.ThreeIterState.stepFocus_trees_region_of_ne
#print axioms Erdos592.ThreeIterState.stepFocus_trees_bound_of_ne
#print axioms Erdos592.ThreeIterState.stepFocus_other_bound_le
#print axioms Erdos592.ThreeIterState.stepFocus_bound_le
#print axioms Erdos592.ThreeIterState.stepLeaf_trees_build_of_ne
#print axioms Erdos592.ThreeIterState.stepLeaf_trees_tab_of_ne
#print axioms Erdos592.ThreeIterState.stepLeaf_trees_region_of_ne
#print axioms Erdos592.ThreeIterState.stepLeaf_trees_bound_of_ne
#print axioms Erdos592.ThreeIterState.stepLeaf_other_bound_le
#print axioms Erdos592.ThreeIterState.stepLeaf_bound_le
#print axioms Erdos592.SigmaGenTable.MatchedAt
#print axioms Erdos592.pairStep_pullback
#print axioms Erdos592.ThreeIterState.tableStepAt_trees_build_of_ne
#print axioms Erdos592.ThreeIterState.tableStepAt_trees_tab_of_ne
#print axioms Erdos592.ThreeIterState.tableStepAt_trees_region_of_ne
#print axioms Erdos592.ThreeIterState.tableStepAt_trees_fund_of_ne
#print axioms Erdos592.ThreeIterState.tableStepAt_other_bound_le
#print axioms Erdos592.ThreeIterState.tableStepAt_bound_le
#print axioms Erdos592.ThreeIterState.tableStepAt_source_threeInv
#print axioms Erdos592.stepFocusTableAt_pullback
#print axioms Erdos592.ThreeIterState.balancedRound_replayChain
#print axioms Erdos592.determinedAt_of_position_induction_reach
#print axioms Erdos592.pair_dichotomy_of_position_induction_reach
#print axioms Erdos592.playReachable_of_inductionSuccessor
#print axioms Erdos592.pairLowerTree
#print axioms Erdos592.pairUpperTree
#print axioms Erdos592.pairLowerTree_lt_pairUpperTree
#print axioms Erdos592.pairLowerTree_mem
#print axioms Erdos592.pairUpperTree_mem
#print axioms Erdos592.pairTrees_eq_of_mem
#print axioms Erdos592.PairStepOn
#print axioms Erdos592.pairStepOn_pairStep
#print axioms Erdos592.pairStep_pairStepOn
#print axioms Erdos592.ThreeIterState.stepFocusTableAt_pairStepOn
#print axioms Erdos592.ThreeIterState.tableStepAt_pairStepOn
#print axioms Erdos592.ThreeIterState.CanonicalBalancedRound
#print axioms Erdos592.ThreeIterState.canonicalBalancedRound_balancedRound
#print axioms Erdos592.ThreeIterState.canonicalBalancedRound_plays_pair
#print axioms Erdos592.replayTree
#print axioms Erdos592.replayTree_even
#print axioms Erdos592.replayTree_odd
#print axioms Erdos592.replayTree_succ_of_even
#print axioms Erdos592.canonicalBalancedRound_replayTree
#print axioms Erdos592.matchedAt_false_of_const_false
#print axioms Erdos592.no_matchedAt_hypothesis_of_const_false
#print axioms Erdos592.zero_mem_zero_cons_replicate
#print axioms Erdos592.schedTab_fields_of_all_zero
#print axioms Erdos592.ArchitectStrategy.ScheduleConsistentAt
#print axioms Erdos592.SigmaGenTable.matchedAt_of_scheduleConsistentAt
#print axioms Erdos592.SigmaGenTable.not_matchedAt_initial
#print axioms Erdos592.IterState.step_tab
#print axioms Erdos592.IterState.syncTwoRounds_tab
#print axioms Erdos592.IterState.leafStep_tab
#print axioms Erdos592.ThreeIterState.stepFocus_tab
#print axioms Erdos592.ThreeIterState.stepLeaf_tab
#print axioms Erdos592.ThreeIterState.stepFocusTableAt_tab
#print axioms Erdos592.ThreeIterState.tableStepAt_tab
#print axioms Erdos592.SchedReachable
#print axioms Erdos592.schedTripleInitial_trees_tab
#print axioms Erdos592.schedTabs_of_schedReachable
#print axioms Erdos592.ArchitectStrategy.ScheduleConsistent
#print axioms Erdos592.ThreeIterState.canonicalBalancedRound_replayChain_of_scheduleConsistent
#print axioms Erdos592.e1StepsGroupGo
#print axioms Erdos592.e1StepsOneGroup
#print axioms Erdos592.e1StepsGroups
#print axioms Erdos592.e1Steps
#print axioms Erdos592.e1StepsGroupGo_length
#print axioms Erdos592.e1StepsGroupGo_getElem?_leaf
#print axioms Erdos592.e1StepsGroupGo_getElem?_boundary
#print axioms Erdos592.e1Steps_cons
#print axioms Erdos592.e1Steps_getElem?_succ_succ
#print axioms Erdos592.e1Steps_head
#print axioms Erdos592.e1Steps_getElem?_leaf
#print axioms Erdos592.e1Steps_getElem?_firstBoundary
#print axioms Erdos592.e1_firstBoundary_singleton_zero
#print axioms Erdos592.e1_firstBoundary_singleton_one
#print axioms Erdos592.e1_firstBoundary_singleton_two
#print axioms Erdos592.e1_firstBoundary_singleton
#print axioms Erdos592.bfsStepsA
#print axioms Erdos592.bfsStepsBOne
#print axioms Erdos592.bfsStepsB
#print axioms Erdos592.bfsStepsCOne
#print axioms Erdos592.bfsStepsC
#print axioms Erdos592.bfsSteps
#print axioms Erdos592.bfsStepsA_length
#print axioms Erdos592.bfsStepsBOne_length
#print axioms Erdos592.bfsStepsB_length
#print axioms Erdos592.bfsStepsCOne_length
#print axioms Erdos592.bfsStepsC_length
#print axioms Erdos592.bfsSteps_length
#print axioms Erdos592.bfsStepsA_getElem?_focus
#print axioms Erdos592.bfsStepsBOne_getElem?_focus
#print axioms Erdos592.bfsStepsB_getElem?_focus
#print axioms Erdos592.bfsStepsCOne_getElem?_leaf
#print axioms Erdos592.bfsStepsC_getElem?_leaf
#print axioms Erdos592.bfsSteps_focus_of_lt
#print axioms Erdos592.bfsSteps_leaf_of_ge
#print axioms Erdos592.bfsFamGroups
#print axioms Erdos592.sort3
#print axioms Erdos592.bfsFamRoundRoomOK
#print axioms Erdos592.bfsFam_focusCount
#print axioms Erdos592.bfsFam_length
#print axioms Erdos592.bfsFam_round_focus
#print axioms Erdos592.bfsFam_round_leaf
#print axioms Erdos592.bfsFam_roundRoom
#print axioms Erdos592.bfsFamFocusC
#print axioms Erdos592.bfsFamFocusC_spec
#print axioms Erdos592.bfsFam_roundRoom_sorted
#print axioms Erdos592.sort3_abc
#print axioms Erdos592.sort3_acb
#print axioms Erdos592.sort3_cab
#print axioms Erdos592.sort3_bac
#print axioms Erdos592.sort3_bca
#print axioms Erdos592.sort3_cba
#print axioms Erdos592.bfsFam_round_order
#print axioms Erdos592.bfsStep_fresh
#print axioms Erdos592.e3F
#print axioms Erdos592.e3F_eq
#print axioms Erdos592.leafOffset
#print axioms Erdos592.e3LeafListsGo
#print axioms Erdos592.e3GroupsGo
#print axioms Erdos592.e3Groups
#print axioms Erdos592.e3Tree
#print axioms Erdos592.e3LeafListsGo_length
#print axioms Erdos592.e3LeafListsGo_lengths
#print axioms Erdos592.e3LeafListsGo_flatten_length
#print axioms Erdos592.e3LeafListsGo_flatten_ge
#print axioms Erdos592.e3LeafListsGo_flatten_lt
#print axioms Erdos592.e3LeafListsGo_flatten_pairwise
#print axioms Erdos592.e3LeafListsGo_mem_nonempty
#print axioms Erdos592.e3LeafListsGo_getElem?
#print axioms Erdos592.e3GroupsGo_length
#print axioms Erdos592.e3GroupsGo_flatten_ge
#print axioms Erdos592.e3GroupsGo_flatten_pairwise
#print axioms Erdos592.e3GroupsGo_flatten_length
#print axioms Erdos592.e3GroupsGo_mem_nonempty
#print axioms Erdos592.e3GroupsGo_getElem?
#print axioms Erdos592.e3Groups_length'
#print axioms Erdos592.e3Groups_length
#print axioms Erdos592.e3Groups_nonempty
#print axioms Erdos592.e3Groups_mem_nonempty
#print axioms Erdos592.e3Groups_flatten_length
#print axioms Erdos592.bfsFamGroups_all_pos
#print axioms Erdos592.bfsFamGroups_nonempty
#print axioms Erdos592.e3Tree_label
#print axioms Erdos592.e3Tree_children_length
#print axioms Erdos592.e3Tree_blk
#print axioms Erdos592.e3Tree_goodPair
#print axioms Erdos592.e3Tree_atPath_zero
#print axioms Erdos592.e3Tree_atPath_pair
#print axioms Erdos592.e3Tree_atPath_triple
#print axioms Erdos592.e3Tree_leaf_value
#print axioms Erdos592.e3Tree_memW
#print axioms Erdos592.e3Tree_leaf_count
#print axioms Erdos592.e3Tab
#print axioms Erdos592.e3Tab_root
#print axioms Erdos592.e3Tab_single
#print axioms Erdos592.e3Tab_pair
#print axioms Erdos592.e3Groups_zero_mem
#print axioms Erdos592.e3Tree_atPath_none_of_long
#print axioms Erdos592.e3Tab_spec
#print axioms Erdos592.e3TripleTab
#print axioms Erdos592.e3TripleTab_cons
#print axioms Erdos592.e3TripleNode
#print axioms Erdos592.e3TripleDatum
#print axioms Erdos592.e3TripleTab_zero
#print axioms Erdos592.bfsTripleInitial
#print axioms Erdos592.bfsTripleInitial_threeInv
#print axioms Erdos592.bfsTripleInitial_plays_empty
#print axioms Erdos592.bfsTripleInitial_trees_created
#print axioms Erdos592.bfsTripleInitial_trees_nextSlot
#print axioms Erdos592.bfsTripleInitial_trees_quota
#print axioms Erdos592.bfsTripleInitial_trees_tab_zero
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero
#print axioms Erdos592.bfsTripleInitial_trees_bound
#print axioms Erdos592.bfsTripleInitial_trees_fund
#print axioms Erdos592.bfsTripleInitial_unfinished
#print axioms Erdos592.SigmaGenTable.genData_e3TripleTab
#print axioms Erdos592.e3Groups_zero_length
#print axioms Erdos592.e3TripleNode_children_length
#print axioms Erdos592.e3Tree_zero_atPath_pair
#print axioms Erdos592.BuildState.isDesignated_zero_zero_of_initial_two
#print axioms Erdos592.e3_not_designated_one_after_first_create
#print axioms Erdos592.stepFocusTableAt_of_e3Tree
#print axioms Erdos592.bfsBalancedRound_one
#print axioms Erdos592.BfsLt
#print axioms Erdos592.bfsLt_irrefl
#print axioms Erdos592.bfsLt_trans
#print axioms Erdos592.bfsLt_trichotomy
#print axioms Erdos592.exists_bfsMin
#print axioms Erdos592.BuildState.IsBfsDesignated
#print axioms Erdos592.BuildState.exists_bfsDesignated
#print axioms Erdos592.BuildState.bfsDesignated_unique
#print axioms Erdos592.BuildState.isBfsDesignated_zero_of_initial
#print axioms Erdos592.BuildState.isBfsDesignated_one_of_initial_two
#print axioms Erdos592.bfsTripleInitial_bfsDesignated_zero
#print axioms Erdos592.IterState.BfsStep
#print axioms Erdos592.IterState.BfsLeafStep
#print axioms Erdos592.IterState.step_of_bfsStep
#print axioms Erdos592.IterState.leafStep_of_bfsLeafStep
#print axioms Erdos592.ThreeIterState.stepFocus_threeInv_bfs
#print axioms Erdos592.ThreeIterState.stepLeaf_threeInv_bfs
#print axioms Erdos592.ThreeIterState.BfsStepFocusTableAt
#print axioms Erdos592.ThreeIterState.bfsStepFocusTableAt_threeInv
#print axioms Erdos592.ThreeIterState.bfsStepFocusTableAt_follows
#print axioms Erdos592.ThreeIterState.bfsStepFocusTableAt_plays_length
#print axioms Erdos592.ThreeIterState.BfsStepLeafAt
#print axioms Erdos592.ThreeIterState.bfsStepLeafAt_threeInv
#print axioms Erdos592.ThreeIterState.bfsStepLeafAt_region_tree
#print axioms Erdos592.ThreeIterState.bfsStepLeafAt_fund
#print axioms Erdos592.ThreeIterState.bfsStepLeafAt_plays_length
#print axioms Erdos592.ThreeIterState.bfsStepLeafAt_follows
#print axioms Erdos592.ThreeIterState.BfsTableStepAt
#print axioms Erdos592.ThreeIterState.bfsTableStepAt_threeInv
#print axioms Erdos592.ThreeIterState.bfsTableStepAt_follows
#print axioms Erdos592.ThreeIterState.bfsTableStepAt_plays_length
#print axioms Erdos592.ThreeIterState.BfsBalancedRound
#print axioms Erdos592.ThreeIterState.bfsBalancedRound_plays_length
#print axioms Erdos592.ThreeIterState.bfsBalancedRound_threeInv
#print axioms Erdos592.ThreeIterState.bfsBalancedRound_length_eq
#print axioms Erdos592.ThreeIterState.bfsBalancedRound_separated
#print axioms Erdos592.ThreeIterState.bfsBalancedRound_follows
#print axioms Erdos592.ThreeIterState.BfsLeafRound
#print axioms Erdos592.ThreeIterState.bfsLeafRound_plays_length
#print axioms Erdos592.ThreeIterState.bfsLeafRound_threeInv
#print axioms Erdos592.ThreeIterState.bfsLeafRound_region_tree
#print axioms Erdos592.ThreeIterState.bfsLeafRound_fund
#print axioms Erdos592.ThreeIterState.BfsMixedRound
#print axioms Erdos592.ThreeIterState.bfsMixedRound_plays_length
#print axioms Erdos592.ThreeIterState.bfsMixedRound_threeInv
#print axioms Erdos592.ThreeIterState.bfsMixedRound_length_eq
#print axioms Erdos592.ThreeIterState.bfsMixedRound_separated
#print axioms Erdos592.ThreeIterState.BfsMixedRoundPair
#print axioms Erdos592.ThreeIterState.BfsMixedChain
#print axioms Erdos592.ThreeIterState.bfsMixedChain_threeInv_aux
#print axioms Erdos592.ThreeIterState.bfsMixedChain_threeInv
#print axioms Erdos592.ThreeIterState.bfsMixedChain_length_eq_aux
#print axioms Erdos592.ThreeIterState.bfsMixedChain_length_eq
#print axioms Erdos592.ThreeIterState.bfsMixedChain_separated
#print axioms Erdos592.ThreeIterState.BfsMixedChainCounted
#print axioms Erdos592.ThreeIterState.bfsMixedChainCounted_to_bfsMixedChain
#print axioms Erdos592.ThreeIterState.bfsMixedChain_counted_aux
#print axioms Erdos592.ThreeIterState.bfsMixedChain_counted
#print axioms Erdos592.e3TripleNodeOne
#print axioms Erdos592.e3TripleDatumOne
#print axioms Erdos592.e3Groups_one_mem
#print axioms Erdos592.e3Groups_one_length
#print axioms Erdos592.e3TripleTab_one
#print axioms Erdos592.SigmaGenTable.genData_e3TripleTab_one
#print axioms Erdos592.e3TripleNodeOne_children_length
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one
#print axioms Erdos592.bfsTripleInitial_trees_tab_one
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one
#print axioms Erdos592.ThreeIterState.stepFocus_tab_all
#print axioms Erdos592.BuildState.isBfsDesignated_one_of_initial_two_gen
#print axioms Erdos592.bfsBalancedRound_two
#print axioms Erdos592.e3Groups_zero_zero_mem
#print axioms Erdos592.e3TripleNodeZeroZero
#print axioms Erdos592.e3TripleDatumZeroZero
#print axioms Erdos592.e3TripleTab_zero_zero
#print axioms Erdos592.SigmaGenTable.genData_e3TripleTab_zero_zero
#print axioms Erdos592.e3TripleNodeZeroZero_children_length_zero
#print axioms Erdos592.e3TripleNodeZeroZero_children_length_one
#print axioms Erdos592.e3TripleNodeZeroZero_children_length_two
#print axioms Erdos592.e3TripleNodeZeroZero_label
#print axioms Erdos592.e3Tree_atPath_zero_zero
#print axioms Erdos592.bfsTripleInitial_trees_tab_zero_zero
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_zero
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_of_two_creates
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_zero_zero
#print axioms Erdos592.bfsBalancedRound_three
#print axioms Erdos592.ThreeIterState.stepLeaf_tab_all
#print axioms Erdos592.ThreeIterState.stepFocusTableAt_tab_all
#print axioms Erdos592.ThreeIterState.tableStepAt_tab_all
#print axioms Erdos592.ThreeIterState.balancedRound_tab
#print axioms Erdos592.ThreeIterState.bfsStepFocusTableAt_tab
#print axioms Erdos592.ThreeIterState.bfsTableStepAt_tab
#print axioms Erdos592.ThreeIterState.bfsBalancedRound_tab
#print axioms Erdos592.e3Groups_zero_one_mem
#print axioms Erdos592.e3TripleNodeZeroOne
#print axioms Erdos592.e3TripleDatumZeroOne
#print axioms Erdos592.e3TripleTab_zero_one
#print axioms Erdos592.SigmaGenTable.genData_e3TripleTab_zero_one
#print axioms Erdos592.e3TripleNodeZeroOne_children_length_zero
#print axioms Erdos592.e3TripleNodeZeroOne_children_length_one
#print axioms Erdos592.e3TripleNodeZeroOne_children_length_two
#print axioms Erdos592.e3TripleNodeZeroOne_label
#print axioms Erdos592.e3Tree_atPath_zero_one
#print axioms Erdos592.bfsTripleInitial_trees_tab_zero_one
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_of_three_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_of_four_creates
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_of_four_creates
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_zero_one
#print axioms Erdos592.bfsBalancedRound_four
#print axioms Erdos592.e3Groups_one_zero_mem
#print axioms Erdos592.e3TripleTab_one_zero
#print axioms Erdos592.SigmaGenTable.genData_e3TripleTab_one_zero
#print axioms Erdos592.e3TripleNodeOneZero_children_length_zero
#print axioms Erdos592.e3TripleNodeOneZero_children_length_one
#print axioms Erdos592.e3TripleNodeOneZero_children_length_two
#print axioms Erdos592.e3TripleNodeOneZero_label
#print axioms Erdos592.e3Tree_atPath_one_zero
#print axioms Erdos592.bfsTripleInitial_trees_tab_one_zero
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero
#print axioms Erdos592.e3Groups_zero_two_mem
#print axioms Erdos592.e3TripleTab_zero_two
#print axioms Erdos592.SigmaGenTable.genData_e3TripleTab_zero_two
#print axioms Erdos592.e3TripleNodeZeroTwo_children_length_one
#print axioms Erdos592.e3TripleNodeZeroTwo_children_length_two
#print axioms Erdos592.e3TripleNodeZeroTwo_label
#print axioms Erdos592.e3Tree_atPath_zero_two
#print axioms Erdos592.bfsTripleInitial_trees_tab_zero_two
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_zero
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_zero_two
#print axioms Erdos592.bfsBalancedRound_five
#print axioms Erdos592.bfsBalancedRound_six
#print axioms Erdos592.e3Groups_one_one_mem
#print axioms Erdos592.e3TripleTab_one_one
#print axioms Erdos592.SigmaGenTable.genData_e3TripleTab_one_one
#print axioms Erdos592.e3TripleNodeOneOne_children_length_zero
#print axioms Erdos592.e3TripleNodeOneOne_children_length_one
#print axioms Erdos592.e3TripleNodeOneOne_children_length_two
#print axioms Erdos592.e3TripleNodeOneOne_label
#print axioms Erdos592.e3Tree_atPath_one_one
#print axioms Erdos592.bfsTripleInitial_trees_tab_one_one
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one
#print axioms Erdos592.e3Groups_zero_three_mem
#print axioms Erdos592.e3TripleTab_zero_three
#print axioms Erdos592.SigmaGenTable.genData_e3TripleTab_zero_three
#print axioms Erdos592.e3TripleNodeZeroThree_children_length_two
#print axioms Erdos592.e3TripleNodeZeroThree_label
#print axioms Erdos592.e3Tree_atPath_zero_three
#print axioms Erdos592.bfsTripleInitial_trees_tab_zero_three
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_of_five_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_of_five_creates
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_of_five_creates
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_one
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_zero_five
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_zero_three
#print axioms Erdos592.e3Groups_one_two_mem
#print axioms Erdos592.e3TripleTab_one_two
#print axioms Erdos592.SigmaGenTable.genData_e3TripleTab_one_two
#print axioms Erdos592.e3TripleNodeOneTwo_children_length_zero
#print axioms Erdos592.e3TripleNodeOneTwo_children_length_one
#print axioms Erdos592.e3TripleNodeOneTwo_children_length_two
#print axioms Erdos592.e3TripleNodeOneTwo_label
#print axioms Erdos592.e3Tree_atPath_one_two
#print axioms Erdos592.bfsTripleInitial_trees_tab_one_two
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_two
#print axioms Erdos592.e3Groups_one_three_mem
#print axioms Erdos592.e3TripleTab_one_three
#print axioms Erdos592.SigmaGenTable.genData_e3TripleTab_one_three
#print axioms Erdos592.e3TripleNodeOneThree_children_length_zero
#print axioms Erdos592.e3TripleNodeOneThree_children_length_one
#print axioms Erdos592.e3TripleNodeOneThree_children_length_two
#print axioms Erdos592.e3TripleNodeOneThree_label
#print axioms Erdos592.e3Tree_atPath_one_three
#print axioms Erdos592.bfsTripleInitial_trees_tab_one_three
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_three
#print axioms Erdos592.e3Groups_one_four_mem
#print axioms Erdos592.e3TripleTab_one_four
#print axioms Erdos592.SigmaGenTable.genData_e3TripleTab_one_four
#print axioms Erdos592.e3TripleNodeOneFour_children_length_zero
#print axioms Erdos592.e3TripleNodeOneFour_children_length_one
#print axioms Erdos592.e3TripleNodeOneFour_children_length_two
#print axioms Erdos592.e3TripleNodeOneFour_label
#print axioms Erdos592.e3Tree_atPath_one_four
#print axioms Erdos592.bfsTripleInitial_trees_tab_one_four
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_four
#print axioms Erdos592.e3Groups_one_five_mem
#print axioms Erdos592.e3TripleTab_one_five
#print axioms Erdos592.SigmaGenTable.genData_e3TripleTab_one_five
#print axioms Erdos592.e3TripleNodeOneFive_children_length_zero
#print axioms Erdos592.e3TripleNodeOneFive_children_length_one
#print axioms Erdos592.e3TripleNodeOneFive_label
#print axioms Erdos592.e3Tree_atPath_one_five
#print axioms Erdos592.bfsTripleInitial_trees_tab_one_five
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_five
#print axioms Erdos592.e3Groups_one_six_mem
#print axioms Erdos592.e3TripleTab_one_six
#print axioms Erdos592.SigmaGenTable.genData_e3TripleTab_one_six
#print axioms Erdos592.e3TripleNodeOneSix_children_length_zero
#print axioms Erdos592.e3TripleNodeOneSix_label
#print axioms Erdos592.e3Tree_atPath_one_six
#print axioms Erdos592.bfsTripleInitial_trees_tab_one_six
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_six
#print axioms Erdos592.BuildState.isBfsDesignated_one_two_of_six_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_of_six_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_of_six_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_three_of_seven_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_two_of_seven_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_of_seven_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_four_of_eight_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_three_of_eight_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_two_of_eight_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_five_of_nine_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_four_of_nine_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_three_of_nine_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_six_of_ten_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_five_of_ten_creates
#print axioms Erdos592.BuildState.isBfsDesignated_one_four_of_ten_creates
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_two
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_one_six
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_zero_six
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_three
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_two_seven
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_one_seven
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_four
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_three_eight
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_two_eight
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_five
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_four_nine
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_three_nine
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_six
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_five_ten
#print axioms Erdos592.bfsStepFocusTableAt_of_e3Tree_one_four_ten
#print axioms Erdos592.bfsBalancedRound_eleven
#print axioms Erdos592.bfsBalancedRound_seven
#print axioms Erdos592.bfsBalancedRound_eight
#print axioms Erdos592.bfsBalancedRound_nine
#print axioms Erdos592.bfsBalancedRound_ten
#print axioms Erdos592.e3Tree_atPath_zero_zero_zero
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_zero_zero
#print axioms Erdos592.ThreeIterState.stepLeaf_play_entries_of_eq
#print axioms Erdos592.ThreeIterState.stepLeaf_play_entries_of_ne
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_zero_of_eleven_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_zero_of_eleven_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_zero_of_eleven_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_zero_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_zero_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_zero_t2
#print axioms Erdos592.bfsLeafRound_twelve
#print axioms Erdos592.e3Tree_atPath_zero_zero_one
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_zero_one
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_one_of_twelve_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_one_of_twelve_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_one_of_twelve_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_one_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_one_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_one_t2
#print axioms Erdos592.bfsLeafRound_thirteen
#print axioms Erdos592.e3Tree_atPath_zero_zero_two
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_zero_two
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_two_of_thirteen_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_two_of_thirteen_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_two_of_thirteen_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_two_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_two_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_two_t2
#print axioms Erdos592.bfsLeafRound_fourteen
#print axioms Erdos592.e3Tree_atPath_zero_zero_three
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_zero_three
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_three_of_fourteen_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_three_of_fourteen_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_three_of_fourteen_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_three_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_three_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_three_t2
#print axioms Erdos592.bfsLeafRound_fifteen
#print axioms Erdos592.e3Tree_atPath_zero_zero_four
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_zero_four
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_four_of_fifteen_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_four_of_fifteen_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_four_of_fifteen_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_four_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_four_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_four_t2
#print axioms Erdos592.bfsLeafRound_sixteen
#print axioms Erdos592.e3Tree_atPath_zero_zero_five
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_zero_five
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_five_of_sixteen_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_five_of_sixteen_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_five_of_sixteen_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_five_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_five_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_five_t2
#print axioms Erdos592.bfsLeafRound_seventeen
#print axioms Erdos592.e3Tree_atPath_zero_zero_six
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_zero_six
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_six_of_seventeen_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_six_of_seventeen_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_six_of_seventeen_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_six_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_six_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_six_t2
#print axioms Erdos592.bfsLeafRound_eighteen
#print axioms Erdos592.e3Tree_atPath_zero_zero_seven
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_zero_seven
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_seven_of_eighteen_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_seven_of_eighteen_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_seven_of_eighteen_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_seven_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_seven_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_seven_t2
#print axioms Erdos592.bfsLeafRound_nineteen
#print axioms Erdos592.e3Tree_atPath_zero_zero_eight
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_zero_eight
#print axioms Erdos592.e3Tree_atPath_zero_one_zero
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_zero
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_eight_of_nineteen_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_zero_of_nineteen_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_eight_of_nineteen_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_eight_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_zero_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_eight_t2
#print axioms Erdos592.bfsLeafRound_twenty
#print axioms Erdos592.e3Tree_atPath_zero_zero_nine
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_zero_nine
#print axioms Erdos592.e3Tree_atPath_zero_one_one
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_one
#print axioms Erdos592.e3Tree_atPath_zero_one_zero_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_zero_t2
#print axioms Erdos592.BuildState.isBfsDesignated_zero_zero_nine_of_twenty_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_one_of_twenty_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_zero_of_twenty_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_zero_nine_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_one_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_zero_t2
#print axioms Erdos592.bfsLeafRound_twenty_one
#print axioms Erdos592.e3Tree_atPath_zero_one_zero_t0
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_zero_t0
#print axioms Erdos592.e3Tree_atPath_zero_one_two
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_two
#print axioms Erdos592.e3Tree_atPath_zero_one_one_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_one_t2
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_zero_of_twenty_one_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_two_of_twenty_one_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_one_of_twenty_one_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_zero_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_two_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_one_t2
#print axioms Erdos592.bfsLeafRound_twenty_two
#print axioms Erdos592.e3Tree_atPath_zero_one_one_t0
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_one_t0
#print axioms Erdos592.e3Tree_atPath_zero_one_three
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_three
#print axioms Erdos592.e3Tree_atPath_zero_one_two_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_two_t2
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_one_of_twenty_two_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_three_of_twenty_two_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_two_of_twenty_two_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_one_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_three_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_two_t2
#print axioms Erdos592.bfsLeafRound_twenty_three
#print axioms Erdos592.e3Tree_atPath_zero_one_two_t0
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_two_t0
#print axioms Erdos592.e3Tree_atPath_zero_one_four
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_four
#print axioms Erdos592.e3Tree_atPath_zero_one_three_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_three_t2
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_two_of_twenty_three_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_four_of_twenty_three_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_three_of_twenty_three_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_two_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_four_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_three_t2
#print axioms Erdos592.bfsLeafRound_twenty_four
#print axioms Erdos592.e3Tree_atPath_zero_one_three_t0
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_three_t0
#print axioms Erdos592.e3Tree_atPath_zero_one_five
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_five
#print axioms Erdos592.e3Tree_atPath_zero_one_four_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_four_t2
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_three_of_twenty_four_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_five_of_twenty_four_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_four_of_twenty_four_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_three_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_five_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_four_t2
#print axioms Erdos592.bfsLeafRound_twenty_five
#print axioms Erdos592.e3Tree_atPath_zero_one_four_t0
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_four_t0
#print axioms Erdos592.e3Tree_atPath_zero_one_six
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_six
#print axioms Erdos592.e3Tree_atPath_zero_one_five_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_five_t2
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_four_of_twenty_five_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_six_of_twenty_five_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_five_of_twenty_five_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_four_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_six_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_five_t2
#print axioms Erdos592.bfsLeafRound_twenty_six
#print axioms Erdos592.e3Tree_atPath_zero_one_five_t0
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_five_t0
#print axioms Erdos592.e3Tree_atPath_zero_one_seven
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_seven
#print axioms Erdos592.e3Tree_atPath_zero_one_six_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_six_t2
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_five_of_twenty_six_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_seven_of_twenty_six_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_six_of_twenty_six_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_five_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_seven_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_six_t2
#print axioms Erdos592.bfsLeafRound_twenty_seven
#print axioms Erdos592.e3Tree_atPath_zero_one_six_t0
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_six_t0
#print axioms Erdos592.e3Tree_atPath_zero_one_eight
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_eight
#print axioms Erdos592.e3Tree_atPath_zero_one_seven_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_seven_t2
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_six_of_twenty_seven_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_eight_of_twenty_seven_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_seven_of_twenty_seven_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_six_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_eight_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_seven_t2
#print axioms Erdos592.bfsLeafRound_twenty_eight
#print axioms Erdos592.e3Tree_atPath_zero_one_seven_t0
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_seven_t0
#print axioms Erdos592.e3Tree_atPath_zero_one_nine
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_nine
#print axioms Erdos592.e3Tree_atPath_zero_one_eight_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_eight_t2
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_seven_of_twenty_eight_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_nine_of_twenty_eight_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_eight_of_twenty_eight_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_seven_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_nine_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_eight_t2
#print axioms Erdos592.bfsLeafRound_twenty_nine
#print axioms Erdos592.e3Tree_atPath_zero_one_eight_t0
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_eight_t0
#print axioms Erdos592.e3Tree_atPath_zero_one_ten
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_ten
#print axioms Erdos592.e3Tree_atPath_zero_one_nine_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_nine_t2
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_eight_of_twenty_nine_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_ten_of_twenty_nine_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_nine_of_twenty_nine_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_eight_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_ten_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_nine_t2
#print axioms Erdos592.bfsLeafRound_thirty
#print axioms Erdos592.e3Tree_atPath_zero_one_nine_t0
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_nine_t0
#print axioms Erdos592.e3Tree_atPath_zero_one_eleven
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_eleven
#print axioms Erdos592.e3Tree_atPath_zero_one_ten_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_ten_t2
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_nine_of_thirty_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_eleven_of_thirty_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_ten_of_thirty_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_nine_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_eleven_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_ten_t2
#print axioms Erdos592.bfsLeafRound_thirty_one
#print axioms Erdos592.e3Tree_atPath_zero_one_ten_t0
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_ten_t0
#print axioms Erdos592.e3Tree_atPath_zero_two_zero
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_zero
#print axioms Erdos592.e3Tree_atPath_zero_one_eleven_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_eleven_t2
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_ten_of_thirty_one_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_zero_of_thirty_one_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_eleven_of_thirty_one_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_ten_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_zero_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_eleven_t2
#print axioms Erdos592.bfsLeafRound_thirty_two
#print axioms Erdos592.e3Tree_atPath_one_zero_zero
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_zero
#print axioms Erdos592.e3Tree_atPath_zero_two_one
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_one
#print axioms Erdos592.e3Tree_atPath_zero_one_twelve_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_one_twelve_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_zero_of_thirty_two_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_one_of_thirty_two_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_one_twelve_of_thirty_two_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_zero_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_one_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_one_twelve_t2
#print axioms Erdos592.bfsLeafRound_thirty_three
#print axioms Erdos592.BuildState.nextSlot_eq_of_subset
#print axioms Erdos592.BuildState.isBfsDesignated_of_table
#print axioms Erdos592.e3Tree_atPath_one_zero_one
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_one
#print axioms Erdos592.e3Tree_atPath_zero_two_two
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_two
#print axioms Erdos592.e3Tree_atPath_zero_two_zero_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_zero_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_one_of_thirty_three_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_two_of_thirty_three_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_zero_of_thirty_three_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_one_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_two_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_zero_t2_t2
#print axioms Erdos592.bfsLeafRound_thirty_four
#print axioms Erdos592.e3Tree_atPath_one_zero_two
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_two
#print axioms Erdos592.e3Tree_atPath_zero_two_three
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_three
#print axioms Erdos592.e3Tree_atPath_zero_two_one_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_one_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_two_of_thirty_four_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_three_of_thirty_four_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_one_of_thirty_four_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_two_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_three_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_one_t2_t2
#print axioms Erdos592.bfsLeafRound_thirty_five
#print axioms Erdos592.e3Tree_atPath_one_zero_three
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_three
#print axioms Erdos592.e3Tree_atPath_zero_two_four
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_four
#print axioms Erdos592.e3Tree_atPath_zero_two_two_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_two_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_three_of_thirty_five_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_four_of_thirty_five_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_two_of_thirty_five_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_three_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_four_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_two_t2_t2
#print axioms Erdos592.bfsLeafRound_thirty_six
#print axioms Erdos592.e3Tree_atPath_one_zero_four
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_four
#print axioms Erdos592.e3Tree_atPath_zero_two_five
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_five
#print axioms Erdos592.e3Tree_atPath_zero_two_three_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_three_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_four_of_thirty_six_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_five_of_thirty_six_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_three_of_thirty_six_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_four_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_five_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_three_t2_t2
#print axioms Erdos592.bfsLeafRound_thirty_seven
#print axioms Erdos592.e3Tree_atPath_one_zero_five
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_five
#print axioms Erdos592.e3Tree_atPath_zero_two_six
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_six
#print axioms Erdos592.e3Tree_atPath_zero_two_four_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_four_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_five_of_thirty_seven_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_six_of_thirty_seven_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_four_of_thirty_seven_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_five_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_six_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_four_t2_t2
#print axioms Erdos592.bfsLeafRound_thirty_eight
#print axioms Erdos592.e3Tree_atPath_one_zero_six
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_six
#print axioms Erdos592.e3Tree_atPath_zero_two_seven
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_seven
#print axioms Erdos592.e3Tree_atPath_zero_two_five_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_five_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_six_of_thirty_eight_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_seven_of_thirty_eight_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_five_of_thirty_eight_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_six_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_seven_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_five_t2_t2
#print axioms Erdos592.bfsLeafRound_thirty_nine
#print axioms Erdos592.e3Tree_atPath_one_zero_seven
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_seven
#print axioms Erdos592.e3Tree_atPath_zero_two_eight
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_eight
#print axioms Erdos592.e3Tree_atPath_zero_two_six_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_six_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_seven_of_thirty_nine_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_eight_of_thirty_nine_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_six_of_thirty_nine_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_seven_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_eight_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_six_t2_t2
#print axioms Erdos592.bfsLeafRound_forty
#print axioms Erdos592.e3Tree_atPath_one_zero_eight
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_eight
#print axioms Erdos592.e3Tree_atPath_zero_two_nine
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_nine
#print axioms Erdos592.e3Tree_atPath_zero_two_seven_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_seven_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_eight_of_forty_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_nine_of_forty_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_seven_of_forty_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_eight_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_nine_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_seven_t2_t2
#print axioms Erdos592.bfsLeafRound_forty_one
#print axioms Erdos592.e3Tree_atPath_one_zero_nine
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_nine
#print axioms Erdos592.e3Tree_atPath_zero_two_ten
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_ten
#print axioms Erdos592.e3Tree_atPath_zero_two_eight_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_eight_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_nine_of_forty_one_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_ten_of_forty_one_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_eight_of_forty_one_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_nine_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_ten_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_eight_t2_t2
#print axioms Erdos592.bfsLeafRound_forty_two
#print axioms Erdos592.e3Tree_atPath_one_zero_ten
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_ten
#print axioms Erdos592.e3Tree_atPath_zero_two_eleven
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_eleven
#print axioms Erdos592.e3Tree_atPath_zero_two_nine_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_nine_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_ten_of_forty_two_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_eleven_of_forty_two_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_nine_of_forty_two_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_ten_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_eleven_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_nine_t2_t2
#print axioms Erdos592.bfsLeafRound_forty_three
#print axioms Erdos592.e3Tree_atPath_one_zero_eleven
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_eleven
#print axioms Erdos592.e3Tree_atPath_zero_two_twelve
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_twelve
#print axioms Erdos592.e3Tree_atPath_zero_two_ten_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_ten_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_eleven_of_forty_three_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_twelve_of_forty_three_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_ten_of_forty_three_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_eleven_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_twelve_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_ten_t2_t2
#print axioms Erdos592.bfsLeafRound_forty_four
#print axioms Erdos592.e3Tree_atPath_one_zero_twelve
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_twelve
#print axioms Erdos592.e3Tree_atPath_zero_two_thirteen
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_thirteen
#print axioms Erdos592.e3Tree_atPath_zero_two_eleven_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_eleven_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_twelve_of_forty_four_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_thirteen_of_forty_four_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_eleven_of_forty_four_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_twelve_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_thirteen_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_eleven_t2_t2
#print axioms Erdos592.bfsLeafRound_forty_five
#print axioms Erdos592.e3Tree_atPath_one_zero_thirteen
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_thirteen
#print axioms Erdos592.e3Tree_atPath_zero_two_fourteen
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_fourteen
#print axioms Erdos592.e3Tree_atPath_zero_two_twelve_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_twelve_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_thirteen_of_forty_five_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_fourteen_of_forty_five_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_twelve_of_forty_five_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_thirteen_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_fourteen_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_twelve_t2_t2
#print axioms Erdos592.bfsLeafRound_forty_six
#print axioms Erdos592.e3Tree_atPath_one_zero_fourteen
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_fourteen
#print axioms Erdos592.e3Tree_atPath_zero_two_fifteen
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_fifteen
#print axioms Erdos592.e3Tree_atPath_zero_two_thirteen_t2
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_two_thirteen_t2
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_fourteen_of_forty_six_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_fifteen_of_forty_six_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_two_thirteen_of_forty_six_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_fourteen_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_fifteen_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_two_thirteen_t2_t2
#print axioms Erdos592.bfsLeafRound_forty_seven
#print axioms Erdos592.e3Tree_atPath_one_one_zero
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_zero
#print axioms Erdos592.e3Tree_atPath_one_zero_zero_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_zero_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_zero
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_zero
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_zero_of_forty_seven_creates_t0
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_zero_of_forty_seven_creates_t1
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_zero_of_forty_seven_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_zero_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_zero_t1_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_zero_t2
#print axioms Erdos592.bfsLeafRound_forty_eight
#print axioms Erdos592.e3Tree_atPath_one_one_one
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_one
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_one_of_forty_eight_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_one_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_one_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_one_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_one_of_forty_eight_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_one_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_one
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_one
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_one_of_forty_eight_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_one_t2
#print axioms Erdos592.bfsLeafRound_forty_nine
#print axioms Erdos592.e3Tree_atPath_one_one_two
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_two
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_two_of_forty_nine_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_two_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_two_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_two_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_two_of_forty_nine_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_two_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_two
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_two
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_two_of_forty_nine_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_two_t2
#print axioms Erdos592.bfsLeafRound_fifty
#print axioms Erdos592.e3Tree_atPath_one_one_three
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_three
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_three_of_fifty_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_three_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_three_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_three_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_three_of_fifty_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_three_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_three
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_three
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_three_of_fifty_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_three_t2
#print axioms Erdos592.bfsLeafRound_fifty_one
#print axioms Erdos592.e3Tree_atPath_one_one_four
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_four
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_four_of_fifty_one_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_four_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_four_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_four_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_four_of_fifty_one_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_four_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_four
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_four
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_four_of_fifty_one_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_four_t2
#print axioms Erdos592.bfsLeafRound_fifty_two
#print axioms Erdos592.e3Tree_atPath_one_one_five
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_five
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_five_of_fifty_two_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_five_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_five_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_five_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_five_of_fifty_two_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_five_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_five
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_five
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_five_of_fifty_two_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_five_t2
#print axioms Erdos592.bfsLeafRound_fifty_three
#print axioms Erdos592.e3Tree_atPath_one_one_six
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_six
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_six_of_fifty_three_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_six_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_six_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_six_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_six_of_fifty_three_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_six_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_six
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_six
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_six_of_fifty_three_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_six_t2
#print axioms Erdos592.bfsLeafRound_fifty_four
#print axioms Erdos592.e3Tree_atPath_one_one_seven
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_seven
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_seven_of_fifty_four_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_seven_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_seven_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_seven_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_seven_of_fifty_four_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_seven_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_seven
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_seven
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_seven_of_fifty_four_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_seven_t2
#print axioms Erdos592.bfsLeafRound_fifty_five
#print axioms Erdos592.e3Tree_atPath_one_one_eight
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_eight
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_eight_of_fifty_five_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_eight_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_eight_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_eight_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_eight_of_fifty_five_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_eight_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_eight
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_eight
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_eight_of_fifty_five_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_eight_t2
#print axioms Erdos592.bfsLeafRound_fifty_six
#print axioms Erdos592.e3Tree_atPath_one_one_nine
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_nine
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_nine_of_fifty_six_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_nine_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_nine_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_nine_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_nine_of_fifty_six_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_nine_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_nine
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_nine
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_nine_of_fifty_six_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_nine_t2
#print axioms Erdos592.bfsLeafRound_fifty_seven
#print axioms Erdos592.e3Tree_atPath_one_one_ten
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_ten
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_ten_of_fifty_seven_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_ten_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_ten_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_ten_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_ten_of_fifty_seven_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_ten_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_ten
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_ten
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_ten_of_fifty_seven_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_ten_t2
#print axioms Erdos592.bfsLeafRound_fifty_eight
#print axioms Erdos592.e3Tree_atPath_one_one_eleven
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_eleven
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_eleven_of_fifty_eight_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_eleven_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_eleven_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_eleven_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_eleven_of_fifty_eight_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_eleven_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_eleven
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_eleven
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_eleven_of_fifty_eight_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_eleven_t2
#print axioms Erdos592.bfsLeafRound_fifty_nine
#print axioms Erdos592.e3Tree_atPath_one_one_twelve
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_twelve
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_twelve_of_fifty_nine_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_twelve_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_twelve_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_twelve_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_twelve_of_fifty_nine_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_twelve_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_twelve
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_twelve
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_twelve_of_fifty_nine_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_twelve_t2
#print axioms Erdos592.bfsLeafRound_sixty
#print axioms Erdos592.e3Tree_atPath_one_one_thirteen
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_thirteen
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_thirteen_of_sixty_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_thirteen_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_thirteen_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_thirteen_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_thirteen_of_sixty_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_thirteen_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_thirteen
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_thirteen
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_thirteen_of_sixty_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_thirteen_t2
#print axioms Erdos592.bfsLeafRound_sixty_one
#print axioms Erdos592.e3Tree_atPath_one_one_fourteen
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_fourteen
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_fourteen_of_sixty_one_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_fourteen_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_fourteen_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_fourteen_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_fourteen_of_sixty_one_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_fourteen_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_fourteen
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_fourteen
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_fourteen_of_sixty_one_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_fourteen_t2
#print axioms Erdos592.bfsLeafRound_sixty_two
#print axioms Erdos592.e3Tree_atPath_one_one_fifteen
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_one_fifteen
#print axioms Erdos592.BuildState.isBfsDesignated_one_one_fifteen_of_sixty_two_creates_t0
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_one_fifteen_t0
#print axioms Erdos592.e3Tree_atPath_one_zero_fifteen_t1
#print axioms Erdos592.bfsTripleInitial_trees_atPath_one_zero_fifteen_t1
#print axioms Erdos592.BuildState.isBfsDesignated_one_zero_fifteen_of_sixty_two_creates_t1
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_one_zero_fifteen_t1_t1
#print axioms Erdos592.e3Tree_atPath_zero_three_fifteen
#print axioms Erdos592.bfsTripleInitial_trees_atPath_zero_three_fifteen
#print axioms Erdos592.BuildState.isBfsDesignated_zero_three_fifteen_of_sixty_two_creates_t2
#print axioms Erdos592.bfsStepLeafAt_of_e3Tree_zero_three_fifteen_t2
#print axioms Erdos592.bfsLeafRound_sixty_three

-- Axiom audit for AssemblyEM (Erdős–Milner reduction, mod hSpecial)
#print axioms Erdos592.EM.R1_proved
#print axioms Erdos592.EM.classRefinement
#print axioms Erdos592.EM.em_reduction
#print axioms Erdos592.EM.emReductionTri_of_hSpecial
#print axioms Erdos592.EM.emReductionNoTri_of_hSpecial
#print axioms Erdos592.EM.not_emReduction_const_one
#print axioms Erdos592.EM.gammaThree_of_treeAssemblyTri
#print axioms Erdos592.EM.gammaThree_of_treeAssemblyNoTri
#print axioms Erdos592.EM.erdos592GammaThree_of_conditionalTri
