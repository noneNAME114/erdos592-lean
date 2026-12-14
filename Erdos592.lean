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
import Erdos592.AssemblyApi43
import Erdos592.AssemblyApi44
import Erdos592.AssemblyApi45
import Erdos592.AssemblyApi46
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
import Erdos592.AssemblyBfsOrderLeaf18
import Erdos592.AssemblyBfsOrderLeaf19
import Erdos592.AssemblyBfsOrderLeaf20
import Erdos592.AssemblyBfsOrderLeaf21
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
import Erdos592.AssemblyRounds13
import Erdos592.AssemblyRounds14
import Erdos592.AssemblyRounds15
import Erdos592.AssemblyRounds16
import Erdos592.Dichotomy

/-!
# Erdos592 — Lean formalisation of Erdős Problem 592

Brick 0: the statement. See `Erdos592/Statement.lean`.
Brick 1: basic API. See `Erdos592/Basic.lean`, `Erdos592/InfiniteRamsey.lean`
and `Erdos592/Bridge.lean` (bridge to the formal-conjectures encodings).
Brick 2: Schipperus's `W_γ` trees. See `Erdos592/WTree.lean` and
`Erdos592/WOrder.lean` (the order on `W_γ`), `Erdos592/WOrderTotal.lean`
(the strict total order) and `Erdos592/WOrderType.lean` (well-foundedness
of the order and the order type `ot(W_γ)`, with `ot(W_0) = ω`), and
`Erdos592/WOrderSucc.lean` (relabelling of terminal values, the
`W_γ(H)`-invariance for tail sets, and the order type of the trees
with a given number of successors).
Brick 3 (part 1): convex partitions of `Seq T`, the sets `X(T,D)` and
`G(T,D)`, splitting nodes, and the `Δ`-labels. See `Erdos592/WDelta.lean`.
Brick 3 (part 2): the lexicographic order `<_lex` on nodes, the `good`
partitions, and the reconstruction propositions ("`Δ` determines `G`").
See `Erdos592/WLex.lean`.
Brick 3 (part 3, first half): finiteness of `δ_x(D)` under a strictly
monotone ladder. See the `DeltaFinite` section of `Erdos592/WLex.lean`.
Brick 3 (part 3, second half, done): `G` determines `D` — two convex
partitions with the same `X`-values are equal. See the `ReconG`
section of `Erdos592/WLex.lean`.
Brick 3 complete. Brick 4 (part 1, done): the simultaneous game frame —
moves, the cardinality rule, the demand trichotomy (J0/J1/J2), `H`-big
plays, simultaneous labels with a common maximum (C1′), and the
combinatorial core of the one-step construction. See `Erdos592/WGame.lean`.
Brick 4 (part 2, done): the partial-play state (S1)–(S5) — focus
positions, focus data with the demand trichotomy and the legality bound,
the reservation inequality, the one-step construction with forced sets,
and the one-step extension for given focus data. See
`Erdos592/WGame.lean`.
Brick 4 (part 3, done): the focus-position designation (S4) — building
order, the pending-position set, designation existence and uniqueness,
and the descend/backtrack branches. See the `FocusDesignation` section of
`Erdos592/WGame.lean`.
Brick 4 (part 4, done): the strong invariant (S3) in its checkable form —
the (Q) prescription ledger (demand/capacity, settling, slack) and the
(E) step exactness, the strong state with (E)/(Q), its preservation under
a legal step, and the (EXT) lifting for given focus data. See the
`StrongInvariant` section of `Erdos592/WGame.lean`.
Brick 4 (next): brick 5 (the Φ termination measure) and brick 6 (the
preservation lemmas with the (S5) data attachment and the recovery
bridge), toward the full (EXT) and the γ=3 assembly.
Brick 5 (part 1, done): the Dershowitz–Manna multiset order
(`dm_lt_of_oneStep` / `dm_lt_of_erase_add`, well-foundedness and no
infinite descending chain) and Φ on the obligation ledger (`phiOf`,
the ledger step `stepLedger`, the net account `phiOf_stepLedger` and
`phi_count_step_*`, the strict decrease `phi_step_decrease`, and the
termination `phi_no_infinite_chain`). See `Erdos592/Phi.lean`.
Brick 5 (part 2, done): the γ=3 count-vector form of Φ (the DM order is
the descending lexicographic order on `(c_3,c_2,c_1,c_0)`). See
`Erdos592/Phi.lean`.
Brick 6 (part 1, done): the Φ ledger attached to a concrete partial play
(`PlayState`, the ledger step and its Φ-account, strict decrease,
completeness, well-formedness, the γ=3 count-vector form) and the
accounting half of Lemma `lem:nested` (distinct declaration targets
charge once). See `Erdos592/PlayLedger.lean`.
Brick 6 (part 2, done): the position-level half of Lemma `lem:nested`
(nested targets share one successor slot; nesting creates no additional
demand), the (S5) data attachment and the complete (EXT) at the state
layer, and the recovery bridge in its focus-data half (the canonical step
writes exactly the label induced by its focus data). See
`Erdos592/PlayLedger.lean`.
Brick 6 (part 3, done): the partition half of the recovery bridge
(`Region`/`Region.Exact`, leaf/successor/limit characterisations, the
empty-`X` base case) and the ledger/build-state correspondence
(`TracksBuild`, unfinished ⟺ pending, and the (C2) collapse of a
completed play). See `Erdos592/PlayLedger.lean`.
Brick 6 complete. Brick 7 (part 1, done): the completion theorem at the
ledger level (`thm:completion`: the ledger-step relation, strict Φ
decrease, no infinite step chain, and a finite chain from any
well-formed state to a complete state). See `Erdos592/Completion.lean`.
Brick 7 (part 2, done): the game-level iteration — the iteration state
with its nine invariants, the one-step preservation of every invariant,
and a finite chain from any invariant state to a complete invariant
state, conditional on a step-availability oracle (the step's label must
be recovered from the region's `X`-data at the new node — the brick-6
residual, carried as an explicit hypothesis), plus the (C2) collapse and
the initial state. See `Erdos592/GameIter.lean`.
Brick 7 (part 3, done): successor-node realisability for the
step oracle — child `Seq` sets are pairwise disjoint, any admissible
label shape at a successor node is realised by an `X`-set, and with
room (children count above bound plus capacities) every legal focus
datum admits a legal exact focus step with recovered labels. See
`Erdos592/Realize.lean`. The leaf obstruction is now a theorem, not a
suspicion: every `W`-tree has a leaf position, and the nine invariants
are jointly unsatisfiable for a genuine `W_3` tree
(`IterState.not_inv`), so the repair must touch `DataAvailable`
itself. The room invariant is still an open design question (see
`PROGRESS.md`). The scheduled-chain completion is packaged as
`IterState.exists_complete_sched_state`: from the initial state on
the scheduled tree there is a finite chain of game steps to a complete
invariant state with empty pending, strong invariant and exact region.
Brick 7 (part 4, done): the TSAL-3 interface in conditional form —
the ordinal/tree colouring transport (`w3OrderIso`, `treeColoring`,
from `otW_three`), the good-pair interface (`Blk`,
`OscillationPartition`, `GoodPair`), the `σ`-strategy interface
(`ArchitectStrategy`, `GamePlay.Follows`, `CompleteStateReading`,
`IsWinningArchitect`), the conditional TSAL-3 theorem
(`tsal3_of_complete_state`, from a winning `σ` and a reading of the
completed scheduled state), and the conditional assembly
(`gammaThree_of_treeAssembly`, `erdos592GammaThree_of_conditional`).
See `Erdos592/Assembly.lean`. The E3 BFS step/round sections live in
`Erdos592/AssemblySteps.lean` (steps + focus rounds 2–10) and
`Erdos592/AssemblyRounds.lean` (focus round 11 + leaf rounds), split out of
Assembly.lean on 2026-12-10 so each module fits in VM memory (one 43,217-line
file had grown past the VM's per-process ceiling). Still open: discharging the reading
hypothesis (three-tree extraction + projection maintenance), the
dichotomy, the Builder branch, and the Erdős–Milner reduction proof.
Brick 7 (next): discharge those four hypotheses, then brick 8 (the
family generalisation `Erdos592ThreeSummandFamily`).
-/

