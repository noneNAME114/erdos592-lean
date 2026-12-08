/-
Brick 7 (part 7, step 1): the Ramsey dichotomy (paper step 3, (R-dich)) —
the combinatorial core.

Sources: Schipperus's thesis (`countable.tex`, § "A Ramsey Dichotomy"),
our paper (`erdos592_paper.tex`, §2.3 "The game and the dichotomy
strategy"), and the restatement (`erdos592_schipperus_restatement.md`,
§7; `erdos592_gamma3_assembly.md`, §3).

The dichotomy theorem: given a colouring `χ`, there is an infinite
`H ⊆ ω` such that, when Builder plays sufficiently large in `H`, either
Architect has a winning strategy `σ` or every sufficiently large Builder
play wins. Its proof (thesis § "A Ramsey Dichotomy") is an induction on
game positions plus the Nash–Williams theorem, with a diagonalisation
over a decreasing sequence of infinite sets. This file builds the
combinatorial core that the induction consumes:

* `IsInitSeg`: the initial-segment relation on finite sets of naturals
  (`s` is an initial segment of `t` if `s ⊆ t` and every element of `t`
  outside `s` exceeds every element of `s`), with its order API.
* `Block`: a set of finite sets with no element a (proper) initial
  segment of another — the Nash–Williams input — with its API
  (subsets, restriction to `[H]^<ω`, uniform cardinality, sections).
* `NashWilliams`: the Nash–Williams statement itself, as a `def`
  (its proof is the remaining hard step of (R-dich); see below).
* `diagSeq` / `diagSet`: the diagonalisation over a decreasing
  sequence of infinite sets (the `H = {h₀, h₁, …}` of the dichotomy
  proof, where `hₘ` is the `m`-th element of `Hₘ`): the diagonal set
  is infinite and its `n`-tail lies in `Hₙ`.
* `silentRound` / `extendSilent` / `DecisionSet` / `pairGameBlock`:
  the pair game (section `PairGame`, 2026-12-07 20:xx round) — a
  position is a finite play (`GamePlay`); the Builder's move between
  two Architect decisions is a silent extension by one fresh value
  per round (`extendSilent`, positions monotone in initial segments);
  the decision sets (`DecisionSet`: the finite value sets carrying a
  position to the first point at which `σ` moves again) form a block
  (`pairGameBlock`), and thin Nash–Williams applied to it is the
  dichotomy's Ramsey step (`pairGame_dichotomy`, conditional on the
  relative `OpenRamsey K`, with the homogeneous set inside `K`).
* `RamseyDichotomy` / `finite_cover_corollary`: the finite-cover
  corollary (section `FiniteCover`, 2026-12-07 21:xx round) — the
  dichotomy theorem itself as a `def` (`RamseyDichotomy`, at the
  completed-state level: `IsWinningArchitectOn` / `BuilderWinsOn`,
  both monotone in the reservoir), the auxiliary colourings
  `coverColoring` (`χᵢ = 1` iff `χ = 1` and the pair lies in `Gᵢ`),
  the successive-dichotomy lemma `exists_determined_shrinking`, and
  the corollary: a winning `σ₀` on `H₀` plus a finite cover of the
  pairs gives an infinite `H ⊆ H₀` and a class `Gᵢ` with a strategy
  winning for `χᵢ` on `H`. The final contradiction needs a completed
  `σ₀`-play on `H` if one exists, and is vacuous otherwise, so no
  play-existence hypothesis is needed.

Two design records (so no later round takes a wrong shortcut):

* The uniform-cardinality shortcut does NOT discharge the dichotomy.
  The Builder's replies in the thesis game do not alternate with the
  Architect's moves ("the Builder continues to chose elements untill
  he comes to a point where a decision must be made and then the
  Architect will provide the necessary size and the Builder can
  continue", thesis § "A Game", line ~1003): between two Architect
  moves the Builder may make several moves, so the sets `Yₙ` in the
  dichotomy proof need not have uniform cardinality. Full
  Nash–Williams is genuinely needed; `block_of_uniform_card` is
  recorded only as a tool for other uses.
* The block lemma for the game — for a fixed Architect-turn position
  `P` and Architect move `M`, the set `{s | P ⌢ M ⌢ s is a position
  and the next move is the Architect}` is a block — is the interface
  between the game and Nash–Williams. DONE (2026-12-07 20:xx round,
  section `PairGame`): positions are finite plays (`GamePlay`),
  `P ⌢ M ⌢ s` is the silent extension `extendSilent p s` (one silent
  round per Builder value, in increasing order), and the decision sets
  (`DecisionSet`) form a block (`pairGameBlock`) by minimality — a
  proper initial segment of a decision set would already be a position
  at which `σ` moves. The three-tree iteration (`ThreeIterState`)
  remains the simultaneous-game machinery, not the pair game.

Next steps for (R-dich): prove `NashWilliams` — the front route is
done (`nashWilliams_of_front`) and the open route now reduces thin
`NashWilliams` to the Galvin–Prikry theorem (`nashWilliams_of_openRamsey`,
section `OpenRamsey`), so the remaining hard core is `OpenRamsey`
itself (or, equivalently, front refinement); the pair game and its
block lemma are done (section `PairGame`), and the dichotomy's Ramsey
step is done in interface form (`pairGame_dichotomy`: thin
Nash–Williams on the decision block, conditional on the relative
`OpenRamsey K`, homogeneous set inside `K`);
the dichotomy theorem itself is now stated as a `def`
(`RamseyDichotomy`, section `FiniteCover`) and the finite-cover
corollary is proved conditional on it (`finite_cover_corollary`).
The position induction's combination layer is done (section
`PositionInduction`, 2026-12-07 22:xx round): declaration blocks
(`DeclBlock`, generalizing `DecisionSet`, with the block lemma and
the Ramsey step `declBlock_dichotomy`), the prefix toolkit
(`extendSilent_prefix_iff`: silent extensions compare exactly as
initial segments do, so distinct decision sets give incomparable
positions), suffix-following (`GamePlay.FollowsFrom` with transfer),
and the two strategy-combination lemmas
(`combine_architect_winning` / `combine_builder_winning`, with the
outcome of a completed play and the completed-play predicate as
parameters). The colouring + Ramsey + combination part of the per-move
assembly is done (section `UniformWinner`, 2026-12-07 23:xx round):
the values of a play (`GamePlay.vals`, with the decision set among the
values of its silent extension) and `uniform_winner_of_local_winners`
— colouring each decision set by its winner and applying thin
Nash–Williams inside the reservoir (relative `OpenRamsey H`) gives one
infinite `H' ⊆ H` and one uniform winner, via the two combination
lemmas. The diagonal alignment is done too (section
`DiagonalAlignment`, 2026-12-07 23:xx round): `diagonal_alignment`
— given a determination predicate monotone in the reservoir and
shrinkable at every decision point, there is one infinite diagonal
`D ⊆ K` such that every nonempty decision set `u ⊆ D` is determined
on the tail of `D` beyond `max u`. The restriction to `u ⊆ D` is
essential (then `max u` is a diagonal element, so `u` is handled at
the stage where that element is chosen; the thesis sketch's plain
enumeration diagonal does not align the tail with the decision
point's reservoir — see the design record in PROGRESS.md). The
diagonal feeding is done too (section `PositionDetermination`,
2026-12-08 00:xx round): `DeterminedAt` (determination at a
position, with the reservoir constraining only the values beyond the
position), `vals_subset_prefix_union_tail` (in an `H`-big play the
values written after a decision point lie in the tail beyond its
maximum), and `determined_of_locally_determined` — locally
shrinkable determination at every (nonempty) decision point above
`p` plus the diagonal alignment plus thin Nash–Williams inside the
diagonal gives determination at `p` itself on one infinite
`H' ⊆ K`. The `OpenRamsey` input there is the universal form
(`∀ R, R.Infinite → OpenRamsey R`, Galvin–Prikry inside any
infinite reservoir), because the diagonal `D` is constructed inside
the proof and its `OpenRamsey D` cannot be supplied in advance.
The move step and the position induction are now done in abstract
form (sections `MoveStep` and `PositionInductionAssembly`,
2026-12-08 02:xx round). The move step
(`determinedAt_of_move_step`) handles one Architect-turn position:
the reply rounds for a fixed move `d` write labels of cardinality
`d + 1`, so the reply labels form a block by uniform cardinality;
the per-reply reservoirs align on one diagonal
(`diagonal_alignment`), the winner colouring on the diagonal tail
goes through thin Nash–Williams inside the diagonal, and the two
one-move combination lemmas (`combine_one_move_architect` /
`combine_one_move_builder`) assemble the uniform winner at `q`. The
two `gSucc` values of a reply round are handled by the `gstar`
hypothesis (in good plays the `gSucc` bit is a function of the label
`Δ`, computed from the game state — the round is then identified by
its label alone). The position induction
(`determinedAt_of_position_induction`) is well-founded induction on
the successor relation `InductionSuccessor` (across one Architect
move and the Builder's replies to the next decision point — the
silent extension itself does not change the trees, so the successor
is stated across the move); at an Architect-turn position the move
step applies directly, otherwise the per-position assembly applies
with its `hshrink` discharged by the move step at each decision
point. The pair-level dichotomy is now proved in conditional form (section
`PairDichotomy`, 2026-12-08 03:xx round):
`pair_dichotomy_of_position_induction` — the position induction at
the empty position, with the reservoir constraint cleaned. What
remains for `RamseyDichotomy` is the production function (the
`outcome` / `Good` parameters above are its interface: `outcome q`
is the colour of the pair the completed play `q` builds): the
well-founded measure on positions (from `totalPhi` of the trees the
play produces), the game-structure inputs the induction takes as
hypotheses (`hfactor`: every good play factors through a decision
set; `hfactor_move`: every good play from an Architect-turn position
takes the Architect's move next; `hgSucc`: the reply `gSucc` bit is
a function of the label; `hσ_after_arch`: the Architect does not
move twice in a row), the decision-set colouring `χ'` from `χ` (it
needs the production function); the bridge from the `H`-indexed
dichotomy to the assembly's `hDich` hypothesis (winning-on-`H` to
`IsWinningArchitect` needs the mixed chain built with values in `H`,
and `BuilderWinsOn` to `BuilderBranch` needs the §8 construction);
and discharging the assembly's `hDich` together with the Builder
branch (R-build). The production function's first proved installment
is section `Replay` (same round): the replay step `PairStep` — one
step of a three-tree state on a tree through a pair, with the round
it appends to that pair's play — with its API (`pairStep_plays`: the
pair play grows by exactly the recorded round;
`pairStep_totalPhi_decrease`: the total Φ strictly decreases;
`pairStep_plays_third` / `pairStep_other_play`: the third play is
untouched, the other play through the tree gains one round) and the
well-founded measure order on states
(`pairStep_phi_wellFounded`). The replay's measure foundation is now
proved too (2026-12-08 04:xx round): the Φ after a step depends only
on the step's tree-side data, not on the Builder's labels
(`stepFocus_totalPhi_indep` / `stepLeaf_totalPhi_indep`); the Φ
decrease needs no label legality or exactness
(`step_ledgerStep_nolabel` /
`stepFocus_totalPhi_decrease_nolabel`); the step position is unique
(`step_parent_unique`); and the round-to-step assignment in the
balanced discipline is proved (`balancedRound_plays_pair`: each pair
play grows by two rounds, one per tree through it, in step order, as
PairSteps). The reachability restriction for fake successors is now
defined too (section `Reachability`, 2026-12-08 06:xx round):
`PlayReachable` — a state-indexed inductive (`[]` at an empty-play
state; silent extensions keep the state; a step advances it by a
`PairStep`) — with the `SilentInsert` relation (the state's pair play
is the step-round subsequence of the position) and the
chain-extraction API (`playReachable_chain` /
`playReachable_plays` / `playReachable_totalPhi_le`, plus the
initial-state base case `playReachable_nil_initial`). The
tree-selection rule is now settled too (section `CanonicalReplay`,
2026-12-08 09:xx round): canonical balanced-round stepping order
(trees `0, 1, 2`), with the pair's lower/upper trees
(`pairLowerTree` / `pairUpperTree`), the tree-pinned replay step
(`PairStepOn`), and the replay-tree assignment (`replayTree k n` —
lower tree on even round indices, upper on odd) proved from the
canonical parity lemma (`canonicalBalancedRound_plays_pair` /
`canonicalBalancedRound_replayTree`); the triple replay is shelved.
What remains is the replay function itself (a canonical-state
assignment for reachable positions, built on `replayTree`) and the
switch-point logic (R-osc) for the general discipline — see the
design record at the end of that section.

Literature check (2026-12-07 14:xx round): the thesis's thin-only
statement of Nash–Williams IS the classical theorem — Todorcevic
("Pre-compact families of finite sets", Thm 2.5, citing Nash-Williams
[36]): a finite partition of a *thin* family has an infinite
homogeneous set; equivalently (Prop 2.4) a family is Ramsey iff some
restriction of it is thin. No front/barrier hypothesis is needed for
the theorem as stated, and the dichotomy consumes it for the thin
blocks `Yₙ` (which are in general NOT fronts: a Builder play may skip
elements of the reservoir, so its played set need not be an initial
segment of the reservoir).

Correction to the 11:xx plan: rank induction on the tree
`{s : no initial segment of s is in B}` does NOT work for thin
families in general — that tree can be ill-founded. Counterexample:
`B = {[0,k) ∪ {N_k} : k ≥ 1}` with `N_k` strictly increasing and
`N_k > k` is thin (two members are comparable only if equal: a
member's elements below its spike determine `k`), yet every initial
segment `[0,k)` of `ℕ` is a proper initial segment of a member, so
`ℕ` is an infinite branch. The proof therefore goes through fronts
(the tree of a front IS well-founded: an infinite branch would give an
infinite set with no initial segment in the block, and its first
initial segment in the block would contradict thinness) plus a
front-refinement step (thin `B` has an infinite subset on which it is
a front or empty), or equivalently through Ellentuck-open sets and the
Galvin–Prikry fusion for open sets. This file builds the front route:
`IsFront` with its section lemma, the fusion step
(`nashWilliamsOn_of_sections`: Nash–Williams for all sections implies
Nash–Williams for the whole family), and the well-founded induction
wrapping them into `nashWilliams_of_front`. The 15:xx round adds the
equivalent open route (section `OpenRamsey`): `OpenRamsey K` — the
Galvin–Prikry theorem for Ellentuck-open sets, relativized to an
infinite reservoir `K`, as a `def` — implies `NashWilliamsOn` for every
block (`nashWilliams_of_openRamsey`, via the open set
`U₀ = {X : ∃ s ∈ B, s ⊏ X ∧ χ s = 0}` and the extension lemma
`exists_infinite_initSegOf_extension`). The relativization (2026-12-07
23:xx round) is not cosmetic: the absolute form returns a homogeneous
set that need not lie in the reservoir the game is played on, so it
cannot feed the per-move assembly, whose local winners are statements
about plays with values in the reservoir; the relative form is also
the standard Galvin–Prikry theorem (the fusion proof works inside any
infinite set). The remaining step for thin `NashWilliams` is therefore
`OpenRamsey K` itself (or, equivalently, front refinement), recorded in
PROGRESS.md.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WellFoundedSet
import Erdos592.Assembly

open Classical

namespace Erdos592

section InitSeg

/-- `s` is an initial segment of `t` (as finite sets of naturals): `s ⊆ t`
and every element of `t` outside `s` exceeds every element of `s`.
Equivalently, the increasing enumeration of `s` is a prefix of the
increasing enumeration of `t`. -/
def IsInitSeg (s t : Finset ℕ) : Prop :=
  s ⊆ t ∧ ∀ x ∈ t, x ∉ s → ∀ y ∈ s, y < x

/-- The empty set is an initial segment of everything. -/
theorem isInitSeg_empty (t : Finset ℕ) : IsInitSeg ∅ t :=
  ⟨Finset.empty_subset _, fun _ _ _ y hy => (Finset.notMem_empty y hy).elim⟩

/-- Initial segments are reflexive. -/
theorem isInitSeg_refl (s : Finset ℕ) : IsInitSeg s s :=
  ⟨Finset.Subset.refl _, fun _x hx hnx _ _ => absurd hx hnx⟩

/-- Initial segments are transitive. -/
theorem isInitSeg_trans {s t u : Finset ℕ} (h1 : IsInitSeg s t) (h2 : IsInitSeg t u) :
    IsInitSeg s u := by
  refine ⟨Finset.Subset.trans h1.1 h2.1, fun x hxU hxns y hy => ?_⟩
  by_cases hxt : x ∈ t
  · exact h1.2 x hxt hxns y hy
  · exact h2.2 x hxU hxt y (h1.1 hy)

/-- Initial segments are antisymmetric. -/
theorem isInitSeg_antisymm {s t : Finset ℕ} (h1 : IsInitSeg s t) (h2 : IsInitSeg t s) :
    s = t :=
  Finset.Subset.antisymm h1.1 h2.1

/-- An initial segment is a subset. -/
theorem isInitSeg_subset {s t : Finset ℕ} (h : IsInitSeg s t) : s ⊆ t := h.1

/-- An initial segment is no larger (in cardinality) than its host. -/
theorem isInitSeg_card_le {s t : Finset ℕ} (h : IsInitSeg s t) : s.card ≤ t.card :=
  Finset.card_le_card h.1

/-- An initial segment of the same cardinality is the whole set. -/
theorem isInitSeg_eq_of_card_eq {s t : Finset ℕ} (h : IsInitSeg s t)
    (hc : s.card = t.card) : s = t :=
  Finset.eq_of_subset_of_card_le h.1 (le_of_eq hc.symm)

/-- A proper initial segment is a proper subset. -/
theorem isInitSeg_ssubset_of_ne {s t : Finset ℕ} (h : IsInitSeg s t) (hne : s ≠ t) :
    s ⊂ t :=
  Finset.ssubset_iff_subset_ne.mpr ⟨h.1, hne⟩

/-- A proper initial segment is strictly smaller in cardinality. -/
theorem isInitSeg_card_lt_of_ne {s t : Finset ℕ} (h : IsInitSeg s t) (hne : s ≠ t) :
    s.card < t.card :=
  Finset.card_lt_card (isInitSeg_ssubset_of_ne h hne)

/-- Two initial segments of the same set are comparable: the
initial segments of `t` are totally ordered by inclusion. -/
theorem isInitSeg_total {s s' t : Finset ℕ} (h : IsInitSeg s t) (h' : IsInitSeg s' t) :
    s ⊆ s' ∨ s' ⊆ s := by
  by_cases hss : s ⊆ s'
  · exact Or.inl hss
  · right
    obtain ⟨y, hy, hyns'⟩ := Finset.not_subset.mp hss
    intro x hx
    by_contra hxns
    have hyT : y ∈ t := h.1 hy
    have hxT : x ∈ t := h'.1 hx
    have hxy : x < y := h'.2 y hyT hyns' x hx
    have hyx : y < x := h.2 x hxT hxns y hy
    exact absurd (lt_trans hxy hyx) (lt_irrefl _)

/-- Adding a fresh larger element to the host keeps an initial segment
an initial segment. -/
theorem isInitSeg_insert_right {s t : Finset ℕ} {n : ℕ} (h : IsInitSeg s t)
    (hn : ∀ y ∈ s, y < n) : IsInitSeg s (insert n t) := by
  refine ⟨Finset.Subset.trans h.1 (Finset.subset_insert n t), fun x hx hxn y hy => ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hxt
  · exact hn y hy
  · exact h.2 x hxt hxn y hy

end InitSeg

section Block

/-- A set `B` of finite sets of naturals is a block if no element of `B`
is a (proper) initial segment of another element of `B` (thesis § "A
Ramsey Dichotomy", Definition). Since `IsInitSeg` is reflexive, this is
stated as: an initial segment of a member that is itself a member must
be equal to it. -/
def Block (B : Set (Finset ℕ)) : Prop :=
  ∀ s ∈ B, ∀ t ∈ B, IsInitSeg s t → s = t

/-- The empty set is a block. -/
theorem block_empty : Block ∅ :=
  fun s hs _ _ _ => absurd hs (Set.notMem_empty s)

/-- A singleton is a block. -/
theorem block_singleton (s : Finset ℕ) : Block {s} := by
  intro a ha b hb _
  rw [Set.mem_singleton_iff] at ha hb
  rw [ha, hb]

/-- A subset of a block is a block. -/
theorem Block.mono {B B' : Set (Finset ℕ)} (h : Block B') (hsub : B ⊆ B') :
    Block B :=
  fun s hs t ht hseg => h s (hsub hs) t (hsub ht) hseg

/-- Restricting a block to the finite subsets of `H` keeps it a block. -/
theorem Block.restrict (B : Set (Finset ℕ)) (H : Set ℕ) (hB : Block B) :
    Block (B ∩ {s : Finset ℕ | (s : Set ℕ) ⊆ H}) :=
  hB.mono Set.inter_subset_left

/-- A family of finite sets all of the same cardinality is a block: a
proper initial segment is strictly smaller (see
`isInitSeg_card_lt_of_ne`), so it cannot have the same cardinality. -/
theorem block_of_uniform_card {B : Set (Finset ℕ)} {k : ℕ}
    (h : ∀ s ∈ B, s.card = k) : Block B := by
  intro s hs t ht hseg
  by_contra hne
  have hlt := isInitSeg_card_lt_of_ne hseg hne
  rw [h s hs, h t ht] at hlt
  exact lt_irrefl k hlt

/-- The section of a block above `n`: the sets `s` (all of whose
elements exceed `n`) with `{n} ∪ s ∈ B` form a block. Sections are
what the Nash–Williams induction consumes. -/
theorem Block.section {B : Set (Finset ℕ)} (hB : Block B) (n : ℕ) :
    Block {s : Finset ℕ | ∃ t ∈ B, t = insert n s ∧ n ∉ s ∧ ∀ y ∈ s, n < y} := by
  intro s hs t ht hseg
  obtain ⟨u, huB, rfl, hns, hlt⟩ := hs
  obtain ⟨v, hvB, rfl, hnt, hlt'⟩ := ht
  have hseg' : IsInitSeg (insert n s) (insert n t) := by
    refine ⟨Finset.insert_subset_insert n hseg.1, fun x hx hxn y hy => ?_⟩
    rcases Finset.mem_insert.mp hx with hxn_eq | hxt
    · rw [hxn_eq] at hxn
      exact absurd (Finset.mem_insert_self n s) hxn
    · have hxns : x ∉ s := fun hxs => hxn (Finset.mem_insert_of_mem hxs)
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact hlt' x hxt
      · exact hseg.2 x hxt hxns y hys
  have heq := hB _ huB _ hvB hseg'
  have herase := congrArg (fun w : Finset ℕ => w.erase n) heq
  rwa [Finset.erase_insert hns, Finset.erase_insert hnt] at herase

end Block

section NashWilliams

/-- The Nash–Williams theorem (thesis § "A Ramsey Dichotomy", Theorem):
if `B` is a block and `χ : B → 2`, there is an infinite `H ⊆ ω` on
which `χ` is constant (on `B ∩ [H]^<ω`). Stated as a `def` so the
dichotomy induction can consume it as an explicit hypothesis; proving
it is the remaining hard step of (R-dich). -/
def NashWilliams (B : Set (Finset ℕ)) (χ : Finset ℕ → Fin 2) : Prop :=
  ∃ H : Set ℕ, H.Infinite ∧ ∃ c : Fin 2, ∀ s ∈ B, (s : Set ℕ) ⊆ H → χ s = c

/-- Nash–Williams holds vacuously for the empty block. -/
theorem nashWilliams_empty (χ : Finset ℕ → Fin 2) : NashWilliams ∅ χ :=
  ⟨Set.univ, Set.infinite_univ, 0, fun s hs => absurd hs (Set.notMem_empty s)⟩

/-- Nash–Williams for a block implies it for any sub-block (with the
same colouring). -/
theorem nashWilliams_mono {B B' : Set (Finset ℕ)} {χ : Finset ℕ → Fin 2}
    (h : NashWilliams B' χ) (hsub : B ⊆ B') : NashWilliams B χ := by
  obtain ⟨H, hHinf, c, hc⟩ := h
  exact ⟨H, hHinf, c, fun s hs hsubH => hc s (hsub hs) hsubH⟩

end NashWilliams

section Diagonal

/-- The diagonal sequence over a sequence of infinite sets: `diagSeq H hH n`
is an element of `H n` larger than all previous diagonal elements
(chosen with `Set.Infinite.exists_gt`). This is the `H = {h₀, h₁, …}`
of the dichotomy proof, where `hₘ` is the `m`-th element of `Hₘ`. -/
noncomputable def diagSeq (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) : ℕ → ℕ
  | 0 => ((hH 0).exists_gt 0).choose
  | n + 1 => ((hH (n + 1)).exists_gt (diagSeq H hH n)).choose

/-- The `0`-th diagonal element is the chosen element of `H 0`. -/
theorem diagSeq_zero (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) :
    diagSeq H hH 0 = ((hH 0).exists_gt 0).choose :=
  rfl

/-- The `(n+1)`-st diagonal element is the chosen element of `H (n+1)`
above the `n`-th. -/
theorem diagSeq_succ (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) (n : ℕ) :
    diagSeq H hH (n + 1) = ((hH (n + 1)).exists_gt (diagSeq H hH n)).choose :=
  rfl

/-- Each diagonal element lies in its set. -/
theorem diagSeq_mem (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) (n : ℕ) :
    diagSeq H hH n ∈ H n := by
  induction n with
  | zero =>
    rw [diagSeq_zero]
    exact ((hH 0).exists_gt 0).choose_spec.1
  | succ n ih =>
    rw [diagSeq_succ]
    exact ((hH (n + 1)).exists_gt (diagSeq H hH n)).choose_spec.1

/-- The diagonal sequence is strictly increasing. -/
theorem diagSeq_lt_succ (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) (n : ℕ) :
    diagSeq H hH n < diagSeq H hH (n + 1) := by
  rw [diagSeq_succ]
  exact ((hH (n + 1)).exists_gt (diagSeq H hH n)).choose_spec.2

/-- The diagonal sequence is strictly monotone. -/
theorem diagSeq_strictMono (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) :
    StrictMono (diagSeq H hH) :=
  strictMono_nat_of_lt_succ (diagSeq_lt_succ H hH)

/-- The diagonal set: the range of the diagonal sequence. -/
noncomputable def diagSet (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) : Set ℕ :=
  Set.range (diagSeq H hH)

/-- The diagonal set is infinite. -/
theorem diagSet_infinite (H : ℕ → Set ℕ) (hH : ∀ n, (H n).Infinite) :
    (diagSet H hH).Infinite :=
  Set.infinite_range_of_injective (diagSeq_strictMono H hH).injective

/-- For a decreasing sequence of sets, the `m`-th diagonal element (with
`m ≥ n`) lies in `H n`: the diagonal is eventually inside every `H n`. -/
theorem diagSeq_mem_of_le {H : ℕ → Set ℕ} (hH : ∀ n, (H n).Infinite)
    (hdec : Antitone H) {n m : ℕ} (hmn : n ≤ m) :
    diagSeq H hH m ∈ H n :=
  hdec hmn (diagSeq_mem H hH m)

/-- The `n`-tail of the diagonal sequence lies in `H n`. -/
theorem diagSet_tail_subset {H : ℕ → Set ℕ} (hH : ∀ n, (H n).Infinite)
    (hdec : Antitone H) (n : ℕ) :
    Set.range (fun m => diagSeq H hH (m + n)) ⊆ H n := by
  intro x hx
  obtain ⟨m, rfl⟩ := hx
  exact diagSeq_mem_of_le hH hdec (Nat.le_add_left n m)

/-- Diagonalisation: from a decreasing sequence of infinite sets, an
infinite set whose `n`-tail lies in `H n` for every `n`. This is the
diagonal step of the dichotomy proof (thesis § "A Ramsey Dichotomy":
`H = {h₀, h₁, …}` with `hₘ` the `m`-th element of `Hₘ`). -/
theorem exists_diagonal {H : ℕ → Set ℕ} (hH : ∀ n, (H n).Infinite)
    (hdec : Antitone H) :
    ∃ D : Set ℕ, D.Infinite ∧
      ∀ n, Set.range (fun m => diagSeq H hH (m + n)) ⊆ H n :=
  ⟨diagSet H hH, diagSet_infinite H hH, fun n => diagSet_tail_subset hH hdec n⟩

end Diagonal

section Front

/-- A family `B` is a front on `M` if every infinite `X ⊆ M` has an
initial segment in `B` (Todorcevic's front; Nash–Williams [36] proves
fronts are Ramsey). The initial segment is stated in the same form as
`IsInitSeg` but with an infinite host set. -/
def IsFrontOn (B : Set (Finset ℕ)) (M : Set ℕ) : Prop :=
  ∀ X : Set ℕ, X ⊆ M → X.Infinite →
    ∃ s ∈ B, (s : Set ℕ) ⊆ X ∧ ∀ x ∈ X, x ∉ s → ∀ y ∈ s, y < x

/-- A family is a front (on `ℕ`) if every infinite set of naturals has
an initial segment in it. -/
def IsFront (B : Set (Finset ℕ)) : Prop := IsFrontOn B Set.univ

/-- The section of `B` above a finite stem `s`: the sets `t` (all of whose
elements exceed those of `s`) with `s ∪ t ∈ B`. For `s = ∅` this is `B`
itself; for `s = {n}` it is the section of `Block.section`. Sections are
what the Nash–Williams induction consumes. -/
def sectionAt (B : Set (Finset ℕ)) (s : Finset ℕ) : Set (Finset ℕ) :=
  {t : Finset ℕ | s ∪ t ∈ B ∧ ∀ y ∈ t, ∀ x ∈ s, x < y}

/-- Nash–Williams relativized to an infinite reservoir `M`: there is an
infinite `H ⊆ M` on which `χ` is constant on `B ∩ [H]^<ω`. -/
def NashWilliamsOn (B : Set (Finset ℕ)) (χ : Finset ℕ → Fin 2) (M : Set ℕ) : Prop :=
  ∃ H : Set ℕ, H ⊆ M ∧ H.Infinite ∧ ∃ c : Fin 2,
    ∀ s ∈ B, (s : Set ℕ) ⊆ H → χ s = c

/-- The section above the empty stem is the family itself. -/
theorem sectionAt_empty (B : Set (Finset ℕ)) : sectionAt B ∅ = B := by
  ext t
  simp [sectionAt]

/-- The unrelativized `NashWilliams` is the relativized version on `ℕ`. -/
theorem nashWilliams_iff_nashWilliamsOn_univ (B : Set (Finset ℕ))
    (χ : Finset ℕ → Fin 2) : NashWilliams B χ ↔ NashWilliamsOn B χ Set.univ := by
  constructor
  · rintro ⟨H, hHinf, c, hc⟩
    exact ⟨H, Set.subset_univ H, hHinf, c, hc⟩
  · rintro ⟨H, _, hHinf, c, hc⟩
    exact ⟨H, hHinf, c, hc⟩

/-- Sections of a block are blocks (the general-stem form of
`Block.section`). -/
theorem Block.sectionAt {B : Set (Finset ℕ)} (hB : Block B) (s : Finset ℕ) :
    Block (sectionAt B s) := by
  intro a ha b hb hseg
  obtain ⟨haB, haAbove⟩ := ha
  obtain ⟨hbB, hbAbove⟩ := hb
  have hseg' : IsInitSeg (s ∪ a) (s ∪ b) := by
    refine ⟨Finset.union_subset_union (Finset.Subset.refl s) hseg.1, fun x hx hxn y hy => ?_⟩
    rcases Finset.mem_union.mp hx with hxs | hxb
    · exact absurd (Finset.mem_union_left a hxs) hxn
    · have hxna : x ∉ a := fun hxa => hxn (Finset.mem_union_right s hxa)
      rcases Finset.mem_union.mp hy with hys | hya
      · exact hbAbove x hxb y hys
      · exact hseg.2 x hxb hxna y hya
  have heq := hB _ haB _ hbB hseg'
  apply Finset.Subset.antisymm
  · intro y hy
    have hyU : y ∈ s ∪ a := Finset.mem_union_right s hy
    rw [heq] at hyU
    rcases Finset.mem_union.mp hyU with hys | hyb
    · exact absurd (haAbove y hy y hys) (lt_irrefl y)
    · exact hyb
  · intro y hy
    have hyU : y ∈ s ∪ b := Finset.mem_union_right s hy
    rw [← heq] at hyU
    rcases Finset.mem_union.mp hyU with hys | hya
    · exact absurd (hbAbove y hy y hys) (lt_irrefl y)
    · exact hya

/-- Sections of a front are fronts (on the reservoir above the stem):
if `B` is a front on `M` and `∅ ∉ B`, then the section above `n ∈ M`
is a front on `{m ∈ M | n < m}`. The point is that an initial segment
`t ∈ B` of `{n} ∪ X` must contain `n`: otherwise `t ⊆ X` and `n`
(witnessing the initial-segment property) forces every element of `t`
below `n`, while `t ⊆ X` forces every element above `n`. -/
theorem isFrontOn_section {B : Set (Finset ℕ)} {M : Set ℕ}
    (hF : IsFrontOn B M) (h0 : ∅ ∉ B) {n : ℕ} (hn : n ∈ M) :
    IsFrontOn (sectionAt B {n}) {m ∈ M | n < m} := by
  intro X hXM hXinf
  have hXsub : X ⊆ M := fun x hx => (hXM hx).1
  have hUnX : ({n} ∪ X).Infinite := by
    apply Set.Infinite.mono _ hXinf
    intro x hx
    exact Set.mem_union_right _ hx
  have hUnXsub : ({n} : Set ℕ) ∪ X ⊆ M := by
    intro x hx
    rcases hx with hxn | hxX
    · have hxn' : x = n := hxn
      rw [hxn']
      exact hn
    · exact hXsub hxX
  obtain ⟨t, htB, htSub, htInit⟩ := hF ({n} ∪ X) hUnXsub hUnX
  have hnt : n ∈ t := by
    by_contra hnt
    have htX : (t : Set ℕ) ⊆ X := by
      intro y hy
      have hyU : y ∈ ({n} : Set ℕ) ∪ X := htSub hy
      rcases hyU with hyeq | hyX
      · have hyeq' : y = n := hyeq
        rw [hyeq'] at hy
        exact absurd hy hnt
      · exact hyX
    have htempty : t = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      have hylt : y < n := htInit n (Set.mem_union_left X rfl) hnt y hy
      have hygt : n < y := by
        have hyX : y ∈ X := htX hy
        exact (hXM hyX).2
      exact absurd (lt_trans hylt hygt) (lt_irrefl y)
    exact h0 (htempty ▸ htB)
  have hmem : t.erase n ∈ sectionAt B {n} := by
    refine ⟨?_, ?_⟩
    · rw [Finset.singleton_union, Finset.insert_erase hnt]
      exact htB
    · intro y hy x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      obtain ⟨hyne, hyT⟩ := Finset.mem_erase.mp hy
      have hyU : y ∈ ({n} : Set ℕ) ∪ X := htSub hyT
      rcases hyU with hyeq | hyX
      · have hyeq' : y = n := hyeq
        exact absurd hyeq' hyne
      · exact (hXM hyX).2
  have hsub : (↑(t.erase n) : Set ℕ) ⊆ X := by
    intro y hy
    obtain ⟨hyne, hyT⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hy)
    have hyU : y ∈ ({n} : Set ℕ) ∪ X := htSub hyT
    rcases hyU with hyeq | hyX
    · have hyeq' : y = n := hyeq
      exact absurd hyeq' hyne
    · exact hyX
  have hinit : ∀ x ∈ X, x ∉ (↑(t.erase n) : Set ℕ) → ∀ y ∈ (↑(t.erase n) : Set ℕ),
      y < x := by
    intro x hx hxn y hy
    obtain ⟨hyne, hyT⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hy)
    have hxnT : x ∉ t := by
      intro hxt
      apply hxn
      rw [Finset.mem_coe]
      exact Finset.mem_erase.mpr ⟨(hXM hx).2.ne', hxt⟩
    have hxU : x ∈ ({n} : Set ℕ) ∪ X := Set.mem_union_right _ hx
    exact htInit x hxU hxnT y hyT
  exact ⟨t.erase n, hmem, hsub, hinit⟩

/-- Nash–Williams holds vacuously for the empty family. -/
theorem nashWilliamsOn_empty (χ : Finset ℕ → Fin 2) (M : Set ℕ) (hM : M.Infinite) :
    NashWilliamsOn ∅ χ M :=
  ⟨M, Set.Subset.refl M, hM, 0, fun s hs => absurd hs (Set.notMem_empty s)⟩

/-- Nash–Williams holds when the family has at most the empty set as a
member: then the colouring is constant on the (at most one) member. -/
theorem nashWilliamsOn_of_subset_singleton_empty {B : Set (Finset ℕ)}
    (χ : Finset ℕ → Fin 2) (M : Set ℕ) (hM : M.Infinite) (hB : B ⊆ {∅}) :
    NashWilliamsOn B χ M := by
  refine ⟨M, Set.Subset.refl M, hM, χ ∅, fun s hs _ => ?_⟩
  have : s = ∅ := by
    have h := hB hs
    rwa [Set.mem_singleton_iff] at h
  rw [this]

/-- If `∅ ∈ B` and `B` is a block, then `B = {∅}` (the empty set is an
initial segment of everything), so Nash–Williams is trivial. -/
theorem nashWilliamsOn_of_mem_empty {B : Set (Finset ℕ)} (hB : Block B)
    (χ : Finset ℕ → Fin 2) (M : Set ℕ) (hM : M.Infinite) (h0 : ∅ ∈ B) :
    NashWilliamsOn B χ M := by
  apply nashWilliamsOn_of_subset_singleton_empty χ M hM
  intro s hs
  rw [Set.mem_singleton_iff]
  by_contra hne
  have hseg : IsInitSeg ∅ s := isInitSeg_empty s
  have := hB ∅ h0 s hs hseg
  exact hne this.symm

/-- One fusion step: from the section hypothesis above `n = sInf M`,
extract the next homogeneous reservoir and its colour. -/
noncomputable def fusStep {B : Set (Finset ℕ)} {χ : Finset ℕ → Fin 2} {s : Finset ℕ}
    (hsec : ∀ n, (∀ x ∈ s, x < n) → ∀ M, M.Infinite →
      M ⊆ {m | ∀ x ∈ insert n s, x < m} →
      NashWilliamsOn (sectionAt B (insert n s)) (fun t => χ (insert n s ∪ t)) M)
    (M : Set ℕ) : Set ℕ × Fin 2 :=
  if h : M.Infinite ∧ M ⊆ {m | ∀ x ∈ s, x < m} then
    let n := sInf M
    let e : ∃ H : Set ℕ, H ⊆ M ∩ Set.Ioi n ∧ H.Infinite ∧ ∃ c : Fin 2,
        ∀ t ∈ sectionAt B (insert n s), (t : Set ℕ) ⊆ H →
          χ (insert n s ∪ t) = c :=
      hsec n (fun x hx => h.2 (Nat.sInf_mem h.1.nonempty) x hx)
        (M ∩ Set.Ioi n)
        (by
          have hfin : (Set.Iic n : Set ℕ).Finite := by
            rw [← Finset.coe_Iic]
            exact Finset.finite_toSet _
          have hsd := h.1.sdiff hfin
          rwa [Set.sdiff_eq, Set.compl_Iic] at hsd)
        (by
          intro m hm
          obtain ⟨hmM, hmn⟩ := hm
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact hmn
          · exact h.2 hmM x hxs)
    (e.choose, e.choose_spec.2.2.choose)
  else (M, 0)

/-- Specification of one fusion step. -/
theorem fusStep_spec {B : Set (Finset ℕ)} {χ : Finset ℕ → Fin 2} {s : Finset ℕ}
    (hsec : ∀ n, (∀ x ∈ s, x < n) → ∀ M, M.Infinite →
      M ⊆ {m | ∀ x ∈ insert n s, x < m} →
      NashWilliamsOn (sectionAt B (insert n s)) (fun t => χ (insert n s ∪ t)) M)
    {M : Set ℕ} (hM : M.Infinite ∧ M ⊆ {m | ∀ x ∈ s, x < m}) :
    (fusStep hsec M).1 ⊆ M ∩ Set.Ioi (sInf M) ∧ (fusStep hsec M).1.Infinite ∧
    (∀ t ∈ sectionAt B (insert (sInf M) s), (t : Set ℕ) ⊆ (fusStep hsec M).1 →
      χ (insert (sInf M) s ∪ t) = (fusStep hsec M).2) := by
  have hex : ∃ H : Set ℕ, H ⊆ M ∩ Set.Ioi (sInf M) ∧ H.Infinite ∧ ∃ c : Fin 2,
      ∀ t ∈ sectionAt B (insert (sInf M) s), (t : Set ℕ) ⊆ H →
        χ (insert (sInf M) s ∪ t) = c := by
    exact hsec (sInf M) (fun x hx => hM.2 (Nat.sInf_mem hM.1.nonempty) x hx)
      (M ∩ Set.Ioi (sInf M))
      (by
        have hfin : (Set.Iic (sInf M) : Set ℕ).Finite := by
          rw [← Finset.coe_Iic]
          exact Finset.finite_toSet _
        have hsd := hM.1.sdiff hfin
        rwa [Set.sdiff_eq, Set.compl_Iic] at hsd)
      (by
        intro m hm
        obtain ⟨hmM, hmn⟩ := hm
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hmn
        · exact hM.2 hmM x hxs)
  unfold fusStep
  rw [dif_pos hM]
  show hex.choose ⊆ M ∩ Set.Ioi (sInf M) ∧ hex.choose.Infinite ∧
    (∀ t ∈ sectionAt B (insert (sInf M) s), (t : Set ℕ) ⊆ hex.choose →
      χ (insert (sInf M) s ∪ t) = hex.choose_spec.2.2.choose)
  exact ⟨hex.choose_spec.1, hex.choose_spec.2.1,
    fun t ht hsub => hex.choose_spec.2.2.choose_spec t ht hsub⟩

/-- The fusion sequence: `fusSeq hsec M₀ j` is the `j`-th reservoir
(with its colour) produced by iterating `fusStep`. -/
noncomputable def fusSeq {B : Set (Finset ℕ)} {χ : Finset ℕ → Fin 2} {s : Finset ℕ}
    (hsec : ∀ n, (∀ x ∈ s, x < n) → ∀ M, M.Infinite →
      M ⊆ {m | ∀ x ∈ insert n s, x < m} →
      NashWilliamsOn (sectionAt B (insert n s)) (fun t => χ (insert n s ∪ t)) M)
    (M₀ : Set ℕ) : ℕ → Set ℕ × Fin 2
  | 0 => (M₀, 0)
  | j + 1 => fusStep hsec (fusSeq hsec M₀ j).1

/-- Invariants of the fusion sequence: every reservoir is infinite,
lies above `s`, lies inside `M₀`, and carries the colour property for
its section. -/
theorem fusSeq_invariants {B : Set (Finset ℕ)} {χ : Finset ℕ → Fin 2} {s : Finset ℕ}
    (hsec : ∀ n, (∀ x ∈ s, x < n) → ∀ M, M.Infinite →
      M ⊆ {m | ∀ x ∈ insert n s, x < m} →
      NashWilliamsOn (sectionAt B (insert n s)) (fun t => χ (insert n s ∪ t)) M)
    {M₀ : Set ℕ} (hM₀ : M₀.Infinite) (hM₀sub : M₀ ⊆ {m | ∀ x ∈ s, x < m}) (j : ℕ) :
    (fusSeq hsec M₀ j).1.Infinite ∧ (fusSeq hsec M₀ j).1 ⊆ {m | ∀ x ∈ s, x < m} ∧
    (fusSeq hsec M₀ j).1 ⊆ M₀ ∧
    (∀ t ∈ sectionAt B (insert (sInf (fusSeq hsec M₀ j).1) s),
      (t : Set ℕ) ⊆ (fusSeq hsec M₀ (j + 1)).1 →
      χ (insert (sInf (fusSeq hsec M₀ j).1) s ∪ t) = (fusSeq hsec M₀ (j + 1)).2) := by
  induction j with
  | zero =>
    refine ⟨hM₀, hM₀sub, Set.Subset.refl M₀, ?_⟩
    exact (fusStep_spec hsec ⟨hM₀, hM₀sub⟩).2.2
  | succ j ih =>
    obtain ⟨ihinf, ihsub, ihM₀, -⟩ := ih
    obtain ⟨hstepSub, hstepInf, -⟩ := fusStep_spec hsec ⟨ihinf, ihsub⟩
    have hinv1 : (fusSeq hsec M₀ (j + 1)).1.Infinite ∧
        (fusSeq hsec M₀ (j + 1)).1 ⊆ {m | ∀ x ∈ s, x < m} ∧
        (fusSeq hsec M₀ (j + 1)).1 ⊆ M₀ :=
      ⟨hstepInf, fun m hm => ihsub (hstepSub hm).1, fun m hm => ihM₀ (hstepSub hm).1⟩
    have hcol := (fusStep_spec hsec ⟨hinv1.1, hinv1.2.1⟩).2.2
    exact ⟨hinv1.1, hinv1.2.1, hinv1.2.2, hcol⟩

/-- One step of the fusion sequence shrinks the reservoir. -/
theorem fusSeq_step_mono {B : Set (Finset ℕ)} {χ : Finset ℕ → Fin 2} {s : Finset ℕ}
    (hsec : ∀ n, (∀ x ∈ s, x < n) → ∀ M, M.Infinite →
      M ⊆ {m | ∀ x ∈ insert n s, x < m} →
      NashWilliamsOn (sectionAt B (insert n s)) (fun t => χ (insert n s ∪ t)) M)
    {M₀ : Set ℕ} (hM₀ : M₀.Infinite) (hM₀sub : M₀ ⊆ {m | ∀ x ∈ s, x < m}) (j : ℕ) :
    (fusSeq hsec M₀ (j + 1)).1 ⊆ (fusSeq hsec M₀ j).1 := by
  have hinv := fusSeq_invariants hsec hM₀ hM₀sub j
  intro m hm
  exact ((fusStep_spec hsec ⟨hinv.1, hinv.2.1⟩).1 hm).1

/-- The fusion reservoirs are decreasing. -/
theorem fusSeq_mono {B : Set (Finset ℕ)} {χ : Finset ℕ → Fin 2} {s : Finset ℕ}
    (hsec : ∀ n, (∀ x ∈ s, x < n) → ∀ M, M.Infinite →
      M ⊆ {m | ∀ x ∈ insert n s, x < m} →
      NashWilliamsOn (sectionAt B (insert n s)) (fun t => χ (insert n s ∪ t)) M)
    {M₀ : Set ℕ} (hM₀ : M₀.Infinite) (hM₀sub : M₀ ⊆ {m | ∀ x ∈ s, x < m})
    {i j : ℕ} (hij : j ≤ i) :
    (fusSeq hsec M₀ i).1 ⊆ (fusSeq hsec M₀ j).1 := by
  induction i, hij using Nat.le_induction with
  | base => exact Set.Subset.refl _
  | succ i hij ih => exact Set.Subset.trans (fusSeq_step_mono hsec hM₀ hM₀sub i) ih

/-- The chosen points `sInf (fusSeq j).1` are strictly increasing. -/
theorem fusSeq_sInf_strictMono {B : Set (Finset ℕ)} {χ : Finset ℕ → Fin 2} {s : Finset ℕ}
    (hsec : ∀ n, (∀ x ∈ s, x < n) → ∀ M, M.Infinite →
      M ⊆ {m | ∀ x ∈ insert n s, x < m} →
      NashWilliamsOn (sectionAt B (insert n s)) (fun t => χ (insert n s ∪ t)) M)
    {M₀ : Set ℕ} (hM₀ : M₀.Infinite) (hM₀sub : M₀ ⊆ {m | ∀ x ∈ s, x < m}) :
    StrictMono (fun j => sInf (fusSeq hsec M₀ j).1) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hinv_j := fusSeq_invariants hsec hM₀ hM₀sub j
  have hinv := fusSeq_invariants hsec hM₀ hM₀sub (j + 1)
  have hmem : sInf (fusSeq hsec M₀ (j + 1)).1 ∈ (fusSeq hsec M₀ (j + 1)).1 :=
    Nat.sInf_mem hinv.1.nonempty
  have habove : (fusSeq hsec M₀ (j + 1)).1 ⊆ Set.Ioi (sInf (fusSeq hsec M₀ j).1) := by
    intro m hm
    exact ((fusStep_spec hsec ⟨hinv_j.1, hinv_j.2.1⟩).1 hm).2
  exact habove hmem

/-- Pigeonhole on two colours: one colour class is infinite. -/
theorem exists_infinite_colour {g : ℕ → Fin 2} :
    ∃ c : Fin 2, {j | g j = c}.Infinite := by
  by_contra hcon
  have h0 : {j | g j = 0}.Finite := by
    by_contra hfin
    exact hcon ⟨0, hfin⟩
  have h1 : {j | g j = 1}.Finite := by
    by_contra hfin
    exact hcon ⟨1, hfin⟩
  have hunion : (Set.univ : Set ℕ) = {j | g j = 0} ∪ {j | g j = 1} := by
    ext j
    constructor
    · intro _
      by_cases h : g j = 0
      · exact Set.mem_union_left _ h
      · exact Set.mem_union_right _ (Fin.eq_one_of_ne_zero _ h)
    · intro _
      trivial
  have hfin : (Set.univ : Set ℕ).Finite := by
    rw [hunion]
    exact h0.union h1
  exact Set.infinite_univ hfin

/-- Fusion step of the front Nash–Williams theorem: NW for all sections
above `insert n s` implies NW for the section above `s` (when `s ∉ B`). -/
theorem nashWilliamsOn_of_sections {B : Set (Finset ℕ)} (_hB : Block B)
    {χ : Finset ℕ → Fin 2} {s : Finset ℕ} (hsB : s ∉ B) {M₀ : Set ℕ}
    (hM₀ : M₀.Infinite) (hM₀sub : M₀ ⊆ {m | ∀ x ∈ s, x < m})
    (hsec : ∀ n, (∀ x ∈ s, x < n) → ∀ M, M.Infinite →
      M ⊆ {m | ∀ x ∈ insert n s, x < m} →
      NashWilliamsOn (sectionAt B (insert n s)) (fun t => χ (insert n s ∪ t)) M) :
    NashWilliamsOn (sectionAt B s) (fun t => χ (s ∪ t)) M₀ := by
  obtain ⟨c, hcJ⟩ := exists_infinite_colour (g := fun j => (fusSeq hsec M₀ (j + 1)).2)
  show ∃ H : Set ℕ, H ⊆ M₀ ∧ H.Infinite ∧ ∃ c : Fin 2,
    ∀ t ∈ sectionAt B s, (t : Set ℕ) ⊆ H → χ (s ∪ t) = c
  refine ⟨(fun j => sInf (fusSeq hsec M₀ j).1) '' {j | (fusSeq hsec M₀ (j + 1)).2 = c},
    ?_, ?_, c, ?_⟩
  · intro y hy
    obtain ⟨j, hjJ, rfl⟩ := hy
    exact (fusSeq_invariants hsec hM₀ hM₀sub j).2.2.1
      (Nat.sInf_mem (fusSeq_invariants hsec hM₀ hM₀sub j).1.nonempty)
  · have hinj : Set.InjOn (fun j => sInf (fusSeq hsec M₀ j).1)
        {j | (fusSeq hsec M₀ (j + 1)).2 = c} := by
      intro a _ b _ hab
      exact StrictMono.injective (fusSeq_sInf_strictMono hsec hM₀ hM₀sub) hab
    exact (Set.infinite_image_iff hinj).mpr hcJ
  · intro t ht htH
    have htne : t ≠ ∅ := by
      intro hte
      apply hsB
      have hmem : s ∪ t ∈ B := ht.1
      rwa [hte, Finset.union_empty] at hmem
    have htne' : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr htne
    set n := t.min' htne' with hn_def
    have hnmem : n ∈ t := Finset.min'_mem t htne'
    have hnle : ∀ y ∈ t, n ≤ y := fun y hy => Finset.min'_le t y hy
    have hnnotin : n ∉ s := by
      intro hns
      have hlt : n < n := ht.2 n hnmem n hns
      exact lt_irrefl n hlt
    have hninH : n ∈ (fun j => sInf (fusSeq hsec M₀ j).1) ''
        {j | (fusSeq hsec M₀ (j + 1)).2 = c} :=
      htH (Finset.mem_coe.mpr hnmem)
    obtain ⟨j, hjJ, hnj⟩ := hninH
    have hnj' : sInf (fusSeq hsec M₀ j).1 = n := hnj
    have hsec_mem : t.erase n ∈ sectionAt B (insert (sInf (fusSeq hsec M₀ j).1) s) := by
      rw [hnj']
      refine ⟨?_, ?_⟩
      · have heq : insert n s ∪ t.erase n = s ∪ t := by
          rw [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hnmem]
        rw [heq]
        exact ht.1
      · intro y hy x hx
        obtain ⟨hyne, hyT⟩ := Finset.mem_erase.mp hy
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact lt_of_le_of_ne (hnle y hyT) (Ne.symm hyne)
        · exact ht.2 y hyT x hxs
    have hsub' : (↑(t.erase n) : Set ℕ) ⊆ (fusSeq hsec M₀ (j + 1)).1 := by
      intro y hy
      have hyT : y ∈ t := (Finset.mem_erase.mp (Finset.mem_coe.mp hy)).2
      have hyne : y ≠ n := (Finset.mem_erase.mp (Finset.mem_coe.mp hy)).1
      have hyH : y ∈ (fun j => sInf (fusSeq hsec M₀ j).1) ''
          {j | (fusSeq hsec M₀ (j + 1)).2 = c} :=
        htH (Finset.mem_coe.mpr hyT)
      obtain ⟨i, hiJ, hyi⟩ := hyH
      have hlt : n < y := lt_of_le_of_ne (hnle y hyT) (Ne.symm hyne)
      have hji : j < i := by
        have hyi' : sInf (fusSeq hsec M₀ i).1 = y := hyi
        have h1 : sInf (fusSeq hsec M₀ j).1 < sInf (fusSeq hsec M₀ i).1 := by
          rw [hnj', hyi']
          exact hlt
        exact (StrictMono.lt_iff_lt (fusSeq_sInf_strictMono hsec hM₀ hM₀sub)).mp h1
      have hmem_i : sInf (fusSeq hsec M₀ i).1 ∈ (fusSeq hsec M₀ i).1 :=
        Nat.sInf_mem (fusSeq_invariants hsec hM₀ hM₀sub i).1.nonempty
      have hmono : (fusSeq hsec M₀ i).1 ⊆ (fusSeq hsec M₀ (j + 1)).1 :=
        fusSeq_mono hsec hM₀ hM₀sub (Nat.succ_le_of_lt hji)
      rw [← hyi]
      exact hmono hmem_i
    have hcol := (fusSeq_invariants hsec hM₀ hM₀sub j).2.2.2 (t.erase n) hsec_mem hsub'
    have heq : insert n s ∪ t.erase n = s ∪ t := by
      rw [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hnmem]
    rw [hnj'] at hcol
    rw [heq] at hcol
    rw [hcol]
    exact hjJ

/-- The tree of a block: the proper initial segments of its members. -/
def TreeOf (B : Set (Finset ℕ)) : Set (Finset ℕ) :=
  {s | ∃ t ∈ B, IsInitSeg s t ∧ s ≠ t}

/-- Proper initial-segment extension is a strict order on finite sets. -/
theorem isStrictOrder_initSeg : IsStrictOrder (Finset ℕ)
    (fun u s => IsInitSeg s u ∧ s ≠ u) where
  irrefl _a ha := ha.2 rfl
  trans _a _b _c hab hbc :=
    ⟨isInitSeg_trans hbc.1 hab.1, fun hac =>
      hab.2 (isInitSeg_antisymm (hac ▸ hbc.1) hab.1).symm⟩

/-- No infinite ascending chain of initial segments can live in the
tree of a front block: its union would be an infinite set whose
front-given initial segment in `B` contradicts thinness. -/
theorem no_chain_of_front {B : Set (Finset ℕ)} (hB : Block B) (hF : IsFront B)
    (f : ℕ → Finset ℕ)
    (hchain : ∀ n, IsInitSeg (f n) (f (n + 1)) ∧ f n ≠ f (n + 1))
    (hmem : ∀ n, ∃ t ∈ B, IsInitSeg (f n) t ∧ f n ≠ t) : False := by
  have hmono : ∀ {n m}, n ≤ m → IsInitSeg (f n) (f m) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact isInitSeg_refl _
    | succ m hnm ih => exact isInitSeg_trans ih (hchain m).1
  have hne : ∀ n, ∃ x, x ∈ f (n + 1) ∧ x ∉ f n := by
    intro n
    exact Finset.exists_of_ssubset (isInitSeg_ssubset_of_ne (hchain n).1 (hchain n).2)
  choose x hx using hne
  have hxinj : Function.Injective x := by
    intro a b hab
    by_contra hne_ab
    rcases lt_or_gt_of_ne hne_ab with hlt | hgt
    · have hmem1 : x a ∈ f b := (hmono (Nat.succ_le_of_lt hlt)).1 (hx a).1
      exact (hx b).2 (hab ▸ hmem1)
    · have hmem1 : x b ∈ f a := (hmono (Nat.succ_le_of_lt hgt)).1 (hx b).1
      exact (hx a).2 (hab.symm ▸ hmem1)
  have hXinf : (⋃ n, (f n : Set ℕ)).Infinite := by
    apply Set.infinite_of_injective_forall_mem hxinj
    intro n
    exact Set.mem_iUnion.mpr ⟨n + 1, Finset.mem_coe.mpr (hx n).1⟩
  obtain ⟨t, htB, htSub, htInit⟩ := hF (⋃ n, (f n : Set ℕ)) (Set.subset_univ _) hXinf
  obtain ⟨i, hi⟩ : ∃ i, (t : Set ℕ) ⊆ (f i : Set ℕ) ∧ 1 ≤ i := by
    have hchoice : ∀ y, ∃ n, y ∈ t → y ∈ f n := by
      intro y
      by_cases hy : y ∈ t
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (htSub (Finset.mem_coe.mpr hy))
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h => absurd h hy⟩
    choose n hn using hchoice
    refine ⟨t.sup n + 1, ?_, Nat.le_add_left 1 _⟩
    intro y hy
    have hyF : y ∈ t := Finset.mem_coe.mp hy
    have hle : n y ≤ t.sup n + 1 := le_trans (Finset.le_sup hyF) (Nat.le_succ _)
    exact Finset.mem_coe.mpr ((hmono hle).1 (hn y hyF))
  obtain ⟨t', ht'B, ht'seg, ht'ne⟩ := hmem i
  have hseg_t_fi : IsInitSeg t (f i) := by
    refine ⟨hi.1, fun x hxT hxt y hy => ?_⟩
    exact htInit x (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hxT⟩) hxt y hy
  have hseg_t : IsInitSeg t t' := isInitSeg_trans hseg_t_fi ht'seg
  have hteq : t = t' := hB t htB t' ht'B hseg_t
  have hfi_eq : f i = t := isInitSeg_antisymm (hteq.symm ▸ ht'seg) hseg_t_fi
  exact ht'ne (hfi_eq.trans hteq)

/-- The tree of a front block is well-founded under proper
initial-segment extension. -/
theorem tree_wellFoundedOn {B : Set (Finset ℕ)} (hB : Block B) (hF : IsFront B) :
    (TreeOf B).WellFoundedOn (fun u s => IsInitSeg s u ∧ s ≠ u) := by
  haveI : IsStrictOrder (Finset ℕ) (fun u s => IsInitSeg s u ∧ s ≠ u) :=
    isStrictOrder_initSeg
  rw [Set.wellFoundedOn_iff_no_descending_seq]
  rintro f hfs
  exact no_chain_of_front hB hF (fun n => f n)
    (fun n => f.map_rel_iff.mpr (Nat.lt_succ_self n)) hfs

/-- Nash–Williams for fronts: every front is Ramsey. -/
theorem nashWilliams_of_front {B : Set (Finset ℕ)} (hB : Block B) (hF : IsFront B)
    {χ : Finset ℕ → Fin 2} : NashWilliams B χ := by
  have hwf : WellFounded (fun u s : Finset ℕ =>
      (IsInitSeg s u ∧ s ≠ u) ∧ u ∈ TreeOf B ∧ s ∈ TreeOf B) := by
    have h := tree_wellFoundedOn hB hF
    rwa [Set.wellFoundedOn_iff] at h
  have hQ : ∀ s : Finset ℕ, ∀ M : Set ℕ, M.Infinite →
      M ⊆ {m | ∀ x ∈ s, x < m} →
      NashWilliamsOn (sectionAt B s) (fun t => χ (s ∪ t)) M := by
    refine hwf.fix (fun s ih M hM hMsub => ?_)
    by_cases hsB : s ∈ B
    · refine nashWilliamsOn_of_subset_singleton_empty _ M hM ?_
      intro t ht
      rw [Set.mem_singleton_iff]
      have hmem : s ∪ t ∈ B := ht.1
      have hseg : IsInitSeg s (s ∪ t) :=
        ⟨Finset.subset_union_left,
          fun x hx hxn y hy => ht.2 x (Finset.mem_union.mp hx |>.resolve_left hxn) y hy⟩
      have heq : s ∪ t = s := (hB s hsB (s ∪ t) hmem hseg).symm
      by_contra hne
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hyS : y ∈ s := by
        have h1 : y ∈ s ∪ t := Finset.mem_union_right s hy
        rwa [heq] at h1
      exact lt_irrefl y (ht.2 y hy y hyS)
    · refine nashWilliamsOn_of_sections hB hsB hM hMsub ?_
      intro n hn M' hM' hM'sub
      by_cases hu : insert n s ∈ TreeOf B
      · obtain ⟨t', ht'B, ht'seg, ht'ne⟩ := hu
        have hseg_s_u : IsInitSeg s (insert n s) :=
          isInitSeg_insert_right (isInitSeg_refl s) hn
        have hs_ne_u : s ≠ insert n s := by
          intro hseq
          have hnS : n ∈ s := hseq.symm ▸ Finset.mem_insert_self n s
          exact lt_irrefl n (hn n hnS)
        have hsT : s ∈ TreeOf B := by
          refine ⟨t', ht'B, isInitSeg_trans hseg_s_u ht'seg, ?_⟩
          intro hseq
          have hnT : n ∈ t' := ht'seg.1 (Finset.mem_insert_self n s)
          have hnS : n ∈ s := hseq.symm ▸ hnT
          exact lt_irrefl n (hn n hnS)
        exact ih (insert n s) ⟨⟨hseg_s_u, hs_ne_u⟩, ⟨t', ht'B, ht'seg, ht'ne⟩, hsT⟩
          M' hM' hM'sub
      · refine nashWilliamsOn_of_subset_singleton_empty _ M' hM' ?_
        intro t ht
        rw [Set.mem_singleton_iff]
        by_contra hne
        obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hyU : y ∉ insert n s := by
          intro hyU
          rcases Finset.mem_insert.mp hyU with hyeq | hyS
          · rw [hyeq] at hy
            exact lt_irrefl n (ht.2 n hy n (Finset.mem_insert_self n s))
          · exact lt_irrefl y (ht.2 y hy y (Finset.mem_insert.mpr (Or.inr hyS)))
        have hseg : IsInitSeg (insert n s) (insert n s ∪ t) := by
          refine ⟨Finset.subset_union_left, fun x hx hxn z hz => ?_⟩
          have hxT : x ∈ t := (Finset.mem_union.mp hx).resolve_left hxn
          exact ht.2 x hxT z hz
        have hne' : insert n s ≠ insert n s ∪ t := by
          intro heq
          exact hyU (heq.symm ▸ Finset.mem_union_right _ hy)
        exact hu ⟨insert n s ∪ t, ht.1, hseg, hne'⟩
  have h0 := hQ ∅ Set.univ Set.infinite_univ
    (fun m _ x hx => absurd hx (Finset.notMem_empty x))
  rw [sectionAt_empty] at h0
  obtain ⟨H, hHsub, hHinf, c, hcol⟩ := h0
  refine ⟨H, hHinf, c, ?_⟩
  intro s hs hsH
  have h := hcol s hs hsH
  simp only [Finset.empty_union] at h
  exact h

end Front

section OpenRamsey

/-- A finite set `s` is an initial segment of an infinite set `X`:
`s ⊆ X` and every element of `X` outside `s` exceeds every element
of `s`. This is the `IsFrontOn` form of initial segment, with the
infinite host made explicit. -/
def IsInitSegOf (s : Finset ℕ) (X : Set ℕ) : Prop :=
  (s : Set ℕ) ⊆ X ∧ ∀ x ∈ X, x ∉ s → ∀ y ∈ s, y < x

/-- A set `U` of infinite sets of naturals is Ellentuck-open if every
`X ∈ U` contains a basic neighbourhood `[s] = {Y : s ⊏ Y}` inside `U`:
some finite initial segment `s` of `X` such that every infinite `Y`
with `s` as an initial segment is in `U`. -/
def EllentuckOpen (U : Set (Set ℕ)) : Prop :=
  ∀ X ∈ U, X.Infinite → ∃ s : Finset ℕ, IsInitSegOf s X ∧
    ∀ Y : Set ℕ, Y.Infinite → IsInitSegOf s Y → Y ∈ U

/-- The Galvin–Prikry open Ramsey theorem, as a `def` (not an axiom):
every Ellentuck-open `U ⊆ [ℕ]^ω` has an infinite homogeneous set `H`
inside any prescribed infinite reservoir `K`, i.e. either `[H]^ω ⊆ U`
or `[H]^ω ∩ U = ∅`. The relativization to `K` is essential: the
dichotomy's Ramsey step must return its homogeneous set inside the
reservoir the game is played on (the absolute form is the case
`K = Set.univ`). Its proof is the remaining hard core of thin
Nash–Williams; the reduction below shows it implies `NashWilliamsOn`
for every block. -/
def OpenRamsey (K : Set ℕ) : Prop :=
  ∀ U : Set (Set ℕ), EllentuckOpen U →
    ∃ H : Set ℕ, H ⊆ K ∧ H.Infinite ∧
      ((∀ X : Set ℕ, X.Infinite → X ⊆ H → X ∈ U) ∨
       (∀ X : Set ℕ, X.Infinite → X ⊆ H → X ∉ U))

/-- Every finite subset `s` of an infinite set `H` extends to an
infinite `X ⊆ H` with `s` as an initial segment: take `s` together
with the elements of `H` above `s`'s maximum. -/
theorem exists_infinite_initSegOf_extension {H : Set ℕ} (hH : H.Infinite)
    {s : Finset ℕ} (hsH : (s : Set ℕ) ⊆ H) :
    ∃ X : Set ℕ, X.Infinite ∧ X ⊆ H ∧ IsInitSegOf s X := by
  refine ⟨(s : Set ℕ) ∪ (H ∩ Set.Ioi (s.sup id)), ?_, ?_, ?_⟩
  · -- `H` minus the finitely many elements `≤ sup s` lies in `X`.
    have hinf : (H \ Set.Iic (s.sup id)).Infinite :=
      hH.sdiff (Set.finite_Iic _)
    have hsub : H \ Set.Iic (s.sup id) ⊆
        (s : Set ℕ) ∪ (H ∩ Set.Ioi (s.sup id)) := by
      intro x hx
      obtain ⟨hxH, hxI⟩ := hx
      by_cases hxlt : s.sup id < x
      · exact Or.inr ⟨hxH, hxlt⟩
      · exact absurd (Set.mem_Iic.mpr (not_lt.mp hxlt)) hxI
    exact Set.Infinite.mono hsub hinf
  · intro x hx
    rcases hx with hx | ⟨hxH, -⟩
    · exact hsH hx
    · exact hxH
  · refine ⟨Set.subset_union_left, fun x hx hxs y hy => ?_⟩
    rcases hx with hx | ⟨-, hxI⟩
    · exact absurd (Finset.mem_coe.mp hx) hxs
    · have hy_le : y ≤ s.sup id := Finset.le_sup (f := id) hy
      exact lt_of_le_of_lt hy_le hxI

/-- Two finite initial segments of the same infinite set are
comparable as finite initial segments (the infinite-host form of
`isInitSeg_total`). -/
theorem initSegOf_total {s t : Finset ℕ} {X : Set ℕ}
    (hs : IsInitSegOf s X) (ht : IsInitSegOf t X) : IsInitSeg s t ∨ IsInitSeg t s := by
  by_cases hsub : s ⊆ t
  · left
    refine ⟨hsub, fun x hxt hxs y hy => ?_⟩
    exact hs.2 x (ht.1 hxt) hxs y hy
  · right
    have htsub : t ⊆ s := by
      intro z hz
      by_contra hzns
      obtain ⟨y, hy, hyn⟩ := Finset.not_subset.mp hsub
      have hyX : y ∈ X := hs.1 hy
      have hzX : z ∈ X := ht.1 hz
      have hyz : y < z := hs.2 z hzX hzns y hy
      have hzy : z < y := ht.2 y hyX hyn z hz
      exact absurd (lt_trans hyz hzy) (lt_irrefl _)
    refine ⟨htsub, fun x hxs hxt y hy => ?_⟩
    exact ht.2 x (hs.1 hxs) hxt y hy

/-- Open Ramsey implies Nash–Williams for every block, inside any
prescribed infinite reservoir: apply it to
`U₀ = {X : ∃ s ∈ B, s ⊏ X ∧ χ s = 0}` (Ellentuck-open, with the same
witness `s` for every `Y` above `s`). On the homogeneous side
`[H]^ω ⊆ U₀`, a member `s ∈ B` below `H` extends to an `X ⊆ H` with
`s ⊏ X`; `X ∈ U₀` gives `t ∈ B` with `t ⊏ X` and `χ t = 0`, and
thinness (`initSegOf_total` + `Block`) forces `s = t`, so `χ s = 0`.
On the disjoint side, the same extension shows `χ s ≠ 0` (else `X`
would be in `U₀`), hence `χ s = 1`. -/
theorem nashWilliams_of_openRamsey {B : Set (Finset ℕ)} (hB : Block B)
    {K : Set ℕ} (hK : K.Infinite) (hOR : OpenRamsey K)
    {χ : Finset ℕ → Fin 2} : NashWilliamsOn B χ K := by
  have hopen : EllentuckOpen {X : Set ℕ | ∃ s ∈ B, IsInitSegOf s X ∧ χ s = 0} := by
    intro X hX _
    obtain ⟨s, hsB, hsX, hχ⟩ := hX
    exact ⟨s, hsX, fun Y _ hsY => ⟨s, hsB, hsY, hχ⟩⟩
  obtain ⟨H, hHsub, hHinf, hcase⟩ :=
    hOR {X : Set ℕ | ∃ s ∈ B, IsInitSegOf s X ∧ χ s = 0} hopen
  rcases hcase with hsub | hdisj
  · refine ⟨H, hHsub, hHinf, 0, fun s hsB hsH => ?_⟩
    obtain ⟨X, hXinf, hXH, hsX⟩ := exists_infinite_initSegOf_extension hHinf hsH
    obtain ⟨t, htB, htX, hχt⟩ := hsub X hXinf hXH
    rcases initSegOf_total hsX htX with hseg | hseg
    · have heq : s = t := hB s hsB t htB hseg
      rw [heq]
      exact hχt
    · have heq : t = s := hB t htB s hsB hseg
      rw [← heq]
      exact hχt
  · refine ⟨H, hHsub, hHinf, 1, fun s hsB hsH => ?_⟩
    obtain ⟨X, hXinf, hXH, hsX⟩ := exists_infinite_initSegOf_extension hHinf hsH
    have hXU : X ∉ {X : Set ℕ | ∃ s ∈ B, IsInitSegOf s X ∧ χ s = 0} :=
      hdisj X hXinf hXH
    have hne : χ s ≠ 0 := by
      intro hχ
      exact hXU ⟨s, hsB, hsX, hχ⟩
    have h01 : χ s = 0 ∨ χ s = 1 := by omega
    rcases h01 with h | h
    · exact absurd h hne
    · exact h

end OpenRamsey

section PairGame

/-- Sorting a finite set by deleting its minimum: the increasing
enumeration of `s` starts with `s.min'` and continues with the
increasing enumeration of the remainder. This is the induction step for
all the sorted-list lemmas below (`Finset.sort_insert` does the work). -/
theorem sort_insert_min' {s : Finset ℕ} (hs : s.Nonempty) :
    (s.sort (· ≤ ·)) = s.min' hs :: (s.erase (s.min' hs)).sort (· ≤ ·) := by
  have h1 : ∀ b ∈ s.erase (s.min' hs), s.min' hs ≤ b :=
    fun b hb => Finset.min'_le s b (Finset.mem_of_mem_erase hb)
  have h2 : s.min' hs ∉ s.erase (s.min' hs) := by simp
  conv_lhs => rw [← Finset.insert_erase (Finset.min'_mem s hs)]
  rw [Finset.sort_insert (· ≤ ·) h1 h2]

/-- The increasing enumerations respect initial segments: if `s` is an
initial segment of `t`, the sorted list of `s` is a prefix of the sorted
list of `t`. Induction on the cardinality, deleting the minimum at each
step (the minimum of `s` is the minimum of `t`: the minimum of `t` lies
in `s`, else it would exceed every element of `s`, including `s`'s own
minimum). -/
theorem sort_prefix_of_isInitSeg_aux : ∀ n : ℕ, ∀ s t : Finset ℕ,
    s.card = n → IsInitSeg s t → (s.sort (· ≤ ·)) <+: (t.sort (· ≤ ·))
  | 0, s, _, hcard, _ => by
    have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hs
    rw [Finset.sort_empty]
    exact List.nil_prefix
  | n + 1, s, t, hcard, h => by
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    have htne : t.Nonempty := ⟨s.min' hsne, h.1 (Finset.min'_mem s hsne)⟩
    have hmin_eq : s.min' hsne = t.min' htne := by
      apply le_antisymm
      · refine Finset.min'_le s (t.min' htne) ?_
        by_contra hnot
        have hlt : s.min' hsne < t.min' htne :=
          h.2 _ (Finset.min'_mem t htne) hnot _ (Finset.min'_mem s hsne)
        have hle : t.min' htne ≤ s.min' hsne :=
          Finset.min'_le t _ (h.1 (Finset.min'_mem s hsne))
        omega
      · exact Finset.min'_le t _ (h.1 (Finset.min'_mem s hsne))
    have hcard_erase : (s.erase (s.min' hsne)).card = n := by
      rw [Finset.card_erase_of_mem (Finset.min'_mem s hsne)]
      omega
    have hseg_erase : IsInitSeg (s.erase (s.min' hsne)) (t.erase (s.min' hsne)) := by
      constructor
      · intro x hx
        rw [Finset.mem_erase] at hx ⊢
        exact ⟨hx.1, h.1 hx.2⟩
      · intro x hx hxn y hy
        rw [Finset.mem_erase] at hx hy
        have hxns : x ∉ s := by
          intro hxs
          exact hxn (Finset.mem_erase.mpr ⟨hx.1, hxs⟩)
        exact h.2 x hx.2 hxns y hy.2
    have hsort_erase := sort_prefix_of_isInitSeg_aux n _ _ hcard_erase hseg_erase
    rw [sort_insert_min' hsne, sort_insert_min' htne, ← hmin_eq]
    exact List.cons_prefix_cons.mpr ⟨rfl, hsort_erase⟩

/-- The increasing enumerations respect initial segments. -/
theorem sort_prefix_of_isInitSeg {s t : Finset ℕ} (h : IsInitSeg s t) :
    (s.sort (· ≤ ·)) <+: (t.sort (· ≤ ·)) :=
  sort_prefix_of_isInitSeg_aux s.card s t rfl h

/-- The singleton labels along an increasing enumeration are `H`-big:
successive singletons are strictly increasing. Induction on the
cardinality, deleting the minimum at each step. -/
theorem isHBig_sort_singletons_aux : ∀ n : ℕ, ∀ s : Finset ℕ,
    s.card = n → IsHBig ((s.sort (· ≤ ·)).map fun k => ({k} : Finset ℕ))
  | 0, s, hcard => by
    have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hs
    rw [Finset.sort_empty, List.map_nil]
    exact List.Pairwise.nil
  | n + 1, s, hcard => by
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hcard_erase : (s.erase (s.min' hsne)).card = n := by
      rw [Finset.card_erase_of_mem (Finset.min'_mem s hsne)]
      omega
    rw [sort_insert_min' hsne]
    simp only [List.map_cons]
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro B hB a ha b hb
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
      rw [Finset.mem_singleton] at ha hb
      subst ha
      rw [hb]
      have hk_mem : k ∈ s.erase (s.min' hsne) := (Finset.mem_sort _).mp hk
      have hlt : s.min' hsne < k := by
        have hle : s.min' hsne ≤ k :=
          Finset.min'_le s k (Finset.mem_of_mem_erase hk_mem)
        have hne : k ≠ s.min' hsne := (Finset.mem_erase.mp hk_mem).1
        omega
      exact hlt
    · exact isHBig_sort_singletons_aux n _ hcard_erase

/-- The singleton labels along an increasing enumeration are `H`-big. -/
theorem isHBig_sort_singletons (s : Finset ℕ) :
    IsHBig ((s.sort (· ≤ ·)).map fun k => ({k} : Finset ℕ)) :=
  isHBig_sort_singletons_aux s.card s rfl

/-- A silent Builder round writing a single fresh value `n`: the Architect
does not move, the node is not a `G`-successor, and `Δ = {n}` has
cardinality `1`, the cardinality the game rules prescribe for a silent
non-`G` round (`prescribedCard_silent_nonsucc`). Silent rounds are the
Builder's moves between two Architect decisions: the Architect's
next-move declaration fixes when he moves again, and the Builder fills
the intervening nodes with fresh values, one round per value. -/
def silentRound (n : ℕ) : GameRound where
  movesArch := false
  d := 0
  gSucc := false
  Δ := {n}
  hcard := by
    rw [Finset.card_singleton, prescribedCard_silent_nonsucc]

theorem silentRound_movesArch (n : ℕ) : (silentRound n).movesArch = false := rfl

theorem silentRound_Δ (n : ℕ) : (silentRound n).Δ = {n} := rfl

/-- Extending a play by silent Builder rounds, one per element of `s` in
increasing order: the Builder's move between two Architect decisions. -/
def extendSilent (p : GamePlay) (s : Finset ℕ) : GamePlay :=
  p ++ (s.sort (· ≤ ·)).map silentRound

theorem extendSilent_empty (p : GamePlay) : extendSilent p ∅ = p := by
  simp [extendSilent]

/-- Positions extend monotonically with initial segments: if `s` is an
initial segment of `t`, the play reached by the Builder's values `s` is
a prefix of the play reached by `t`. This is the position induction the
dichotomy's block argument rests on. -/
theorem extendSilent_prefix_of_isInitSeg {p : GamePlay} {s t : Finset ℕ}
    (h : IsInitSeg s t) : extendSilent p s <+: extendSilent p t := by
  obtain ⟨u, hu⟩ := (sort_prefix_of_isInitSeg h).map silentRound
  exact ⟨u, by simp only [extendSilent, List.append_assoc, hu]⟩

/-- A silent extension by fresh values keeps a play `H`-big: the new
singleton labels are strictly increasing and exceed every earlier
value. -/
theorem extendSilent_isHBig {p : GamePlay} (hp : p.IsHBig) {s : Finset ℕ}
    (hfresh : ∀ r ∈ p, ∀ x ∈ r.Δ, ∀ n ∈ s, x < n) :
    (extendSilent p s).IsHBig := by
  have hmap : ((extendSilent p s).map fun r => r.Δ) =
      (p.map fun r => r.Δ) ++ ((s.sort (· ≤ ·)).map fun k => ({k} : Finset ℕ)) := by
    show ((p ++ (s.sort (· ≤ ·)).map silentRound).map fun r => r.Δ) = _
    rw [List.map_append, List.map_map]
    congr 1
  have hmain : IsHBig ((extendSilent p s).map fun r => r.Δ) := by
    rw [hmap, isHBig_append]
    refine ⟨hp, isHBig_sort_singletons s, ?_⟩
    intro A hA B hB a ha b hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hA
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hB
    rw [Finset.mem_singleton] at hb
    rw [hb]
    exact hfresh r hr a ha n ((Finset.mem_sort _).mp hn)
  exact hmain

/-- The decision sets above a position `p` for a strategy `σ`: the finite
sets `s` of Builder values that carry `p`, by silent rounds, to the
*first* position at which `σ` moves again — `σ` answers `(true, _)` on
`extendSilent p s`, and on no proper initial segment of `s`. These are
the sets the Nash–Williams block argument is applied to: the first
decision point is forced, so a decision set cannot be a proper initial
segment of another one. -/
def DecisionSet (σ : ArchitectStrategy) (p : GamePlay) : Set (Finset ℕ) :=
  { s | (σ (extendSilent p s)).1 = true ∧
    ∀ u, IsInitSeg u s → u ≠ s → (σ (extendSilent p u)).1 ≠ true }

theorem mem_decisionSet {σ : ArchitectStrategy} {p : GamePlay} {s : Finset ℕ} :
    s ∈ DecisionSet σ p ↔ (σ (extendSilent p s)).1 = true ∧
      ∀ u, IsInitSeg u s → u ≠ s → (σ (extendSilent p u)).1 ≠ true :=
  Iff.rfl

/-- The game block lemma (the interface between the pair game and
Nash–Williams, thesis § "A Ramsey Dichotomy"): for a fixed strategy
`σ` and position `p`, the decision sets form a block — no decision set
is a proper initial segment of another, because a proper initial
segment of a decision set would already be a position at which `σ`
moves, contradicting minimality. -/
theorem pairGameBlock (σ : ArchitectStrategy) (p : GamePlay) :
    Block (DecisionSet σ p) := by
  intro s hs t ht hseg
  by_contra hne
  exact ht.2 s hseg hne hs.1

/-- The dichotomy's Ramsey step, in interface form: applying thin
Nash–Williams (via open Ramsey) to the decision block gives an infinite
`H` inside any prescribed infinite reservoir `K` on which any prescribed
colouring `χ'` of decision sets is constant. The remaining input to the
dichotomy is the colouring itself: `χ'` must be the colour of the pair
eventually built from the decision point, which needs the pair-game-to-tree
production function (not yet built); once it is, this theorem is the
Ramsey step of the dichotomy. -/
theorem pairGame_dichotomy {σ : ArchitectStrategy} {p : GamePlay}
    {K : Set ℕ} (hK : K.Infinite) (hOR : OpenRamsey K) (χ' : Finset ℕ → Fin 2) :
    ∃ H : Set ℕ, H ⊆ K ∧ H.Infinite ∧ ∃ c : Fin 2,
      ∀ s ∈ DecisionSet σ p, (s : Set ℕ) ⊆ H → χ' s = c :=
  nashWilliams_of_openRamsey (pairGameBlock σ p) hK hOR

end PairGame

section FiniteCover

/-- The values written in a completed state's three pair plays all lie
in `H`: "the Builder plays (sufficiently large) in `H`", at the
completed-state level. The `H`-big part is already in the readings
(`GamePlay.IsHBig`); this is the "in `H`" part. -/
def PlaysIn (G' : IterState) (H : Set ℕ) : Prop :=
  ∀ k : Fin 3, ∀ r ∈ G'.play.play.plays k, ∀ x ∈ r.Δ, x ∈ H

/-- The σ-free reading of a completed state as three pairwise-good `W₃`
trees: the same as `CompleteStateReading` minus the "follows `σ`"
conjunct. This is the reading the Builder branch of the dichotomy
consumes: "every large Builder play wins" is a statement about the
pairs a completed state produces, whatever strategy the Architect
followed (or none). -/
def CompleteStateReadingFree (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (G' : IterState) (T₁ T₂ T₃ : W3Tree fund) : Prop :=
  WLT T₁.1 T₂.1 ∧ WLT T₂.1 T₃.1 ∧
  GoodPair fund T₁.1 T₂.1 ∧ GoodPair fund T₁.1 T₃.1 ∧ GoodPair fund T₂.1 T₃.1 ∧
  ∀ k : Fin 3, GamePlay.IsHBig (G'.play.play.plays k)

/-- A σ-reading is a free reading (drop the "follows `σ`" conjunct). -/
theorem completeStateReading_free {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {G' : IterState} {σ : ArchitectStrategy} {T₁ T₂ T₃ : W3Tree fund}
    (h : CompleteStateReading fund G' σ T₁ T₂ T₃) :
    CompleteStateReadingFree fund G' T₁ T₂ T₃ := by
  obtain ⟨h12, h23, hg12, hg13, hg23, hplays⟩ := h
  exact ⟨h12, h23, hg12, hg13, hg23, fun k => (hplays k).2⟩

/-- `σ` is winning for `χ` on `H` (completed-state form): every complete
invariant state whose three pair plays are `H`-big and take all their
values in `H`, and whose three trees can be read off following `σ`,
yields the colour-`1` triangle. This is the `H`-indexed form of
`IsWinningArchitect` that the dichotomy theorem produces; the
un-indexed form is the special case "for every `H`" (see
`isWinningArchitectOn_of_isWinningArchitect`). -/
def IsWinningArchitectOn (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (H : Set ℕ) (σ : ArchitectStrategy) (χ : Sym2 (W3Tree fund) → Fin 2) : Prop :=
  ∀ (G' : IterState), G'.fund = fund → G'.play.Complete → G'.Inv →
    PlaysIn G' H →
    ∀ T₁ T₂ T₃ : W3Tree fund, CompleteStateReading fund G' σ T₁ T₂ T₃ →
      χ s(T₁, T₂) = 1 ∧ χ s(T₁, T₃) = 1 ∧ χ s(T₂, T₃) = 1

/-- The un-indexed winning notion implies the `H`-indexed one, for
every `H` (the `H`-indexed form only quantifies over a subset of the
completed states). -/
theorem isWinningArchitectOn_of_isWinningArchitect
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} {H : Set ℕ}
    {σ : ArchitectStrategy} {χ : Sym2 (W3Tree fund) → Fin 2}
    (h : IsWinningArchitect fund σ χ) : IsWinningArchitectOn fund H σ χ := by
  intro G' hfund hcomp hinv _ T₁ T₂ T₃ hread
  exact h G' hfund hcomp hinv T₁ T₂ T₃ hread

/-- Winning on a larger reservoir implies winning on a smaller one:
plays in `H` are plays in `H'`. -/
theorem isWinningArchitectOn_mono {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {H H' : Set ℕ} (h : H ⊆ H') {σ : ArchitectStrategy}
    {χ : Sym2 (W3Tree fund) → Fin 2}
    (hw : IsWinningArchitectOn fund H' σ χ) : IsWinningArchitectOn fund H σ χ := by
  intro G' hfund hcomp hinv hH T₁ T₂ T₃ hread
  exact hw G' hfund hcomp hinv (fun k r hr x hx => h (hH k r hr x hx)) T₁ T₂ T₃ hread

/-- The Builder branch of the dichotomy on `H` (completed-state form):
every complete invariant state whose three pair plays are `H`-big and
take all their values in `H` reads off three pairs, all of colour `0`
— every sufficiently large Builder play wins. Stated with the free
reading, since no strategy is involved. -/
def BuilderWinsOn (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (H : Set ℕ) (χ : Sym2 (W3Tree fund) → Fin 2) : Prop :=
  ∀ (G' : IterState), G'.fund = fund → G'.play.Complete → G'.Inv →
    PlaysIn G' H →
    ∀ T₁ T₂ T₃ : W3Tree fund, CompleteStateReadingFree fund G' T₁ T₂ T₃ →
      χ s(T₁, T₂) = 0 ∧ χ s(T₁, T₃) = 0 ∧ χ s(T₂, T₃) = 0

/-- The Builder branch is monotone in the reservoir: plays in `H` are
plays in `H'`. -/
theorem builderWinsOn_mono {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {H H' : Set ℕ} (h : H ⊆ H') {χ : Sym2 (W3Tree fund) → Fin 2}
    (hw : BuilderWinsOn fund H' χ) : BuilderWinsOn fund H χ := by
  intro G' hfund hcomp hinv hH T₁ T₂ T₃ hread
  exact hw G' hfund hcomp hinv (fun k r hr x hx => h (hH k r hr x hx)) T₁ T₂ T₃ hread

/-- The Ramsey dichotomy (thesis § "A Ramsey Dichotomy", Theorem), as
a `def` (not an axiom): for every colouring `χ` and every infinite
reservoir `K`, there is an infinite `H ⊆ K` such that, when the
Builder plays sufficiently large in `H`, either the Architect has a
winning strategy `σ` or every sufficiently large Builder play wins.
Its proof is the remaining hard core of (R-dich): the position
induction whose Nash–Williams step is `pairGame_dichotomy` and whose
diagonal step is `exists_diagonal`. Stated at the completed-state
(three-tree) level, matching `IsWinningArchitect`; the pair-game-level
form (over `GamePlay`, needing the pair-game-to-tree production
function) is equivalent modulo that production function. -/
def RamseyDichotomy (fund : Ordinal.{0} → ℕ → Ordinal.{0}) : Prop :=
  ∀ (χ : Sym2 (W3Tree fund) → Fin 2) (K : Set ℕ), K.Infinite →
    ∃ H : Set ℕ, H ⊆ K ∧ H.Infinite ∧
      ((∃ σ : ArchitectStrategy, IsWinningArchitectOn fund H σ χ) ∨
        BuilderWinsOn fund H χ)

/-- The auxiliary colouring for the finite-cover corollary (thesis §
"A Ramsey Dichotomy", Corollary): `χᵢ` is `1` exactly on the pairs of
colour `1` lying in the class `Gᵢ`. An Architect strategy winning for
`χᵢ` therefore wins for `χ` and always produces pairs in `Gᵢ`. -/
noncomputable def coverColoring {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (χ : Sym2 (W3Tree fund) → Fin 2) (Gi : Set (Sym2 (W3Tree fund))) :
    Sym2 (W3Tree fund) → Fin 2 :=
  fun p => if χ p = 1 ∧ p ∈ Gi then (1 : Fin 2) else 0

/-- `χᵢ` is `1` exactly on the colour-`1` pairs in `Gᵢ`. -/
theorem coverColoring_eq_one {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {χ : Sym2 (W3Tree fund) → Fin 2} {Gi : Set (Sym2 (W3Tree fund))}
    {p : Sym2 (W3Tree fund)} :
    coverColoring χ Gi p = 1 ↔ χ p = 1 ∧ p ∈ Gi := by
  show (if χ p = 1 ∧ p ∈ Gi then (1 : Fin 2) else 0) = 1 ↔ χ p = 1 ∧ p ∈ Gi
  constructor
  · intro h1
    by_cases h : χ p = 1 ∧ p ∈ Gi
    · exact h
    · rw [if_neg h] at h1
      exact absurd h1 (by decide)
  · intro h
    rw [if_pos h]

/-- `χᵢ` is `0` on pairs of colour `≠ 1`. -/
theorem coverColoring_eq_zero_of_chi_ne_one {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {χ : Sym2 (W3Tree fund) → Fin 2} {Gi : Set (Sym2 (W3Tree fund))}
    {p : Sym2 (W3Tree fund)} (h : χ p ≠ 1) : coverColoring χ Gi p = 0 := by
  show (if χ p = 1 ∧ p ∈ Gi then (1 : Fin 2) else 0) = 0
  rw [if_neg (fun hcon => h hcon.1)]

/-- `χᵢ` is `0` on pairs outside `Gᵢ`. -/
theorem coverColoring_eq_zero_of_notMem {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    {χ : Sym2 (W3Tree fund) → Fin 2} {Gi : Set (Sym2 (W3Tree fund))}
    {p : Sym2 (W3Tree fund)} (h : p ∉ Gi) : coverColoring χ Gi p = 0 := by
  show (if χ p = 1 ∧ p ∈ Gi then (1 : Fin 2) else 0) = 0
  rw [if_neg (fun hcon => h hcon.2)]

/-- Successive dichotomy: applying the dichotomy to the first `m`
colourings of a `Fin (n+1)`-indexed family, shrinking the reservoir
at each step, gives one infinite `H` on which every one of the first
`m` colourings is determined. Both branches of the dichotomy are
monotone in the reservoir, so determinations survive shrinking. -/
theorem exists_determined_shrinking {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hDich : RamseyDichotomy fund) {n : ℕ}
    (χ : Fin (n + 1) → Sym2 (W3Tree fund) → Fin 2) :
    ∀ (m : ℕ) (K : Set ℕ), K.Infinite →
      ∃ H : Set ℕ, H ⊆ K ∧ H.Infinite ∧
        ∀ i : Fin (n + 1), i.val < m →
          (∃ σ : ArchitectStrategy, IsWinningArchitectOn fund H σ (χ i)) ∨
            BuilderWinsOn fund H (χ i) := by
  intro m
  induction m with
  | zero =>
    intro K hK
    exact ⟨K, Set.Subset.refl K, hK, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro K hK
    obtain ⟨H', hH'K, hH'inf, hdet⟩ := ih K hK
    by_cases hm : m < n + 1
    · obtain ⟨H'', hH''H', hH''inf, hcase⟩ := hDich (χ ⟨m, hm⟩) H' hH'inf
      refine ⟨H'', Set.Subset.trans hH''H' hH'K, hH''inf, fun i hi => ?_⟩
      by_cases him : i.val = m
      · have hi' : i = ⟨m, hm⟩ := Fin.ext him
        rw [hi']
        exact hcase
      · have hilt : i.val < m := by omega
        rcases hdet i hilt with ⟨σ, hσ⟩ | hb
        · exact Or.inl ⟨σ, isWinningArchitectOn_mono hH''H' hσ⟩
        · exact Or.inr (builderWinsOn_mono hH''H' hb)
    · refine ⟨H', hH'K, hH'inf, fun i hi => ?_⟩
      have hilt : i.val < m := by
        have hlt : i.val < n + 1 := i.isLt
        omega
      exact hdet i hilt

/-- The finite-cover corollary of the dichotomy (thesis § "A Ramsey
Dichotomy", Corollary; paper §2.3): if the Architect has a winning
strategy `σ₀` for `χ` on `H₀`, and the pairs are covered by finitely
many classes `G₀, …, Gₙ`, then there is an infinite `H ⊆ H₀` and a
class `Gᵢ` such that the Architect has a winning strategy on `H`
guaranteeing the constructed pairs lie in `Gᵢ` — i.e. a strategy
winning for the auxiliary colouring `χᵢ` (which is `1` exactly on
colour-`1` pairs in `Gᵢ`). The proof applies the dichotomy to each
`χᵢ` in succession (`exists_determined_shrinking`); if some `χᵢ`
gives the Architect branch we are done, and if every `χᵢ` gives the
Builder branch, a completed `σ₀`-play on `H` contradicts it (its
first pair has colour `1` and lies in some `Gᵢ`, so `χᵢ` is `1` on
it, against the Builder branch's `0`) — or, if no such completed
`σ₀`-play exists on `H`, `σ₀` is vacuously winning for `χ₀` on `H`. -/
theorem finite_cover_corollary {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hDich : RamseyDichotomy fund) {n : ℕ}
    (G : Fin (n + 1) → Set (Sym2 (W3Tree fund)))
    (hcover : ∀ p : Sym2 (W3Tree fund), ∃ i, p ∈ G i)
    {H₀ : Set ℕ} (hH₀ : H₀.Infinite)
    {σ₀ : ArchitectStrategy} {χ : Sym2 (W3Tree fund) → Fin 2}
    (hwin : IsWinningArchitectOn fund H₀ σ₀ χ) :
    ∃ H : Set ℕ, H ⊆ H₀ ∧ H.Infinite ∧
      ∃ i : Fin (n + 1), ∃ σ : ArchitectStrategy,
        IsWinningArchitectOn fund H σ (coverColoring χ (G i)) := by
  classical
  obtain ⟨H, hHH₀, hHinf, hdet⟩ :=
    exists_determined_shrinking hDich (fun i => coverColoring χ (G i)) (n + 1) H₀ hH₀
  have hdet' : ∀ i : Fin (n + 1),
      (∃ σ : ArchitectStrategy, IsWinningArchitectOn fund H σ (coverColoring χ (G i))) ∨
        BuilderWinsOn fund H (coverColoring χ (G i)) :=
    fun i => hdet i i.isLt
  by_cases hArch : ∃ i : Fin (n + 1), ∃ σ : ArchitectStrategy,
      IsWinningArchitectOn fund H σ (coverColoring χ (G i))
  · obtain ⟨i, σ, hσ⟩ := hArch
    exact ⟨H, hHH₀, hHinf, i, σ, hσ⟩
  · have hBuild : ∀ i : Fin (n + 1), BuilderWinsOn fund H (coverColoring χ (G i)) := by
      intro i
      rcases hdet' i with h | h
      · exact absurd ⟨i, h⟩ hArch
      · exact h
    by_cases hplay : ∃ G' : IterState, ∃ T₁ T₂ T₃ : W3Tree fund,
        G'.fund = fund ∧ G'.play.Complete ∧ G'.Inv ∧ PlaysIn G' H ∧
          CompleteStateReading fund G' σ₀ T₁ T₂ T₃
    · obtain ⟨G', T₁, T₂, T₃, hG'fund, hG'comp, hG'inv, hG'H, hread⟩ := hplay
      have hH₀' : PlaysIn G' H₀ := fun k r hr x hx => hHH₀ (hG'H k r hr x hx)
      obtain ⟨hc12, -, -⟩ := hwin G' hG'fund hG'comp hG'inv hH₀' T₁ T₂ T₃ hread
      obtain ⟨i, hi⟩ := hcover s(T₁, T₂)
      obtain ⟨h012, -, -⟩ :=
        (hBuild i) G' hG'fund hG'comp hG'inv hG'H T₁ T₂ T₃
          (completeStateReading_free hread)
      have h1 : coverColoring χ (G i) s(T₁, T₂) = 1 :=
        coverColoring_eq_one.mpr ⟨hc12, hi⟩
      rw [h1] at h012
      exact absurd h012 (by decide)
    · refine ⟨H, hHH₀, hHinf, ⟨0, Nat.zero_lt_succ n⟩, σ₀, ?_⟩
      intro G' hG'fund hG'comp hG'inv hG'H T₁ T₂ T₃ hread
      exact absurd ⟨G', T₁, T₂, T₃, hG'fund, hG'comp, hG'inv, hG'H, hread⟩ hplay

end FiniteCover

section PositionInduction

/-! ### Prefix toolkit

The strategy-combination argument below compares decision sets by
comparing the silent plays they generate. These are the list lemmas
it needs: prefixes of one list are comparable, taking is monotone in
the prefix order, and a prefix of mapped lists is a prefix of the
originals when the map is injective. -/

/-- A prefix is recovered by taking its length. -/
theorem isPrefix_take_eq {α : Type*} {a c : List α} (h : a <+: c) :
    c.take a.length = a := by
  obtain ⟨u, hu⟩ := h
  rw [← hu, List.take_left]

/-- Taking is monotone in the prefix order. -/
theorem take_isPrefix_take {α : Type*} {c : List α} {m n : ℕ} (h : m ≤ n) :
    c.take m <+: c.take n := by
  refine ⟨(c.drop m).take (n - m), ?_⟩
  by_cases hm : c.length ≤ m
  · rw [List.take_of_length_le hm, List.take_of_length_le (le_trans hm h),
      List.drop_eq_nil_of_le hm]
    simp
  · have hm' : m < c.length := Nat.lt_of_not_le hm
    have hlen : (c.take m).length = m := by
      rw [List.length_take]; exact min_eq_left (Nat.le_of_lt hm')
    have htake : (c.take m).take n = c.take m :=
      List.take_of_length_le (by rw [hlen]; exact h)
    have key : c.take n = (c.take m ++ c.drop m).take n := by
      rw [List.take_append_drop]
    rw [key, List.take_append, hlen, htake]

/-- Two prefixes of one list are comparable. (The `List ℕ` special
case is `isPrefix_total_of_isPrefix` in `WGame.lean`; this is the
generic form the game lists need.) -/
theorem isPrefix_total_gen {α : Type*} {a b c : List α}
    (ha : a <+: c) (hb : b <+: c) : a <+: b ∨ b <+: a := by
  rcases le_total a.length b.length with h | h
  · left
    rw [← isPrefix_take_eq ha, ← isPrefix_take_eq hb]
    exact take_isPrefix_take h
  · right
    rw [← isPrefix_take_eq ha, ← isPrefix_take_eq hb]
    exact take_isPrefix_take h

/-- A prefix of a list is a prefix of any long enough take of it. -/
theorem isPrefix_take_of_le {α : Type*} {q₀ q : List α} {i : ℕ} (h : q₀ <+: q)
    (hle : q₀.length ≤ i) (_hi : i ≤ q.length) : q₀ <+: q.take i := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u.take (i - q₀.length), ?_⟩
  conv_rhs => rw [← hu, List.take_append, List.take_of_length_le hle]

/-- Mapping by an injective function is injective. -/
theorem map_injective_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (List.map f) := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b l₂ => simp at h
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hab, htail⟩ := h
      rw [hf hab, ih htail]

/-- A prefix of mapped lists is a prefix of the originals, when the
map is injective. -/
theorem isPrefix_map_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {l₁ l₂ : List α}
    (h : l₁.map f <+: l₂.map f) : l₁ <+: l₂ := by
  have hlen : l₁.length ≤ l₂.length := by
    have hle := h.length_le
    simpa using hle
  have htake : l₂.take l₁.length = l₁ := by
    apply map_injective_of_injective hf
    rw [List.map_take]
    have h2 := isPrefix_take_eq h
    simpa using h2
  rw [← htake]
  exact ⟨l₂.drop l₁.length, List.take_append_drop _ _⟩

/-- Inserting the same fresh minimum on both sides preserves initial
segments (the freshness hypotheses are not needed: the gap condition
itself excludes the inserted element). -/
theorem isInitSeg_insert_both {A B : Finset ℕ} {m : ℕ} (h : IsInitSeg A B)
    (hlt : ∀ y ∈ B, m < y) :
    IsInitSeg (insert m A) (insert m B) := by
  refine ⟨Finset.insert_subset_insert m h.1, fun x hx hxns y hy => ?_⟩
  rcases Finset.mem_insert.mp hx with hxm | hxB
  · rw [hxm] at hxns
    exact absurd (Finset.mem_insert_self m A) hxns
  · have hxA : x ∉ A := fun hxs => hxns (Finset.mem_insert_of_mem hxs)
    rcases Finset.mem_insert.mp hy with hym | hyA
    · rw [hym]
      exact hlt x hxB
    · exact h.2 x hxB hxA y hyA

/-- The increasing enumerations respect initial segments, in the
converse direction: a prefix of sorted lists is an initial segment.
Induction on the cardinality, deleting the minimum at each step (the
minimum of `s` is the minimum of `t`: the two sorted lists share
their head). -/
theorem isInitSeg_of_sort_prefix_aux : ∀ n : ℕ, ∀ s t : Finset ℕ,
    s.card = n → (s.sort (· ≤ ·)) <+: (t.sort (· ≤ ·)) → IsInitSeg s t
  | 0, s, _, hcard, _ => by
    have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hs
    exact isInitSeg_empty _
  | n + 1, s, t, hcard, hpre => by
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    have htne : t.Nonempty := by
      have hlen : (s.sort (· ≤ ·)).length = n + 1 := by
        rw [Finset.length_sort]; omega
      have hle := hpre.length_le
      rw [Finset.length_sort, Finset.length_sort] at hle
      exact Finset.card_pos.mp (by omega)
    have hmin_eq : s.min' hsne = t.min' htne := by
      have hpre' := hpre
      rw [sort_insert_min' hsne, sort_insert_min' htne] at hpre'
      exact (List.cons_prefix_cons.mp hpre').1
    have hcard_erase : (s.erase (s.min' hsne)).card = n := by
      rw [Finset.card_erase_of_mem (Finset.min'_mem s hsne)]
      omega
    have hseg_erase : IsInitSeg (s.erase (s.min' hsne)) (t.erase (s.min' hsne)) := by
      apply isInitSeg_of_sort_prefix_aux n _ _ hcard_erase
      have hpre' := hpre
      rw [sort_insert_min' hsne, sort_insert_min' htne, ← hmin_eq] at hpre'
      exact (List.cons_prefix_cons.mp hpre').2
    have hseq : s = insert (s.min' hsne) (s.erase (s.min' hsne)) :=
      (Finset.insert_erase (Finset.min'_mem s hsne)).symm
    have hteq : t = insert (s.min' hsne) (t.erase (s.min' hsne)) := by
      rw [hmin_eq, Finset.insert_erase (Finset.min'_mem t htne)]
    rw [hseq, hteq]
    apply isInitSeg_insert_both hseg_erase
    intro y hy
    rw [Finset.mem_erase] at hy
    have hyne : y ≠ t.min' htne := by rw [hmin_eq] at hy; exact hy.1
    have hle : t.min' htne ≤ y := Finset.min'_le t y hy.2
    omega

/-- The increasing enumerations respect initial segments, in the
converse direction. -/
theorem isInitSeg_of_sort_prefix {s t : Finset ℕ}
    (h : (s.sort (· ≤ ·)) <+: (t.sort (· ≤ ·))) : IsInitSeg s t :=
  isInitSeg_of_sort_prefix_aux s.card s t rfl h

/-- Silent rounds are injective in their value: the label is the
singleton of the value. -/
theorem silentRound_injective : Function.Injective silentRound := by
  intro a b h
  have hΔ := congrArg GameRound.Δ h
  simp only [silentRound_Δ] at hΔ
  exact Finset.singleton_inj.mp hΔ

/-- Silent extensions compare exactly as initial segments do: the
converse of `extendSilent_prefix_of_isInitSeg`. Together they say
distinct decision sets give incomparable positions — the fact the
strategy-combination argument rests on. -/
theorem extendSilent_prefix_iff {p : GamePlay} {s t : Finset ℕ} :
    extendSilent p s <+: extendSilent p t ↔ IsInitSeg s t := by
  constructor
  · intro h
    have hAB : ((s.sort (· ≤ ·)).map silentRound) <+:
        ((t.sort (· ≤ ·)).map silentRound) := by
      obtain ⟨u, hu⟩ := h
      simp only [extendSilent, List.append_assoc] at hu
      exact ⟨u, List.append_cancel_left hu⟩
    have hsort : (s.sort (· ≤ ·)) <+: (t.sort (· ≤ ·)) :=
      isPrefix_map_of_injective silentRound_injective hAB
    exact isInitSeg_of_sort_prefix hsort
  · exact extendSilent_prefix_of_isInitSeg

/-! ### Declaration blocks

The thesis's decision sets `Yₙ` are defined by the Architect's
declaration (when he next moves, as a condition on the Builder's
value-set), not by a strategy: the Architect's move `Mₙ` carries the
declaration, and `Yₙ` is the set of value-sets at which it first
fires. A `DeclBlock` is that notion — the finite sets at which a
declaration first holds. `DecisionSet σ p` is the special case where
the declaration is "`σ` moves at the silent extension". The block
lemma and the Ramsey step below are the exact analogues of
`pairGameBlock` / `pairGame_dichotomy` with the strategy-dependence
factored out; the position induction consumes them at each
Architect-turn position. -/

/-- The decision sets of a declaration `P`: the finite value-sets at
which `P` first holds — `P` holds at `s`, and at no proper initial
segment of `s`. -/
def DeclBlock (P : Finset ℕ → Prop) : Set (Finset ℕ) :=
  { s | P s ∧ ∀ u, IsInitSeg u s → u ≠ s → ¬ P u }

/-- The decision sets of a declaration form a block: a proper initial
segment of a decision set would already be a position at which the
declaration fires, contradicting minimality. -/
theorem declBlock_isBlock (P : Finset ℕ → Prop) : Block (DeclBlock P) := by
  intro s hs t ht hseg
  by_contra hne
  exact ht.2 s hseg hne hs.1

/-- `DecisionSet` is the declaration block of "`σ` moves". -/
theorem decisionSet_eq_declBlock (σ : ArchitectStrategy) (p : GamePlay) :
    DecisionSet σ p = DeclBlock (fun s => (σ (extendSilent p s)).1 = true) :=
  rfl

/-- The dichotomy's Ramsey step for declaration blocks: thin
Nash–Williams (via open Ramsey) on a declaration block gives an
infinite set inside any prescribed infinite reservoir `K` on which any
prescribed colouring of decision sets is constant. -/
theorem declBlock_dichotomy {K : Set ℕ} (hK : K.Infinite) (hOR : OpenRamsey K)
    (P : Finset ℕ → Prop) (χ' : Finset ℕ → Fin 2) :
    ∃ H : Set ℕ, H ⊆ K ∧ H.Infinite ∧ ∃ c : Fin 2,
      ∀ s ∈ DeclBlock P, (s : Set ℕ) ⊆ H → χ' s = c :=
  nashWilliams_of_openRamsey (declBlock_isBlock P) hK hOR

/-! ### Suffix following and strategy combination

A local strategy (winning from one decision point onward) only has to
agree with the combined strategy from its decision point onward, so
the combination argument is stated with suffix-following
(`FollowsFrom`) rather than full `Follows`. The two combination
lemmas below are the two branches of the position induction's
assembly step, with the outcome of a completed play (`outcome`) and
the completed-play predicate (`Good`) as parameters — the interface
the pair-game-to-tree production function will instantiate
(`outcome q` = the colour of the pair the completed play `q` builds;
`Good q` = `q` is a completed `H`-big play with values in `H`). -/

/-- A play `q` follows `σ` from position `p` onward: every round at or
after `p`'s length is the move `σ` prescribes on the play so far.
The rounds before `p` are unconstrained — they are history `σ` did
not choose. -/
def GamePlay.FollowsFrom (σ : ArchitectStrategy) (p q : GamePlay) : Prop :=
  ∀ i (h : i < q.length), p.length ≤ i →
    ((q.get ⟨i, h⟩).movesArch, (q.get ⟨i, h⟩).d) = σ (q.take i)

/-- Following from an earlier position implies following from a later
one (fewer rounds constrained). -/
theorem GamePlay.followsFrom_mono {σ : ArchitectStrategy} {p p' q : GamePlay}
    (h : p'.length ≤ p.length) (hf : GamePlay.FollowsFrom σ p' q) :
    GamePlay.FollowsFrom σ p q := by
  intro i hi hpi
  exact hf i hi (le_trans h hpi)

/-- Transfer of suffix-following across strategies that agree from
`q₀` onward: if `σ` and `τ` agree on every position extending `q₀`,
and `q` follows `σ` from `p` (with `p` no later than `q₀`), then `q`
follows `τ` from `q₀` onward. -/
theorem GamePlay.followsFrom_transfer {σ τ : ArchitectStrategy}
    {p q q₀ : GamePlay} (hp₀ : p.length ≤ q₀.length)
    (h : GamePlay.FollowsFrom σ p q) (hq₀ : q₀ <+: q)
    (hagree : ∀ r, q₀ <+: r → σ r = τ r) :
    GamePlay.FollowsFrom τ q₀ q := by
  intro i hi hqi
  have hpre : q₀ <+: q.take i := isPrefix_take_of_le hq₀ hqi (Nat.le_of_lt hi)
  have hpi : p.length ≤ i := le_trans hp₀ hqi
  rw [← hagree _ hpre]
  exact h i hi hpi

/-- Strategy combination (Architect branch of the position induction):
if every decision point `s ∈ Y` above `p` has a strategy winning
from `extendSilent p s` onward, the local strategies combine into
one strategy winning from `p` onward. Decision points above distinct
`s` are incomparable (they form a block —
`extendSilent_prefix_iff`), so the combined strategy is
well-defined; a good play through `p` passes through exactly one
decision point (`hfactor`), and follows the local strategy from
there (`followsFrom_transfer`). -/
theorem combine_architect_winning
    {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    {p : GamePlay} {Y : Set (Finset ℕ)} (hY : Block Y)
    (hfactor : ∀ q, Good q → p <+: q →
      ∃ s ∈ Y, extendSilent p s <+: q)
    (hlocal : ∀ s ∈ Y, ∃ σ : ArchitectStrategy, ∀ q, Good q →
      extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
      outcome q = 1) :
    ∃ σ : ArchitectStrategy, ∀ q, Good q → p <+: q →
      GamePlay.FollowsFrom σ p q → outcome q = 1 := by
  classical
  -- Rephrase the local hypothesis so `choose` gives a plain (non-dependent)
  -- family of strategies, defined on all decision sets.
  have hlocal' : ∀ s : Finset ℕ, ∃ σ : ArchitectStrategy, s ∈ Y → ∀ q, Good q →
      extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
      outcome q = 1 := by
    intro s
    by_cases hs : s ∈ Y
    · obtain ⟨σ, hσ⟩ := hlocal s hs
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨fun _ => (false, 0), fun h => absurd h hs⟩
  choose σs hσs using hlocal'
  have huniq : ∀ {q : GamePlay} {s t : Finset ℕ}, s ∈ Y → t ∈ Y →
      extendSilent p s <+: q → extendSilent p t <+: q → s = t := by
    intro q s t hs ht hsq htq
    rcases isPrefix_total_gen hsq htq with h | h
    · exact hY s hs t ht (extendSilent_prefix_iff.mp h)
    · exact (hY t ht s hs (extendSilent_prefix_iff.mp h)).symm
  refine ⟨fun q => if h : ∃ s ∈ Y, extendSilent p s <+: q
      then σs (Classical.choose h) q else (false, 0), fun q hG hpq hfol => ?_⟩
  obtain ⟨s, hs, hsq⟩ := hfactor q hG hpq
  have hσq : ∀ r, extendSilent p s <+: r →
      (if h : ∃ s ∈ Y, extendSilent p s <+: r
        then σs (Classical.choose h) r else (false, 0)) = σs s r := by
    intro r hr
    have hpos : ∃ s ∈ Y, extendSilent p s <+: r := ⟨s, hs, hr⟩
    rw [dif_pos hpos]
    have hspec := Classical.choose_spec hpos
    have hch : Classical.choose hpos = s :=
      huniq hspec.1 hs hspec.2 hr
    rw [hch]
  have hfol_s : GamePlay.FollowsFrom (σs s) (extendSilent p s) q := by
    intro i hi hqi
    have hpre : extendSilent p s <+: q.take i :=
      isPrefix_take_of_le hsq hqi (Nat.le_of_lt hi)
    have hpi : p.length ≤ i := by
      have hplen : p.length ≤ (extendSilent p s).length := by
        simp only [extendSilent, List.length_append]
        exact Nat.le_add_right _ _
      exact le_trans hplen hqi
    have hσ : (fun q => if h : ∃ s ∈ Y, extendSilent p s <+: q
        then σs (Classical.choose h) q else (false, 0)) (q.take i)
        = σs s (q.take i) := hσq (q.take i) hpre
    exact (hfol i hi hpi).trans hσ
  exact hσs s hs q hG hsq hfol_s

/-- Strategy combination (Builder branch): if the Builder wins from
every decision point `s ∈ Y` above `p` (every good play through
`extendSilent p s` has colour `0`), the Builder wins from `p` — a
good play through `p` passes through some decision point
(`hfactor`). No strategy is combined here; the argument is the
factorization alone. -/
theorem combine_builder_winning
    {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    {p : GamePlay} {Y : Set (Finset ℕ)}
    (hfactor : ∀ q, Good q → p <+: q →
      ∃ s ∈ Y, extendSilent p s <+: q)
    (hlocal : ∀ s ∈ Y, ∀ q, Good q →
      extendSilent p s <+: q → outcome q = 0) :
    ∀ q, Good q → p <+: q → outcome q = 0 := by
  intro q hG hpq
  obtain ⟨s, hs, hsq⟩ := hfactor q hG hpq
  exact hlocal s hs q hG hsq

end PositionInduction

section UniformWinner

/-- The set of values written in a play: the union of the `Δ` labels of
its rounds. A decision set `s` is exactly the values of the silent
extension `extendSilent p s` beyond `p`, so a play's values determine
which decision points it passes through. -/
def GamePlay.vals (q : GamePlay) : Finset ℕ :=
  q.foldr (fun r acc => r.Δ ∪ acc) ∅

/-- The empty play writes no values. -/
theorem GamePlay.vals_nil : GamePlay.vals ([] : GamePlay) = ∅ :=
  rfl

/-- The values of a cons are the head round's label plus the tail's values. -/
theorem GamePlay.vals_cons (r : GameRound) (q : GamePlay) :
    GamePlay.vals (r :: q) = r.Δ ∪ GamePlay.vals q :=
  rfl

/-- Values distribute over append. -/
theorem GamePlay.vals_append (p q : GamePlay) :
    GamePlay.vals (p ++ q) = GamePlay.vals p ∪ GamePlay.vals q := by
  induction p with
  | nil =>
    show GamePlay.vals q = ∅ ∪ GamePlay.vals q
    rw [Finset.empty_union]
  | cons r p ih =>
    simp only [List.cons_append, GamePlay.vals_cons, ih, Finset.union_assoc]

/-- Membership in the values is membership in some round's label. -/
theorem GamePlay.mem_vals {q : GamePlay} {x : ℕ} :
    x ∈ GamePlay.vals q ↔ ∃ r ∈ q, x ∈ r.Δ := by
  induction q with
  | nil =>
    show x ∈ (∅ : Finset ℕ) ↔ ∃ r ∈ ([] : GamePlay), x ∈ r.Δ
    simp
  | cons r q ih =>
    rw [GamePlay.vals_cons, Finset.mem_union, ih]
    constructor
    · rintro (hx | ⟨r', hr', hx⟩)
      · exact ⟨r, List.mem_cons.mpr (Or.inl rfl), hx⟩
      · exact ⟨r', List.mem_cons.mpr (Or.inr hr'), hx⟩
    · rintro ⟨r', hr', hx⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact Or.inl hx
      · exact Or.inr ⟨r', hr', hx⟩

/-- Values grow along prefixes. -/
theorem GamePlay.vals_mono_of_prefix {p q : GamePlay} (h : p <+: q) :
    GamePlay.vals p ⊆ GamePlay.vals q := by
  obtain ⟨u, hu⟩ := h
  rw [← hu, GamePlay.vals_append]
  exact Finset.subset_union_left

/-- The decision set `s` is among the values of its silent extension:
every `k ∈ s` is the label of the silent round `silentRound k`. -/
theorem GamePlay.vals_extendSilent {p : GamePlay} {s : Finset ℕ} :
    s ⊆ GamePlay.vals (extendSilent p s) := by
  intro k hk
  have hkmem : silentRound k ∈ (s.sort (· ≤ ·)).map silentRound :=
    List.mem_map.mpr ⟨k, (Finset.mem_sort (· ≤ ·)).mpr hk, rfl⟩
  have hΔ : k ∈ (silentRound k).Δ := by
    rw [silentRound_Δ]
    exact Finset.mem_singleton_self k
  have hmem : k ∈ GamePlay.vals ((s.sort (· ≤ ·)).map silentRound) :=
    GamePlay.mem_vals.mpr ⟨silentRound k, hkmem, hΔ⟩
  have happ : GamePlay.vals (extendSilent p s) =
      GamePlay.vals p ∪ GamePlay.vals ((s.sort (· ≤ ·)).map silentRound) :=
    GamePlay.vals_append p _
  rw [happ]
  exact Finset.mem_union.mpr (Or.inr hmem)

/-- Uniform winner from locally determined decision points (the
colouring + Ramsey + combination part of the per-move assembly): if
every decision point `s ∈ Y` above `p` is determined for the `Good`
plays whose values lie in `H` — the Architect wins from
`extendSilent p s` onward, or the Builder wins from there — then,
colouring each decision set by its winner and applying thin
Nash–Williams inside `H`, one infinite `H' ⊆ H` and one uniform winner
emerge: either the Architect wins from `p` onward for the `Good` plays
with values in `H'`, or the Builder wins from `p` for those plays. The
factorization hypothesis (`hfactor`) is the "every good play passes
through a decision point" input; the reservoir merging (diagonal) that
produces a common `H` from per-point reservoirs is a separate step. -/
theorem uniform_winner_of_local_winners
    {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    {p : GamePlay} {Y : Set (Finset ℕ)} (hY : Block Y)
    {H : Set ℕ} (hH : H.Infinite) (hOR : OpenRamsey H)
    (hfactor : ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ H → p <+: q →
      ∃ s ∈ Y, extendSilent p s <+: q)
    (hlocal : ∀ s ∈ Y,
      (∃ σ : ArchitectStrategy, ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ H →
        extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
        outcome q = 1) ∨
      (∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ H →
        extendSilent p s <+: q → outcome q = 0)) :
    ∃ H' : Set ℕ, H' ⊆ H ∧ H'.Infinite ∧
      ((∃ σ : ArchitectStrategy, ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ H' →
          p <+: q → GamePlay.FollowsFrom σ p q → outcome q = 1) ∨
       (∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ H' → p <+: q → outcome q = 0)) := by
  classical
  -- Colour each decision set by its winner: `1` if the Architect wins there.
  let χ' : Finset ℕ → Fin 2 := fun s =>
    if (∃ σ : ArchitectStrategy, ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ H →
        extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
        outcome q = 1) then 1 else 0
  have hχ'def : ∀ s : Finset ℕ, χ' s =
      (if (∃ σ : ArchitectStrategy, ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ H →
        extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
        outcome q = 1) then (1 : Fin 2) else 0) :=
    fun s => rfl
  -- The colour is `1` exactly when the Architect wins at the decision set.
  have hχ1 : ∀ s : Finset ℕ,
      (∃ σ : ArchitectStrategy, ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ H →
        extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
        outcome q = 1) → χ' s = 1 := by
    intro s hA
    rw [hχ'def s, if_pos hA]
  have hχ0 : ∀ s : Finset ℕ,
      ¬(∃ σ : ArchitectStrategy, ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ H →
        extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
        outcome q = 1) → χ' s = 0 := by
    intro s hA
    rw [hχ'def s, if_neg hA]
  -- Thin Nash–Williams inside `H` gives a uniform winner on an infinite `H' ⊆ H`.
  obtain ⟨H', hH'H, hH'inf, c, hc⟩ :=
    nashWilliams_of_openRamsey hY hH hOR (χ := χ')
  refine ⟨H', hH'H, hH'inf, ?_⟩
  -- A good play with values in `H'` passes through a decision point inside `H'`.
  have hfactor' : ∀ q, (Good q ∧ (GamePlay.vals q : Set ℕ) ⊆ H') → p <+: q →
      ∃ s ∈ {s ∈ Y | (s : Set ℕ) ⊆ H'}, extendSilent p s <+: q := by
    intro q hG hpq
    obtain ⟨s, hs, hsq⟩ := hfactor q hG.1 (Set.Subset.trans hG.2 hH'H) hpq
    have hsH' : (s : Set ℕ) ⊆ H' := by
      have hsub : (s : Set ℕ) ⊆ (GamePlay.vals (extendSilent p s) : Set ℕ) :=
        Finset.coe_subset.mpr GamePlay.vals_extendSilent
      have hsub2 : (GamePlay.vals (extendSilent p s) : Set ℕ) ⊆ (GamePlay.vals q : Set ℕ) :=
        Finset.coe_subset.mpr (GamePlay.vals_mono_of_prefix hsq)
      exact Set.Subset.trans (Set.Subset.trans hsub hsub2) hG.2
    exact ⟨s, ⟨hs, hsH'⟩, hsq⟩
  have hY' : Block {s ∈ Y | (s : Set ℕ) ⊆ H'} :=
    hY.mono (fun s hs => hs.1)
  by_cases hc1 : c = 1
  · -- Uniform Architect winner: every decision point inside `H'` has the
    -- Architect disjunct (its colour is `1`), so the local strategies combine.
    left
    have hlocal' : ∀ s ∈ {s ∈ Y | (s : Set ℕ) ⊆ H'},
        ∃ σ : ArchitectStrategy, ∀ q, (Good q ∧ (GamePlay.vals q : Set ℕ) ⊆ H') →
          extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
          outcome q = 1 := by
      intro s hs
      have hχ : χ' s = 1 := by rw [hc s hs.1 hs.2, hc1]
      have hA : ∃ σ : ArchitectStrategy, ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ H →
          extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
          outcome q = 1 := by
        by_contra hcon
        have hχ0s := hχ0 s hcon
        rw [hχ0s] at hχ
        exact absurd hχ (by decide)
      obtain ⟨σ, hσ⟩ := hA
      exact ⟨σ, fun q hG hsq hfol =>
        hσ q hG.1 (Set.Subset.trans hG.2 hH'H) hsq hfol⟩
    obtain ⟨σ, hσ⟩ :=
      combine_architect_winning (Good := fun q => Good q ∧ (GamePlay.vals q : Set ℕ) ⊆ H')
        hY' hfactor' hlocal'
    exact ⟨σ, fun q hG hqH' hpq hfol => hσ q ⟨hG, hqH'⟩ hpq hfol⟩
  · -- Uniform Builder winner: the Architect disjunct at any decision point
    -- inside `H'` would force its colour (hence `c`) to be `1`.
    right
    have hlocal' : ∀ s ∈ {s ∈ Y | (s : Set ℕ) ⊆ H'},
        ∀ q, (Good q ∧ (GamePlay.vals q : Set ℕ) ⊆ H') →
          extendSilent p s <+: q → outcome q = 0 := by
      intro s hs q hG hsq
      rcases hlocal s hs.1 with hA | hB
      · have hχ : χ' s = 1 := hχ1 s hA
        have hc1' : c = 1 := by rw [← hc s hs.1 hs.2, hχ]
        exact absurd hc1' hc1
      · exact hB q hG.1 (Set.Subset.trans hG.2 hH'H) hsq
    intro q hG hqH' hpq
    exact combine_builder_winning (Good := fun q => Good q ∧ (GamePlay.vals q : Set ℕ) ⊆ H')
      hfactor' hlocal' q ⟨hG, hqH'⟩ hpq

end UniformWinner

section DiagonalAlignment

/-- Diagonal alignment lemma (abstract form).

Given an infinite reservoir `K`, a family `Y` of decision sets, and a
determination predicate `Det` that is monotone in the reservoir and
shrinkable (every decision set can be determined on some infinite
sub-reservoir of any infinite reservoir), there is one infinite diagonal
`D ⊆ K` such that every nonempty decision set `u ⊆ D` is determined on
the tail of `D` beyond `max u`.

The construction builds the reservoirs `R_m` and the diagonal elements
`h_m` simultaneously: at stage `m`, shrink `R_m` by all decision sets
whose max is `h_m` (finitely many), then pick `h_{m+1}` from the shrunk
reservoir. A decision set `u ⊆ D` has `max u = h_m` for some `m`, so it
is determined on `R_{m+1}`, and the tail of `D` beyond `max u` is
`{h_k : k > m} ⊆ R_{m+1}`. The restriction to `u ⊆ D` is essential: a
decision set whose max is not a diagonal element need never be handled,
and the thesis sketch's plain enumeration diagonal does not align the
tail with the decision point's reservoir. -/
theorem diagonal_alignment
    {K : Set ℕ} (hK : K.Infinite)
    {Y : Set (Finset ℕ)}
    {Det : Finset ℕ → Set ℕ → Prop}
    (hmono : ∀ u R R', Det u R → R' ⊆ R → R'.Infinite → Det u R')
    (hshrink : ∀ u ∈ Y, ∀ R : Set ℕ, R ⊆ K → R.Infinite →
      ∃ R' : Set ℕ, R' ⊆ R ∧ R'.Infinite ∧ Det u R') :
    ∃ D : Set ℕ, D ⊆ K ∧ D.Infinite ∧
      ∀ u ∈ Y, u.Nonempty → (u : Set ℕ) ⊆ D → Det u (D ∩ Set.Ioi (u.sup id)) := by
  classical
  -- (1) A shrink choice function, from the shrink hypothesis.
  have hshrink' : ∀ (u : Finset ℕ) (R : Set ℕ),
      ∃ R' : Set ℕ, u ∈ Y → R ⊆ K → R.Infinite →
        R' ⊆ R ∧ R'.Infinite ∧ Det u R' := by
    intro u R
    by_cases h : u ∈ Y ∧ R ⊆ K ∧ R.Infinite
    · obtain ⟨R', hsub, hinf, hdet⟩ := hshrink u h.1 R h.2.1 h.2.2
      exact ⟨R', fun _ _ _ => ⟨hsub, hinf, hdet⟩⟩
    · exact ⟨R, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose sh hsh using hshrink'
  -- (2) Shrinking successively over a finite list of decision sets.
  have fold_shrink : ∀ (l : List (Finset ℕ)) (R : Set ℕ),
      (∀ u ∈ l, u ∈ Y) → R ⊆ K → R.Infinite →
      ∃ R' : Set ℕ, R' ⊆ R ∧ R'.Infinite ∧ ∀ u ∈ l, Det u R' := by
    intro l
    induction l with
    | nil =>
      intro R _ _ hinf
      exact ⟨R, Set.Subset.rfl, hinf, fun u hu => by simp at hu⟩
    | cons u l ih =>
      intro R hY hRK hinf
      obtain ⟨hsub, hinf', hdet⟩ :=
        hsh u R (hY u List.mem_cons_self) hRK hinf
      obtain ⟨R', hsub', hinf'', hdet'⟩ := ih (sh u R)
        (fun v hv => hY v (List.mem_cons_of_mem u hv))
        (Set.Subset.trans hsub hRK) hinf'
      refine ⟨R', Set.Subset.trans hsub' hsub, hinf'', fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hmono _ _ _ hdet hsub' hinf''
      · exact hdet' v hv'
  -- (3) The finite set of decision sets with a given max.
  let Uv : ℕ → Finset (Finset ℕ) := fun v =>
    (Finset.powerset (Finset.Icc 0 v)).filter (fun u => u ∈ Y ∧ u.sup id = v)
  have mem_Uv : ∀ v u, u ∈ Uv v ↔ u ∈ Y ∧ u.sup id = v := by
    intro v u
    constructor
    · intro h
      have h2 : u ∈ (Finset.powerset (Finset.Icc 0 v)).filter
          (fun u => u ∈ Y ∧ u.sup id = v) := h
      rw [Finset.mem_filter, Finset.mem_powerset] at h2
      exact h2.2
    · intro h
      show u ∈ (Finset.powerset (Finset.Icc 0 v)).filter
        (fun u => u ∈ Y ∧ u.sup id = v)
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, h.1, h.2⟩
      intro x hx
      rw [Finset.mem_Icc]
      refine ⟨Nat.zero_le x, ?_⟩
      rw [← h.2]
      exact Finset.le_sup (f := id) hx
  -- (4) One stage step: shrink by all decision sets with the given max.
  have hstep : ∀ (R : Set ℕ) (v : ℕ),
      ∃ R' : Set ℕ, R ⊆ K → R.Infinite →
        R' ⊆ R ∧ R'.Infinite ∧ ∀ u ∈ Uv v, Det u R' := by
    intro R v
    by_cases h : R ⊆ K ∧ R.Infinite
    · obtain ⟨R', hsub, hinf, hdet⟩ := fold_shrink (Uv v).toList R
        (fun u hu => ((mem_Uv v u).mp (Finset.mem_toList.mp hu)).1) h.1 h.2
      exact ⟨R', fun _ _ => ⟨hsub, hinf,
        fun u hu => hdet u (Finset.mem_toList.mpr hu)⟩⟩
    · exact ⟨R, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose step hstep using hstep
  -- (5) The next diagonal element: an element of the reservoir above a bound.
  let nextH : Set ℕ → ℕ → ℕ := fun R b =>
    if h : R.Infinite then (h.exists_gt b).choose else b + 1
  have nextH_spec : ∀ (R : Set ℕ) (b : ℕ), R.Infinite →
      nextH R b ∈ R ∧ b < nextH R b := by
    intro R b hR
    have h1 : nextH R b = (hR.exists_gt b).choose := by
      show (if h : R.Infinite then (h.exists_gt b).choose else b + 1) = _
      rw [dif_pos hR]
    rw [h1]
    exact (hR.exists_gt b).choose_spec
  -- (6) The stage transition and the state sequence (by primitive recursion).
  let next : Set ℕ × ℕ → Set ℕ × ℕ := fun s =>
    let R' := step s.1 s.2
    (R', nextH R' s.2)
  let st : ℕ → Set ℕ × ℕ := fun m =>
    Nat.rec (motive := fun _ => Set ℕ × ℕ) (K, nextH K 0) (fun _ s => next s) m
  have st_zero : st 0 = (K, nextH K 0) := rfl
  have st_succ : ∀ m, st (m + 1) = next (st m) := fun m => rfl
  have st_fst_succ : ∀ m, (st (m + 1)).1 = step (st m).1 (st m).2 := fun m => by
    rw [st_succ]
  have st_snd_succ : ∀ m, (st (m + 1)).2 =
      nextH (step (st m).1 (st m).2) (st m).2 := fun m => by
    rw [st_succ]
  have st_snd_eq : ∀ m, (st (m + 1)).2 = nextH (st (m + 1)).1 (st m).2 := by
    intro m
    rw [st_fst_succ, st_snd_succ]
  -- (7) Basic properties of the state sequence, by induction.
  have key : ∀ m, (st m).1.Infinite ∧ (st m).1 ⊆ K ∧ (st m).2 ∈ (st m).1 := by
    intro m
    induction m with
    | zero =>
      refine ⟨hK, Set.Subset.rfl, ?_⟩
      rw [st_zero]
      exact (nextH_spec K 0 hK).1
    | succ m ih =>
      obtain ⟨hinf, hsub, _⟩ := ih
      have h1 := hstep (st m).1 (st m).2 hsub hinf
      have hinf' : (st (m + 1)).1.Infinite := by
        rw [st_fst_succ]
        exact h1.2.1
      refine ⟨hinf', Set.Subset.trans h1.1 hsub, ?_⟩
      rw [st_snd_eq]
      exact (nextH_spec (st (m + 1)).1 (st m).2 hinf').1
  have hh_gt : ∀ m, (st m).2 < (st (m + 1)).2 := by
    intro m
    rw [st_snd_eq]
    exact (nextH_spec (st (m + 1)).1 (st m).2 (key (m + 1)).1).2
  have hR_step : ∀ m, (st (m + 1)).1 ⊆ (st m).1 := by
    intro m
    rw [st_fst_succ]
    exact (hstep (st m).1 (st m).2 (key m).2.1 (key m).1).1
  have hR_mono : ∀ n m, m ≤ n → (st n).1 ⊆ (st m).1 := by
    intro n
    induction n with
    | zero =>
      intro m hmn
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm
      exact Set.Subset.rfl
    | succ n ih =>
      intro m hmn
      rcases (by omega : m ≤ n ∨ m = n + 1) with h | h
      · exact Set.Subset.trans (hR_step n) (ih m h)
      · subst h
        exact Set.Subset.rfl
  have hdet : ∀ m, ∀ u ∈ Uv (st m).2, Det u (st (m + 1)).1 := by
    intro m u hu
    rw [st_fst_succ]
    exact (hstep (st m).1 (st m).2 (key m).2.1 (key m).1).2.2 u hu
  -- (8) The diagonal is the range of the diagonal elements.
  let h : ℕ → ℕ := fun m => (st m).2
  have hstrict : StrictMono h := strictMono_nat_of_lt_succ hh_gt
  refine ⟨Set.range h, ?_, Set.infinite_range_of_injective hstrict.injective, ?_⟩
  · intro x hx
    obtain ⟨m, rfl⟩ := hx
    exact (key m).2.1 (key m).2.2
  · intro u huY hne huD
    -- The max of `u` is attained, hence lies in `D`.
    obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup u hne id
    have hmaxD : u.sup id ∈ Set.range h := by
      have hua : u.sup id = a := by simpa using hsup
      rw [hua]
      exact huD ha
    obtain ⟨m, hm⟩ := hmaxD
    have huUv : u ∈ Uv (st m).2 := by
      rw [mem_Uv]
      refine ⟨huY, ?_⟩
      have hmeq : (st m).2 = u.sup id := hm
      exact hmeq.symm
    have hdet_u : Det u (st (m + 1)).1 := hdet m u huUv
    -- The tail of `D` beyond `max u` is the image of `Ioi m` under `h`.
    have htail : Set.range h ∩ Set.Ioi (u.sup id) = h '' Set.Ioi m := by
      ext x
      constructor
      · rintro ⟨⟨k, rfl⟩, hx⟩
        refine ⟨k, ?_, rfl⟩
        have hlt : h m < h k := by
          rw [hm]
          exact hx
        exact hstrict.lt_iff_lt.mp hlt
      · rintro ⟨k, hk, rfl⟩
        refine ⟨⟨k, rfl⟩, ?_⟩
        have hlt : h m < h k := hstrict.lt_iff_lt.mpr hk
        rw [← hm]
        exact hlt
    have hIoi : (Set.Ioi m).Infinite := by
      apply Set.infinite_of_injective_forall_mem (f := fun k => k + (m + 1))
      · intro a b hab
        have hh : a + (m + 1) = b + (m + 1) := hab
        omega
      · intro k
        show m < k + (m + 1)
        omega
    have htail_inf : (h '' Set.Ioi m).Infinite :=
      Set.Infinite.image (Set.injOn_of_injective hstrict.injective) hIoi
    have htail_sub : h '' Set.Ioi m ⊆ (st (m + 1)).1 := by
      rintro x ⟨k, hk, rfl⟩
      have hk' : m < k := hk
      have h1 : (st k).2 ∈ (st k).1 := (key k).2.2
      have h2 : (st k).1 ⊆ (st (m + 1)).1 := hR_mono k (m + 1) (by omega)
      exact h2 h1
    rw [htail]
    exact hmono u (st (m + 1)).1 (h '' Set.Ioi m) hdet_u htail_sub htail_inf

end DiagonalAlignment

section PositionDetermination

/-- Determination of a position `p` on a reservoir `R`, relative to
`outcome` / `Good`: either the Architect has a strategy winning from
`p` onward for the good plays whose values beyond `p` lie in `R`, or
every such good play has colour `0`. The reservoir constrains only
the values *beyond* `p` (the values already written in `p` are
allowed whatever they are): this is the form the diagonal tail
produces — after a decision point `s`, the future values lie in the
tail of the diagonal beyond `max s`, while the values of `s` itself
are already fixed. -/
def DeterminedAt {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    (p : GamePlay) (R : Set ℕ) : Prop :=
  (∃ σ : ArchitectStrategy, ∀ q, Good q → p <+: q →
    (GamePlay.vals q : Set ℕ) ⊆ (GamePlay.vals p : Set ℕ) ∪ R →
    GamePlay.FollowsFrom σ p q → outcome q = 1) ∨
  (∀ q, Good q → p <+: q →
    (GamePlay.vals q : Set ℕ) ⊆ (GamePlay.vals p : Set ℕ) ∪ R → outcome q = 0)

/-- Determination is monotone in the reservoir: allowing fewer future
values means fewer plays to win on. -/
theorem determinedAt_mono {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    {p : GamePlay} {R R' : Set ℕ}
    (h : DeterminedAt (outcome := outcome) (Good := Good) p R) (hsub : R' ⊆ R) :
    DeterminedAt (outcome := outcome) (Good := Good) p R' := by
  rcases h with ⟨σ, hσ⟩ | hB
  · left
    exact ⟨σ, fun q hG hpq hvals hfol =>
      hσ q hG hpq
        (Set.Subset.trans hvals
          (Set.union_subset_union (Set.Subset.refl _) hsub)) hfol⟩
  · right
    exact fun q hG hpq hvals =>
      hB q hG hpq
        (Set.Subset.trans hvals
          (Set.union_subset_union (Set.Subset.refl _) hsub))

/-- In an `H`-big play, the values written after a position all lie in
the tail beyond the maximum of a nonempty decision set: every value
of `q` outside the values of the silent extension `extendSilent p s`
exceeds `max s` (it exceeds every value written earlier, and `max s`
is itself written in the extension), and lies in `D` when the play's
values beyond the position do. This is what makes the diagonal tail
usable for the per-move assembly; the hypothesis is stated for the
reservoir form (values beyond the position in `D`), which is what the
reservoir-form assembly consumes. -/
theorem vals_subset_prefix_union_tail {p : GamePlay} {s : Finset ℕ}
    (hs : s.Nonempty) {q : GamePlay} (hq : q.IsHBig)
    (hpq : extendSilent p s <+: q)
    {D : Set ℕ}
    (hqD : (GamePlay.vals q : Set ℕ) ⊆
      (GamePlay.vals (extendSilent p s) : Set ℕ) ∪ D) :
    (GamePlay.vals q : Set ℕ) ⊆
      (GamePlay.vals (extendSilent p s) : Set ℕ) ∪ (D ∩ Set.Ioi (s.sup id)) := by
  intro x hx
  by_cases hxpre : x ∈ GamePlay.vals (extendSilent p s)
  · exact Or.inl (Finset.mem_coe.mpr hxpre)
  · right
    have hxD : x ∈ D := by
      rcases hqD hx with h | h
      · exact absurd (Finset.mem_coe.mp h) hxpre
      · exact h
    refine ⟨hxD, Set.mem_Ioi.mpr ?_⟩
    -- `x` is written in the suffix of `q` past the extension.
    obtain ⟨r, hr, hxr⟩ := GamePlay.mem_vals.mp (Finset.mem_coe.mp hx)
    obtain ⟨rest, hqr⟩ := hpq
    have hr' : r ∈ extendSilent p s ++ rest := by
      rw [hqr]
      exact hr
    have hr_rest : r ∈ rest := by
      rcases List.mem_append.mp hr' with h | h
      · exact absurd (GamePlay.mem_vals.mpr ⟨r, h, hxr⟩) hxpre
      · exact h
    -- The max of `s` is written in the extension, hence in an earlier round.
    obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup s hs id
    have hua : s.sup id = a := by simpa using hsup
    have haVals : a ∈ GamePlay.vals (extendSilent p s) :=
      GamePlay.vals_extendSilent ha
    obtain ⟨r', hr', har'⟩ := GamePlay.mem_vals.mp haVals
    -- Cross condition from `IsHBig`: suffix values exceed prefix values.
    have hq' : IsHBig (q.map fun r => r.Δ) := hq
    have hmap : (q.map fun r => r.Δ) =
        ((extendSilent p s).map fun r => r.Δ) ++ (rest.map fun r => r.Δ) := by
      rw [← hqr, List.map_append]
    rw [hmap] at hq'
    have hcross := (isHBig_append.mp hq').2.2
    have hlt : a < x := hcross r'.Δ (List.mem_map.mpr ⟨r', hr', rfl⟩) r.Δ
      (List.mem_map.mpr ⟨r, hr_rest, rfl⟩) a har' x hxr
    rw [hua]
    exact hlt

/-- Per-position determination from locally shrinkable determination
(the colouring + Ramsey + combination part of the position
induction's per-move assembly, with the diagonal step folded in):
if every decision point `s ∈ Y` above `p` is determined on some
infinite sub-reservoir of any infinite reservoir (the induction
hypothesis input, to be supplied by the position induction), then
`p` itself is determined on one infinite `H' ⊆ K`: align the
per-point reservoirs on one diagonal `D` (`diagonal_alignment`),
then apply thin Nash–Williams inside `D`
(`uniform_winner_of_local_winners`). The hypothesis `hGoodHBig` is
what makes the diagonal tail usable: in an `H`-big play, the values
written after a decision point exceed `max s`, so they lie in the
tail of `D` beyond `max s` (`vals_subset_prefix_union_tail`). The
reservoir form of `OpenRamsey` needed here is the universal one
(`∀ R, R.Infinite → OpenRamsey R`, i.e. Galvin–Prikry inside any
infinite reservoir): the diagonal `D` is constructed inside the
proof, so its `OpenRamsey D` cannot be supplied in advance.
Decision sets are required nonempty: the diagonal lemma only
determines nonempty `u ⊆ D`, and an empty decision set would be the
position `p` itself (the Architect already moves at `p`), which the
induction handles separately. -/
theorem determined_of_locally_determined
    {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    {p : GamePlay} {Y : Set (Finset ℕ)} (hY : Block Y)
    (hYne : ∀ s ∈ Y, s.Nonempty)
    {K : Set ℕ} (hK : K.Infinite)
    (hOR : ∀ R : Set ℕ, R.Infinite → OpenRamsey R)
    (hGoodHBig : ∀ q, Good q → q.IsHBig)
    (hfactor : ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ K → p <+: q →
      ∃ s ∈ Y, extendSilent p s <+: q)
    (hshrink : ∀ s ∈ Y, ∀ R : Set ℕ, R ⊆ K → R.Infinite →
      ∃ R' : Set ℕ, R' ⊆ R ∧ R'.Infinite ∧
        DeterminedAt (outcome := outcome) (Good := Good)
          (extendSilent p s) R') :
    ∃ H' : Set ℕ, H' ⊆ K ∧ H'.Infinite ∧
      ((∃ σ : ArchitectStrategy, ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ H' →
          p <+: q → GamePlay.FollowsFrom σ p q → outcome q = 1) ∨
       (∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ H' → p <+: q → outcome q = 0)) := by
  classical
  -- (1) Align the per-point reservoirs on one diagonal `D ⊆ K`.
  obtain ⟨D, hDK, hDinf, hdet⟩ :=
    diagonal_alignment (Y := Y)
      (Det := fun s R => DeterminedAt (outcome := outcome) (Good := Good)
        (extendSilent p s) R)
      hK
      (fun u R R' h hsub _ => determinedAt_mono h hsub)
      hshrink
  -- (2) The local determination on `D`, for every decision set.
  have hlocal : ∀ s ∈ Y,
      (∃ σ : ArchitectStrategy, ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ D →
        extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
        outcome q = 1) ∨
      (∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ D →
        extendSilent p s <+: q → outcome q = 0) := by
    intro s hs
    by_cases hsD : (s : Set ℕ) ⊆ D
    · -- `s ⊆ D`: the diagonal determines `s` on its tail; an `H`-big
      -- play with values in `D` has its post-`s` values in that tail.
      obtain hA | hB := hdet s hs (hYne s hs) hsD
      · left
        obtain ⟨σ, hσ⟩ := hA
        exact ⟨σ, fun q hG hqD hsq hfol =>
          hσ q hG hsq
            (vals_subset_prefix_union_tail (hYne s hs) (hGoodHBig q hG) hsq
              (fun x hx => Or.inr (hqD hx)))
            hfol⟩
      · right
        exact fun q hG hqD hsq =>
          hB q hG hsq
            (vals_subset_prefix_union_tail (hYne s hs) (hGoodHBig q hG) hsq
              (fun x hx => Or.inr (hqD hx)))
    · -- `s ⊄ D`: no play with values in `D` passes through
      -- `extendSilent p s` (it already writes all of `s`), so the
      -- Architect disjunct holds vacuously.
      left
      refine ⟨fun _ => (false, 0), fun q hG hqD hsq _ => ?_⟩
      exfalso
      have hsub : (s : Set ℕ) ⊆ D := by
        intro x hx
        exact hqD (Finset.mem_coe.mpr
          (GamePlay.vals_mono_of_prefix hsq (GamePlay.vals_extendSilent hx)))
      exact hsD hsub
  -- (3) Thin Nash–Williams inside `D` gives one uniform winner at `p`.
  obtain ⟨H', hH'D, hH'inf, hw⟩ :=
    uniform_winner_of_local_winners (outcome := outcome) (Good := Good) (p := p) (Y := Y)
      hY hDinf (hOR D hDinf)
      (fun q hG hqD hpq => hfactor q hG (Set.Subset.trans hqD hDK) hpq)
      hlocal
  exact ⟨H', Set.Subset.trans hH'D hDK, hH'inf, hw⟩

end PositionDetermination

section ReservoirDetermination

/-- In an `H`-big play, the values written in the silent extension of a
position exceed every value written in the position itself: a silent
value `x ∈ s` is the label of the silent round `silentRound x`, which
sits in the suffix of the play after `p`, so the `H`-big cross
condition puts it above every earlier label. This is what makes a
decision set's values disjoint from the position's values — the
reservoir-form arguments below need it to show that a decision set
factoring a play with values in `vals p ∪ H'` lies inside `H'`. -/
theorem mem_silent_gt_prefix {p : GamePlay} {s : Finset ℕ} {q : GamePlay}
    (hq : q.IsHBig) (hpq : extendSilent p s <+: q)
    {x : ℕ} (hx : x ∈ s) : ∀ a ∈ GamePlay.vals p, a < x := by
  intro a ha
  obtain ⟨r', hr', har'⟩ := GamePlay.mem_vals.mp ha
  obtain ⟨rest, hqr⟩ := hpq
  -- The silent round for `x` lies in the suffix of `q` after `p`.
  have hmem : silentRound x ∈ (s.sort (· ≤ ·)).map silentRound ++ rest := by
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨x, (Finset.mem_sort (· ≤ ·)).mpr hx, rfl⟩
  have hq' : IsHBig (q.map fun r => r.Δ) := hq
  have hmap : (q.map fun r => r.Δ) =
      (p.map fun r => r.Δ) ++
        (((s.sort (· ≤ ·)).map silentRound ++ rest).map fun r => r.Δ) := by
    rw [← hqr, show extendSilent p s =
      p ++ (s.sort (· ≤ ·)).map silentRound from rfl, List.append_assoc,
      List.map_append]
  rw [hmap] at hq'
  have hcross := (isHBig_append.mp hq').2.2
  have hxΔ : x ∈ (silentRound x).Δ := by
    rw [silentRound_Δ]
    exact Finset.mem_singleton_self x
  exact hcross r'.Δ (List.mem_map.mpr ⟨r', hr', rfl⟩) (silentRound x).Δ
    (List.mem_map.mpr ⟨silentRound x, hmem, rfl⟩) a har' x hxΔ

/-- Uniform winner, reservoir form: the same colouring + Ramsey +
combination argument as `uniform_winner_of_local_winners`, but for
plays whose values beyond the position lie in the reservoir (the
position's own values are allowed whatever they are). This is the
form the position induction consumes: `determined_of_locally_determined`
only yields the strong form (all values in `H'`), which is vacuous
when the position's own values are not in `H'`; the reservoir form
(`DeterminedAt`) is what `hshrink` needs. The local winners are only
required on decision sets inside the reservoir (`s ⊆ H`): a play with
values beyond `p` in `H'` factors through a decision set inside `H'`
(`hfactor'` below, using `mem_silent_gt_prefix` — a decision set's
values exceed the position's values, so they cannot hide in `vals p`). -/
theorem uniform_winner_of_local_winners_res
    {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    {p : GamePlay} {Y : Set (Finset ℕ)} (hY : Block Y)
    {H : Set ℕ} (hH : H.Infinite) (hOR : OpenRamsey H)
    (hGoodHBig : ∀ q, Good q → q.IsHBig)
    (hfactor : ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆
        (GamePlay.vals p : Set ℕ) ∪ H → p <+: q →
      ∃ s ∈ Y, extendSilent p s <+: q)
    (hlocal : ∀ s ∈ Y, (s : Set ℕ) ⊆ H →
      (∃ σ : ArchitectStrategy, ∀ q, Good q →
        (GamePlay.vals q : Set ℕ) ⊆
          (GamePlay.vals (extendSilent p s) : Set ℕ) ∪ H →
        extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
        outcome q = 1) ∨
      (∀ q, Good q →
        (GamePlay.vals q : Set ℕ) ⊆
          (GamePlay.vals (extendSilent p s) : Set ℕ) ∪ H →
        extendSilent p s <+: q → outcome q = 0)) :
    ∃ H' : Set ℕ, H' ⊆ H ∧ H'.Infinite ∧
      DeterminedAt (outcome := outcome) (Good := Good) p H' := by
  classical
  -- Colour each decision set by its winner: `1` if the Architect wins there.
  let χ' : Finset ℕ → Fin 2 := fun s =>
    if (∃ σ : ArchitectStrategy, ∀ q, Good q →
        (GamePlay.vals q : Set ℕ) ⊆
          (GamePlay.vals (extendSilent p s) : Set ℕ) ∪ H →
        extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
        outcome q = 1) then 1 else 0
  have hχ'def : ∀ s : Finset ℕ, χ' s =
      (if (∃ σ : ArchitectStrategy, ∀ q, Good q →
        (GamePlay.vals q : Set ℕ) ⊆
          (GamePlay.vals (extendSilent p s) : Set ℕ) ∪ H →
        extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
        outcome q = 1) then (1 : Fin 2) else 0) :=
    fun s => rfl
  -- The colour is `1` exactly when the Architect wins at the decision set.
  have hχ1 : ∀ s : Finset ℕ,
      (∃ σ : ArchitectStrategy, ∀ q, Good q →
        (GamePlay.vals q : Set ℕ) ⊆
          (GamePlay.vals (extendSilent p s) : Set ℕ) ∪ H →
        extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
        outcome q = 1) → χ' s = 1 := by
    intro s hA
    rw [hχ'def s, if_pos hA]
  have hχ0 : ∀ s : Finset ℕ,
      ¬(∃ σ : ArchitectStrategy, ∀ q, Good q →
        (GamePlay.vals q : Set ℕ) ⊆
          (GamePlay.vals (extendSilent p s) : Set ℕ) ∪ H →
        extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
        outcome q = 1) → χ' s = 0 := by
    intro s hA
    rw [hχ'def s, if_neg hA]
  -- Thin Nash–Williams inside `H` gives a uniform winner on an infinite `H' ⊆ H`.
  obtain ⟨H', hH'H, hH'inf, c, hc⟩ :=
    nashWilliams_of_openRamsey hY hH hOR (χ := χ')
  refine ⟨H', hH'H, hH'inf, ?_⟩
  -- A good play with values beyond `p` in `H'` passes through a decision
  -- point inside `H'`.
  have hfactor' : ∀ q, (Good q ∧ (GamePlay.vals q : Set ℕ) ⊆
        (GamePlay.vals p : Set ℕ) ∪ H') → p <+: q →
      ∃ s ∈ {s ∈ Y | (s : Set ℕ) ⊆ H'}, extendSilent p s <+: q := by
    intro q hG hpq
    obtain ⟨s, hs, hsq⟩ := hfactor q hG.1
      (Set.Subset.trans hG.2 (Set.union_subset_union (Set.Subset.refl _) hH'H)) hpq
    have hsH' : (s : Set ℕ) ⊆ H' := by
      intro x hx
      have hxvals : x ∈ GamePlay.vals q :=
        GamePlay.vals_mono_of_prefix hsq (GamePlay.vals_extendSilent hx)
      have hxH' : x ∈ (GamePlay.vals p : Set ℕ) ∪ H' :=
        hG.2 (Finset.mem_coe.mpr hxvals)
      rcases hxH' with hxpre | hxH'
      · -- `x ∈ s` is a silent value, hence above every value of `p`.
        have hgt := mem_silent_gt_prefix (hGoodHBig q hG.1) hsq hx
        exact absurd (hgt x (Finset.mem_coe.mpr hxpre)) (lt_irrefl x)
      · exact hxH'
    exact ⟨s, ⟨hs, hsH'⟩, hsq⟩
  have hY' : Block {s ∈ Y | (s : Set ℕ) ⊆ H'} :=
    hY.mono (fun s hs => hs.1)
  by_cases hc1 : c = 1
  · -- Uniform Architect winner: every decision point inside `H'` has the
    -- Architect disjunct (its colour is `1`), so the local strategies combine.
    left
    have hlocal' : ∀ s ∈ {s ∈ Y | (s : Set ℕ) ⊆ H'},
        ∃ σ : ArchitectStrategy, ∀ q, (Good q ∧ (GamePlay.vals q : Set ℕ) ⊆
          (GamePlay.vals p : Set ℕ) ∪ H') →
          extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
          outcome q = 1 := by
      intro s hs
      have hpre : p <+: extendSilent p s :=
        ⟨(s.sort (· ≤ ·)).map silentRound, by simp only [extendSilent]⟩
      have hpre_coe : (GamePlay.vals p : Set ℕ) ⊆
          (GamePlay.vals (extendSilent p s) : Set ℕ) :=
        Finset.coe_subset.mpr (GamePlay.vals_mono_of_prefix hpre)
      have hχ : χ' s = 1 := by rw [hc s hs.1 hs.2, hc1]
      have hA : ∃ σ : ArchitectStrategy, ∀ q, Good q →
          (GamePlay.vals q : Set ℕ) ⊆
            (GamePlay.vals (extendSilent p s) : Set ℕ) ∪ H →
          extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
          outcome q = 1 := by
        by_contra hcon
        have hχ0s := hχ0 s hcon
        rw [hχ0s] at hχ
        exact absurd hχ (by decide)
      obtain ⟨σ, hσ⟩ := hA
      exact ⟨σ, fun q hG hsq hfol =>
        hσ q hG.1
          (Set.Subset.trans hG.2 (Set.union_subset_union hpre_coe hH'H)) hsq hfol⟩
    obtain ⟨σ, hσ⟩ :=
      combine_architect_winning (Good := fun q => Good q ∧ (GamePlay.vals q : Set ℕ) ⊆
          (GamePlay.vals p : Set ℕ) ∪ H')
        hY' hfactor' hlocal'
    exact ⟨σ, fun q hG hpq hvals hfol => hσ q ⟨hG, hvals⟩ hpq hfol⟩
  · -- Uniform Builder winner: the Architect disjunct at any decision point
    -- inside `H'` would force its colour (hence `c`) to be `1`.
    right
    have hlocal' : ∀ s ∈ {s ∈ Y | (s : Set ℕ) ⊆ H'},
        ∀ q, (Good q ∧ (GamePlay.vals q : Set ℕ) ⊆
          (GamePlay.vals p : Set ℕ) ∪ H') →
          extendSilent p s <+: q → outcome q = 0 := by
      intro s hs q hG hsq
      have hpre : p <+: extendSilent p s :=
        ⟨(s.sort (· ≤ ·)).map silentRound, by simp only [extendSilent]⟩
      have hpre_coe : (GamePlay.vals p : Set ℕ) ⊆
          (GamePlay.vals (extendSilent p s) : Set ℕ) :=
        Finset.coe_subset.mpr (GamePlay.vals_mono_of_prefix hpre)
      rcases hlocal s hs.1 (Set.Subset.trans hs.2 hH'H) with hA | hB
      · have hχ : χ' s = 1 := hχ1 s hA
        have hc1' : c = 1 := by rw [← hc s hs.1 hs.2, hχ]
        exact absurd hc1' hc1
      · exact hB q hG.1
          (Set.Subset.trans hG.2 (Set.union_subset_union hpre_coe hH'H)) hsq
    intro q hG hpq hvals
    exact combine_builder_winning (Good := fun q => Good q ∧ (GamePlay.vals q : Set ℕ) ⊆
        (GamePlay.vals p : Set ℕ) ∪ H')
      hfactor' hlocal' q ⟨hG, hvals⟩ hpq

/-- Per-position determination, reservoir form: the same assembly as
`determined_of_locally_determined` (diagonal alignment + thin
Nash–Williams inside the diagonal), but concluding `DeterminedAt p H'`
— determination on a reservoir constraining only the values beyond
`p` — instead of the strong form (all values in `H'`). The strong
form is vacuous when the position's own values are not in `H'`, so it
cannot feed the position induction's `hshrink`, which consumes
`DeterminedAt`; the reservoir form is the one the induction needs.
The local determination is only required on decision sets inside the
diagonal (`s ⊆ D`): the diagonal only determines those, and the
uniform-winner step only consumes those (a play with values beyond
`p` in `H'` factors through a decision set inside `H'`). -/
theorem determinedAt_of_locally_determined
    {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    {p : GamePlay} {Y : Set (Finset ℕ)} (hY : Block Y)
    (hYne : ∀ s ∈ Y, s.Nonempty)
    {K : Set ℕ} (hK : K.Infinite)
    (hOR : ∀ R : Set ℕ, R.Infinite → OpenRamsey R)
    (hGoodHBig : ∀ q, Good q → q.IsHBig)
    (hfactor : ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆
        (GamePlay.vals p : Set ℕ) ∪ K → p <+: q →
      ∃ s ∈ Y, extendSilent p s <+: q)
    (hshrink : ∀ s ∈ Y, ∀ R : Set ℕ, R ⊆ K → R.Infinite →
      ∃ R' : Set ℕ, R' ⊆ R ∧ R'.Infinite ∧
        DeterminedAt (outcome := outcome) (Good := Good)
          (extendSilent p s) R') :
    ∃ H' : Set ℕ, H' ⊆ K ∧ H'.Infinite ∧
      DeterminedAt (outcome := outcome) (Good := Good) p H' := by
  classical
  -- (1) Align the per-point reservoirs on one diagonal `D ⊆ K`.
  obtain ⟨D, hDK, hDinf, hdet⟩ :=
    diagonal_alignment (Y := Y)
      (Det := fun s R => DeterminedAt (outcome := outcome) (Good := Good)
        (extendSilent p s) R)
      hK
      (fun u R R' h hsub _ => determinedAt_mono h hsub)
      hshrink
  -- (2) The local determination on `D`, for every decision set inside `D`.
  have hlocal : ∀ s ∈ Y, (s : Set ℕ) ⊆ D →
      (∃ σ : ArchitectStrategy, ∀ q, Good q →
        (GamePlay.vals q : Set ℕ) ⊆
          (GamePlay.vals (extendSilent p s) : Set ℕ) ∪ D →
        extendSilent p s <+: q → GamePlay.FollowsFrom σ (extendSilent p s) q →
        outcome q = 1) ∨
      (∀ q, Good q →
        (GamePlay.vals q : Set ℕ) ⊆
          (GamePlay.vals (extendSilent p s) : Set ℕ) ∪ D →
        extendSilent p s <+: q → outcome q = 0) := by
    intro s hs hsD
    obtain hA | hB := hdet s hs (hYne s hs) hsD
    · left
      obtain ⟨σ, hσ⟩ := hA
      exact ⟨σ, fun q hG hvals hsq hfol =>
        hσ q hG hsq
          (vals_subset_prefix_union_tail (hYne s hs) (hGoodHBig q hG) hsq hvals)
          hfol⟩
    · right
      exact fun q hG hvals hsq =>
        hB q hG hsq
          (vals_subset_prefix_union_tail (hYne s hs) (hGoodHBig q hG) hsq hvals)
  -- (3) Thin Nash–Williams inside `D` gives one uniform winner at `p`.
  obtain ⟨H', hH'D, hH'inf, hw⟩ :=
    uniform_winner_of_local_winners_res (outcome := outcome) (Good := Good) (p := p) (Y := Y)
      hY hDinf (hOR D hDinf) hGoodHBig
      (fun q hG hvals hpq => hfactor q hG
        (Set.Subset.trans hvals
          (Set.union_subset_union (Set.Subset.refl _) hDK)) hpq)
      hlocal
  exact ⟨H', Set.Subset.trans hH'D hDK, hH'inf, hw⟩

end ReservoirDetermination

section MoveStep

/-- The reply round for a fixed Architect move `d` writing the label
`Δ` (of cardinality `d + 1`, the cardinality rule for an Architect
move): the round the Builder plays when the Architect has moved `d` at
`q`. The `gSucc` bit is a parameter — whether the node is a `G`
successor is computed from the game state by the production function,
so the move step must handle both values uniformly (via the `gstar`
hypothesis, which says the good plays agree on it for each `Δ`). -/
def replyRound (d : ℕ) (g : Bool) (Δ : Finset ℕ)
    (h : Δ.card = d + 1) : GameRound :=
  ⟨true, d, g, Δ, by rw [prescribedCard_arch]; exact h⟩

theorem replyRound_movesArch (d : ℕ) (g : Bool) (Δ : Finset ℕ)
    (h : Δ.card = d + 1) : (replyRound d g Δ h).movesArch = true :=
  rfl

theorem replyRound_d (d : ℕ) (g : Bool) (Δ : Finset ℕ)
    (h : Δ.card = d + 1) : (replyRound d g Δ h).d = d :=
  rfl

theorem replyRound_gSucc (d : ℕ) (g : Bool) (Δ : Finset ℕ)
    (h : Δ.card = d + 1) : (replyRound d g Δ h).gSucc = g :=
  rfl

theorem replyRound_Δ (d : ℕ) (g : Bool) (Δ : Finset ℕ)
    (h : Δ.card = d + 1) : (replyRound d g Δ h).Δ = Δ :=
  rfl

/-- The card proof is irrelevant: the same label with two proofs gives
the same reply round. -/
theorem replyRound_eq_of_card (d : ℕ) (g : Bool) (Δ : Finset ℕ)
    (h₁ h₂ : Δ.card = d + 1) : replyRound d g Δ h₁ = replyRound d g Δ h₂ :=
  rfl

/-- Two rounds with the same fields are the same round (the cardinality
proof is irrelevant). -/
theorem GameRound.eq_of_fields {r₁ r₂ : GameRound}
    (h1 : r₁.movesArch = r₂.movesArch) (h2 : r₁.d = r₂.d)
    (h3 : r₁.gSucc = r₂.gSucc) (h4 : r₁.Δ = r₂.Δ) : r₁ = r₂ := by
  obtain ⟨m₁, d₁, g₁, Δ₁, hc₁⟩ := r₁
  obtain ⟨m₂, d₂, g₂, Δ₂, hc₂⟩ := r₂
  simp only at h1 h2 h3 h4
  subst h1
  subst h2
  subst h3
  subst h4
  rfl

/-- In an `H`-big play, the values written in a later round exceed
every value written in the position before it: the round `r` sits
after `q`, so the `H`-big cross condition puts its labels above every
earlier label. (The round form of `mem_silent_gt_prefix`.) -/
theorem mem_round_gt_prefix {q : GamePlay} {r : GameRound} {q' : GamePlay}
    (hq' : q'.IsHBig) (hpq : q ++ [r] <+: q')
    {x : ℕ} (hx : x ∈ r.Δ) : ∀ a ∈ GamePlay.vals q, a < x := by
  intro a ha
  obtain ⟨r', hr', har'⟩ := GamePlay.mem_vals.mp ha
  obtain ⟨rest, hqr⟩ := hpq
  have hq'' : IsHBig (q'.map fun r => r.Δ) := hq'
  have hmap : (q'.map fun r => r.Δ) =
      (q.map fun r => r.Δ) ++ ((r.Δ) :: (rest.map fun r => r.Δ)) := by
    rw [← hqr]
    simp only [List.map_append, List.map_cons, List.map_nil,
      List.singleton_append, List.append_assoc]
  rw [hmap] at hq''
  have hcross := (isHBig_append.mp hq'').2.2
  exact hcross r'.Δ (List.mem_map.mpr ⟨r', hr', rfl⟩) r.Δ
    (List.mem_cons.mpr (Or.inl rfl)) a har' x hx

/-- In an `H`-big play, the values written after a round all lie in
the tail beyond the maximum of that round's label: every value of `q'`
outside the values of `q ++ [r]` exceeds `max r.Δ` (it exceeds every
value written earlier, and `max r.Δ` is itself written in `r`), and
lies in `D` when the play's values beyond the round do. (The round
form of `vals_subset_prefix_union_tail`, for the move step.) -/
theorem vals_subset_round_union_tail {q : GamePlay} {r : GameRound}
    {q' : GamePlay} (hq' : q'.IsHBig) (hpq : q ++ [r] <+: q')
    {D : Set ℕ}
    (hqD : (GamePlay.vals q' : Set ℕ) ⊆
      (GamePlay.vals (q ++ [r]) : Set ℕ) ∪ D) :
    (GamePlay.vals q' : Set ℕ) ⊆
      (GamePlay.vals (q ++ [r]) : Set ℕ) ∪ (D ∩ Set.Ioi (r.Δ.sup id)) := by
  intro x hx
  by_cases hxpre : x ∈ GamePlay.vals (q ++ [r])
  · exact Or.inl (Finset.mem_coe.mpr hxpre)
  · right
    have hxD : x ∈ D := by
      rcases hqD hx with h | h
      · exact absurd (Finset.mem_coe.mp h) hxpre
      · exact h
    refine ⟨hxD, Set.mem_Ioi.mpr ?_⟩
    -- `x` is written in the suffix of `q'` past the round `r`.
    obtain ⟨r', hr', hxr'⟩ := GamePlay.mem_vals.mp (Finset.mem_coe.mp hx)
    obtain ⟨rest, hqr⟩ := hpq
    have hr' : r' ∈ (q ++ [r]) ++ rest := by
      rw [hqr]
      exact hr'
    have hr_rest : r' ∈ rest := by
      rcases List.mem_append.mp hr' with h | h
      · exact absurd (GamePlay.mem_vals.mpr ⟨r', h, hxr'⟩) hxpre
      · exact h
    -- The max of `r.Δ` is written in the round `r` itself.
    have hne : r.Δ.Nonempty := Finset.card_pos.mp (GameRound.card_pos r)
    obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup r.Δ hne id
    have hua : r.Δ.sup id = a := by simpa using hsup
    have hq'' : IsHBig (q'.map fun r => r.Δ) := hq'
    have hmap : (q'.map fun r => r.Δ) =
        ((q ++ [r]).map fun r => r.Δ) ++ (rest.map fun r => r.Δ) := by
      rw [← hqr, List.map_append]
    rw [hmap] at hq''
    have hcross := (isHBig_append.mp hq'').2.2
    have hlt : a < x := hcross r.Δ
      (List.mem_map.mpr ⟨r, List.mem_append_right q (List.mem_singleton_self r), rfl⟩)
      r'.Δ (List.mem_map.mpr ⟨r', hr_rest, rfl⟩) a ha x hxr'
    rw [hua]
    exact hlt

/-- A reply round's label lies in the reservoir: in an `H`-big play,
the first round after `q` writes fresh values, so its label cannot
hide in `vals q` (its values exceed every value of `q`, hence differ
from all of them). -/
theorem reply_Δ_subset_of_vals {q : GamePlay} {r : GameRound} {q' : GamePlay}
    (hq' : q'.IsHBig) (hpre : q ++ [r] <+: q') {H' : Set ℕ}
    (hvals : (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals q : Set ℕ) ∪ H') :
    (r.Δ : Set ℕ) ⊆ H' := by
  intro x hx
  have hxqr : x ∈ GamePlay.vals (q ++ [r]) := by
    rw [GamePlay.vals_append]
    exact Finset.mem_union.mpr (Or.inr (by
      show x ∈ GamePlay.vals [r]
      rw [GamePlay.vals_cons, GamePlay.vals_nil, Finset.union_empty]
      exact hx))
  have hxvals : x ∈ GamePlay.vals q' :=
    GamePlay.vals_mono_of_prefix hpre hxqr
  rcases hvals (Finset.mem_coe.mpr hxvals) with hxpre | hxH'
  · have hgt := mem_round_gt_prefix hq' hpre hx
    exact absurd (hgt x (Finset.mem_coe.mpr hxpre)) (lt_irrefl x)
  · exact hxH'

/-- Strategy combination across one Architect move (the move step's
combination, Architect branch): if, for every reply round `r` the
Architect's move prescribes at `q`, there is a strategy winning from
`q ++ [r]` onward (on plays whose values beyond the round lie in the
per-reply reservoir `R r`), then the strategies combine into one
winning from `q`: play the Architect's move at `q`, then follow the
local strategy for the reply actually played. The factorization
hypothesis says every good play from `q` takes the Architect's move
next (the game is ongoing at `q` and it is the Architect's turn); the
bridge hypothesis turns a play's reservoir condition into the local
one (in the move step it is the round-tail lemma). -/
theorem combine_one_move_architect
    {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    {q : GamePlay} {σ : ArchitectStrategy}
    {H' : Set ℕ} {R : GameRound → Set ℕ}
    (hGoodHBig : ∀ q, Good q → q.IsHBig)
    (hfactor : ∀ q', Good q' → q <+: q' →
      (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals q : Set ℕ) ∪ H' →
      ∃ r, (r.movesArch, r.d) = σ q ∧ q ++ [r] <+: q')
    (hbridge : ∀ q', Good q' → ∀ r, (r.movesArch, r.d) = σ q →
      q ++ [r] <+: q' →
      (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals q : Set ℕ) ∪ H' →
      (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals (q ++ [r]) : Set ℕ) ∪ R r)
    (hlocal : ∀ q' r, Good q' → q ++ [r] <+: q' → (r.movesArch, r.d) = σ q →
      (r.Δ : Set ℕ) ⊆ H' →
      ∃ σr : ArchitectStrategy, ∀ q'', Good q'' → q ++ [r] <+: q'' →
        (GamePlay.vals q'' : Set ℕ) ⊆ (GamePlay.vals (q ++ [r]) : Set ℕ) ∪ R r →
        GamePlay.FollowsFrom σr (q ++ [r]) q'' → outcome q'' = 1) :
    ∃ σ' : ArchitectStrategy, ∀ q', Good q' → q <+: q' →
      (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals q : Set ℕ) ∪ H' →
      GamePlay.FollowsFrom σ' q q' → outcome q' = 1 := by
  classical
  -- Rephrase the local hypothesis so `choose` gives a plain family of
  -- strategies, defined on all reply rounds.
  have hlocal' : ∀ r : GameRound, ∃ σr : ArchitectStrategy,
      ((r.movesArch, r.d) = σ q → (r.Δ : Set ℕ) ⊆ H' →
        (∃ q', Good q' ∧ q ++ [r] <+: q') →
        ∀ q'', Good q'' → q ++ [r] <+: q'' →
          (GamePlay.vals q'' : Set ℕ) ⊆ (GamePlay.vals (q ++ [r]) : Set ℕ) ∪ R r →
          GamePlay.FollowsFrom σr (q ++ [r]) q'' → outcome q'' = 1) := by
    intro r
    by_cases hex : ∃ q', Good q' ∧ q ++ [r] <+: q' ∧ (r.movesArch, r.d) = σ q ∧
        (r.Δ : Set ℕ) ⊆ H'
    · obtain ⟨q', hG', hpre', hmove', hsub'⟩ := hex
      obtain ⟨σr, hσr⟩ := hlocal q' r hG' hpre' hmove' hsub'
      exact ⟨σr, fun _ _ _ => hσr⟩
    · exact ⟨fun _ => (false, 0), fun hmove hsub hex' q'' hG'' hpre'' _ _ => by
        exact absurd ⟨q'', hG'', hpre'', hmove, hsub⟩ hex⟩
  choose σs hσs using hlocal'
  -- Uniqueness of the reply round factoring a play.
  have huniq : ∀ {x : GamePlay} {r₁ r₂ : GameRound},
      q ++ [r₁] <+: x → q ++ [r₂] <+: x → r₁ = r₂ := by
    intro x r₁ r₂ h₁ h₂
    rcases isPrefix_total_gen h₁ h₂ with h | h
    · have hlen : (q ++ [r₁]).length = (q ++ [r₂]).length := by simp
      have heq := List.IsPrefix.eq_of_length h hlen
      have happ := List.append_cancel_left heq
      exact by simpa using happ
    · have hlen : (q ++ [r₂]).length = (q ++ [r₁]).length := by simp
      have heq := List.IsPrefix.eq_of_length h hlen
      have happ := List.append_cancel_left heq
      exact (by simpa using happ : r₂ = r₁).symm
  refine ⟨fun x => if h : ∃ r, (r.movesArch, r.d) = σ q ∧ q ++ [r] <+: x
      then σs (Classical.choose h) x else σ q, fun q' hG' hpq hvals hfol => ?_⟩
  obtain ⟨r, hmove, hpre⟩ := hfactor q' hG' hpq hvals
  have hsubΔ : (r.Δ : Set ℕ) ⊆ H' :=
    reply_Δ_subset_of_vals (hGoodHBig q' hG') hpre hvals
  have hex' : ∃ q'', Good q'' ∧ q ++ [r] <+: q'' := ⟨q', hG', hpre⟩
  have hσr := hσs r hmove hsubΔ hex'
  -- The combined strategy agrees with the local one past the reply round.
  have hσx : ∀ x, q ++ [r] <+: x →
      (if h : ∃ r', (r'.movesArch, r'.d) = σ q ∧ q ++ [r'] <+: x
        then σs (Classical.choose h) x else σ q) = σs r x := by
    intro x hx
    have hpos : ∃ r', (r'.movesArch, r'.d) = σ q ∧ q ++ [r'] <+: x :=
      ⟨r, hmove, hx⟩
    rw [dif_pos hpos]
    have hspec := Classical.choose_spec hpos
    have hch : Classical.choose hpos = r := huniq hspec.2 hx
    rw [hch]
  have hfol_s : GamePlay.FollowsFrom (σs r) (q ++ [r]) q' := by
    intro i hi hqi
    have hpre_i : q ++ [r] <+: q'.take i :=
      isPrefix_take_of_le hpre hqi (Nat.le_of_lt hi)
    have hpi : q.length ≤ i := by
      have hplen : q.length ≤ (q ++ [r]).length := by simp
      exact le_trans hplen hqi
    have hσ : (fun x => if h : ∃ r', (r'.movesArch, r'.d) = σ q ∧ q ++ [r'] <+: x
        then σs (Classical.choose h) x else σ q) (q'.take i)
        = σs r (q'.take i) := hσx (q'.take i) hpre_i
    exact (hfol i hi hpi).trans hσ
  exact hσr q' hG' hpre (hbridge q' hG' r hmove hpre hvals) hfol_s

/-- Strategy combination across one Architect move (Builder branch):
if the Builder wins from every reply round `r` the Architect's move
prescribes at `q`, the Builder wins from `q` — a good play from `q`
takes some reply round (`hfactor`), and the local Builder win at that
round gives colour `0`. No strategy is combined here; the argument is
the factorization plus the bridge. -/
theorem combine_one_move_builder
    {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    {q : GamePlay} {σ : ArchitectStrategy}
    {H' : Set ℕ} {R : GameRound → Set ℕ}
    (hGoodHBig : ∀ q, Good q → q.IsHBig)
    (hfactor : ∀ q', Good q' → q <+: q' →
      (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals q : Set ℕ) ∪ H' →
      ∃ r, (r.movesArch, r.d) = σ q ∧ q ++ [r] <+: q')
    (hbridge : ∀ q', Good q' → ∀ r, (r.movesArch, r.d) = σ q →
      q ++ [r] <+: q' →
      (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals q : Set ℕ) ∪ H' →
      (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals (q ++ [r]) : Set ℕ) ∪ R r)
    (hlocal : ∀ q' r, Good q' → q ++ [r] <+: q' → (r.movesArch, r.d) = σ q →
      (r.Δ : Set ℕ) ⊆ H' →
      ∀ q'', Good q'' → q ++ [r] <+: q'' →
        (GamePlay.vals q'' : Set ℕ) ⊆ (GamePlay.vals (q ++ [r]) : Set ℕ) ∪ R r →
        outcome q'' = 0) :
    ∀ q', Good q' → q <+: q' →
      (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals q : Set ℕ) ∪ H' →
      outcome q' = 0 := by
  intro q' hG' hpq hvals
  obtain ⟨r, hmove, hpre⟩ := hfactor q' hG' hpq hvals
  have hsubΔ : (r.Δ : Set ℕ) ⊆ H' :=
    reply_Δ_subset_of_vals (hGoodHBig q' hG') hpre hvals
  exact hlocal q' r hG' hpre hmove hsubΔ q' hG' hpre
    (hbridge q' hG' r hmove hpre hvals)

/-- The move step of the position induction (the per-move assembly at
an Architect-turn position): if the Architect is to move `d` at `q`,
and every reply round `r` (the Architect's move, writing a label of
cardinality `d + 1`) is determined on some infinite sub-reservoir of
any infinite reservoir, then `q` itself is determined on one infinite
`H' ⊆ K`: align the per-reply reservoirs on one diagonal `D`
(`diagonal_alignment` over the block of `(d+1)`-sets), colour each
reply label by its winner on the tail of `D` beyond its max, and apply
thin Nash–Williams inside `D` (`nashWilliams_of_openRamsey`) for one
uniform winner, then combine (`combine_one_move_architect` /
`combine_one_move_builder`). The `gstar` hypothesis is the production
function's input: in good plays, the `gSucc` bit of the reply round is
a function of its label `Δ` (it is computed from the game state, not
freely chosen), so the reply round is identified by its label. The
factorization hypothesis says every good play from `q` takes the
Architect's move next (the game is ongoing at `q` and it is the
Architect's turn). -/
theorem determinedAt_of_move_step
    {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    {σ : ArchitectStrategy} {q : GamePlay} (hd : (σ q).1 = true)
    {K : Set ℕ} (hK : K.Infinite)
    (hOR : ∀ R : Set ℕ, R.Infinite → OpenRamsey R)
    (hGoodHBig : ∀ q, Good q → q.IsHBig)
    (hfactor : ∀ R : Set ℕ, ∀ q', Good q' → q <+: q' →
      (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals q : Set ℕ) ∪ R →
      ∃ r, (r.movesArch, r.d) = σ q ∧ q ++ [r] <+: q')
    (hgSucc : ∃ gstar : Finset ℕ → Bool, ∀ q' r, Good q' → q ++ [r] <+: q' →
      (r.movesArch, r.d) = σ q → r.gSucc = gstar r.Δ)
    (hlocal : ∀ r : GameRound, (r.movesArch, r.d) = σ q → ∀ R : Set ℕ,
      R ⊆ K → R.Infinite →
      ∃ R' : Set ℕ, R' ⊆ R ∧ R'.Infinite ∧
        DeterminedAt (outcome := outcome) (Good := Good) (q ++ [r]) R') :
    ∃ H' : Set ℕ, H' ⊆ K ∧ H'.Infinite ∧
      DeterminedAt (outcome := outcome) (Good := Good) q H' := by
  classical
  obtain ⟨gstar, hgstar⟩ := hgSucc
  -- The move the Architect makes at `q`.
  set d := (σ q).2 with hd_def
  have hσq : σ q = (true, d) := Prod.ext_iff.mpr ⟨hd, rfl⟩
  -- (1) Align the per-reply reservoirs on one diagonal `D ⊆ K`.
  obtain ⟨D, hDK, hDinf, hdet⟩ :=
    diagonal_alignment (Y := {Δ : Finset ℕ | Δ.card = d + 1})
      (Det := fun Δ R => ∀ h : Δ.card = d + 1,
        DeterminedAt (outcome := outcome) (Good := Good)
          (q ++ [replyRound d (gstar Δ) Δ h]) R)
      hK
      (fun u R R' h hsub _ h' => determinedAt_mono (h h') hsub)
      (by
        intro u hu R hRK hRinf
        obtain ⟨R', hsub, hinf, hdet⟩ :=
          hlocal (replyRound d (gstar u) u hu)
            (by rw [replyRound_movesArch, replyRound_d, ← hσq]) R hRK hRinf
        refine ⟨R', hsub, hinf, fun h' => ?_⟩
        rw [replyRound_eq_of_card d (gstar u) u h' hu]
        exact hdet)
  -- (2) Colour each reply label by its winner on the tail of `D`.
  let χ' : Finset ℕ → Fin 2 := fun Δ =>
    if (∃ h : Δ.card = d + 1, ∃ σr : ArchitectStrategy, ∀ q', Good q' →
        q ++ [replyRound d (gstar Δ) Δ h] <+: q' →
        (GamePlay.vals q' : Set ℕ) ⊆
          (GamePlay.vals (q ++ [replyRound d (gstar Δ) Δ h]) : Set ℕ) ∪
            (D ∩ Set.Ioi (Δ.sup id)) →
        GamePlay.FollowsFrom σr (q ++ [replyRound d (gstar Δ) Δ h]) q' →
        outcome q' = 1) then 1 else 0
  have hχ'def : ∀ Δ : Finset ℕ, χ' Δ =
      (if (∃ h : Δ.card = d + 1, ∃ σr : ArchitectStrategy, ∀ q', Good q' →
        q ++ [replyRound d (gstar Δ) Δ h] <+: q' →
        (GamePlay.vals q' : Set ℕ) ⊆
          (GamePlay.vals (q ++ [replyRound d (gstar Δ) Δ h]) : Set ℕ) ∪
            (D ∩ Set.Ioi (Δ.sup id)) →
        GamePlay.FollowsFrom σr (q ++ [replyRound d (gstar Δ) Δ h]) q' →
        outcome q' = 1) then (1 : Fin 2) else 0) :=
    fun Δ => rfl
  have hχ1 : ∀ Δ : Finset ℕ,
      (∃ h : Δ.card = d + 1, ∃ σr : ArchitectStrategy, ∀ q', Good q' →
        q ++ [replyRound d (gstar Δ) Δ h] <+: q' →
        (GamePlay.vals q' : Set ℕ) ⊆
          (GamePlay.vals (q ++ [replyRound d (gstar Δ) Δ h]) : Set ℕ) ∪
            (D ∩ Set.Ioi (Δ.sup id)) →
        GamePlay.FollowsFrom σr (q ++ [replyRound d (gstar Δ) Δ h]) q' →
        outcome q' = 1) → χ' Δ = 1 := by
    intro Δ hA
    rw [hχ'def Δ, if_pos hA]
  have hχ0 : ∀ Δ : Finset ℕ,
      ¬(∃ h : Δ.card = d + 1, ∃ σr : ArchitectStrategy, ∀ q', Good q' →
        q ++ [replyRound d (gstar Δ) Δ h] <+: q' →
        (GamePlay.vals q' : Set ℕ) ⊆
          (GamePlay.vals (q ++ [replyRound d (gstar Δ) Δ h]) : Set ℕ) ∪
            (D ∩ Set.Ioi (Δ.sup id)) →
        GamePlay.FollowsFrom σr (q ++ [replyRound d (gstar Δ) Δ h]) q' →
        outcome q' = 1) → χ' Δ = 0 := by
    intro Δ hA
    rw [hχ'def Δ, if_neg hA]
  -- The block of reply labels (uniform cardinality `d + 1`).
  have hY : Block {Δ : Finset ℕ | Δ.card = d + 1} :=
    block_of_uniform_card (fun s hs => hs)
  -- (3) Thin Nash–Williams inside `D` gives a uniform winner on `H' ⊆ D`.
  obtain ⟨H', hH'D, hH'inf, c, hc⟩ :=
    nashWilliams_of_openRamsey hY hDinf (hOR D hDinf) (χ := χ')
  -- The bridge: a play's reservoir condition turns into the local
  -- tail condition (round-tail lemma, since `H' ⊆ D`).
  have hbridge : ∀ q', Good q' → ∀ r, (r.movesArch, r.d) = σ q →
      q ++ [r] <+: q' →
      (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals q : Set ℕ) ∪ H' →
      (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals (q ++ [r]) : Set ℕ) ∪
        (D ∩ Set.Ioi (r.Δ.sup id)) := by
    intro q' hG' r _hmove hpre hvals
    have hsubD : (GamePlay.vals q' : Set ℕ) ⊆
        (GamePlay.vals (q ++ [r]) : Set ℕ) ∪ D := by
      intro x hx
      rcases hvals hx with hxpre | hxH'
      · exact Or.inl (Finset.mem_coe.mpr (GamePlay.vals_mono_of_prefix
          (⟨[r], rfl⟩ : q <+: q ++ [r]) (Finset.mem_coe.mp hxpre)))
      · exact Or.inr (hH'D hxH')
    exact vals_subset_round_union_tail (hGoodHBig q' hG') hpre hsubD
  refine ⟨H', Set.Subset.trans hH'D hDK, hH'inf, ?_⟩
  by_cases hc1 : c = 1
  · -- Uniform Architect winner: combine the local strategies.
    left
    have hlocal' : ∀ q' r, Good q' → q ++ [r] <+: q' → (r.movesArch, r.d) = σ q →
        (r.Δ : Set ℕ) ⊆ H' →
        ∃ σr : ArchitectStrategy, ∀ q'', Good q'' → q ++ [r] <+: q'' →
          (GamePlay.vals q'' : Set ℕ) ⊆ (GamePlay.vals (q ++ [r]) : Set ℕ) ∪
            (D ∩ Set.Ioi (r.Δ.sup id)) →
          GamePlay.FollowsFrom σr (q ++ [r]) q'' → outcome q'' = 1 := by
      intro q' r hG' hpre hmove hsub
      have hmove' : (r.movesArch, r.d) = (true, d) := hmove.trans hσq
      have hcard : r.Δ.card = d + 1 := by
        have h1 : r.movesArch = true := congrArg Prod.fst hmove'
        have h2 : r.d = d := congrArg Prod.snd hmove'
        rw [r.hcard, h1, h2, prescribedCard_arch]
      have hΔY : r.Δ ∈ ({Δ : Finset ℕ | Δ.card = d + 1} : Set (Finset ℕ)) :=
        hcard
      have hχ : χ' r.Δ = 1 := by rw [hc r.Δ hΔY hsub, hc1]
      have hcond : ∃ h : r.Δ.card = d + 1, ∃ σr : ArchitectStrategy, ∀ q'',
          Good q'' →
          q ++ [replyRound d (gstar r.Δ) r.Δ h] <+: q'' →
          (GamePlay.vals q'' : Set ℕ) ⊆
            (GamePlay.vals (q ++ [replyRound d (gstar r.Δ) r.Δ h]) : Set ℕ) ∪
              (D ∩ Set.Ioi (r.Δ.sup id)) →
          GamePlay.FollowsFrom σr (q ++ [replyRound d (gstar r.Δ) r.Δ h]) q'' →
          outcome q'' = 1 := by
        by_contra hcon
        have h0 := hχ0 r.Δ hcon
        rw [h0] at hχ
        exact absurd hχ (by decide)
      obtain ⟨h, σr, hσr⟩ := hcond
      -- Identify the played round with the reply round (`gstar`).
      have hg : r.gSucc = gstar r.Δ := hgstar q' r hG' hpre hmove
      have hreq : r = replyRound d (gstar r.Δ) r.Δ h := by
        apply GameRound.eq_of_fields
        · rw [replyRound_movesArch]; exact congrArg Prod.fst hmove'
        · rw [replyRound_d]; exact congrArg Prod.snd hmove'
        · rw [replyRound_gSucc]; exact hg
        · rw [replyRound_Δ]
      refine ⟨σr, fun q'' hG'' hpre'' hvals'' hfol'' => ?_⟩
      rw [← hreq] at hσr
      exact hσr q'' hG'' hpre'' hvals'' hfol''
    obtain ⟨σ', hσ'⟩ :=
      combine_one_move_architect hGoodHBig (hfactor H') hbridge hlocal'
    exact ⟨σ', fun q' hG' hpq hvals hfol => hσ' q' hG' hpq hvals hfol⟩
  · -- Uniform Builder winner: the Architect disjunct at any reply
    -- label inside `H'` would force its colour (hence `c`) to be `1`.
    right
    have hc0 : c = 0 := by
      have h : ∀ x : Fin 2, x ≠ 1 → x = 0 := by decide
      exact h c hc1
    have hlocal' : ∀ q' r, Good q' → q ++ [r] <+: q' → (r.movesArch, r.d) = σ q →
        (r.Δ : Set ℕ) ⊆ H' →
        ∀ q'', Good q'' → q ++ [r] <+: q'' →
          (GamePlay.vals q'' : Set ℕ) ⊆ (GamePlay.vals (q ++ [r]) : Set ℕ) ∪
            (D ∩ Set.Ioi (r.Δ.sup id)) →
          outcome q'' = 0 := by
      intro q' r hG' hpre hmove hsub q'' hG'' hpre'' hvals''
      have hmove' : (r.movesArch, r.d) = (true, d) := hmove.trans hσq
      have hcard : r.Δ.card = d + 1 := by
        have h1 : r.movesArch = true := congrArg Prod.fst hmove'
        have h2 : r.d = d := congrArg Prod.snd hmove'
        rw [r.hcard, h1, h2, prescribedCard_arch]
      have hΔY : r.Δ ∈ ({Δ : Finset ℕ | Δ.card = d + 1} : Set (Finset ℕ)) :=
        hcard
      have hne : r.Δ.Nonempty :=
        Finset.card_pos.mp (by rw [hcard]; exact Nat.zero_lt_succ _)
      have hΔD : (r.Δ : Set ℕ) ⊆ D := Set.Subset.trans hsub hH'D
      obtain hA | hB := hdet r.Δ hΔY hne hΔD hcard
      · -- The Architect disjunct at this label contradicts colour `0`.
        exfalso
        have hχ : χ' r.Δ = 0 := by rw [hc r.Δ hΔY hsub, hc0]
        have hcond : ∃ h : r.Δ.card = d + 1, ∃ σr : ArchitectStrategy, ∀ q''',
            Good q''' →
            q ++ [replyRound d (gstar r.Δ) r.Δ h] <+: q''' →
            (GamePlay.vals q''' : Set ℕ) ⊆
              (GamePlay.vals (q ++ [replyRound d (gstar r.Δ) r.Δ h]) : Set ℕ) ∪
                (D ∩ Set.Ioi (r.Δ.sup id)) →
            GamePlay.FollowsFrom σr
              (q ++ [replyRound d (gstar r.Δ) r.Δ h]) q''' →
            outcome q''' = 1 := ⟨hcard, hA⟩
        rw [hχ'def r.Δ, if_pos hcond] at hχ
        exact absurd hχ (by decide)
      · -- The Builder disjunct, transported to the played round.
        have hg : r.gSucc = gstar r.Δ := hgstar q' r hG' hpre hmove
        have hreq : r = replyRound d (gstar r.Δ) r.Δ hcard := by
          apply GameRound.eq_of_fields
          · rw [replyRound_movesArch]; exact congrArg Prod.fst hmove'
          · rw [replyRound_d]; exact congrArg Prod.snd hmove'
          · rw [replyRound_gSucc]; exact hg
          · rw [replyRound_Δ]
        rw [← hreq] at hB
        exact hB q'' hG'' hpre'' hvals''
    exact combine_one_move_builder hGoodHBig (hfactor H') hbridge hlocal'

end MoveStep

section PositionInductionAssembly

/-- A successor position in the position induction: from `p`, pass one
Architect move — a decision set `s` of `p` (the Builder values up to
the next Architect move), the reply round `r` the Architect's move
prescribes at `extendSilent p s`, and a decision set `t` of the reply
position — to the next decision point `extendSilent (extendSilent p s
++ [r]) t`. The induction hypothesis is consumed exactly at these
positions: they are where `determinedAt_of_locally_determined`'s
`hshrink` needs determination, one move below `p`. The production
function (not yet built) must supply a well-founded order in which
every such successor is below `p` — the measure comes from `totalPhi`
of the trees the play produces, which decreases at every real move
(the silent extension itself does not change the trees, so the
successor is stated across the move, not at the silent extension). -/
def InductionSuccessor (σ : ArchitectStrategy) (p q : GamePlay) : Prop :=
  ∃ s ∈ DecisionSet σ p,
    ∃ r : GameRound, (r.movesArch, r.d) = σ (extendSilent p s) ∧
      ∃ t ∈ DecisionSet σ (extendSilent p s ++ [r]),
        q = extendSilent (extendSilent p s ++ [r]) t

/-- The position induction, in abstract form (the dichotomy theorem's
induction, thesis § "A Ramsey Dichotomy"): every position `p` is
determined on some infinite `H' ⊆ K`, by well-founded induction on the
successor relation. At a position where the Architect already moves,
the move step applies directly; otherwise the per-position assembly
(`determinedAt_of_locally_determined`) applies, with its `hshrink`
discharged by the move step at each decision point, whose local
determinations come from the assembly at the reply position and the
induction hypothesis at the reply's decision successors. The
hypotheses are the game-structure inputs the production function must
discharge: every good play factors through a decision set (`hfactor`),
takes the Architect's move next at an Architect-turn position
(`hfactor_move`), has its reply `gSucc` bit determined by the label
(`hgSucc`), and the Architect does not move twice in a row
(`hσ_after_arch`); the well-founded order (`lt`, `hsucc`) is the
measure the production function supplies. -/
theorem determinedAt_of_position_induction
    {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    {σ : ArchitectStrategy}
    (lt : GamePlay → GamePlay → Prop) (hwf : WellFounded lt)
    (hOR : ∀ R : Set ℕ, R.Infinite → OpenRamsey R)
    (hGoodHBig : ∀ q, Good q → q.IsHBig)
    (hblock : ∀ p, Block (DecisionSet σ p))
    (hfactor : ∀ p K, ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆
      (GamePlay.vals p : Set ℕ) ∪ K → p <+: q →
      ∃ s ∈ DecisionSet σ p, extendSilent p s <+: q)
    (hfactor_move : ∀ q, (σ q).1 = true → ∀ R : Set ℕ, ∀ q', Good q' →
      q <+: q' → (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals q : Set ℕ) ∪ R →
      ∃ r, (r.movesArch, r.d) = σ q ∧ q ++ [r] <+: q')
    (hgSucc : ∀ q, (σ q).1 = true →
      ∃ gstar : Finset ℕ → Bool, ∀ q' r, Good q' → q ++ [r] <+: q' →
        (r.movesArch, r.d) = σ q → r.gSucc = gstar r.Δ)
    (hσ_after_arch : ∀ q r, r.movesArch = true → (σ (q ++ [r])).1 = false)
    (hsucc : ∀ p q, InductionSuccessor σ p q → lt q p) :
    ∀ p K, K.Infinite → ∃ H' : Set ℕ, H' ⊆ K ∧ H'.Infinite ∧
      DeterminedAt (outcome := outcome) (Good := Good) p H' := by
  have key : ∀ p, (∀ q, lt q p → ∀ K, K.Infinite →
        ∃ H' : Set ℕ, H' ⊆ K ∧ H'.Infinite ∧
          DeterminedAt (outcome := outcome) (Good := Good) q H') →
      ∀ K, K.Infinite → ∃ H' : Set ℕ, H' ⊆ K ∧ H'.Infinite ∧
        DeterminedAt (outcome := outcome) (Good := Good) p H' := by
    intro p ih K hK
    -- Determination at a reply position, from the induction hypothesis
    -- at its decision successors (the move step's `hlocal` input).
    have hlocal_of_ih : ∀ q₀ : GamePlay, (σ q₀).1 = true →
        (∀ r : GameRound, (r.movesArch, r.d) = σ q₀ →
          ∀ t ∈ DecisionSet σ (q₀ ++ [r]),
            lt (extendSilent (q₀ ++ [r]) t) p) →
        ∀ r : GameRound, (r.movesArch, r.d) = σ q₀ → ∀ R₀ : Set ℕ,
          R₀ ⊆ K → R₀.Infinite →
          ∃ R'' : Set ℕ, R'' ⊆ R₀ ∧ R''.Infinite ∧
            DeterminedAt (outcome := outcome) (Good := Good) (q₀ ++ [r]) R'' := by
      intro q₀ hd₀ hsucc₀ r hmove R₀ hR₀sub hR₀inf
      refine determinedAt_of_locally_determined (outcome := outcome) (Good := Good)
        (p := q₀ ++ [r]) (Y := DecisionSet σ (q₀ ++ [r])) (K := R₀)
        (hblock (q₀ ++ [r])) ?_ hR₀inf hOR hGoodHBig (hfactor (q₀ ++ [r]) R₀) ?_
      · -- Decision sets above a reply position are nonempty: after an
        -- Architect-move round it is the Builder's turn.
        intro s hs
        by_contra hs0
        rw [Finset.not_nonempty_iff_eq_empty] at hs0
        subst hs0
        have hrarch : r.movesArch = true :=
          (congrArg Prod.fst hmove).trans hd₀
        have hσr : (σ (q₀ ++ [r])).1 = false := hσ_after_arch q₀ r hrarch
        have h1 := hs.1
        rw [extendSilent_empty, hσr] at h1
        exact Bool.false_ne_true h1
      · -- The induction hypothesis at the reply's decision successors.
        intro s hs R₁ hR₁sub hR₁inf
        have hlt : lt (extendSilent (q₀ ++ [r]) s) p := hsucc₀ r hmove s hs
        exact ih _ hlt R₁ hR₁inf
    by_cases hp : (σ p).1 = true
    · -- The Architect already moves at `p`: the move step directly.
      have hEmpty : (∅ : Finset ℕ) ∈ DecisionSet σ p := by
        refine ⟨?_, ?_⟩
        · rw [extendSilent_empty]; exact hp
        · intro u hu hne
          exact absurd (Finset.eq_empty_iff_forall_notMem.mpr
            (fun x hx => (Finset.notMem_empty x) (hu.1 hx))) hne
      refine determinedAt_of_move_step hp hK hOR hGoodHBig
        (hfactor_move p hp) (hgSucc p hp) ?_
      intro r hmove R hRK hRinf
      exact hlocal_of_ih p hp
        (fun r' hmove' t ht => hsucc p _
          ⟨∅, hEmpty, r', by rw [extendSilent_empty]; exact hmove', t,
            by rw [extendSilent_empty]; exact ht, by rw [extendSilent_empty]⟩)
        r hmove R hRK hRinf
    · -- Otherwise the per-position assembly applies, with `hshrink`
      -- discharged by the move step at each decision point.
      have hpfalse : (σ p).1 = false := by
        cases h1 : (σ p).1 with
        | false => rfl
        | true => exact absurd h1 hp
      refine determinedAt_of_locally_determined (outcome := outcome) (Good := Good)
        (p := p) (Y := DecisionSet σ p) (K := K)
        (hblock p) ?_ hK hOR hGoodHBig (hfactor p K) ?_
      · -- Decision sets above `p` are nonempty: `σ` does not move at `p`.
        intro s hs
        by_contra hs0
        rw [Finset.not_nonempty_iff_eq_empty] at hs0
        subst hs0
        have h1 := hs.1
        rw [extendSilent_empty, hpfalse] at h1
        exact Bool.false_ne_true h1
      · intro s hs R hRK hRinf
        have hd₀ : (σ (extendSilent p s)).1 = true := hs.1
        refine determinedAt_of_move_step hd₀ hRinf hOR hGoodHBig
          (hfactor_move (extendSilent p s) hd₀)
          (hgSucc (extendSilent p s) hd₀) ?_
        intro r hmove R₀ hR₀sub hR₀inf
        exact hlocal_of_ih (extendSilent p s) hd₀
          (fun r' hmove' t ht => hsucc p _
            ⟨s, hs, r', hmove', t, ht, rfl⟩)
          r hmove R₀ (Set.Subset.trans hR₀sub hRK) hR₀inf
  intro p
  exact hwf.induction p key

end PositionInductionAssembly

section PairDichotomy

/-- The pair-level Ramsey dichotomy, in conditional form: the position
induction's conclusion at the empty position, with the reservoir
constraint cleaned (the values already written in the empty play are
none, so the values of a good play must lie in `H'` itself). For
every infinite reservoir `K` there is an infinite `H' ⊆ K` such that,
for the good plays whose values lie in `H'`, either the Architect has
a strategy winning from the start (every good play following it from
`[]` has colour `1`) or every good play has colour `0`. The
hypotheses are exactly the production-function inputs of
`determinedAt_of_position_induction` — the outcome and goodness
predicates, the well-founded measure, and the game-structure facts —
with the decision-block input supplied by `pairGameBlock`.
Discharging them is the production function (see the `Replay` section
below); the bridge from this pair-level dichotomy to the
completed-state `RamseyDichotomy` is then the remaining step. -/
theorem pair_dichotomy_of_position_induction
    {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    {σ : ArchitectStrategy}
    (lt : GamePlay → GamePlay → Prop) (hwf : WellFounded lt)
    (hOR : ∀ R : Set ℕ, R.Infinite → OpenRamsey R)
    (hGoodHBig : ∀ q, Good q → q.IsHBig)
    (hfactor : ∀ p K, ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆
      (GamePlay.vals p : Set ℕ) ∪ K → p <+: q →
      ∃ s ∈ DecisionSet σ p, extendSilent p s <+: q)
    (hfactor_move : ∀ q, (σ q).1 = true → ∀ R : Set ℕ, ∀ q', Good q' →
      q <+: q' → (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals q : Set ℕ) ∪ R →
      ∃ r, (r.movesArch, r.d) = σ q ∧ q ++ [r] <+: q')
    (hgSucc : ∀ q, (σ q).1 = true →
      ∃ gstar : Finset ℕ → Bool, ∀ q' r, Good q' → q ++ [r] <+: q' →
        (r.movesArch, r.d) = σ q → r.gSucc = gstar r.Δ)
    (hσ_after_arch : ∀ q r, r.movesArch = true → (σ (q ++ [r])).1 = false)
    (hsucc : ∀ p q, InductionSuccessor σ p q → lt q p)
    {K : Set ℕ} (hK : K.Infinite) :
    ∃ H' : Set ℕ, H' ⊆ K ∧ H'.Infinite ∧
      ((∃ τ : ArchitectStrategy, ∀ q, Good q →
          (GamePlay.vals q : Set ℕ) ⊆ H' →
          GamePlay.FollowsFrom τ [] q → outcome q = 1) ∨
       (∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ H' → outcome q = 0)) := by
  obtain ⟨H', hH'K, hH'inf, hdet⟩ :=
    determinedAt_of_position_induction (outcome := outcome) (Good := Good)
      lt hwf hOR hGoodHBig (fun p => pairGameBlock σ p)
      hfactor hfactor_move hgSucc hσ_after_arch hsucc [] K hK
  refine ⟨H', hH'K, hH'inf, ?_⟩
  have hvals : ∀ q : GamePlay, (GamePlay.vals q : Set ℕ) ⊆
      (GamePlay.vals [] : Set ℕ) ∪ H' ↔ (GamePlay.vals q : Set ℕ) ⊆ H' := by
    intro q
    simp [GamePlay.vals_nil]
  rcases hdet with ⟨τ, hτ⟩ | hB
  · left
    refine ⟨τ, fun q hG hqH' hfol => ?_⟩
    exact hτ q hG List.nil_prefix ((hvals q).mpr hqH') hfol
  · right
    intro q hG hqH'
    exact hB q hG List.nil_prefix ((hvals q).mpr hqH')

end PairDichotomy

section Replay

/-- One replay step on pair `k`: the three-tree state `G` advances by
one step (focus or leaf) on a tree `t` through the pair `k`, and `r`
is the round that step appends to the pair play `k`. This is the
step-level form of the pair-game-to-tree production function (the
replay): a round of a pair play is the record of a step on one of the
pair's two trees, and the replay reconstructs the step from the round.
The step's data (focus data / leaf value) is carried in the witness —
a single round does not determine it (a focus step's data has two
moves, one per game through the stepped tree, and the round records
only one); the round-to-step assignment for a whole play is the
remaining design point (see the design record below), but the
step-level bookkeeping — the play grows by exactly the recorded
round, the other play through the tree grows by its own round, the
third play is untouched, and the total Φ strictly decreases — is
proved here. -/
def PairStep (k : Fin 3) (G G' : ThreeIterState) (r : GameRound) : Prop :=
  (∃ t, k = treeGamePair t 0 ∧
    ∃ p F Tp nq Xi Xj, ∃ (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound),
      IterState.Step (G.trees t) ((G.trees t).step p F Tp nq Xi Xj) ∧
      G' = G.stepFocus t p F Tp nq Xi Xj hG hT ∧ r = Tp.roundI hT) ∨
  (∃ t, k = treeGamePair t 1 ∧
    ∃ p F Tp nq Xi Xj, ∃ (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound),
      IterState.Step (G.trees t) ((G.trees t).step p F Tp nq Xi Xj) ∧
      G' = G.stepFocus t p F Tp nq Xi Xj hG hT ∧ r = Tp.roundJ hT) ∨
  (∃ t, (k = treeGamePair t 0 ∨ k = treeGamePair t 1) ∧
    ∃ p n nq, ∃ (hG : G.ThreeInv) (hfresh : G.bound < n),
      IterState.LeafStep (G.trees t) ((G.trees t).leafStep p n nq) ∧
      G' = G.stepLeaf t p n nq hG hfresh ∧ r = leafRound n)

/-- A replay step appends exactly the recorded round to the pair play:
the pair play grows by one round per step on one of its trees. -/
theorem pairStep_plays {k : Fin 3} {G G' : ThreeIterState} {r : GameRound}
    (h : PairStep k G G' r) : G'.plays k = G.plays k ++ [r] := by
  rcases h with ⟨t, hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩ |
    ⟨t, hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩ |
    ⟨t, hk, p, n, nq, hG, hfresh, hstep, rfl, rfl⟩
  · rw [ThreeIterState.stepFocus_plays, if_pos hk]
  · rw [ThreeIterState.stepFocus_plays,
      if_neg (fun hne => treeGamePair_ne t (hne.symm.trans hk)), if_pos hk]
  · rcases hk with hk | hk
    · rw [ThreeIterState.stepLeaf_plays, if_pos hk]
    · rw [ThreeIterState.stepLeaf_plays,
        if_neg (fun hne => treeGamePair_ne t (hne.symm.trans hk)), if_pos hk]

/-- A replay step strictly decreases the total Φ: the stepped tree's Φ
drops in the Dershowitz–Manna order and the other two are untouched.
This is the termination content the position induction's measure
needs — every step on the way to a completed play strictly decreases
the measure. -/
theorem pairStep_totalPhi_decrease {k : Fin 3} {G G' : ThreeIterState}
    {r : GameRound} (h : PairStep k G G' r) :
    Multiset.IsDershowitzMannaLT G'.totalPhi G.totalPhi := by
  rcases h with ⟨t, hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩ |
    ⟨t, hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩ |
    ⟨t, hk, p, n, nq, hG, hfresh, hstep, rfl, rfl⟩
  · exact ThreeIterState.stepFocus_totalPhi_decrease hstep
  · exact ThreeIterState.stepFocus_totalPhi_decrease hstep
  · exact ThreeIterState.stepLeaf_totalPhi_decrease hstep

/-- A replay step leaves the third pair play — the one through neither
game of the stepped tree — untouched. -/
theorem pairStep_plays_third {k : Fin 3} {G G' : ThreeIterState} {r : GameRound}
    (h : PairStep k G G' r) :
    ∃ t : Fin 3, (k = treeGamePair t 0 ∨ k = treeGamePair t 1) ∧
      ∀ j : Fin 3, j ≠ treeGamePair t 0 → j ≠ treeGamePair t 1 →
        G'.plays j = G.plays j := by
  rcases h with ⟨t, hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩ |
    ⟨t, hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩ |
    ⟨t, hk, p, n, nq, hG, hfresh, hstep, rfl, rfl⟩
  · refine ⟨t, Or.inl hk, fun j hj0 hj1 => ?_⟩
    rw [ThreeIterState.stepFocus_plays, if_neg hj0, if_neg hj1]
  · refine ⟨t, Or.inr hk, fun j hj0 hj1 => ?_⟩
    rw [ThreeIterState.stepFocus_plays, if_neg hj0, if_neg hj1]
  · refine ⟨t, hk, fun j hj0 hj1 => ?_⟩
    rw [ThreeIterState.stepLeaf_plays, if_neg hj0, if_neg hj1]

/-- The other play through the stepped tree gains exactly one round:
a replay step advances both pair plays of its tree, one round each.
The recorded round `r` is the round of the stepped tree's game `k`;
the other game's round `r'` is the step's second round. -/
theorem pairStep_other_play {k : Fin 3} {G G' : ThreeIterState} {r : GameRound}
    (h : PairStep k G G' r) :
    ∃ t : Fin 3, ∃ j : Fin 3, j ≠ k ∧
      (k = treeGamePair t 0 ∧ j = treeGamePair t 1 ∨
       k = treeGamePair t 1 ∧ j = treeGamePair t 0) ∧
      ∃ r' : GameRound, G'.plays j = G.plays j ++ [r'] := by
  rcases h with ⟨t, hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩ |
    ⟨t, hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩ |
    ⟨t, hk, p, n, nq, hG, hfresh, hstep, rfl, rfl⟩
  · refine ⟨t, treeGamePair t 1, ?_, Or.inl ⟨hk, rfl⟩,
      Tp.roundJ hT, ?_⟩
    · rw [hk]; exact (treeGamePair_ne t).symm
    · rw [ThreeIterState.stepFocus_plays,
        if_neg (treeGamePair_ne t).symm, if_pos rfl]
  · refine ⟨t, treeGamePair t 0, ?_, Or.inr ⟨hk, rfl⟩, Tp.roundI hT, ?_⟩
    · exact fun hne => treeGamePair_ne t (hne.trans hk)
    · rw [ThreeIterState.stepFocus_plays, if_pos rfl]
  · rcases hk with hk | hk
    · refine ⟨t, treeGamePair t 1, ?_, Or.inl ⟨hk, rfl⟩,
        leafRound n, ?_⟩
      · rw [hk]; exact (treeGamePair_ne t).symm
      · rw [ThreeIterState.stepLeaf_plays,
          if_neg (treeGamePair_ne t).symm, if_pos rfl]
    · refine ⟨t, treeGamePair t 0, ?_, Or.inr ⟨hk, rfl⟩, leafRound n, ?_⟩
      · exact fun hne => treeGamePair_ne t (hne.trans hk)
      · rw [ThreeIterState.stepLeaf_plays, if_pos rfl]

/-- The replay measure order on three-tree states: the
Dershowitz–Manna order on the total Φ. It is well-founded (the
inverse image of `dm_wellFounded` under `totalPhi`), and every
replay step strictly decreases it (`pairStep_totalPhi_decrease`).
This is the measure the position induction consumes once the
play-to-state replay function is built (see the design record):
positions are ordered by the Φ of the state their play replays to. -/
theorem pairStep_phi_wellFounded :
    WellFounded (fun G' G : ThreeIterState =>
      Multiset.IsDershowitzMannaLT G'.totalPhi G.totalPhi) :=
  InvImage.wf ThreeIterState.totalPhi dm_wellFounded

/-- A single-tree focus step's Φ is independent of the FocusStep and
the X-sets: the ledger term mentions neither. -/
theorem IterState.step_play_phi_indep {G : IterState} {p : List ℕ} {F : FocusData}
    {Tp Tp' : FocusStep} {nq : WTree.{0}} {Xi Xj Xi' Xj' : Finset ℕ} :
    (G.step p F Tp nq Xi Xj).play.phi =
      (G.step p F Tp' nq Xi' Xj').play.phi := rfl

/-- A single-tree leaf step's Φ is independent of the leaf value and
the node: the ledger term mentions neither. -/
theorem IterState.leafStep_play_phi_indep {G : IterState} {p : List ℕ} {n n' : ℕ}
    {nq nq' : WTree.{0}} :
    (G.leafStep p n nq).play.phi = (G.leafStep p n' nq').play.phi := rfl

/-- One tree's Φ after a three-tree focus step is independent of the
FocusStep and the X-sets. -/
theorem ThreeIterState.stepFocus_trees_phi_indep {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData}
    {Tp Tp' : FocusStep} {nq : WTree.{0}} {Xi Xj Xi' Xj' : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound} {hT' : Tp'.IsLegal G.bound}
    (i : Fin 3) :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).play.phi =
      ((G.stepFocus t p F Tp' nq Xi' Xj' hG hT').trees i).play.phi := by
  by_cases hi : i = t
  · subst hi
    rw [ThreeIterState.stepFocus_phi_of_eq, ThreeIterState.stepFocus_phi_of_eq]
    exact IterState.step_play_phi_indep
  · rw [ThreeIterState.stepFocus_phi_of_ne _ _ _ _ _ _ _ _ _ _ _ hi,
      ThreeIterState.stepFocus_phi_of_ne _ _ _ _ _ _ _ _ _ _ _ hi]

/-- The total Φ after a three-tree focus step depends only on the
step's tree-side data `(G, t, p, F, nq)` — not on the FocusStep's
label (the two `Δ`-labels the Builder chooses) and not on the X-sets.
This is the measure foundation of the replay: the Φ a replayed round
contributes is determined without knowing the other game's label. -/
theorem ThreeIterState.stepFocus_totalPhi_indep {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData}
    {Tp Tp' : FocusStep} {nq : WTree.{0}} {Xi Xj Xi' Xj' : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound} {hT' : Tp'.IsLegal G.bound} :
    (G.stepFocus t p F Tp nq Xi Xj hG hT).totalPhi =
      (G.stepFocus t p F Tp' nq Xi' Xj' hG hT').totalPhi := by
  simp only [ThreeIterState.totalPhi,
    ThreeIterState.stepFocus_trees_phi_indep (t := t) (p := p) (F := F)
      (Tp := Tp) (Tp' := Tp') (nq := nq) (Xi := Xi) (Xj := Xj)
      (Xi' := Xi') (Xj' := Xj') (hG := hG) (hT := hT) (hT' := hT')]

/-- One tree's Φ after a three-tree leaf step is independent of the
leaf value and the node. -/
theorem ThreeIterState.stepLeaf_trees_phi_indep {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n n' : ℕ} {nq nq' : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n} {hfresh' : G.bound < n'}
    (i : Fin 3) :
    ((G.stepLeaf t p n nq hG hfresh).trees i).play.phi =
      ((G.stepLeaf t p n' nq' hG hfresh').trees i).play.phi := by
  by_cases hi : i = t
  · subst hi
    rw [ThreeIterState.stepLeaf_phi_of_eq, ThreeIterState.stepLeaf_phi_of_eq]
    exact IterState.leafStep_play_phi_indep
  · rw [ThreeIterState.stepLeaf_phi_of_ne _ _ _ _ _ _ _ _ hi,
      ThreeIterState.stepLeaf_phi_of_ne _ _ _ _ _ _ _ _ hi]

/-- The total Φ after a three-tree leaf step depends only on `(G, t, p)`
— not on the leaf value `n` or the node: a leaf step's ledger books
the empty new obligation `(0, 0)` regardless. -/
theorem ThreeIterState.stepLeaf_totalPhi_indep {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n n' : ℕ} {nq nq' : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n} {hfresh' : G.bound < n'} :
    (G.stepLeaf t p n nq hG hfresh).totalPhi =
      (G.stepLeaf t p n' nq' hG hfresh').totalPhi := by
  simp only [ThreeIterState.totalPhi,
    ThreeIterState.stepLeaf_trees_phi_indep (t := t) (p := p)
      (n := n) (n' := n') (nq := nq) (nq' := nq')
      (hG := hG) (hfresh := hfresh) (hfresh' := hfresh')]

/-- The step position of a tree is unique: two steps from the same
state step at the same parent position, because both designated
positions are the (unique) lex-first pending position and a designated
position determines its parent. This is the replay's position
determination: the state alone tells the replay where the next step
goes. -/
theorem IterState.step_parent_unique {G : IterState} {p p' : List ℕ}
    (hdes : G.build.IsDesignated (p ++ [G.build.nextSlot p]))
    (hdes' : G.build.IsDesignated (p' ++ [G.build.nextSlot p'])) :
    p = p' := by
  have h := BuildState.designated_unique hdes hdes'
  exact List.append_singleton_inj_left h

/-- A tree-indexed focus step is a replay step on each pair play it
touches: the round it appends is the PairStep round. -/
theorem ThreeIterState.stepFocusTableAt_pairStep {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) {k : Fin 3}
    (hk : k = treeGamePair t 0 ∨ k = treeGamePair t 1) :
    ∃ r : GameRound, PairStep k G G' r ∧ G'.plays k = G.plays k ++ [r] := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  rcases hk with hk | hk
  · refine ⟨Tp.roundI hT, ?_, ?_⟩
    · exact Or.inl ⟨t, hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩
    · rw [ThreeIterState.stepFocus_plays, if_pos hk]
  · have hne : k ≠ treeGamePair t 0 :=
      fun h => treeGamePair_ne t (h.symm.trans hk)
    refine ⟨Tp.roundJ hT, ?_, ?_⟩
    · exact Or.inr (Or.inl ⟨t, hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩)
    · rw [ThreeIterState.stepFocus_plays, if_neg hne, if_pos hk]

/-- A tree-indexed table step is a replay step on each pair play it
touches, whether it is a focus step or a leaf step. -/
theorem ThreeIterState.tableStepAt_pairStep {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) {k : Fin 3}
    (hk : k = treeGamePair t 0 ∨ k = treeGamePair t 1) :
    ∃ r : GameRound, PairStep k G G' r ∧ G'.plays k = G.plays k ++ [r] := by
  rcases h with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, -, hstep, rfl⟩
  · exact ThreeIterState.stepFocusTableAt_pairStep hfocus hk
  · refine ⟨leafRound n, ?_, ?_⟩
    · exact Or.inr (Or.inr ⟨t, hk, p, n, nq, hG, hfresh, hstep, rfl, rfl⟩)
    · rcases hk with hk | hk
      · rw [ThreeIterState.stepLeaf_plays, if_pos hk]
      · have hne : k ≠ treeGamePair t 0 :=
          fun h => treeGamePair_ne t (h.symm.trans hk)
        rw [ThreeIterState.stepLeaf_plays, if_neg hne, if_pos hk]

/-- A tree-indexed focus step leaves untouched the pair play through
neither of its games. -/
theorem ThreeIterState.stepFocusTableAt_plays_of_notMem {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) {k : Fin 3}
    (hk : k ≠ treeGamePair t 0) (hk' : k ≠ treeGamePair t 1) :
    G'.plays k = G.plays k := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  rw [ThreeIterState.stepFocus_plays, if_neg hk, if_neg hk']

/-- A tree-indexed table step leaves untouched the pair play through
neither of its games. -/
theorem ThreeIterState.tableStepAt_plays_of_notMem {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) {k : Fin 3}
    (hk : k ≠ treeGamePair t 0) (hk' : k ≠ treeGamePair t 1) :
    G'.plays k = G.plays k := by
  rcases h with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, -, hstep, rfl⟩
  · exact ThreeIterState.stepFocusTableAt_plays_of_notMem hfocus hk hk'
  · rw [ThreeIterState.stepLeaf_plays, if_neg hk, if_neg hk']

/-- The round-to-step assignment for a balanced round (the parity
assignment): each pair play grows by exactly two rounds, one from
each of its two trees, in the order the trees are stepped. The two
appended rounds are the PairStep rounds of the two steps on the
pair's trees, and the state between the two steps is the round's own
middle state `G₂`. The three disjuncts are the three cases for which
two of the round's three steps touch the pair (first+second,
first+third, second+third). -/
theorem ThreeIterState.balancedRound_plays_pair {T T' : SigmaGenTable}
    {G G' : ThreeIterState}
    (h : ThreeIterState.BalancedRound T T' G G') (k : Fin 3) :
    ∃ (ta tb : Fin 3) (ra rb : GameRound) (Gm : ThreeIterState),
      ta ≠ tb ∧ (k = treeGamePair ta 0 ∨ k = treeGamePair ta 1) ∧
      (k = treeGamePair tb 0 ∨ k = treeGamePair tb 1) ∧
      G'.plays k = G.plays k ++ [ra, rb] ∧
      ((∃ Ga : ThreeIterState, PairStep k G Ga ra ∧ PairStep k Ga Gm rb ∧
          Gm.plays k = G'.plays k) ∨
       (∃ Ga : ThreeIterState, PairStep k G Ga ra ∧ PairStep k Gm G' rb ∧
          Ga.plays k = Gm.plays k) ∨
       (∃ Ga : ThreeIterState, PairStep k Ga Gm ra ∧ PairStep k Gm G' rb ∧
          G.plays k = Ga.plays k)) := by
  obtain ⟨t₁, t₂, t₃, T₁, T₂, G₁, G₂, h₁₂, h₁₃, h₂₃, hstep₁, ⟨rfl, hstep₂⟩,
    ⟨rfl, hstep₃⟩⟩ := h
  have hcount := touched_count_eq_two h₁₂ h₁₃ h₂₃ k
  by_cases htouch₁ : k = treeGamePair t₁ 0 ∨ k = treeGamePair t₁ 1 <;>
  by_cases htouch₂ : k = treeGamePair t₂ 0 ∨ k = treeGamePair t₂ 1 <;>
  by_cases htouch₃ : k = treeGamePair t₃ 0 ∨ k = treeGamePair t₃ 1
  · -- All three touch: impossible (count would be 3).
    exfalso
    rw [if_pos htouch₁, if_pos htouch₂, if_pos htouch₃] at hcount
    omega
  · -- Steps 1 and 2 touch; step 3 does not.
    obtain ⟨ra, hps₁, hpl₁⟩ :=
      ThreeIterState.tableStepAt_pairStep hstep₁ htouch₁
    obtain ⟨rb, hps₂, hpl₂⟩ :=
      ThreeIterState.stepFocusTableAt_pairStep hstep₂ htouch₂
    obtain ⟨hn3, hn3'⟩ := not_or.mp htouch₃
    have hpl₃ : G'.plays k = G₂.plays k :=
      ThreeIterState.stepFocusTableAt_plays_of_notMem hstep₃ hn3 hn3'
    refine ⟨t₁, t₂, ra, rb, G₂, h₁₂, htouch₁, htouch₂, ?_,
      Or.inl ⟨G₁, hps₁, hps₂, hpl₃.symm⟩⟩
    rw [hpl₃, hpl₂, hpl₁]
    simp [List.append_assoc]
  · -- Steps 1 and 3 touch; step 2 does not.
    obtain ⟨ra, hps₁, hpl₁⟩ :=
      ThreeIterState.tableStepAt_pairStep hstep₁ htouch₁
    obtain ⟨hn2, hn2'⟩ := not_or.mp htouch₂
    have hpl₂ : G₂.plays k = G₁.plays k :=
      ThreeIterState.stepFocusTableAt_plays_of_notMem hstep₂ hn2 hn2'
    obtain ⟨rb, hps₃, hpl₃⟩ :=
      ThreeIterState.stepFocusTableAt_pairStep hstep₃ htouch₃
    refine ⟨t₁, t₃, ra, rb, G₂, h₁₃, htouch₁, htouch₃, ?_,
      Or.inr (Or.inl ⟨G₁, hps₁, hps₃, hpl₂.symm⟩)⟩
    rw [hpl₃, hpl₂, hpl₁]
    simp [List.append_assoc]
  · -- Only step 1 touches: impossible (count would be 1).
    exfalso
    rw [if_pos htouch₁, if_neg htouch₂, if_neg htouch₃] at hcount
    omega
  · -- Steps 2 and 3 touch; step 1 does not.
    obtain ⟨hn1, hn1'⟩ := not_or.mp htouch₁
    have hpl₁ : G₁.plays k = G.plays k :=
      ThreeIterState.tableStepAt_plays_of_notMem hstep₁ hn1 hn1'
    obtain ⟨ra, hps₂, hpl₂⟩ :=
      ThreeIterState.stepFocusTableAt_pairStep hstep₂ htouch₂
    obtain ⟨rb, hps₃, hpl₃⟩ :=
      ThreeIterState.stepFocusTableAt_pairStep hstep₃ htouch₃
    refine ⟨t₂, t₃, ra, rb, G₂, h₂₃, htouch₂, htouch₃, ?_,
      Or.inr (Or.inr ⟨G₁, hps₂, hps₃, hpl₁.symm⟩)⟩
    rw [hpl₃, hpl₂, hpl₁]
    simp [List.append_assoc]
  · -- Only step 2 touches: impossible.
    exfalso
    rw [if_neg htouch₁, if_pos htouch₂, if_neg htouch₃] at hcount
    omega
  · -- Only step 3 touches: impossible.
    exfalso
    rw [if_neg htouch₁, if_neg htouch₂, if_pos htouch₃] at hcount
    omega
  · -- No step touches: impossible.
    exfalso
    rw [if_neg htouch₁, if_neg htouch₂, if_neg htouch₃] at hcount
    omega

/-- A focus step takes a ledger step regardless of its label: the
ledger step's data `(labelAt p, quota p - 1, children, F.label)` come
from the tree, the build and the table datum — the FocusStep's label
(`Δi`, `Δj`), its legality and its exactness are not consulted. This
is the replay's decrease engine: a replayed step decreases Φ even
though the replay does not know the other game's label. -/
theorem IterState.step_ledgerStep_nolabel {G : IterState} {p : List ℕ} {F : FocusData}
    {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    (hG : G.Inv)
    (hp : p ∈ G.build.created) (hqpos : 0 < G.build.quota p)
    (hat : G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some nq)
    (hFlabel : (F.label : Ordinal) = nq.label) :
    PlayState.LedgerStep G.play (G.step p F Tp nq Xi Xj).play := by
  obtain ⟨hWF, _hPlay, hSI, hLink, hExact, hTree, hPre, hChild, hData⟩ := hG
  obtain ⟨np, hatp, hchp⟩ := hTree p hp
  have hα : G.region.labelAt p = np.label := Region.labelAt_of_atPath hatp
  have hchild : nq ∈ np.children :=
    WTree.mem_children_of_atPath_snoc hatp hat
  have hβlt : nq.label < np.label :=
    label_lt_of_mem_children G.hfund (memW_atPath G.htree hatp) hchild
  have hmem0 : (G.region.labelAt p, G.build.quota p) ∈ G.play.entries := by
    have hpair : (G.region.labelAt p, G.build.quota p) ∈
        G.build.posEntries G.region := by
      show (G.region.labelAt p, G.build.quota p) ∈
        (Multiset.map (fun x => (G.region.labelAt x, G.build.quota x))
          (Multiset.filter (fun x => 0 < G.build.quota x) G.build.created.val))
      exact Multiset.mem_map.mpr ⟨p, by
        rw [Multiset.mem_filter, Finset.mem_val]
        exact ⟨hp, hqpos⟩, rfl⟩
    have h1 : (G.region.labelAt p, G.build.quota p) ∈ G.play.posEntries := by
      rw [hLink]; exact hpair
    exact (Multiset.mem_filter.mp h1).1
  have hα3 : np.label ≤ 3 := by
    have hwf : G.region.labelAt p ≤ 3 := (hWF _ hmem0).1
    rwa [hα] at hwf
  have hβ3 : (F.label : Ordinal) ≤ 3 := by
    rw [hFlabel]
    exact le_of_lt (lt_of_lt_of_le hβlt hα3)
  have hβ0 : (F.label : Ordinal) = 0 → nq.children.length = 0 := by
    intro hβ
    have hlab0 : nq.label = 0 := by rw [← hFlabel]; exact hβ
    obtain ⟨n, hn⟩ := memW_zero (hlab0 ▸ memW_atPath G.htree hat)
    rw [hn]
    rfl
  have hr1 : G.build.quota p - 1 + 1 = G.build.quota p := by omega
  have hmem : (G.region.labelAt p, G.build.quota p - 1 + 1) ∈ G.play.entries := by
    rw [hr1]; exact hmem0
  refine ⟨G.region.labelAt p, (F.label : Ordinal), G.build.quota p - 1,
    nq.children.length, hmem, ?_, hβ3, hβ0, rfl⟩
  rw [hFlabel, hα]
  exact hβlt

/-- A focus step of the three-tree state strictly decreases the total
Φ, with no legality or exactness hypothesis on the FocusStep's label:
the decrease is a ledger step, and the ledger step does not consult
the label. (The `hT` hypothesis is present only because `stepFocus`
needs it to build the state.) -/
theorem ThreeIterState.stepFocus_totalPhi_decrease_nolabel
    {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound}
    (hp : p ∈ (G.trees t).build.created)
    (hqpos : 0 < (G.trees t).build.quota p)
    (hat : (G.trees t).region.tree.atPath (p ++ [(G.trees t).build.nextSlot p]) = some nq)
    (hFlabel : (F.label : Ordinal) = nq.label) :
    Multiset.IsDershowitzMannaLT
      (G.stepFocus t p F Tp nq Xi Xj hG hT).totalPhi G.totalPhi := by
  have hledger : PlayState.LedgerStep (G.trees t).play
      ((G.trees t).step p F Tp nq Xi Xj).play :=
    IterState.step_ledgerStep_nolabel (hG.1 t) hp hqpos hat hFlabel
  have hdec : Multiset.IsDershowitzMannaLT
      ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees t).play.phi
      (G.trees t).play.phi := by
    rw [ThreeIterState.stepFocus_phi_of_eq]
    exact PlayState.ledgerStep_phi_decrease hledger
  rcases fin_three_eq t with rfl | rfl | rfl
  · have e1 : ((G.stepFocus 0 p F Tp nq Xi Xj hG hT).trees 1).play.phi =
        (G.trees 1).play.phi :=
      ThreeIterState.stepFocus_phi_of_ne G 0 p F Tp nq Xi Xj hG hT 1 (by decide)
    have e2 : ((G.stepFocus 0 p F Tp nq Xi Xj hG hT).trees 2).play.phi =
        (G.trees 2).play.phi :=
      ThreeIterState.stepFocus_phi_of_ne G 0 p F Tp nq Xi Xj hG hT 2 (by decide)
    unfold ThreeIterState.totalPhi
    rw [e1, e2]
    exact dm_add_right (dm_add_right hdec)
  · have e0 : ((G.stepFocus 1 p F Tp nq Xi Xj hG hT).trees 0).play.phi =
        (G.trees 0).play.phi :=
      ThreeIterState.stepFocus_phi_of_ne G 1 p F Tp nq Xi Xj hG hT 0 (by decide)
    have e2 : ((G.stepFocus 1 p F Tp nq Xi Xj hG hT).trees 2).play.phi =
        (G.trees 2).play.phi :=
      ThreeIterState.stepFocus_phi_of_ne G 1 p F Tp nq Xi Xj hG hT 2 (by decide)
    unfold ThreeIterState.totalPhi
    rw [e0, e2]
    exact dm_add_right (dm_add_left hdec)
  · have e0 : ((G.stepFocus 2 p F Tp nq Xi Xj hG hT).trees 0).play.phi =
        (G.trees 0).play.phi :=
      ThreeIterState.stepFocus_phi_of_ne G 2 p F Tp nq Xi Xj hG hT 0 (by decide)
    have e1 : ((G.stepFocus 2 p F Tp nq Xi Xj hG hT).trees 1).play.phi =
        (G.trees 1).play.phi :=
      ThreeIterState.stepFocus_phi_of_ne G 2 p F Tp nq Xi Xj hG hT 1 (by decide)
    unfold ThreeIterState.totalPhi
    rw [e0, e1]
    exact dm_add_left hdec

/-! ### Design record: the replay's measure is label-free; what remains

The step-level replay above is the first proved installment of the
production function, not the function itself. This round (2026-12-08
04:xx) proved the three facts the replay's measure rests on, so the
next round builds on proved ground rather than on the 03:xx record's
open questions:

* **The Φ a step contributes does not depend on the Builder's
  labels.** `stepFocus_totalPhi_indep` / `stepLeaf_totalPhi_indep`:
  the total Φ after a step depends only on the step's tree-side data
  `(G, t, p, F, nq)` — the FocusStep's two `Δ`-labels and the X-sets
  do not occur in the ledger term at all (single-tree level: `rfl`).
  A leaf step's Φ depends only on `(G, t, p)`. So the Φ a replayed
  round contributes is determined without knowing the other game's
  label — the information a single pair play does not carry.

* **The Φ decrease does not consult the label either.**
  `step_ledgerStep_nolabel` / `stepFocus_totalPhi_decrease_nolabel`:
  a focus step's ledger step (hence its strict Φ decrease) follows
  from the tree (child label < parent label, `label_lt_of_mem_children`),
  the build (positive quota) and the table datum (`F.label = nq.label`);
  the FocusStep's legality, exactness and `Δ`-recovery are not used.
  The replay's decrease engine therefore works with whatever label
  the replay fills in.

* **The step position is determined by the state.**
  `step_parent_unique`: two steps from the same state step at the same
  parent position, by uniqueness of the designated position
  (`BuildState.designated_unique`). The replay need not guess where
  the next step goes.

* **The round-to-step assignment in the balanced discipline is proved.**
  `balancedRound_plays_pair` (the parity assignment): in a balanced
  round each pair play grows by exactly two rounds, one from each of
  its two trees, in the order the trees are stepped; the two rounds are
  the PairStep rounds of the two steps on the pair's trees, with the
  round's own middle state `G₂` between them. Table steps are PairSteps
  on the plays they touch (`tableStepAt_pairStep` /
  `stepFocusTableAt_pairStep`) and leave the third play untouched.

What remains for the replay FUNCTION (the production function's
measure), in order:

1. **The replay function itself.** The proved pieces say the measure
   is well-defined once the step's tree-side data `(t, p, F, nq)` is
   fixed — the parity lemma fixes `t` in the balanced discipline, the
   position lemma fixes `p`, the table fixes `F`, the ambient tree
   fixes `nq`. The function itself is still to be built: either a
   skeleton replay (fold the ledger-relevant state — ledgers, builds,
   regions, tables, ambient trees — over the play's Architect rounds,
   which needs no labels at all, using `step_ledgerStep_nolabel` for
   the decrease), or a choice-based replay on `ThreeIterState`
   (fill the unrecorded label by choice; the Φ is well-defined by
   `stepFocus_totalPhi_indep`, but `stepFocus` needs a *legal* `Tp`,
   so the other label must fit the card/freshness/max constraints —
   feasible on real plays, where the true step witnesses it).
2. **Reachability: fake successors are not replayable.** A successor's
   Architect round carries an arbitrary `Δ`; if the other game's
   prescribed card does not fit between the bound and `max' Δ`, no
   legal step produces that round, so a choice-based replay stays in
   place and `hsucc` fails for that successor. The induction as stated
   needs `hsucc` at successors of *arbitrary* positions, so the
   induction must be restricted to reachable positions (the thesis's
   induction is over positions of the game, not arbitrary round lists)
   or the replay must take the whole triple of plays. This is a design
   decision for the next round, not a gap to paper over.
3. **The general discipline needs switch points (R-osc).** Outside the
   balanced discipline the tree a round belongs to is determined by
   the play's switch points (thesis: switch when the just-labelled
   node has `α = 0` and lies in `G`), which needs the `Δ`-to-`α`
   recovery. The parity lemma covers the balanced discipline only.

* **The play-level measure needs a replay FUNCTION, not a relation**
  (03:xx record, unchanged): defining `lt q p` by "there are states
  `G, G'` with `G.plays k = p`, `G'.plays k = q` and `G'.totalPhi`
  Dershowitz–Manna below `G.totalPhi`" is NOT well-founded
  (witness-switching). The measure must be a function of the play —
  the replay function — and `lt` its inverse image under `totalPhi`.
-/

end Replay

section ReplayChain

/-- A replay chain over a pair play's step rounds: the three-tree state
`G` advances to `G'` by replaying the rounds of `q` on pair `k`, one
`PairStep` per round, in order. This is the relation-level replay:
the step-level bookkeeping (`PairStep`) folded over a whole play.
Silent rounds are NOT steps, so they do not appear in a chain's
index: a chain's index is the play's sequence of step rounds (focus
and leaf rounds), and the connection to game plays (which interleave
silent rounds) is the reachability layer's business, not the chain's
(see the design record below). -/
inductive ReplayChain (k : Fin 3) : ThreeIterState → ThreeIterState → GamePlay → Prop where
  | nil (G : ThreeIterState) : ReplayChain k G G []
  | snoc {G G' G'' : ThreeIterState} {q : GamePlay} {r : GameRound}
      (h : ReplayChain k G G' q) (hs : PairStep k G' G'' r) :
      ReplayChain k G G'' (q ++ [r])

/-- A replay chain records exactly the rounds it steps: the final
state's pair play is the initial state's plus the chain's rounds. -/
theorem replayChain_plays {k : Fin 3} {G G' : ThreeIterState} {q : GamePlay}
    (h : ReplayChain k G G' q) : G'.plays k = G.plays k ++ q := by
  induction h with
  | nil => simp
  | snoc h hs ih =>
    rw [pairStep_plays hs, ih, List.append_assoc]

/-- Along a replay chain the total Φ never increases: it is unchanged
by the empty chain and strictly decreases at every step. -/
theorem replayChain_totalPhi_le {k : Fin 3} {G G' : ThreeIterState} {q : GamePlay}
    (h : ReplayChain k G G' q) :
    G'.totalPhi = G.totalPhi ∨
      Multiset.IsDershowitzMannaLT G'.totalPhi G.totalPhi := by
  induction h with
  | nil => exact Or.inl rfl
  | snoc h hs ih =>
    have hstep := pairStep_totalPhi_decrease hs
    rcases ih with heq | hlt
    · rw [← heq]; exact Or.inr hstep
    · exact Or.inr (hstep.trans hlt)

/-- A nonempty replay chain strictly decreases the total Φ: every
step is a strict Dershowitz–Manna decrease. -/
theorem replayChain_totalPhi_lt {k : Fin 3} {G G' : ThreeIterState} {q : GamePlay}
    (h : ReplayChain k G G' q) : q ≠ [] →
    Multiset.IsDershowitzMannaLT G'.totalPhi G.totalPhi := by
  induction h with
  | nil => intro hcon; exact absurd rfl hcon
  | snoc h hs ih =>
    intro _
    have hstep := pairStep_totalPhi_decrease hs
    rcases replayChain_totalPhi_le h with heq | hlt
    · rw [← heq]; exact hstep
    · exact hstep.trans hlt

/-- A single replay step is a replay chain over its round. -/
theorem replayChain_single {k : Fin 3} {G G' : ThreeIterState} {r : GameRound}
    (h : PairStep k G G' r) : ReplayChain k G G' [r] := by
  simpa using ReplayChain.snoc (ReplayChain.nil G) h

/-- Replay chains compose: a chain over `p` followed by a chain over
`q` is a chain over `p ++ q`. -/
theorem replayChain_append {k : Fin 3} {G G' G'' : ThreeIterState}
    {p q : GamePlay}
    (h₁ : ReplayChain k G G' p) (h₂ : ReplayChain k G' G'' q) :
    ReplayChain k G G'' (p ++ q) := by
  revert h₁
  induction h₂ with
  | nil =>
    intro h₁
    simpa using h₁
  | snoc h hs ih =>
    intro h₁
    rw [← List.append_assoc]
    exact ReplayChain.snoc (ih h₁) hs

/-- Inversion for a chain over a snoc play: the last step peels off,
leaving a chain over the prefix. -/
theorem replayChain_snoc_inv {k : Fin 3} {G G'' : ThreeIterState} {s : GamePlay}
    (h : ReplayChain k G G'' s) :
    ∀ q r, s = q ++ [r] → ∃ G', ReplayChain k G G' q ∧ PairStep k G' G'' r := by
  induction h with
  | nil =>
    intro q r hs
    cases q with
    | nil => simp at hs
    | cons a q => simp at hs
  | snoc h hs _ih =>
    intro q r heq
    obtain ⟨hseq, hreq⟩ := List.append_inj heq (by
      have h1 := congrArg List.length heq
      simp only [List.length_append, List.length_singleton] at h1
      omega)
    have hr := List.singleton_inj.mp hreq
    subst hseq
    subst hr
    exact ⟨_, h, hs⟩

/-- A replay chain over a concatenated play splits at the
concatenation point: the chain over `p ++ q` is a chain over `p`
followed by a chain over `q`. (The restriction a successor's chain
needs: the chain over a successor's step rounds restricts to the
chain over the prefix's.) -/
theorem replayChain_of_append {k : Fin 3} {G G'' : ThreeIterState} {p q : GamePlay}
    (h : ReplayChain k G G'' (p ++ q)) :
    ∃ G', ReplayChain k G G' p ∧ ReplayChain k G' G'' q := by
  induction q using List.reverseRecOn generalizing G'' with
  | nil =>
    exact ⟨G'', by simpa using h, ReplayChain.nil G''⟩
  | append_singleton q r ih =>
    rw [← List.append_assoc] at h
    obtain ⟨G₁, h₁, hs⟩ := replayChain_snoc_inv h _ _ rfl
    obtain ⟨G₂, h₂, h₃⟩ := ih h₁
    exact ⟨G₂, h₂, ReplayChain.snoc h₃ hs⟩

/-! ### Design record: replay chains are the relation-level replay;
the function-level replay and the reachability restriction

This round (2026-12-08 05:xx) proved the replay's measure theory at
the relation level: along any chain of `PairStep`s the total Φ never
increases, and a nonempty chain strictly decreases it. What remains
for the replay FUNCTION (the production function's measure), in order:

* **Design decision (this round, settled): the induction is restricted
  to reachable positions.** A successor's Architect round carries an
  arbitrary `Δ` (04:xx record: fake successors are not replayable),
  so `hsucc` cannot hold at successors of arbitrary positions. The
  thesis's induction is over positions of the game, not arbitrary
  round lists, so the restriction is faithful, not a weakening. The
  restriction is to be defined inductively on game plays — `[]` is
  reachable; `extendSilent p s` is reachable when `p` is; `p ++ [r]`
  is reachable when `p` is reachable at state `G'` and `r` is a
  `PairStep` round from `G'`. Fake successors are then excluded by
  construction (no `PairStep` witnesses them), never by assumption.
  Silent rounds enter reachability only through `extendSilent`, never
  through a filter: a round with the silent shape (`movesArch =
  false`, `d = 0`, `gSucc = false`, singleton `Δ`) is definitionally
  a leaf round too, so no shape predicate can tell them apart — the
  construction history is the only disambiguation. The restricted
  position induction (threading reachability through
  `determinedAt_of_position_induction`) is the next assembly step
  after the replay function.

* **The measure function still needs a canonical tree-choice rule.**
  Chains over the same play can end at different states: at each
  round the step may be taken on either of the pair's two trees, and
  the endpoint Φ depends on the choices made (the step's Φ-effect is
  determined by the tree-side data, but different trees have
  different ledgers). So `replayPhi` cannot be "the Φ of some chain";
  it must be the Φ of the chain selected by a deterministic rule.
  Candidates: a canonical balanced-round stepping order (step trees
  in order `0, 1, 2` — a strengthening of `BalancedRound`, whose
  order is currently arbitrary, so this needs a `CanonicalBalancedRound`
  refinement and a proof that the canonical order loses nothing), or
  the triple replay (the replay takes all three pair plays at once,
  so the tree of each round is read off the synchronized triple).
  The parity lemma (`balancedRound_plays_pair`) pins the tree only
  once the round's stepping order is fixed. This is the next design
  point after reachability; it is NOT settled by the chain API.

* **The balanced-round-to-chain gap is open.** Extracting a chain
  over `[ra, rb]` from a balanced round needs the middle step to
  commute past the non-touching step: the `rb` step is given at the
  state after the non-touching step, but the chain needs it at the
  state before. The step's legality at the earlier state needs
  bound-monotonicity of `FocusStep.IsLegal` and `Exact` (the earlier
  bound is smaller, so freshness and `B < commonMax` only get
  easier) — plausible, unproved. Until that commutation is proved,
  balanced rounds do not directly yield chains.

* **What the chain API already gives the function-level replay.**
  However the replay function is built (skeleton fold over the
  ledger state, or choice-based fold over `ThreeIterState`), its
  honesty proof shows the fold follows a chain, and then
  `replayChain_plays` (the replayed state's plays are exactly the
  folded rounds), `replayChain_totalPhi_lt` (strict decrease per
  nonempty chain) and `replayChain_of_append` (restriction to a
  prefix) are the lemmas that turn honesty into the measure
  decrease `hsucc` needs.
-/

end ReplayChain

section Reachability

/-- A play with silent rounds inserted: `SilentInsert q p` says `p` is
obtained from `q` by inserting silent rounds (in any positions, any
number). Every round of `q` is treated as a step round — in particular
a silent-shaped round of `q` is a leaf round, not an inserted silent
round; only the construction history tells them apart (a silent round
is definitionally a leaf round: `silentRound n` and `leafRound n`
agree in all four fields, so no shape predicate can separate them).
This is the relation the reachability layer uses to say "the state's
pair play is the step-round subsequence of the game play". -/
inductive SilentInsert : GamePlay → GamePlay → Prop where
  | nil : SilentInsert [] []
  | cons {r : GameRound} {q p : GamePlay} :
      SilentInsert q p → SilentInsert (r :: q) (r :: p)
  | silent {n : ℕ} {q p : GamePlay} :
      SilentInsert q p → SilentInsert q (silentRound n :: p)

/-- Inserting nothing: a play is itself with no silent rounds inserted. -/
theorem silentInsert_refl (q : GamePlay) : SilentInsert q q := by
  induction q with
  | nil => exact SilentInsert.nil
  | cons r q ih => exact SilentInsert.cons ih

/-- Appending one silent round at the end preserves the insertion
relation: silent rounds may be appended after the last step round —
this is how `extendSilent` grows a play. -/
theorem silentInsert_append_silentRound {q p : GamePlay} {n : ℕ}
    (h : SilentInsert q p) : SilentInsert q (p ++ [silentRound n]) := by
  induction h with
  | nil => exact SilentInsert.silent SilentInsert.nil
  | cons h ih => exact SilentInsert.cons ih
  | silent h ih => exact SilentInsert.silent ih

/-- A list of silent rounds alone is an insertion into the empty play. -/
theorem silentInsert_nil_of_all_silent {L : GamePlay}
    (hL : ∀ r ∈ L, ∃ n, r = silentRound n) : SilentInsert [] L := by
  induction L with
  | nil => exact SilentInsert.nil
  | cons r L ih =>
    obtain ⟨n, rfl⟩ := hL r List.mem_cons_self
    exact SilentInsert.silent
      (ih (fun r' hr' => hL r' (List.mem_cons_of_mem _ hr')))

/-- Appending a whole list of silent rounds at the end preserves the
insertion relation. -/
theorem silentInsert_append_silentList {q p : GamePlay} {L : GamePlay}
    (hL : ∀ r ∈ L, ∃ n, r = silentRound n) (h : SilentInsert q p) :
    SilentInsert q (p ++ L) := by
  induction h with
  | nil => exact silentInsert_nil_of_all_silent hL
  | cons h ih => exact SilentInsert.cons ih
  | silent h ih => exact SilentInsert.silent ih

/-- A silent extension preserves the insertion relation: the rounds
`extendSilent` appends are exactly silent rounds. -/
theorem silentInsert_extendSilent {q p : GamePlay} {s : Finset ℕ}
    (h : SilentInsert q p) : SilentInsert q (extendSilent p s) := by
  show SilentInsert q (p ++ (s.sort (· ≤ ·)).map silentRound)
  refine silentInsert_append_silentList ?_ h
  intro r hr
  obtain ⟨n, -, hfn⟩ := List.mem_map.mp hr
  exact ⟨n, hfn.symm⟩

/-- Insertion is preserved by appending on both sides: two insertions
concatenate to an insertion of the concatenated plays. -/
theorem silentInsert_append {q₁ p₁ q₂ p₂ : GamePlay}
    (h₁ : SilentInsert q₁ p₁) (h₂ : SilentInsert q₂ p₂) :
    SilentInsert (q₁ ++ q₂) (p₁ ++ p₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons h ih => exact SilentInsert.cons ih
  | silent h ih => exact SilentInsert.silent ih

/-- A reachable position on pair `k` at state `G`: the position `p`
actually occurs in the three-tree game — it is built from the empty
play by silent extensions (which do not change the state) and by real
steps (`PairStep`s, which advance the state). The state is carried
along because a silent extension breaks the identity "the state's
pair play is the position": after `extendSilent p s` the state's play
is still the step rounds of `p`, not the extended play. So
reachability is a relation between a state and a play, not a predicate
on plays alone: `[]` is reachable at any state with an empty pair
play; a silent extension keeps the state; a step advances the state
by the `PairStep` that produces the appended round. A fake successor
— a reply round whose `Δ` no step produces — has no `PairStep`
witness and is therefore unreachable by construction, never by
assumption. This is the restriction the position induction needs (see
the design record below): the induction's `hsucc` is only required at
reachable successors. -/
inductive PlayReachable (k : Fin 3) : ThreeIterState → GamePlay → Prop where
  | nil (G : ThreeIterState) : G.plays k = [] → PlayReachable k G []
  | silent {G : ThreeIterState} {p : GamePlay} (s : Finset ℕ) :
      PlayReachable k G p → PlayReachable k G (extendSilent p s)
  | step {G G' : ThreeIterState} {p : GamePlay} (r : GameRound) :
      PlayReachable k G p → PairStep k G G' r → PlayReachable k G' (p ++ [r])

/-- Chain extraction: a reachable position's step rounds form a replay
chain from a state with an empty pair play to the position's state,
and the position is that chain's rounds with silent rounds inserted.
This is the bridge from reachability to the chain API: everything a
chain gives (the play identity, the Φ measure) is available at every
reachable position. -/
theorem playReachable_chain {k : Fin 3} {G : ThreeIterState} {p : GamePlay}
    (h : PlayReachable k G p) :
    ∃ G₀ q, G₀.plays k = [] ∧ ReplayChain k G₀ G q ∧ SilentInsert q p := by
  induction h with
  | nil G hG => exact ⟨G, [], hG, ReplayChain.nil G, SilentInsert.nil⟩
  | silent s h ih =>
    obtain ⟨G₀, q, hG₀, hchain, hins⟩ := ih
    exact ⟨G₀, q, hG₀, hchain, silentInsert_extendSilent hins⟩
  | step r h hs ih =>
    obtain ⟨G₀, q, hG₀, hchain, hins⟩ := ih
    exact ⟨G₀, q ++ [r], hG₀, ReplayChain.snoc hchain hs,
      silentInsert_append hins (silentInsert_refl [r])⟩

/-- The state's pair play is exactly the step-round subsequence of a
reachable position: the position is the state's play with silent
rounds inserted. -/
theorem playReachable_plays {k : Fin 3} {G : ThreeIterState} {p : GamePlay}
    (h : PlayReachable k G p) : SilentInsert (G.plays k) p := by
  obtain ⟨G₀, q, hG₀, hchain, hins⟩ := playReachable_chain h
  have hplays : G.plays k = q := by
    have hch := replayChain_plays hchain
    rw [hG₀] at hch
    simpa using hch
  rw [hplays]
  exact hins

/-- The Φ measure at a reachable position: from an empty-play start
the total Φ never increases — it is unchanged on the empty chain and
strictly decreases once the position contains a step round (see
`replayChain_totalPhi_le` / `replayChain_totalPhi_lt`). This is the
relation-level measure content the restricted position induction
consumes; anchoring it at the initial state (rather than an arbitrary
empty-play state) is the replay function's job. -/
theorem playReachable_totalPhi_le {k : Fin 3} {G : ThreeIterState} {p : GamePlay}
    (h : PlayReachable k G p) :
    ∃ G₀ : ThreeIterState, G₀.plays k = [] ∧
      (G.totalPhi = G₀.totalPhi ∨
        Multiset.IsDershowitzMannaLT G.totalPhi G₀.totalPhi) := by
  obtain ⟨G₀, q, hG₀, hchain, _⟩ := playReachable_chain h
  exact ⟨G₀, hG₀, replayChain_totalPhi_le hchain⟩

/-- The induction's start: the empty position is reachable at the
initial three-tree state (whose pair plays are empty). -/
theorem playReachable_nil_initial (T₁ T₂ T₃ : WTree.{0})
    (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund)
    (hT₁ : MemW fund 3 T₁) (hT₂ : MemW fund 3 T₂) (hT₃ : MemW fund 3 T₃)
    (tab₁ tab₂ tab₃ : DataTable)
    (hdata₁ : ∀ q n, T₁.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₁ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₂ : ∀ q n, T₂.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₂ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (hdata₃ : ∀ q n, T₃.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab₃ q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    (k : Fin 3) :
    PlayReachable k
      (ThreeIterState.initial T₁ T₂ T₃ fund hfund hT₁ hT₂ hT₃ tab₁ tab₂ tab₃
        hdata₁ hdata₂ hdata₃) [] :=
  PlayReachable.nil _
    (ThreeIterState.initial_plays_empty T₁ T₂ T₃ fund hfund hT₁ hT₂ hT₃
      tab₁ tab₂ tab₃ hdata₁ hdata₂ hdata₃ k)

/-! ### Design record: reachability is defined; the replay function and
the restricted induction are next

This round (2026-12-08 06:xx) defined the reachability restriction
the 05:xx round settled: `PlayReachable` (inductive, state-indexed)
plus the `SilentInsert` relation and the chain-extraction API
(`playReachable_chain`, `playReachable_plays`,
`playReachable_totalPhi_le`, `playReachable_nil_initial`). What this
buys, and what it does not yet buy:

* **Why state-indexed.** A play-only predicate cannot compose a step
  after a silent extension: the step constructor needs the state's
  pair play to be the position, but after `extendSilent p s` the
  state's play is `p`'s step rounds, not the extended play. Carrying
  the state in the predicate keeps the invariant "the state's play is
  the position's step rounds" (proved as `playReachable_plays`) by
  construction at every step.
* **Why no filter.** Silent rounds enter reachability only through
  `extendSilent`, never through a shape test on the play: a
  silent-shaped round in a play is a leaf round (a real step), and
  only the construction history says which inserted rounds are
  silent. `SilentInsert` is that history, stated as a relation.
* **What the extraction gives the restricted induction.** Every
  reachable position carries a chain from an empty-play state, so its
  Φ is comparable to an empty-play start and strictly drops across
  any nonempty step-round block. The restricted induction still has
  to be built: thread `PlayReachable` through
  `determinedAt_of_position_induction` so that `hsucc` is required
  only at reachable successors and the induction hypothesis is
  consumed only at reachable positions. That assembly step comes
  after the replay function, which must supply the canonical state
  for each reachable position.
* **The tree-selection rule is still the open design point** (05:xx
  record, unchanged): chains over one play can end at different
  states, so the replay FUNCTION needs a deterministic tree-choice
  rule — canonical balanced-round stepping order (trees `0, 1, 2`,
  a `CanonicalBalancedRound` refinement of `BalancedRound` plus a
  no-loss proof) or the triple replay (all three pair plays at once,
  the tree read off the synchronized triple). The parity lemma
  (`balancedRound_plays_pair`) pins the tree only once the stepping
  order is fixed.
* **The balanced-round-to-chain gap is still open** (05:xx record,
  unchanged): extracting a chain from a balanced round needs the
  middle step to commute past the non-touching step, i.e.
  bound-monotonicity of `FocusStep.IsLegal` and `Exact`.
-/

end Reachability

section RoundToChain

/-! ### The balanced-round-to-chain exchange

A balanced round appends two rounds to every pair play
(`balancedRound_plays_pair`), but its three steps do not come in
chain order for every pair: for the pair touched by the first and
third steps, the second step's round sits between them in the wrong
state, and for the pair touched by the second and third steps, both
steps sit one state too late. Extracting a `ReplayChain` from a
balanced round therefore needs to *pull a step back* across another
tree's step: a focus step legal at the later state is legal at the
earlier state, with the same round.

The pullback rests on three facts, proved below:

* **Bound monotonicity** (`FocusStep.isLegal_mono` /
  `FocusStep.exact_mono`): legality and exactness only ever demand
  strict lower bounds on the bound, so they survive moving to an
  earlier (smaller-bound) state.
* **Step transfer** (`IterState.step_transfer`): a single-tree step's
  conditions mention only the build, the tab, the region, the
  fundamental sequence and the bound — a synchronisation changes
  none of the first four and only raises the bound — so a step at a
  synchronised tree is a step at the original tree.
* **Step-value recovery** (`IterState.step_eq_recover`): the step
  function records its data in the state it produces (the new node
  in the build, the label in the region and in the strong play's
  nodes), so two step values that agree determine the same parent,
  label, position and `X`-sets.

One genuine hypothesis remains, and it is isolated as
`SigmaGenTable.MatchedAt`: the tree tab is the replay's oracle for
the step data, while the round to be reproduced is σ's, so the pullback
needs the tree tab's datum at the designated position to agree with
every σ-generated datum in the two moves, the two demands and the two
`G`-successor flags. That is the σ-matching condition, discharged by
(R-σ) from schedule-consistency (`matchedAt_of_scheduleConsistentAt`;
the BoundRespecting route is refuted) — it is not provable from a bare
`BalancedRound`, and it is stated here rather than smuggled in. -/

/-- Legality of a focus step is antitone in the bound: a step legal
above `B` is legal above any smaller bound — the only
bound-mentioning conditions are strict lower bounds (`B < commonMax`,
freshness), which only get easier. -/
theorem FocusStep.isLegal_mono {S : FocusStep} {B B' : ℕ}
    (h : S.IsLegal B) (hle : B' ≤ B) : S.IsLegal B' := by
  obtain ⟨hcI, hcJ, hmax, hfI, hfJ, hsep, hφi, hφim, hφj, hφjm⟩ := h
  exact ⟨hcI, hcJ, lt_of_le_of_lt hle hmax,
    fun x hx hxm => lt_of_le_of_lt hle (hfI x hx hxm),
    fun x hx hxm => lt_of_le_of_lt hle (hfJ x hx hxm),
    hsep, hφi, hφim, hφj, hφjm⟩

/-- Exactness of a focus step is antitone in the bound, for the same
reason: only the freshness conditions mention the bound. -/
theorem FocusStep.exact_mono {S : FocusStep} {B B' : ℕ}
    (h : S.Exact B) (hle : B' ≤ B) : S.Exact B' := by
  obtain ⟨hφi, hφj, hfI, hfJ⟩ := h
  exact ⟨hφi, hφj,
    fun x hx hxm => lt_of_le_of_lt hle (hfI x hx hxm),
    fun x hx hxm => lt_of_le_of_lt hle (hfJ x hx hxm)⟩

/-- A single-tree focus step transfers across states that agree on
the build, the tab, the region and the fundamental sequence, when
the target's bound is no larger: every condition of `IterState.Step`
is about one of those components, and legality/exactness are
antitone in the bound. The step's data is taken as given, so no
inversion of the step existential is needed here. -/
theorem IterState.step_transfer {G₁ G₂ : IterState}
    (hbuild : G₁.build = G₂.build) (htab : G₁.tab = G₂.tab)
    (hregion : G₁.region = G₂.region) (hfund : G₁.fund = G₂.fund)
    (hbound : G₁.strong.bound ≤ G₂.strong.bound)
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    (hp : p ∈ G₂.build.created) (hqpos : 0 < G₂.build.quota p)
    (hdes : G₂.build.IsDesignated (p ++ [G₂.build.nextSlot p]))
    (htabF : G₂.tab (p ++ [G₂.build.nextSlot p]) = some F) (hlegal : F.Legal)
    (hat : G₂.region.tree.atPath (p ++ [G₂.build.nextSlot p]) = some nq)
    (hne : nq.label ≠ 0) (hpos : F.pos.1 = nq) (hdata : Tp.data = F)
    (hlegalB : Tp.IsLegal G₂.strong.bound) (hexactB : Tp.Exact G₂.strong.bound)
    (hΔi : (↑Tp.label.Δi : Set ℕ) = deltaLabel G₂.fund Xi nq)
    (hΔj : (↑Tp.label.Δj : Set ℕ) = deltaLabel G₂.fund Xj nq) :
    IterState.Step G₁ (G₁.step p F Tp nq Xi Xj) := by
  refine ⟨p, F, Tp, nq, Xi, Xj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, rfl⟩
  · rw [hbuild]; exact hp
  · rw [hbuild]; exact hqpos
  · rw [hbuild]; exact hdes
  · rw [hbuild, htab]; exact htabF
  · exact hlegal
  · rw [hbuild, hregion]; exact hat
  · exact hne
  · exact hpos
  · exact hdata
  · exact FocusStep.isLegal_mono hlegalB hbound
  · exact FocusStep.exact_mono hexactB hbound
  · rw [hfund]; exact hΔi
  · rw [hfund]; exact hΔj

/-- What a step value records of its data: two step values that agree
determine the same parent position, the same step label, the same
focus position, the same `X`-sets, and the same number of children
of the stepped node. The build records the new node (its freshness
forces the parent positions to agree); the region records the label
and the `X`-sets (evaluating the updates at the new node); the strong
play's nodes record the focus position and the label; the build's
quota at the new node records the child count. The moves, the
`φ`-maps and the node itself are *not* recorded — the round's moves
have to be matched by hypothesis (`MatchedAt`), not recovered here. -/
theorem IterState.step_eq_recover {X : IterState} {p p' : List ℕ}
    {F F' : FocusData} {Tp Tp' : FocusStep} {nq nq' : WTree.{0}}
    {Xi Xj Xi' Xj' : Finset ℕ}
    (h : X.step p F Tp nq Xi Xj = X.step p' F' Tp' nq' Xi' Xj') :
    p = p' ∧ Tp.label = Tp'.label ∧ Tp.data.pos.1 = Tp'.data.pos.1 ∧
      Xi = Xi' ∧ Xj = Xj' ∧ nq.children.length = nq'.children.length := by
  have hcreated : insert (p ++ [X.build.nextSlot p]) X.build.created =
      insert (p' ++ [X.build.nextSlot p']) X.build.created :=
    congrArg (fun S : IterState => S.build.created) h
  have hqq : p ++ [X.build.nextSlot p] = p' ++ [X.build.nextSlot p'] := by
    have hmem : p ++ [X.build.nextSlot p] ∈
        insert (p' ++ [X.build.nextSlot p']) X.build.created := by
      rw [← hcreated]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h | h
    · exact h
    · exact absurd h (X.build.nextSlot_not_mem p)
  have hpp : p = p' := List.append_singleton_inj_left hqq
  have hpos : Tp.data.pos.1 = Tp'.data.pos.1 ∧ Tp.label = Tp'.label := by
    have e : X.strong.play.nodes ++ [(Tp.data.pos.1, Tp.label)] =
        X.strong.play.nodes ++ [(Tp'.data.pos.1, Tp'.label)] :=
      congrArg (fun S : IterState => S.strong.play.nodes) h
    have e2 := (List.append_inj e rfl).2
    have e3 := List.singleton_inj.mp e2
    exact ⟨(Prod.mk.inj e3).1, (Prod.mk.inj e3).2⟩
  have hXi : Xi = Xi' := by
    have e : Function.update X.region.Xi (p ++ [X.build.nextSlot p]) Xi
        (p ++ [X.build.nextSlot p]) =
        Function.update X.region.Xi (p' ++ [X.build.nextSlot p']) Xi'
        (p ++ [X.build.nextSlot p]) :=
      congrArg (fun S : IterState => S.region.Xi (p ++ [X.build.nextSlot p])) h
    rw [hqq] at e
    simp only [Function.update_self] at e
    exact e
  have hXj : Xj = Xj' := by
    have e : Function.update X.region.Xj (p ++ [X.build.nextSlot p]) Xj
        (p ++ [X.build.nextSlot p]) =
        Function.update X.region.Xj (p' ++ [X.build.nextSlot p']) Xj'
        (p ++ [X.build.nextSlot p]) :=
      congrArg (fun S : IterState => S.region.Xj (p ++ [X.build.nextSlot p])) h
    rw [hqq] at e
    simp only [Function.update_self] at e
    exact e
  have hchild : nq.children.length = nq'.children.length := by
    have hquotafun : (X.build.create p (p ++ [X.build.nextSlot p])
        nq.children.length).quota =
        (X.build.create p' (p' ++ [X.build.nextSlot p'])
          nq'.children.length).quota :=
      congrArg (fun S : IterState => S.build.quota) h
    have e1 := congrFun hquotafun (p ++ [X.build.nextSlot p])
    rw [BuildState.create_quota_new] at e1
    rw [hqq] at e1
    rw [BuildState.create_quota_new] at e1
    exact e1
  exact ⟨hpp, hpos.2, hpos.1, hXi, hXj, hchild⟩

/-- A focus step at tree `t` leaves the other trees' builds untouched:
only the stepping tree's `build` changes (`syncTwoRounds` touches
`play`/`strong` only). -/
theorem ThreeIterState.stepFocus_trees_build_of_ne {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound} {i : Fin 3} (hi : i ≠ t) :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).build = (G.trees i).build := by
  simp only [ThreeIterState.stepFocus, ThreeIterState.stepFocusTrees, hi, if_false,
    IterState.syncTwoRounds]

/-- A focus step at tree `t` leaves the other trees' tabs untouched. -/
theorem ThreeIterState.stepFocus_trees_tab_of_ne {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound} {i : Fin 3} (hi : i ≠ t) :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).tab = (G.trees i).tab := by
  simp only [ThreeIterState.stepFocus, ThreeIterState.stepFocusTrees, hi, if_false,
    IterState.syncTwoRounds]

/-- A focus step at tree `t` leaves the other trees' regions untouched. -/
theorem ThreeIterState.stepFocus_trees_region_of_ne {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound} {i : Fin 3} (hi : i ≠ t) :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).region = (G.trees i).region := by
  simp only [ThreeIterState.stepFocus, ThreeIterState.stepFocusTrees, hi, if_false,
    IterState.syncTwoRounds]

/-- The other trees' bounds after a focus step: the synchronisation
raises the bound to `max G.bound commonMax`. -/
theorem ThreeIterState.stepFocus_trees_bound_of_ne {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound} {i : Fin 3} (hi : i ≠ t) :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).strong.bound =
      max G.bound Tp.label.commonMax := by
  show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).strong.bound = _
  simp only [ThreeIterState.stepFocusTrees, hi, if_false]
  rw [IterState.syncTwoRounds_bound, FocusStep.roundI_max', FocusStep.roundJ_max',
    max_self]

/-- A focus step at tree `t` can only raise the other trees' bounds. -/
theorem ThreeIterState.stepFocus_other_bound_le {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound} {i : Fin 3} (hi : i ≠ t) :
    (G.trees i).strong.bound ≤
      ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).strong.bound := by
  rw [ThreeIterState.stepFocus_trees_bound_of_ne hi, ThreeIterState.bound_eq]
  exact Nat.le_max_left _ _

/-- A focus step can only raise the global bound. -/
theorem ThreeIterState.stepFocus_bound_le {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound} :
    G.bound ≤ (G.stepFocus t p F Tp nq Xi Xj hG hT).bound := by
  rw [ThreeIterState.stepFocus_bound]
  exact Nat.le_max_left _ _

/-- A leaf step at tree `t` leaves the other trees' builds untouched. -/
theorem ThreeIterState.stepLeaf_trees_build_of_ne {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n} {i : Fin 3} (hi : i ≠ t) :
    ((G.stepLeaf t p n nq hG hfresh).trees i).build = (G.trees i).build := by
  simp only [ThreeIterState.stepLeaf, ThreeIterState.stepLeafTrees, hi, if_false,
    IterState.syncTwoRounds]

/-- A leaf step at tree `t` leaves the other trees' tabs untouched. -/
theorem ThreeIterState.stepLeaf_trees_tab_of_ne {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n} {i : Fin 3} (hi : i ≠ t) :
    ((G.stepLeaf t p n nq hG hfresh).trees i).tab = (G.trees i).tab := by
  simp only [ThreeIterState.stepLeaf, ThreeIterState.stepLeafTrees, hi, if_false,
    IterState.syncTwoRounds]

/-- A leaf step at tree `t` leaves the other trees' regions untouched. -/
theorem ThreeIterState.stepLeaf_trees_region_of_ne {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n} {i : Fin 3} (hi : i ≠ t) :
    ((G.stepLeaf t p n nq hG hfresh).trees i).region = (G.trees i).region := by
  simp only [ThreeIterState.stepLeaf, ThreeIterState.stepLeafTrees, hi, if_false,
    IterState.syncTwoRounds]

/-- The other trees' bounds after a leaf step: the synchronisation
raises the bound to `max G.bound n`. -/
theorem ThreeIterState.stepLeaf_trees_bound_of_ne {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n} {i : Fin 3} (hi : i ≠ t) :
    ((G.stepLeaf t p n nq hG hfresh).trees i).strong.bound = max G.bound n := by
  show (G.stepLeafTrees t p n nq hG hfresh i).strong.bound = _
  simp only [ThreeIterState.stepLeafTrees, hi, if_false]
  rw [IterState.syncTwoRounds_bound, leafRound_max', max_self]

/-- A leaf step at tree `t` can only raise the other trees' bounds. -/
theorem ThreeIterState.stepLeaf_other_bound_le {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n} {i : Fin 3} (hi : i ≠ t) :
    (G.trees i).strong.bound ≤
      ((G.stepLeaf t p n nq hG hfresh).trees i).strong.bound := by
  rw [ThreeIterState.stepLeaf_trees_bound_of_ne hi, ThreeIterState.bound_eq]
  exact Nat.le_max_left _ _

/-- A leaf step can only raise the global bound. -/
theorem ThreeIterState.stepLeaf_bound_le {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n} :
    G.bound ≤ (G.stepLeaf t p n nq hG hfresh).bound := by
  rw [ThreeIterState.stepLeaf_bound]
  exact Nat.le_max_left _ _

/-- The σ-matching condition at one tree of one state: the tree tab's
datum at the designated position agrees with every σ-generated datum
in the two moves, the two demands and the two `G`-successor flags.
The replay's pullback needs exactly this: the tree tab is the replay's
oracle for the step data, while the round to be reproduced is σ's.
(R-σ) discharges this from schedule-consistency
(`matchedAt_of_scheduleConsistentAt`), not from a bound-respecting σ:
the BoundRespecting route is refuted (`SigmaMatchingObstruction`), and
`MatchedAt` even fails at the initial state for every σ
(`not_matchedAt_initial`). It is not provable from a bare
`BalancedRound`, so it is stated here as the interface between
(R-dich) and (R-σ). -/
def SigmaGenTable.MatchedAt (T : SigmaGenTable) (S : ThreeIterState) (t : Fin 3) :
    Prop :=
  ∀ (q : List ℕ) (F' : FocusData),
    (S.trees t).build.IsDesignated q → (S.trees t).tab q = some F' →
    ∀ (q₂ : List ℕ) (F : FocusData), T.genData S t q₂ = some F →
      F'.moves₁ = F.moves₁ ∧ F'.d₁ = F.d₁ ∧ F'.gSucc₁ = F.gSucc₁ ∧
      F'.moves₂ = F.moves₂ ∧ F'.d₂ = F.d₂ ∧ F'.gSucc₂ = F.gSucc₂

/-- Pull a focus step back across another tree's step. Given a focus
step at tree `t₃` in state `S` (with its data `F`, its legality and
its round `r`), and an earlier state `S₀` whose tree `t₃` agrees with
`S`'s on the build, the tab, the region and the fundamental sequence
and has no larger bound, there is a focus step at `t₃` in `S₀` with
the same round `r` — built with the *tree tab's* datum, whose
σ-agreement is supplied by `MatchedAt`. The returned step's label
agrees with the original's, so a second pullback across the same
tree can bound its synchronisation by the same `commonMax`. -/
theorem pairStep_pullback {k : Fin 3} {S₀ S : ThreeIterState} {t₃ : Fin 3}
    {Tb : SigmaGenTable}
    (hG₀ : S₀.ThreeInv)
    (hbuild : (S₀.trees t₃).build = (S.trees t₃).build)
    (htab : (S₀.trees t₃).tab = (S.trees t₃).tab)
    (hregion : (S₀.trees t₃).region = (S.trees t₃).region)
    (hfund : (S₀.trees t₃).fund = (S.trees t₃).fund)
    (hbound : (S₀.trees t₃).strong.bound ≤ (S.trees t₃).strong.bound)
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hT₃ : Tp.IsLegal S.bound}
    (hdata : Tp.data = F)
    (hstep : IterState.Step (S.trees t₃) ((S.trees t₃).step p F Tp nq Xi Xj))
    {r : GameRound}
    (hk : (k = treeGamePair t₃ 0 ∧ r = Tp.roundI hT₃) ∨
      (k = treeGamePair t₃ 1 ∧ r = Tp.roundJ hT₃))
    {q₃ : List ℕ} (hgen : Tb.genData S t₃ q₃ = some F)
    (hmatch : SigmaGenTable.MatchedAt Tb S t₃) :
    ∃ (p' : List ℕ) (F' : FocusData) (Tp' : FocusStep) (nq' : WTree.{0})
      (Xi' Xj' : Finset ℕ) (hT₃' : Tp'.IsLegal S₀.bound),
      PairStep k S₀ (S₀.stepFocus t₃ p' F' Tp' nq' Xi' Xj' hG₀ hT₃') r ∧
        Tp'.label = Tp.label ∧
        (S₀.stepFocus t₃ p' F' Tp' nq' Xi' Xj' hG₀ hT₃').ThreeInv := by
  obtain ⟨p', F', Tp', nq', Xi', Xj', hp', hq', hdes', htab', hlegal', hat', hnq',
    hpos', hdata', hlegalB', hexactB', hΔi', hΔj', heq⟩ := hstep
  obtain ⟨-, hlab', -, -, -, -⟩ := IterState.step_eq_recover heq
  obtain ⟨hm1', hd1', hg1', hm2', hd2', hg2'⟩ :=
    hmatch (p' ++ [(S.trees t₃).build.nextSlot p']) F' hdes' htab' q₃ F hgen
  have hT₃'' : Tp'.IsLegal S₀.bound := by
    have h1 := FocusStep.isLegal_mono hlegalB' hbound
    rwa [ThreeIterState.bound_eq S₀ t₃] at h1
  have hstep₀ : IterState.Step (S₀.trees t₃)
      ((S₀.trees t₃).step p' F' Tp' nq' Xi' Xj') :=
    IterState.step_transfer hbuild htab hregion hfund hbound
      hp' hq' hdes' htab' hlegal' hat' hnq' hpos' hdata' hlegalB' hexactB' hΔi' hΔj'
  refine ⟨p', F', Tp', nq', Xi', Xj', hT₃'', ?_, hlab'.symm,
    ThreeIterState.stepFocus_threeInv hstep₀⟩
  rcases hk with ⟨hkk, hr⟩ | ⟨hkk, hr⟩
  · refine Or.inl ⟨t₃, hkk, p', F', Tp', nq', Xi', Xj', hG₀, hT₃'', hstep₀, rfl, ?_⟩
    rw [hr]
    apply GameRound.eq_of_fields
    · show Tp.data.moves₁ = Tp'.data.moves₁
      rw [hdata, hdata']
      exact hm1'.symm
    · show Tp.data.d₁ = Tp'.data.d₁
      rw [hdata, hdata']
      exact hd1'.symm
    · show Tp.data.gSucc₁ = Tp'.data.gSucc₁
      rw [hdata, hdata']
      exact hg1'.symm
    · show Tp.label.Δi = Tp'.label.Δi
      rw [hlab']
  · refine Or.inr (Or.inl ⟨t₃, hkk, p', F', Tp', nq', Xi', Xj', hG₀, hT₃'', hstep₀, rfl, ?_⟩)
    rw [hr]
    apply GameRound.eq_of_fields
    · show Tp.data.moves₂ = Tp'.data.moves₂
      rw [hdata, hdata']
      exact hm2'.symm
    · show Tp.data.d₂ = Tp'.data.d₂
      rw [hdata, hdata']
      exact hd2'.symm
    · show Tp.data.gSucc₂ = Tp'.data.gSucc₂
      rw [hdata, hdata']
      exact hg2'.symm
    · show Tp.label.Δj = Tp'.label.Δj
      rw [hlab']

/-- A table step at tree `t` leaves the other trees' builds untouched,
whether it is a focus step or a leaf step. -/
theorem ThreeIterState.tableStepAt_trees_build_of_ne {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) {i : Fin 3} (hi : i ≠ t) :
    (G.trees i).build = (G'.trees i).build := by
  rcases h with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, -, hstep, rfl⟩
  · obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := hfocus
    exact (ThreeIterState.stepFocus_trees_build_of_ne hi).symm
  · exact (ThreeIterState.stepLeaf_trees_build_of_ne hi).symm

/-- A table step at tree `t` leaves the other trees' tabs untouched. -/
theorem ThreeIterState.tableStepAt_trees_tab_of_ne {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) {i : Fin 3} (hi : i ≠ t) :
    (G.trees i).tab = (G'.trees i).tab := by
  rcases h with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, -, hstep, rfl⟩
  · obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := hfocus
    exact (ThreeIterState.stepFocus_trees_tab_of_ne hi).symm
  · exact (ThreeIterState.stepLeaf_trees_tab_of_ne hi).symm

/-- A table step at tree `t` leaves the other trees' regions untouched. -/
theorem ThreeIterState.tableStepAt_trees_region_of_ne {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) {i : Fin 3} (hi : i ≠ t) :
    (G.trees i).region = (G'.trees i).region := by
  rcases h with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, -, hstep, rfl⟩
  · obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := hfocus
    exact (ThreeIterState.stepFocus_trees_region_of_ne hi).symm
  · exact (ThreeIterState.stepLeaf_trees_region_of_ne hi).symm

/-- A table step at tree `t` leaves the other trees' fundamental
sequences untouched. -/
theorem ThreeIterState.tableStepAt_trees_fund_of_ne {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) {i : Fin 3} (hi : i ≠ t) :
    (G.trees i).fund = (G'.trees i).fund := by
  rcases h with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, -, hstep, rfl⟩
  · obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := hfocus
    exact (ThreeIterState.stepFocus_fund G t p F Tp nq Xi Xj hG hT i).symm
  · exact (ThreeIterState.stepLeaf_fund G t p n nq hG hfresh i).symm

/-- A table step at tree `t` can only raise the other trees' bounds. -/
theorem ThreeIterState.tableStepAt_other_bound_le {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) {i : Fin 3} (hi : i ≠ t) :
    (G.trees i).strong.bound ≤ (G'.trees i).strong.bound := by
  rcases h with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, -, hstep, rfl⟩
  · obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := hfocus
    exact ThreeIterState.stepFocus_other_bound_le hi
  · exact ThreeIterState.stepLeaf_other_bound_le hi

/-- A table step can only raise the global bound. -/
theorem ThreeIterState.tableStepAt_bound_le {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) : G.bound ≤ G'.bound := by
  rcases h with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, -, hstep, rfl⟩
  · obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := hfocus
    exact ThreeIterState.stepFocus_bound_le
  · exact ThreeIterState.stepLeaf_bound_le

/-- A table step's source state satisfies the three-tree invariants
(both kinds of step carry the source invariant as a hypothesis). -/
theorem ThreeIterState.tableStepAt_source_threeInv {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) : G.ThreeInv := by
  rcases h with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, -, hstep, rfl⟩
  · obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := hfocus
    exact hG
  · exact hG

/-- Pull a table focus step back across another tree's step, returning
the round it appends as well: the round is the focus step's `roundI`
or `roundJ` according to which of the tree's two games the pair is,
so the wrapper cases on the touch disjunction once and hands the
caller a single existential round. The returned state also carries
its `ThreeInv` and the label agreement, so a second pullback can use
it as its source state. -/
theorem stepFocusTableAt_pullback {k : Fin 3} {S₀ S S' : ThreeIterState} {t : Fin 3}
    {Tb : SigmaGenTable}
    {p q : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}}
    {Xi Xj : Finset ℕ} {hG : S.ThreeInv} {hT : Tp.IsLegal S.bound}
    (hG₀ : S₀.ThreeInv)
    (hbuild : (S₀.trees t).build = (S.trees t).build)
    (htab : (S₀.trees t).tab = (S.trees t).tab)
    (hregion : (S₀.trees t).region = (S.trees t).region)
    (hfund : (S₀.trees t).fund = (S.trees t).fund)
    (hbound : (S₀.trees t).strong.bound ≤ (S.trees t).strong.bound)
    (hgen : Tb.genData S t q = some F) (hdata : Tp.data = F)
    (hstep : IterState.Step (S.trees t) ((S.trees t).step p F Tp nq Xi Xj))
    (hS'eq : S' = S.stepFocus t p F Tp nq Xi Xj hG hT)
    (hk : k = treeGamePair t 0 ∨ k = treeGamePair t 1)
    (hmatch : SigmaGenTable.MatchedAt Tb S t) :
    ∃ (r : GameRound) (p' : List ℕ) (F' : FocusData) (Tp' : FocusStep)
      (nq' : WTree.{0}) (Xi' Xj' : Finset ℕ) (hT' : Tp'.IsLegal S₀.bound),
      PairStep k S₀ (S₀.stepFocus t p' F' Tp' nq' Xi' Xj' hG₀ hT') r ∧
      (S₀.stepFocus t p' F' Tp' nq' Xi' Xj' hG₀ hT').plays k = S₀.plays k ++ [r] ∧
      S'.plays k = S.plays k ++ [r] ∧
      Tp'.label = Tp.label ∧
      (S₀.stepFocus t p' F' Tp' nq' Xi' Xj' hG₀ hT').ThreeInv := by
  rcases hk with hk | hk
  · obtain ⟨p', F', Tp', nq', Xi', Xj', hT'', hps', hlab', hinv⟩ :=
      pairStep_pullback (hT₃ := hT) (r := Tp.roundI hT) hG₀ hbuild htab hregion
        hfund hbound hdata hstep (Or.inl ⟨hk, rfl⟩) hgen hmatch
    refine ⟨Tp.roundI hT, p', F', Tp', nq', Xi', Xj', hT'', hps', ?_, ?_, hlab',
      hinv⟩
    · exact pairStep_plays hps'
    · rw [hS'eq, ThreeIterState.stepFocus_plays, if_pos hk]
  · have hne : k ≠ treeGamePair t 0 :=
      fun h => treeGamePair_ne t (h.symm.trans hk)
    obtain ⟨p', F', Tp', nq', Xi', Xj', hT'', hps', hlab', hinv⟩ :=
      pairStep_pullback (hT₃ := hT) (r := Tp.roundJ hT) hG₀ hbuild htab hregion
        hfund hbound hdata hstep (Or.inr ⟨hk, rfl⟩) hgen hmatch
    refine ⟨Tp.roundJ hT, p', F', Tp', nq', Xi', Xj', hT'', hps', ?_, ?_, hlab',
      hinv⟩
    · exact pairStep_plays hps'
    · rw [hS'eq, ThreeIterState.stepFocus_plays, if_neg hne, if_pos hk]

/-- A balanced round is a replay chain, under the σ-matching facts at
the round's own second and third steps: for every pair, the two rounds
the balanced round appends form a `ReplayChain` from `G` to a state
whose pair play is `G'`'s. The case analysis is the same as
`balancedRound_plays_pair`'s — the pair is touched by exactly two of
the round's three steps — but the two out-of-order cases need the steps
pulled back: when the first and third steps touch the pair, the third
step is pulled back across the second (a focus step, whose tree's
build/tab/region/fund the second step leaves alone); when the second
and third steps touch it, the second step is pulled back across the
first (a focus step or a leaf step), and then the third across the
pulled-back second.
The theorem takes the round's decomposition explicitly and the two
matching facts at the second and third steps' source states — the only
places the pullback needs them. The earlier form took a universal
`hmatch` (matching at every table focus step); that form is unusable
on the scheduled triple, since `MatchedAt` fails at the initial state
for every σ (`not_matchedAt_initial`), so no universal `hmatch` can
ever be discharged there. -/
theorem ThreeIterState.balancedRound_replayChain {T : SigmaGenTable}
    {G G' : ThreeIterState}
    {t₁ t₂ t₃ : Fin 3} {T₁ T₂ : SigmaGenTable} {G₁ G₂ : ThreeIterState}
    (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₂₃ : t₂ ≠ t₃)
    (hstep₁ : ThreeIterState.TableStepAt T T₁ G G₁ t₁)
    (hstep₂ : ThreeIterState.StepFocusTableAt T₁ G₁ G₂ t₂)
    (hstep₃ : ThreeIterState.StepFocusTableAt T₂ G₂ G' t₃)
    (hmatch₂ : SigmaGenTable.MatchedAt T₁ G₁ t₂)
    (hmatch₃ : SigmaGenTable.MatchedAt T₂ G₂ t₃)
    (k : Fin 3) :
    ∃ (ra rb : GameRound) (Gm : ThreeIterState),
      G'.plays k = G.plays k ++ [ra, rb] ∧
      ReplayChain k G Gm [ra, rb] ∧ Gm.plays k = G'.plays k := by
  have hcount := touched_count_eq_two h₁₂ h₁₃ h₂₃ k
  have hne₂₁ : t₂ ≠ t₁ := h₁₂.symm
  have hne₃₁ : t₃ ≠ t₁ := h₁₃.symm
  have hne₃₂ : t₃ ≠ t₂ := h₂₃.symm
  by_cases htouch₁ : k = treeGamePair t₁ 0 ∨ k = treeGamePair t₁ 1 <;>
  by_cases htouch₂ : k = treeGamePair t₂ 0 ∨ k = treeGamePair t₂ 1 <;>
  by_cases htouch₃ : k = treeGamePair t₃ 0 ∨ k = treeGamePair t₃ 1
  · -- All three touch: impossible (count would be 3).
    exfalso
    rw [if_pos htouch₁, if_pos htouch₂, if_pos htouch₃] at hcount
    omega
  · -- Steps 1 and 2 touch; step 3 does not. Already in chain order.
    obtain ⟨ra, hps₁, hpl₁⟩ :=
      ThreeIterState.tableStepAt_pairStep hstep₁ htouch₁
    obtain ⟨rb, hps₂, hpl₂⟩ :=
      ThreeIterState.stepFocusTableAt_pairStep hstep₂ htouch₂
    obtain ⟨hn3, hn3'⟩ := not_or.mp htouch₃
    have hpl₃ : G'.plays k = G₂.plays k :=
      ThreeIterState.stepFocusTableAt_plays_of_notMem hstep₃ hn3 hn3'
    refine ⟨ra, rb, G₂, ?_, ?_, hpl₃.symm⟩
    · rw [hpl₃, hpl₂, hpl₁]
      simp [List.append_assoc]
    · exact ReplayChain.snoc (replayChain_single hps₁) hps₂
  · -- Steps 1 and 3 touch; step 2 does not. Pull the third step back
    -- across the second, from G₂ to G₁.
    obtain ⟨ra, hps₁, hpl₁⟩ :=
      ThreeIterState.tableStepAt_pairStep hstep₁ htouch₁
    obtain ⟨hn2, hn2'⟩ := not_or.mp htouch₂
    have hpl₂ : G₂.plays k = G₁.plays k :=
      ThreeIterState.stepFocusTableAt_plays_of_notMem hstep₂ hn2 hn2'
    obtain ⟨p₂, q₂, F₂, Tp₂, nq₂, Xi₂, Xj₂, hG₂, hT₂, hgen₂, hdata₂, hstep₂',
      hG₂eq⟩ := hstep₂
    obtain ⟨p₃, q₃, F₃, Tp₃, nq₃, Xi₃, Xj₃, hG₃, hT₃, hgen₃, hdata₃, hstep₃',
      hG'eq⟩ := hstep₃
    have fb : (G₁.trees t₃).build = (G₂.trees t₃).build := by
      rw [hG₂eq]
      exact (ThreeIterState.stepFocus_trees_build_of_ne hne₃₂).symm
    have ft : (G₁.trees t₃).tab = (G₂.trees t₃).tab := by
      rw [hG₂eq]
      exact (ThreeIterState.stepFocus_trees_tab_of_ne hne₃₂).symm
    have fr : (G₁.trees t₃).region = (G₂.trees t₃).region := by
      rw [hG₂eq]
      exact (ThreeIterState.stepFocus_trees_region_of_ne hne₃₂).symm
    have ff : (G₁.trees t₃).fund = (G₂.trees t₃).fund := by
      rw [hG₂eq]
      exact (ThreeIterState.stepFocus_fund G₁ t₂ p₂ F₂ Tp₂ nq₂ Xi₂ Xj₂ hG₂ hT₂
        t₃).symm
    have fbnd : (G₁.trees t₃).strong.bound ≤ (G₂.trees t₃).strong.bound := by
      rw [hG₂eq]
      exact ThreeIterState.stepFocus_other_bound_le hne₃₂
    obtain ⟨rb, p₃', F₃', Tp₃', nq₃', Xi₃', Xj₃', hT₃'', hps₃', hpl₃', hpl₃,
      hlab₃', hinv₃⟩ :=
      stepFocusTableAt_pullback (S₀ := G₁) (S := G₂) (S' := G') (t := t₃)
        (Tb := T₂) hG₂ fb ft fr ff fbnd hgen₃ hdata₃ hstep₃' hG'eq htouch₃
        hmatch₃
    set G₁' := G₁.stepFocus t₃ p₃' F₃' Tp₃' nq₃' Xi₃' Xj₃' hG₂ hT₃'' with hG₁'def
    refine ⟨ra, rb, G₁', ?_, ?_, ?_⟩
    · rw [hpl₃, hpl₂, hpl₁]
      simp [List.append_assoc]
    · exact ReplayChain.snoc (replayChain_single hps₁) hps₃'
    · have h1 : G₁'.plays k = G.plays k ++ [ra, rb] := by
        rw [hpl₃', hpl₁]
        simp [List.append_assoc]
      rw [h1, hpl₃, hpl₂, hpl₁]
      simp [List.append_assoc]
  · -- Only step 1 touches: impossible (count would be 1).
    exfalso
    rw [if_pos htouch₁, if_neg htouch₂, if_neg htouch₃] at hcount
    omega
  · -- Steps 2 and 3 touch; step 1 does not. Pull the second step back
    -- across the first, then the third across the pulled-back second.
    obtain ⟨hn1, hn1'⟩ := not_or.mp htouch₁
    have hpl₁ : G₁.plays k = G.plays k :=
      ThreeIterState.tableStepAt_plays_of_notMem hstep₁ hn1 hn1'
    obtain ⟨p₂, q₂, F₂, Tp₂, nq₂, Xi₂, Xj₂, hG₂, hT₂, hgen₂, hdata₂, hstep₂',
      hG₂eq⟩ := hstep₂
    obtain ⟨p₃, q₃, F₃, Tp₃, nq₃, Xi₃, Xj₃, hG₃, hT₃, hgen₃, hdata₃, hstep₃',
      hG'eq⟩ := hstep₃
    have hGinv : G.ThreeInv := ThreeIterState.tableStepAt_source_threeInv hstep₁
    have fb₁ : (G.trees t₂).build = (G₁.trees t₂).build :=
      ThreeIterState.tableStepAt_trees_build_of_ne hstep₁ hne₂₁
    have ft₁ : (G.trees t₂).tab = (G₁.trees t₂).tab :=
      ThreeIterState.tableStepAt_trees_tab_of_ne hstep₁ hne₂₁
    have fr₁ : (G.trees t₂).region = (G₁.trees t₂).region :=
      ThreeIterState.tableStepAt_trees_region_of_ne hstep₁ hne₂₁
    have ff₁ : (G.trees t₂).fund = (G₁.trees t₂).fund :=
      ThreeIterState.tableStepAt_trees_fund_of_ne hstep₁ hne₂₁
    have fbnd₁ : (G.trees t₂).strong.bound ≤ (G₁.trees t₂).strong.bound :=
      ThreeIterState.tableStepAt_other_bound_le hstep₁ hne₂₁
    obtain ⟨ra, p₂', F₂', Tp₂', nq₂', Xi₂', Xj₂', hT₂'', hps₂', hpl₂', hpl₂,
      hlab₂', hinv₂⟩ :=
      stepFocusTableAt_pullback (S₀ := G) (S := G₁) (S' := G₂) (t := t₂)
        (Tb := T₁) hGinv fb₁ ft₁ fr₁ ff₁ fbnd₁ hgen₂ hdata₂ hstep₂' hG₂eq
        htouch₂ hmatch₂
    set G₁' := G.stepFocus t₂ p₂' F₂' Tp₂' nq₂' Xi₂' Xj₂' hGinv hT₂'' with hG₁'def
    have fb₂a : (G₁'.trees t₃).build = (G.trees t₃).build := by
      rw [hG₁'def]
      exact ThreeIterState.stepFocus_trees_build_of_ne hne₃₂
    have fb₂b : (G₂.trees t₃).build = (G₁.trees t₃).build := by
      rw [hG₂eq]
      exact ThreeIterState.stepFocus_trees_build_of_ne hne₃₂
    have fb₂c : (G₁.trees t₃).build = (G.trees t₃).build :=
      (ThreeIterState.tableStepAt_trees_build_of_ne hstep₁ hne₃₁).symm
    have fb₂ : (G₁'.trees t₃).build = (G₂.trees t₃).build :=
      fb₂a.trans (fb₂c.symm.trans fb₂b.symm)
    have ft₂a : (G₁'.trees t₃).tab = (G.trees t₃).tab := by
      rw [hG₁'def]
      exact ThreeIterState.stepFocus_trees_tab_of_ne hne₃₂
    have ft₂b : (G₂.trees t₃).tab = (G₁.trees t₃).tab := by
      rw [hG₂eq]
      exact ThreeIterState.stepFocus_trees_tab_of_ne hne₃₂
    have ft₂c : (G₁.trees t₃).tab = (G.trees t₃).tab :=
      (ThreeIterState.tableStepAt_trees_tab_of_ne hstep₁ hne₃₁).symm
    have ft₂ : (G₁'.trees t₃).tab = (G₂.trees t₃).tab :=
      ft₂a.trans (ft₂c.symm.trans ft₂b.symm)
    have fr₂a : (G₁'.trees t₃).region = (G.trees t₃).region := by
      rw [hG₁'def]
      exact ThreeIterState.stepFocus_trees_region_of_ne hne₃₂
    have fr₂b : (G₂.trees t₃).region = (G₁.trees t₃).region := by
      rw [hG₂eq]
      exact ThreeIterState.stepFocus_trees_region_of_ne hne₃₂
    have fr₂c : (G₁.trees t₃).region = (G.trees t₃).region :=
      (ThreeIterState.tableStepAt_trees_region_of_ne hstep₁ hne₃₁).symm
    have fr₂ : (G₁'.trees t₃).region = (G₂.trees t₃).region :=
      fr₂a.trans (fr₂c.symm.trans fr₂b.symm)
    have ff₂a : (G₁'.trees t₃).fund = (G.trees t₃).fund := by
      rw [hG₁'def]
      exact ThreeIterState.stepFocus_fund G t₂ p₂' F₂' Tp₂' nq₂' Xi₂' Xj₂' hGinv
        hT₂'' t₃
    have ff₂b : (G₂.trees t₃).fund = (G₁.trees t₃).fund := by
      rw [hG₂eq]
      exact ThreeIterState.stepFocus_fund G₁ t₂ p₂ F₂ Tp₂ nq₂ Xi₂ Xj₂ hG₂ hT₂ t₃
    have ff₂c : (G₁.trees t₃).fund = (G.trees t₃).fund :=
      (ThreeIterState.tableStepAt_trees_fund_of_ne hstep₁ hne₃₁).symm
    have ff₂ : (G₁'.trees t₃).fund = (G₂.trees t₃).fund :=
      ff₂a.trans (ff₂c.symm.trans ff₂b.symm)
    have e₁ : (G₁'.trees t₃).strong.bound = max G.bound Tp₂'.label.commonMax := by
      rw [hG₁'def]
      exact ThreeIterState.stepFocus_trees_bound_of_ne hne₃₂
    have e₂ : (G₂.trees t₃).strong.bound = max G₁.bound Tp₂.label.commonMax := by
      rw [hG₂eq]
      exact ThreeIterState.stepFocus_trees_bound_of_ne hne₃₂
    have hGb : G.bound ≤ G₁.bound := ThreeIterState.tableStepAt_bound_le hstep₁
    have fbnd₂ : (G₁'.trees t₃).strong.bound ≤ (G₂.trees t₃).strong.bound := by
      rw [e₁, e₂, hlab₂']
      omega
    obtain ⟨rb, p₃', F₃', Tp₃', nq₃', Xi₃', Xj₃', hT₃'', hps₃', hpl₃', hpl₃,
      hlab₃', hinv₃⟩ :=
      stepFocusTableAt_pullback (S₀ := G₁') (S := G₂) (S' := G') (t := t₃)
        (Tb := T₂) hinv₂ fb₂ ft₂ fr₂ ff₂ fbnd₂ hgen₃ hdata₃ hstep₃' hG'eq
        htouch₃ hmatch₃
    set G₂' := G₁'.stepFocus t₃ p₃' F₃' Tp₃' nq₃' Xi₃' Xj₃' hinv₂ hT₃'' with hG₂'def
    refine ⟨ra, rb, G₂', ?_, ?_, ?_⟩
    · rw [hpl₃, hpl₂, hpl₁]
      simp [List.append_assoc]
    · exact ReplayChain.snoc (replayChain_single hps₂') hps₃'
    · have h1 : G₂'.plays k = G.plays k ++ [ra, rb] := by
        rw [hpl₃', hpl₂']
        simp [List.append_assoc]
      rw [h1, hpl₃, hpl₂, hpl₁]
      simp [List.append_assoc]
  · -- Only step 2 touches: impossible.
    exfalso
    rw [if_neg htouch₁, if_pos htouch₂, if_neg htouch₃] at hcount
    omega
  · -- Only step 3 touches: impossible.
    exfalso
    rw [if_neg htouch₁, if_neg htouch₂, if_pos htouch₃] at hcount
    omega
  · -- No step touches: impossible.
    exfalso
    rw [if_neg htouch₁, if_neg htouch₂, if_neg htouch₃] at hcount
    omega

end RoundToChain

section RestrictedInduction

/-- The position induction, restricted to reachable positions: the
same assembly as `determinedAt_of_position_induction`, but the
induction hypothesis is consumed only at reachable positions and
`hsucc` is required only at reachable successors. The restriction is
carried by an abstract predicate `Reach` (the concrete instantiation
— a position reachable on some pair at some three-tree state, i.e.
`∃ k G, PlayReachable k G p` — is the replay function's job): `Reach`
is closed under successors (`hReach_succ`), and the well-founded
order only has to descend at reachable successors. This is the form
the induction needs: the unrestricted `hsucc` is unprovable, because
a fake successor — a reply round whose `Δ` no step produces — has no
`PairStep` witness and hence no Φ descent (see the `Replay` design
record); the restricted form turns that impossibility into two
obligations the replay function can discharge — successor-closure of
reachability (`playReachable_of_inductionSuccessor` below, modulo
realizability of the reply round) and Φ descent at reachable
successors. -/
theorem determinedAt_of_position_induction_reach
    {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    {σ : ArchitectStrategy}
    (Reach : GamePlay → Prop)
    (lt : GamePlay → GamePlay → Prop) (hwf : WellFounded lt)
    (hOR : ∀ R : Set ℕ, R.Infinite → OpenRamsey R)
    (hGoodHBig : ∀ q, Good q → q.IsHBig)
    (hblock : ∀ p, Block (DecisionSet σ p))
    (hfactor : ∀ p K, ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆
      (GamePlay.vals p : Set ℕ) ∪ K → p <+: q →
      ∃ s ∈ DecisionSet σ p, extendSilent p s <+: q)
    (hfactor_move : ∀ q, (σ q).1 = true → ∀ R : Set ℕ, ∀ q', Good q' →
      q <+: q' → (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals q : Set ℕ) ∪ R →
      ∃ r, (r.movesArch, r.d) = σ q ∧ q ++ [r] <+: q')
    (hgSucc : ∀ q, (σ q).1 = true →
      ∃ gstar : Finset ℕ → Bool, ∀ q' r, Good q' → q ++ [r] <+: q' →
        (r.movesArch, r.d) = σ q → r.gSucc = gstar r.Δ)
    (hσ_after_arch : ∀ q r, r.movesArch = true → (σ (q ++ [r])).1 = false)
    (hReach_succ : ∀ p q, Reach p → InductionSuccessor σ p q → Reach q)
    (hsucc : ∀ p q, Reach p → Reach q → InductionSuccessor σ p q → lt q p) :
    ∀ p K, Reach p → K.Infinite → ∃ H' : Set ℕ, H' ⊆ K ∧ H'.Infinite ∧
      DeterminedAt (outcome := outcome) (Good := Good) p H' := by
  have key : ∀ p, (∀ q, lt q p → Reach q → ∀ K, K.Infinite →
        ∃ H' : Set ℕ, H' ⊆ K ∧ H'.Infinite ∧
          DeterminedAt (outcome := outcome) (Good := Good) q H') → Reach p →
      ∀ K, K.Infinite → ∃ H' : Set ℕ, H' ⊆ K ∧ H'.Infinite ∧
        DeterminedAt (outcome := outcome) (Good := Good) p H' := by
    intro p ih hpR K hK
    -- Determination at a reply position, from the induction hypothesis
    -- at its decision successors (the move step's `hlocal` input).
    -- The successors are `InductionSuccessor`s of `p`, so their
    -- reachability comes from `hReach_succ` and their descent from
    -- `hsucc`; the induction hypothesis is consumed only there.
    have hlocal_of_ih : ∀ q₀ : GamePlay, (σ q₀).1 = true →
        (∀ r : GameRound, (r.movesArch, r.d) = σ q₀ →
          ∀ t ∈ DecisionSet σ (q₀ ++ [r]),
            lt (extendSilent (q₀ ++ [r]) t) p) →
        (∀ r : GameRound, (r.movesArch, r.d) = σ q₀ →
          ∀ t ∈ DecisionSet σ (q₀ ++ [r]),
            Reach (extendSilent (q₀ ++ [r]) t)) →
        ∀ r : GameRound, (r.movesArch, r.d) = σ q₀ → ∀ R₀ : Set ℕ,
          R₀ ⊆ K → R₀.Infinite →
          ∃ R'' : Set ℕ, R'' ⊆ R₀ ∧ R''.Infinite ∧
            DeterminedAt (outcome := outcome) (Good := Good) (q₀ ++ [r]) R'' := by
      intro q₀ hd₀ hsucc₀ hreach₀ r hmove R₀ hR₀sub hR₀inf
      refine determinedAt_of_locally_determined (outcome := outcome) (Good := Good)
        (p := q₀ ++ [r]) (Y := DecisionSet σ (q₀ ++ [r])) (K := R₀)
        (hblock (q₀ ++ [r])) ?_ hR₀inf hOR hGoodHBig (hfactor (q₀ ++ [r]) R₀) ?_
      · -- Decision sets above a reply position are nonempty: after an
        -- Architect-move round it is the Builder's turn.
        intro s hs
        by_contra hs0
        rw [Finset.not_nonempty_iff_eq_empty] at hs0
        subst hs0
        have hrarch : r.movesArch = true :=
          (congrArg Prod.fst hmove).trans hd₀
        have hσr : (σ (q₀ ++ [r])).1 = false := hσ_after_arch q₀ r hrarch
        have h1 := hs.1
        rw [extendSilent_empty, hσr] at h1
        exact Bool.false_ne_true h1
      · -- The induction hypothesis at the reply's decision successors.
        intro s hs R₁ hR₁sub hR₁inf
        have hlt : lt (extendSilent (q₀ ++ [r]) s) p := hsucc₀ r hmove s hs
        have hR : Reach (extendSilent (q₀ ++ [r]) s) := hreach₀ r hmove s hs
        exact ih _ hlt hR R₁ hR₁inf
    by_cases hp : (σ p).1 = true
    · -- The Architect already moves at `p`: the move step directly.
      have hEmpty : (∅ : Finset ℕ) ∈ DecisionSet σ p := by
        refine ⟨?_, ?_⟩
        · rw [extendSilent_empty]; exact hp
        · intro u hu hne
          exact absurd (Finset.eq_empty_iff_forall_notMem.mpr
            (fun x hx => (Finset.notMem_empty x) (hu.1 hx))) hne
      refine determinedAt_of_move_step hp hK hOR hGoodHBig
        (hfactor_move p hp) (hgSucc p hp) ?_
      intro r hmove R hRK hRinf
      exact hlocal_of_ih p hp
        (fun r' hmove' t ht => by
          have hw : InductionSuccessor σ p (extendSilent (p ++ [r']) t) :=
            ⟨∅, hEmpty, r', by rw [extendSilent_empty]; exact hmove', t,
              by rw [extendSilent_empty]; exact ht, by rw [extendSilent_empty]⟩
          exact hsucc p _ hpR (hReach_succ p _ hpR hw) hw)
        (fun r' hmove' t ht => hReach_succ p _ hpR
          ⟨∅, hEmpty, r', by rw [extendSilent_empty]; exact hmove', t,
            by rw [extendSilent_empty]; exact ht, by rw [extendSilent_empty]⟩)
        r hmove R hRK hRinf
    · -- Otherwise the per-position assembly applies, with `hshrink`
      -- discharged by the move step at each decision point.
      have hpfalse : (σ p).1 = false := by
        cases h1 : (σ p).1 with
        | false => rfl
        | true => exact absurd h1 hp
      refine determinedAt_of_locally_determined (outcome := outcome) (Good := Good)
        (p := p) (Y := DecisionSet σ p) (K := K)
        (hblock p) ?_ hK hOR hGoodHBig (hfactor p K) ?_
      · -- Decision sets above `p` are nonempty: `σ` does not move at `p`.
        intro s hs
        by_contra hs0
        rw [Finset.not_nonempty_iff_eq_empty] at hs0
        subst hs0
        have h1 := hs.1
        rw [extendSilent_empty, hpfalse] at h1
        exact Bool.false_ne_true h1
      · intro s hs R hRK hRinf
        have hd₀ : (σ (extendSilent p s)).1 = true := hs.1
        refine determinedAt_of_move_step hd₀ hRinf hOR hGoodHBig
          (hfactor_move (extendSilent p s) hd₀)
          (hgSucc (extendSilent p s) hd₀) ?_
        intro r hmove R₀ hR₀sub hR₀inf
        exact hlocal_of_ih (extendSilent p s) hd₀
          (fun r' hmove' t ht => by
            have hw : InductionSuccessor σ p
                (extendSilent (extendSilent p s ++ [r']) t) :=
              ⟨s, hs, r', hmove', t, ht, rfl⟩
            exact hsucc p _ hpR (hReach_succ p _ hpR hw) hw)
          (fun r' hmove' t ht => hReach_succ p _ hpR ⟨s, hs, r', hmove', t, ht, rfl⟩)
          r hmove R₀ (Set.Subset.trans hR₀sub hRK) hR₀inf
  intro p K hpR hK
  exact hwf.induction p key hpR K hK

/-- The pair-level Ramsey dichotomy, restricted to reachable
positions: the same conclusion as
`pair_dichotomy_of_position_induction` at the empty position, under
the restricted induction's hypotheses. The empty position's
reachability (`Reach []`) is supplied by the caller — for the
concrete instantiation it is `playReachable_nil_initial`. -/
theorem pair_dichotomy_of_position_induction_reach
    {outcome : GamePlay → Fin 2} {Good : GamePlay → Prop}
    {σ : ArchitectStrategy}
    (Reach : GamePlay → Prop)
    (lt : GamePlay → GamePlay → Prop) (hwf : WellFounded lt)
    (hOR : ∀ R : Set ℕ, R.Infinite → OpenRamsey R)
    (hGoodHBig : ∀ q, Good q → q.IsHBig)
    (hfactor : ∀ p K, ∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆
      (GamePlay.vals p : Set ℕ) ∪ K → p <+: q →
      ∃ s ∈ DecisionSet σ p, extendSilent p s <+: q)
    (hfactor_move : ∀ q, (σ q).1 = true → ∀ R : Set ℕ, ∀ q', Good q' →
      q <+: q' → (GamePlay.vals q' : Set ℕ) ⊆ (GamePlay.vals q : Set ℕ) ∪ R →
      ∃ r, (r.movesArch, r.d) = σ q ∧ q ++ [r] <+: q')
    (hgSucc : ∀ q, (σ q).1 = true →
      ∃ gstar : Finset ℕ → Bool, ∀ q' r, Good q' → q ++ [r] <+: q' →
        (r.movesArch, r.d) = σ q → r.gSucc = gstar r.Δ)
    (hσ_after_arch : ∀ q r, r.movesArch = true → (σ (q ++ [r])).1 = false)
    (hReach_succ : ∀ p q, Reach p → InductionSuccessor σ p q → Reach q)
    (hsucc : ∀ p q, Reach p → Reach q → InductionSuccessor σ p q → lt q p)
    {K : Set ℕ} (hK : K.Infinite) (hReach_empty : Reach []) :
    ∃ H' : Set ℕ, H' ⊆ K ∧ H'.Infinite ∧
      ((∃ τ : ArchitectStrategy, ∀ q, Good q →
          (GamePlay.vals q : Set ℕ) ⊆ H' →
          GamePlay.FollowsFrom τ [] q → outcome q = 1) ∨
       (∀ q, Good q → (GamePlay.vals q : Set ℕ) ⊆ H' → outcome q = 0)) := by
  obtain ⟨H', hH'K, hH'inf, hdet⟩ :=
    determinedAt_of_position_induction_reach (outcome := outcome) (Good := Good)
      Reach lt hwf hOR hGoodHBig (fun p => pairGameBlock σ p)
      hfactor hfactor_move hgSucc hσ_after_arch hReach_succ hsucc [] K hReach_empty hK
  refine ⟨H', hH'K, hH'inf, ?_⟩
  have hvals : ∀ q : GamePlay, (GamePlay.vals q : Set ℕ) ⊆
      (GamePlay.vals [] : Set ℕ) ∪ H' ↔ (GamePlay.vals q : Set ℕ) ⊆ H' := by
    intro q
    simp [GamePlay.vals_nil]
  rcases hdet with ⟨τ, hτ⟩ | hB
  · left
    refine ⟨τ, fun q hG hqH' hfol => ?_⟩
    exact hτ q hG List.nil_prefix ((hvals q).mpr hqH') hfol
  · right
    intro q hG hqH'
    exact hB q hG List.nil_prefix ((hvals q).mpr hqH')

/-- Successor reachability, given a realizable reply round: if `p`
is reachable on pair `k` at state `G`, and the successor's reply
round `r` is produced by a real step (`PairStep`) from `G`, then the
successor position is reachable at the step's end state. Silent
extensions do not move the state, so the reply step starts from `G`
itself. The `hreal` hypothesis — every reply round prescribed by `σ`
at a reachable position is produced by a step — is exactly what the
replay function must supply; until then it is the precise gap between
the abstract restricted induction above and its concrete
instantiation with `Reach p := ∃ k G, PlayReachable k G p`. -/
theorem playReachable_of_inductionSuccessor {k : Fin 3} {σ : ArchitectStrategy}
    {G : ThreeIterState} {p q : GamePlay}
    (h : PlayReachable k G p) (hsucc : InductionSuccessor σ p q)
    (hreal : ∀ {s : Finset ℕ} {r : GameRound}, s ∈ DecisionSet σ p →
      (r.movesArch, r.d) = σ (extendSilent p s) → ∃ G', PairStep k G G' r) :
    ∃ G', PlayReachable k G' q := by
  obtain ⟨s, hs, r, hr, t, ht, rfl⟩ := hsucc
  obtain ⟨G', hstep⟩ := hreal hs hr
  exact ⟨G', PlayReachable.silent t (PlayReachable.step r (PlayReachable.silent s h) hstep)⟩

/-! ### Design record: the restricted induction is built; the replay
function is the remaining gap

This round (2026-12-08 08:xx) threaded reachability through the
position induction in abstract form: `determinedAt_of_position_induction_reach`
(`Reach` as a parameter, `hReach_succ` for closure under successors,
`hsucc` required only at reachable successors) plus its pair-level
corollary `pair_dichotomy_of_position_induction_reach` and the bridge
lemma `playReachable_of_inductionSuccessor` (a successor is reachable
when its reply round is realizable as a `PairStep`). What this buys,
and what it does not yet buy:

* **The unrestricted `hsucc` is retired as a hypothesis.** The old
  `determinedAt_of_position_induction` required descent at every
  successor, including fake ones — unprovable by the 04:xx record
  (a fake successor's reply round is produced by no step, so no Φ
  descent exists there). The restricted form requires descent only
  where the successor is reachable, which is where a step — and
  hence `pairStep_totalPhi_decrease` — exists.
* **The concrete instantiation is still open, and its obligations
  are now precise.** With `Reach p := ∃ k G, PlayReachable k G p`:
  (a) `hReach_succ` needs `hreal` — every reply round at a
  reachable position is realizable as a `PairStep` on that pair
  (the replay function's existence content, per pair); (b) `hsucc`
  needs the Φ descent at reachable successors, i.e. `lt` taken as
  the `totalPhi` Dershowitz–Manna order on the replay states
  (`pairStep_totalPhi_decrease` along the successor's chain, plus
  `playReachable_totalPhi_le` for the silent parts); (c) `Reach []`
  is `playReachable_nil_initial`. The tree-selection rule (05:xx
  record: canonical balanced-round stepping order vs triple replay)
  is the design point that decides how (a) is proved — the replay
  function must pick, for each reply round, which tree's step
  produces it.
* **What is NOT claimed here.** No concrete `Reach` is instantiated
  and no replay function is built; `hfactor` / `hfactor_move` /
  `hgSucc` / `hσ_after_arch` are still abstract hypotheses, as are
  `outcome` / `Good`, `χ'` from `χ`, the `OpenRamsey` body, and
  `hDich` + (R-build). (C) still awaits Lewis / main-Muse decision.
-/

end RestrictedInduction

section CanonicalReplay

/-- The lower of the two trees through a pair play: pair `0` is played
on trees `0, 1`; pair `1` on trees `0, 2`; pair `2` on trees `1, 2`
(the `treeGamePair` convention). -/
def pairLowerTree : Fin 3 → Fin 3 := ![0, 0, 1]

/-- The upper of the two trees through a pair play. -/
def pairUpperTree : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The pair's two trees are ordered. -/
theorem pairLowerTree_lt_pairUpperTree (k : Fin 3) :
    pairLowerTree k < pairUpperTree k := by
  revert k
  decide

/-- The lower tree through a pair is one of its two trees. -/
theorem pairLowerTree_mem (k : Fin 3) :
    k = treeGamePair (pairLowerTree k) 0 ∨
      k = treeGamePair (pairLowerTree k) 1 := by
  revert k
  decide

/-- The upper tree through a pair is one of its two trees. -/
theorem pairUpperTree_mem (k : Fin 3) :
    k = treeGamePair (pairUpperTree k) 0 ∨
      k = treeGamePair (pairUpperTree k) 1 := by
  revert k
  decide

/-- The two trees through a pair are exactly its lower and upper trees. -/
theorem pairTrees_eq_of_mem {k t : Fin 3}
    (h : k = treeGamePair t 0 ∨ k = treeGamePair t 1) :
    t = pairLowerTree k ∨ t = pairUpperTree k := by
  revert k t h
  decide

/-- A replay step on pair `k` produced by a step on the named tree
`t`: the tree-pinned form of `PairStep`. `PairStep` hides the tree
existentially; the canonical replay needs it exposed, because the
tree-selection rule says *which* tree produces each round. -/
def PairStepOn (k t : Fin 3) (G G' : ThreeIterState) (r : GameRound) : Prop :=
  (k = treeGamePair t 0 ∧
    ∃ p F Tp nq Xi Xj, ∃ (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound),
      IterState.Step (G.trees t) ((G.trees t).step p F Tp nq Xi Xj) ∧
      G' = G.stepFocus t p F Tp nq Xi Xj hG hT ∧ r = Tp.roundI hT) ∨
  (k = treeGamePair t 1 ∧
    ∃ p F Tp nq Xi Xj, ∃ (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound),
      IterState.Step (G.trees t) ((G.trees t).step p F Tp nq Xi Xj) ∧
      G' = G.stepFocus t p F Tp nq Xi Xj hG hT ∧ r = Tp.roundJ hT) ∨
  ((k = treeGamePair t 0 ∨ k = treeGamePair t 1) ∧
    ∃ p n nq, ∃ (hG : G.ThreeInv) (hfresh : G.bound < n),
      IterState.LeafStep (G.trees t) ((G.trees t).leafStep p n nq) ∧
      G' = G.stepLeaf t p n nq hG hfresh ∧ r = leafRound n)

/-- A tree-pinned replay step is a replay step. -/
theorem pairStepOn_pairStep {k t : Fin 3} {G G' : ThreeIterState}
    {r : GameRound} (h : PairStepOn k t G G' r) : PairStep k G G' r := by
  rcases h with ⟨hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩ |
    ⟨hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩ |
    ⟨hk, p, n, nq, hG, hfresh, hstep, rfl, rfl⟩
  · exact Or.inl ⟨t, hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨t, hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨t, hk, p, n, nq, hG, hfresh, hstep, rfl, rfl⟩)

/-- Every replay step is produced by a step on some tree through the pair. -/
theorem pairStep_pairStepOn {k : Fin 3} {G G' : ThreeIterState}
    {r : GameRound} (h : PairStep k G G' r) :
    ∃ t, PairStepOn k t G G' r := by
  rcases h with ⟨t, hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩ |
    ⟨t, hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩ |
    ⟨t, hk, p, n, nq, hG, hfresh, hstep, rfl, rfl⟩
  · exact ⟨t, Or.inl ⟨hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩⟩
  · exact ⟨t, Or.inr (Or.inl ⟨hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩)⟩
  · exact ⟨t, Or.inr (Or.inr ⟨hk, p, n, nq, hG, hfresh, hstep, rfl, rfl⟩)⟩

/-- A tree-indexed focus step is a tree-pinned replay step on each pair
play it touches: the round it appends is the `PairStepOn` round for
its own tree. -/
theorem ThreeIterState.stepFocusTableAt_pairStepOn {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) {k : Fin 3}
    (hk : k = treeGamePair t 0 ∨ k = treeGamePair t 1) :
    ∃ r : GameRound, PairStepOn k t G G' r ∧ G'.plays k = G.plays k ++ [r] := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  rcases hk with hk | hk
  · refine ⟨Tp.roundI hT, ?_, ?_⟩
    · exact Or.inl ⟨hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩
    · rw [ThreeIterState.stepFocus_plays, if_pos hk]
  · have hne : k ≠ treeGamePair t 0 :=
      fun h => treeGamePair_ne t (h.symm.trans hk)
    refine ⟨Tp.roundJ hT, ?_, ?_⟩
    · exact Or.inr (Or.inl ⟨hk, p, F, Tp, nq, Xi, Xj, hG, hT, hstep, rfl, rfl⟩)
    · rw [ThreeIterState.stepFocus_plays, if_neg hne, if_pos hk]

/-- A tree-indexed table step is a tree-pinned replay step on each pair
play it touches, whether it is a focus step or a leaf step. -/
theorem ThreeIterState.tableStepAt_pairStepOn {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) {k : Fin 3}
    (hk : k = treeGamePair t 0 ∨ k = treeGamePair t 1) :
    ∃ r : GameRound, PairStepOn k t G G' r ∧ G'.plays k = G.plays k ++ [r] := by
  rcases h with ⟨-, hfocus⟩ | ⟨p, n, nq, hG, hfresh, -, hstep, rfl⟩
  · exact ThreeIterState.stepFocusTableAt_pairStepOn hfocus hk
  · refine ⟨leafRound n, ?_, ?_⟩
    · exact Or.inr (Or.inr ⟨hk, p, n, nq, hG, hfresh, hstep, rfl, rfl⟩)
    · rcases hk with hk | hk
      · rw [ThreeIterState.stepLeaf_plays, if_pos hk]
      · have hne : k ≠ treeGamePair t 0 :=
          fun h => treeGamePair_ne t (h.symm.trans hk)
        rw [ThreeIterState.stepLeaf_plays, if_neg hne, if_pos hk]

/-- One canonical balanced round: the three table steps in increasing
tree order `0, 1, 2` — the first (on tree `0`) a table step that may
be a leaf step, the other two focus steps. This is the tree-selection
rule the replay function uses (see the design record below): the
stepping order is fixed once and for all, so the pair-parity
assignment is a function of the pair and the round index, not a
choice. The first balanced round is already proved in this order
(`balancedRound_of_boundRespecting_initial`); the (R-σ) oracle's job
is to produce canonical rounds, not arbitrary ones. -/
def ThreeIterState.CanonicalBalancedRound (T T' : SigmaGenTable)
    (G G' : ThreeIterState) : Prop :=
  ∃ (T₁ T₂ : SigmaGenTable) (G₁ G₂ : ThreeIterState),
    ThreeIterState.TableStepAt T T₁ G G₁ 0 ∧
    (T₂ = T₁ ∧ ThreeIterState.StepFocusTableAt T₁ G₁ G₂ 1) ∧
    (T' = T₂ ∧ ThreeIterState.StepFocusTableAt T₂ G₂ G' 2)

/-- A canonical balanced round is a balanced round. -/
theorem ThreeIterState.canonicalBalancedRound_balancedRound {T T' : SigmaGenTable}
    {G G' : ThreeIterState}
    (h : ThreeIterState.CanonicalBalancedRound T T' G G') :
    ThreeIterState.BalancedRound T T' G G' := by
  obtain ⟨T₁, T₂, G₁, G₂, hstep₁, ⟨rfl, hstep₂⟩, ⟨rfl, hstep₃⟩⟩ := h
  -- The two `rfl` substitutions eliminate `T₁` then `T₂` (each
  -- equation's right-hand variable), so the middle table is `T'`.
  exact ⟨0, 1, 2, T', T', G₁, G₂, by decide, by decide, by decide,
    hstep₁, ⟨rfl, hstep₂⟩, ⟨rfl, hstep₃⟩⟩

/-- The pair-parity assignment for a canonical balanced round: each
pair play grows by exactly two rounds, the first from a step on the
pair's lower tree and the second from a step on its upper tree, in
the order the trees are stepped. The three disjuncts are the three
cases for which two of the round's three steps touch the pair
(first+second for pair `0`, first+third for pair `1`,
second+third for pair `2`). -/
theorem ThreeIterState.canonicalBalancedRound_plays_pair {T T' : SigmaGenTable}
    {G G' : ThreeIterState}
    (h : ThreeIterState.CanonicalBalancedRound T T' G G') (k : Fin 3) :
    ∃ (ra rb : GameRound) (Gm : ThreeIterState),
      G'.plays k = G.plays k ++ [ra, rb] ∧
      ((∃ Ga : ThreeIterState,
          PairStepOn k (pairLowerTree k) G Ga ra ∧
          PairStepOn k (pairUpperTree k) Ga Gm rb ∧
          Gm.plays k = G'.plays k) ∨
       (∃ Ga : ThreeIterState,
          PairStepOn k (pairLowerTree k) G Ga ra ∧
          PairStepOn k (pairUpperTree k) Gm G' rb ∧
          Ga.plays k = Gm.plays k) ∨
       (∃ Ga : ThreeIterState,
          PairStepOn k (pairLowerTree k) Ga Gm ra ∧
          PairStepOn k (pairUpperTree k) Gm G' rb ∧
          G.plays k = Ga.plays k)) := by
  obtain ⟨T₁, T₂, G₁, G₂, hstep₁, ⟨rfl, hstep₂⟩, ⟨rfl, hstep₃⟩⟩ := h
  rcases fin_three_eq k with rfl | rfl | rfl
  · -- Pair 0: steps on trees 0 and 1 touch; the step on tree 2 does not.
    have h0a : (0 : Fin 3) = treeGamePair 0 0 := by decide
    have h0b : (0 : Fin 3) = treeGamePair 1 0 := by decide
    have h0c : (0 : Fin 3) ≠ treeGamePair 2 0 := by decide
    have h0d : (0 : Fin 3) ≠ treeGamePair 2 1 := by decide
    have hlow : pairLowerTree 0 = 0 := by decide
    have hup : pairUpperTree 0 = 1 := by decide
    obtain ⟨ra, hps₁, hpl₁⟩ :=
      ThreeIterState.tableStepAt_pairStepOn hstep₁ (Or.inl h0a)
    obtain ⟨rb, hps₂, hpl₂⟩ :=
      ThreeIterState.stepFocusTableAt_pairStepOn hstep₂ (Or.inl h0b)
    have hpl₃ : G'.plays 0 = G₂.plays 0 :=
      ThreeIterState.stepFocusTableAt_plays_of_notMem hstep₃ h0c h0d
    refine ⟨ra, rb, G₂, ?_, Or.inl ⟨G₁, ?_, ?_, hpl₃.symm⟩⟩
    · rw [hpl₃, hpl₂, hpl₁]
      simp [List.append_assoc]
    · rw [hlow]
      exact hps₁
    · rw [hup]
      exact hps₂
  · -- Pair 1: steps on trees 0 and 2 touch; the step on tree 1 does not.
    have h1a : (1 : Fin 3) = treeGamePair 0 1 := by decide
    have h1b : (1 : Fin 3) ≠ treeGamePair 1 0 := by decide
    have h1c : (1 : Fin 3) ≠ treeGamePair 1 1 := by decide
    have h1d : (1 : Fin 3) = treeGamePair 2 0 := by decide
    have hlow : pairLowerTree 1 = 0 := by decide
    have hup : pairUpperTree 1 = 2 := by decide
    obtain ⟨ra, hps₁, hpl₁⟩ :=
      ThreeIterState.tableStepAt_pairStepOn hstep₁ (Or.inr h1a)
    have hpl₂ : G₂.plays 1 = G₁.plays 1 :=
      ThreeIterState.stepFocusTableAt_plays_of_notMem hstep₂ h1b h1c
    obtain ⟨rb, hps₃, hpl₃⟩ :=
      ThreeIterState.stepFocusTableAt_pairStepOn hstep₃ (Or.inl h1d)
    refine ⟨ra, rb, G₂, ?_, Or.inr (Or.inl ⟨G₁, ?_, ?_, hpl₂.symm⟩)⟩
    · rw [hpl₃, hpl₂, hpl₁]
      simp [List.append_assoc]
    · rw [hlow]
      exact hps₁
    · rw [hup]
      exact hps₃
  · -- Pair 2: steps on trees 1 and 2 touch; the step on tree 0 does not.
    have h2a : (2 : Fin 3) ≠ treeGamePair 0 0 := by decide
    have h2b : (2 : Fin 3) ≠ treeGamePair 0 1 := by decide
    have h2c : (2 : Fin 3) = treeGamePair 1 1 := by decide
    have h2d : (2 : Fin 3) = treeGamePair 2 1 := by decide
    have hlow : pairLowerTree 2 = 1 := by decide
    have hup : pairUpperTree 2 = 2 := by decide
    have hpl₁ : G₁.plays 2 = G.plays 2 :=
      ThreeIterState.tableStepAt_plays_of_notMem hstep₁ h2a h2b
    obtain ⟨ra, hps₂, hpl₂⟩ :=
      ThreeIterState.stepFocusTableAt_pairStepOn hstep₂ (Or.inr h2c)
    obtain ⟨rb, hps₃, hpl₃⟩ :=
      ThreeIterState.stepFocusTableAt_pairStepOn hstep₃ (Or.inr h2d)
    refine ⟨ra, rb, G₂, ?_, Or.inr (Or.inr ⟨G₁, ?_, ?_, hpl₁.symm⟩)⟩
    · rw [hpl₃, hpl₂, hpl₁]
      simp [List.append_assoc]
    · rw [hlow]
      exact hps₂
    · rw [hup]
      exact hps₃

/-- The tree the canonical replay steps for the `n`-th step round of
pair `k`: rounds alternate between the pair's two trees, lower first
(round `0` from the lower tree, round `1` from the upper tree, and
so on). This is the deterministic tree-selection rule the replay
function uses: the tree is a function of the pair and the round
index, never a choice. -/
def replayTree (k : Fin 3) (n : ℕ) : Fin 3 :=
  if n % 2 = 0 then pairLowerTree k else pairUpperTree k

/-- At an even round index the replay steps the pair's lower tree. -/
theorem replayTree_even {k : Fin 3} {n : ℕ} (h : n % 2 = 0) :
    replayTree k n = pairLowerTree k := by
  unfold replayTree
  rw [if_pos h]

/-- At an odd round index the replay steps the pair's upper tree. -/
theorem replayTree_odd {k : Fin 3} {n : ℕ} (h : n % 2 = 1) :
    replayTree k n = pairUpperTree k := by
  unfold replayTree
  rw [if_neg (by omega)]

/-- The round after an even-indexed round comes from the upper tree. -/
theorem replayTree_succ_of_even {k : Fin 3} {n : ℕ} (h : n % 2 = 0) :
    replayTree k (n + 1) = pairUpperTree k := by
  apply replayTree_odd
  omega

/-- In a canonical balanced round, the two new rounds of pair `k`
are produced by the replay trees for the round indices they occupy:
when the pair play has even length `n`, the first new round comes
from `replayTree k n` (the lower tree) and the second from
`replayTree k (n + 1)` (the upper tree). This is the form the replay
function consumes: the tree for each round is read off the length. -/
theorem canonicalBalancedRound_replayTree {T T' : SigmaGenTable}
    {G G' : ThreeIterState}
    (h : ThreeIterState.CanonicalBalancedRound T T' G G') (k : Fin 3)
    (heven : (G.plays k).length % 2 = 0) :
    ∃ (ra rb : GameRound) (Gm : ThreeIterState),
      G'.plays k = G.plays k ++ [ra, rb] ∧
      ((∃ Ga : ThreeIterState,
          PairStepOn k (replayTree k (G.plays k).length) G Ga ra ∧
          PairStepOn k (replayTree k ((G.plays k).length + 1)) Ga Gm rb ∧
          Gm.plays k = G'.plays k) ∨
       (∃ Ga : ThreeIterState,
          PairStepOn k (replayTree k (G.plays k).length) G Ga ra ∧
          PairStepOn k (replayTree k ((G.plays k).length + 1)) Gm G' rb ∧
          Ga.plays k = Gm.plays k) ∨
       (∃ Ga : ThreeIterState,
          PairStepOn k (replayTree k (G.plays k).length) Ga Gm ra ∧
          PairStepOn k (replayTree k ((G.plays k).length + 1)) Gm G' rb ∧
          G.plays k = Ga.plays k)) := by
  obtain ⟨ra, rb, Gm, hplays, hdisj⟩ :=
    ThreeIterState.canonicalBalancedRound_plays_pair h k
  refine ⟨ra, rb, Gm, hplays, ?_⟩
  have hlow : replayTree k (G.plays k).length = pairLowerTree k :=
    replayTree_even heven
  have hup : replayTree k ((G.plays k).length + 1) = pairUpperTree k :=
    replayTree_succ_of_even heven
  rw [hlow, hup]
  exact hdisj

/-! ### Design record: the tree-selection rule is settled — canonical
balanced-round stepping order

This round (2026-12-08 09:xx) settles the open design point from the
05:xx / 06:xx records (canonical balanced-round stepping order vs
triple replay) in favour of the **canonical balanced-round stepping
order**: a balanced round steps the three trees in increasing order
`0, 1, 2` (`CanonicalBalancedRound`), and the replay reads the tree
for each round off the pair and the round index (`replayTree`).
Reasons:

* **It composes with the induction, which works pair by pair.** The
  position induction consumes one pair's positions at a time; a
  per-pair deterministic rule (`replayTree k n`, lower tree on even
  indices, upper tree on odd) slots into it directly, while the
  triple replay would need the replay to consume synchronized triples
  of positions and a triple induction to match.
* **The parity assignment is now a proved function, not a choice.**
  `canonicalBalancedRound_plays_pair` pins the two new rounds of a
  canonical round to the pair's lower then upper tree (proved by
  casing on the pair and the three touching configurations, with the
  tree exposed through `PairStepOn`), and
  `canonicalBalancedRound_replayTree` reads them off the play length
  (`replayTree k n` / `replayTree k (n + 1)` at even `n`). No
  `Classical.choice` over trees is needed anywhere in the replay.
* **No no-loss proof is owed.** The replay defines plays as produced
  by canonical-order rounds; it never reorders an arbitrary balanced
  round, so no commutation lemma is needed for the rule itself. The
  first balanced round is already proved in canonical order
  (`balancedRound_of_boundRespecting_initial`), and the (R-σ) oracle
  is now stated as producing canonical rounds — the same obligation
  it already carried, with the order pinned.
* **Triple replay is shelved, not refuted.** If the (C) tree-family
  decision changes the round discipline, the triple form may come
  back; until then the canonical rule is the one the replay function
  is built on.

What this does NOT buy (honest scope): no replay function is built
yet and no `hreal` is discharged — the canonical rule only says which
tree produces each round once a canonical round exists. The remaining
gap for `hreal` is unchanged: a canonical round must exist at each
reachable state (the (R-σ) oracle, blocked for the scheduled triple
and awaiting the (C) decision), the σ answer at the silently-extended
game position must be the one the table step reads (the σ-interface
question — see the RestrictedInduction design record), and the reply
round's `gSucc`/`Δ` must be the table step's (the `Good`
instantiation). The next step is the replay function itself — a
canonical-state assignment for reachable positions, built on
`replayTree` — once the (C) decision lands.
-/

end CanonicalReplay

section SigmaMatchingObstruction

/-- (R-σ) obstruction, proved: `MatchedAt` cannot be discharged from a
bound-respecting σ and the σ-matched scheduled table. The constant
silent strategy `σ₀ = fun _ => (false, 0)` is bound-respecting
(`boundRespecting_const_false`), and a table focus step exists for it
at the scheduled initial state
(`stepFocusTableAt_of_boundRespecting_initial`), yet `MatchedAt`
fails there: the tab datum at the designated position `[0]` is the
scheduled datum, whose first move is `true`, while the σ-generated
datum's first move is `σ₀`'s answer `false`. So the six-field
agreement is not a consequence of bound-respecting plus the scheduled
table — it is a strictly stronger demand on σ (its answers at the
reached plays must be the scheduled moves `(true, 0)` / `(false, 0)`),
or the pullback must be restructured not to need move agreement. -/
theorem matchedAt_false_of_const_false
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    (t : Fin 3) :
    ¬ SigmaGenTable.MatchedAt
      ⟨fun _ : GamePlay => (false, 0), schedTripleTab⟩
      (schedTripleInitial fund hfund) t := by
  intro hmatch
  have hdes : ((schedTripleInitial fund hfund).trees t).build.IsDesignated [0] :=
    BuildState.isDesignated_zero_of_initial
      (schedTripleInitial_trees_created hfund t)
      (schedTripleInitial_trees_nextSlot hfund t)
      (by have hq := schedTripleInitial_trees_quota hfund t; omega)
  have htab : ((schedTripleInitial fund hfund).trees t).tab [0] =
      some (schedTripleDatum t) :=
    schedTripleInitial_trees_tab_zero hfund t
  have hgen : (⟨fun _ : GamePlay => (false, 0), schedTripleTab⟩ :
        SigmaGenTable).genData (schedTripleInitial fund hfund) t [t.val, 0] =
      some (sigmaGenData (fun _ : GamePlay => (false, 0))
        (schedTripleInitial fund hfund) t (schedTripleDatum t)) :=
    SigmaGenTable.genData_of_tab (schedTripleTab_zero t)
  obtain ⟨hm1, -, -, -, -, -⟩ :=
    hmatch [0] (schedTripleDatum t) hdes htab [t.val, 0] _ hgen
  rw [sigmaGenData_moves₁] at hm1
  exact Bool.noConfusion hm1

/-- The `hmatch` hypothesis of `balancedRound_replayChain` is false
for the constant silent strategy's table: a table focus step exists
at the scheduled initial state, yet `MatchedAt` fails there. Hence
the replay-chain theorem cannot be applied to the scheduled triple
under a merely bound-respecting σ; discharging `hmatch` needs a
strictly stronger σ hypothesis (agreement with the schedule at the
reached plays) or a pullback that does not need move agreement. -/
theorem no_matchedAt_hypothesis_of_const_false
    {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund) :
    ¬ ∀ (Tb : SigmaGenTable) (t : Fin 3) (S S' : ThreeIterState),
      ThreeIterState.StepFocusTableAt Tb S S' t →
        SigmaGenTable.MatchedAt Tb S t := by
  intro hmatch
  obtain ⟨G', hstep⟩ := stepFocusTableAt_of_boundRespecting_initial hfund
    (T := ⟨fun _ : GamePlay => (false, 0), schedTripleTab⟩) rfl
    boundRespecting_const_false 0
  exact matchedAt_false_of_const_false hfund 0 (hmatch _ 0 _ G' hstep)

end SigmaMatchingObstruction

section ScheduleConsistency

/-- Every entry of the scheduled table-bound list is `0`. -/
theorem zero_mem_zero_cons_replicate (n : ℕ) :
    ∀ s ∈ (0 :: List.replicate (n + 2) 0), s = 0 := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · rfl
  · exact (List.mem_replicate.mp hs).2

/-- Every datum of a scheduled table with all-zero sums has the six
scheduled fields: the first game moves with demand `0`, the second
game stays silent, and neither game is a `G`-successor. The proof is a
case split on the position: the table is defined only at `[]`, `[0]`
and `[0, j]`, where the datum is a `schedDatum` whose demand is the
corresponding list entry — hence `0`. -/
theorem schedTab_fields_of_all_zero {B : ℕ} {ss : List ℕ} (hss : ∀ s ∈ ss, s = 0)
    {q : List ℕ} {F' : FocusData} (h : schedTab B ss q = some F') :
    F'.moves₁ = true ∧ F'.d₁ = 0 ∧ F'.gSucc₁ = false ∧
    F'.moves₂ = false ∧ F'.d₂ = 0 ∧ F'.gSucc₂ = false := by
  rcases q with _ | ⟨a, q⟩
  · rw [schedTab_root] at h
    have hF : F' = schedDatum (schedTree B ss) 3 ⟨by decide, by decide⟩ 0 :=
      (Option.some.inj h).symm
    subst hF
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases q with _ | ⟨b, q⟩
  · -- q = [a]
    rcases a with _ | a
    · have h0 : 0 < ss.length := by
        rcases ss with _ | ⟨s, ss'⟩
        · simp [schedTab] at h
        · simp
      rw [schedTab_zero h0] at h
      have hF : F' = schedDatum (levelTwo (schedLeafLists (roomCounts B ss))) 2
          ⟨by decide, by decide⟩ ss[0] := (Option.some.inj h).symm
      subst hF
      have hs0 : ss[0] = 0 := hss _ (List.getElem_mem h0)
      rw [hs0]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hnone : schedTab B ss [a + 1] = none := rfl
      rw [hnone] at h
      exact absurd h (by simp)
  rcases q with _ | ⟨c, q⟩
  · -- q = [a, b]
    rcases a with _ | a
    · -- q = [0, b]: the pair case.
      cases h1 : (schedLeafLists (roomCounts B ss))[b]? with
      | none => simp [schedTab, h1] at h
      | some ns =>
        cases h2 : ss[1 + b]? with
        | none => simp [schedTab, h1, h2] at h
        | some s =>
          have hlen : 1 + b < ss.length := by
            by_contra hc
            have hnone : ss[1 + b]? = none :=
              List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hc)
            rw [hnone] at h2
            simp at h2
          have hj : b < (schedLeafLists (roomCounts B ss)).length := by
            by_contra hc
            have hnone : (schedLeafLists (roomCounts B ss))[b]? = none :=
              List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hc)
            rw [hnone] at h1
            simp at h1
          rw [List.getElem?_eq_getElem hlen] at h2
          have hs0 : s = 0 := by
            have hss1 : ss[1 + b] = s := Option.some.inj h2
            rw [← hss1]
            exact hss _ (List.getElem_mem hlen)
          rw [schedTab_pair hj hlen] at h
          have hF : F' = schedDatum
              (levelOne ((schedLeafLists (roomCounts B ss))[b]'hj)) 1
              ⟨by decide, by decide⟩ ss[1 + b] := (Option.some.inj h).symm
          subst hF
          have hs1 : ss[1 + b] = 0 := hss _ (List.getElem_mem hlen)
          rw [hs1]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hnone : schedTab B ss [a + 1, b] = none := rfl
      rw [hnone] at h
      exact absurd h (by simp)
  · -- q has ≥ 3 elements: the table is empty there.
    rcases a with _ | a
    · have hnone : schedTab B ss (0 :: b :: c :: q) = none := rfl
      rw [hnone] at h
      exact absurd h (by simp)
    · have hnone : schedTab B ss ((a + 1) :: b :: c :: q) = none := rfl
      rw [hnone] at h
      exact absurd h (by simp)

/-- A strategy agrees with the schedule at one state for one tree: it
answers the scheduled moves `(true, 0)` on the tree's first pair play
and `(false, 0)` on its second. This is a per-(state, tree) condition:
it cannot hold for all three trees at one state, since trees `0` and
`2` demand opposite answers at the shared pair play `1` — it is the
condition the stepping tree must meet at the state where it steps.
(R-σ) route, per the 2026-12-08 ruling: schedule-consistency is the
assembly's explicit hypothesis on σ, discharged in (R-win) by the
winning-σ construction; it is strictly stronger than
bound-respecting. -/
def ArchitectStrategy.ScheduleConsistentAt (σ : ArchitectStrategy)
    (S : ThreeIterState) (t : Fin 3) : Prop :=
  σ (S.plays (treeGamePair t 0)) = (true, 0) ∧
  σ (S.plays (treeGamePair t 1)) = (false, 0)

/-- Schedule-consistency at a state discharges `MatchedAt` there, when
both tabs are the scheduled ones: the tree tab's datum at any
designated position is a zero-sum scheduled datum, and every
σ-generated datum reads σ's answers at the state's current plays —
which the consistency hypothesis says are the scheduled moves. The
designated-position hypothesis is not needed for this direction: every
defined datum of the scheduled table already has the six fields. -/
theorem SigmaGenTable.matchedAt_of_scheduleConsistentAt
    {T : SigmaGenTable} {S : ThreeIterState} {t : Fin 3}
    (hT : T.tab = schedTripleTab)
    (htab : ∀ t' : Fin 3, (S.trees t').tab =
      schedTab t'.val (0 :: List.replicate (t'.val + 2) 0))
    (hcons : T.σ.ScheduleConsistentAt S t) :
    SigmaGenTable.MatchedAt T S t := by
  obtain ⟨hc1, hc2⟩ := hcons
  intro q F' _hdes htabq q₂ F hgen
  have hF' := schedTab_fields_of_all_zero (B := t.val)
    (ss := 0 :: List.replicate (t.val + 2) 0)
    (zero_mem_zero_cons_replicate t.val)
    (by rw [htab t] at htabq; exact htabq)
  obtain ⟨hm1', hd1', hg1', hm2', hd2', hg2'⟩ := hF'
  have hgen2 : (T.tab q₂).map (sigmaGenData T.σ S t) = some F := hgen
  rw [hT] at hgen2
  rcases q₂ with _ | ⟨t', q⟩
  · have hnone : schedTripleTab [] = none := rfl
    rw [hnone] at hgen2
    simp at hgen2
  · rw [schedTripleTab_cons] at hgen2
    cases hq : schedTab t' (0 :: List.replicate (t' + 2) 0) q with
    | none =>
      rw [hq] at hgen2
      simp at hgen2
    | some F₀ =>
      rw [hq] at hgen2
      have hF : F = sigmaGenData T.σ S t F₀ := (Option.some.inj hgen2).symm
      obtain ⟨hm1₀, hd1₀, hg1₀, hm2₀, hd2₀, hg2₀⟩ :=
        schedTab_fields_of_all_zero (B := t')
          (ss := 0 :: List.replicate (t' + 2) 0)
          (zero_mem_zero_cons_replicate t') hq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hm1', hF, sigmaGenData_moves₁, hc1]
      · rw [hd1', hF, sigmaGenData_d₁, hc1]
      · rw [hg1', hF, sigmaGenData_gSucc₁, hg1₀]
      · rw [hm2', hF, sigmaGenData_moves₂, hc2]
      · rw [hd2', hF, sigmaGenData_d₂, hc2]
      · rw [hg2', hF, sigmaGenData_gSucc₂, hg2₀]

/-- `MatchedAt` fails at the scheduled initial state for *every* σ,
not just the constant silent one: both pair plays through any tree are
`[]` there, so the template's `moves₁ = true` and `moves₂ = false`
would force `(σ []).1` to be both `true` and `false`. Hence the
replay-chain theorem's matching hypothesis can never be discharged at
the initial state itself — only at the mid-round states, where the
plays have diverged. This sharpens `matchedAt_false_of_const_false`
from one counterexample to a universal impossibility. -/
theorem SigmaGenTable.not_matchedAt_initial
    {σ : ArchitectStrategy} {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ¬ SigmaGenTable.MatchedAt ⟨σ, schedTripleTab⟩
      (schedTripleInitial fund hfund) t := by
  intro hmatch
  have hdes : ((schedTripleInitial fund hfund).trees t).build.IsDesignated [0] :=
    BuildState.isDesignated_zero_of_initial
      (schedTripleInitial_trees_created hfund t)
      (schedTripleInitial_trees_nextSlot hfund t)
      (by have hq := schedTripleInitial_trees_quota hfund t; omega)
  have htab : ((schedTripleInitial fund hfund).trees t).tab [0] =
      some (schedTripleDatum t) :=
    schedTripleInitial_trees_tab_zero hfund t
  have hgen : (⟨σ, schedTripleTab⟩ : SigmaGenTable).genData
        (schedTripleInitial fund hfund) t [t.val, 0] =
      some (sigmaGenData σ (schedTripleInitial fund hfund) t (schedTripleDatum t)) :=
    SigmaGenTable.genData_of_tab (schedTripleTab_zero t)
  obtain ⟨hm1, -, -, hm2, -, -⟩ :=
    hmatch [0] (schedTripleDatum t) hdes htab [t.val, 0] _ hgen
  rw [sigmaGenData_moves₁] at hm1
  rw [sigmaGenData_moves₂] at hm2
  rw [schedTripleInitial_plays_empty] at hm1
  rw [schedTripleInitial_plays_empty] at hm2
  have e1 : (schedTripleDatum t).moves₁ = true := rfl
  have e2 : (schedTripleDatum t).moves₂ = false := rfl
  rw [e1] at hm1
  rw [e2] at hm2
  rw [← hm1] at hm2
  exact Bool.noConfusion hm2

/-- A focus step keeps the table. -/
theorem IterState.step_tab (G : IterState) (p : List ℕ) (F : FocusData)
    (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ) :
    (G.step p F Tp nq Xi Xj).tab = G.tab := rfl

/-- Synchronising two rounds keeps the table. -/
theorem IterState.syncTwoRounds_tab {G : IterState} {k₁ k₂ : Fin 3}
    (hk : k₁ ≠ k₂) {r₁ r₂ : GameRound} {B : ℕ}
    (hB : G.strong.play.Bounded B)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x)
    (hne₁ : r₁.Δ.Nonempty) (hne₂ : r₂.Δ.Nonempty) :
    (G.syncTwoRounds k₁ k₂ hk r₁ r₂ hB hfresh₁ hfresh₂ hne₁ hne₂).tab =
      G.tab := rfl

/-- A leaf step keeps the table. -/
theorem IterState.leafStep_tab (G : IterState) (p : List ℕ) (n : ℕ)
    (nq : WTree.{0}) :
    (G.leafStep p n nq).tab = G.tab := rfl

/-- A focus step of the three-tree state keeps every tree's table. -/
theorem ThreeIterState.stepFocus_tab (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0})
    (Xi Xj : Finset ℕ) (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) (i : Fin 3) :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).tab = (G.trees i).tab := by
  show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).tab = (G.trees i).tab
  by_cases hi : i = t
  · subst hi
    simp only [ThreeIterState.stepFocusTrees, if_true]
    rw [IterState.syncTwoRounds_tab, IterState.step_tab]
  · simp only [ThreeIterState.stepFocusTrees, hi, if_false]
    rw [IterState.syncTwoRounds_tab]

/-- A leaf step of the three-tree state keeps every tree's table. -/
theorem ThreeIterState.stepLeaf_tab (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) (i : Fin 3) :
    ((G.stepLeaf t p n nq hG hfresh).trees i).tab = (G.trees i).tab := by
  show (G.stepLeafTrees t p n nq hG hfresh i).tab = (G.trees i).tab
  by_cases hi : i = t
  · subst hi
    simp only [ThreeIterState.stepLeafTrees, if_true]
    rw [IterState.syncTwoRounds_tab, IterState.leafStep_tab]
  · simp only [ThreeIterState.stepLeafTrees, hi, if_false]
    rw [IterState.syncTwoRounds_tab]

/-- A focus table step keeps every tree's table. -/
theorem ThreeIterState.stepFocusTableAt_tab {T : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.StepFocusTableAt T G G' t) (i : Fin 3) :
    (G'.trees i).tab = (G.trees i).tab := by
  obtain ⟨p, q, F, Tp, nq, Xi, Xj, hG, hT, hgen, hdata, hstep, rfl⟩ := h
  exact ThreeIterState.stepFocus_tab G t p F Tp nq Xi Xj hG hT i

/-- A table step keeps every tree's table (the leaf case refines σ, not
the tables). -/
theorem ThreeIterState.tableStepAt_tab {T T' : SigmaGenTable}
    {G G' : ThreeIterState} {t : Fin 3}
    (h : ThreeIterState.TableStepAt T T' G G' t) (i : Fin 3) :
    (G'.trees i).tab = (G.trees i).tab := by
  rcases h with ⟨rfl, hfocus⟩ | ⟨p, n, nq, hG, hfresh, hT', hstep, rfl⟩
  · exact ThreeIterState.stepFocusTableAt_tab hfocus i
  · exact ThreeIterState.stepLeaf_tab G t p n nq hG hfresh i

/-- A three-tree state is schedule-reachable: the scheduled initial
state, or one reached from it by a table step or a focus table step. -/
inductive SchedReachable {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) : ThreeIterState → Prop
  | initial : SchedReachable hfund (schedTripleInitial fund hfund)
  | tableStep {T T' : SigmaGenTable} {G G' : ThreeIterState} {t : Fin 3} :
      SchedReachable hfund G → ThreeIterState.TableStepAt T T' G G' t →
        SchedReachable hfund G'
  | focusStep {T : SigmaGenTable} {G G' : ThreeIterState} {t : Fin 3} :
      SchedReachable hfund G → ThreeIterState.StepFocusTableAt T G G' t →
        SchedReachable hfund G'

/-- Every tree of the scheduled initial state carries its scheduled
table. -/
theorem schedTripleInitial_trees_tab {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) (t : Fin 3) :
    ((schedTripleInitial fund hfund).trees t).tab =
      schedTab t.val (0 :: List.replicate (t.val + 2) 0) := by
  rcases fin_three_eq t with rfl | rfl | rfl <;> rfl

/-- Schedule-reachable states carry the scheduled tables: tables are
never changed by steps. -/
theorem schedTabs_of_schedReachable {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) {S : ThreeIterState}
    (hS : SchedReachable hfund S) (t : Fin 3) :
    (S.trees t).tab = schedTab t.val (0 :: List.replicate (t.val + 2) 0) := by
  induction hS with
  | initial => exact schedTripleInitial_trees_tab hfund t
  | tableStep hreach hstep ih =>
    rw [ThreeIterState.tableStepAt_tab hstep t]
    exact ih
  | focusStep hreach hstep ih =>
    rw [ThreeIterState.stepFocusTableAt_tab hstep t]
    exact ih

/-- The assembly-level schedule-consistency hypothesis on a strategy
σ: every canonical balanced round from a schedule-reachable state,
whose table is σ's scheduled table, has its two mid-round states
schedule-consistent for the stepping trees — with the mid-round
table's strategy (which a leaf first step may have refined). (R-win)
must construct a winning σ satisfying this; σ must be simultaneously
winning and schedule-following. -/
def ArchitectStrategy.ScheduleConsistent (σ : ArchitectStrategy) : Prop :=
  ∀ {fund : Ordinal.{0} → ℕ → Ordinal.{0}} (hfund : IsFundSeq fund)
    {T T' : SigmaGenTable} {G G' : ThreeIterState},
    T.σ = σ → T.tab = schedTripleTab →
    SchedReachable hfund G →
    ThreeIterState.CanonicalBalancedRound T T' G G' →
    ∀ (T₁ : SigmaGenTable) (G₁ G₂ : ThreeIterState),
      ThreeIterState.TableStepAt T T₁ G G₁ 0 →
      ThreeIterState.StepFocusTableAt T₁ G₁ G₂ 1 →
      T₁.σ.ScheduleConsistentAt G₁ 1 ∧ T₁.σ.ScheduleConsistentAt G₂ 2

/-- A canonical balanced round is a replay chain, under the assembly's
schedule-consistency hypothesis: the hypothesis discharges the two
matching facts the refactored `balancedRound_replayChain` needs, via
the bridge lemma, since the mid-round states carry the scheduled
tables. -/
theorem ThreeIterState.canonicalBalancedRound_replayChain_of_scheduleConsistent
    {σ : ArchitectStrategy} {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund)
    (hcons : σ.ScheduleConsistent)
    {T T' : SigmaGenTable} {G G' : ThreeIterState}
    (hTσ : T.σ = σ) (hTtab : T.tab = schedTripleTab)
    (hreach : SchedReachable hfund G)
    (h : ThreeIterState.CanonicalBalancedRound T T' G G')
    (k : Fin 3) :
    ∃ (ra rb : GameRound) (Gm : ThreeIterState),
      G'.plays k = G.plays k ++ [ra, rb] ∧
      ReplayChain k G Gm [ra, rb] ∧ Gm.plays k = G'.plays k := by
  have hmid := hcons hfund hTσ hTtab hreach h
  obtain ⟨T₁, T₂, G₁, G₂, hstep₁, ⟨hT₂eq, hstep₂⟩, ⟨hT'eq, hstep₃⟩⟩ := h
  obtain ⟨hcons₁, hcons₂⟩ := hmid T₁ G₁ G₂ hstep₁ hstep₂
  have htab₁ : T₁.tab = schedTripleTab := by
    rcases hstep₁ with ⟨hT₁eq, -⟩ | ⟨p, n, nq, hG, hfresh, hT₁eq, hstep, rfl⟩
    · rw [hT₁eq]; exact hTtab
    · rw [hT₁eq]; exact hTtab
  have htabG₁ : ∀ t' : Fin 3, (G₁.trees t').tab =
      schedTab t'.val (0 :: List.replicate (t'.val + 2) 0) := by
    intro t'
    rw [ThreeIterState.tableStepAt_tab hstep₁ t']
    exact schedTabs_of_schedReachable hfund hreach t'
  have htabG₂ : ∀ t' : Fin 3, (G₂.trees t').tab =
      schedTab t'.val (0 :: List.replicate (t'.val + 2) 0) := by
    intro t'
    rw [ThreeIterState.stepFocusTableAt_tab hstep₂ t']
    exact htabG₁ t'
  have hmatch₁ : SigmaGenTable.MatchedAt T₁ G₁ 1 :=
    SigmaGenTable.matchedAt_of_scheduleConsistentAt htab₁ htabG₁ hcons₁
  have hmatch₂ : SigmaGenTable.MatchedAt T₂ G₂ 2 := by
    subst hT₂eq
    exact SigmaGenTable.matchedAt_of_scheduleConsistentAt htab₁ htabG₂ hcons₂
  exact ThreeIterState.balancedRound_replayChain (T := T) (G := G) (G' := G')
    (t₁ := 0) (t₂ := 1) (t₃ := 2) (T₁ := T₁) (T₂ := T₂) (G₁ := G₁) (G₂ := G₂)
    (by decide) (by decide) (by decide) hstep₁ hstep₂ hstep₃ hmatch₁ hmatch₂ k

end ScheduleConsistency

end Erdos592
