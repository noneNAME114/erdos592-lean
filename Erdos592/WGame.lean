/-
Brick 4 (part 1): the simultaneous game frame — moves, plays, and the
combinatorial core of the one-step construction.

Sources: Schipperus's thesis (`countable.tex`, § "A Game which constructs
pairs of elements of W_β", § "The Ramsey dichotomy", and the simultaneous
three-game construction at the end), and our paper (`erdos592_paper.tex`,
§2.3–2.4 "The game and the dichotomy strategy" / "Simultaneous plays and
compatibility", §4 "Stage extension", Lemma `lem:trichotomy`,
Lemma `lem:onestep`, Theorem `thm:ext`).

Formalisation decisions:

* A round of the single game is a `GameRound`: whether the Architect
  moves at this node, his number `d` (if he moves), whether the node is
  a successor node in the relevant `G`-set, and the Builder label `Δ`,
  with the cardinality rule of the game as a field (`hcard`):
  `|Δ| = d + 1` if the Architect moves, `|Δ| = 2` if he does not move
  and the node is a `G`-successor, `|Δ| = 1` otherwise (paper §2.3).
  The three forms (a)/(b)/(c) of an Architect move are recorded as
  `MoveKind` data on `ArchMove`; their ladder-map semantics (below the
  first ladder member, or at the label determined by `δ_x`) belongs to
  a later block, once the ladder maps are in the game state.

* A play is a list of rounds; `IsHBig` is the "Builder plays
  sufficiently large" condition: every value written later exceeds
  every value written earlier (`List.Pairwise`). Appending a round
  whose values are all fresh preserves `H`-bigness
  (`GamePlay.isHBig_snoc`), and maxima strictly increase along a play
  (`isHBig_max'_lt_of_cons`).

* At a focus node each of the two games through the node is in one of
  two states (`GameState`: Architect moves, or silent); the demand
  trichotomy of the paper (Lemma `lem:trichotomy`) is the classification
  into (J0)/(J1)/(J2) (`DemandForm`, `demandForm` and its `iff` lemmas).

* A simultaneous label (`SimLabel`) is a pair of nonempty finite sets
  with a common maximum — condition (C1′) of the paper. At a terminal
  node the two labels coincide (`SimLabel.terminal`).

* The combinatorial core of Lemma `lem:onestep` (the one-step
  construction) is `exists_simLabel_of_cards`: for any prescribed
  cardinalities `a + 1`, `b + 1` and any bound `B` on the values used
  so far, there are two labels with those cardinalities, a common
  maximum `M > B`, all other values fresh (`> B`), the non-maximum
  values of the two labels in disjoint blocks with the first label's
  block below the second's (the (J1) lower/upper split), and, for
  every `f ≤ a` (resp. `f ≤ b`), a forced subset of `f` values realising
  the forced splitting positions in their relative order (an initial
  segment of the fresh values). The construction is explicit:
  `Δᵢ = Icc (B+1) (B+a) ∪ {M}`, `Δⱼ = Icc (B+a+1) (B+a+b) ∪ {M}`
  with `M = B + a + b + 1`.

Brick 4 (part 2): the partial-play state (S1)–(S5) and the one-step
extension for given focus data.

* A focus position (S4) is a node together with a successor-slot index
  (`FocusPosition`); the designation rule (first uncreated successor
  position in building order) is a property of the process, formalized
  with brick 6.
* The data at a focus position (S5) is `FocusData`: the successor label
  (one of `3`, `2`, `1`), the two games' demand data (whether the
  Architect moves, his number `d`, whether the node is a `G`-successor),
  the forced sets `Fi` / `Fj` (sets of successor *positions*), and at
  most one outstanding declaration from each game. Its demand form is
  the trichotomy (`FocusData.demand_eq_J*_iff`); its legality bound is
  `|Fi| ≤ a`, `|Fj| ≤ b` (`FocusData.Legal`, Lemma `lem:onestep`); its
  declaration count `φ(x)` satisfies `φ(x) ≤ 2`, and the reservation
  inequality `ρ ≤ φ ≤ 2 ≤ cardA + cardB` holds
  (`FocusData.reservation_le`).
* A forced set of positions is realized by fresh values in relative
  order via an order isomorphism between equal-cardinality finite sets
  (`exists_strictMono_map_of_card_eq`); hence
  `exists_simLabel_realizing_forced` (the construction half of Lemma
  `lem:onestep`) and `exists_legal_focusStep` (the constructive content
  of (EXT) at one focus position: every `σ`-compatible focus datum
  admits a legal focus step). The full (EXT) — extracting such a datum
  from an incomplete partial play satisfying (S1)–(S3) — additionally
  needs the focus-position designation (S4) and the strong invariant
  (S3); those arrive with brick 6.

Brick 4 (part 3): the focus-position designation (S4) and the strong
invariant's state components. Positions are paths from the root (lists
of child indices); the building order on positions is `PosLt`
(`List.Lex` on the child-index order), proved a strict total order
(`posLt_irrefl` / `posLt_trans` / `posLt_trichotomy`, with the
strict-prefix and common-prefix comparison lemmas). A built region of
one tree is a `BuildState` (finite created-position set + remaining
quota per node); its pending positions are the next uncreated successor
slots of positive-quota nodes (`nextSlot`, the least missing slot);
the (S4) designation is the lex-first pending position
(`BuildState.IsDesignated`, exists + unique). The two process branches
are proved (preservation note §3.4): if the last created node still has
quota, its next slot is designated (`designated_of_last_pos`); if not,
the next slot of the deepest positive-quota ancestor is
(`designated_of_deepest`, with `exists_deepest_posAncestor`). The
proofs use the chain invariant (CH) (positive-quota nodes form an
ancestor chain of the last created node), prefix-closedness, and the
per-parent initial-segment invariant. The (E)/(Q) state components of
(S3) (§5 of the paper) are the next block.

* A partial simultaneous play (`PartialPlay`) is the state skeleton for
  (S1)/(S2): finitely many focalized nodes, each carrying its
  simultaneous label ((C1′) by construction), and the three
  pair-projection plays, each `H`-big.
-/

import Erdos592.WLex
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort

open Classical

universe u

namespace Erdos592

section GameMoves

/-- The three forms of an Architect move (paper §2.3, forms (a), (b), (c)
in the source): away from the subtree below `x`; below `x` at a prescribed
label below the first ladder member; below `x` at the label determined by
`δ_x` and the collapsible-ladder maps. -/
inductive MoveKind : Type
  | away : MoveKind
  | belowFirst : ℕ → MoveKind
  | belowDelta : MoveKind

/-- An Architect move at a node: he chooses `d ∈ ω` and declares the type
of his next move. -/
structure ArchMove where
  d : ℕ
  kind : MoveKind

/-- The state of one of the two games through a focus node: the Architect
either moves at this node or is silent there. -/
inductive GameState
  | archMoves
  | silent

/-- The demand trichotomy at a focus node (paper Lemma `lem:trichotomy`):
(J1) the Architect moves in both games through the node; (J2) in exactly
one of them; (J0) in neither. -/
inductive DemandForm
  | J0
  | J1
  | J2

/-- The demand form of a pair of game states. -/
def demandForm : GameState → GameState → DemandForm
  | .archMoves, .archMoves => .J1
  | .archMoves, .silent => .J2
  | .silent, .archMoves => .J2
  | .silent, .silent => .J0

theorem demandForm_eq_J1_iff {s₁ s₂ : GameState} :
    demandForm s₁ s₂ = .J1 ↔ s₁ = .archMoves ∧ s₂ = .archMoves := by
  cases s₁ <;> cases s₂ <;> simp [demandForm]

theorem demandForm_eq_J0_iff {s₁ s₂ : GameState} :
    demandForm s₁ s₂ = .J0 ↔ s₁ = .silent ∧ s₂ = .silent := by
  cases s₁ <;> cases s₂ <;> simp [demandForm]

theorem demandForm_eq_J2_iff {s₁ s₂ : GameState} :
    demandForm s₁ s₂ = .J2 ↔
      (s₁ = .archMoves ∧ s₂ = .silent) ∨ (s₁ = .silent ∧ s₂ = .archMoves) := by
  cases s₁ <;> cases s₂ <;> simp [demandForm]

/-- Every pair of game states is in exactly one of the three demand forms. -/
theorem demandForm_cases (s₁ s₂ : GameState) :
    demandForm s₁ s₂ = .J0 ∨ demandForm s₁ s₂ = .J1 ∨
      demandForm s₁ s₂ = .J2 := by
  cases s₁ <;> cases s₂ <;> simp [demandForm]

/-- The cardinality rule of the game (paper §2.3): if the Architect moves
at `x` then `|Δ_x| = d + 1`; if he does not move then `|Δ_x| = 2` when `x`
is a successor node in the relevant `G`-set, and `|Δ_x| = 1` otherwise. -/
def prescribedCard (archMoves : Bool) (d : ℕ) (gSucc : Bool) : ℕ :=
  if archMoves then d + 1 else if gSucc then 2 else 1

theorem prescribedCard_pos (m : Bool) (d : ℕ) (g : Bool) :
    0 < prescribedCard m d g := by
  cases m <;> cases g <;> simp [prescribedCard]

theorem prescribedCard_arch (d : ℕ) (g : Bool) :
    prescribedCard true d g = d + 1 := by simp [prescribedCard]

theorem prescribedCard_silent_succ (d : ℕ) :
    prescribedCard false d true = 2 := by simp [prescribedCard]

theorem prescribedCard_silent_nonsucc (d : ℕ) :
    prescribedCard false d false = 1 := by simp [prescribedCard]

end GameMoves

section Plays

/-- "Builder plays sufficiently large": in a list of successive `Δ`-labels,
every value written later exceeds every value written earlier. -/
def IsHBig (l : List (Finset ℕ)) : Prop :=
  l.Pairwise fun A B => ∀ a ∈ A, ∀ b ∈ B, a < b

theorem isHBig_nil : IsHBig [] := List.Pairwise.nil

theorem isHBig_singleton (Δ : Finset ℕ) : IsHBig [Δ] :=
  List.pairwise_singleton _ Δ

theorem isHBig_append {l₁ l₂ : List (Finset ℕ)} :
    IsHBig (l₁ ++ l₂) ↔ IsHBig l₁ ∧ IsHBig l₂ ∧
      ∀ A ∈ l₁, ∀ B ∈ l₂, ∀ a ∈ A, ∀ b ∈ B, a < b :=
  List.pairwise_append

/-- Maxima strictly increase along an `H`-big play. -/
theorem isHBig_max'_lt_of_cons {A B : Finset ℕ} {l : List (Finset ℕ)}
    (h : IsHBig (A :: B :: l)) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.max' hA < B.max' hB := by
  have hAB := (List.pairwise_cons.mp h).1 B (by simp)
  exact hAB _ (Finset.max'_mem A hA) _ (Finset.max'_mem B hB)

/-- One round of the single game: the Architect's move status, his number
`d`, whether the node is a `G`-successor, and the Builder label `Δ`,
subject to the cardinality rule. -/
structure GameRound where
  movesArch : Bool
  d : ℕ
  gSucc : Bool
  Δ : Finset ℕ
  hcard : Δ.card = prescribedCard movesArch d gSucc

theorem GameRound.card_eq_of_movesArch {r : GameRound} (h : r.movesArch = true) :
    r.Δ.card = r.d + 1 := by rw [r.hcard, h]; simp [prescribedCard]

theorem GameRound.card_eq_of_silent_succ {r : GameRound} (h : r.movesArch = false)
    (hg : r.gSucc = true) : r.Δ.card = 2 := by rw [r.hcard, h, hg]; simp [prescribedCard]

theorem GameRound.card_eq_of_silent_nonsucc {r : GameRound} (h : r.movesArch = false)
    (hg : r.gSucc = false) : r.Δ.card = 1 := by rw [r.hcard, h, hg]; simp [prescribedCard]

theorem GameRound.card_pos (r : GameRound) : 0 < r.Δ.card := by
  rw [r.hcard]; exact prescribedCard_pos _ _ _

/-- A play of the single game: a list of rounds. -/
abbrev GamePlay := List GameRound

/-- A play is `H`-big when its successive `Δ`-labels are. -/
def GamePlay.IsHBig (p : GamePlay) : Prop := Erdos592.IsHBig (p.map fun r => r.Δ)

/-- Appending a round whose values are all fresh preserves `H`-bigness:
the Builder's fresh choice at each step keeps the play `H`-big. -/
theorem GamePlay.isHBig_snoc {p : GamePlay} {r : GameRound} (hp : p.IsHBig)
    (hfresh : ∀ r' ∈ p, ∀ x ∈ r'.Δ, ∀ y ∈ r.Δ, x < y) :
    (p ++ [r]).IsHBig := by
  unfold GamePlay.IsHBig
  rw [List.map_append, List.map_cons, List.map_nil, isHBig_append]
  refine ⟨hp, isHBig_singleton _, ?_⟩
  intro A hA B hB a ha b hb
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hA
  rw [List.mem_singleton] at hB
  subst hB
  exact hfresh r' hr' a ha b hb

end Plays

section Simultaneous

/-- A simultaneous label at a focus node: the two `Δ`-labels of the node,
one for each of the two games through its tree, with a common maximum —
condition (C1′) of the paper. -/
structure SimLabel where
  Δi : Finset ℕ
  Δj : Finset ℕ
  hi : Δi.Nonempty
  hj : Δj.Nonempty
  hmax : Δi.max' hi = Δj.max' hj

/-- The common maximum of the two labels. -/
def SimLabel.commonMax (L : SimLabel) : ℕ := L.Δi.max' L.hi

theorem SimLabel.commonMax_mem_i (L : SimLabel) : L.commonMax ∈ L.Δi :=
  Finset.max'_mem _ _

theorem SimLabel.commonMax_mem_j (L : SimLabel) : L.commonMax ∈ L.Δj := by
  show L.Δi.max' L.hi ∈ L.Δj
  rw [L.hmax]
  exact Finset.max'_mem _ _

theorem SimLabel.le_commonMax_i (L : SimLabel) {x : ℕ} (hx : x ∈ L.Δi) :
    x ≤ L.commonMax :=
  Finset.le_max' _ _ hx

theorem SimLabel.le_commonMax_j (L : SimLabel) {x : ℕ} (hx : x ∈ L.Δj) :
    x ≤ L.commonMax := by
  have h : x ≤ L.Δj.max' L.hj := Finset.le_max' _ _ hx
  rw [← L.hmax] at h
  exact h

theorem SimLabel.union_max (L : SimLabel) (h : (L.Δi ∪ L.Δj).Nonempty) :
    (L.Δi ∪ L.Δj).max' h = L.commonMax := by
  rw [Finset.max'_eq_iff]
  refine ⟨?_, ?_⟩
  · exact Finset.mem_union_left _ L.commonMax_mem_i
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact L.le_commonMax_i hx
    · exact L.le_commonMax_j hx

/-- At a terminal node the two labels coincide (paper §2.4). -/
theorem SimLabel.terminal (n : ℕ) :
    ∃ L : SimLabel, L.Δi = {n} ∧ L.Δj = {n} := by
  refine ⟨⟨{n}, {n}, ⟨n, Finset.mem_singleton_self n⟩,
    ⟨n, Finset.mem_singleton_self n⟩, ?_⟩, rfl, rfl⟩
  simp [Finset.max'_singleton]

/-- The leaf label at a terminal node: both components are the singleton
terminal value (paper §2.4; `Region.exact_leaf` forces exactly this
form). This is the label a leaf step writes — no focus data is involved,
since a focus datum's label lies in `1 … 3` while a leaf is labelled
`0`. -/
def SimLabel.leafLabel (n : ℕ) : SimLabel where
  Δi := {n}
  Δj := {n}
  hi := ⟨n, Finset.mem_singleton_self n⟩
  hj := ⟨n, Finset.mem_singleton_self n⟩
  hmax := by simp [Finset.max'_singleton]

theorem SimLabel.leafLabel_i (n : ℕ) : (SimLabel.leafLabel n).Δi = {n} := rfl

theorem SimLabel.leafLabel_j (n : ℕ) : (SimLabel.leafLabel n).Δj = {n} := rfl

theorem SimLabel.leafLabel_commonMax (n : ℕ) :
    (SimLabel.leafLabel n).commonMax = n := by
  simp [SimLabel.commonMax, SimLabel.leafLabel, Finset.max'_singleton]

/-- The first label in the one-step construction: the fresh values in
`[B+1, B+a]` together with the common maximum `M`. -/
def stepLabelI (a B M : ℕ) : Finset ℕ := Finset.Icc (B + 1) (B + a) ∪ {M}

/-- The second label in the one-step construction: the fresh values in
`[B+a+1, B+a+b]` together with the common maximum `M`. -/
def stepLabelJ (a b B M : ℕ) : Finset ℕ := Finset.Icc (B + a + 1) (B + a + b) ∪ {M}

theorem stepLabelI_mem {a B M x : ℕ} :
    x ∈ stepLabelI a B M ↔ (B + 1 ≤ x ∧ x ≤ B + a) ∨ x = M := by
  unfold stepLabelI
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]

theorem stepLabelJ_mem {a b B M y : ℕ} :
    y ∈ stepLabelJ a b B M ↔ (B + a + 1 ≤ y ∧ y ≤ B + a + b) ∨ y = M := by
  unfold stepLabelJ
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]

theorem stepLabelI_card {a B M : ℕ} (hM : B + a < M) :
    (stepLabelI a B M).card = a + 1 := by
  unfold stepLabelI
  have hdisj : Disjoint (Finset.Icc (B + 1) (B + a)) ({M} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_Icc, not_and]
    intro h1 h2
    omega
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc, Finset.card_singleton]
  omega

theorem stepLabelJ_card {a b B M : ℕ} (hM : B + a + b < M) :
    (stepLabelJ a b B M).card = b + 1 := by
  unfold stepLabelJ
  have hdisj : Disjoint (Finset.Icc (B + a + 1) (B + a + b)) ({M} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_Icc, not_and]
    intro h1 h2
    omega
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc, Finset.card_singleton]
  omega

theorem stepLabelI_max' {a B M : ℕ} (hM : B + a < M)
    (hne : (stepLabelI a B M).Nonempty) : (stepLabelI a B M).max' hne = M := by
  rw [Finset.max'_eq_iff]
  refine ⟨?_, ?_⟩
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self M)
  · intro x hx
    rw [stepLabelI_mem] at hx
    rcases hx with ⟨-, hxb⟩ | h2
    · omega
    · omega

theorem stepLabelJ_max' {a b B M : ℕ} (hM : B + a + b < M)
    (hne : (stepLabelJ a b B M).Nonempty) : (stepLabelJ a b B M).max' hne = M := by
  rw [Finset.max'_eq_iff]
  refine ⟨?_, ?_⟩
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self M)
  · intro y hy
    rw [stepLabelJ_mem] at hy
    rcases hy with ⟨-, hyb⟩ | h2
    · omega
    · omega

/-- Every non-maximum value of the first label is fresh (`> B`). -/
theorem stepLabelI_fresh {a B M x : ℕ} (hx : x ∈ stepLabelI a B M) (hxM : x ≠ M) :
    B < x := by
  rw [stepLabelI_mem] at hx
  rcases hx with ⟨h1, -⟩ | h2
  · omega
  · exact absurd h2 hxM

/-- Every non-maximum value of the second label is fresh (`> B`). -/
theorem stepLabelJ_fresh {a b B M y : ℕ} (hy : y ∈ stepLabelJ a b B M)
    (hyM : y ≠ M) : B < y := by
  rw [stepLabelJ_mem] at hy
  rcases hy with ⟨h1, -⟩ | h2
  · omega
  · exact absurd h2 hyM

/-- The (J1) lower/upper block split: the non-maximum values of the first
label all lie below those of the second, so the two induced splitting
positions are separated. -/
theorem stepLabels_separate {a b B M x y : ℕ}
    (hx : x ∈ stepLabelI a B M) (hxM : x ≠ M)
    (hy : y ∈ stepLabelJ a b B M) (hyM : y ≠ M) : x < y := by
  rw [stepLabelI_mem] at hx
  rw [stepLabelJ_mem] at hy
  rcases hx with ⟨-, hxb⟩ | h2
  · rcases hy with ⟨hya, -⟩ | h2'
    · omega
    · exact absurd h2' hyM
  · exact absurd h2 hxM

/-- The forced splitting positions of the first label are realised by the
first `f` fresh values, in their relative order: the realising set is an
initial segment of the fresh values of the label. -/
theorem stepLabelI_forced {a B M : ℕ} (hM : B + a < M) {f : ℕ} (hf : f ≤ a) :
    ∃ S : Finset ℕ, S.card = f ∧ S ⊆ (stepLabelI a B M).erase M ∧
      ∀ x ∈ S, ∀ y ∈ (stepLabelI a B M).erase M, y ∉ S → x < y := by
  refine ⟨Finset.Icc (B + 1) (B + f), by rw [Nat.card_Icc]; omega, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_erase]
    have hxI := Finset.mem_Icc.mp hx
    refine ⟨by omega, ?_⟩
    rw [stepLabelI_mem]
    exact Or.inl ⟨hxI.1, by omega⟩
  · intro x hx y hy hyS
    have hxI := Finset.mem_Icc.mp hx
    rw [Finset.mem_erase] at hy
    have hyI : B + 1 ≤ y ∧ y ≤ B + a := by
      rw [stepLabelI_mem] at hy
      rcases hy.2 with ⟨h1, h2⟩ | h2
      · exact ⟨h1, h2⟩
      · exact absurd h2 hy.1
    have hnot : ¬ (B + 1 ≤ y ∧ y ≤ B + f) := fun h => hyS (Finset.mem_Icc.mpr h)
    omega

/-- The forced splitting positions of the second label are realised by the
first `f` fresh values, in their relative order. -/
theorem stepLabelJ_forced {a b B M : ℕ} (hM : B + a + b < M) {f : ℕ} (hf : f ≤ b) :
    ∃ S : Finset ℕ, S.card = f ∧ S ⊆ (stepLabelJ a b B M).erase M ∧
      ∀ x ∈ S, ∀ y ∈ (stepLabelJ a b B M).erase M, y ∉ S → x < y := by
  refine ⟨Finset.Icc (B + a + 1) (B + a + f), by rw [Nat.card_Icc]; omega, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_erase]
    have hyI := Finset.mem_Icc.mp hy
    refine ⟨by omega, ?_⟩
    rw [stepLabelJ_mem]
    exact Or.inl ⟨hyI.1, by omega⟩
  · intro x hx y hy hyS
    have hxI := Finset.mem_Icc.mp hx
    rw [Finset.mem_erase] at hy
    have hyI : B + a + 1 ≤ y ∧ y ≤ B + a + b := by
      rw [stepLabelJ_mem] at hy
      rcases hy.2 with ⟨h1, h2⟩ | h2
      · exact ⟨h1, h2⟩
      · exact absurd h2 hy.1
    have hnot : ¬ (B + a + 1 ≤ y ∧ y ≤ B + a + f) :=
      fun h => hyS (Finset.mem_Icc.mpr h)
    omega

/-- The combinatorial core of the one-step construction (paper Lemma
`lem:onestep`): for any prescribed cardinalities `a + 1`, `b + 1` and any
bound `B` on the values used so far, there is a simultaneous label with
those cardinalities, a fresh common maximum `M > B`, all other values
fresh, the two non-maximum blocks separated, and every forced count
realised by an initial segment of fresh values in relative order. -/
theorem exists_simLabel_of_cards (a b B : ℕ) :
    ∃ L : SimLabel, L.Δi.card = a + 1 ∧ L.Δj.card = b + 1 ∧
      B < L.commonMax ∧
      (∀ x ∈ L.Δi, x ≠ L.commonMax → B < x) ∧
      (∀ x ∈ L.Δj, x ≠ L.commonMax → B < x) ∧
      (∀ x ∈ L.Δi, x ≠ L.commonMax → ∀ y ∈ L.Δj, y ≠ L.commonMax → x < y) ∧
      (∀ f ≤ a, ∃ S : Finset ℕ, S.card = f ∧ S ⊆ L.Δi.erase L.commonMax ∧
        ∀ x ∈ S, ∀ y ∈ L.Δi.erase L.commonMax, y ∉ S → x < y) ∧
      (∀ f ≤ b, ∃ S : Finset ℕ, S.card = f ∧ S ⊆ L.Δj.erase L.commonMax ∧
        ∀ x ∈ S, ∀ y ∈ L.Δj.erase L.commonMax, y ∉ S → x < y) := by
  set M := B + a + b + 1 with hMdef
  have hMi : B + a < M := by omega
  have hMj : B + a + b < M := by omega
  have hneI : (stepLabelI a B M).Nonempty :=
    ⟨M, Finset.mem_union_right _ (Finset.mem_singleton_self M)⟩
  have hneJ : (stepLabelJ a b B M).Nonempty :=
    ⟨M, Finset.mem_union_right _ (Finset.mem_singleton_self M)⟩
  have hmaxI : (stepLabelI a B M).max' hneI = M := stepLabelI_max' hMi hneI
  have hmaxJ : (stepLabelJ a b B M).max' hneJ = M := stepLabelJ_max' hMj hneJ
  let L : SimLabel :=
    ⟨stepLabelI a B M, stepLabelJ a b B M, hneI, hneJ, by rw [hmaxI, hmaxJ]⟩
  have hcm : L.commonMax = M := hmaxI
  refine ⟨L, stepLabelI_card hMi, stepLabelJ_card hMj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcm]; omega
  · intro x hx hxM
    rw [hcm] at hxM
    exact stepLabelI_fresh hx hxM
  · intro y hy hyM
    rw [hcm] at hyM
    exact stepLabelJ_fresh hy hyM
  · intro x hx hxM y hy hyM
    rw [hcm] at hxM hyM
    exact stepLabels_separate hx hxM hy hyM
  · intro f hf
    obtain ⟨S, hcard, hsub, hinit⟩ := stepLabelI_forced hMi hf
    refine ⟨S, hcard, ?_, ?_⟩
    · rw [hcm]; exact hsub
    · intro x hx y hy hyS
      rw [hcm] at hy
      exact hinit x hx y hy hyS
  · intro f hf
    obtain ⟨S, hcard, hsub, hinit⟩ := stepLabelJ_forced hMj hf
    refine ⟨S, hcard, ?_, ?_⟩
    · rw [hcm]; exact hsub
    · intro x hx y hy hyS
      rw [hcm] at hy
      exact hinit x hx y hy hyS

end Simultaneous

section FocusState

/-- A focus position (S4): a node together with the index of one of its
successor slots. The designation rule — the first uncreated successor
position, in building order, of a node with remaining quota — is a
property of the process; it is formalized with brick 6. Positions are
recorded here so that `FocusData` can be attached to one. -/
abbrev FocusPosition := WTree.{u} × ℕ

/-- The data at a focus position (paper §4, (S5)): the successor label of
the node to be created (one of `3`, `2`, `1` at `γ = 3`), the two games'
demand data (whether the Architect moves, his number `d`, whether the
node is a `G`-successor), the forced sets `Fi` / `Fj` — sets of successor
*positions* that must be splitting positions, not sets of values — and
at most one outstanding declaration from each game, recorded by its
target node index (`none` = no outstanding declaration). -/
structure FocusData where
  pos : FocusPosition
  label : ℕ
  hlabel : 1 ≤ label ∧ label ≤ 3
  moves₁ : Bool
  moves₂ : Bool
  d₁ : ℕ
  d₂ : ℕ
  gSucc₁ : Bool
  gSucc₂ : Bool
  Fi : Finset ℕ
  Fj : Finset ℕ
  decl₁ : Option ℕ
  decl₂ : Option ℕ

/-- The prescribed cardinality of the first label at the focus node
(paper §2.3 cardinality rule). -/
def FocusData.cardA (F : FocusData) : ℕ := prescribedCard F.moves₁ F.d₁ F.gSucc₁

/-- The prescribed cardinality of the second label. -/
def FocusData.cardB (F : FocusData) : ℕ := prescribedCard F.moves₂ F.d₂ F.gSucc₂

/-- One less than the prescribed cardinality: the number `a` of the paper
(`|F_i| ≤ a` is the legality bound). -/
def FocusData.boundA (F : FocusData) : ℕ :=
  if F.moves₁ then F.d₁ else if F.gSucc₁ then 1 else 0

/-- One less than the second prescribed cardinality. -/
def FocusData.boundB (F : FocusData) : ℕ :=
  if F.moves₂ then F.d₂ else if F.gSucc₂ then 1 else 0

theorem FocusData.boundA_add_one (F : FocusData) : F.boundA + 1 = F.cardA := by
  cases hm : F.moves₁ <;> cases hg : F.gSucc₁ <;>
    simp [FocusData.boundA, FocusData.cardA, prescribedCard, hm, hg]

theorem FocusData.boundB_add_one (F : FocusData) : F.boundB + 1 = F.cardB := by
  cases hm : F.moves₂ <;> cases hg : F.gSucc₂ <;>
    simp [FocusData.boundB, FocusData.cardB, prescribedCard, hm, hg]

/-- The `Bool` form of a `GameState`. -/
def GameState.ofBool : Bool → GameState
  | true => .archMoves
  | false => .silent

theorem GameState.ofBool_eq_archMoves_iff {b : Bool} :
    GameState.ofBool b = .archMoves ↔ b = true := by
  cases b <;> simp [GameState.ofBool]

theorem GameState.ofBool_eq_silent_iff {b : Bool} :
    GameState.ofBool b = .silent ↔ b = false := by
  cases b <;> simp [GameState.ofBool]

/-- The demand form at the focus node (paper Lemma `lem:trichotomy`). -/
def FocusData.demand (F : FocusData) : DemandForm :=
  demandForm (GameState.ofBool F.moves₁) (GameState.ofBool F.moves₂)

theorem FocusData.demand_eq_J1_iff (F : FocusData) :
    F.demand = .J1 ↔ F.moves₁ = true ∧ F.moves₂ = true := by
  unfold FocusData.demand
  rw [demandForm_eq_J1_iff]
  simp [GameState.ofBool_eq_archMoves_iff]

theorem FocusData.demand_eq_J0_iff (F : FocusData) :
    F.demand = .J0 ↔ F.moves₁ = false ∧ F.moves₂ = false := by
  unfold FocusData.demand
  rw [demandForm_eq_J0_iff]
  simp [GameState.ofBool_eq_silent_iff]

theorem FocusData.demand_eq_J2_iff (F : FocusData) :
    F.demand = .J2 ↔
      (F.moves₁ = true ∧ F.moves₂ = false) ∨
        (F.moves₁ = false ∧ F.moves₂ = true) := by
  unfold FocusData.demand
  rw [demandForm_eq_J2_iff]
  simp [GameState.ofBool_eq_archMoves_iff, GameState.ofBool_eq_silent_iff]

theorem FocusData.demand_cases (F : FocusData) :
    F.demand = .J0 ∨ F.demand = .J1 ∨ F.demand = .J2 :=
  demandForm_cases _ _

/-- The legality bound of Lemma `lem:onestep`: the forced sets fit inside
the prescribed capacities. This is a property of the `σ`-compatible
states used here, not an additional choice by Builder. -/
def FocusData.Legal (F : FocusData) : Prop :=
  F.Fi.card ≤ F.boundA ∧ F.Fj.card ≤ F.boundB

/-- `φ(x)` of the paper: the number of games at the focus node with a free
(outstanding) declaration. -/
def FocusData.declCount (F : FocusData) : ℕ :=
  (if F.decl₁.isSome then 1 else 0) + (if F.decl₂.isSome then 1 else 0)

theorem FocusData.declCount_le_two (F : FocusData) : F.declCount ≤ 2 := by
  have h1 : (if F.decl₁.isSome then 1 else 0) ≤ 1 := by split <;> omega
  have h2 : (if F.decl₂.isSome then 1 else 0) ≤ 1 := by split <;> omega
  unfold FocusData.declCount
  omega

/-- The reservation inequality (paper Lemma `lem:onestep` proof idea and
Lemma `lem:nested`): any reservation demand charging at most one successor
position per outstanding declaration is bounded by the declaration count,
hence by `2`, hence by the total number of successor positions the step
creates. The per-declaration single-charge fact itself is the content of
Lemma `lem:nested`, discharged when declarations are tied to tree
positions in brick 6. -/
theorem FocusData.reservation_le (F : FocusData) {ρ : ℕ}
    (hρ : ρ ≤ F.declCount) : ρ ≤ F.cardA + F.cardB := by
  have hA : 1 ≤ F.cardA := by
    simp only [FocusData.cardA]
    exact prescribedCard_pos _ _ _
  have hB : 1 ≤ F.cardB := by
    simp only [FocusData.cardB]
    exact prescribedCard_pos _ _ _
  have h2 := F.declCount_le_two
  omega

/-- Two finite sets of natural numbers with the same cardinality admit an
order-preserving realization of one inside the other: the values of the
first, in their relative order, are sent to values of the second. This is
how a forced set of *positions* is realized by fresh *values* in relative
order. -/
theorem exists_strictMono_map_of_card_eq {s t : Finset ℕ} (h : s.card = t.card) :
    ∃ φ : ℕ → ℕ, (∀ x ∈ s, φ x ∈ t) ∧
      ∀ x ∈ s, ∀ y ∈ s, x < y → φ x < φ y := by
  classical
  let e : s ≃o t :=
    (Finset.orderIsoOfFin s rfl).symm.trans (Finset.orderIsoOfFin t h.symm)
  refine ⟨fun x => if hx : x ∈ s then (e ⟨x, hx⟩).1 else 0, ?_, ?_⟩
  · intro x hx
    show (if hx : x ∈ s then (e ⟨x, hx⟩).1 else 0) ∈ t
    rw [dif_pos hx]
    exact (e ⟨x, hx⟩).2
  · intro x hx y hy hxy
    show (if hx : x ∈ s then (e ⟨x, hx⟩).1 else 0) <
      (if hy : y ∈ s then (e ⟨y, hy⟩).1 else 0)
    rw [dif_pos hx, dif_pos hy]
    have hlt : (⟨x, hx⟩ : s) < ⟨y, hy⟩ := hxy
    exact e.lt_iff_lt.mpr hlt

/-- The one-step construction with forced sets (paper Lemma `lem:onestep`,
construction half): for any `σ`-compatible focus data — the forced sets
fit the prescribed capacities — and any bound `B` on the values used so
far, there is a simultaneous label with the prescribed cardinalities, a
fresh common maximum `M > B`, all other values fresh, the (J1) lower/upper
block separation, and order-preserving realizations of both forced sets
by fresh values in their relative order. -/
theorem exists_simLabel_realizing_forced (F : FocusData) (hlegal : F.Legal)
    (B : ℕ) :
    ∃ L : SimLabel, L.Δi.card = F.cardA ∧ L.Δj.card = F.cardB ∧
      B < L.commonMax ∧
      (∀ x ∈ L.Δi, x ≠ L.commonMax → B < x) ∧
      (∀ x ∈ L.Δj, x ≠ L.commonMax → B < x) ∧
      (∀ x ∈ L.Δi, x ≠ L.commonMax → ∀ y ∈ L.Δj, y ≠ L.commonMax → x < y) ∧
      (∃ φi : ℕ → ℕ, (∀ x ∈ F.Fi, φi x ∈ L.Δi.erase L.commonMax) ∧
        ∀ x ∈ F.Fi, ∀ y ∈ F.Fi, x < y → φi x < φi y) ∧
      (∃ φj : ℕ → ℕ, (∀ x ∈ F.Fj, φj x ∈ L.Δj.erase L.commonMax) ∧
        ∀ x ∈ F.Fj, ∀ y ∈ F.Fj, x < y → φj x < φj y) := by
  obtain ⟨L, hcardI, hcardJ, hM, hfreshI, hfreshJ, hsep, hforcedI, hforcedJ⟩ :=
    exists_simLabel_of_cards F.boundA F.boundB B
  refine ⟨L, ?_, ?_, hM, hfreshI, hfreshJ, hsep, ?_, ?_⟩
  · rw [← F.boundA_add_one]; exact hcardI
  · rw [← F.boundB_add_one]; exact hcardJ
  · obtain ⟨S, hScard, hSsub, -⟩ := hforcedI F.Fi.card hlegal.1
    obtain ⟨φi, hφmem, hφmono⟩ :=
      exists_strictMono_map_of_card_eq (s := F.Fi) (t := S) hScard.symm
    exact ⟨φi, fun x hx => hSsub (hφmem x hx), hφmono⟩
  · obtain ⟨S, hScard, hSsub, -⟩ := hforcedJ F.Fj.card hlegal.2
    obtain ⟨φj, hφmem, hφmono⟩ :=
      exists_strictMono_map_of_card_eq (s := F.Fj) (t := S) hScard.symm
    exact ⟨φj, fun x hx => hSsub (hφmem x hx), hφmono⟩

/-- One focus step at a focus position: the focus data together with the
two labels chosen at the new node and the maps realizing the forced
positions by fresh values in relative order. -/
structure FocusStep where
  data : FocusData
  label : SimLabel
  φi : ℕ → ℕ
  φj : ℕ → ℕ

/-- Legality of a focus step at bound `B` (all values used so far are `≤ B`):
prescribed cardinalities, a fresh common maximum, all other values fresh,
the (J1) block separation, and the forced positions realized in relative
order. -/
def FocusStep.IsLegal (S : FocusStep) (B : ℕ) : Prop :=
  S.label.Δi.card = S.data.cardA ∧ S.label.Δj.card = S.data.cardB ∧
    B < S.label.commonMax ∧
    (∀ x ∈ S.label.Δi, x ≠ S.label.commonMax → B < x) ∧
    (∀ x ∈ S.label.Δj, x ≠ S.label.commonMax → B < x) ∧
    (∀ x ∈ S.label.Δi, x ≠ S.label.commonMax →
      ∀ y ∈ S.label.Δj, y ≠ S.label.commonMax → x < y) ∧
    (∀ x ∈ S.data.Fi, S.φi x ∈ S.label.Δi.erase S.label.commonMax) ∧
    (∀ x ∈ S.data.Fi, ∀ y ∈ S.data.Fi, x < y → S.φi x < S.φi y) ∧
    (∀ x ∈ S.data.Fj, S.φj x ∈ S.label.Δj.erase S.label.commonMax) ∧
    (∀ x ∈ S.data.Fj, ∀ y ∈ S.data.Fj, x < y → S.φj x < S.φj y)

/-- The one-step extension for given focus data (the constructive content
of (EXT), paper Theorem `thm:ext`, at one focus position): every
`σ`-compatible focus datum admits a legal focus step. The full (EXT) —
extracting such a datum from an incomplete partial play satisfying
(S1)–(S3) — additionally needs the focus-position designation (S4) and
the strong invariant (S3); those arrive with brick 6. -/
theorem exists_legal_focusStep (F : FocusData) (hlegal : F.Legal) (B : ℕ) :
    ∃ S : FocusStep, S.data = F ∧ S.IsLegal B := by
  obtain ⟨L, hcardI, hcardJ, hM, hfreshI, hfreshJ, hsep, hφi, hφj⟩ :=
    exists_simLabel_realizing_forced F hlegal B
  obtain ⟨φi, hφimem, hφimono⟩ := hφi
  obtain ⟨φj, hφjmem, hφjmono⟩ := hφj
  refine ⟨⟨F, L, φi, φj⟩, rfl, ?_⟩
  exact ⟨hcardI, hcardJ, hM, hfreshI, hfreshJ, hsep,
    hφimem, hφimono, hφjmem, hφjmono⟩

/-- A partial simultaneous play (state skeleton for (S1)/(S2)): the finitely
many focalized nodes, each carrying its simultaneous label — (S1), with
(C1′) holding by construction since `SimLabel` carries the common-maximum
field — and the three pair-projection plays, each `H`-big — the checkable
part of (S2). The strategy `σ` and the strong invariant (S3) are not yet
in the state; they arrive with brick 6. -/
structure PartialPlay where
  nodes : List (WTree.{u} × SimLabel)
  plays : Fin 3 → GamePlay
  hHBig : ∀ k, (plays k).IsHBig

/-- (S1)/(C1′): at every focalized node the two labels share a common
maximum. -/
theorem PartialPlay.commonMax_eq (P : PartialPlay) {n : WTree.{u}} {L : SimLabel}
    (_h : (n, L) ∈ P.nodes) : L.Δi.max' L.hi = L.Δj.max' L.hj := L.hmax

end FocusState

section FocusDesignation

/-- The lexicographic order on positions: positions are paths from the
root (lists of child indices); a position precedes another when it is a
strict prefix of it (ancestor first) or when, at the first index where
the two paths differ, its index is smaller. This is `List.Lex` on the
child-index order, i.e. the building order of the paper (S4). -/
abbrev PosLt (p q : List ℕ) : Prop := List.Lex (· < ·) p q

theorem posLt_ne {p q : List ℕ} (h : PosLt p q) : p ≠ q := by
  induction h with
  | nil => simp
  | cons _ ih =>
    intro hcon
    simp only [List.cons.injEq] at hcon
    exact ih hcon.2
  | rel h =>
    intro hcon
    simp only [List.cons.injEq] at hcon
    exact Nat.ne_of_lt h hcon.1

theorem posLt_irrefl (p : List ℕ) : ¬ PosLt p p :=
  fun h => posLt_ne h rfl

theorem posLt_trans {l₁ l₂ l₃ : List ℕ} (h₁ : PosLt l₁ l₂) (h₂ : PosLt l₂ l₃) :
    PosLt l₁ l₃ := by
  induction h₁ generalizing l₃ with
  | nil =>
    cases h₂ with
    | cons h₂' => exact List.Lex.nil
    | rel h => exact List.Lex.nil
  | cons h₁' ih =>
    cases h₂ with
    | cons h₂' => exact List.Lex.cons (ih h₂')
    | rel h => exact List.Lex.rel h
  | rel h =>
    cases h₂ with
    | cons h₂' => exact List.Lex.rel h
    | rel h' => exact List.Lex.rel (Nat.lt_trans h h')

theorem posLt_trichotomy : ∀ l₁ l₂ : List ℕ,
    PosLt l₁ l₂ ∨ l₁ = l₂ ∨ PosLt l₂ l₁ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂
    cases l₂ with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b l₂' => exact Or.inl List.Lex.nil
  | cons a l₁' ih =>
    intro l₂
    cases l₂ with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons b l₂' =>
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (List.Lex.rel h)
      · subst h
        rcases ih l₂' with h' | h' | h'
        · exact Or.inl (List.Lex.cons h')
        · exact Or.inr (Or.inl (by rw [h']))
        · exact Or.inr (Or.inr (List.Lex.cons h'))
      · exact Or.inr (Or.inr (List.Lex.rel h))

/-- A strict prefix precedes its extension in the building order
(ancestor before descendant). -/
theorem posLt_of_strictPrefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) (hne : l₁ ≠ l₂) :
    PosLt l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    obtain ⟨t, ht⟩ := h
    have hne2 : l₂ ≠ [] := fun hc => hne hc.symm
    cases l₂ with
    | nil => exact absurd rfl hne2
    | cons b t' => exact List.Lex.nil
  | cons a l₁' ih =>
    obtain ⟨t, ht⟩ := h
    have ht' : l₂ = a :: (l₁' ++ t) := ht.symm
    have hne' : l₁' ≠ l₁' ++ t := by
      intro hc
      exact hne (by rw [ht']; exact congrArg (a :: ·) hc)
    have hpre : l₁' <+: l₁' ++ t := ⟨t, rfl⟩
    rw [ht']
    exact List.Lex.cons (ih hpre hne')

/-- Comparison at a common prefix: the first differing child index
decides the order. -/
theorem posLt_append_cons_of_lt {c : List ℕ} {a b : ℕ} (h : a < b)
    (r₁ r₂ : List ℕ) : PosLt (c ++ (a :: r₁)) (c ++ (b :: r₂)) := by
  induction c with
  | nil => exact List.Lex.rel h
  | cons x c' ih => exact List.Lex.cons ih

/-- A nonempty finite set of positions has a lex-least element, for any
relation with trichotomy and transitivity. -/
theorem exists_min_of_trichotomy {r : List ℕ → List ℕ → Prop}
    (htri : ∀ a b, r a b ∨ a = b ∨ r b a)
    (htrans : ∀ {a b c}, r a b → r b c → r a c)
    {s : Finset (List ℕ)} (hne : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, m = x ∨ r m x := by
  revert hne
  induction s using Finset.induction with
  | empty =>
    intro hne
    exact absurd hne (by simp)
  | insert a s ha ih =>
    intro hne
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hs
      rcases htri a m with h | h | h
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl rfl
        · refine Or.inr ?_
          rcases hmin x hx with h' | h'
          · rw [← h']; exact h
          · exact htrans h h'
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl rfl
        · rcases hmin x hx with h' | h'
          · exact Or.inl (h.trans h')
          · exact Or.inr (h.symm ▸ h')
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inr h
        · exact hmin x hx
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hse
      refine ⟨a, Finset.mem_insert_self a ∅, fun x hx => ?_⟩
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact absurd hx (Finset.notMem_empty x)

theorem exists_lexMin {s : Finset (List ℕ)} (hne : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, m = x ∨ PosLt m x :=
  exists_min_of_trichotomy posLt_trichotomy (fun h₁ h₂ => posLt_trans h₁ h₂) hne

theorem exists_lexMax {s : Finset (List ℕ)} (hne : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, x = m ∨ PosLt x m := by
  obtain ⟨m, hm, hmin⟩ := exists_min_of_trichotomy (r := fun a b => PosLt b a)
    (htri := fun a b => by
      rcases posLt_trichotomy a b with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h)
    (htrans := fun h₁ h₂ => posLt_trans h₂ h₁) hne
  exact ⟨m, hm, fun x hx => by
    rcases hmin x hx with h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr h'⟩

/-- Prefixes of one fixed list are comparable. -/
theorem isPrefix_total_of_isPrefix {p d z : List ℕ} (hp : p <+: z) (hd : d <+: z) :
    p <+: d ∨ d <+: p := by
  induction z generalizing p d with
  | nil =>
    obtain ⟨tp, htp⟩ := hp
    obtain ⟨td, htd⟩ := hd
    have hp0 : p = [] := by
      cases p with
      | nil => rfl
      | cons a p' => simp at htp
    have hd0 : d = [] := by
      cases d with
      | nil => rfl
      | cons a d' => simp at htd
    subst hp0; subst hd0
    exact Or.inl ⟨[], by simp⟩
  | cons x z' ih =>
    cases p with
    | nil => exact Or.inl ⟨d, by simp⟩
    | cons y p' =>
      cases d with
      | nil => exact Or.inr ⟨y :: p', by simp⟩
      | cons w d' =>
        obtain ⟨tp, htp⟩ := hp
        obtain ⟨td, htd⟩ := hd
        have htp' : y :: (p' ++ tp) = x :: z' := htp
        have htd' : w :: (d' ++ td) = x :: z' := htd
        have hyx : y = x := (List.cons.inj htp').1
        have hwx : w = x := (List.cons.inj htd').1
        subst hyx; subst hwx
        have htp'' : p' ++ tp = z' := (List.cons.inj htp').2
        have htd'' : d' ++ td = z' := (List.cons.inj htd').2
        rcases ih ⟨tp, htp''⟩ ⟨td, htd''⟩ with h | h
        · obtain ⟨t, ht⟩ := h
          exact Or.inl ⟨t, by simp [ht]⟩
        · obtain ⟨t, ht⟩ := h
          exact Or.inr ⟨t, by simp [ht]⟩

/-- A built region of one tree, for the (S4) designation: the finite set
of created positions (paths from the root) and the remaining quota of
each created node (the number of successor positions it may still
create). -/
structure BuildState where
  created : Finset (List ℕ)
  quota : List ℕ → ℕ

/-- (LEX)(i): the created set is prefix-closed. -/
def BuildState.PrefixClosed (S : BuildState) : Prop :=
  ∀ p ∈ S.created, ∀ q, q <+: p → q ∈ S.created

/-- Per-parent initial segment: children of a node are created in order;
a created child `p ++ [k]` forces all earlier slots created. -/
def BuildState.ChildrenInitial (S : BuildState) : Prop :=
  ∀ p k, p ++ [k] ∈ S.created → ∀ j, j < k → p ++ [j] ∈ S.created

/-- (CH) of the (S4) preservation note: the positive-quota created nodes
form an ancestor chain of the last created node `z`: each is `z` itself
or a strict prefix of `z`. -/
def BuildState.ChainInv (S : BuildState) (z : List ℕ) : Prop :=
  ∀ p ∈ S.created, 0 < S.quota p → p = z ∨ ∃ a t, z = p ++ (a :: t)

theorem exists_missing_slot (S : BuildState) (p : List ℕ) :
    ∃ k, p ++ [k] ∉ S.created := by
  by_contra h
  have hall : ∀ k, p ++ [k] ∈ S.created := by
    intro k
    by_contra hc
    exact h ⟨k, hc⟩
  have hinj : Function.Injective (fun k => p ++ [k]) := by
    intro a b hab
    have h2 := List.append_cancel_left hab
    simp only [List.cons.injEq] at h2
    exact h2.1
  have himg : (Finset.image (fun k => p ++ [k])
      (Finset.range (S.created.card + 1))).card = S.created.card + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsub : Finset.image (fun k => p ++ [k])
      (Finset.range (S.created.card + 1)) ⊆ S.created := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, -, rfl⟩ := hx
    exact hall k
  have hle := Finset.card_le_card hsub
  rw [himg] at hle
  omega

/-- The next successor slot of `p`: the least `k` with `p ++ [k]` not
created — the "first uncreated successor position" of (S4). -/
noncomputable def BuildState.nextSlot (S : BuildState) (p : List ℕ) : ℕ :=
  Nat.find (exists_missing_slot S p)

theorem BuildState.nextSlot_not_mem (S : BuildState) (p : List ℕ) :
    p ++ [S.nextSlot p] ∉ S.created :=
  Nat.find_spec (exists_missing_slot S p)

theorem BuildState.nextSlot_mem_of_lt (S : BuildState) (p : List ℕ) {k : ℕ}
    (hk : k < S.nextSlot p) : p ++ [k] ∈ S.created := by
  by_contra hc
  exact Nat.find_min (exists_missing_slot S p) hk hc

/-- A created child index is below the next slot (under the per-parent
initial-segment invariant). -/
theorem BuildState.lt_nextSlot_of_mem {S : BuildState} (hchild : S.ChildrenInitial)
    {p : List ℕ} {k : ℕ} (hk : p ++ [k] ∈ S.created) : k < S.nextSlot p := by
  by_contra hlt
  have hle : S.nextSlot p ≤ k := Nat.le_of_not_lt hlt
  have hmem : p ++ [S.nextSlot p] ∈ S.created := by
    by_cases heq : S.nextSlot p = k
    · rw [heq]; exact hk
    · exact hchild p k hk _ (Nat.lt_of_le_of_ne hle heq)
  exact S.nextSlot_not_mem p hmem

/-- The pending positions of a built region: the next successor slot of
each created node with positive remaining quota. -/
noncomputable def BuildState.pending (S : BuildState) : Finset (List ℕ) :=
  (S.created.filter (fun p => 0 < S.quota p)).image (fun p => p ++ [S.nextSlot p])

theorem BuildState.mem_pending {S : BuildState} {q : List ℕ} :
    q ∈ S.pending ↔ ∃ p ∈ S.created, 0 < S.quota p ∧ q = p ++ [S.nextSlot p] := by
  constructor
  · intro h
    unfold BuildState.pending at h
    rw [Finset.mem_image] at h
    obtain ⟨p, hp, hqp⟩ := h
    rw [Finset.mem_filter] at hp
    exact ⟨p, hp.1, hp.2, hqp.symm⟩
  · rintro ⟨p, hp, hq, rfl⟩
    unfold BuildState.pending
    rw [Finset.mem_image]
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hq⟩, rfl⟩

/-- The (S4) designation: a pending position that is lex-first among all
pending positions. -/
def BuildState.IsDesignated (S : BuildState) (q : List ℕ) : Prop :=
  q ∈ S.pending ∧ ∀ r ∈ S.pending, q = r ∨ PosLt q r

theorem BuildState.exists_designated (S : BuildState) (hne : S.pending.Nonempty) :
    ∃ q, S.IsDesignated q := by
  obtain ⟨m, hm, hmin⟩ := exists_lexMin hne
  exact ⟨m, hm, hmin⟩

theorem BuildState.designated_unique {S : BuildState} {q₁ q₂ : List ℕ}
    (h₁ : S.IsDesignated q₁) (h₂ : S.IsDesignated q₂) : q₁ = q₂ := by
  obtain ⟨h₁mem, h₁min⟩ := h₁
  obtain ⟨h₂mem, h₂min⟩ := h₂
  rcases h₁min q₂ h₂mem with h | h
  · exact h
  · rcases h₂min q₁ h₁mem with h' | h'
    · exact h'.symm
    · exact absurd (posLt_trans h h') (posLt_irrefl q₁)

/-- The positive-quota strict ancestors of `z` in the built region. -/
noncomputable def BuildState.posAncestors (S : BuildState) (z : List ℕ) : Finset (List ℕ) :=
  S.created.filter (fun p => 0 < S.quota p ∧ ∃ a t, z = p ++ (a :: t))

theorem BuildState.mem_posAncestors {S : BuildState} {z p : List ℕ} :
    p ∈ S.posAncestors z ↔
      p ∈ S.created ∧ 0 < S.quota p ∧ ∃ a t, z = p ++ (a :: t) := by
  simp only [BuildState.posAncestors, Finset.mem_filter]

/-- The deepest positive-quota ancestor of `z` exists whenever there is
any positive-quota ancestor: it is the lex-greatest one, and every other
positive-quota ancestor is a strict prefix of it. -/
theorem BuildState.exists_deepest_posAncestor {S : BuildState} {z : List ℕ}
    (hne : (S.posAncestors z).Nonempty) :
    ∃ d, d ∈ S.posAncestors z ∧
      ∀ p ∈ S.posAncestors z, p ≠ d → ∃ a t, d = p ++ (a :: t) := by
  obtain ⟨d, hd, hmax⟩ := exists_lexMax hne
  refine ⟨d, hd, fun p hp hpd => ?_⟩
  obtain ⟨-, -, a, t, hzt⟩ := BuildState.mem_posAncestors.mp hd
  obtain ⟨-, -, a', t', hzt'⟩ := BuildState.mem_posAncestors.mp hp
  have hpz : p <+: z := ⟨a' :: t', hzt'.symm⟩
  have hdz : d <+: z := ⟨a :: t, hzt.symm⟩
  rcases isPrefix_total_of_isPrefix hpz hdz with hpre | hpre
  · obtain ⟨u, hu⟩ := hpre
    cases u with
    | nil =>
      have hpe : p = d := by simpa using hu
      exact absurd hpe hpd
    | cons a'' u' =>
      exact ⟨a'', u', hu.symm⟩
  · obtain ⟨u, hu⟩ := hpre
    have hne : d ≠ p := fun h => hpd h.symm
    have hlt : PosLt d p := posLt_of_strictPrefix ⟨u, hu⟩ hne
    rcases hmax p hp with hmax' | hmax'
    · exact absurd hmax' hpd
    · exact absurd (posLt_trans hmax' hlt) (posLt_irrefl p)

/-- Descend branch of (S4) (preservation note §3.4): if the last created
node `z` still has positive quota, its next slot is the designated
position — the lex-first pending position. -/
theorem BuildState.designated_of_last_pos {S : BuildState} {z : List ℕ}
    (hpre : S.PrefixClosed) (hchild : S.ChildrenInitial)
    (hchain : S.ChainInv z) (hq : 0 < S.quota z) (hz : z ∈ S.created) :
    S.IsDesignated (z ++ [S.nextSlot z]) := by
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨z, hz, hq, rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqp, rfl⟩ := hr
    by_cases hpz : p = z
    · subst hpz
      exact Or.inl rfl
    · obtain ⟨a, t, hzt⟩ := (hchain p hp hqp).resolve_left hpz
      have hpa : p ++ [a] ∈ S.created := by
        apply hpre z hz
        exact ⟨t, by rw [hzt]; simp [List.append_assoc]⟩
      have hlt : a < S.nextSlot p := S.lt_nextSlot_of_mem hchild hpa
      refine Or.inr ?_
      have heq : z ++ [S.nextSlot z] = p ++ (a :: (t ++ [S.nextSlot z])) := by
        rw [hzt]; simp [List.append_assoc]
      rw [heq]
      exact posLt_append_cons_of_lt hlt _ _

/-- Backtrack branch of (S4) (preservation note §3.4): if the last
created node `z` has no quota left, the next slot of the deepest
positive-quota ancestor `d` of `z` is the designated position. -/
theorem BuildState.designated_of_deepest {S : BuildState} {z d : List ℕ}
    (hpre : S.PrefixClosed) (hchild : S.ChildrenInitial)
    (hchain : S.ChainInv z) (hz : z ∈ S.created)
    (hqz : S.quota z = 0)
    (hd : d ∈ S.created) (hqd : 0 < S.quota d)
    (hdpre : ∃ a t, z = d ++ (a :: t))
    (hdeep : ∀ p ∈ S.created, 0 < S.quota p → p ≠ z → p ≠ d →
      ∃ a t, d = p ++ (a :: t)) :
    S.IsDesignated (d ++ [S.nextSlot d]) := by
  refine ⟨?_, ?_⟩
  · rw [BuildState.mem_pending]
    exact ⟨d, hd, hqd, rfl⟩
  · intro r hr
    rw [BuildState.mem_pending] at hr
    obtain ⟨p, hp, hqp, rfl⟩ := hr
    by_cases hpd : p = d
    · subst hpd
      exact Or.inl rfl
    · have hpz : p ≠ z := by
        intro h
        subst h
        rw [hqz] at hqp
        exact Nat.lt_irrefl 0 hqp
      obtain ⟨a, t, hdt⟩ := hdeep p hp hqp hpz hpd
      have hpa : p ++ [a] ∈ S.created := by
        apply hpre d hd
        exact ⟨t, by rw [hdt]; simp [List.append_assoc]⟩
      have hlt : a < S.nextSlot p := S.lt_nextSlot_of_mem hchild hpa
      refine Or.inr ?_
      have heq : d ++ [S.nextSlot d] = p ++ (a :: (t ++ [S.nextSlot d])) := by
        rw [hdt]; simp [List.append_assoc]
      rw [heq]
      exact posLt_append_cons_of_lt hlt _ _

end FocusDesignation

section StrongInvariant

/-- A prescription `π` (paper §5, (Q)): a finite set of unfulfilled demand
units, a finite set of addressed splitting positions in the partner
region, and the addressing map pairing distinct demand units with distinct
positions — a single addressed position carries at most one demand unit.
`demands` and `slots` are the current counts; settling a slot and writing
a new prescription are the two operations of the (Q) accounting. -/
structure Prescription where
  demands : Finset ℕ
  slots : Finset ℕ
  addr : ℕ → ℕ
  haddr_mem : ∀ d ∈ demands, addr d ∈ slots
  haddr_inj : Set.InjOn addr demands

/-- Total-quota feasibility (paper §5, (Q)): for every prescription `π`,
`dem(π) ≤ cap(π)` — the number of unfulfilled demand units does not
exceed the number of addressed, still-unfilled splitting positions. -/
def Prescription.QFeasible (π : Prescription) : Prop :=
  π.demands.card ≤ π.slots.card

/-- The addressing map is an injection of demand units into addressed
positions, so demand never exceeds capacity: (Q) holds for every
prescription by construction. -/
theorem Prescription.qfeasible (π : Prescription) : π.QFeasible :=
  Finset.card_le_card_of_injOn π.addr π.haddr_mem π.haddr_inj

/-- Settle one addressed slot `s` (paper §5, `lem:presQ` accounting): the
slot leaves the addressed set; a demand unit addressed to `s` is
fulfilled and leaves the demand set. -/
def Prescription.settle (π : Prescription) (s : ℕ) : Prescription where
  demands := π.demands.filter (fun d => π.addr d ≠ s)
  slots := π.slots.erase s
  addr := π.addr
  haddr_mem := by
    intro d hd
    rw [Finset.mem_filter] at hd
    exact Finset.mem_erase.mpr ⟨hd.2, π.haddr_mem d hd.1⟩
  haddr_inj := by
    intro x hx y hy hxy
    have hx' : x ∈ π.demands.filter (fun d => π.addr d ≠ s) := hx
    have hy' : y ∈ π.demands.filter (fun d => π.addr d ≠ s) := hy
    exact π.haddr_inj (Finset.mem_filter.mp hx').1
      (Finset.mem_filter.mp hy').1 hxy

/-- Settling a slot that is addressed removes exactly one unit of
capacity. -/
theorem Prescription.settle_slots_card (π : Prescription) (s : ℕ)
    (hs : s ∈ π.slots) :
    (π.settle s).slots.card = π.slots.card - 1 := by
  show (π.slots.erase s).card = π.slots.card - 1
  exact Finset.card_erase_of_mem hs

/-- Settling a slot hit by a demand unit removes exactly that one demand
unit: injectivity of the addressing map leaves no second unit addressed
to the same slot. -/
theorem Prescription.filter_demands_eq_erase_of_hit (π : Prescription) (s : ℕ)
    {d : ℕ} (hd : d ∈ π.demands) (h : π.addr d = s) :
    π.demands.filter (fun d' => π.addr d' ≠ s) = π.demands.erase d := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hx, hxs⟩
    refine ⟨?_, hx⟩
    intro hxd
    subst hxd
    exact hxs h
  · rintro ⟨hxd, hx⟩
    refine ⟨hx, ?_⟩
    intro hxs
    exact hxd (π.haddr_inj hx hd (hxs.trans h.symm))

/-- The demand count drops by exactly one when the settled slot carries a
demand unit — the first case of the `lem:presQ` accounting, in which
demand and capacity both decrease by one. -/
theorem Prescription.settle_demands_card_of_hit (π : Prescription) (s : ℕ)
    {d : ℕ} (hd : d ∈ π.demands) (h : π.addr d = s) :
    (π.settle s).demands.card = π.demands.card - 1 := by
  show (π.demands.filter (fun d' => π.addr d' ≠ s)).card = π.demands.card - 1
  rw [π.filter_demands_eq_erase_of_hit s hd h, Finset.card_erase_of_mem hd]

/-- Slack (paper §5, `lem:presQ` proof idea): an addressed slot carrying
no demand unit is itself a witness that capacity exceeded demand before
the step — the demand units inject into the addressed set with that slot
removed, so demand is strictly below capacity. -/
theorem Prescription.demands_lt_slots_of_unhit (π : Prescription) (s : ℕ)
    (hs : s ∈ π.slots) (h : ∀ d ∈ π.demands, π.addr d ≠ s) :
    π.demands.card < π.slots.card := by
  have hle : π.demands.card ≤ (π.slots.erase s).card :=
    Finset.card_le_card_of_injOn π.addr
      (fun d hd => Finset.mem_erase.mpr ⟨h d hd, π.haddr_mem d hd⟩)
      π.haddr_inj
  rw [Finset.card_erase_of_mem hs] at hle
  have hpos : 0 < π.slots.card := Finset.card_pos.mpr ⟨s, hs⟩
  omega

/-- Preservation of (Q) (paper Lemma `lem:presQ`, ledger form): settling
any one addressed slot preserves total-quota feasibility. The explicit
card accounting is in `settle_slots_card`,
`settle_demands_card_of_hit` and `demands_lt_slots_of_unhit`; the
injection itself survives settling, which is the one-line proof. -/
theorem Prescription.settle_preserves_q (π : Prescription) (s : ℕ) :
    (π.settle s).QFeasible :=
  (π.settle s).qfeasible

/-- The prescription newly written at a focus node (paper §5, `lem:presQ`
proof idea): after realizing the forced set, the remaining free demand is
the reservation count `ρ` — bounded by the declaration count, hence by
the total number of successor positions the step creates
(`FocusData.reservation_le`). The addressed capacity is the successor
positions created at the step; the local carrying bound `a + b + 1 ≤ M`
is the separate payment recorded in `FocusStep.IsLegal` through the
common maximum. -/
def FocusData.newPrescription (F : FocusData) (ρ : ℕ) (hρ : ρ ≤ F.declCount) :
    Prescription where
  demands := Finset.range ρ
  slots := Finset.range (F.cardA + F.cardB)
  addr := fun d => d
  haddr_mem := by
    intro d hd
    simp only [Finset.mem_range] at hd ⊢
    exact lt_of_lt_of_le hd (F.reservation_le hρ)
  haddr_inj := by
    intro x _ y _ h
    exact h

/-- A newly written prescription is feasible: its demand is the
reservation count, bounded by the created capacity. -/
theorem FocusData.newPrescription_qfeasible (F : FocusData) (ρ : ℕ)
    (hρ : ρ ≤ F.declCount) : (F.newPrescription ρ hρ).QFeasible :=
  (F.newPrescription ρ hρ).qfeasible

/-- Fulfilled exactness at a focus step (paper §5, (E), step form):
nothing required is missing — the forced sets are realized in the labels
— and nothing spurious is present — every non-maximal value is fresh,
above all values used before. The recovery form of (E) — the written
label equals the label recovered from the region's own induced data — is
the bridge to brick 3's `deltaLabel`, discharged when declarations are
tied to tree positions in brick 6. -/
def FocusStep.Exact (S : FocusStep) (B : ℕ) : Prop :=
  (∀ x ∈ S.data.Fi, S.φi x ∈ S.label.Δi.erase S.label.commonMax) ∧
  (∀ x ∈ S.data.Fj, S.φj x ∈ S.label.Δj.erase S.label.commonMax) ∧
  (∀ x ∈ S.label.Δi, x ≠ S.label.commonMax → B < x) ∧
  (∀ x ∈ S.label.Δj, x ≠ S.label.commonMax → B < x)

/-- Preservation of (E) at the step (paper Lemma `lem:presE`, step form):
every legal focus step is exact. -/
theorem FocusStep.exact_of_legal (S : FocusStep) (B : ℕ) (h : S.IsLegal B) :
    S.Exact B := by
  obtain ⟨-, -, -, hfI, hfJ, -, hφi, -, hφj, -⟩ := h
  exact ⟨hφi, hφj, hfI, hfJ⟩

/-- Restriction form of (E) (paper §5, `lem:presE` proof idea): no value
of the new label lies in the previously built region — the label
restricted to values `≤ B` is empty, so nothing spurious is present
there. -/
theorem FocusStep.no_old_values (S : FocusStep) (B : ℕ) (h : S.IsLegal B) :
    (S.label.Δi.filter (· ≤ B)) = ∅ ∧ (S.label.Δj.filter (· ≤ B)) = ∅ := by
  obtain ⟨-, -, hM, hfI, hfJ, -, -, -, -, -⟩ := h
  constructor
  · rw [Finset.filter_eq_empty_iff]
    intro x hx hle
    by_cases hxM : x = S.label.commonMax
    · rw [hxM] at hle
      exact Nat.lt_irrefl _ (lt_of_lt_of_le hM hle)
    · exact Nat.lt_irrefl _ (lt_of_lt_of_le (hfI x hx hxM) hle)
  · rw [Finset.filter_eq_empty_iff]
    intro x hx hle
    by_cases hxM : x = S.label.commonMax
    · rw [hxM] at hle
      exact Nat.lt_irrefl _ (lt_of_lt_of_le hM hle)
    · exact Nat.lt_irrefl _ (lt_of_lt_of_le (hfJ x hx hxM) hle)

/-- A strong state (paper §4, (S3) in its checkable form): a partial play
together with the bound on values used so far and the outstanding
prescriptions. The existential form of (iii)-strong — a legal completion
recovering the written labels — is the witness-guided form of §5.1,
discharged in brick 6 once the step is read off a completion; here (S3)
is carried as its two locally checkable components (E) and (Q). -/
structure StrongPlay where
  play : PartialPlay.{u}
  bound : ℕ
  prescriptions : List Prescription

/-- (E) at a strong state, checkable form: the bound accounts for every
written value — no value in any written label exceeds the current bound.
Together with step-level exactness (`FocusStep.Exact`), this is the state
component consumed by the extension proof. -/
def StrongPlay.E (S : StrongPlay) : Prop :=
  ∀ (n : WTree.{u}) (L : SimLabel), (n, L) ∈ S.play.nodes →
    (∀ x ∈ L.Δi, x ≤ S.bound) ∧ (∀ x ∈ L.Δj, x ≤ S.bound)

/-- (Q) at a strong state: every outstanding prescription is feasible —
its unfulfilled demand does not exceed its addressed capacity. -/
def StrongPlay.Q (S : StrongPlay) : Prop :=
  ∀ π ∈ S.prescriptions, π.QFeasible

/-- The strong invariant (S3) as the conjunction of its two checkable
components (E) and (Q). -/
def StrongPlay.StrongInvariant (S : StrongPlay) : Prop := S.E ∧ S.Q

/-- The empty strong state: no nodes, bound `0`, no prescriptions. -/
def StrongPlay.empty : StrongPlay where
  play := ⟨[], fun _ => [], fun _ => isHBig_nil⟩
  bound := 0
  prescriptions := []

/-- The empty state satisfies the strong invariant, vacuously. -/
theorem StrongPlay.empty_strongInvariant :
    StrongPlay.empty.StrongInvariant := by
  refine ⟨?_, ?_⟩
  · intro n L hmem
    rw [show StrongPlay.empty.play.nodes = [] from rfl] at hmem
    simp at hmem
  · intro π hπ
    rw [show StrongPlay.empty.prescriptions = [] from rfl] at hπ
    simp at hπ

/-- Extending a strong state by a legal focus step (paper §5, the
untouched case of `lem:presQ` and the freshness case of `lem:presE`):
the new node joins the play, the bound grows to the new common maximum,
and the outstanding prescriptions are carried over unchanged. The two
payments that need brick-6 data — settling the addressed slot the step
fills, and writing the step's new prescriptions — are not part of this
extension; they are recorded separately by `Prescription.settle` and
`FocusData.newPrescription`. -/
def StrongPlay.extend (S : StrongPlay) (T : FocusStep) : StrongPlay where
  play := ⟨S.play.nodes ++ [(T.data.pos.1, T.label)], S.play.plays, S.play.hHBig⟩
  bound := max S.bound T.label.commonMax
  prescriptions := S.prescriptions

/-- A legal focus step preserves the strong invariant of the state it
extends (in the untouched-prescriptions form of this block). -/
theorem StrongPlay.extend_preserves (S : StrongPlay) (T : FocusStep)
    (hS : S.StrongInvariant) (_hT : T.IsLegal S.bound) :
    (S.extend T).StrongInvariant := by
  obtain ⟨hE, hQ⟩ := hS
  refine ⟨?_, ?_⟩
  · intro n L hmem
    have hmem' : (n, L) ∈ S.play.nodes ++ [(T.data.pos.1, T.label)] := hmem
    rw [List.mem_append] at hmem'
    rcases hmem' with hmem | hmem
    · obtain ⟨hI, hJ⟩ := hE n L hmem
      constructor
      · intro x hx
        exact le_trans (hI x hx) (Nat.le_max_left _ _)
      · intro x hx
        exact le_trans (hJ x hx) (Nat.le_max_left _ _)
    · rw [List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
      constructor
      · intro x hx
        exact le_trans (T.label.le_commonMax_i hx) (Nat.le_max_right _ _)
      · intro x hx
        exact le_trans (T.label.le_commonMax_j hx) (Nat.le_max_right _ _)
  · intro π hπ
    exact hQ π hπ

/-- Extending a strong state by a leaf label (the terminal-node step):
the new node joins the play with its singleton terminal label, and the
bound grows to the label's common maximum — the leaf analogue of
`StrongPlay.extend`, with no focus step involved. -/
def StrongPlay.extendLeaf (S : StrongPlay) (n : WTree.{u}) (L : SimLabel) :
    StrongPlay where
  play := ⟨S.play.nodes ++ [(n, L)], S.play.plays, S.play.hHBig⟩
  bound := max S.bound L.commonMax
  prescriptions := S.prescriptions

/-- A leaf extension preserves the strong invariant (the same argument
as `StrongPlay.extend_preserves`: the new node's values are bounded by
its own common maximum, and the prescriptions are untouched). -/
theorem StrongPlay.extendLeaf_preserves (S : StrongPlay) (n : WTree.{u})
    (L : SimLabel) (hS : S.StrongInvariant) :
    (S.extendLeaf n L).StrongInvariant := by
  obtain ⟨hE, hQ⟩ := hS
  refine ⟨?_, ?_⟩
  · intro n' L' hmem
    have hmem' : (n', L') ∈ S.play.nodes ++ [(n, L)] := hmem
    rw [List.mem_append] at hmem'
    rcases hmem' with hmem | hmem
    · obtain ⟨hI, hJ⟩ := hE n' L' hmem
      constructor
      · intro x hx
        exact le_trans (hI x hx) (Nat.le_max_left _ _)
      · intro x hx
        exact le_trans (hJ x hx) (Nat.le_max_left _ _)
    · rw [List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
      constructor
      · intro x hx
        exact le_trans (L'.le_commonMax_i hx) (Nat.le_max_right _ _)
      · intro x hx
        exact le_trans (L'.le_commonMax_j hx) (Nat.le_max_right _ _)
  · intro π hπ
    exact hQ π hπ

/-- The full (EXT) in successor-label form (paper Theorem `thm:ext`), as
far as the current state layer reaches: a strong state whose focus data
is `σ`-compatible admits a legal focus step, and that step is exact —
nothing required is missing and nothing spurious is present. What remains
for the complete (EXT) is extracting the focus data from the state
itself — the (S5) attachment of data to the designated position — which
is brick-6 work. -/
theorem strongPlay_step (S : StrongPlay) (F : FocusData) (hF : F.Legal) :
    ∃ T : FocusStep, T.data = F ∧ T.IsLegal S.bound ∧ T.Exact S.bound := by
  obtain ⟨T, hTdata, hTlegal⟩ := exists_legal_focusStep F hF S.bound
  exact ⟨T, hTdata, hTlegal, T.exact_of_legal S.bound hTlegal⟩

end StrongInvariant

section ProjectionMaintenance

/-- The pair index: the unordered pair `{a, b}` of tree indices (in
`Fin 3`) is played as pair number `0 = (0, 1)`, `1 = (0, 2)`,
`2 = (1, 2)` — the index convention of `CompleteStateReading` in
`Erdos592/Assembly.lean`. The diagonal is junk (`2`), never used. -/
def pairIdx (a b : Fin 3) : Fin 3 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1
  else 2

theorem pairIdx_symm (a b : Fin 3) : pairIdx a b = pairIdx b a := by
  revert a b
  decide

theorem pairIdx_zero_one : pairIdx 0 1 = 0 := by decide

theorem pairIdx_zero_two : pairIdx 0 2 = 1 := by decide

theorem pairIdx_one_two : pairIdx 1 2 = 2 := by decide

/-- The round of the first game through a focus step: the Architect's
move `(moves₁, d₁)` from the focus data, the `G`-successor flag, and
the first `Δ`-label. The cardinality rule is the legality hypothesis. -/
def FocusStep.roundI {B : ℕ} (S : FocusStep) (h : S.IsLegal B) : GameRound where
  movesArch := S.data.moves₁
  d := S.data.d₁
  gSucc := S.data.gSucc₁
  Δ := S.label.Δi
  hcard := h.1

/-- The round of the second game through a focus step. -/
def FocusStep.roundJ {B : ℕ} (S : FocusStep) (h : S.IsLegal B) : GameRound where
  movesArch := S.data.moves₂
  d := S.data.d₂
  gSucc := S.data.gSucc₂
  Δ := S.label.Δj
  hcard := h.2.1

/-- Every value in the first round's `Δ` is fresh above the bound:
the common maximum exceeds it, and so does every non-maximal value. -/
theorem FocusStep.roundI_fresh {B : ℕ} (S : FocusStep) (h : S.IsLegal B) :
    ∀ x ∈ (S.roundI h).Δ, B < x := by
  obtain ⟨-, -, hmax, hfI, -, -, -, -, -, -⟩ := h
  intro x hx
  by_cases hxm : x = S.label.commonMax
  · rw [hxm]
    exact hmax
  · exact hfI x hx hxm

/-- Every value in the second round's `Δ` is fresh above the bound. -/
theorem FocusStep.roundJ_fresh {B : ℕ} (S : FocusStep) (h : S.IsLegal B) :
    ∀ x ∈ (S.roundJ h).Δ, B < x := by
  obtain ⟨-, -, hmax, -, hfJ, -, -, -, -, -⟩ := h
  intro x hx
  by_cases hxm : x = S.label.commonMax
  · rw [hxm]
    exact hmax
  · exact hfJ x hx hxm

/-- The round of a leaf step: the Architect does not move, the node is
not a `G`-successor, and the label is the singleton terminal value.
Its cardinality is the silent non-successor case of the rule. -/
def leafRound (n : ℕ) : GameRound where
  movesArch := false
  d := 0
  gSucc := false
  Δ := {n}
  hcard := by simp [prescribedCard]

/-- The leaf round's value is fresh exactly when the terminal value
exceeds the bound. -/
theorem leafRound_fresh {B n : ℕ} (h : B < n) :
    ∀ x ∈ (leafRound n).Δ, B < x := by
  intro x hx
  have hx' : x = n := by
    have hmem : x ∈ ({n} : Finset ℕ) := hx
    exact Finset.mem_singleton.mp hmem
  rw [hx']
  exact h

/-- A partial play's recorded values are bounded by `B`: every value
in every recorded round's `Δ` is `≤ B`. The empty play is bounded by
any `B`; appending a fresh round raises the bound to the new maximum. -/
def PartialPlay.Bounded (P : PartialPlay) (B : ℕ) : Prop :=
  ∀ k, ∀ r ∈ P.plays k, ∀ x ∈ r.Δ, x ≤ B

/-- The empty play is bounded by any bound. -/
theorem PartialPlay.bounded_empty (B : ℕ) : StrongPlay.empty.play.Bounded B := by
  intro k r hr
  simp [StrongPlay.empty] at hr

/-- Append one round to one pair play of a partial play, keeping the
other two plays untouched. The `H`-bigness proof uses the old bound:
every earlier value is `≤ B` and every new value is `> B`. -/
def PartialPlay.appendRound (P : PartialPlay) {B : ℕ} (hB : P.Bounded B)
    (k : Fin 3) (r : GameRound) (hfresh : ∀ x ∈ r.Δ, B < x) : PartialPlay where
  nodes := P.nodes
  plays := Function.update P.plays k (P.plays k ++ [r])
  hHBig := by
    intro j
    by_cases hjk : j = k
    · subst j
      rw [Function.update_self]
      exact GamePlay.isHBig_snoc (P.hHBig k) (fun r' hr' x hx y hy =>
        lt_of_le_of_lt (hB k r' hr' x hx) (hfresh y hy))
    · rw [Function.update_of_ne hjk]
      exact P.hHBig j

/-- Appending a round does not touch the focalized nodes. -/
theorem PartialPlay.appendRound_nodes (P : PartialPlay) {B : ℕ} (hB : P.Bounded B)
    (k : Fin 3) (r : GameRound) (hfresh : ∀ x ∈ r.Δ, B < x) :
    (P.appendRound hB k r hfresh).nodes = P.nodes := rfl

/-- The appended play is the old play with the round snoc'd on. -/
theorem PartialPlay.appendRound_plays_self (P : PartialPlay) {B : ℕ} (hB : P.Bounded B)
    (k : Fin 3) (r : GameRound) (hfresh : ∀ x ∈ r.Δ, B < x) :
    (P.appendRound hB k r hfresh).plays k = P.plays k ++ [r] := by
  show Function.update P.plays k (P.plays k ++ [r]) k = P.plays k ++ [r]
  exact Function.update_self _ _ _

/-- The other two plays are untouched by the append. -/
theorem PartialPlay.appendRound_plays_of_ne (P : PartialPlay) {B : ℕ} (hB : P.Bounded B)
    {k j : Fin 3} (hjk : j ≠ k) (r : GameRound) (hfresh : ∀ x ∈ r.Δ, B < x) :
    (P.appendRound hB k r hfresh).plays j = P.plays j := by
  show Function.update P.plays k (P.plays k ++ [r]) j = P.plays j
  exact Function.update_of_ne hjk _ _

/-- Appending a fresh round raises the bound to the maximum of the old
bound and the new round's largest value. -/
theorem PartialPlay.appendRound_bounded (P : PartialPlay) {B : ℕ} (hB : P.Bounded B)
    (k : Fin 3) (r : GameRound) (hfresh : ∀ x ∈ r.Δ, B < x)
    (hne : r.Δ.Nonempty) :
    (P.appendRound hB k r hfresh).Bounded (max B (r.Δ.max' hne)) := by
  intro j r' hr' x hx
  by_cases hjk : j = k
  · subst j
    rw [PartialPlay.appendRound_plays_self] at hr'
    rw [List.mem_append, List.mem_singleton] at hr'
    rcases hr' with hr' | rfl
    · exact le_trans (hB k r' hr' x hx) (Nat.le_max_left _ _)
    · exact le_trans (Finset.le_max' _ _ hx) (Nat.le_max_right _ _)
  · rw [PartialPlay.appendRound_plays_of_ne P hB hjk r hfresh] at hr'
    exact le_trans (hB j r' hr' x hx) (Nat.le_max_left _ _)

/-- The play index of one of a tree's two games: tree `t` belongs to the
two pairs with the other two trees, and its game `0` is the pair with
the smaller other index, game `1` the pair with the larger one. In the
`pairIdx` convention (`0 = (0, 1)`, `1 = (0, 2)`, `2 = (1, 2)`) this
is: tree `0` plays pairs `0, 1`; tree `1` plays pairs `0, 2`; tree `2`
plays pairs `1, 2` — the same convention `CompleteStateReading` uses
for its three projections. -/
def treeGamePair (t : Fin 3) (g : Fin 2) : Fin 3 :=
  if t = 0 then (if g = 0 then 0 else 1)
  else if t = 1 then (if g = 0 then 0 else 2)
  else (if g = 0 then 1 else 2)

/-- A tree's two games hit different pair plays. -/
theorem treeGamePair_ne (t : Fin 3) : treeGamePair t 0 ≠ treeGamePair t 1 := by
  revert t
  decide

/-- Every pair play is some tree's game. -/
theorem treeGamePair_covers (k : Fin 3) :
    ∃ t : Fin 3, ∃ g : Fin 2, treeGamePair t g = k := by
  revert k
  decide

/-- A pair involving tree `t` is one of `t`'s two games: the two pair
plays a step in tree `t` touches are exactly `treeGamePair t 0` and
`treeGamePair t 1`. -/
theorem pairIdx_mem_of_ne {t i : Fin 3} (h : i ≠ t) :
    pairIdx t i = treeGamePair t 0 ∨ pairIdx t i = treeGamePair t 1 := by
  revert t i h
  decide

/-- Append one round to each of two distinct pair plays at once, keeping
the third play untouched. The two rounds of a focus step land in the
two pair plays of the tree being stepped, and the `H`-bigness proof
uses the old bound for both: every earlier value is `≤ B` and every
new value is `> B`. Appending the two rounds sequentially would not
work — after the first append the bound has already risen to the new
common maximum, above which the second round's values are not fresh. -/
def PartialPlay.appendTwoRounds (P : PartialPlay) {B : ℕ} (hB : P.Bounded B)
    (k₁ k₂ : Fin 3) (hk : k₁ ≠ k₂) (r₁ r₂ : GameRound)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x) : PartialPlay where
  nodes := P.nodes
  plays := Function.update (Function.update P.plays k₁ (P.plays k₁ ++ [r₁])) k₂
    (P.plays k₂ ++ [r₂])
  hHBig := by
    intro j
    by_cases hj2 : j = k₂
    · subst j
      rw [Function.update_self]
      exact GamePlay.isHBig_snoc (P.hHBig k₂) (fun r' hr' x hx y hy =>
        lt_of_le_of_lt (hB k₂ r' hr' x hx) (hfresh₂ y hy))
    · rw [Function.update_of_ne hj2]
      by_cases hj1 : j = k₁
      · subst j
        rw [Function.update_self]
        exact GamePlay.isHBig_snoc (P.hHBig k₁) (fun r' hr' x hx y hy =>
          lt_of_le_of_lt (hB k₁ r' hr' x hx) (hfresh₁ y hy))
      · rw [Function.update_of_ne hj1]
        exact P.hHBig j

/-- Appending two rounds does not touch the focalized nodes. -/
theorem PartialPlay.appendTwoRounds_nodes (P : PartialPlay) {B : ℕ} (hB : P.Bounded B)
    (k₁ k₂ : Fin 3) (hk : k₁ ≠ k₂) (r₁ r₂ : GameRound)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x) :
    (P.appendTwoRounds hB k₁ k₂ hk r₁ r₂ hfresh₁ hfresh₂).nodes = P.nodes := rfl

/-- The first appended play is the old play with the first round snoc'd on. -/
theorem PartialPlay.appendTwoRounds_plays_self₁ (P : PartialPlay) {B : ℕ}
    (hB : P.Bounded B) (k₁ k₂ : Fin 3) (hk : k₁ ≠ k₂) (r₁ r₂ : GameRound)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x) :
    (P.appendTwoRounds hB k₁ k₂ hk r₁ r₂ hfresh₁ hfresh₂).plays k₁ =
      P.plays k₁ ++ [r₁] := by
  show Function.update (Function.update P.plays k₁ (P.plays k₁ ++ [r₁])) k₂
      (P.plays k₂ ++ [r₂]) k₁ = P.plays k₁ ++ [r₁]
  rw [Function.update_of_ne hk, Function.update_self]

/-- The second appended play is the old play with the second round snoc'd on. -/
theorem PartialPlay.appendTwoRounds_plays_self₂ (P : PartialPlay) {B : ℕ}
    (hB : P.Bounded B) (k₁ k₂ : Fin 3) (hk : k₁ ≠ k₂) (r₁ r₂ : GameRound)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x) :
    (P.appendTwoRounds hB k₁ k₂ hk r₁ r₂ hfresh₁ hfresh₂).plays k₂ =
      P.plays k₂ ++ [r₂] := by
  show Function.update (Function.update P.plays k₁ (P.plays k₁ ++ [r₁])) k₂
      (P.plays k₂ ++ [r₂]) k₂ = P.plays k₂ ++ [r₂]
  rw [Function.update_self]

/-- Any other play is untouched by the two-round append. -/
theorem PartialPlay.appendTwoRounds_plays_of_ne (P : PartialPlay) {B : ℕ}
    (hB : P.Bounded B) (k₁ k₂ : Fin 3) (hk : k₁ ≠ k₂) (r₁ r₂ : GameRound)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x)
    {j : Fin 3} (hj1 : j ≠ k₁) (hj2 : j ≠ k₂) :
    (P.appendTwoRounds hB k₁ k₂ hk r₁ r₂ hfresh₁ hfresh₂).plays j = P.plays j := by
  show Function.update (Function.update P.plays k₁ (P.plays k₁ ++ [r₁])) k₂
      (P.plays k₂ ++ [r₂]) j = P.plays j
  rw [Function.update_of_ne hj2, Function.update_of_ne hj1]

/-- Appending two fresh rounds raises the bound to the maximum of the
old bound and the two new rounds' largest values. -/
theorem PartialPlay.appendTwoRounds_bounded (P : PartialPlay) {B : ℕ}
    (hB : P.Bounded B) (k₁ k₂ : Fin 3) (hk : k₁ ≠ k₂) (r₁ r₂ : GameRound)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x)
    (hne₁ : r₁.Δ.Nonempty) (hne₂ : r₂.Δ.Nonempty) :
    (P.appendTwoRounds hB k₁ k₂ hk r₁ r₂ hfresh₁ hfresh₂).Bounded
      (max B (max (r₁.Δ.max' hne₁) (r₂.Δ.max' hne₂))) := by
  intro j r' hr' x hx
  by_cases hj1 : j = k₁
  · subst j
    rw [PartialPlay.appendTwoRounds_plays_self₁] at hr'
    rw [List.mem_append, List.mem_singleton] at hr'
    rcases hr' with hr' | rfl
    · exact le_trans (hB k₁ r' hr' x hx) (Nat.le_max_left _ _)
    · exact le_trans (le_trans (Finset.le_max' _ _ hx) (Nat.le_max_left _ _))
        (Nat.le_max_right _ _)
  · by_cases hj2 : j = k₂
    · subst j
      rw [PartialPlay.appendTwoRounds_plays_self₂] at hr'
      rw [List.mem_append, List.mem_singleton] at hr'
      rcases hr' with hr' | rfl
      · exact le_trans (hB k₂ r' hr' x hx) (Nat.le_max_left _ _)
      · exact le_trans (le_trans (Finset.le_max' _ _ hx) (Nat.le_max_right _ _))
          (Nat.le_max_right _ _)
    · rw [PartialPlay.appendTwoRounds_plays_of_ne P hB k₁ k₂ hk r₁ r₂ hfresh₁ hfresh₂
        hj1 hj2] at hr'
      exact le_trans (hB j r' hr' x hx) (Nat.le_max_left _ _)

/-- A strong state's pair plays are bounded by its bound: every value
in every recorded round's `Δ` is `≤ bound`. This is the extra
invariant the projection maintenance needs beyond `StrongInvariant` —
`(E)` bounds the focalized nodes' labels, but the plays' rounds are
only bounded when the maintenance appends them through `appendRound` /
`appendTwoRounds`, which is exactly what this predicate records. -/
abbrev StrongPlay.PlayBounded (S : StrongPlay) : Prop := S.play.Bounded S.bound

/-- The empty strong state has bounded (empty) plays. -/
theorem StrongPlay.playBounded_empty : StrongPlay.empty.PlayBounded :=
  PartialPlay.bounded_empty 0

end ProjectionMaintenance

end Erdos592
