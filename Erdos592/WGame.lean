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

end Erdos592
