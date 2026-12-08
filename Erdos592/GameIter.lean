/-
Brick 7 (part 2): the game-layer iteration of Theorem `thm:completion`.

The ledger layer of brick 7 (part 1, `Erdos592/Completion.lean`) shows
that a chain of ledger steps is finite and ends in a complete state.
This file lifts that to the game layer: each ledger step is realised by
an actual (EXT) focus step — via `exists_step_at_designated` — updating
the strong play, the build state and the region in lockstep, so that
the complete end state is a genuine completed play whose (C2) collapse
(`no_pending_of_complete_of_tracksBuild`) yields the partition.

The state carried here is a `IterState`: the play state (ledger), the
strong play, the build state, the region, the data table, the ladder
and the ambient `W_3` tree, together with the invariants that make the
iteration run:

* `WF` of the ledger;
* the strong play carries the same partial play as the play state;
* `Linked`: the positive part of the ledger is exactly the
  `(label, quota)` pairs of the positive-quota created positions, read
  through the region's tree — the positional form of `TracksBuild`;
* `Region.Exact`: every written label is the `Δ`-label recovered from
  the region's own `X`-data;
* `Reachable`: every created position is a position of the tree;
* `DataAvailable`: the table carries `σ`-compatible focus data at every
  non-leaf position of the tree (the (S5) attachment, as a global
  hypothesis). Leaf positions are exempt — a focus datum's label lies
  in `1 … 3` while a leaf is labelled `0` — and are built by leaf steps
  (`IterState.LeafStep`), not by focus steps. The unweakened form was
  unsatisfiable for a genuine `W_3` tree (every such tree has a leaf
  position, `exists_leaf_atPath`); the repair below is what makes the
  invariants satisfiable.

One step is available at an unfinished state modulo the recovery
content: the (EXT) step's label must equal the `Δ`-label recovered from
the region's `X`-sets at the designated position. That is the brick-6
residual — successor-node realisability for a general `X`-set, still
open — so it is carried here as an explicit hypothesis (`hrec`), never
pretended proven. The iteration theorem is conditional on a
step-availability oracle supplying such steps; it is discharged when
the residual closes. What this file does prove unconditionally is the
whole iteration machinery around that oracle: the build update and its
quota accounting, the ledger/build correspondence under a step, the
one-step preservation of every invariant, and the finite chain to a
complete state with no pending position.

Sources: our paper (`erdos592_paper.tex`, §4–§6, Theorems `thm:ext`
and `thm:completion`) and Schipperus's thesis (`countable.tex`).
-/

import Erdos592.Completion

namespace Erdos592

section GameIterTree

/-- The label of the node at position `p` of a region's tree, read off
the tree (`0` when the position is absent — created positions are
always present, see `IterState.Reachable`). -/
def Region.labelAt (R : Region) (p : List ℕ) : Ordinal.{0} :=
  (R.tree.atPath p).map WTree.label |>.getD 0

/-- The label read-off is exact at a present position. -/
theorem Region.labelAt_of_atPath {R : Region} {p : List ℕ} {n : WTree.{0}}
    (h : R.tree.atPath p = some n) : R.labelAt p = n.label := by
  simp [Region.labelAt, h]

/-- In a genuine `W`-tree, a child node's label is strictly smaller than
its parent's: a successor node `δ + 1` has children in `W_δ`, and a
limit node's unique child sits on a ladder rung below it (the ladder
hypothesis `IsFundSeq`). This is the label drop that makes a game step
a legal ledger step (`β < α`). -/
theorem label_lt_of_mem_children {fund : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hfund : IsFundSeq fund) {γ : Ordinal.{0}} {T : WTree.{0}}
    (hT : MemW fund γ T) {c : WTree.{0}} (hc : c ∈ T.children) :
    c.label < T.label := by
  obtain ⟨hI, -⟩ := hT
  rcases isWTree_cases hI with ⟨n, -, hT0⟩ | ⟨δ, cs, -, -, hTeq, hch⟩ |
      ⟨δ, k, c', hδlim, -, hTeq, hc'⟩
  · subst hT0
    simp [WTree.children] at hc
  · subst hTeq
    have hcl : c.label = δ := isWTree_root_label (hch c hc)
    rw [hcl]
    show δ < (WTree.node (δ + 1) none cs).label
    rw [WTree.label_node]
    exact lt_add_of_pos_right _ one_pos
  · subst hTeq
    simp only [WTree.children_node, List.mem_singleton] at hc
    subst hc
    have hcl : c.label = fund δ k := isWTree_root_label hc'
    rw [hcl]
    show fund δ k < (WTree.node δ none [c]).label
    rw [WTree.label_node]
    exact hfund δ hδlim k

/-- Unfolding a `bind` under `= some`: the bound computation yields `b`
exactly when the option holds a value whose image yields `b`. -/
theorem bind_eq_some {α β : Type*} {o : Option α} {f : α → Option β}
    {b : β} : o.bind f = some b ↔ ∃ a, o = some a ∧ f a = some b := by
  cases o <;> simp

/-- A descendant position's node is a child of its parent's node: the
node at `p ++ [k]` lies among the children of the node at `p`. -/
theorem WTree.mem_children_of_atPath_snoc {T : WTree.{u}} {p : List ℕ}
    {k : ℕ} {np nq : WTree.{u}} (hp : T.atPath p = some np)
    (hq : T.atPath (p ++ [k]) = some nq) : nq ∈ np.children := by
  induction p generalizing T with
  | nil =>
    rw [WTree.atPath_nil] at hp
    obtain rfl : T = np := Option.some.inj hp
    simp only [List.nil_append] at hq
    rw [WTree.atPath_cons, bind_eq_some] at hq
    obtain ⟨c, hc, hcat⟩ := hq
    rw [WTree.atPath_nil] at hcat
    obtain rfl : c = nq := Option.some.inj hcat
    exact List.mem_of_getElem? hc
  | cons a p ih =>
    rw [List.cons_append] at hq
    rw [WTree.atPath_cons, bind_eq_some] at hp hq
    obtain ⟨c₁, hc₁, hcp⟩ := hp
    obtain ⟨c₂, hc₂, hcq⟩ := hq
    rw [hc₁] at hc₂
    obtain rfl : c₁ = c₂ := Option.some.inj hc₂
    exact ih hcp hcq

/-- A child slot below the successor count is a genuine position: if
the node at `p` exists and `k` is below its successor count, the
position `p ++ [k]` holds a node. -/
theorem WTree.atPath_snoc_some_of_lt {T : WTree.{u}} {p : List ℕ}
    {np : WTree.{u}} {k : ℕ} (hat : T.atPath p = some np)
    (hk : k < np.children.length) :
    ∃ nq, T.atPath (p ++ [k]) = some nq := by
  induction p generalizing T np with
  | nil =>
    rw [WTree.atPath_nil] at hat
    obtain rfl : T = np := Option.some.inj hat
    refine ⟨T.children[k], ?_⟩
    show (T.children[k]?).bind (fun c => c.atPath []) = some T.children[k]
    rw [List.getElem?_eq_getElem hk]
    rfl
  | cons a p ih =>
    rw [WTree.atPath_cons, bind_eq_some] at hat
    obtain ⟨c, hc, hcp⟩ := hat
    obtain ⟨nq, hnq⟩ := ih hcp hk
    refine ⟨nq, ?_⟩
    rw [List.cons_append, WTree.atPath_cons, bind_eq_some]
    exact ⟨c, hc, hnq⟩

/-- The subtree at a position of a `W`-tree is itself a `W`-tree at its
own label (Schipperus's Proposition (ii), position form). -/
theorem memW_atPath {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    {γ : Ordinal.{u}} {T : WTree.{u}} (hT : MemW fund γ T) {p : List ℕ}
    {n : WTree.{u}} (hp : T.atPath p = some n) : MemW fund n.label n := by
  induction p generalizing T γ with
  | nil =>
    rw [WTree.atPath_nil] at hp
    obtain rfl : T = n := Option.some.inj hp
    rw [isWTree_root_label hT.1]
    exact hT
  | cons a p ih =>
    rw [WTree.atPath_cons, bind_eq_some] at hp
    obtain ⟨c, hc, hcp⟩ := hp
    exact ih (memW_child hT (List.mem_of_getElem? hc)) hcp

/-- Every `W`-tree has a leaf position: a position whose node is labelled
`0`. The first-child path down from the root reaches one — a successor
node has a nonempty child list, a limit node a single child — so a leaf
position is present in every genuine `W_3` tree. Leaf positions are
therefore exempt from the `DataAvailable` invariant (a focus datum's
label lies in `1 … 3`) and are built by separately legislated leaf
steps (`IterState.LeafStep`), not by focus steps. -/
theorem exists_leaf_atPath {fund : Ordinal.{u} → ℕ → Ordinal.{u}}
    {γ : Ordinal.{u}} {T : WTree.{u}} (h : IsWTree fund γ T) :
    ∃ q n, T.atPath q = some n ∧ n.label = 0 := by
  induction h with
  | leaf => exact ⟨[], _, rfl, rfl⟩
  | succ hne h ih =>
    obtain ⟨c, cs', hcs⟩ := List.exists_cons_of_ne_nil hne
    subst hcs
    obtain ⟨q, n, hq, h0⟩ := ih c List.mem_cons_self
    refine ⟨0 :: q, n, ?_, h0⟩
    rw [WTree.atPath_cons]
    exact hq
  | lim hγ hc ih =>
    obtain ⟨q, n, hq, h0⟩ := ih
    refine ⟨0 :: q, n, ?_, h0⟩
    rw [WTree.atPath_cons]
    exact hq

end GameIterTree

section BuildCreate

/-- Creating the pending successor `q` of a created node `p`: `q` joins
the created set, `p`'s remaining quota drops by one, and `q` starts
with the given quota `qq` (in the game step, the number of successors
of the node at `q`). -/
def BuildState.create (B : BuildState) (p q : List ℕ) (qq : ℕ) : BuildState where
  created := insert q B.created
  quota := Function.update (Function.update B.quota p (B.quota p - 1)) q qq

/-- After creation, the parent's remaining quota has dropped by one. -/
theorem BuildState.create_quota_parent {B : BuildState} {p q : List ℕ}
    {qq : ℕ} (hpq : p ≠ q) :
    (B.create p q qq).quota p = B.quota p - 1 := by
  simp [BuildState.create, hpq]

/-- After creation, the new node carries the given quota. -/
theorem BuildState.create_quota_new {B : BuildState} {p q : List ℕ}
    {qq : ℕ} : (B.create p q qq).quota q = qq := by
  simp [BuildState.create]

/-- Creation touches no other node's quota. -/
theorem BuildState.create_quota_other {B : BuildState} {p q x : List ℕ}
    {qq : ℕ} (hxp : x ≠ p) (hxq : x ≠ q) :
    (B.create p q qq).quota x = B.quota x := by
  simp [BuildState.create, hxp, hxq]

/-- Membership in the created set after creation. -/
theorem BuildState.create_mem_created {B : BuildState} {p q x : List ℕ}
    {qq : ℕ} :
    x ∈ (B.create p q qq).created ↔ x = q ∨ x ∈ B.created := by
  simp [BuildState.create]

end BuildCreate

section PosEntries

/-- The positive part of the ledger: unfinished entries with positive
remaining quota, as a multiset of `(label, quota)` pairs. -/
def PlayState.posEntries (S : PlayState) : Multiset (Ordinal.{0} × ℕ) :=
  (S.entries : Multiset (Ordinal.{0} × ℕ)).filter fun e => 0 < e.2

/-- The positive part of the build, read through a region: the
`(label, quota)` pairs of the positive-quota created positions. -/
def BuildState.posEntries (R : Region) (B : BuildState) :
    Multiset (Ordinal.{0} × ℕ) :=
  (B.created.val.filter (fun p => 0 < B.quota p)).map
    fun p => (R.labelAt p, B.quota p)

/-- Filtering commutes with erasing a point that passes the filter
(the multiset form; Mathlib has only the `Finset` version). -/
theorem Multiset.filter_erase_of {α : Type*} {p : α → Prop}
    [DecidablePred p] [DecidableEq α] {s : Multiset α} {a : α} (ha : p a) :
    (s.erase a).filter p = (s.filter p).erase a := by
  ext x
  by_cases hxa : x = a
  · subst hxa
    conv_lhs => rw [Multiset.count_filter_of_pos ha, Multiset.count_erase_self]
    conv_rhs => rw [Multiset.count_erase_self, Multiset.count_filter_of_pos ha]
  · conv_lhs => rw [Multiset.count_filter, Multiset.count_erase_of_ne hxa]
    conv_rhs => rw [Multiset.count_erase_of_ne hxa, Multiset.count_filter]

/-- The ledger side of the step accounting: a ledger focus step erases
exactly one copy of the focused entry `(α, r+1)` from the positive
entries, and books `(α, r)` (when `r > 0`) and `(β, qq)` (when
`qq > 0`). -/
theorem PlayState.posEntries_step (S : PlayState) {α β : Ordinal.{0}}
    {r qq : ℕ} :
    (S.step α r qq β).posEntries =
      S.posEntries.erase (α, r + 1) +
        (if r = 0 then 0 else {(α, r)}) +
        (if qq = 0 then 0 else {(β, qq)}) := by
  show ((S.step α r qq β).entries : Multiset (Ordinal.{0} × ℕ)).filter
      (fun e => 0 < e.2) =
    ((S.entries : Multiset (Ordinal.{0} × ℕ)).filter (fun e => 0 < e.2)).erase
      (α, r + 1) +
      (if r = 0 then 0 else {(α, r)}) +
      (if qq = 0 then 0 else {(β, qq)})
  have hcoe : ((S.step α r qq β).entries : Multiset (Ordinal.{0} × ℕ)) =
      stepLedger (↑S.entries) α r qq β := ledgerStep_coe _ _ _ _ _
  rw [hcoe]
  simp only [stepLedger, Multiset.filter_add]
  have hfe : (((S.entries : Multiset (Ordinal.{0} × ℕ)).erase
      (α, r + 1)).filter (fun e => 0 < e.2)) =
      (((S.entries : Multiset (Ordinal.{0} × ℕ)).filter
        (fun e => 0 < e.2)).erase (α, r + 1)) :=
    Multiset.filter_erase_of (show (0 : ℕ) < r + 1 by omega)
  rw [hfe]
  by_cases hr : r = 0
  · subst hr
    rw [if_pos rfl]
    simp only [Multiset.filter_zero, add_zero]
    by_cases hq : qq = 0
    · subst hq
      rw [if_pos rfl]
      simp [Multiset.filter_singleton]
    · rw [if_neg hq, Multiset.filter_singleton,
        if_pos (Nat.pos_of_ne_zero hq)]
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    rw [if_neg hr, Multiset.filter_singleton, if_pos hrpos]
    by_cases hq : qq = 0
    · subst hq
      rw [if_pos rfl]
      simp [Multiset.filter_singleton]
    · rw [if_neg hq, Multiset.filter_singleton,
        if_pos (Nat.pos_of_ne_zero hq)]

/-- The positive-quota multiset is the quota-projection of the positive
entries. -/
theorem PlayState.posQuotas_eq_map_posEntries (S : PlayState) :
    S.posQuotas = S.posEntries.map Prod.snd :=
  rfl

/-- The build-side positive-quota multiset is the quota-projection of
the positive entries. -/
theorem BuildState.posQuotas_eq_map_posEntries (R : Region)
    (B : BuildState) :
    B.posQuotas = (B.posEntries R).map Prod.snd := by
  show ((B.created.filter fun p => 0 < B.quota p).val.map B.quota :
      Multiset ℕ) =
    ((B.created.val.filter (fun p => 0 < B.quota p)).map
      fun p => (R.labelAt p, B.quota p)).map Prod.snd
  rw [Multiset.map_map, Finset.filter_val]
  congr 1

/-- The ledger/build correspondence at the quota level follows from the
positive-entry correspondence. -/
theorem PlayState.tracksBuild_of_posEntries {S : PlayState} {R : Region}
    {B : BuildState} (h : S.posEntries = B.posEntries R) :
    S.TracksBuild B := by
  rw [PlayState.TracksBuild, S.posQuotas_eq_map_posEntries,
    B.posQuotas_eq_map_posEntries R, h]

end PosEntries

section BuildAccounting

/-- The updated quota function, read as nested conditionals. -/
theorem BuildState.create_quota (B : BuildState) {p q x : List ℕ} {qq : ℕ}
    (hpq : p ≠ q) :
    (B.create p q qq).quota x =
      if x = q then qq else if x = p then B.quota p - 1 else B.quota x := by
  by_cases hxq : x = q
  · subst hxq
    rw [if_pos rfl, B.create_quota_new]
  · rw [if_neg hxq]
    by_cases hxp : x = p
    · subst hxp
      rw [if_pos rfl, B.create_quota_parent hpq]
    · rw [if_neg hxp, B.create_quota_other hxp hxq]

/-- The positive-quota created set after creation, at the `Finset`
level: the parent drops out exactly when its quota hits zero, and the
new node joins exactly when its quota is positive. -/
theorem BuildState.create_filter_pos (B : BuildState) {p q : List ℕ}
    {qq r : ℕ} (hp : p ∈ B.created) (hq : q ∉ B.created) (hpq : p ≠ q)
    (hquota : B.quota p = r + 1) :
    (B.create p q qq).created.filter (fun x => 0 < (B.create p q qq).quota x) =
      if qq = 0 then
        (if r = 0 then (B.created.filter (fun x => 0 < B.quota x)).erase p
          else B.created.filter (fun x => 0 < B.quota x))
      else
        insert q
          (if r = 0 then (B.created.filter (fun x => 0 < B.quota x)).erase p
            else B.created.filter (fun x => 0 < B.quota x)) := by
  have hqp : (B.create p q qq).quota p = r := by
    rw [B.create_quota_parent hpq, hquota, Nat.add_sub_cancel]
  have hqq : (B.create p q qq).quota q = qq := B.create_quota_new
  have hB : B.created.filter (fun x => 0 < (B.create p q qq).quota x) =
      if r = 0 then (B.created.filter (fun x => 0 < B.quota x)).erase p
        else B.created.filter (fun x => 0 < B.quota x) := by
    by_cases hr : r = 0
    · rw [if_pos hr]
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxmem, hxpos⟩
        refine ⟨?_, hxmem, ?_⟩
        · intro hxp
          subst hxp
          rw [hqp, hr] at hxpos
          exact absurd hxpos (Nat.lt_irrefl 0)
        · by_cases hxp : x = p
          · subst hxp
            rw [hqp, hr] at hxpos
            exact absurd hxpos (Nat.lt_irrefl 0)
          · have hxq : x ≠ q := fun h => hq (h ▸ hxmem)
            rwa [B.create_quota_other hxp hxq] at hxpos
      · rintro ⟨hxp, hxmem, hxpos⟩
        refine ⟨hxmem, ?_⟩
        have hxq : x ≠ q := fun h => hq (h ▸ hxmem)
        rwa [B.create_quota_other hxp hxq]
    · rw [if_neg hr]
      apply Finset.filter_congr
      intro x hxmem
      by_cases hxp : x = p
      · subst hxp
        rw [hqp, hquota]
        omega
      · have hxq : x ≠ q := fun h => hq (h ▸ hxmem)
        rw [B.create_quota_other hxp hxq]
  show (insert q B.created).filter (fun x => 0 < (B.create p q qq).quota x) = _
  simp only [Finset.filter_insert]
  rw [B.create_quota_new]
  by_cases hqq0 : qq = 0
  · rw [if_neg (show ¬ (0 : ℕ) < qq by omega), if_pos hqq0, hB]
  · rw [if_pos (Nat.pos_of_ne_zero hqq0), if_neg hqq0, hB]

/-- Mapping the updated quota function over the old positive set, when
the parent keeps positive quota: only the parent's image changes,
from `(label, r+1)` to `(label, r)`. -/
theorem BuildState.posEntries_map_create_of_pos (R : Region)
    (B : BuildState) {p q : List ℕ} {qq r : ℕ}
    (hp : p ∈ B.created) (hq : q ∉ B.created) (hpq : p ≠ q)
    (hquota : B.quota p = r + 1) :
    ((B.created.filter (fun x => 0 < B.quota x)).val.map
      fun x => (R.labelAt x, (B.create p q qq).quota x)) =
    (B.posEntries R).erase (R.labelAt p, r + 1) + {(R.labelAt p, r)} := by
  show ((B.created.filter (fun x => 0 < B.quota x)).val.map
      fun x => (R.labelAt x, (B.create p q qq).quota x)) =
    ((B.created.val.filter (fun x => 0 < B.quota x)).map
      fun x => (R.labelAt x, B.quota x)).erase (R.labelAt p, r + 1) +
      {(R.labelAt p, r)}
  have hpT : p ∈ B.created.filter (fun x => 0 < B.quota x) :=
    Finset.mem_filter.mpr ⟨hp, by rw [hquota]; omega⟩
  have hval : (B.created.filter (fun x => 0 < B.quota x)).val =
      p ::ₘ ((B.created.filter (fun x => 0 < B.quota x)).erase p).val :=
    (Multiset.cons_erase (by simpa using hpT)).symm
  have hfp : (R.labelAt p, (B.create p q qq).quota p) = (R.labelAt p, r) := by
    rw [B.create_quota_parent hpq, hquota, Nat.add_sub_cancel]
  have hmap : ((B.created.filter (fun x => 0 < B.quota x)).erase p).val.map
        (fun x => (R.labelAt x, (B.create p q qq).quota x)) =
      ((B.created.filter (fun x => 0 < B.quota x)).erase p).val.map
        (fun x => (R.labelAt x, B.quota x)) := by
    refine Multiset.map_congr rfl ?_
    intro x hx
    have hxmem : x ∈ (B.created.filter (fun x => 0 < B.quota x)).erase p :=
      Finset.mem_val.mp hx
    have hxp : x ≠ p := (Finset.mem_erase.mp hxmem).1
    have hxcr : x ∈ B.created :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxmem)).1
    have hxq : x ≠ q := fun h => hq (h ▸ hxcr)
    rw [B.create_quota_other hxp hxq]
  rw [hval, Multiset.map_cons, hfp, hmap, Finset.erase_val,
    Multiset.map_erase_of_mem _ _ (by simpa using hpT), hquota,
    Finset.filter_val, ← Multiset.singleton_add, add_comm]

/-- Mapping the updated quota function over the old positive set with
the parent erased: the map agrees with the old map, so one copy of the
parent's pair is erased. -/
theorem BuildState.posEntries_map_erase_create (R : Region)
    (B : BuildState) {p q : List ℕ} {qq r : ℕ}
    (hp : p ∈ B.created) (hq : q ∉ B.created) (_hpq : p ≠ q)
    (hquota : B.quota p = r + 1) :
    (((B.created.filter (fun x => 0 < B.quota x)).erase p).val.map
      fun x => (R.labelAt x, (B.create p q qq).quota x)) =
    (B.posEntries R).erase (R.labelAt p, r + 1) := by
  show (((B.created.filter (fun x => 0 < B.quota x)).erase p).val.map
      fun x => (R.labelAt x, (B.create p q qq).quota x)) =
    ((B.created.val.filter (fun x => 0 < B.quota x)).map
      fun x => (R.labelAt x, B.quota x)).erase (R.labelAt p, r + 1)
  have hpT : p ∈ B.created.filter (fun x => 0 < B.quota x) :=
    Finset.mem_filter.mpr ⟨hp, by rw [hquota]; omega⟩
  have hmap : (((B.created.filter (fun x => 0 < B.quota x)).erase p).val.map
        (fun x => (R.labelAt x, (B.create p q qq).quota x))) =
      (((B.created.filter (fun x => 0 < B.quota x)).erase p).val.map
        (fun x => (R.labelAt x, B.quota x))) := by
    refine Multiset.map_congr rfl ?_
    intro x hx
    have hxmem : x ∈ (B.created.filter (fun x => 0 < B.quota x)).erase p :=
      Finset.mem_val.mp hx
    have hxp : x ≠ p := (Finset.mem_erase.mp hxmem).1
    have hxcr : x ∈ B.created :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxmem)).1
    have hxq : x ≠ q := fun h => hq (h ▸ hxcr)
    rw [B.create_quota_other hxp hxq]
  rw [hmap, Finset.erase_val,
    Multiset.map_erase_of_mem _ _ (by simpa using hpT), hquota,
    Finset.filter_val]

end BuildAccounting

section BuildStepFormula

/-- The build side of the step accounting: creating a successor erases
exactly one copy of the parent's pair `(label, r+1)` from the positive
entries, and books `(label, r)` (when `r > 0`) and the new node's pair
(when its quota is positive). -/
theorem BuildState.posEntries_create (R : Region) (B : BuildState)
    {p q : List ℕ} {qq r : ℕ}
    (hp : p ∈ B.created) (hq : q ∉ B.created) (hpq : p ≠ q)
    (hquota : B.quota p = r + 1) :
    (B.create p q qq).posEntries R =
      (B.posEntries R).erase (R.labelAt p, r + 1) +
        (if r = 0 then 0 else {(R.labelAt p, r)}) +
        (if qq = 0 then 0 else {(R.labelAt q, qq)}) := by
  show (((B.create p q qq).created.val.filter
      (fun x => 0 < (B.create p q qq).quota x)).map
      fun x => (R.labelAt x, (B.create p q qq).quota x)) =
    (B.posEntries R).erase (R.labelAt p, r + 1) +
      (if r = 0 then 0 else {(R.labelAt p, r)}) +
      (if qq = 0 then 0 else {(R.labelAt q, qq)})
  rw [← Finset.filter_val, B.create_filter_pos hp hq hpq hquota]
  by_cases hr : r = 0 <;> by_cases hqq0 : qq = 0
  · simp only [if_pos hr, if_pos hqq0]
    rw [B.posEntries_map_erase_create R hp hq hpq hquota]
    simp
  · have hqT : q ∉ (B.created.filter (fun x => 0 < B.quota x)).erase p := by
      intro hmem
      exact hq (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem)).1
    simp only [if_pos hr, if_neg hqq0]
    rw [Finset.insert_val_of_notMem hqT, Multiset.map_cons, B.create_quota_new,
      B.posEntries_map_erase_create R hp hq hpq hquota,
      ← Multiset.singleton_add, add_comm, add_zero]
  · simp only [if_neg hr, if_pos hqq0]
    rw [B.posEntries_map_create_of_pos R hp hq hpq hquota, add_zero]
  · have hqT : q ∉ B.created.filter (fun x => 0 < B.quota x) := by
      intro hmem
      exact hq (Finset.mem_filter.mp hmem).1
    simp only [if_neg hr, if_neg hqq0]
    rw [Finset.insert_val_of_notMem hqT, Multiset.map_cons, B.create_quota_new,
      B.posEntries_map_create_of_pos R hp hq hpq hquota,
      ← Multiset.singleton_add]
    ac_rfl

end BuildStepFormula

section IterStateDef

/-- A ledger step at the entries level (the play component may grow):
`S₁` is reached from `S` by focusing an entry `(α, r+1)` and booking
a fresh entry `(β, q)` at a strictly smaller label. This is the ledger
image of a game step, whose play component is extended by the focus
step — unlike `PlayState.StepRel`, which keeps the play fixed. -/
def PlayState.LedgerStep (S S₁ : PlayState.{0}) : Prop :=
  ∃ α β r q, (α, r + 1) ∈ S.entries ∧ β < α ∧ β ≤ 3 ∧ (β = 0 → q = 0) ∧
    S₁.entries = ledgerStep S.entries α r q β

/-- A ledger step strictly decreases Φ in the Dershowitz–Manna order. -/
theorem PlayState.ledgerStep_phi_decrease {S S₁ : PlayState.{0}}
    (h : PlayState.LedgerStep S S₁) :
    Multiset.IsDershowitzMannaLT S₁.phi S.phi := by
  obtain ⟨α, β, r, q, hmem, hβ, -, -, hent⟩ := h
  have hphi : S₁.phi = (S.step α r q β).phi := by
    show phiOf (↑S₁.entries) = phiOf (↑(ledgerStep S.entries α r q β))
    rw [hent]
  rw [hphi]
  exact S.phi_step_decrease hmem hβ

/-- A ledger step from a well-formed state stays well-formed. -/
theorem PlayState.ledgerStep_wf {S S₁ : PlayState.{0}}
    (h : PlayState.LedgerStep S S₁) (hS : S.WF) : S₁.WF := by
  obtain ⟨α, β, r, q, hmem, -, hβ3, hq0, hent⟩ := h
  intro p hp
  rw [hent] at hp
  exact S.step_wf hS hmem hβ3 hq0 p hp

/-- The game state of the iteration: the play state (ledger), the strong
play, the build state, the region, the data table, the ladder and the
ambient `W_3` tree. -/
structure IterState where
  play : PlayState.{0}
  strong : StrongPlay.{0}
  build : BuildState
  region : Region
  tab : DataTable
  fund : Ordinal.{0} → ℕ → Ordinal.{0}
  hfund : IsFundSeq fund
  htree : MemW fund 3 region.tree

/-- The tree linkage: every created position is a position of the tree,
and the node's successor count is exactly its remaining quota plus the
number of successors already created (`nextSlot`). -/
def IterState.TreeLinked (G : IterState) : Prop :=
  ∀ p ∈ G.build.created, ∃ n, G.region.tree.atPath p = some n ∧
    n.children.length = G.build.quota p + G.build.nextSlot p

/-- The invariants maintained along the game-layer iteration. -/
def IterState.Inv (G : IterState) : Prop :=
  G.play.WF ∧
  G.strong.play = G.play.play ∧
  G.strong.StrongInvariant ∧
  G.play.posEntries = G.build.posEntries G.region ∧
  G.region.Exact G.fund ∧
  G.TreeLinked ∧
  G.build.PrefixClosed ∧
  G.build.ChildrenInitial ∧
  (∀ q n, G.region.tree.atPath q = some n → n.label ≠ 0 →
    ∃ F : FocusData, G.tab q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
      (F.label : Ordinal) = n.label)

/-- One game step, from the step data: the designated position `q` is
the next slot of the created parent `p`; the focus step `Tp` focalizes
the node `nq` at `q`. The strong play is extended, the build creates
`q` with the quota of its node, the region records the step's label at
`q` together with the `X`-sets `Xi`/`Xj` that realise it (the Builder
chooses the `Δ`-data at the step — paper §4 — so the label is
recovered from the region's own data at `q` by construction), and the
ledger takes the corresponding focus step. -/
noncomputable def IterState.step (G : IterState) (p : List ℕ) (F : FocusData)
    (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ) : IterState where
  play := ⟨(G.strong.extend Tp).play,
    ledgerStep G.play.entries (G.region.labelAt p) (G.build.quota p - 1)
      nq.children.length (F.label : Ordinal)⟩
  strong := G.strong.extend Tp
  build := G.build.create p (p ++ [G.build.nextSlot p]) nq.children.length
  region := { G.region with Xi := Function.update G.region.Xi (p ++ [G.build.nextSlot p]) Xi, Xj := Function.update G.region.Xj (p ++ [G.build.nextSlot p]) Xj, lab := Function.update G.region.lab (p ++ [G.build.nextSlot p]) (some Tp.label) }
  tab := G.tab
  fund := G.fund
  hfund := G.hfund
  htree := G.htree

/-- One game step, as a relation: the designated position is the next
slot of a created parent with positive quota; the node there is not a
leaf (leaf positions take `IterState.LeafStep` instead); the table
supplies `σ`-compatible focus data there; the focus step is legal and
exact; and the step chooses `X`-sets `Xi`/`Xj` whose `Δ`-labels at the
new node are exactly the step's two labels — the Builder's choice of
`Δ_x` (paper §4), recorded in the region at the new position, so the
exactness invariant holds by construction. Design decision (D): the
step chooses its `X`-sets; the earlier form demanded recovery from
the region's pre-existing `X`-data, which no step can supply — the
realising sets of `exists_succStep_realizing` are chosen, not found. -/
def IterState.Step (G G' : IterState) : Prop :=
  ∃ p F Tp nq Xi Xj,
    p ∈ G.build.created ∧ 0 < G.build.quota p ∧
    G.build.IsDesignated (p ++ [G.build.nextSlot p]) ∧
    G.tab (p ++ [G.build.nextSlot p]) = some F ∧ F.Legal ∧
    G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some nq ∧
    nq.label ≠ 0 ∧
    F.pos.1 = nq ∧
    Tp.data = F ∧ Tp.IsLegal G.strong.bound ∧ Tp.Exact G.strong.bound ∧
    (↑Tp.label.Δi : Set ℕ) = deltaLabel G.fund Xi nq ∧
    (↑Tp.label.Δj : Set ℕ) = deltaLabel G.fund Xj nq ∧
    G' = G.step p F Tp nq Xi Xj

/-- One leaf step, from the step data: the designated position `q` is
the next slot of the created parent `p`, and the node `nq` there is a
terminal node `WTree.node 0 (some n) []`. No focus data is consulted —
a leaf admits none — so the strong play is extended by the leaf label
`SimLabel.leafLabel n`, the build creates `q` with quota `0`, the
region records the leaf label at `q`, and the ledger takes the
corresponding focus step with the empty new obligation `(0, 0)` (the
paper §2.4 terminal case; `Region.exact_leaf` forces the label form). -/
noncomputable def IterState.leafStep (G : IterState) (p : List ℕ) (n : ℕ)
    (nq : WTree.{0}) : IterState where
  play := ⟨(G.strong.extendLeaf nq (SimLabel.leafLabel n)).play,
    ledgerStep G.play.entries (G.region.labelAt p) (G.build.quota p - 1)
      0 0⟩
  strong := G.strong.extendLeaf nq (SimLabel.leafLabel n)
  build := G.build.create p (p ++ [G.build.nextSlot p]) 0
  region := { G.region with lab := Function.update G.region.lab (p ++ [G.build.nextSlot p]) (some (SimLabel.leafLabel n)) }
  tab := G.tab
  fund := G.fund
  hfund := G.hfund
  htree := G.htree

/-- One leaf step, as a relation: the designated position is the next
slot of a created parent with positive quota, and the node there is a
terminal node. -/
def IterState.LeafStep (G G' : IterState) : Prop :=
  ∃ p n nq,
    p ∈ G.build.created ∧ 0 < G.build.quota p ∧
    G.build.IsDesignated (p ++ [G.build.nextSlot p]) ∧
    G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some nq ∧
    nq = WTree.node 0 (some n) [] ∧
    G' = G.leafStep p n nq

end IterStateDef

section BuildMaint

/-- Appending a single slot cannot equal a longer position: if
`x ++ [k] = p ++ [j]` then `x = p` (and `k = j`). -/
theorem List.append_singleton_inj_left {x p : List ℕ} {k j : ℕ}
    (h : x ++ [k] = p ++ [j]) : x = p := by
  have hlen : x.length = p.length := by
    have h1 := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at h1
    omega
  exact (List.append_inj h hlen).1

/-- Prefixes of `p ++ [k]` are prefixes of `p`, `p` itself, or the whole
list. -/
theorem List.isPrefix_append_singleton {p : List ℕ} {k : ℕ} {y : List ℕ}
    (h : y <+: p ++ [k]) : y <+: p ∨ y = p ∨ y = p ++ [k] := by
  induction p generalizing y with
  | nil =>
    obtain ⟨t, ht⟩ := h
    simp only [List.nil_append] at ht
    cases y with
    | nil => exact Or.inl ⟨[], by simp⟩
    | cons a t' =>
      simp only [List.cons_append] at ht
      have ha : a = k := (List.cons.inj ht).1
      have ht0 : t' = [] := by
        have h2 := (List.cons.inj ht).2
        simp at h2
        exact h2.1
      subst ha; subst ht0
      exact Or.inr (Or.inr rfl)
  | cons a p ih =>
    obtain ⟨t, ht⟩ := h
    cases y with
    | nil => exact Or.inl ⟨a :: p, by simp⟩
    | cons b t' =>
      simp only [List.cons_append] at ht
      have hb : b = a := (List.cons.inj ht).1
      have ht' : t' ++ t = p ++ [k] := (List.cons.inj ht).2
      subst hb
      rcases ih ⟨t, ht'⟩ with h1 | h1 | h1
      · obtain ⟨s, hs⟩ := h1
        exact Or.inl ⟨s, by rw [List.cons_append, hs]⟩
      · exact Or.inr (Or.inl (by rw [h1]))
      · exact Or.inr (Or.inr (by rw [List.cons_append, h1]))

/-- After creating the parent's next slot, the parent's next slot
advances by exactly one. -/
theorem BuildState.nextSlot_create_parent (B : BuildState) {p : List ℕ} {qq : ℕ}
    (hchild : B.ChildrenInitial) :
    (B.create p (p ++ [B.nextSlot p]) qq).nextSlot p = B.nextSlot p + 1 := by
  show Nat.find (exists_missing_slot (B.create p (p ++ [B.nextSlot p]) qq) p) =
    B.nextSlot p + 1
  rw [Nat.find_eq_iff]
  constructor
  · rw [BuildState.create_mem_created]
    rintro (h | h)
    · have h2 : B.nextSlot p + 1 = B.nextSlot p :=
        (List.cons.inj (List.append_inj h rfl).2).1
      omega
    · exact absurd (B.lt_nextSlot_of_mem hchild h) (by omega)
  · intro m hm
    have hmem : p ++ [m] ∈ (B.create p (p ++ [B.nextSlot p]) qq).created := by
      rw [BuildState.create_mem_created]
      rcases Nat.lt_or_ge m (B.nextSlot p) with h | h
      · exact Or.inr (B.nextSlot_mem_of_lt p h)
      · have hm0 : m = B.nextSlot p := by omega
        exact Or.inl (by rw [hm0])
    exact fun hn => hn hmem

/-- Creating a slot under a different parent does not move that parent's
next slot. -/
theorem BuildState.nextSlot_create_other (B : BuildState) {p x : List ℕ} {qq : ℕ}
    (hx : x ≠ p) :
    (B.create p (p ++ [B.nextSlot p]) qq).nextSlot x = B.nextSlot x := by
  apply le_antisymm
  · show Nat.find (exists_missing_slot (B.create p (p ++ [B.nextSlot p]) qq) x) ≤
      B.nextSlot x
    apply Nat.find_min'
    rw [BuildState.create_mem_created]
    rintro (h | h)
    · exact hx (List.append_singleton_inj_left h)
    · exact B.nextSlot_not_mem x h
  · by_contra hlt
    push Not at hlt
    have hmem : x ++ [(B.create p (p ++ [B.nextSlot p]) qq).nextSlot x] ∉
        (B.create p (p ++ [B.nextSlot p]) qq).created :=
      (B.create p (p ++ [B.nextSlot p]) qq).nextSlot_not_mem x
    have hmem2 : x ++ [(B.create p (p ++ [B.nextSlot p]) qq).nextSlot x] ∈
        B.created := by
      have h3 := Nat.find_min (exists_missing_slot B x) hlt
      exact not_not.mp h3
    exact hmem (Finset.mem_insert_of_mem hmem2)

/-- The fresh node's next slot is `0`: no successor of it is created yet
(under prefix-closure, a created child would force the node itself to
be created). -/
theorem BuildState.nextSlot_create_new (B : BuildState) {p : List ℕ} {qq : ℕ}
    (hpre : B.PrefixClosed) (hqnot : p ++ [B.nextSlot p] ∉ B.created) :
    (B.create p (p ++ [B.nextSlot p]) qq).nextSlot (p ++ [B.nextSlot p]) = 0 := by
  show Nat.find (exists_missing_slot (B.create p (p ++ [B.nextSlot p]) qq)
      (p ++ [B.nextSlot p])) = 0
  rw [Nat.find_eq_iff]
  constructor
  · rw [BuildState.create_mem_created]
    rintro (h | h)
    · have hlen := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    · exact hqnot (hpre _ h _ ⟨[0], rfl⟩)
  · intro m hm
    omega

/-- Creation preserves prefix-closure. -/
theorem BuildState.create_prefixClosed (B : BuildState) {p : List ℕ} {qq : ℕ}
    (hpre : B.PrefixClosed) (hp : p ∈ B.created) :
    (B.create p (p ++ [B.nextSlot p]) qq).PrefixClosed := by
  intro x hx y hy
  rw [BuildState.create_mem_created] at hx ⊢
  rcases hx with rfl | hx
  · rcases List.isPrefix_append_singleton hy with h1 | h1 | h1
    · exact Or.inr (hpre p hp y h1)
    · subst h1; exact Or.inr hp
    · exact Or.inl h1
  · exact Or.inr (hpre x hx y hy)

/-- Creation preserves the per-parent initial-segment invariant. -/
theorem BuildState.create_childrenInitial (B : BuildState) {p : List ℕ} {qq : ℕ}
    (hchild : B.ChildrenInitial) :
    (B.create p (p ++ [B.nextSlot p]) qq).ChildrenInitial := by
  intro x k hxk j hj
  rw [BuildState.create_mem_created] at hxk ⊢
  rcases hxk with h | h
  · have hxp : x = p := List.append_singleton_inj_left h
    have hlen : x.length = p.length := congrArg List.length hxp
    have hk : k = B.nextSlot p := (List.cons.inj (List.append_inj h hlen).2).1
    have hmem : p ++ [j] ∈ B.created := by
      have hj' : j < B.nextSlot p := by rw [← hk]; exact hj
      exact B.nextSlot_mem_of_lt p hj'
    rw [hxp]
    exact Or.inr hmem
  · exact Or.inr (hchild x k h j hj)

end BuildMaint

section IterStep

/-- One game step preserves every invariant and takes a ledger step.
The step data: the designated position is the next slot of a created
parent with positive quota; the table supplies `σ`-compatible focus
data there; the focus step is legal and exact; and the step's label is
recovered from the `X`-sets the step itself chooses and records at
the new node. (2026-12-09 03:xx: the designated-position hypothesis,
the table entry, legality, and the pos equation were removed from the
signature — the proof never consults them, so the same lemma now
serves steps under any designation order, in particular the BFS order
of the (C) E3 section; see `IterState.step_of_bfsStep`.) -/
theorem IterState.step_ledgerStep {G : IterState} {p : List ℕ} {F : FocusData}
    {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    (hG : G.Inv)
    (hp : p ∈ G.build.created) (hqpos : 0 < G.build.quota p)
    (hat : G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some nq)
    (hFlabel : (F.label : Ordinal) = nq.label)
    (hTp : Tp.data = F ∧ Tp.IsLegal G.strong.bound ∧ Tp.Exact G.strong.bound)
    (hrecI : (↑Tp.label.Δi : Set ℕ) = deltaLabel G.fund Xi nq)
    (hrecJ : (↑Tp.label.Δj : Set ℕ) = deltaLabel G.fund Xj nq) :
    PlayState.LedgerStep G.play (G.step p F Tp nq Xi Xj).play ∧
      (G.step p F Tp nq Xi Xj).Inv := by
  obtain ⟨hWF, _hPlay, hSI, hLink, hExact, hTree, hPre, hChild, hData⟩ := hG
  have hpq : p ≠ p ++ [G.build.nextSlot p] := by
    intro h
    have h1 := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at h1
    omega
  have hqnot : p ++ [G.build.nextSlot p] ∉ G.build.created :=
    G.build.nextSlot_not_mem p
  obtain ⟨np, hatp, hchp⟩ := hTree p hp
  have hα : G.region.labelAt p = np.label := Region.labelAt_of_atPath hatp
  have hβlabel : G.region.labelAt (p ++ [G.build.nextSlot p]) = nq.label :=
    Region.labelAt_of_atPath hat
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
  have hledger : PlayState.LedgerStep G.play (G.step p F Tp nq Xi Xj).play := by
    refine ⟨G.region.labelAt p, (F.label : Ordinal), G.build.quota p - 1,
      nq.children.length, hmem, ?_, hβ3, hβ0, rfl⟩
    rw [hFlabel, hα]
    exact hβlt
  refine ⟨hledger, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact PlayState.ledgerStep_wf hledger hWF
  · exact G.strong.extend_preserves Tp hSI hTp.2.1
  · have hA := PlayState.posEntries_step G.play (α := G.region.labelAt p)
      (β := (F.label : Ordinal)) (r := G.build.quota p - 1)
      (qq := nq.children.length)
    have hB := BuildState.posEntries_create G.region G.build
      (p := p) (q := p ++ [G.build.nextSlot p]) (qq := nq.children.length)
      (r := G.build.quota p - 1) hp hqnot hpq (by omega)
    show (G.play.step (G.region.labelAt p) (G.build.quota p - 1)
        nq.children.length (F.label : Ordinal)).posEntries =
      (G.build.create p (p ++ [G.build.nextSlot p])
        nq.children.length).posEntries G.region
    rw [hA, hB, hLink,
      show G.region.labelAt (p ++ [G.build.nextSlot p]) = (F.label : Ordinal) from
        hβlabel.trans hFlabel.symm]
  · intro p' n' L' hat' hlab'
    by_cases hp'q : p' = p ++ [G.build.nextSlot p]
    · subst hp'q
      have hL : L' = Tp.label := by
        have h1 : (Function.update G.region.lab (p ++ [G.build.nextSlot p])
            (some Tp.label)) (p ++ [G.build.nextSlot p]) = some L' := hlab'
        rw [show (Function.update G.region.lab (p ++ [G.build.nextSlot p])
            (some Tp.label)) (p ++ [G.build.nextSlot p]) = some Tp.label from by
          simp [Function.update]] at h1
        exact (Option.some.inj h1).symm
      subst hL
      have hn' : n' = nq := Option.some.inj (hat'.symm.trans hat)
      rw [hn']
      have hXi : (G.step p F Tp nq Xi Xj).region.Xi (p ++ [G.build.nextSlot p]) = Xi := by
        show Function.update G.region.Xi (p ++ [G.build.nextSlot p]) Xi
          (p ++ [G.build.nextSlot p]) = Xi
        simp [Function.update]
      have hXj : (G.step p F Tp nq Xi Xj).region.Xj (p ++ [G.build.nextSlot p]) = Xj := by
        show Function.update G.region.Xj (p ++ [G.build.nextSlot p]) Xj
          (p ++ [G.build.nextSlot p]) = Xj
        simp [Function.update]
      rw [hXi, hXj]
      exact ⟨hrecI, hrecJ⟩
    · have hlab : G.region.lab p' = some L' := by
        have h1 : (Function.update G.region.lab (p ++ [G.build.nextSlot p])
            (some Tp.label)) p' = some L' := hlab'
        rwa [Function.update_of_ne hp'q] at h1
      have hXi : (G.step p F Tp nq Xi Xj).region.Xi p' = G.region.Xi p' := by
        show Function.update G.region.Xi (p ++ [G.build.nextSlot p]) Xi p' =
          G.region.Xi p'
        rw [Function.update_of_ne hp'q]
      have hXj : (G.step p F Tp nq Xi Xj).region.Xj p' = G.region.Xj p' := by
        show Function.update G.region.Xj (p ++ [G.build.nextSlot p]) Xj p' =
          G.region.Xj p'
        rw [Function.update_of_ne hp'q]
      rw [hXi, hXj]
      exact hExact p' n' L' hat' hlab
  · show ∀ x ∈ (G.build.create p (p ++ [G.build.nextSlot p])
        nq.children.length).created, ∃ n,
      G.region.tree.atPath x = some n ∧
        n.children.length =
          (G.build.create p (p ++ [G.build.nextSlot p])
            nq.children.length).quota x +
          (G.build.create p (p ++ [G.build.nextSlot p])
            nq.children.length).nextSlot x
    intro x hx
    rw [BuildState.create_mem_created] at hx
    rcases hx with rfl | hx
    · refine ⟨nq, hat, ?_⟩
      rw [BuildState.create_quota_new,
        BuildState.nextSlot_create_new G.build hPre hqnot]
      simp
    · obtain ⟨nx, hatx, hchx⟩ := hTree x hx
      refine ⟨nx, hatx, ?_⟩
      by_cases hxp : x = p
      · rw [hxp] at hchx ⊢
        rw [BuildState.create_quota_parent hpq,
          BuildState.nextSlot_create_parent G.build hChild]
        omega
      · have hxq : x ≠ p ++ [G.build.nextSlot p] := by
          intro hxx
          exact hqnot (hxx ▸ hx)
        rw [BuildState.create_quota_other hxp hxq,
          BuildState.nextSlot_create_other G.build hxp]
        exact hchx
  · exact G.build.create_prefixClosed hPre hp
  · exact G.build.create_childrenInitial hChild
  · exact hData

/-- A step in the relation preserves the invariants and takes a ledger
step. -/
theorem IterState.step_of_step {G G₂ : IterState} (hG : G.Inv)
    (hstep : IterState.Step G G₂) :
    PlayState.LedgerStep G.play G₂.play ∧ G₂.Inv := by
  obtain ⟨p, F, Tp, nq, Xi, Xj, hp, hqpos, _hdes, htab, _hF, hat, hnq, _hFpos,
    hTpD, hTpL, hTpE, hrecI, hrecJ, rfl⟩ := hstep
  have hInv := hG
  obtain ⟨-, -, -, -, -, -, -, -, hData⟩ := hInv
  obtain ⟨F', htab', -, -, hFlabel'⟩ := hData _ _ hat hnq
  have hFeq : F' = F := Option.some.inj (htab'.symm.trans htab)
  rw [hFeq] at hFlabel'
  have hTp' : Tp.data = F ∧ Tp.IsLegal G.strong.bound ∧ Tp.Exact G.strong.bound :=
    ⟨hTpD, hTpL, hTpE⟩
  exact IterState.step_ledgerStep hG hp hqpos hat hFlabel' hTp' hrecI hrecJ

/-- One leaf step preserves every invariant and takes a ledger step.
The step data: the designated position is the next slot of a created
parent with positive quota, and the node there is a terminal node. The
ledger books the empty new obligation `(0, 0)`; the strong play is
extended by the leaf label; the region records the leaf label, which
is exact by `deltaLabel_leaf`; and the weakened `DataAvailable` is
kept — the new position is a leaf, so it is exempt, and every other
position keeps its old datum. (2026-12-09 03:xx: the designated-position
hypothesis was removed from the signature — the proof never consults
it, so the same lemma now serves leaf steps under any designation
order, in particular the BFS order of the (C) E3 section; see
`IterState.leafStep_of_bfsLeafStep`.) -/
theorem IterState.leafStep_ledgerStep {G : IterState} {p : List ℕ} {n : ℕ}
    {nq : WTree.{0}}
    (hG : G.Inv)
    (hp : p ∈ G.build.created) (hqpos : 0 < G.build.quota p)
    (hat : G.region.tree.atPath (p ++ [G.build.nextSlot p]) = some nq)
    (hnq : nq = WTree.node 0 (some n) []) :
    PlayState.LedgerStep G.play (G.leafStep p n nq).play ∧
      (G.leafStep p n nq).Inv := by
  obtain ⟨hWF, _hPlay, hSI, hLink, hExact, hTree, hPre, hChild, hData⟩ := hG
  have hpq : p ≠ p ++ [G.build.nextSlot p] := by
    intro h
    have h1 := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at h1
    omega
  have hqnot : p ++ [G.build.nextSlot p] ∉ G.build.created :=
    G.build.nextSlot_not_mem p
  obtain ⟨np, hatp, hchp⟩ := hTree p hp
  have hα : G.region.labelAt p = np.label := Region.labelAt_of_atPath hatp
  have hβlabel : G.region.labelAt (p ++ [G.build.nextSlot p]) = nq.label :=
    Region.labelAt_of_atPath hat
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
  -- The parent is not a leaf: it still has quota, hence a successor
  -- left to create, while a label-`0` node has no children at all.
  have hplabel : np.label ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := memW_zero (h0 ▸ memW_atPath G.htree hatp)
    have hcl : np.children.length = 0 := by
      rw [hm]; rfl
    omega
  have h0lt : (0 : Ordinal.{0}) < np.label :=
    lt_of_le_of_ne zero_le (Ne.symm hplabel)
  have hβ3 : (0 : Ordinal.{0}) ≤ 3 := le_of_lt (lt_of_lt_of_le h0lt hα3)
  have hβ0 : (0 : Ordinal.{0}) = 0 → (0 : ℕ) = 0 := fun _ => rfl
  have hr1 : G.build.quota p - 1 + 1 = G.build.quota p := by omega
  have hmem : (G.region.labelAt p, G.build.quota p - 1 + 1) ∈ G.play.entries := by
    rw [hr1]; exact hmem0
  have hledger : PlayState.LedgerStep G.play (G.leafStep p n nq).play := by
    refine ⟨G.region.labelAt p, (0 : Ordinal.{0}), G.build.quota p - 1, 0,
      hmem, ?_, hβ3, hβ0, rfl⟩
    rw [hα]
    exact h0lt
  refine ⟨hledger, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact PlayState.ledgerStep_wf hledger hWF
  · exact G.strong.extendLeaf_preserves nq (SimLabel.leafLabel n) hSI
  · have hA := PlayState.posEntries_step G.play (α := G.region.labelAt p)
      (β := (0 : Ordinal.{0})) (r := G.build.quota p - 1) (qq := 0)
    have hB := BuildState.posEntries_create G.region G.build
      (p := p) (q := p ++ [G.build.nextSlot p]) (qq := 0)
      (r := G.build.quota p - 1) hp hqnot hpq (by omega)
    show (G.play.step (G.region.labelAt p) (G.build.quota p - 1)
        0 (0 : Ordinal.{0})).posEntries =
      (G.build.create p (p ++ [G.build.nextSlot p]) 0).posEntries G.region
    rw [hA, hB, hLink,
      show G.region.labelAt (p ++ [G.build.nextSlot p]) = (0 : Ordinal.{0}) from by
        rw [hβlabel, hnq]; rfl]
  · intro p' n' L' hat' hlab'
    by_cases hp'q : p' = p ++ [G.build.nextSlot p]
    · subst hp'q
      have hL : L' = SimLabel.leafLabel n := by
        have h1 : (Function.update G.region.lab (p ++ [G.build.nextSlot p])
            (some (SimLabel.leafLabel n))) (p ++ [G.build.nextSlot p]) = some L' :=
          hlab'
        rw [show (Function.update G.region.lab (p ++ [G.build.nextSlot p])
            (some (SimLabel.leafLabel n))) (p ++ [G.build.nextSlot p]) =
            some (SimLabel.leafLabel n) from by
          simp [Function.update]] at h1
        exact (Option.some.inj h1).symm
      subst hL
      have hn' : n' = nq := Option.some.inj (hat'.symm.trans hat)
      rw [hn', hnq]
      constructor
      · rw [SimLabel.leafLabel_i, Finset.coe_singleton, deltaLabel_leaf]
      · rw [SimLabel.leafLabel_j, Finset.coe_singleton, deltaLabel_leaf]
    · have hlab : G.region.lab p' = some L' := by
        have h1 : (Function.update G.region.lab (p ++ [G.build.nextSlot p])
            (some (SimLabel.leafLabel n))) p' = some L' := hlab'
        rwa [Function.update_of_ne hp'q] at h1
      exact hExact p' n' L' hat' hlab
  · show ∀ x ∈ (G.build.create p (p ++ [G.build.nextSlot p])
        0).created, ∃ n,
      G.region.tree.atPath x = some n ∧
        n.children.length =
          (G.build.create p (p ++ [G.build.nextSlot p]) 0).quota x +
          (G.build.create p (p ++ [G.build.nextSlot p]) 0).nextSlot x
    intro x hx
    rw [BuildState.create_mem_created] at hx
    rcases hx with rfl | hx
    · refine ⟨nq, hat, ?_⟩
      have hch0 : nq.children.length = 0 := by
        rw [hnq]; rfl
      rw [BuildState.create_quota_new,
        BuildState.nextSlot_create_new G.build hPre hqnot]
      omega
    · obtain ⟨nx, hatx, hchx⟩ := hTree x hx
      refine ⟨nx, hatx, ?_⟩
      by_cases hxp : x = p
      · rw [hxp] at hchx ⊢
        rw [BuildState.create_quota_parent hpq,
          BuildState.nextSlot_create_parent G.build hChild]
        omega
      · have hxq : x ≠ p ++ [G.build.nextSlot p] := by
          intro hxx
          exact hqnot (hxx ▸ hx)
        rw [BuildState.create_quota_other hxp hxq,
          BuildState.nextSlot_create_other G.build hxp]
        exact hchx
  · exact G.build.create_prefixClosed hPre hp
  · exact G.build.create_childrenInitial hChild
  · exact hData

/-- A step in the leaf relation preserves the invariants and takes a
ledger step. -/
theorem IterState.leafStep_of_leafStep {G G₂ : IterState} (hG : G.Inv)
    (hstep : IterState.LeafStep G G₂) :
    PlayState.LedgerStep G.play G₂.play ∧ G₂.Inv := by
  obtain ⟨p, n, nq, hp, hqpos, _hdes, hat, hnq, rfl⟩ := hstep
  exact IterState.leafStep_ledgerStep hG hp hqpos hat hnq

/-- Either step relation: a focus step or a leaf step. The iteration
runs on this union — a designated position is either a leaf (built by
a leaf step) or a genuine successor/limit node (built by a focus
step). -/
def IterState.AnyStep (G G' : IterState) : Prop :=
  IterState.Step G G' ∨ IterState.LeafStep G G'

/-- Either step preserves every invariant and takes a ledger step. -/
theorem IterState.anyStep_ledgerStep {G G₂ : IterState} (hG : G.Inv)
    (h : IterState.AnyStep G G₂) :
    PlayState.LedgerStep G.play G₂.play ∧ G₂.Inv := by
  rcases h with h | h
  · exact IterState.step_of_step hG h
  · exact IterState.leafStep_of_leafStep hG h

/-- The iteration over either step, conditional on a step-availability
oracle: from any invariant state there is a finite chain of game
steps ending in a complete state — Φ strictly decreases along the
chain in the Dershowitz–Manna order, so the chain terminates. -/
theorem IterState.exists_chain_to_complete_any_aux
    (oracle : ∀ G₁ : IterState, G₁.Inv → G₁.play.Unfinished →
      ∃ G₂, IterState.AnyStep G₁ G₂ ∧ G₂.Inv)
    (M : Multiset Ordinal.{0}) :
    ∀ G : IterState, G.Inv → G.play.phi = M →
      ∃ G', Relation.ReflTransGen IterState.AnyStep G G' ∧ G'.play.Complete ∧
        G'.Inv := by
  refine dm_wellFounded.induction
    (C := fun M => ∀ G : IterState, G.Inv → G.play.phi = M →
      ∃ G', Relation.ReflTransGen IterState.AnyStep G G' ∧ G'.play.Complete ∧
        G'.Inv) M ?_
  intro M ih G hG hphi
  rcases Classical.em G.play.Complete with hcomp | hcomp
  · exact ⟨G, Relation.ReflTransGen.refl, hcomp, hG⟩
  · have hunf : G.play.Unfinished := by
      rw [PlayState.complete_iff_not_unfinished] at hcomp
      exact not_not.mp hcomp
    obtain ⟨G₂, hstep, hG₂⟩ := oracle G hG hunf
    have hdec : Multiset.IsDershowitzMannaLT G₂.play.phi M := by
      rw [← hphi]
      exact PlayState.ledgerStep_phi_decrease (IterState.anyStep_ledgerStep hG hstep).1
    obtain ⟨G', hchain, hcomp', hG'⟩ := ih G₂.play.phi hdec G₂ hG₂ rfl
    exact ⟨G', Relation.ReflTransGen.head hstep hchain, hcomp', hG'⟩

/-- Theorem `thm:completion`, game-layer form over either step: from
any invariant state there is a finite chain of game steps ending in a
complete invariant state. -/
theorem IterState.exists_chain_to_complete_any
    (oracle : ∀ G₁ : IterState, G₁.Inv → G₁.play.Unfinished →
      ∃ G₂, IterState.AnyStep G₁ G₂ ∧ G₂.Inv)
    (G : IterState) (hG : G.Inv) :
    ∃ G', Relation.ReflTransGen IterState.AnyStep G G' ∧ G'.play.Complete ∧
      G'.Inv :=
  IterState.exists_chain_to_complete_any_aux oracle G.play.phi G hG rfl

/-- The iteration, conditional on a step-availability oracle: from any
invariant state there is a finite chain of game steps ending in a
complete state — Φ strictly decreases along the chain in the
Dershowitz–Manna order, so the chain terminates. -/
theorem IterState.exists_chain_to_complete_aux
    (oracle : ∀ G₁ : IterState, G₁.Inv → G₁.play.Unfinished →
      ∃ G₂, IterState.Step G₁ G₂ ∧ G₂.Inv)
    (M : Multiset Ordinal.{0}) :
    ∀ G : IterState, G.Inv → G.play.phi = M →
      ∃ G', Relation.ReflTransGen IterState.Step G G' ∧ G'.play.Complete ∧
        G'.Inv := by
  refine dm_wellFounded.induction
    (C := fun M => ∀ G : IterState, G.Inv → G.play.phi = M →
      ∃ G', Relation.ReflTransGen IterState.Step G G' ∧ G'.play.Complete ∧
        G'.Inv) M ?_
  intro M ih G hG hphi
  rcases Classical.em G.play.Complete with hcomp | hcomp
  · exact ⟨G, Relation.ReflTransGen.refl, hcomp, hG⟩
  · have hunf : G.play.Unfinished := by
      rw [PlayState.complete_iff_not_unfinished] at hcomp
      exact not_not.mp hcomp
    obtain ⟨G₂, hstep, hG₂⟩ := oracle G hG hunf
    have hdec : Multiset.IsDershowitzMannaLT G₂.play.phi M := by
      rw [← hphi]
      exact PlayState.ledgerStep_phi_decrease (IterState.step_of_step hG hstep).1
    obtain ⟨G', hchain, hcomp', hG'⟩ := ih G₂.play.phi hdec G₂ hG₂ rfl
    exact ⟨G', Relation.ReflTransGen.head hstep hchain, hcomp', hG'⟩

/-- Theorem `thm:completion`, game-layer form: from any invariant state
there is a finite chain of game steps ending in a complete invariant
state. -/
theorem IterState.exists_chain_to_complete
    (oracle : ∀ G₁ : IterState, G₁.Inv → G₁.play.Unfinished →
      ∃ G₂, IterState.Step G₁ G₂ ∧ G₂.Inv)
    (G : IterState) (hG : G.Inv) :
    ∃ G', Relation.ReflTransGen IterState.Step G G' ∧ G'.play.Complete ∧
      G'.Inv :=
  IterState.exists_chain_to_complete_aux oracle G.play.phi G hG rfl

/-- The (C2) collapse at the game layer: at a complete invariant state
no position is pending, the strong play satisfies the strong invariant,
and the region is exact. -/
theorem IterState.complete_collapse {G' : IterState} (hG' : G'.Inv)
    (hcomp : G'.play.Complete) :
    G'.build.pending = ∅ ∧ G'.strong.StrongInvariant ∧
      G'.region.Exact G'.fund := by
  obtain ⟨-, -, hSI, hLink, hExact, -, -, -, -⟩ := hG'
  refine ⟨?_, hSI, hExact⟩
  exact PlayState.no_pending_of_complete_of_tracksBuild G'.play G'.build
    (PlayState.tracksBuild_of_posEntries hLink) hcomp

/-- The initial iteration state for a `W_3` tree: the root is created
with the full successor quota, the ledger holds the single entry
`(3, children.length)`, and the strong play is empty. -/
def IterState.initial (T : WTree.{0})
    (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund) (hT : MemW fund 3 T) (tab : DataTable)
    (_hdata : ∀ q n, T.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label) : IterState where
  play := ⟨StrongPlay.empty.play, [(3, T.children.length)]⟩
  strong := StrongPlay.empty
  build := ⟨{[]}, fun p => if p = [] then T.children.length else 0⟩
  region := ⟨T, fun _ => ∅, fun _ => ∅, fun _ => none⟩
  tab := tab
  fund := fund
  hfund := hfund
  htree := hT

/-- The initial state satisfies every invariant. -/
theorem IterState.initial_inv (T : WTree.{0})
    (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund) (hT : MemW fund 3 T) (tab : DataTable)
    (hdata : ∀ q n, T.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label) :
    (IterState.initial T fund hfund hT tab hdata).Inv := by
  refine ⟨?_, rfl, StrongPlay.empty_strongInvariant, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ [(3, T.children.length)] := hp
    simp only [List.mem_singleton] at hp'
    subst hp'
    exact ⟨le_refl 3, by simp⟩
  · have hlab : (IterState.initial T fund hfund hT tab hdata).region.labelAt [] = 3 := by
      rw [Region.labelAt_of_atPath (WTree.atPath_nil T)]
      exact isWTree_root_label hT.1
    have hq0 : (IterState.initial T fund hfund hT tab hdata).build.quota [] =
        T.children.length := by
      show (if ([] : List ℕ) = [] then T.children.length else 0) =
        T.children.length
      exact if_pos rfl
    have h1 : (IterState.initial T fund hfund hT tab hdata).play.posEntries =
        if 0 < T.children.length then {(3, T.children.length)} else 0 := by
      show ((List.filter (fun e => 0 < e.2) [(3, T.children.length)] :
          List (Ordinal.{0} × ℕ)) : Multiset (Ordinal.{0} × ℕ)) = _
      by_cases h0 : 0 < T.children.length <;> simp [h0]
    have h2 : (IterState.initial T fund hfund hT tab hdata).build.posEntries
        (IterState.initial T fund hfund hT tab hdata).region =
        if 0 < T.children.length then {(3, T.children.length)} else 0 := by
      show (Multiset.map (fun x => ((IterState.initial T fund hfund hT tab hdata).region.labelAt x,
              (IterState.initial T fund hfund hT tab hdata).build.quota x))
            (Multiset.filter (fun x => 0 <
              (IterState.initial T fund hfund hT tab hdata).build.quota x)
              (({[]} : Finset (List ℕ)).val))) = _
      rw [show (({[]} : Finset (List ℕ)).val) =
          ({([] : List ℕ)} : Multiset (List ℕ)) from rfl,
        Multiset.filter_singleton]
      by_cases h0 : 0 < T.children.length
      · have hq : 0 < (IterState.initial T fund hfund hT tab hdata).build.quota [] := by
          rw [hq0]; exact h0
        rw [if_pos hq, Multiset.map_singleton, hlab, hq0, if_pos h0]
      · have hq : ¬ 0 < (IterState.initial T fund hfund hT tab hdata).build.quota [] := by
          rw [hq0]; exact h0
        rw [if_neg hq, if_neg h0]
        rfl
    rw [h1, h2]
  · have hlab0 : (IterState.initial T fund hfund hT tab hdata).region.lab =
      fun _ => none := rfl
    exact Region.exact_empty hlab0 _
  · intro x hx
    have hx' : x ∈ ({[]} : Finset (List ℕ)) := hx
    simp only [Finset.mem_singleton] at hx'
    subst hx'
    refine ⟨T, WTree.atPath_nil T, ?_⟩
    have hns : (IterState.initial T fund hfund hT tab hdata).build.nextSlot [] = 0 := by
      show Nat.find (exists_missing_slot
        (IterState.initial T fund hfund hT tab hdata).build []) = 0
      rw [Nat.find_eq_iff]
      constructor
      · show [0] ∉ ({[]} : Finset (List ℕ))
        decide
      · intro m hm
        omega
    rw [hns]
    show T.children.length =
      (if ([] : List ℕ) = [] then T.children.length else 0) + 0
    simp
  · intro x hx y hy
    have hx' : x ∈ ({[]} : Finset (List ℕ)) := hx
    simp only [Finset.mem_singleton] at hx'
    subst hx'
    show y ∈ ({[]} : Finset (List ℕ))
    obtain ⟨t, ht⟩ := hy
    simp at ht
    exact Finset.mem_singleton.mpr ht.1
  · intro x k hxk j hj
    have hxk' : x ++ [k] ∈ ({[]} : Finset (List ℕ)) := hxk
    simp only [Finset.mem_singleton] at hxk'
    simp at hxk'
  · exact hdata

/- The leaf repair, recorded: the previous form of `DataAvailable`
(demanding focus data at *every* position) was jointly unsatisfiable
for a genuine `W_3` tree — every such tree has a leaf position
(`exists_leaf_atPath`) while a focus datum's label lies in `1 … 3`.
The impossibility theorem (`IterState.not_inv`, now deleted; see git
history) is superseded by the repair: `DataAvailable` is weakened to
non-leaf positions, `IterState.Step` carries the non-leaf side
condition, and leaf positions are built by `IterState.LeafStep`. The
step oracle's remaining obstruction after this repair is the room
condition alone (see `PROGRESS.md`).

Design decision (D), 2026-12-06: a focus step now chooses its `X`-sets
and records them in the region at the new position (`IterState.step`
takes `Xi`/`Xj`; `IterState.Step` carries them existentially). The
earlier form demanded the label be recovered from the region's
pre-existing `X`-data, which the realising sets of
`exists_succStep_realizing` cannot supply — they are chosen, not
found (paper §4: Builder chooses `Δ_x`). The oracle discharge
(`exists_anyStep_of_unfinished`, `Erdos592/Realize.lean`) is
conditional on the room hypothesis alone. -/

end IterStep

section PlaysEmpty

/-- The pair plays are never extended by the current iteration: a
focus step and a leaf step both carry the strong play's `plays`
unchanged, so along any chain the plays stay exactly what they were
at the start. This pins down the current status of the (R-σ) gap
(see `Erdos592/Assembly.lean`): the `Follows σ` and `IsHBig`
conjuncts of `CompleteStateReading` are vacuous on the states the
iteration actually produces, and the reading's content is the tree
extraction — the plays must be maintained before the reading can be
σ-tied (projection maintenance, `Erdos592/WGame.lean`). -/
theorem IterState.plays_empty_of_chain {G G' : IterState}
    (h : Relation.ReflTransGen IterState.AnyStep G G')
    (hplay : ∀ k, G.play.play.plays k = [])
    (hstrong : ∀ k, G.strong.play.plays k = []) :
    (∀ k, G'.play.play.plays k = []) ∧ (∀ k, G'.strong.play.plays k = []) := by
  induction h with
  | refl => exact ⟨hplay, hstrong⟩
  | tail hchain hstep ih =>
    obtain ⟨ihplay, ihstrong⟩ := ih
    rcases hstep with hstep | hstep
    · obtain ⟨p, F, Tp, nq, Xi, Xj, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hstep
      exact ⟨fun k => ihstrong k, fun k => ihstrong k⟩
    · obtain ⟨p, n, nq, -, -, -, -, -, rfl⟩ := hstep
      exact ⟨fun k => ihstrong k, fun k => ihstrong k⟩

/-- The initial state's plays are empty, on both the play and the
strong side. -/
theorem IterState.initial_plays_empty (T : WTree.{0})
    (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund) (hT : MemW fund 3 T) (tab : DataTable)
    (hdata : ∀ q n, T.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label) :
    (∀ k, (IterState.initial T fund hfund hT tab hdata).play.play.plays k = []) ∧
    (∀ k, (IterState.initial T fund hfund hT tab hdata).strong.play.plays k = []) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Any state reachable from the initial state has empty pair plays. -/
theorem IterState.plays_empty_of_initial_chain (T : WTree.{0})
    (fund : Ordinal.{0} → ℕ → Ordinal.{0})
    (hfund : IsFundSeq fund) (hT : MemW fund 3 T) (tab : DataTable)
    (hdata : ∀ q n, T.atPath q = some n → n.label ≠ 0 →
      ∃ F : FocusData, tab q = some F ∧ F.Legal ∧ F.pos.1 = n ∧
        (F.label : Ordinal) = n.label)
    {G' : IterState}
    (h : Relation.ReflTransGen IterState.AnyStep
      (IterState.initial T fund hfund hT tab hdata) G') :
    (∀ k, G'.play.play.plays k = []) ∧ (∀ k, G'.strong.play.plays k = []) :=
  IterState.plays_empty_of_chain h
    (IterState.initial_plays_empty T fund hfund hT tab hdata).1
    (IterState.initial_plays_empty T fund hfund hT tab hdata).2

end PlaysEmpty

section ThreeTree

/-- Append one round to each of two distinct pair plays at once, raising
the bound to cover both new rounds' values. The two-round form of
`IterState.syncRound`: a focus step's two rounds are fresh above the
old bound together, so they must be appended in one shot (see
`PartialPlay.appendTwoRounds`). -/
def IterState.syncTwoRounds (G : IterState) (k₁ k₂ : Fin 3) (hk : k₁ ≠ k₂)
    (r₁ r₂ : GameRound) {B : ℕ} (hB : G.strong.play.Bounded B)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x)
    (hne₁ : r₁.Δ.Nonempty) (hne₂ : r₂.Δ.Nonempty) : IterState where
  play := ⟨G.strong.play.appendTwoRounds hB k₁ k₂ hk r₁ r₂ hfresh₁ hfresh₂,
    G.play.entries⟩
  strong := ⟨G.strong.play.appendTwoRounds hB k₁ k₂ hk r₁ r₂ hfresh₁ hfresh₂,
    max B (max (r₁.Δ.max' hne₁) (r₂.Δ.max' hne₂)), G.strong.prescriptions⟩
  build := G.build
  region := G.region
  tab := G.tab
  fund := G.fund
  hfund := G.hfund
  htree := G.htree

/-- Synchronising two rounds preserves every invariant, provided the old
bound is covered by the new one. -/
theorem IterState.syncTwoRounds_inv {G : IterState} {k₁ k₂ : Fin 3}
    (hk : k₁ ≠ k₂) {r₁ r₂ : GameRound} {B : ℕ}
    (hB : G.strong.play.Bounded B)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x)
    (hne₁ : r₁.Δ.Nonempty) (hne₂ : r₂.Δ.Nonempty) (hG : G.Inv)
    (hBle : G.strong.bound ≤ max B (max (r₁.Δ.max' hne₁) (r₂.Δ.max' hne₂))) :
    (G.syncTwoRounds k₁ k₂ hk r₁ r₂ hB hfresh₁ hfresh₂ hne₁ hne₂).Inv := by
  obtain ⟨hWF, -, hSI, hPos, hExact, hLink, hPre, hChild, hData⟩ := hG
  obtain ⟨hE, hQ⟩ := hSI
  refine ⟨hWF, rfl, ⟨?_, ?_⟩, hPos, hExact, hLink, hPre, hChild, hData⟩
  · intro n L hmem
    obtain ⟨hI, hJ⟩ := hE n L hmem
    constructor
    · intro x hx
      exact le_trans (hI x hx) hBle
    · intro x hx
      exact le_trans (hJ x hx) hBle
  · intro π hπ
    exact hQ π hπ

/-- Synchronising two rounds keeps the plays bounded by the new bound. -/
theorem IterState.syncTwoRounds_playBounded {G : IterState} {k₁ k₂ : Fin 3}
    (hk : k₁ ≠ k₂) {r₁ r₂ : GameRound} {B : ℕ}
    (hB : G.strong.play.Bounded B)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x)
    (hne₁ : r₁.Δ.Nonempty) (hne₂ : r₂.Δ.Nonempty) :
    (G.syncTwoRounds k₁ k₂ hk r₁ r₂ hB hfresh₁ hfresh₂ hne₁ hne₂).strong.PlayBounded :=
  PartialPlay.appendTwoRounds_bounded _ hB k₁ k₂ hk r₁ r₂ hfresh₁ hfresh₂ hne₁ hne₂

/-- Synchronising two rounds keeps the fundamental sequence. -/
theorem IterState.syncTwoRounds_fund {G : IterState} {k₁ k₂ : Fin 3}
    (hk : k₁ ≠ k₂) {r₁ r₂ : GameRound} {B : ℕ}
    (hB : G.strong.play.Bounded B)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x)
    (hne₁ : r₁.Δ.Nonempty) (hne₂ : r₂.Δ.Nonempty) :
    (G.syncTwoRounds k₁ k₂ hk r₁ r₂ hB hfresh₁ hfresh₂ hne₁ hne₂).fund =
      G.fund := rfl

/-- Synchronising two rounds keeps the ambient tree. -/
theorem IterState.syncTwoRounds_region_tree {G : IterState} {k₁ k₂ : Fin 3}
    (hk : k₁ ≠ k₂) {r₁ r₂ : GameRound} {B : ℕ}
    (hB : G.strong.play.Bounded B)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x)
    (hne₁ : r₁.Δ.Nonempty) (hne₂ : r₂.Δ.Nonempty) :
    (G.syncTwoRounds k₁ k₂ hk r₁ r₂ hB hfresh₁ hfresh₂ hne₁ hne₂).region.tree =
      G.region.tree := rfl

/-- The pair plays after a two-round synchronisation are the appended
plays. -/
theorem IterState.syncTwoRounds_plays {G : IterState} {k₁ k₂ : Fin 3}
    (hk : k₁ ≠ k₂) {r₁ r₂ : GameRound} {B : ℕ}
    (hB : G.strong.play.Bounded B)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x)
    (hne₁ : r₁.Δ.Nonempty) (hne₂ : r₂.Δ.Nonempty) (k : Fin 3) :
    (G.syncTwoRounds k₁ k₂ hk r₁ r₂ hB hfresh₁ hfresh₂ hne₁ hne₂).strong.play.plays k =
      (G.strong.play.appendTwoRounds hB k₁ k₂ hk r₁ r₂ hfresh₁ hfresh₂).plays k :=
  rfl

/-- The bound after a two-round synchronisation. -/
theorem IterState.syncTwoRounds_bound {G : IterState} {k₁ k₂ : Fin 3}
    (hk : k₁ ≠ k₂) {r₁ r₂ : GameRound} {B : ℕ}
    (hB : G.strong.play.Bounded B)
    (hfresh₁ : ∀ x ∈ r₁.Δ, B < x) (hfresh₂ : ∀ x ∈ r₂.Δ, B < x)
    (hne₁ : r₁.Δ.Nonempty) (hne₂ : r₂.Δ.Nonempty) :
    (G.syncTwoRounds k₁ k₂ hk r₁ r₂ hB hfresh₁ hfresh₂ hne₁ hne₂).strong.bound =
      max B (max (r₁.Δ.max' hne₁) (r₂.Δ.max' hne₂)) := rfl

/-- The first round of a focus step has the step label's common maximum
as its largest value. -/
theorem FocusStep.roundI_max' {B : ℕ} (S : FocusStep) (h : S.IsLegal B)
    (hne : (S.roundI h).Δ.Nonempty) : (S.roundI h).Δ.max' hne = S.label.commonMax :=
  rfl

/-- The second round of a focus step has the step label's common maximum
as its largest value. -/
theorem FocusStep.roundJ_max' {B : ℕ} (S : FocusStep) (h : S.IsLegal B)
    (hne : (S.roundJ h).Δ.Nonempty) : (S.roundJ h).Δ.max' hne = S.label.commonMax :=
  S.label.hmax.symm

/-- The leaf round's largest value is the terminal value. -/
theorem leafRound_max' (n : ℕ) (hne : (leafRound n).Δ.Nonempty) :
    (leafRound n).Δ.max' hne = n :=
  Finset.max'_singleton n

/-- A focus step keeps the fundamental sequence. -/
theorem IterState.step_fund (G : IterState) (p : List ℕ) (F : FocusData)
    (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ) :
    (G.step p F Tp nq Xi Xj).fund = G.fund := rfl

/-- A leaf step keeps the fundamental sequence. -/
theorem IterState.leafStep_fund (G : IterState) (p : List ℕ) (n : ℕ)
    (nq : WTree.{0}) :
    (G.leafStep p n nq).fund = G.fund := rfl

/-- A focus step keeps the ambient tree. -/
theorem IterState.step_region_tree (G : IterState) (p : List ℕ) (F : FocusData)
    (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ) :
    (G.step p F Tp nq Xi Xj).region.tree = G.region.tree := rfl

/-- A leaf step keeps the ambient tree. -/
theorem IterState.leafStep_region_tree (G : IterState) (p : List ℕ) (n : ℕ)
    (nq : WTree.{0}) :
    (G.leafStep p n nq).region.tree = G.region.tree := rfl

/-- A focus step raises the bound to the maximum of the old bound and
the step's common maximum. -/
theorem IterState.step_bound (G : IterState) (p : List ℕ) (F : FocusData)
    (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ) :
    (G.step p F Tp nq Xi Xj).strong.bound =
      max G.strong.bound Tp.label.commonMax := rfl

/-- A focus step leaves the pair plays untouched (the projection
maintenance, not the step itself, extends them). -/
theorem IterState.step_plays (G : IterState) (p : List ℕ) (F : FocusData)
    (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ) :
    (G.step p F Tp nq Xi Xj).strong.play.plays = G.strong.play.plays := rfl

/-- A focus step leaves the pair plays bounded by the same bound (the
plays are untouched, so the bound on them is unchanged). -/
theorem IterState.step_playBounded {G : IterState} {B : ℕ}
    (hB : G.strong.play.Bounded B) (p : List ℕ) (F : FocusData)
    (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ) :
    (G.step p F Tp nq Xi Xj).strong.play.Bounded B := hB

/-- A leaf step leaves the pair plays bounded by the same bound. -/
theorem IterState.leafStep_playBounded {G : IterState} {B : ℕ}
    (hB : G.strong.play.Bounded B) (p : List ℕ) (n : ℕ) (nq : WTree.{0}) :
    (G.leafStep p n nq).strong.play.Bounded B := hB

/-- A leaf step raises the bound to the maximum of the old bound and
the leaf label's common maximum. -/
theorem IterState.leafStep_bound (G : IterState) (p : List ℕ) (n : ℕ)
    (nq : WTree.{0}) :
    (G.leafStep p n nq).strong.bound =
      max G.strong.bound (SimLabel.leafLabel n).commonMax := rfl

/-- A leaf step leaves the pair plays untouched. -/
theorem IterState.leafStep_plays (G : IterState) (p : List ℕ) (n : ℕ)
    (nq : WTree.{0}) :
    (G.leafStep p n nq).strong.play.plays = G.strong.play.plays := rfl

/-- The three-tree simultaneous state of the paper (§4–§6): three
iteration states — one per tree `T₁, T₂, T₃` — sharing the fundamental
sequence, the three pair plays and the global bound. Each tree keeps
its own ledger, strong-play nodes, prescriptions, build state, region
and table; the pair plays and the bound are the shared channels
through which the trees interact (a step in one tree appends rounds to
the two pair plays it belongs to, and raises the bound for all three).
The coherence fields are what make the three `IterState`s one
simultaneous play rather than three independent iterations. -/
structure ThreeIterState where
  trees : Fin 3 → IterState
  hfund : ∀ i j, (trees i).fund = (trees j).fund
  hplays : ∀ i j k, (trees i).strong.play.plays k = (trees j).strong.play.plays k
  hbound : ∀ i j, (trees i).strong.bound = (trees j).strong.bound

/-- The shared pair plays, read off tree `0` (all three trees agree by
`hplays`). -/
abbrev ThreeIterState.plays (G : ThreeIterState) (k : Fin 3) : GamePlay :=
  (G.trees 0).strong.play.plays k

/-- The shared bound, read off tree `0`. -/
abbrev ThreeIterState.bound (G : ThreeIterState) : ℕ := (G.trees 0).strong.bound

theorem ThreeIterState.plays_eq (G : ThreeIterState) (i k : Fin 3) :
    (G.trees i).strong.play.plays k = G.plays k := G.hplays i 0 k

theorem ThreeIterState.bound_eq (G : ThreeIterState) (i : Fin 3) :
    (G.trees i).strong.bound = G.bound := G.hbound i 0

/-- The invariants of a three-tree state: every tree satisfies the
single-tree invariants, and every tree's pair plays are bounded by its
bound (the extra invariant the projection maintenance needs). -/
abbrev ThreeIterState.ThreeInv (G : ThreeIterState) : Prop :=
  (∀ i, (G.trees i).Inv) ∧ (∀ i, (G.trees i).strong.PlayBounded)

/-- Every pair play of a three-tree state is `H`-big — directly the
`hHBig` field of the shared partial play (S2, `H`-big half). -/
theorem ThreeIterState.plays_hbig (G : ThreeIterState) (k : Fin 3) :
    (G.plays k).IsHBig := (G.trees 0).strong.play.hHBig k

/-- Case analysis on `Fin 3` (the `fin_cases` tactic is not imported in
this file, so the three cases are spelled out). -/
theorem fin_three_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h | h | h
  · exact Or.inl (Fin.eq_of_val_eq h)
  · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
  · exact Or.inr (Or.inr (Fin.eq_of_val_eq h))

/-- The initial three-tree state: three initial single-tree states over
the same fundamental sequence, each with its own ambient tree and
table. The plays are all empty and the bounds all `0`, so the
coherence fields hold by `rfl`. -/
noncomputable def ThreeIterState.initial (T₁ T₂ T₃ : WTree.{0})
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
        (F.label : Ordinal) = n.label) : ThreeIterState where
  trees := fun i => if i = 0 then IterState.initial T₁ fund hfund hT₁ tab₁ hdata₁
    else if i = 1 then IterState.initial T₂ fund hfund hT₂ tab₂ hdata₂
    else IterState.initial T₃ fund hfund hT₃ tab₃ hdata₃
  hfund := by
    intro i j
    rcases fin_three_eq i with rfl | rfl | rfl <;>
      rcases fin_three_eq j with rfl | rfl | rfl <;> rfl
  hplays := by
    intro i j k
    rcases fin_three_eq i with rfl | rfl | rfl <;>
      rcases fin_three_eq j with rfl | rfl | rfl <;> rfl
  hbound := by
    intro i j
    rcases fin_three_eq i with rfl | rfl | rfl <;>
      rcases fin_three_eq j with rfl | rfl | rfl <;> rfl

/-- The initial three-tree state satisfies the three-tree invariants. -/
theorem ThreeIterState.initial_threeInv (T₁ T₂ T₃ : WTree.{0})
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
        (F.label : Ordinal) = n.label) :
    (ThreeIterState.initial T₁ T₂ T₃ fund hfund hT₁ hT₂ hT₃ tab₁ tab₂ tab₃
      hdata₁ hdata₂ hdata₃).ThreeInv := by
  refine ⟨?_, ?_⟩
  · intro i
    rcases fin_three_eq i with rfl | rfl | rfl
    · exact IterState.initial_inv T₁ fund hfund hT₁ tab₁ hdata₁
    · exact IterState.initial_inv T₂ fund hfund hT₂ tab₂ hdata₂
    · exact IterState.initial_inv T₃ fund hfund hT₃ tab₃ hdata₃
  · intro i
    rcases fin_three_eq i with rfl | rfl | rfl
    · exact PartialPlay.bounded_empty 0
    · exact PartialPlay.bounded_empty 0
    · exact PartialPlay.bounded_empty 0

/-- Every tree of the initial three-tree state carries the shared
fundamental sequence. -/
theorem ThreeIterState.initial_trees_fund (T₁ T₂ T₃ : WTree.{0})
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
        (F.label : Ordinal) = n.label) (i : Fin 3) :
    ((ThreeIterState.initial T₁ T₂ T₃ fund hfund hT₁ hT₂ hT₃ tab₁ tab₂ tab₃
      hdata₁ hdata₂ hdata₃).trees i).fund = fund := by
  rcases fin_three_eq i with rfl | rfl | rfl <;> rfl

/-- The ambient tree of tree `i` of the initial three-tree state is
the `i`-th input tree. -/
theorem ThreeIterState.initial_trees_region_tree (T₁ T₂ T₃ : WTree.{0})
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
        (F.label : Ordinal) = n.label) (i : Fin 3) :
    ((ThreeIterState.initial T₁ T₂ T₃ fund hfund hT₁ hT₂ hT₃ tab₁ tab₂ tab₃
      hdata₁ hdata₂ hdata₃).trees i).region.tree =
      (if i = 0 then T₁ else if i = 1 then T₂ else T₃) := by
  rcases fin_three_eq i with rfl | rfl | rfl <;> rfl

/-- The trees of a focus step in tree `t`: tree `t` takes its ordinary
single-tree focus step and then synchronises the step's two rounds
into the shared pair plays; every other tree only synchronises the two
rounds. The rounds are fresh above the pre-step shared bound, so both
synchronisations use that bound — the stepping tree's post-step bound
is already the new maximum, and the other trees' bounds rise to it. -/
noncomputable def ThreeIterState.stepFocusTrees (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ)
    (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) : Fin 3 → IterState := by
  have hk : treeGamePair t 0 ≠ treeGamePair t 1 := treeGamePair_ne t
  have hne₁ : (Tp.roundI hT).Δ.Nonempty := Finset.card_pos.mp (Tp.roundI hT).card_pos
  have hne₂ : (Tp.roundJ hT).Δ.Nonempty := Finset.card_pos.mp (Tp.roundJ hT).card_pos
  have hfresh₁ : ∀ x ∈ (Tp.roundI hT).Δ, G.bound < x := Tp.roundI_fresh hT
  have hfresh₂ : ∀ x ∈ (Tp.roundJ hT).Δ, G.bound < x := Tp.roundJ_fresh hT
  have hB : ∀ i, (G.trees i).strong.play.Bounded G.bound := by
    intro i
    have hi : (G.trees i).strong.play.Bounded (G.trees i).strong.bound := hG.2 i
    rwa [G.hbound i 0] at hi
  have hBstep : ((G.trees t).step p F Tp nq Xi Xj).strong.play.Bounded G.bound :=
    IterState.step_playBounded (hB t) p F Tp nq Xi Xj
  exact fun i =>
    if i = t then
      ((G.trees t).step p F Tp nq Xi Xj).syncTwoRounds (treeGamePair t 0)
        (treeGamePair t 1) hk (Tp.roundI hT) (Tp.roundJ hT) hBstep hfresh₁ hfresh₂
        hne₁ hne₂
    else
      (G.trees i).syncTwoRounds (treeGamePair t 0) (treeGamePair t 1) hk
        (Tp.roundI hT) (Tp.roundJ hT) (hB i) hfresh₁ hfresh₂ hne₁ hne₂

/-- The fundamental sequence is preserved by a focus step's trees. -/
theorem ThreeIterState.stepFocusTrees_fund (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ)
    (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) (i : Fin 3) :
    (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).fund = (G.trees i).fund := by
  by_cases hi : i = t
  · subst i
    simp only [ThreeIterState.stepFocusTrees, if_true]
    rw [IterState.syncTwoRounds_fund, IterState.step_fund]
  · simp only [ThreeIterState.stepFocusTrees, hi, if_false]
    rw [IterState.syncTwoRounds_fund]

/-- The ambient tree is preserved by a focus step's trees. -/
theorem ThreeIterState.stepFocusTrees_region_tree (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ)
    (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) (i : Fin 3) :
    (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).region.tree = (G.trees i).region.tree := by
  by_cases hi : i = t
  · subst i
    simp only [ThreeIterState.stepFocusTrees, if_true]
    rw [IterState.syncTwoRounds_region_tree, IterState.step_region_tree]
  · simp only [ThreeIterState.stepFocusTrees, hi, if_false]
    rw [IterState.syncTwoRounds_region_tree]

/-- The pair plays after a focus step: the two pair plays of the
stepping tree gain the step's two rounds; the third play is untouched. -/
theorem ThreeIterState.stepFocusTrees_plays (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ)
    (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) (i k : Fin 3) :
    (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).strong.play.plays k =
      if k = treeGamePair t 0 then G.plays k ++ [Tp.roundI hT]
      else if k = treeGamePair t 1 then G.plays k ++ [Tp.roundJ hT]
      else G.plays k := by
  by_cases hi : i = t
  · subst i
    simp only [ThreeIterState.stepFocusTrees, if_true]
    by_cases hk1 : k = treeGamePair t 0
    · subst hk1
      rw [if_pos rfl, IterState.syncTwoRounds_plays,
        PartialPlay.appendTwoRounds_plays_self₁, IterState.step_plays, G.plays_eq]
    · by_cases hk2 : k = treeGamePair t 1
      · subst hk2
        rw [if_neg hk1, if_pos rfl, IterState.syncTwoRounds_plays,
          PartialPlay.appendTwoRounds_plays_self₂, IterState.step_plays, G.plays_eq]
      · rw [if_neg hk1, if_neg hk2, IterState.syncTwoRounds_plays,
          PartialPlay.appendTwoRounds_plays_of_ne _ _ _ _ _ _ _ _ _ hk1 hk2,
          IterState.step_plays, G.plays_eq]
  · simp only [ThreeIterState.stepFocusTrees, hi, if_false]
    by_cases hk1 : k = treeGamePair t 0
    · subst hk1
      rw [if_pos rfl, IterState.syncTwoRounds_plays,
        PartialPlay.appendTwoRounds_plays_self₁, G.plays_eq]
    · by_cases hk2 : k = treeGamePair t 1
      · subst hk2
        rw [if_neg hk1, if_pos rfl, IterState.syncTwoRounds_plays,
          PartialPlay.appendTwoRounds_plays_self₂, G.plays_eq]
      · rw [if_neg hk1, if_neg hk2, IterState.syncTwoRounds_plays,
          PartialPlay.appendTwoRounds_plays_of_ne _ _ _ _ _ _ _ _ _ hk1 hk2, G.plays_eq]

/-- The bound after a focus step is the maximum of the old shared bound
and the step label's common maximum. -/
theorem ThreeIterState.stepFocusTrees_bound (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ)
    (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) (i : Fin 3) :
    (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).strong.bound =
      max G.bound Tp.label.commonMax := by
  by_cases hi : i = t
  · subst i
    simp only [ThreeIterState.stepFocusTrees, if_true]
    rw [IterState.syncTwoRounds_bound, FocusStep.roundI_max',
      FocusStep.roundJ_max', max_self]
  · simp only [ThreeIterState.stepFocusTrees, hi, if_false]
    rw [IterState.syncTwoRounds_bound, FocusStep.roundI_max', FocusStep.roundJ_max',
      max_self]

/-- One focus step of the three-tree simultaneous iteration, in tree
`t`: the ordinary single-tree focus step plus the synchronisation of
its two rounds into the shared pair plays. -/
noncomputable def ThreeIterState.stepFocus (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ)
    (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) : ThreeIterState where
  trees := G.stepFocusTrees t p F Tp nq Xi Xj hG hT
  hfund := fun i j => by
    show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).fund =
      (G.stepFocusTrees t p F Tp nq Xi Xj hG hT j).fund
    rw [ThreeIterState.stepFocusTrees_fund, ThreeIterState.stepFocusTrees_fund]
    exact G.hfund i j
  hplays := fun i j k => by
    show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).strong.play.plays k =
      (G.stepFocusTrees t p F Tp nq Xi Xj hG hT j).strong.play.plays k
    rw [ThreeIterState.stepFocusTrees_plays, ThreeIterState.stepFocusTrees_plays]
  hbound := fun i j => by
    show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).strong.bound =
      (G.stepFocusTrees t p F Tp nq Xi Xj hG hT j).strong.bound
    rw [ThreeIterState.stepFocusTrees_bound, ThreeIterState.stepFocusTrees_bound]

/-- The pair plays after a focus step of the three-tree state. -/
theorem ThreeIterState.stepFocus_plays (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ)
    (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) (k : Fin 3) :
    (G.stepFocus t p F Tp nq Xi Xj hG hT).plays k =
      if k = treeGamePair t 0 then G.plays k ++ [Tp.roundI hT]
      else if k = treeGamePair t 1 then G.plays k ++ [Tp.roundJ hT]
      else G.plays k := by
  show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT 0).strong.play.plays k = _
  exact ThreeIterState.stepFocusTrees_plays G t p F Tp nq Xi Xj hG hT 0 k

/-- The bound after a focus step of the three-tree state. -/
theorem ThreeIterState.stepFocus_bound (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ)
    (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) :
    (G.stepFocus t p F Tp nq Xi Xj hG hT).bound = max G.bound Tp.label.commonMax := by
  show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT 0).strong.bound = _
  exact ThreeIterState.stepFocusTrees_bound G t p F Tp nq Xi Xj hG hT 0

/-- A focus step of the three-tree state keeps the ambient tree of
every tree. -/
theorem ThreeIterState.stepFocus_region_tree (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ)
    (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) (i : Fin 3) :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).region.tree =
      (G.trees i).region.tree := by
  show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).region.tree = (G.trees i).region.tree
  exact ThreeIterState.stepFocusTrees_region_tree G t p F Tp nq Xi Xj hG hT i

/-- A focus step of the three-tree state keeps the fundamental sequence
of every tree. -/
theorem ThreeIterState.stepFocus_fund (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (F : FocusData) (Tp : FocusStep) (nq : WTree.{0}) (Xi Xj : Finset ℕ)
    (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound) (i : Fin 3) :
    ((G.stepFocus t p F Tp nq Xi Xj hG hT).trees i).fund = (G.trees i).fund := by
  show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).fund = (G.trees i).fund
  exact ThreeIterState.stepFocusTrees_fund G t p F Tp nq Xi Xj hG hT i

/-- A focus step of the three-tree iteration preserves the three-tree
invariants (the single-tree step preserves them by `step_of_step`,
and the synchronisation preserves them by `syncTwoRounds_inv` /
`syncTwoRounds_playBounded`). -/
theorem ThreeIterState.stepFocus_threeInv {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {F : FocusData} {Tp : FocusStep} {nq : WTree.{0}} {Xi Xj : Finset ℕ}
    {hG : G.ThreeInv} {hT : Tp.IsLegal G.bound}
    (hstep : IterState.Step (G.trees t) ((G.trees t).step p F Tp nq Xi Xj)) :
    (G.stepFocus t p F Tp nq Xi Xj hG hT).ThreeInv := by
  have hInvT : ((G.trees t).step p F Tp nq Xi Xj).Inv :=
    (IterState.step_of_step (hG.1 t) hstep).2
  refine ⟨?_, ?_⟩
  · intro i
    show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).Inv
    by_cases hi : i = t
    · subst i
      simp only [ThreeIterState.stepFocusTrees, if_true]
      refine IterState.syncTwoRounds_inv _ _ _ _ _ _ hInvT ?_
      rw [IterState.step_bound, G.hbound t 0, FocusStep.roundI_max',
        FocusStep.roundJ_max', max_self]
    · simp only [ThreeIterState.stepFocusTrees, hi, if_false]
      refine IterState.syncTwoRounds_inv _ _ _ _ _ _ (hG.1 i) ?_
      rw [FocusStep.roundI_max', FocusStep.roundJ_max', max_self, G.hbound i 0]
      exact Nat.le_max_left _ _
  · intro i
    show (G.stepFocusTrees t p F Tp nq Xi Xj hG hT i).strong.PlayBounded
    by_cases hi : i = t
    · subst i
      simp only [ThreeIterState.stepFocusTrees, if_true]
      exact IterState.syncTwoRounds_playBounded _ _ _ _ _ _
    · simp only [ThreeIterState.stepFocusTrees, hi, if_false]
      exact IterState.syncTwoRounds_playBounded _ _ _ _ _ _

/-- One focus step of the three-tree simultaneous iteration, as a
relation: tree `t` takes a legal single-tree focus step (its focus
data from the table, the step legal and exact at the shared bound),
and the result is the synchronised state. -/
def ThreeIterState.StepFocus (G G' : ThreeIterState) : Prop :=
  ∃ t p F Tp nq Xi Xj, ∃ (hG : G.ThreeInv) (hT : Tp.IsLegal G.bound),
    IterState.Step (G.trees t) ((G.trees t).step p F Tp nq Xi Xj) ∧
    G' = G.stepFocus t p F Tp nq Xi Xj hG hT

/-- A three-tree focus step preserves the three-tree invariants. -/
theorem ThreeIterState.stepFocus_of_stepFocus {G G' : ThreeIterState}
    (h : ThreeIterState.StepFocus G G') : G'.ThreeInv := by
  obtain ⟨t, p, F, Tp, nq, Xi, Xj, hG', hT, hstep, rfl⟩ := h
  exact ThreeIterState.stepFocus_threeInv hstep

/-- The trees of a leaf step in tree `t`: tree `t` takes its ordinary
single-tree leaf step and then synchronises the leaf round into the
shared pair plays; every other tree only synchronises the leaf round.
At a terminal node the two labels coincide (paper §4), so the same
leaf round is appended to both pair plays of the tree. The round is
fresh exactly when the terminal value exceeds the shared bound — that
is the step's explicit freshness hypothesis. -/
noncomputable def ThreeIterState.stepLeafTrees (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) : Fin 3 → IterState := by
  have hk : treeGamePair t 0 ≠ treeGamePair t 1 := treeGamePair_ne t
  have hne : (leafRound n).Δ.Nonempty := Finset.card_pos.mp (leafRound n).card_pos
  have hfreshR : ∀ x ∈ (leafRound n).Δ, G.bound < x := leafRound_fresh hfresh
  have hB : ∀ i, (G.trees i).strong.play.Bounded G.bound := by
    intro i
    have hi : (G.trees i).strong.play.Bounded (G.trees i).strong.bound := hG.2 i
    rwa [G.hbound i 0] at hi
  have hBstep : ((G.trees t).leafStep p n nq).strong.play.Bounded G.bound :=
    IterState.leafStep_playBounded (hB t) p n nq
  exact fun i =>
    if i = t then
      ((G.trees t).leafStep p n nq).syncTwoRounds (treeGamePair t 0)
        (treeGamePair t 1) hk (leafRound n) (leafRound n) hBstep hfreshR hfreshR
        hne hne
    else
      (G.trees i).syncTwoRounds (treeGamePair t 0) (treeGamePair t 1) hk
        (leafRound n) (leafRound n) (hB i) hfreshR hfreshR hne hne

/-- The fundamental sequence is preserved by a leaf step's trees. -/
theorem ThreeIterState.stepLeafTrees_fund (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) (i : Fin 3) :
    (G.stepLeafTrees t p n nq hG hfresh i).fund = (G.trees i).fund := by
  by_cases hi : i = t
  · subst i
    simp only [ThreeIterState.stepLeafTrees, if_true]
    rw [IterState.syncTwoRounds_fund, IterState.leafStep_fund]
  · simp only [ThreeIterState.stepLeafTrees, hi, if_false]
    rw [IterState.syncTwoRounds_fund]

/-- The ambient tree is preserved by a leaf step's trees. -/
theorem ThreeIterState.stepLeafTrees_region_tree (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) (i : Fin 3) :
    (G.stepLeafTrees t p n nq hG hfresh i).region.tree = (G.trees i).region.tree := by
  by_cases hi : i = t
  · subst i
    simp only [ThreeIterState.stepLeafTrees, if_true]
    rw [IterState.syncTwoRounds_region_tree, IterState.leafStep_region_tree]
  · simp only [ThreeIterState.stepLeafTrees, hi, if_false]
    rw [IterState.syncTwoRounds_region_tree]

/-- The pair plays after a leaf step: the two pair plays of the stepping
tree gain the leaf round; the third play is untouched. -/
theorem ThreeIterState.stepLeafTrees_plays (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) (i k : Fin 3) :
    (G.stepLeafTrees t p n nq hG hfresh i).strong.play.plays k =
      if k = treeGamePair t 0 then G.plays k ++ [leafRound n]
      else if k = treeGamePair t 1 then G.plays k ++ [leafRound n]
      else G.plays k := by
  by_cases hi : i = t
  · subst i
    simp only [ThreeIterState.stepLeafTrees, if_true]
    by_cases hk1 : k = treeGamePair t 0
    · subst hk1
      rw [if_pos rfl, IterState.syncTwoRounds_plays,
        PartialPlay.appendTwoRounds_plays_self₁, IterState.leafStep_plays, G.plays_eq]
    · by_cases hk2 : k = treeGamePair t 1
      · subst hk2
        rw [if_neg hk1, if_pos rfl, IterState.syncTwoRounds_plays,
          PartialPlay.appendTwoRounds_plays_self₂, IterState.leafStep_plays, G.plays_eq]
      · rw [if_neg hk1, if_neg hk2, IterState.syncTwoRounds_plays,
          PartialPlay.appendTwoRounds_plays_of_ne _ _ _ _ _ _ _ _ _ hk1 hk2,
          IterState.leafStep_plays, G.plays_eq]
  · simp only [ThreeIterState.stepLeafTrees, hi, if_false]
    by_cases hk1 : k = treeGamePair t 0
    · subst hk1
      rw [if_pos rfl, IterState.syncTwoRounds_plays,
        PartialPlay.appendTwoRounds_plays_self₁, G.plays_eq]
    · by_cases hk2 : k = treeGamePair t 1
      · subst hk2
        rw [if_neg hk1, if_pos rfl, IterState.syncTwoRounds_plays,
          PartialPlay.appendTwoRounds_plays_self₂, G.plays_eq]
      · rw [if_neg hk1, if_neg hk2, IterState.syncTwoRounds_plays,
          PartialPlay.appendTwoRounds_plays_of_ne _ _ _ _ _ _ _ _ _ hk1 hk2, G.plays_eq]

/-- The bound after a leaf step is the maximum of the old shared bound
and the terminal value. -/
theorem ThreeIterState.stepLeafTrees_bound (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) (i : Fin 3) :
    (G.stepLeafTrees t p n nq hG hfresh i).strong.bound = max G.bound n := by
  by_cases hi : i = t
  · subst i
    simp only [ThreeIterState.stepLeafTrees, if_true]
    rw [IterState.syncTwoRounds_bound, leafRound_max', max_self]
  · simp only [ThreeIterState.stepLeafTrees, hi, if_false]
    rw [IterState.syncTwoRounds_bound, leafRound_max', max_self]

/-- One leaf step of the three-tree simultaneous iteration, in tree `t`:
the ordinary single-tree leaf step plus the synchronisation of the
leaf round into the shared pair plays. -/
noncomputable def ThreeIterState.stepLeaf (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) : ThreeIterState where
  trees := G.stepLeafTrees t p n nq hG hfresh
  hfund := fun i j => by
    show (G.stepLeafTrees t p n nq hG hfresh i).fund =
      (G.stepLeafTrees t p n nq hG hfresh j).fund
    rw [ThreeIterState.stepLeafTrees_fund, ThreeIterState.stepLeafTrees_fund]
    exact G.hfund i j
  hplays := fun i j k => by
    show (G.stepLeafTrees t p n nq hG hfresh i).strong.play.plays k =
      (G.stepLeafTrees t p n nq hG hfresh j).strong.play.plays k
    rw [ThreeIterState.stepLeafTrees_plays, ThreeIterState.stepLeafTrees_plays]
  hbound := fun i j => by
    show (G.stepLeafTrees t p n nq hG hfresh i).strong.bound =
      (G.stepLeafTrees t p n nq hG hfresh j).strong.bound
    rw [ThreeIterState.stepLeafTrees_bound, ThreeIterState.stepLeafTrees_bound]

/-- The pair plays after a leaf step of the three-tree state. -/
theorem ThreeIterState.stepLeaf_plays (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) (k : Fin 3) :
    (G.stepLeaf t p n nq hG hfresh).plays k =
      if k = treeGamePair t 0 then G.plays k ++ [leafRound n]
      else if k = treeGamePair t 1 then G.plays k ++ [leafRound n]
      else G.plays k := by
  show (G.stepLeafTrees t p n nq hG hfresh 0).strong.play.plays k = _
  exact ThreeIterState.stepLeafTrees_plays G t p n nq hG hfresh 0 k

/-- The bound after a leaf step of the three-tree state. -/
theorem ThreeIterState.stepLeaf_bound (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) :
    (G.stepLeaf t p n nq hG hfresh).bound = max G.bound n := by
  show (G.stepLeafTrees t p n nq hG hfresh 0).strong.bound = _
  exact ThreeIterState.stepLeafTrees_bound G t p n nq hG hfresh 0

/-- A leaf step of the three-tree state keeps the ambient tree of
every tree. -/
theorem ThreeIterState.stepLeaf_region_tree (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) (i : Fin 3) :
    ((G.stepLeaf t p n nq hG hfresh).trees i).region.tree =
      (G.trees i).region.tree := by
  show (G.stepLeafTrees t p n nq hG hfresh i).region.tree = (G.trees i).region.tree
  exact ThreeIterState.stepLeafTrees_region_tree G t p n nq hG hfresh i

/-- A leaf step of the three-tree state keeps the fundamental sequence
of every tree. -/
theorem ThreeIterState.stepLeaf_fund (G : ThreeIterState) (t : Fin 3)
    (p : List ℕ) (n : ℕ) (nq : WTree.{0})
    (hG : G.ThreeInv) (hfresh : G.bound < n) (i : Fin 3) :
    ((G.stepLeaf t p n nq hG hfresh).trees i).fund = (G.trees i).fund := by
  show (G.stepLeafTrees t p n nq hG hfresh i).fund = (G.trees i).fund
  exact ThreeIterState.stepLeafTrees_fund G t p n nq hG hfresh i

/-- A leaf step of the three-tree iteration preserves the three-tree
invariants (the single-tree leaf step preserves them by
`leafStep_of_leafStep`, and the synchronisation preserves them by
`syncTwoRounds_inv` / `syncTwoRounds_playBounded`). -/
theorem ThreeIterState.stepLeaf_threeInv {G : ThreeIterState} {t : Fin 3}
    {p : List ℕ} {n : ℕ} {nq : WTree.{0}}
    {hG : G.ThreeInv} {hfresh : G.bound < n}
    (hstep : IterState.LeafStep (G.trees t) ((G.trees t).leafStep p n nq)) :
    (G.stepLeaf t p n nq hG hfresh).ThreeInv := by
  have hInvT : ((G.trees t).leafStep p n nq).Inv :=
    (IterState.leafStep_of_leafStep (hG.1 t) hstep).2
  refine ⟨?_, ?_⟩
  · intro i
    show (G.stepLeafTrees t p n nq hG hfresh i).Inv
    by_cases hi : i = t
    · subst i
      simp only [ThreeIterState.stepLeafTrees, if_true]
      refine IterState.syncTwoRounds_inv _ _ _ _ _ _ hInvT ?_
      rw [IterState.leafStep_bound, G.hbound t 0, SimLabel.leafLabel_commonMax,
        leafRound_max', max_self]
    · simp only [ThreeIterState.stepLeafTrees, hi, if_false]
      refine IterState.syncTwoRounds_inv _ _ _ _ _ _ (hG.1 i) ?_
      rw [leafRound_max', max_self, G.hbound i 0]
      exact Nat.le_max_left _ _
  · intro i
    show (G.stepLeafTrees t p n nq hG hfresh i).strong.PlayBounded
    by_cases hi : i = t
    · subst i
      simp only [ThreeIterState.stepLeafTrees, if_true]
      exact IterState.syncTwoRounds_playBounded _ _ _ _ _ _
    · simp only [ThreeIterState.stepLeafTrees, hi, if_false]
      exact IterState.syncTwoRounds_playBounded _ _ _ _ _ _

/-- One leaf step of the three-tree simultaneous iteration, as a
relation: tree `t` takes a legal single-tree leaf step, and the result
is the synchronised state. -/
def ThreeIterState.StepLeaf (G G' : ThreeIterState) : Prop :=
  ∃ t p n nq, ∃ (hG : G.ThreeInv) (hfresh : G.bound < n),
    IterState.LeafStep (G.trees t) ((G.trees t).leafStep p n nq) ∧
    G' = G.stepLeaf t p n nq hG hfresh

/-- A three-tree leaf step preserves the three-tree invariants. -/
theorem ThreeIterState.stepLeaf_of_stepLeaf {G G' : ThreeIterState}
    (h : ThreeIterState.StepLeaf G G') : G'.ThreeInv := by
  obtain ⟨t, p, n, nq, hG', hfresh, hstep, rfl⟩ := h
  exact ThreeIterState.stepLeaf_threeInv hstep

end ThreeTree

end Erdos592
