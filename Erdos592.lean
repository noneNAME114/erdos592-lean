import Erdos592.Statement
import Erdos592.Basic
import Erdos592.InfiniteRamsey
import Erdos592.Bridge
import Erdos592.WTree
import Erdos592.WOrder
import Erdos592.WOrderTotal
import Erdos592.WOrderType

/-!
# Erdos592 — Lean formalisation of Erdős Problem 592

Brick 0: the statement. See `Erdos592/Statement.lean`.
Brick 1: basic API. See `Erdos592/Basic.lean`, `Erdos592/InfiniteRamsey.lean`
and `Erdos592/Bridge.lean` (bridge to the formal-conjectures encodings).
Brick 2: Schipperus's `W_γ` trees. See `Erdos592/WTree.lean` and
`Erdos592/WOrder.lean` (the order on `W_γ`), `Erdos592/WOrderTotal.lean`
(the strict total order) and `Erdos592/WOrderType.lean` (well-foundedness
of the order and the order type `ot(W_γ)`, with `ot(W_0) = ω`).
-/
