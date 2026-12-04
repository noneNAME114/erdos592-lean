# Erdos 592 Lean 形式化 · 进度日志

路线与分砖以 `erdos592_lean_survey.md` 为准。工期口径：γ=3 约 6–18 个月，
三和族一般化再加 6–12 个月；进度只报已编译＋已审计的事实。

## 当前状态（2026-12-04 下午）

- **当前砖：砖 2（`W_α` 树系、Seq 集、诱导分拆）—— 进行中，第一块已完成。**
- `lake build` 全绿；`Audit.lean` 二十八条声明全部审计为
  `[propext, Classical.choice, Quot.sound]`，无 sorryAx。
- **砖 2 第一块（2026-12-04 下午）**：`Erdos592/WTree.lean` 新建——
  有限标号树型 `WTree`（节点带序数标号＋可选终值＋有序后继列表）、
  `terminals`（深度优先终值表，即 Schipperus 的字典序）、`Seq`
  （终值有限集）、结构谓词 `IsWTree`（叶／后继／极限三构造子，
  极限情形取 ladder 参数 `fund γ k`）与 `MemW`（`IsWTree` ＋ 终值
  严格递增）、`WSet` / `WSetH`。已证：根标号引理、三情形反演
  （`isWTree_zero` / `isWTree_succ` / `isWTree_lim`，经
  `isWTree_cases`）、子孙子树引理 `memW_child`（即原文命题 (ii)：
  `T_x ∈ W_{α_x}`）、`W_0` 刻画、`Seq` 单点集、终值计数
  `Seq.card = terminals.length`。
- 技术点：`cases` 在 `IsWTree` 下标为 `0` 或 `γ + 1` 时无法消去
  （序数加法经商定义，下标等式解不出）——反演引理须经下标为变元
  的 `isWTree_cases` 迂回；`terminals` 经 `List.flatMap` 递归，
  其方程不能用 `rfl`，须用 `simp [terminals]`；`List.Sorted`
  在此版已无此名，用 `List.Pairwise (· < ·)`；极限序数谓词是
  `Order.IsSuccLimit`（`Ordinal.IsLimit` 不存在）；`<+` 记号不在
  作用域内，写 `List.Sublist`；`WTree` 的宇宙参数须与 `universe u`
  错名（用了 `.{v}`）。
- **砖 1 收尾（2026-12-04 中午）**：第三种编码的对位桥
  `partitionRel_iff_ordinalRamsey`（`OrdinalRamsey α α 3`）已证。
  关键引理是有限集的序型–基数互换：`typeLT_eq_of_card_eq` /
  `card_eq_of_typeLT_eq`（一般 `n`，经 `Ordinal.card_type`＋
  `Ordinal.card_eq_nat`）与 3 元特例 `typeLT_three_of_card_three` /
  `card_three_of_typeLT_three`（经 `Ordinal.card_eq_ofNat`）。
  技术点：`Cardinal.ord_cardinalMk` 要求 `IsRegularCardinalOrder`
  实例，`↥s` 上没有——此路不通，改用 `card_type` 路线。
- **CI 修复（2026-12-04，主线 Muse 处理）**：CI 运行 #2（提交 8633f39）失败——
  formal_conjectures 依赖写的是本机绝对路径，GitHub runner 上不存在，`lake exe
  cache get` 第一步即报错（证明本身无误，本地构建＋审计全绿）。已改为**相对路径**
  `../erdos128/formal-conjectures`（lakefile.toml 与 lake-manifest.json 同步改），
  CI 工作流新增一步按钉死提交 9097e2f 浅克隆 formal-conjectures 到同相对位置。
  ⚠️ 后续运行不得把该路径改回绝对路径。

## 已完成清单

### 砖 0（已完成，2026-12-03）
- `Erdos592/Statement.lean`：`PartitionRel` / `PartitionRelColoring` 两种表述、
  `partitionRel_iff_partitionRelColoring`（两式等价，已证）、
  `AdditivelyIndecomposable`、`IsSumOfThreeIndecomposables`、
  `Erdos592At`、`Erdos592GammaThree`、`Erdos592ThreeSummandFamily`（均为 `def : Prop`）。
- 砖 0 的陈述口径已锁定，非新证据证明有误不得改动。

### 砖 1（已完成）
已证（`Erdos592/Basic.lean`，全部已编译＋已审计）：
- `partitionRel_zero`：`PartitionRel 0`（空集为红团）。
- `partitionRel_one`：`PartitionRel 1`（单点集为红团）。
- `eq_univ_of_typeLT_eq_natCast`（计数引理）：`(n : Ordinal).ToType` 的子集若
  序型为 `n`，则必为全集。证明经 `typeLT` 的序同构＋ `ENat.card` 比较。
- `not_partitionRel_of_natCast_two_le`：对一切有限 `n ≥ 2`，
  `¬ PartitionRel (n : Ordinal)`。反例：恰一对蓝边、其余全红。
  （论文引 Specker 的无限情形 `ω ^ β`（有限 `β ≥ 3`）失败；此处是其初等有限对应物。）
- `partitionRel_weak_mono`（弱单调性，2026-12-04）：若 `PartitionRel α`
  且 `β ≤ α`，则 `α` 上的任一染色都有序型 `β` 的红齐性集或蓝三角形。
  做法：取红团 `S`（序型 `α`），以 `β.ToType` 经 `typein`＋`enum` 索引
  `S` 的初始段（`typeLT` 为 `β`），该段仍是红团。技术点：索引类型必须用
  `β.ToType`（`Type u`），不能用 `↥(Set.Iio β)`（`Type (u+1)`，序型是
  `lift β`，无法与 `↥T` 比较）；`enum` 是 `RelIso`，严格单调性经
  `enum_lt_enum`＋`typein_lt_typein` 证。

### 砖 1（续，正方向接口，2026-12-04 清晨）
已证（`Erdos592/InfiniteRamsey.lean`，全部已编译＋已审计）：
- `nat_ramsey`：`ℕ` 上的无限 Ramsey（对偶）：任一红蓝染色要么有无限红团，
  要么有蓝三角形。Mathlib 本体无无限 Ramsey 定理，从零证。做法是经典贪心
  论证：维护无限蓄水池 `S` 与当前点 `x`；`x` 在 `S` 中的红邻居或蓝邻居必
  有一侧无限——红侧无限则在红邻居中继续，蓝侧无限则蓝邻居集本身已是无限
  红团（其中任一蓝边都会与 `x` 构成蓝三角形）。形式化为状态机
  `ramseyState`（`inl B`＝已找到无限红团，`inr (x, S)`＝当前点＋蓄水池），
  经 `ramseyStep_inr_spec` 单步引理＋`ramseyState_spec` 不变量归纳。
- `partitionRel_omega`（Chang 的正方向，`β = ω`）：`PartitionRel ω`。
  经双射 `natToOmegaToType : ℕ → ω.ToType`（`Ordinal.enum` 枚举）把图拉回
  `ℕ`，用 `nat_ramsey`，再把无限红团映回（`typeLT_eq_omega0_of_infinite`：
  `ω.ToType` 的无限子集序型为 `ω`）。
- 辅助：`typeLT_eq_omega0_of_infinite`、`natToOmegaToType_injective` /
  `natToOmegaToType_surjective`、`isCompl_comap_of_injective`（沿单射拉回
  保持互补性）、`ramseyNbrs_cover`。

### 砖 1（续，FC 对位桥，2026-12-04 上午）
已证（`Erdos592/Bridge.lean`，全部已编译＋已审计）：
- `partitionRel_iff_ordinalCardinalRamsey`：`PartitionRel α ↔
  OrdinalCardinalRamsey α α 3`。蓝边三角形 ⟷ 蓝团基数 3：
  正向取 `{x, y, z}`（`Cardinal.mk_insert`＋`mk_singleton` 计基数，
  9 分情形证 `IsClique`）；反向由 `#s = 3` 经 `Set.encard_eq_three`
  抽出三点。FC 的 592 陈述本身用的就是这个形式。
- `partitionRel_iff_ordinalMultiColorRamsey_one`：`PartitionRel α ↔
  OrdinalMultiColorRamsey α α 3 1`，经 FC 自带的
  `ordinalMultiColorRamsey_one_iff_ordinalCardinalRamsey` 搭桥。
- 依赖决策已定：**FC 列为路径依赖**（`lakefile.toml` 的
  `[[require]] name = "formal_conjectures" path = ...` 指向本地克隆
  `~/workspace/lefttosolve/erdos128/formal-conjectures` @ 9097e2f，
  `lake-manifest.json` 手工补了 `type: "path"` 条目，`.lake/packages/`
  下为符号链接；**未运行 `lake update`**——manifest 条目格式是先在
  `/tmp` 的空白项目里用 `lake update` 探出、再手工抄入的）。
  两边 Mathlib 钉死同一提交 0df444a3，无版本冲突；只 import 了
  `FormalConjecturesForMathlib` 的两个定义文件，绝不碰 FC 的
  `592.lean`（其 `answer` 是 sorry 占位）。

### 砖 1（续，第三编码桥，2026-12-04 中午）—— 砖 1 收尾
已证（`Erdos592/Bridge.lean`，全部已编译＋已审计）：
- `typeLT_eq_of_card_eq` / `card_eq_of_typeLT_eq`：一般 `n` 的
  有限集序型–基数互换（`Ordinal.card_type`＋`Ordinal.card_eq_nat`）。
- `typeLT_three_of_card_three` / `card_three_of_typeLT_three`：
  3 元特例（`Ordinal.card_eq_ofNat` 处理字面量 `3`）。
- `partitionRel_iff_ordinalRamsey`：`PartitionRel α ↔
  OrdinalRamsey α α 3`。至此 FC 三种编码的对位桥齐全，**砖 1 完成**。
  下一步进入砖 2（`W_α` 树系）。
- 技术备注：`Mathlib.Data.Set.Card` 需显式 import，否则 `Set.encard` /
  `Set.encard_eq_three` / `Set.toENat_cardinalMk` 不可见；
  `(1 : Cardinal) + 1 + 1 = 3` 需 `norm_num`（`simp` 无进展），
  须 `import Mathlib.Tactic.NormNum`；`(3 : Cardinal).toENat = 3` 由
  `simp`（`Cardinal.toENat_ofNat`）闭合。

## 下一步（砖 2，续）
1. 砖 2 续（`W_α` 上的序与诱导分拆）：Schipperus 的 `W_γ` 序定义
   （按 `γ` 递归：极限看后继标号、后继看后继个数再字典序、`γ = 0`
   看终值）及其基本性质；`W_γ(H)` 的序型不变性（`H` 无限时
   `ot(W_γ(H)) = ot(W_γ)`）；`ot(W_{α+1}) = [ot(W_α)]^ω` 与
   `ot(W_γ) = ω ^ (ω ^ γ)`（先陈述、后证，或先证 `W_3` 的特例
   `ot(W_3) = ω ^ (ω ^ 3)`）。诱导分拆（凸分拆、`Δ_x(D)`）属砖 3
   的 Δ 标号演算，可在砖 2 续或砖 3 起步时接。
2. 砖 1 全部内容已收尾；三编码桥齐全后，`Erdos592GammaThree` 的
   证明最终也将同时结算 formal-conjectures 形式的 Erdős 592（`β = ω^3`）。

### 砖 2（进行中，第一块已完成，2026-12-04 下午）
已证（`Erdos592/WTree.lean`，全部已编译＋已审计）：
- `WTree` 树型与 `label` / `delta` / `children` / `terminals` /
  `Seq`；`IsWTree`（叶／后继／极限）与 `MemW`、`WSet`、`WSetH`。
- `isWTree_root_label`、`isWTree_cases` 与三情形反演
  `isWTree_zero` / `isWTree_succ` / `isWTree_lim`。
- `terminals_sublist_of_mem_children`、`memW_child`（`T_x ∈ W_{α_x}`）、
  `memW_zero` / `memW_zero_iff`、`seq_zero`、
  `seq_card_eq_terminals_length`、`memW_succ`、`mem_WSetH`。

## 阻塞点
- 无。砖 1 易案与弱单调性一次通过，无数学阻塞。
- **数学澄清（非阻塞，记下来防后人走弯路）：`PartitionRel` 本身不单调。**
  `PartitionRel β` 不能由 `PartitionRel α`（`β ≤ α`）推出：取 `α = ω`、
  `β = 2`，`PartitionRel 2` 已证为假，而 `PartitionRel ω` 由无限 Ramsey
  为真。已证的 `partitionRel_weak_mono` 是正确的弱版本——红集仍在 `α` 上，
  只是把序型从 `α` 降到 `β`；不要再尝试证完全单调性。
- 技术备注（供后人参考，不阻塞）：`type_eq` 要求两侧类型同宇宙，
  故 `Fin 0`/`Fin 1` 不能直接与 `↥{x} : Type u` 比较序型——0/1 情形改用
  `type_eq_zero_of_empty` / `type_eq_one_of_unique`；`Set.not_mem_empty`
  已改名 `Set.notMem_empty`；`SimpleGraph.compl_adj` 在此 Mathlib 版本含
  `x ≠ y` 合取；`Std.Symm`/`Std.Irrefl` 字段须用 `⟨fun …⟩` 包一层；
  `obtain rfl : … :=` 在 term-mode `by` 块内会丢外层变量，改用 `have` + `subst`。
- 技术备注（2026-12-04 清晨，InfiniteRamsey）：`IsCompl` 的字段是
  `disjoint : Disjoint x y` 与 `codisjoint : Codisjoint x y`（非
  `sup_eq_top`/`inf_eq_bot`，后者是定理）；`SimpleGraph.top_adj` /
  `bot_adj` / `inf_adj` 带显式参数，`.mpr`/`.mp` 前须先给参数
  （如 `(SimpleGraph.top_adj x y).mpr …`）；`if h : P then … else …`
  在定义里需要 `Decidable P`，本文件靠文件顶 `open Classical` 激活
  `Classical.propDecidable`（`open Classical in` 不能直接跟在 doc 注释后）；
  `rw … at hfg (n + 1)` 非法（`hfg (n+1)` 不是假设名），须先
  `have h2 := hfg (n + 1)` 再 `rw … at h2`；`ramseyStep_inr_spec` 的
  `{x}` `{S}` 须用命名隐式参数显式传入，否则 `x` 成元变量；
  `Set.Infinite.diff` 已弃用，改 `Set.Infinite.sdiff`；
  `Set.mem_diff`/`Set.mem_setOf_eq` 已弃用，改 `Set.mem_sdiff`/
  `Set.mem_ofPred_eq`；`push_neg` 已弃用，改 `push Not`。

## 红线遵守情况
- 提交代码零 sorry、零 native_decide、零自造公理（Audit.lean 逐条核对）。
- 未运行 `lake update`；未改砖 0 陈述口径。
