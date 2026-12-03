# Erdos 592 Lean 形式化 · 进度日志

路线与分砖以 `erdos592_lean_survey.md` 为准。工期口径：γ=3 约 6–18 个月，
三和族一般化再加 6–12 个月；进度只报已编译＋已审计的事实。

## 当前状态（2026-12-03 深夜）

- **当前砖：砖 1（分拆关系基础 API）—— 进行中，部分完成。**
- `lake build` 全绿；`Audit.lean` 五条声明全部审计为
  `[propext, Classical.choice, Quot.sound]`，无 sorryAx。

## 已完成清单

### 砖 0（已完成，2026-12-03）
- `Erdos592/Statement.lean`：`PartitionRel` / `PartitionRelColoring` 两种表述、
  `partitionRel_iff_partitionRelColoring`（两式等价，已证）、
  `AdditivelyIndecomposable`、`IsSumOfThreeIndecomposables`、
  `Erdos592At`、`Erdos592GammaThree`、`Erdos592ThreeSummandFamily`（均为 `def : Prop`）。
- 砖 0 的陈述口径已锁定，非新证据证明有误不得改动。

### 砖 1（进行中）
已证（`Erdos592/Basic.lean`，全部已编译＋已审计）：
- `partitionRel_zero`：`PartitionRel 0`（空集为红团）。
- `partitionRel_one`：`PartitionRel 1`（单点集为红团）。
- `eq_univ_of_typeLT_eq_natCast`（计数引理）：`(n : Ordinal).ToType` 的子集若
  序型为 `n`，则必为全集。证明经 `typeLT` 的序同构＋ `ENat.card` 比较。
- `not_partitionRel_of_natCast_two_le`：对一切有限 `n ≥ 2`，
  `¬ PartitionRel (n : Ordinal)`。反例：恰一对蓝边、其余全红。
  （论文引 Specker 的无限情形 `ω ^ β`（有限 `β ≥ 3`）失败；此处是其初等有限对应物。）

## 下一步（砖 1 剩余）
1. **目标单调性（弱单调性）**：由 `PartitionRel α` 及 `β ≤ α`，对 `α` 上的任意染色，
   得序型 `β` 的红齐性集或蓝三角形。做法：取红团 `S`（序型 `α`），用 `enum` 沿
   `↥S` 截出 `β.ToType` 对应的初始段。注意 `enum` 的定义域在下一宇宙，
   索引需经 `typein` 从 `β.ToType` 过去。
2. **与 FCForMathlib 三种编码的对位桥**（`OrdinalRamsey` /
   `OrdinalMultiColorRamsey` / `cardinalPartitionRel`）：需先决定是否把 FC
   列为依赖（目前未列）；若引入，注意不要跑 `lake update`（Mathlib 钉死
   `0df444a3`，`.lake/packages/` 为指向 FC 克隆的符号链接）。
3. **正方向接口**：Chang 的 `β = ω` 正关系（`ω → (ω, 3)²`，无限 Ramsey）
   形式化——难度高于易案，排在单调性与对位桥之后。

## 阻塞点
- 无。砖 1 易案部分一次通过，无数学阻塞。
- 技术备注（供后人参考，不阻塞）：`type_eq` 要求两侧类型同宇宙，
  故 `Fin 0`/`Fin 1` 不能直接与 `↥{x} : Type u` 比较序型——0/1 情形改用
  `type_eq_zero_of_empty` / `type_eq_one_of_unique`；`Set.not_mem_empty`
  已改名 `Set.notMem_empty`；`SimpleGraph.compl_adj` 在此 Mathlib 版本含
  `x ≠ y` 合取；`Std.Symm`/`Std.Irrefl` 字段须用 `⟨fun …⟩` 包一层；
  `obtain rfl : … :=` 在 term-mode `by` 块内会丢外层变量，改用 `have` + `subst`。

## 红线遵守情况
- 提交代码零 sorry、零 native_decide、零自造公理（Audit.lean 逐条核对）。
- 未运行 `lake update`；未改砖 0 陈述口径。
