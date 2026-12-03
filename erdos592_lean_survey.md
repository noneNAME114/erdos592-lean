# Erdos 592 Lean 形式化 · 阶段 0 勘察报告

日期：2026-12-03。工程：`~/workspace/lefttosolve/erdos592-lean/`。
工具链：Lean v4.33.1（`~/.elan/bin`）；Mathlib 钉 rev `0df444a360eaa60ab8c11dca51a86af692955474`
（与 formal-conjectures @ 9097e2f、ns-mathlib-foundations 同钉）。

## 0. 工程状态（实测）

- 脚手架照 ns-mathlib-foundations 的已验证配方：`lakefile.toml` 钉 rev、`lake-manifest.json`
  由 FC 清单派生（根包名改 `«erdos592-lean»`）、`.lake/packages/` 九个包目录为指向 FC 克隆
  的**符号链接**，全量复用已建 Mathlib 缓存。**注意：不要在本工程跑 `lake update`**
  （会透过符号链接操作 FC 的包目录且需联网）。
- 空工程 `lake build` 成功（25 秒，Mathlib 零重编）；砖 0 文件加入后全量构建成功
  （首次约 63 秒，增量约 8 秒）。
- 公理审计（根目录 `Audit.lean`，不进库构建）：`lake env lean Audit.lean` 输出
  `'Erdos592.partitionRel_iff_partitionRelColoring' depends on axioms: [propext, Classical.choice, Quot.sound]`
  ——恰好三条标准公理，无 sorryAx。

## 1. 勘察结论（逐项判定）

### 1.1 序数算术 —— 已有（Mathlib 托底厚）
- `opow`：`Mathlib/SetTheory/Ordinal/Exponential.lean` 有 `instPow : Pow Ordinal Ordinal`
  与完整 API；`ω ^ β` 记号可直接用。同目录另有 `CantorNormalForm.lean`、`Veblen.lean`、
  `FundamentalSequence.lean`、`FixedPoint.lean`。
- 典范类型：`Ordinal.ToType`（`Mathlib/SetTheory/Ordinal/Basic.lean`）带 `LinearOrder`、
  `WellFoundedLT` 实例；`typeLT` 是 Mathlib 原生记号（`Ordinal.type` 配 `<`），且有
  `type_toType : typeLT o.ToType = o`。
- 加性不可分解：**Mathlib 原生**——`Mathlib/SetTheory/Ordinal/Principal.lean` 的
  `Ordinal.IsPrincipal (op) (o)`（对运算的主序数）加分类定理
  `isPrincipal_add_iff_zero_or_omega0_opow`（加法主序数恰为 `0` 与 `ω ^ δ` 形）。
  砖 0 的 `AdditivelyIndecomposable γ := γ ≠ 0 ∧ IsPrincipal (· + ·) γ` 直接对位。

### 1.2 分拆关系 / 序数 Ramsey —— Mathlib 为零，FCForMathlib 有（但不在 Mathlib 内）
- Mathlib 本体：**零**。无分拆箭头定义、无以 Ramsey 命名的文件；Ramsey 理论内容只散见于
  `Combinatorics/HalesJewett.lean`、`Combinatorics/Hindman.lean`。
- FormalConjecturesForMathlib（FC 仓库的无 sorry 目录，生态内但非 Mathlib；本工程目前
  **未**将其列为依赖）：
  - `OrdinalCardinalRamsey α β c`（`SetTheory/Cardinal/SimpleGraph.lean`）：图式，
    红边目标序型 `β`、蓝边目标基数 `c`；
  - `OrdinalRamsey α β γ`、`OrdinalMultiColorRamsey α β γ k`、`CardinalCountableColorRamsey κ`
    （`SetTheory/Ordinal/PartitionRelation.lean`），且三者间有一座**已证**的桥
    `ordinalMultiColorRamsey_one_iff_ordinalCardinalRamsey`；
  - `Combinatorics.cardinalPartitionRel`（`Combinatorics/SetTheory/PartitionRelation.lean`）：
    基数多色分拆箭头。
- Erdős–Rado 定理：**零**（Mathlib 与 FC 均无）。注意 `Mathlib/Combinatorics/Compactness.lean`
  有的是 Rado **选择引理**（组合紧性），是另一回事，但作为极限/紧性论证的基础设施可用。

### 1.3 formal-conjectures 的 Erdos 592 条目形态 —— question 形、答案未解释
`FormalConjectures/ErdosProblems/592.lean`（钉版 9097e2f）全文核心：

```lean
def erdos_592.answer : Ordinal.{u} → Prop := sorry

theorem erdos_592 (β : Ordinal.{u}) : β.card ≤ ℵ₀ →
    (OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3 ↔ erdos_592.answer β) := by
  sorry
```

即：分类的答案被编码为一个**未解释的占位函数** `answer := sorry`，定理本身也是 sorry；
文件带 TODO 注明 Galvin–Larson 条件尚未加入。结论：该条目只钉住了"问题问哪些可数 β"，
**没有任何可用的显式陈述**——我们 γ=3 与三和族两个具体情形在 FC 里无对应物，
砖 0 必须自建陈述（已自建，见 §2）。

### 1.4 树与博弈对象 —— Schipperus 机器为零，一般序列树为部分
- 树：`Mathlib/Data/Tree`（CS 玫瑰树）、`Mathlib/SetTheory/Descriptive/Tree.lean`
  （描述集合论的序列树）、`Mathlib/Order/SuccPred/Tree.lean`——"有限序列之集、前缀封闭"
  的一般词汇有一点；但 Schipperus 的 `W_α` 树系（序数索引、诱导分拆、Seq 集）：**零**。
- 博弈：本 rev 的 Mathlib 无 `SetTheory/Game`，无定位/策略博弈框架
  （`Mathlib/Order/GameAdd.lean` 是序游戏加法，无关）。同时博弈、策略复合：**零**。
- Δ/δ 标号演算、`good` 树（Schipperus Def 18 义）、Φ 的 Dershowitz–Manna 多重集度量：
  作为打包对象**零**；良基递归等一般基础设施有，多重集良基序需自建或再核。

## 2. 砖 0 成果（`Erdos592/Statement.lean`，已编译、审计通过）

- `PartitionRel α`：分拆关系 `α → (α, 3)²` 的图式定义（互补图对编码染色；
  红齐性集序型 `= α`，或蓝色三角形）。
- `PartitionRelColoring α`：染色函数式定义（`Sym2 α.ToType → Fin 2`；
  0 色齐性集序型 `= α`，或三点三边皆 1 色）。
- `partitionRel_iff_partitionRelColoring`：**两式等价，已证**（砖 0 唯一一条 theorem；
  证明是编码间的搬运，不主张任何 `PartitionRel α` 成立）。公理恰三条标准公理。
- `AdditivelyIndecomposable`、`IsSumOfThreeIndecomposables`：对位 Mathlib `IsPrincipal`。
- `Erdos592At γ := PartitionRel (ω ^ (ω ^ γ))`；`Erdos592GammaThree := Erdos592At 3`
  （γ=3 版，β=ω³）；`Erdos592ThreeSummandFamily`（一般形：对每个恰三不可分解和的 γ，
  `Erdos592At γ`）。三者均为 `def : Prop`——是**主张本身**，不是定理；全文件无 sorry。

## 3. 全量形式化分砖路线草案（Schipperus 机器逐件）

| 砖 | 内容 | Mathlib 托底 | 难度档 |
|---|---|---|---|
| 0 | 陈述＋两式等价（本阶段） | 厚（序数/图/Sym2） | 已完成 |
| 1 | 分拆关系基础 API：单调性、与 FCForMathlib 三种编码的对位桥（若引入 FC 依赖）、易案负/正方向的已知定理接口 | 部分 | 中–高 |
| 2 | `W_α` 树系、Seq 集、诱导分拆：定义＋基本引理 | 零–部分（序列类型、序数） | 高 |
| 3 | Δ/δ 标号演算＋`good` 树（原文 Def 16/18/29–33 的形式对应物） | 零 | 高 |
| 4 | 同时博弈与策略：局、策略复合、(EXT) 一步扩展 | 零 | 高 |
| 5 | Φ 终止度量（DM 多重集测度良基性＋标签统一） | 部分（良基基础设施） | 中–高 |
| 6 | 保持引理＋(S3)/(S4) 机器（论文一路线 D 的核心组件逐件形式化） | 零 | 高 |
| 7 | γ=3 组装（TSAL-3）⟹ `Erdos592GammaThree` 得证 | —— | 高 |
| 8 | 一般化层：(F-a)/(F-b)、(LIM-Ť)、(ADDR-canon)、(D-MIN)、(A1-LVL)（论文二新内容） | 零 | 高 |
| 9（可选） | 完整分类组装：负方向（Specker、γ≥4 失败）多为他人定理，形式化是独立工程；大概率不在本线范围 | 零 | 高（独立项目级） |

## 4. 总工期口径（诚实估计，不乐观写）

量级参照：NS 地基三块砖是标准分析、Mathlib 托底齐全，AI 舰队约一天打完；本线的核心对象
（砖 2–6）托底近零，每块相当于把研究专著的一章从零形式化。另有"骨架税"：两篇论文中
标为骨架级的接头，在 Lean 里每个都会膨胀为完整的证明义务，经验膨胀倍率 5–20 倍。

- γ=3 全证明（砖 1–7）：**6–18 个月**的持续投入量级；
- 三和族一般化（砖 8）：其后再加 **6–12 个月**；
- 全线合计：**1–2.5 年**量级。这是数量级估计，不是承诺；真正的约束是零基础设施的定义层
  与骨架接头的展开，不是打字速度。审稿（月计）大概率先于形式化完成——形式化的价值在
  内核级的最终裁决，不在抢时间。
