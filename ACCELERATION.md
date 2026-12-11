# 叶轮加速：审计、试点实测与采用组合（2026-12-11，Lewis 批准四杠杆全试）

现状基线：叶轮 21/189 已验、r33 待验；每轮 Stage A（API 入 Assembly.lean）/
B（指定位引理入 LeafN）/C+D（步引理+轮定理入 RoundsN），逐 Stage 编译+审计，
备用机全量核验后推送。近期实测节奏约 2.5–4 h/轮。

## 依赖审计（结论）

- **Stage B 指定位引理：模式独立**。Leaf1–8 整条 import 链声明引用全为 0（实测
  grep），每条引理自含，只依赖 AssemblyBfsOrder 的 `IsBfsDesignated` 定义。
- **Stage A API：平凡实例化** `e3Tree_atPath_triple`，但追加进上游
  Assembly.lean（13,676 行）——其反向闭包 17 模块 / 108,688 行（全仓 88%），
  **每轮改它触发全链重编，这是最大瓶颈**（含与叶轮无关的 Dichotomy 陪绑）。
- **轮定理：严格串行**（引用上一轮定理），陈述 O(r) 合取逐轮变长。
- 耗时分布：生成（派生脚本）分钟级；编译 >80%；审计逐 Stage 重跑；PC 全量
  核验 67 min（r28 实测）起；推送本身分钟级，卡在核验与放行等待。

## 四杠杆试点实测

### 1. 引理模板化 —— 采用（最大杠杆）
两条通用引理（43 行，入 AssemblyBfsOrder.lean，audit +2）：
`BuildState.isBfsDesignated_of_table`（created ⊆ 显式表 + 父节点
created/正 quota/nextSlot + 逐元最小性 ⇒ designated）、
`BuildState.nextSlot_eq_of_subset`。实例侧生成器机械发射，陈述一字不改、
Stage C/D 零改动。
实测（Leaf8 定理 1，32 creates，同陈述）：1544 行/344KB → 199 行/12.5KB
（字节 27×）；心跳 3.2M cap → 实际 ∈(20k,40k]（≥80×）；墙钟原 >8min
未完成（下界）→ 新 10–16s（≥30×，VM 口径）；仅标准三公理。
现状行数 ≈1.47n²、字节 ≈10n³，末轮 n≈188 外推单条 ~52k 行/69MB 不可行；
新证明 O(n) 行。死路已实测排除：展开 create 定义算 quota 指数爆炸，
只能条件引理逐层改写。试点代码：/tmp/accel_template/Pilot.lean（生成器
gen_pilot.py，报告同目录）——**下一班落地：通用引理入仓 + 生成器改模板发射，
r34 起新轮一律模板，旧轮不回改。** 新证明 ~150 行/条，一个模块可装 20+ 轮。

### 2. 批量 + 模块冻结 —— 采用
冻结：Stage A 入新模块 AssemblyApi<轮次>.lean；每轮新 Leaf/Rounds 模块；
新 Leaf 不 import 前一 Leaf；新 Rounds 只 import 实际引用（r34 最小集：
Assembly/Api34/BfsOrder/Leaf9/Steps/Rounds3）。**不要回头编辑旧模块砍
import**（一次性失效 ~10.6k 行，冻结后收益为零）；insert B「给 Rounds3 加
Leaf import」旧动作停。配方细节：/tmp/accel_batch/recipe_r34.md。
量化：每轮失效行数 106,236 → ~6,280（16.9×）；VM 串行 CPU ~2.9h → ~0.48h
（~6.1×，模型）；PC 核验墙钟 ~75–90 → ~35–45 min（~2.0–2.3×，估算）。
批量：3 轮一批，PC 核验 3 次 225–270 min → 1 次 ~70–90 min（~3×）。
折中采用：**生成批量、VM 逐轮先编 Leaf 定位错误、PC 批量核验、审计批次
全量**（Audit 2,452 行是冻结后唯一每轮全量项）。

### 3. 并行核验 —— 采用（流水线分工）
- Actions 历史 100 次：构建成功率 100%，但时长 #214 27.4 → #216 49.8 min
  陡增。**cache 冻结**：key 只含 toolchain+manifest，精确命中跳过保存，
  新 olean 永不入缓存，每轮重编全部增量，4–6 轮后逼近 120 min timeout。
  修法已落地本地（未提交，随下一批核验推送）：key 末尾加 `${{ github.sha }}`，
  保留 restore-keys 回落；预期 CI 回 ~10–15 min，需一推实测。
- Codespaces：停机中（ssh banner 超时），重启需 Lewis 浏览器开 Codespace
  手动拉 tailscaled（见 TOOLS.md）；idle 30 min 停机、~45 h/月。
- 分工：VM 生成+串行增量；PC 全量核验闸（verify-then-push 不变）；
  CI 推送后复核已绿 sorry-free 提交（不替代推送前核验，sorry 不上 CI）；
  Codespaces 上线后作第二核验车道。预期吞吐：流水线化 ~1.8–2.5×，
  Codespaces 交替核验 ~2.5–3.5×（估算）。

### 4. 马拉松提频 —— 已落地
cron `erdos592-lean-marathon` 1h → 30m，加速令写入指令体（冻结/批量/
并行/模板化/让行规则），cron.view 回读验证。提频本身不加速单轮，
收益是班间衔接间隙减半；真加速靠 1+2。

## 最终采用组合（r34 起）

模板化指定位（≥30×/条）× 模块冻结（VM ~6×）× 3 轮批量 PC 核验（~3×）
× VM/PC 流水线并行。保守合成预期：每轮墙钟从 2.5–4 h 降到 ~0.5 h 量级
（~5–8×，待 r34–36 首批实测校准）；剩余 ~167 轮从数月级压到数周级。
末段风险：模板心跳 ∝ n²~n³，n=188 时估 1–6M/条，二期 fold+归纳单遍
quota 表引理再降；轮定理陈述 O(r) 合取是下一个结构性瓶颈（不变式打包
为中期项，本次未动）。

待 Lewis：重启 Codespaces（可选，+第二核验车道）。其余无需拍板，
下一班按本文件执行；本文件与 CI cache 修法为本地未提交改动，随下一批
核验一并提交推送。
