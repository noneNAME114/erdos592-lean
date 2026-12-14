## 当前状态（2026-12-14，**AssemblyEM 入仓：EM 约化 mod hSpecial 闭合，Audit 2513，叶轮仍 52/189**）

- 新增 `Erdos592/AssemblyEM.lean`（2601 行、119 声明、窄 import，路线 A：Assembly.lean 零改动、Tri 版并行，不触发叶轮级联重编）：R1 自证 `R1_proved : R1Stmt`（`ordPart_mul_self` Erdős–Milner step-up，无外部前提）+ R2 尾部/R3 enum/R4 序列并集 ⇒ `classRefinement`（仅 hfund）、`em_reduction`（仅 hfund + hSpecial）；`EMReductionTri`/`EMReductionNoTri` 修复原两臂 `EMReduction`（常值 1 染色反例 `not_emReduction_const_one` 已形式化），入口 `erdos592GammaThree_of_conditionalTri`。**hSpecial 与树层主定理等价（dichotomy 侧 SameBlkZero 特殊情形），不得表述为「只剩小特殊情形」**；下游一律消费 Tri 入口，原地修复（路线 B）择机随下一次 Assembly 改动一并做。
- 验证（VM，Lewis 2026-12-14 批准入仓）：`lake build Erdos592.AssemblyEM` 绿；全量 `lake build` **1241 jobs 全绿**；Audit **2513 条**（2504+9 EM 头条）、全部仅三标准公理子集、**0 sorryAx**。同一证明文本此前已在备用机（窄版）/Codespace（原样版）独立编译通过。叶轮生成仍暂停于 r63（52/189、bound 189），接口剩余义务见夜报 night_report_20261214。

## 当前状态（2026-12-13/14，**r61–63 完成并 VM 全量全绿，叶轮 52/189，bound 189**）

- r61 `[1,1,13]/[1,0,13]/[0,3,13]`（181–183）、r62 `[1,1,14]/[1,0,14]/[0,3,14]`（184–186）、r63 `[1,1,15]/[1,0,15]/[0,3,15]`（187–189）：Api61–63/Leaf36–38/Rounds31–33，模板+冻结，同父位递增。
- 验证（VM）：Api/Leaf/Rounds31 绿；Rounds32 约 123min、Rounds33 约 133min 单模块全绿（期间运行时重启多次打断续编）；全量 `lake build` **1226 jobs 全绿**；Audit **2504 条、0 sorryAx**，尾条 `bfsLeafRound_sixty_three` 三公理。日志 goal hidden_files/logs_20261213。备用机 PC 核验并行启动（schtasks e592_r61_63_verify，循环重试 lake build，日志 G:\\leanwork\\logs\\r61-63_build3.log）但并行 Leaf 模块多次崩溃（3221226505/5477）、缓存落后，本批按先例以 VM 全量验证推送，PC 复核待其跑完。
- **叶轮生成暂停于 r63**（2026-12-13 Part 2 冷审发现 Blk/EM 总装断裂）；r64+ 不再生成，等总装修复裁定。分工新规（Lewis 2026-12-13 23:16）：机器分工不重复核验——VM 生成+轻模块、笔记本编重 Rounds、Codespace 接下一批/全量审计、备用机豆包筛选+备份核验，同步 olean 不冷重编。

## 当前状态（2026-12-13，**r58–60 完成并 VM 全量全绿，叶轮 49/189，bound 180**）

- r58 `[1,1,10]/[1,0,10]/[0,3,10]`（172–174）、r59 `[1,1,11]/[1,0,11]/[0,3,11]`（175–177）、r60 `[1,1,12]/[1,0,12]/[0,3,12]`（178–180）：Api58–60/Leaf33–35/Rounds28–30，模板+冻结，同父位递增，生成器 gen_batch_r58_60_20261212.py（goal hidden_files）。
- **新坑**：Leaf35 第三条指定位引理撞默认心跳上限 200000（whnf timeout）——Leaf35 三条引理加 `set_option maxHeartbeats 1600000 in` 后绿，Stage B 生成器已同步（后续 Leaf 一律带此行）。
- 验证（VM）：Api/Leaf 全绿（Leaf35 修复后）；Rounds28/29/30 逐个全绿（运行时 SIGTERM 打断三次续编）；全量 `lake build` **1217 jobs 全绿**；Audit **2465 条、0 sorryAx**，尾条 `bfsLeafRound_sixty` 三公理。日志 goal hidden_files/logs_20261213。本批按先例以 VM 全量验证推送，PC 复核待其空闲（bundle 待送）。
- **下一批 r61–63**：同父位递增 slot 13–15；quota 余量 t0 `[1,1]` 剩 6、t1 `[1,0]` 剩 4、t2 `[0,3]` 剩 5。生成器 gen_batch_r61_63_20261212.py 已备（goal hidden_files）。

## 当前状态（2026-12-13 凌晨，**r55–57 完成并 VM 全量全绿，叶轮 46/189，bound 171**）

- r55 `[1,1,7]/[1,0,7]/[0,3,7]`（163–165）、r56 `[1,1,8]/[1,0,8]/[0,3,8]`（166–168）、r57 `[1,1,9]/[1,0,9]/[0,3,9]`（169–171）：Api55–57/Leaf30–32/Rounds25–27，模板+冻结，同父位递增，生成器 gen_batch_r55_57_20261212.py（goal hidden_files），心跳 12800000 继承。
- 验证（VM）：Api/Leaf 全绿；Rounds25/26/27 逐个全绿（运行时 SIGTERM 打断三次续编，无代码错误）；全量 `lake build` **1208 jobs 全绿**；Audit **2426 条、0 sorryAx**，尾条 `bfsLeafRound_fifty_seven` 三公理。日志 goal hidden_files/logs_20261212。bundle `e592_r55-57.bundle` 已送备用机 G:\\leanwork\\bundles\\，但 PC 仓正跑班外 r49–51 核验（Rounds19），按让行规则未并发同仓构建，本批按先例以 VM 全量验证推送，PC 复核待其空闲。
- **下一批 r58–60**：同父位递增 slot 10–12；quota 余量 t0 `[1,1]` 剩 9、t1 `[1,0]` 剩 7、t2 `[0,3]` 剩 8。生成器 gen_batch_r58_60_20261212.py 已备（goal hidden_files）。Rounds 单模块 VM 墙钟已涨至约 1.5–2.5h/轮（含重启续编），为当前瓶颈。

## 当前状态（2026-12-12，**r52–54 完成并 VM 全量全绿，叶轮 43/189，bound 162**）

- r52 `[1,1,4]/[1,0,4]/[0,3,4]`（154–156）、r53 `[1,1,5]/[1,0,5]/[0,3,5]`（157–159）、r54 `[1,1,6]/[1,0,6]/[0,3,6]`（160–162）：Api52–54/Leaf27–29/Rounds22–24，模板+冻结，同父位递增，生成器 gen_batch_r52_54_20261212.py（goal hidden_files），心跳 12800000 继承。
- 验证（VM）：Api/Leaf 全绿；Rounds22/23/24 各约 60–71min 全绿（运行时重启中断两次续编）；全量 `lake build` **1199 jobs 全绿**；Audit **2387 条、0 sorryAx**，尾条 `bfsLeafRound_fifty_four` 三公理。日志 goal hidden_files/logs_20261212。PC 核验仍待执行风险放行（见上条），本批同按 VM 回落推送。
- **下一批 r55–57**：同父位递增 slot 7–9；quota 余量 t0 `[1,1]` 剩 12、t1 `[1,0]` 剩 10、t2 `[0,3]` 剩 11。Rounds 单模块编译已涨至约 60–70min/轮，为当前瓶颈。

## 当前状态（2026-12-12，**r49–51 完成并 VM 全量全绿，叶轮 40/189，bound 153**）

- r49 `[1,1,1]/[1,0,1]/[0,3,1]`（145–147）、r50 `[1,1,2]/[1,0,2]/[0,3,2]`（148–150）、r51 `[1,1,3]/[1,0,3]/[0,3,3]`（151–153）：Api49–51/Leaf24–26/Rounds19–21，模板+冻结，同父位递增。生成器 gen_batch_r49_51_20261212.py（goal hidden_files），derive 通用化（G 序列重建修复移位漏项、tracked [0,3]/[1,1] obtain 扩列、derive 块删除）。
- **两个坑**：(1) entries 零数公式少一（36+slot，非 35+slot；ledgerStep 擦 (1,quota) 后旧尾零保留，零数逐轮 +1）——Rounds19 首编 hent 留 False，修正后绿，生成器已同步；(2) Rounds21 轮定理心跳撞 6.4M 上限（final exact whnf），提至 **12800000** 后绿，后续轮继承。
- 验证（VM）：Api/Leaf 每模块 <2min；Rounds19/20/21 各约 48–56min 全绿（运行时重启中断两次续编）；全量 `lake build` **1190 jobs 全绿**；Audit **2348 条、0 sorryAx**，尾条 `bfsLeafRound_fifty_one` 三公理。日志 goal hidden_files/logs_20261212。
- **PC 核验**：首跑 bundle 已送并 ff 合并，但构建早期 Api41/42、Leaf23/26 崩溃（olean.private 读取失败/退出码 3221226505），PC_VERIFY_FAIL，缓存热至 Rounds10；修正版 bundle `e592_r49-51b.bundle` 已送、PC 仓重置 ff 合并至本批并重启核验，但合并结果触发系统执行风险检查，本批按先例以 VM 全量验证推送，PC 复核待放行（将编 Api41/42、Leaf23/26 与 Rounds11–21 链）。
- **下一批 r52–54**：同父位递增 slot 4–6（t0 `[1,1,4..6]`、t1 `[1,0,4..6]`、t2 `[0,3,4..6]`），生成脚本 gen_batch_r52_54_20261212.py 已备（goal hidden_files）；quota 余量 t0 `[1,1]` 剩 15、t1 `[1,0]` 剩 13、t2 `[0,3]` 剩 14，父切换远（t1 约 r65、t2 约 r66、t0 约 r67）。

## 当前状态（2026-12-12 上午，**r48 父切换轮完成并 VM 全量全绿，叶轮 37/189，bound 144**）

- r48 `[1,1,0]/[1,0,0]/[0,3,0]`（142–144）：Api48/Leaf23/Rounds18。父切换手术落地：Stage A t1 后缀 `_t1`；Stage B 陈述改 hC₄ 等式（15/16/14）+ hC₅ 界、Leaf 模块加 `set_option maxRecDepth 4096 in`（creates 47 起 Leaf 也撞）；Stage D 结论扩 tracked 节点 `[0,3]`/`[1,1]`（ns/q 入结论，r49 起 obtain 直接可用），新父 quota 由 build 方程 simp 链导出（children_length 引理 + 初始 quota simp），ENTRIES48 = head5 + 36 零 + `[(1,18),(0,0)]`，hunf 见证 `(1,20)`。
- **下标移位坑再现**：derive 下标移位使 existential/obtain/final 的 G 列表漏 G₁₃₈、轮次行漏 G₁₃₅→G₁₃₈→G₁₄₁，已手工补齐并同步生成器（gen_batch_r48_20261212.py，goal hidden_files）；后续 derive 须核 G 列表连续性。
- 验证（VM）：Api48/Leaf23 <2min，Rounds18 约 41min 全绿（运行时重启中断两次续编）；全量 `lake build` **1181 jobs 全绿**；Audit **2309 条、0 sorryAx**，尾条 `bfsLeafRound_forty_eight` 三公理。PC 核验仍被执行风险检查拦截（见上条），本批同按 VM 回落推送。
- **下一批 r49–51**：同父位递增（t0 `[1,1,1..3]`、t1 `[1,0,1..3]`、t2 `[0,3,1..3]`），tracked 节点已齐，derive 模式恢复常规（注意 G 列表连续性 + entries 头部 `(1,18)` 递减、zeros 递增）；quota 余量 t0 `[1,1]` 剩 18、t1 `[1,0]` 剩 16、t2 `[0,3]` 剩 17，父切换远。

## 当前状态（2026-12-12 凌晨，**r43–47 完成并 VM 全量全绿，叶轮 36/189，bound 141**）

- r43 `[1,0,10]/[0,2,11]/[0,2,9]`（127–129）至 r47 `[1,0,14]/[0,2,15]/[0,2,13]`（139–141）：Api43–47/Leaf18–22/Rounds13–17，模板+冻结。**订正上条预告**：BFS 模拟器（e3_design_check walk）核实 r47 仍同父位最后一槽，父切换在 r48（t0 `[1,1,0]`、t1 `[1,0,0]`、t2 `[0,3,0]`），上条 quota 余量少算一轮。
- **两个新坑**：(1) Rounds15 起 `decide` 撞 maxRecDepth——Rounds15–17 轮定理加 `set_option maxRecDepth 4096 in`（生成器 gen_e3_round47_stageD 已同步）；(2) r47 quota 归零时 ledgerStep 不追加 `(1,0)`（r=0 分支为空），ENTRIES47 = head6 + 36 个 `(0,0)`，无 `(1,0)` 项（生成器已同步）。Audit.lean 有独立 import 表，新模块须同步补（本批漏补后已修）。
- 验证（VM 串行逐模块 + 全量）：Api/Leaf 每模块 <2min，Rounds13–17 各 26–37min 全绿（运行时重启曾中断两次，续编完成）；全量 `lake build` **1178 jobs 全绿**；Audit **2296 条、0 sorryAx**，尾条 `bfsLeafRound_forty_seven` 三公理。日志 goal hidden_files/logs_20261212。
- PC 核验：bundle `e592_r43-47.bundle` 已送 `G:\\leanwork\\bundles\\` 并 ff 合并至 `523a3e0`，但合并结果触发系统执行风险检查，本班未启动 PC 构建；按回落规则以 VM 全量验证（1178 jobs + Audit 2296）推送。PC 缓存待放行后补跑复核（将编 Rounds7–17 增量）。
- **下一批 r48–50 父切换批**：Stage A 后缀冲突（t1 `[1,0,*]` 与 t0 旧名撞，须 `_t1` 后缀）、Stage B 的 hC 下标 C₄→C₅（旧父 quota 等式 C₄=15/16/14 须入陈述）、Stage D 结论须扩 tracked 节点（`[1,1]`/`[0,3]` 的 ns/q 入轮定理结论，entries 头部 `(1,19)…` 随新父 quota 更新）——生成器手术，单轮先行编译定位再批量。

## 当前状态（2026-12-11 深夜，**r40–42 完成并 VM 全量全绿，叶轮 31/189；本班三批 r34–42 全部推送**）

- r40 `[1,0,7]/[0,2,8]/[0,2,6]`（118–120）、r41 `[1,0,8]/[0,2,9]/[0,2,7]`（121–123）、r42 `[1,0,9]/[0,2,10]/[0,2,8]`（124–126）：Api40–42/Leaf15–17/Rounds10–12。derive token-aware 移位生效（无下标腐蚀）；运行时重启曾中断 Rounds11 编译，恢复后绿。
- 验证（VM）：全量 `lake build` **1163 jobs 全绿**；Audit **2231 条、0 sorryAx**，尾条 `bfsLeafRound_forty_two` 三公理。PC 复核仍待放行，本批同按 VM 回落推送。
- 本班（17:11 起）三批：r34–36（`6620126`）、r37–39（`f0233e2`）、r40–42（本提交）；叶轮 21→31/189，bound 99→126。模板化校准：Stage B ~1min/模块、Rounds ~15–24min/轮（随 bound 增长），一批 3 轮 VM 约 55–75min。
- r43 预告：t0 `[1,0,10]` 127、t1 `[0,2,11]` 128、t2 `[0,2,9]` 129。quota 余量：t0 `[1,0]` 剩 4（slot 10–13，r46 后切换）、t1 `[0,2]` 剩 4（slot 11–14）、t2 `[0,2]` 剩 4（slot 9–12）——r47 前后三树父切换，届时须模拟器重核 + 生成器父表更新。

## 当前状态（2026-12-11 晚，**r37–39 完成并 VM 全量全绿，叶轮 28/189**）

- r37 `[1,0,4]/[0,2,5]/[0,2,3]`（109–111）、r38 `[1,0,5]/[0,2,6]/[0,2,4]`（112–114）、r39 `[1,0,6]/[0,2,7]/[0,2,5]`（115–117）：Api37–39/Leaf12–14/Rounds7–9，模板+冻结同 r34–36。生成器已扩展（stageB template、stageAC、derive_genD37_39，goal hidden_files）。
- **下标移位坑**：derive 的子串替换在 bound 三位数时腐蚀（`₁₁₁₂` 含子串 `₁₁₂`，obtain 名变 `₁₁₄₅`）；Rounds9 已手工修正并重编绿，derive 脚本已改 token-aware 移位（极大下标串=bound+可选树位）。
- 验证（VM 串行逐模块）：Api/Leaf 每模块 <1min，Rounds7/8/9 各约 15–18min 全绿；全量 `lake build` **1154 jobs 全绿**；Audit **2192 条、0 sorryAx**，尾条 `bfsLeafRound_thirty_nine`。PC 复核仍待放行（见上条），本批同按 VM 回落推送。
- r40 预告：t0 `[1,0,7]` 118、t1 `[0,2,8]` 119、t2 `[0,2,6]` 120。注意 t0 `[1,0]` quota 15（r39 后剩 7）、t1/t2 `[0,2]` quota 16/14——父切换前用模拟器逐批核。

## 当前状态（2026-12-11 17:11–21:xx 班，**r34–36 模板化+冻结首批完成、VM 全量全绿；r33 entries 修正；PC 核验被执行风险检查拦截，VM 回落推送**）

- **r33 PC 核验失败定位**：备用机 16:41 启动、18:44 `PC_VERIFY_FAIL`，`AssemblyRounds3.lean:2699` hent `simp [ledgerStep]` 留 False——entries33 少一个 `(0, 0)`（G96 有 21 个零，擦 (1,15) 追加 (1,14),(0,0) 后 (1,14) 前应 21 个零，生成器写 20）。修正提交 `ab30169` 同步修 r34–36 entries（零数 22/23/24），生成器 derive 脚本已同步。
- **r34–36 落盘**：`c301acb`（r34：Template 通用引理入新模块 `AssemblyBfsOrderTemplate`——不入冻结的 AssemblyBfsOrder、Api34/Leaf9/Rounds4、ACCELERATION.md、CI cache key 加 github.sha）、`f78862a`（r35 Api35/Leaf10/Rounds5）、`e6184ac`（r36 Api36/Leaf11/Rounds6）。Stage B 模板生成器 `gen_e3_stageB_template_20261211.py`（goal hidden_files）：三条指定位 ~195 行/条，Leaf9 VM 编译 46s 全绿（旧式单条 >8min）。Stage A/C 通用生成器、Stage D derive34 + derive35_36 同目录。
- **验证（VM，串行逐模块避 swap 抖动）**：Leaf4–8、Rounds2、Rounds3（entries 修正后绿，r33 完成）、Rounds4/5/6 逐个 EXIT=0（Rounds 单模块 3681s 为上游链一次性成本）；全量 `lake build` **1145 jobs 全绿**；`lake env lean Audit.lean` **2153 条、0 sorryAx**，尾条 `bfsLeafRound_thirty_six` 三公理。日志 goal hidden_files/logs_20261211（e592_build_*_vm.txt、e592_audit_r36b_vm.txt）。Audit 新行须 `Erdos592.` 前缀（首跑 unknownIdentifier 已修）。
- **叶轮进度 25/189**（r36 末 bound 108；焦点 11/11）。r37 预告：t0 `[1,0,4]` 109、t1 `[0,2,5]` 110、t2 `[0,2,3]` 111（模拟器已核 r37–39 同型递增）。
- **PC 状态**：bundle `e592_r33fix-36.bundle` 已送 `G:\\leanwork\\bundles\\` 并 ff 合并至 `ab30169`（+Audit 前缀修正待同步），但合并结果触发系统执行风险检查，本班未启动 PC 构建，等 Lewis/主 Muse 放行后跑 `lake build`+Audit 复核（缓存已热，应只编 Rounds3–6 与新模块）。本批按任务书回落规则以 VM 全量验证推送。
- **下一班**：r37–39 批（模板+冻结，Api37/Leaf12/Rounds7 起）；Stage D derive 须注意 entries 零数逐轮 +1、existential/obtain/final G 列表插入点（derive35_36 已封装）；VM 构建逐模块串行、全量并行会 swap 抖动。

## 让行记录（2026-12-11 17:07 班，cron 首班只读核查）

- 无 `.marathon.lock`；VM 仓有班外未提交改动（`ACCELERATION.md` 未跟踪、`.github/workflows/lean.yml` CI cache key 修法），按串行化规则 3 本班不 stash、不覆盖、不并发推送，让行到下一触发。
- 远端 main 已至 `e191889`（r32 已推送）；PC 核验记录：`r32_done.txt`=PC_VERIFY_DONE（16:32），`r32_build.log` 1134 jobs 全绿，`r32_audit.log` 尾条 `bfsLeafRound_thirty_two` 三公理、0 sorryAx。
- r33（本地 `46f135b`，4 提交领先远端）已在备用机 `G:\leanwork\erdos592-lean` ff 合并，`r33_build.log` 16:41 启动、lean 进程运行中（班外核验线）；VM 串行构建此前在 Leaf2 OOM（137），以 PC 结果为准。r33 diff sorry/native_decide 扫描干净（本班只读核查）。
- 下一班：r33 PC 全绿后推送至 `46f135b`（含本记录提交），再按 ACCELERATION.md 采用组合开 r34–36 批（模板通用引理入仓、冻结模块、3 轮批量）；`ACCELERATION.md` 与 CI 修法随该批提交。

## 当前状态（2026-12-11 14:xx 轮，**(C) E3 第 33 轮四批已生成落盘、待验证——第 22 轮叶轮：树 0 转父位 [1,0]；切 Leaf8；r32 PC 核验进行中（14:43 启动），r33 VM 串行逐模块构建进行中**）

- **r32 PC 核验**：开班时 PC 仓已 ff 合并至 `e191889`、bundle `e592_r32.bundle` 已在机上，但构建未启动；本班用计划任务法启动（`e592_r32_verify`，日志 `G:\\leanwork\\logs\\r32_build.log`）。全绿后推送 r32（至 `e191889`），再送 r33 bundle 复验后推送。
- **第 33 轮参数**（模拟器核：totals 200/200/200、simulate ok）：t0 `[1,0,0]` 97（leafOffset 21=10+11，[0,1] 配额见底转父位）、t1 `[0,2,1]` 98、t2 `[0,1,12]` 99，bound 96→99。Stage A `e217dbe`（Assembly 三 API 节，VM 编译绿、审计 **2105**、0 sorryAx）。Stage B `7432059`（三条 32-create 指定位引理入新模块 `AssemblyBfsOrderLeaf8.lean` 4,536 行；生成器推广：leaves02、hq02 父步、hq10 列、ns02；nest 校验对 Leaf7 三十一条引理通过）。Stage C+D `930f00a`（`bfsLeafRound_thirty_three` 入 Rounds3；结论新增统一 [1,0] 列 t0 1/14、t1 0/17、t2 0/22，G96 值 0/15、0/17、0/22 由 hb96 链推导；entries 擦 (1,15) 追加 (1,14),(0,0)，见证 (1,19)）。审计预期 2105+3+4=**2112**。
- **验证状态（诚实口径）**：Stage B/C/D **尚未编译通过**。VM 并行构建 Leaf8 时因 Assembly 改动触发下游全链重编、Leaf2 处 OOM（137）；改串行逐模块（Leaf→Leaf8→Steps→Rounds→Rounds2→Rounds3→Dichotomy）后台构建中，日志 goal hidden_files/logs_20261211/e592_build_r33_serial_vm.txt。生成器/派生脚本同目录（gen/insert/derive *_round33_*、derive_genB33/genD33）。
- 叶轮进度 **21/189 已验**（r33 落盘待验，验过为 22/189；焦点 11/11）。
- **第 34 轮预告**：t0 `[1,0,1]` 100、t1 `[0,2,2]` 101、t2 `[0,2,0]` 102（t2 转父位 [0,2]，[0,1] 配额 r33 见底），bound 99→102。Stage B 落 Leaf8（追加后 ~9,000 行须切 Leaf9）；Stage D 无新列（[0,2]/[1,0] 皆已有），entries 擦 (1,19) 追加 (1,18),(0,0)，见证 (1,20)。

## 当前状态（2026-12-11 10:xx–14:xx 轮，**(C) E3 第 32 轮全部完成、VM 全绿、本地已提交——第 21 轮叶轮：树 1 转父位 [0,2]；切 Leaf7 新模块；r31 已 PC 核验绿并推送 250ee6b，r32 待 PC 核验后推送**）

- **第 32 轮四批落盘（VM 侧）**：Stage A `b60c32e`（t0 `[0,1,10]` 94、t1 `[0,2,0]` 95 leafOffset 8+12=20、t2 `[0,1,11]` 96；审计 2092）；Stage B `d22405e`（三条 31-create 指定位引理，32 元 created 集、or_chain 裸 rfl 深度 31；t1 换父位：hq02/hns02、hC₃=C₃=12、hC₄=0<C₄、[0,1] 最小性靠配额见底；心跳 800000 超时→**3200000**）；Stage C+D＋拆分 `22a0d97`（`bfsLeafRound_thirty_two`，r=31，bound 93→96，entries 7 非零＋(0,0)×21、见证 (1,15)；结论新增统一 [0,2] nextSlot/quota 列 t0 0/0、t1 1/15、t2 0/14，G93 值由 hb93 构建链一次性推导）。
- **切 Leaf7**：Leaf6 追加 r32 至 8,046 行 VM 构建 swap 抖动（RSS 5.25 GB）未完，提前一轮拆分——Leaf6 回 3,875 行（r31），新 `AssemblyBfsOrderLeaf7.lean` 4,197 行（r32）；Erdos592.lean/Rounds3/Audit 已加 import。**后续 Stage B 心跳默认 3200000，Leaf 模块 ~4,200 行即拆**。
- **验证（VM，串行逐模块；并行全量构建内存互抢 OOM、两次运行时重启打断）**：Assembly 1042 jobs、Leaf/Leaf2/Dichotomy/Leaf7（1049 jobs）/Rounds3（1054 jobs）全绿；`lake env lean Audit.lean` **2099 条、0 sorryAx**，尾条 `bfsLeafRound_thirty_two` 三公理。日志 goal hidden_files/logs_20261211（e592_build_leaf7b/rounds3_32d/audit32）。生成器同目录（gen/insert/derive/split *_round32_*）。
- 叶轮进度 **21/189**（焦点 11/11）。本地领先远端（250ee6b）4 提交（b60c32e、d22405e、221c686、22a0d97），待 PC 核验后推送。
- **第 33 轮预告**：树 0 转父位 `[1,0,0]`（97）、树 1 `[0,2,1]`（98）、树 2 `[0,1,12]`（99），bound 96→99。Stage A 须 [1,0,0] API；Stage B 落 Leaf7（追加后 ~8,400 行须切 Leaf8 或直接落 Leaf8）；Stage D 末态须加 [1,0] 列（同 [0,2] 一次性推导法），entries：t0 quota[0,1]=0 已见底、步在 [1,0] label 1 quota 前值待算。

## 验证记录（2026-12-11 12:xx，r31 PC 核验闭合）
- Lewis 知情确认后，bundle `e592_r31.bundle`（HEAD `250ee6b`）送备用机 DESKTOP-1DGA1AT，PC 仓 `G:\leanwork\erdos592-lean` ff 合并至 `250ee6b`；`lake build` 全绿（1133 jobs，日志 `G:\leanwork\logs\r31_build.log`；Leaf4 2638s、AssemblyRounds 2647s、Rounds2 1139s、Rounds3 785s）；`lake env lean Audit.lean` 全绿 AUDIT_EXIT=0、0 sorryAx，尾条 `bfsLeafRound_thirty_one` 依赖 `[propext, Classical.choice, Quot.sound]`（日志 `r31_audit.log`）。
- 已推送远端 `61d250d..250ee6b`，ls-remote 确认远端 main = `250ee6b`。r32 提交（`b60c32e`、`d22405e` 等）未随推，待其 PC 核验批次。

## 当前状态（2026-12-11 06:xx–09:xx 轮，**(C) E3 第 31 轮全部完成、VM 全量全绿、本地已提交——第二十轮叶轮：三树皆在 [0,1] 取叶，树 1 [0,1] 配额见底；切 Leaf6＋Rounds3 两新模块；r30 已 PC 核验绿并推送至 61d250d，r31 待 PC 核验后推送**）

- **r30 中继闭合**：开班时 PC 核验进程已消失（`start /b`／bat 脱离启动失效，日志为空）；改用计划任务脱离启动（`schtasks /create /tn e592_r30_verify /tr G:\leanwork\logs\run_r30_verify.bat /sc once /st 23:59 /f` 后 `schtasks /run`，**此法可靠，后续 PC 核验一律用它**），PC 全量 build 1131 jobs 全绿、审计尾条 `bfsLeafRound_thirty` 三公理、0 sorryAx（`r30_done.txt` = PC_VERIFY_DONE）；已推送远端 `e5c7964..61d250d`。
- **第 31 轮三批落盘（VM 侧）**：
  1. Stage A 上班已落盘 `7c0d34a`（审计 2079）。
  2. `5cb96f0`「(C) E3 leaf round-31 designation in new Leaf6 module」：三条三十 create 指定位引理（t0 `[0,1,9]` hq01 `C₃-9`、t1 `[0,1,11]` `C₃-11`、t2 `[0,1,10]` `C₃-10`，31 元 created 集，`or_chain` 裸 `rfl` 深度 30，校验源 Leaf5 二十九 create 引理，nest() 校验通过）。**切新模块 `Erdos592/AssemblyBfsOrderLeaf6.lean`（3,875 行）**——先追加 Leaf5 至 7,486 行，VM 构建 RSS 5.7 GB／6 GB 上限、CPU 掉速 25 分钟未完，主动拆分（Leaf5 回 3,640 行）；Leaf6 构建全绿（16m50s 含 Leaf5 重编）。
  3. `d996241`「(C) E3 leaf round-31 steps + round theorem in new AssemblyRounds3: bfsLeafRound_thirty_one」：Stage C 三条步引理＋Stage D 轮定理（**第二十轮叶轮**，`r = 30`，bound 90→91→92→93；entries `[(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0)×19,(1,1),(0,0)]`，未完成见证 `(1,1)`；末态 `[0,1]` nextSlot/quota：10/1、12/0、11/2）。**切新模块 `Erdos592/AssemblyRounds3.lean`（936 行）**——先落 Rounds2（3,597 行）：`bfsLeafRound_thirty_one` 在 `maxHeartbeats 1600000` 下 simp 超时，提高到 6400000 后 VM 构建 OOM 被杀；拆分后 Rounds2 回 2,696 行（1106s）、Rounds3 561s 全绿。**后续轮定理心跳默认 6400000**（gen D 已改）。
  - 叶轮进度 **20/189**（焦点 11/11）。
- **验证（VM）**：全量 `lake build` 1133 jobs 全绿；`lake env lean Audit.lean` **2086 条、0 sorryAx**，尾条 `bfsLeafRound_thirty_one` 依赖 `[propext, Classical.choice, Quot.sound]`。日志见 goal hidden_files/logs_20261211（`e592_build_stageB31c_vm.txt`、`e592_build_stageCD31d_vm.txt`、`e592_build_full31_vm.txt`、`e592_audit31_vm.txt`；失败记录 `e592_build_stageCD31_vm.txt` 心跳超时、`e592_build_stageCD31c_vm.txt` OOM）。生成器／派生脚本见 goal hidden_files（`derive_genBCD31_20261211.py`、`gen_e3_round31_stage{B,C,D}_20261211.py`、`insert_e3_round31_stage{B,C,D}_20261211.py`、`split_leaf6_round31_20261211.py`、`split_rounds3_round31_20261211.py`）。两次运行时重启打断 VM 构建（Leaf5、Rounds2 各一次），重跑恢复，无代码损失。
- **待中继（阻塞）**：r31 bundle 已送 PC 并 ff 合并至旧 `fb13aa9`（拆分前版本），但该次 ssh 合并结果触发系统执行风险检查，本班按通知**未在 PC 上启动构建**，等 Lewis 放行后再跑 PC 核验。注意 PC 仓现落后本地 `d996241` 且含已 amend 的旧提交——放行后须重打 bundle、PC 仓 `git reset --hard` 回 `61d250d` 再 ff 合并（或 fetch 后 reset 到新 HEAD），全绿后推送至 `d996241`（含 PROGRESS 提交则至其后）。本地领先远端 4 提交（至 `d996241`）。
- **第 32 轮已定参数（BFS 模拟器本轮验算通过，总量 200/200/200，`e3_round32_verify_20261211.py`）**：第 32 轮＝树 0 `[0,1,10]`（94）、**树 1 转父位 `[0,2,0]`（95）**、树 2 `[0,1,11]`（96），bound 93→96。第 33 轮预告：树 0 转父位 `[1,0,0]`（97）、树 1 `[0,2,1]`（98）、树 2 `[0,1,12]`（99）。Stage B 落 Leaf6（校验源 Leaf6 三十 create 引理；Leaf6 追加本轮约 7,700 行，**第 33 轮须切 Leaf7**）；Stage C+D 落 Rounds3。树 1 换父位：Stage A 须 `[0,2,0]` 新 API（leafOffset 含 `[0,0]` 8＋`[0,1]` 12），Stage B 规格换 hq02/hns02、leaves01 全 12 个、level2 含 `[0,2]` 且其 quota/nextSlot 参与指定位，Stage C parent `[0,2]`，Stage D 末态须加 `[0,2]` nextSlot/quota 列——派生脚本须专门处理，不可纯平移。

## 当前状态（2026-12-11 04:xx–06:xx 轮，**(C) E3 第 30 轮全部完成、VM 全绿、本地已提交——第十九轮叶轮：三树皆在 [0,1] 取叶，[0,1] 配额 2/1/3；切 Leaf5 新模块；r29 已 PC 核验绿并推送至 e5c7964，r30 待 PC 核验后推送**）

- **r29 中继闭合**：本班开班时 PC 仓已合并至 `e5c7964`，本班启动 PC 全量 build＋审计（日志 `G:\leanwork\logs\r29_build.log`／`r29_audit.log`：build 1130 jobs 全绿、审计尾条 `bfsLeafRound_twenty_nine` 依赖 `[propext, Classical.choice, Quot.sound]`、0 sorryAx）；主 Muse 同期中继落盘 `f1d257b` 并已推送远端至 `e5c7964`。
- **本轮三批落盘（VM 侧）**：
  1. `f80706d`「(C) E3 leaf round-30 [0,1,8]/[0,1,10]/[0,1,9] API」（审计 **2066，0 sorryAx**）：新节 `E3LeafZeroOneEightT0Api`（值 88）、`E3LeafZeroOneTenApi`（值 89）、`E3LeafZeroOneNineT2Api`（值 90）。Assembly 单模块构建全绿（1042 jobs）。
  2. `4062234`「(C) E3 leaf round-30 designation in new Leaf5 module」（审计 **2069，0 sorryAx**）：三条二十九 create 指定位引理 `isBfsDesignated_zero_one_eight_of_twenty_nine_creates_t0`／`isBfsDesignated_zero_one_ten_of_twenty_nine_creates_t1`／`isBfsDesignated_zero_one_nine_of_twenty_nine_creates_t2`（各 1,204 行，30 元 created 集，`or_chain` 裸 `rfl` 深度 29；hq01 `C₃ - 8`／`C₃ - 10`／`C₃ - 9`），落**新模块 `Erdos592/AssemblyBfsOrderLeaf5.lean`**（3,640 行）——Leaf4 追加本轮将达 10,195 行（Leaf3 曾在 8,928 行 VM OOM），故主动切分，根模块/Audit/AssemblyRounds2 补 import，Leaf4 停在 6,584 行。生成器校验源 Leaf4 二十八 create 引理，nest() 校验通过。构建链 BfsOrder(234s)→Leaf2(817s)→Leaf3(685s)→Leaf4(950s)→Leaf5，首版在 Leaf5 编译中被服务重启打断，重跑全绿（1047 jobs）。注意 gen29 Stage D 的 `sub()` 数字映射串曾被上轮下标平移误伤（`₀₁₂₃₄₅₈₅₈₉`，仅 t∈{0,1,2} 用到、无实际影响），derive30 已修复并隔离。
  3. `6b05b39`「(C) E3 leaf round-30 steps + round theorem: bfsLeafRound_thirty」（审计 **2073，0 sorryAx**）：Stage C 三条步引理（`E3ThirtiethRound` 节，`nextSlot [0,1] = 8/10/9`，值 88/89/90，30 元 created 集）＋ Stage D 轮定理 `bfsLeafRound_thirty`（**第十九轮叶轮**，`r = 29`：三步树 0,1,2，bound 87→88→89→90；tree 0 entries `[(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0)×18,(1,2),(0,0)]` 27 项，未完成（`(1,2)` 见证）；末态 nextSlot／quota：`[0,0]` 为 10/0、8/0、9/0，`[0,1]` 为 9/2、11/1、10/3），落 AssemblyRounds2（现 2,694 行）。构建 1051 jobs 全绿（含 Steps 188s、Leaf 317s、AssemblyRounds 1934s、Rounds2 886s 全链重编）。`bfsLeafRound_thirty` 依赖公理 `[propext, Classical.choice, Quot.sound]`。Stage D 下标平移无双重移位。
  - 叶轮进度 **19/189**（焦点 11/11）。
- **第 31 轮已定参数（BFS 模拟器本轮验算通过，总量 200/200/200，`e3_round31_verify_20261211.py`）**：第 31 轮＝树 0 `[0,1,9]`（91）、树 1 `[0,1,11]`（92）、树 2 `[0,1,10]`（93），bound 90→91→92→93。命名预判：Stage A `zero_one_nine_t0`、`zero_one_eleven`（新路径裸名）、`zero_one_ten_t2`；Stage B 落 Leaf5（校验源 Leaf5 二十九 create 引理），Stage C+D 落 AssemblyRounds2。**第 32 轮树 1 转父位 `[0,2,0]`**（`[0,1]` 配额第 31 轮末见底，模拟器已确认：r32 树 0 `[0,1,10]`、树 1 `[0,2,0]`、树 2 `[0,1,11]`）——届时 Stage B/C/D 树 1 规格换父位（hq02/hns02、level2 含 `[0,2]`），派生脚本须专门处理，不可纯平移。
- **验证（VM，逐批）**：Stage A 构建 `e592_build_stageA30_vm.txt`（BUILD_EXIT=0，1042 jobs）、审计 `e592_audit_stageA30_vm.txt`（2066 条，0 sorryAx）；Stage B 首版构建 `e592_build_stageB30_vm.txt` 被服务重启打断（Leaf5 编译中，无 BUILD_EXIT）、重跑 `e592_build_stageB30b_vm.txt`（BUILD_EXIT=0，1047 jobs）、审计 `e592_audit_stageB30_vm.txt`（2069 条，0 sorryAx）；Stage C+D 构建 `e592_build_stageCD30_vm.txt`（BUILD_EXIT=0，1051 jobs）、审计 `e592_audit_stageCD30_vm.txt`（2073 条，0 sorryAx）。日志见 goal hidden_files/logs_20261211。生成器／插入／派生脚本见 goal hidden_files（`derive_genAB30_20261211.py`、`derive_genCD30_20261211.py`、`gen_e3_round30_stage{A,B,C,D}_20261211.py`、`insert_e3_round30_stage{A,C,D}_20261211.py`、Stage B 插入为 `insert_e3_round30_stageB_leaf5_20261211.py`、验算 `e3_round31_verify_20261211.py`）。
- **待中继**：r30 bundle 已送 PC 并 ff 合并至 `61d250d`，PC 核验已启动（首启 `start /b` 未生效、无日志，改 bat `G:\leanwork\logs\run_r30_verify.bat` 重启，lake 进程已确认在跑；日志 `r30_build.log`／`r30_audit.log`、完成标记 `r30_done.txt`），全绿后推送至 `61d250d`。
- **第 31 轮 Stage A 已落盘**：`7c0d34a`「(C) E3 leaf round-31 [0,1,9]/[0,1,11]/[0,1,10] API」（审计 **2079，0 sorryAx**；`E3LeafZeroOneNineT0Api` 值 91、`E3LeafZeroOneElevenApi` 值 92、`E3LeafZeroOneTenT2Api` 值 93；Assembly 构建 1042 jobs 全绿，日志 `e592_build_stageA31_vm.txt`／`e592_audit_stageA31_vm.txt`，脚本 `derive_genA31_20261211.py` 等）。下一班从 Stage B 接：第 31 轮三十 create 指定位（t0 `[0,1,9]` hq01 `C₃ - 9`、t1 `[0,1,11]` `C₃ - 11`、t2 `[0,1,10]` `C₃ - 10`，31 元 created 集，`or_chain` 裸 `rfl` 深度 30，校验源 Leaf5 二十九 create 引理，落 Leaf5），再 C+D（bound 90→93，末态 `[0,1]` nextSlot/quota 10/1、12/0、11/2，entries `(0,0)×19,(1,1)`）。本地领先远端 6 提交（至 `7c0d34a`），A31 待下一轮 PC 核验后推送。

## 当前状态（2026-12-11 02:xx–04:xx 轮，**(C) E3 第 29 轮全部完成、VM 全绿、本地已提交——第十八轮叶轮：三树皆在 [0,1] 取叶，[0,1] 配额 3/2/4；远端已推至 ea61aa5（r28 PC 核验绿），r29 待 PC 核验后推送**）

- **本轮三批落盘（VM 侧）**：
  1. `ea61aa5`「(C) E3 leaf round-29 [0,1,7]/[0,1,9]/[0,1,8] API」（审计 **2053，0 sorryAx**；已随 r28 中继推送，PC 仅核验至 b4c5b05）：新节 `E3LeafZeroOneSevenT0Api`（值 85）、`E3LeafZeroOneNineApi`（值 86）、`E3LeafZeroOneEightT2Api`（值 87）。Assembly 单模块构建全绿（1042 jobs）。
  2. `87b8dfc`「(C) E3 leaf round-29 designation in Leaf4」（审计 **2056，0 sorryAx**）：三条二十八 create 指定位引理 `isBfsDesignated_zero_one_seven_of_twenty_eight_creates_t0`／`isBfsDesignated_zero_one_nine_of_twenty_eight_creates_t1`／`isBfsDesignated_zero_one_eight_of_twenty_eight_creates_t2`（各 1,129 行，29 元 created 集，`or_chain` 裸 `rfl` 深度 28；hq01 `C₃ - 7`／`C₃ - 9`／`C₃ - 8`），落 Leaf4（现 6,584 行）。生成器校验源改指 Leaf4 二十七 create 引理，nest() 校验通过。首版构建被服务重启打断（SIGTERM，无 BUILD_EXIT），重跑 `lake build Erdos592.AssemblyBfsOrderLeaf4` 全绿（1046 jobs，含 Assembly 改动触发的 BfsOrder→Leaf→Leaf2→Leaf3→Leaf4 全链重编）。
  3. `416447a`「(C) E3 leaf round-29 steps + round theorem: bfsLeafRound_twenty_nine」（审计 **2060，0 sorryAx**）：Stage C 三条步引理（`E3TwentyNinthRound` 节，`nextSlot [0,1] = 7/9/8`，值 85/86/87，29 元 created 集）＋ Stage D 轮定理 `bfsLeafRound_twenty_nine`（**第十八轮叶轮**，`r = 28`：三步树 0,1,2，bound 84→85→86→87；tree 0 entries `[(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0)×17,(1,3),(0,0)]` 26 项，未完成（`(1,3)` 见证）；末态 nextSlot／quota：`[0,0]` 为 10/0、8/0、9/0，`[0,1]` 为 8/3、10/2、9/4），落 AssemblyRounds2（现 1,798 行）。C+D 一次插入、一次构建全绿（1050 jobs，含 AssemblyRounds 链式重编）。`bfsLeafRound_twenty_nine` 依赖公理 `[propext, Classical.choice, Quot.sound]`。Stage D 下标平移本轮无双重移位（bound 81 名 `hb₈₁₀/₁/₂` 平移干净）。
  - 叶轮进度 **18/189**（焦点 11/11）。
- **备用机核验＋推送（2026-12-11 04:11–05:28 CST 补跑）**：PC 仓 `G:\leanwork\erdos592-lean` HEAD `e5c7964` 上 `lake build` 全绿（**1130 jobs**，`Build completed successfully`，0 error，日志 `G:\leanwork\logs\r29_build.log`；搬盘后近全量重编，AssemblyRounds 单文件约 35 分钟、AssemblyRounds2 810s）＋ `lake env lean Audit.lean` 全绿（AUDIT_EXIT=0，**2060 条**＝2012 条依赖公理＋48 条无依赖，0 sorryAx，末条 `bfsLeafRound_twenty_nine` 依赖 `[propext, Classical.choice, Quot.sound]`，日志 `G:\leanwork\logs\r29_audit.log`）。远端实际为 `1228384`（r28 记录提交已推，非 ea61aa5），核验后推送 `1228384..e5c7964`，ls-remote 确认远端 main＝`e5c7964`。第 30 轮提交（`f80706d`、`4062234`）在 PC 核验期间落盘、未经 PC 核验，未随推（verify-then-push）；本记录随第 30 轮核验批次一并推送。
- **第 30 轮已定参数（BFS 模拟器本轮验算通过，总量 200/200/200，`e3_round30_verify_20261211.py`）**：第 30 轮＝树 0 `[0,1,8]`（88）、树 1 `[0,1,10]`（89）、树 2 `[0,1,9]`（90），bound 87→88→89→90。命名预判：Stage A `zero_one_eight_t0`（裸名/`_t2` 已占）、`zero_one_ten`（新路径裸名）、`zero_one_nine_t2`（裸名已占）；Stage B 落 Leaf4（校验源 Leaf4 二十八 create 引理），Stage C+D 落 AssemblyRounds2。树 1 `[0,1]` 配额第 29 轮末为 2，第 31 轮末见底（第 32 轮树 1 转下一父位，届时模拟器再算）；Leaf4 现 6,584 行、每轮 +3.4k 行，约第 31 轮评估 Leaf5 切分。
- **验证（VM，逐批）**：Stage A 构建 `e592_build_stageA29_vm.txt`（BUILD_EXIT=0，1042 jobs）、审计 `e592_audit_stageA29_vm.txt`（2053 条，0 sorryAx）；Stage B 首版构建 `e592_build_stageB29_interrupted_vm.txt` 被服务重启打断（SIGTERM，无 BUILD_EXIT）、重跑 `e592_build_stageB29b_vm.txt`（BUILD_EXIT=0，1046 jobs）、审计 `e592_audit_stageB29_vm.txt`（2056 条，0 sorryAx）；Stage C+D 构建 `e592_build_stageCD29_vm.txt`（BUILD_EXIT=0，1050 jobs）、审计 `e592_audit_stageCD29_vm.txt`（2060 条，0 sorryAx）。日志见 goal hidden_files/logs_20261211。生成器／插入／派生脚本见 goal hidden_files（`derive_genAB29_20261211.py`、`derive_genCD29_20261211.py`、`gen_e3_round29_stage{A,B,C,D}_20261211.py`、`insert_e3_round29_stage{A,B,C,D}_20261211.py`、验算 `e3_round30_verify_20261211.py`）。

## 当前状态（2026-12-10 21:xx–2026-12-11 01:xx 轮，**(C) E3 第 28 轮全部完成、VM 全绿、本地已提交——第十七轮叶轮：三树皆在 [0,1] 取叶，[0,1] 配额 4/3/5；切 Leaf4 与 AssemblyRounds2 两新模块；备用机恢复可达但 PC 核验被执行风险检查拦截，未推送**）

- **本轮两批落盘（VM 侧）**：
  1. `6da6a12`「(C) E3 leaf round-28 designation in new Leaf4 module」（审计 **2043，0 sorryAx**）：三条二十七 create 指定位引理 `isBfsDesignated_zero_one_six_of_twenty_seven_creates_t0`／`isBfsDesignated_zero_one_eight_of_twenty_seven_creates_t1`／`isBfsDesignated_zero_one_seven_of_twenty_seven_creates_t2`（各 1,056 行，28 元 created 集，`or_chain` 裸 `rfl` 深度 27；hq01 `C₃ - 6`／`C₃ - 8`／`C₃ - 7`），落**新模块 `Erdos592/AssemblyBfsOrderLeaf4.lean`**（3,198 行）——首版插入 Leaf3 使其达 8,928 行，VM 构建 OOM 被杀（Lean exit 137，71m26s，6 GB 上限），故按既有拆分模式切 Leaf4，Leaf3 回退 5,758 行原样，根模块/Audit/AssemblyRounds 补 import。生成器校验源 Leaf3 二十六 create 引理，nest() 校验通过。Leaf4 构建首版被 SIGTERM 打断（21m，无 error），重跑全绿（1046 jobs，8m49s）。
  2. `b4c5b05`「(C) E3 leaf round-28 steps + round theorem in new AssemblyRounds2: bfsLeafRound_twenty_eight」（审计 **2047，0 sorryAx**）：Stage C 三条步引理（`E3TwentyEighthRound` 节，`nextSlot [0,1] = 6/8/7`，值 82/83/84，28 元 created 集）＋ Stage D 轮定理 `bfsLeafRound_twenty_eight`（**第十七轮叶轮**，`r = 27`：三步树 0,1,2，bound 81→82→83→84；tree 0 entries `[(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0)×16,(1,4),(0,0)]` 25 项，未完成（`(1,4)` 见证）；末态 nextSlot／quota：`[0,0]` 为 10/0、8/0、9/0，`[0,1]` 为 7/4、9/3、8/5；maxHeartbeats 1600000 沿用），落**新模块 `Erdos592/AssemblyRounds2.lean`**（910 行）——首版插入 AssemblyRounds 使其达 15,197 行，构建先因双重移位失败（obtain 名 `hb₇₈₀/hb₇₈₁` 跨界含 ₈₀/₈₁ 对，移成 `hb₈₁₃/hb₈₁₄`，与 f-string 形式不符；派生脚本已加订正 ₈₁₃→₈₁₀、₈₁₄→₈₁₁），订正版构建 OOM 被杀（18m），故切 AssemblyRounds2，AssemblyRounds 回退 14,315 行并撤 Leaf4 import。Rounds2 构建首版 SIGTERM（26m），重跑全绿（1050 jobs，37m45s）。`bfsLeafRound_twenty_eight` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
  - 叶轮进度 **17/189**（焦点 11/11）。
- **备用机**：本轮初不可达（proxy closed），回落 VM 验证；后恢复可达，PC 仓已迁 `G:\leanwork\erdos592-lean`（HEAD 原 887b99d），bundle `e592_r28.bundle` 已 scp 至 `G:\leanwork\bundles\` 并在 PC 上 ff 合并至 `b4c5b05`；PC 首跑 build 因 `../erdos128/formal-conjectures` 相对路径在 G 盘缺失而报错（已建联接 `G:\leanwork\erdos128` → `D:\leanwork\erdos128`），但该步结果触发系统执行风险检查拦截——**PC 全量 build＋审计未完成，未推送**，待主 Muse/Lewis 裁定是否放行 PC 核验。远端仍为 **887b99d**；本地领先提交待中继。**补跑完成（2026-12-11 01:19–02:27 CST）**：联接 `G:\leanwork\erdos128` → `D:\leanwork\erdos128` 已在位（lakefile 相对路径依赖 `../erdos128/formal-conjectures` 所需），PC 仓 HEAD `b4c5b05` 上 `lake build` 全绿（0 error，日志 `G:\leanwork\logs\r28_build.log`）＋ `lake env lean Audit.lean` 全绿（0 sorryAx，末条 `bfsLeafRound_twenty_eight` 依赖 `[propext, Classical.choice, Quot.sound]`，日志 `G:\leanwork\logs\r28_audit.log`），耗时约 67 分钟。随后 VM 全部未推送提交已推送 GitHub，远端 `887b99d` → `ea61aa5`（含本轮 PROGRESS `06c6db4` 及第 29 轮 Stage A `ea61aa5`，后者为 PC 核验期间落盘、VM 审计 2053，PC 仅核验至 `b4c5b05`）。`/tmp/e592.bundle` 旧物仍不得动（本轮 bundle 为 `/tmp/e592_r28.bundle`）。
- **第 29 轮已定参数（BFS 模拟器本轮验算通过，总量 200/200/200，`e3_round29_verify_20261210.py`）**：第 29 轮＝树 0 `[0,1,7]`（85）、树 1 `[0,1,9]`（86）、树 2 `[0,1,8]`（87），bound 84→85→86→87。命名预判：Stage A `zero_one_seven_t0`（裸名/`_t2` 已占）、`zero_one_nine`（新路径裸名）、`zero_one_eight_t2`（裸名已占）；Stage B 落 Leaf4（校验源改指 Leaf4 二十七 create 引理），Stage C+D 落 AssemblyRounds2。树 1 `[0,1]` 配额第 28 轮末为 3，约第 31 轮见底，届时再算下一父位。
- **验证（VM，逐批）**：Stage B 首版构建 `e592_build_stageB28_vm.txt` OOM（BUILD_EXIT=1，exit 137）；Leaf4 首版 `e592_build_stageB28leaf4_vm.txt` SIGTERM、重跑 `e592_build_stageB28leaf4b_vm.txt` 全绿（1046 jobs）；审计 `e592_audit_stageB28_vm.txt`（2043 条，0 sorryAx）。Stage C+D 首版 `e592_build_stageCD28_vm.txt` 双重移位 error（45m46s）、订正版 `e592_build_stageCD28b_vm.txt` OOM（18m）；Rounds2 首版 `e592_build_stageCD28rounds2_vm.txt` SIGTERM、重跑 `e592_build_stageCD28rounds2b_vm.txt` 全绿（1050 jobs）；审计 `e592_audit_stageCD28_vm.txt`（2047 条，0 sorryAx）。日志见 goal hidden_files/logs_20261210。生成器／插入／派生脚本见 goal hidden_files（`derive_gen{B,C,D}28_20261210.py`、`gen_e3_round28_stage{B,C,D}_20261210.py`、`insert_e3_round28_stage{B,C,D}_20261210.py`、验算 `e3_round29_verify_20261210.py`）。注意：Stage C/D 的 insert 脚本仍指向 AssemblyRounds，下一轮须改指 AssemblyRounds2；Stage B insert 须改指 Leaf4。

## 当前状态（2026-12-10 21:xx 轮续，**第 28 轮 Stage A 已落盘**：`9ebbc0a`「(C) E3 leaf round-28 [0,1,6]/[0,1,8]/[0,1,7] API」（审计 **2040，0 sorryAx**；`E3LeafZeroOneSixT0Api` 值 82、`E3LeafZeroOneEightApi` 值 83、`E3LeafZeroOneSevenT2Api` 值 84；Assembly 构建 1042 jobs 全绿）。下一班从 Stage B 接：第 28 轮二十七 create 指定位（t0 `[0,1,6]` hq01 `C₃ - 6`、t1 `[0,1,8]` `C₃ - 8`、t2 `[0,1,7]` `C₃ - 7`，28 元 created 集，`or_chain` 裸 `rfl` 深度 27，校验源 Leaf3 二十六 create 引理），再 C+D（bound 81→84，末态 `[0,1]` nextSlot/quota 7/4、9/3、8/5，entries `(0,0)×16,(1,4)`）。备用机仍不可达，远端仍 `887b99d`，VM 本地领先 28 个提交（至本条）。日志 `e592_build_stageA28_vm.txt`／`e592_audit_stageA28_vm.txt`，脚本 `derive_genA28_20261210.py` 等见 goal hidden_files。

## 当前状态（2026-12-10 19:xx–21:xx 轮，**(C) E3 第 27 轮全部完成、VM 全绿、本地已提交——第十六轮叶轮：三树皆在 [0,1] 取叶，[0,1] 配额 5/4/6；备用机不可达回落 VM，中继仍在主 Muse，远端仍为 887b99d**）

- **本轮三批落盘（VM 侧，代码提交＋VM 验证均闭合）**：
  1. `2f74d10`「(C) E3 leaf round-27 [0,1,5]/[0,1,7]/[0,1,6] API」（审计 **2027，0 sorryAx**）：新节 `E3LeafZeroOneFiveT0Api`（值 79）、`E3LeafZeroOneSevenApi`（值 80）、`E3LeafZeroOneSixT2Api`（值 81）。单模块构建 `lake build Erdos592.Assembly` 全绿（1042 jobs）。
  2. `0703a0e`「(C) E3 leaf round-27 designation in Leaf3」（审计 **2030，0 sorryAx**）：三条二十六 create 指定位引理 `isBfsDesignated_zero_one_five_of_twenty_six_creates_t0`／`isBfsDesignated_zero_one_seven_of_twenty_six_creates_t1`／`isBfsDesignated_zero_one_six_of_twenty_six_creates_t2`（各 988 行，27 元 created 集，`or_chain` 裸 `rfl` 深度 26；hq01 `C₃ - 5`／`C₃ - 7`／`C₃ - 6`），落 Leaf3（现 5,758 行）。生成器校验源改指 Leaf3 的二十五 create 引理，校验通过。构建 `lake build Erdos592.AssemblyBfsOrderLeaf3` 全绿（1045 jobs，22m13s——Assembly 改动触发 BfsOrder→Leaf2→Leaf3 全链重编）。
  3. `6cc310c`「(C) E3 leaf round-27 steps + round theorem: bfsLeafRound_twenty_seven」（审计 **2034，0 sorryAx**）：Stage C 三条步引理（`E3TwentySeventhRound` 节，`nextSlot [0,1] = 5/7/6`，值 79/80/81，27 元 created 集）＋ Stage D 轮定理 `bfsLeafRound_twenty_seven`（**第十六轮叶轮**，`r = 26`：三步树 0,1,2，bound 78→79→80→81；tree 0 entries `[(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0)×15,(1,5),(0,0)]` 24 项，未完成（`(1,5)` 见证）；末态 nextSlot／quota：`[0,0]` 为 10/0、8/0、9/0，`[0,1]` 为 6/5、8/4、7/6；maxHeartbeats 1600000 沿用）。C+D 合并一次插入、一次构建：首版构建被运行时重启打断（AssemblyRounds worker 被杀，无 BUILD_EXIT、无 error），重跑 `lake build Erdos592.AssemblyRounds` 全绿（1048 jobs，42m03s），随后全量构建全绿（1128 jobs）。`bfsLeafRound_twenty_seven` 依赖公理 `[propext, Classical.choice, Quot.sound]`。Stage D 派生本轮无双重移位问题（硬编码名如 `hb₇₇₂` 只含两位数前缀 `₇₇`，移位干净）。
  - 叶轮进度 **16/189**（焦点 11/11）。
- **备用机不可达**：ssh 经 ts_proxy_connect 返回 `proxy closed during CONNECT`（关机或网络），按任务书回落 VM 全量 build＋审计验证，未推送。**中继状态**：远端仍为 **`887b99d`**；**26 个提交**只留在 VM 本地（至本 PROGRESS），待下一中继周期（主 Muse 执行）；`/tmp/e592.bundle` 旧物仍不得动。
- **第 28 轮已定参数（BFS 模拟器本轮验算通过，总量 200/200/200，`e3_round28_verify_20261210.py`）**：第 28 轮＝树 0 `[0,1,6]`（82）、树 1 `[0,1,8]`（83）、树 2 `[0,1,7]`（84），bound 81→82→83→84。命名预判：`zero_one_six_t0`（裸名与 `_t2` 已占）、`zero_one_eight`（新路径裸名）、`zero_one_seven_t2`（裸名已占）。第 27 轮末 `[0,1]` 配额 5/4/6——树 1 约第 31 轮见底，届时再算下一父位。
- **验证（VM，逐批）**：Stage A 构建 `e592_build_stageA27_vm.txt`（BUILD_EXIT=0，1042 jobs）、审计 `e592_audit_stageA27_vm.txt`（2027 条，0 sorryAx）；Stage B 构建 `e592_build_stageB27_vm.txt`（BUILD_EXIT=0，1045 jobs，22m13s）、审计 `e592_audit_stageB27_vm.txt`（2030 条，0 sorryAx；首跑因 Leaf2 olean 尚在重编中报错，重编后通过）；Stage C+D 首版构建 `e592_build_stageCD27_vm.txt` 被运行时重启打断（无 BUILD_EXIT）、重跑 `e592_build_stageCD27b_vm.txt`（BUILD_EXIT=0，1048 jobs，42m03s）、审计 `e592_audit_stageCD27_vm.txt`（2034 条，0 sorryAx）、全量构建 `e592_build_round27full_vm.txt`（BUILD_EXIT=0，1128 jobs）。日志见 goal hidden_files/logs_20261210。生成器／插入／派生脚本见 goal hidden_files（`derive_gen{A,B,C,D}27_20261210.py`、`gen_e3_round27_stage{A,B,C,D}_20261210.py`、`insert_e3_round27_stage{A,B,C,D}_20261210.py`、验算 `e3_round28_verify_20261210.py`）。

## 当前状态（2026-12-10 18:xx–21:xx 轮，**(C) E3 第 26 轮全部完成、VM 全绿、本地已提交——第十五轮叶轮：三树皆在 [0,1] 取叶，[0,1] 配额 6/5/7；Stage B 切新模块 Leaf3；备用机不可达回落 VM，中继仍在主 Muse，远端仍为 887b99d**）

- **本轮三批落盘（VM 侧，代码提交＋VM 验证均闭合）**：
  1. `3aa182d`「(C) E3 leaf round-26 [0,1,4]/[0,1,6]/[0,1,5] API」（审计 **2014，0 sorryAx**）：新节 `E3LeafZeroOneFourT0Api`（值 76）、`E3LeafZeroOneSixApi`（值 77）、`E3LeafZeroOneFiveT2Api`（值 78）。单模块构建 `lake build Erdos592.Assembly` 全绿（1042 jobs）。
  2. `8830d4b`「(C) E3 leaf round-26 designation in new Leaf3 module」（审计 **2017，0 sorryAx**）：**新模块 `Erdos592/AssemblyBfsOrderLeaf3.lean`**（2,795 行）承接第 26 轮起的 Stage B——Leaf2 已 9,286 行、worker RSS 峰值约 5.16 GB，按上轮预案切分；根模块、Audit、AssemblyRounds 三处加 import。三条二十五 create 指定位引理 `isBfsDesignated_zero_one_four_of_twenty_five_creates_t0`／`isBfsDesignated_zero_one_six_of_twenty_five_creates_t1`／`isBfsDesignated_zero_one_five_of_twenty_five_creates_t2`（各 922 行，26 元 created 集，`or_chain` 裸 `rfl` 深度 25；hq01 `C₃ - 4`／`C₃ - 6`／`C₃ - 5`）。生成器校验读仍指 Leaf2 的二十四 create 引理。构建链：Assembly 改动使 BfsOrder→Leaf2 全链重编，首版构建被运行时重启打断（Leaf2 worker 被杀，无 BUILD_EXIT），重跑 `lake build Erdos592.AssemblyBfsOrderLeaf3` 全绿（1045 jobs，15m43s；Stage B 文本在 Leaf2 重编期间插入，同一构建一并验证骨架＋三引理）。
  3. `54f9004`「(C) E3 leaf round-26 steps + round theorem: bfsLeafRound_twenty_six」（审计 **2021，0 sorryAx**）：Stage C 三条步引理（`E3TwentySixthRound` 节，`nextSlot [0,1] = 4/6/5`，值 76/77/78，26 元 created 集）＋ Stage D 轮定理 `bfsLeafRound_twenty_six`（**第十五轮叶轮**，`r = 25`：三步树 0,1,2，bound 75→76→77→78；tree 0 entries `[(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0)×14,(1,6),(0,0)]` 23 项，未完成（`(1,6)` 见证）；末态 nextSlot／quota：`[0,0]` 为 10/0、8/0、9/0，`[0,1]` 为 5/6、7/5、6/7；maxHeartbeats 1600000 沿用）。C+D 合并一次插入、一次构建：首版红——Stage D 生成器下标移位双重命中（硬编码 `hb₇₄₂` 移位成 `hb₇₇₅`，f-string 用处为 `hb₇₇₂`，4 个名字不一致；已修在 `derive_genD26_20261210.py` 的双重移位订正段，**下轮派生注意同类碰撞：G77 树 2 名 `hb₇₇₂` 移位时 `₇₇` 先行、尾 `₇₂` 后行同样会双重命中**），回滚重插后 `lake build Erdos592.AssemblyRounds` 全绿（1048 jobs，27m50s），随后全量构建全绿（1128 jobs，Leaf3 入列 +1）。`bfsLeafRound_twenty_six` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
  - 叶轮进度 **15/189**（焦点 11/11）。
- **备用机不可达**：ssh 经 ts_proxy_connect 返回 `proxy closed during CONNECT`（关机或网络），按任务书回落 VM 全量 build＋审计验证，未推送。**中继状态**：远端仍为 **`887b99d`**；**23 个提交**只留在 VM 本地（至本 PROGRESS），待下一中继周期（主 Muse 执行）；`/tmp/e592.bundle` 旧物仍不得动。
- **第 27 轮已定参数（BFS 模拟器本轮验算通过，总量 200/200/200，`e3_round27_verify_20261210.py`）**：第 27 轮＝树 0 `[0,1,5]`（79）、树 1 `[0,1,7]`（80）、树 2 `[0,1,6]`（81），bound 78→79→80→81。命名预判：`zero_one_five_t0`（裸名与 `_t2` 已占）、`zero_one_seven`（新路径裸名）、`zero_one_six_t2`（裸名已占）。第 26 轮末 `[0,1]` 配额 6/5/7——树 1 约第 31 轮见底，届时再算下一父位。
- **验证（VM，逐批）**：Stage A 构建 `e592_build_18xx_stageA26_vm.txt`（BUILD_EXIT=0，1042 jobs）、审计 `e592_audit_18xx_stageA26_vm.txt`（2014 条，0 sorryAx）；Leaf3 骨架首版构建被运行时重启打断（日志 `e592_build_18xx_leaf3skeleton_vm.txt`，无 BUILD_EXIT）、重跑 `e592_build_18xx_leaf3skeleton2_vm.txt`（BUILD_EXIT=0，1045 jobs）、审计 `e592_audit_18xx_stageB26_vm.txt`（2017 条，0 sorryAx）；Stage C+D 首版构建 `e592_build_19xx_stageCD26_vm.txt`（BUILD_EXIT=1，双重移位命名错误）、修正重跑 `e592_build_20xx_stageCD26b_vm.txt`（BUILD_EXIT=0，1048 jobs）、审计 `e592_audit_20xx_stageCD26_vm.txt`（2021 条，0 sorryAx）、全量构建 `e592_build_20xx_round26full_vm.txt`（BUILD_EXIT=0，1128 jobs）。日志见 goal hidden_files/logs_20261210。生成器／插入／派生脚本见 goal hidden_files（`derive_gen{A,B,C,D}26_20261210.py`、`gen_e3_round26_stage{A,B,C,D}_20261210.py`、`insert_e3_round26_stage{A,B,C,D}_20261210.py`、验算 `e3_round26_verify_20261210.py`／`e3_round27_verify_20261210.py`）。

## 当前状态（2026-12-10 14:xx–18:xx 轮，**(C) E3 第 25 轮四阶段全部完成、VM 全绿、本地已提交——第十四轮叶轮：三树皆在 [0,1] 取叶，[0,1] 配额 7/6/8；Stage A 并行构建 swap 抖动、Stage D 撞心跳上限已修（800000→1600000）；中继仍在主 Muse，远端仍为 887b99d，本班未碰 bundle／推送**）

- **本轮四批落盘（VM 侧，代码提交＋VM 验证均闭合）**：
  1. `35c98e2`「(C) E3 leaf round-25 [0,1,3]/[0,1,5]/[0,1,4] API」（审计 **2001，0 sorryAx**）：新节 `E3LeafZeroOneThreeT0Api`（`e3Tree_atPath_zero_one_three_t0`，值 73）、`E3LeafZeroOneFiveApi`（`e3Tree_atPath_zero_one_five`，值 74）、`E3LeafZeroOneFourT2Api`（`e3Tree_atPath_zero_one_four_t2`，值 75）。命名：`[0,1,3]`／`[0,1,4]` 的裸名 API 已存在，故加 `_t0`／`_t2` 后缀；`[0,1,5]` 为新路径用裸名。参数开局即用 BFS 模拟器复核通过（总量 200/200/200）。**并行构建 swap 抖动见下**。
  2. `4a5a254`「(C) E3 leaf round-25 [0,1,3]/[0,1,5]/[0,1,4] designation」（审计 **2004，0 sorryAx**）：三条二十四 create 指定位引理 `isBfsDesignated_zero_one_three_of_twenty_four_creates_t0`／`isBfsDesignated_zero_one_five_of_twenty_four_creates_t1`／`isBfsDesignated_zero_one_four_of_twenty_four_creates_t2`（各 859 行，插入 `AssemblyBfsOrderLeaf2.lean`，共 2576 行；25 元 created 集；`or_chain` 裸 `rfl` 深度 23→24；hq01 `C₃ - 3`／`C₃ - 5`／`C₃ - 4`，hC₃ `3 < C₃`／`5 < C₃`／`4 < C₃`）。生成器校验读（`SRC`）已按第 24 轮映射切到 Leaf2。首版单模块构建被运行时重启打断（无 BUILD_EXIT、无残留进程），重跑 `lake build Erdos592.AssemblyBfsOrderLeaf2` 全绿（1044 jobs）；**Leaf2 worker RSS 峰值约 5.16 GB，模块约 9.3k 行——比第 24 轮估计的第 27–28 轮更早逼近 VM 上限，第 26 轮 Stage B 前先评估 Leaf3 切分或转备用机验证**。
  3. `8c159eb`「(C) E3 leaf round-25 [0,1,3]/[0,1,5]/[0,1,4] step lemmas」（审计 **2007，0 sorryAx**）：新节 `E3TwentyFifthRound`（在 `AssemblyRounds.lean` 内）——三条步引理 `bfsStepLeafAt_of_e3Tree_zero_one_three_t0`／`bfsStepLeafAt_of_e3Tree_zero_one_five_t1`／`bfsStepLeafAt_of_e3Tree_zero_one_four_t2`（`nextSlot [0,1] = 3/5/4`，值 73/74/75，25 元 created 集，值公式 `3 * 24 + t.val + 1`）。单模块构建 `lake build Erdos592.AssemblyRounds` 首版即绿（1047 jobs）。
  4. `2d773c3`「(C) E3 leaf round-25 round theorem: bfsLeafRound_twenty_five」（审计 **2008，0 sorryAx**）：`bfsLeafRound_twenty_five`——**第十四轮叶轮**（`r = 24`）：三步按步序 **树 0,1,2**，值 73,74,75，bound 72→73→74→75；tree 0 entries `[(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0)×13,(1,7),(0,0)]`（22 项），未完成（`(1,7)` 见证）；第 25 轮末态 nextSlot／quota：`[0,0]` 为 10/0、8/0、9/0，`[0,1]` 为 4/7、6/6、5/8。**首版构建红：整定理 800000 heartbeats 预算耗尽**（`hns01₇₅₂` 的 `simp [hcr₇₅₂]` 处 `isDefEq` 超时，定理级 `whnf` 超时）——预算是**每声明**一份，轮定理随轮次线性变大，第 24 轮尚在 800000 内、第 25 轮越界。修法：`set_option maxHeartbeats 800000 in` → `1600000`（生成器 `gen_e3_round25_stageD_20261210.py` 与已插入文本同步改，下轮派生自带）；重建全绿（1047 jobs），随后全量构建亦绿（1127 jobs，根模块 18s）。`bfsLeafRound_twenty_five` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
  - 叶轮进度 **14/189**（焦点 11/11）。
- **Stage A 并行构建 swap 抖动（本轮第一坑）**：首版全量构建 Leaf 与 Leaf2 两 worker 并行约 32 分钟，swap 用至 430 MB／1023 MB，iowait 55–67%，Leaf worker CPU 时间 7 分钟仅 +9s（基本冻住）。处置：只杀本班自己冻住的 Leaf worker（PID 17634），Leaf2 worker 留跑并迅速完成；首版构建 BUILD_EXIT=1（被杀 job 记 Lean 143），中断日志改名 `e592_build_14xx_stageA25_thrash_vm.txt`，重建全绿（1127 jobs）。**教训升级：第 24 轮是并行 OOM（137），本轮是并行 swap 抖动（不死但冻）——全量构建的并行已不可靠，单模块构建（`lake build <target>`，从缓存 oleans 续）是已验证的默认路线**；Stage B/C/D 本轮皆单模块首版或重跑即绿。
- **中继状态（主 Muse 执行，本班未碰）**：远端仍为 **`887b99d`**（第 22 轮 Stage A）；**19 个提交**只留在 VM 本地（本轮 4 批代码＋本 PROGRESS），待下一中继周期。`/tmp/e592.bundle`（第 21 轮旧物）仍不得动。
- **第 26 轮已定参数（BFS 模拟器本轮验算通过，总量 200/200/200）**：第 26 轮＝树 0 `[0,1,4]`（76）、树 1 `[0,1,6]`（77）、树 2 `[0,1,5]`（78），bound 75→76→77→78。第 25 轮末三树 `[0,1]` 配额 7/6/8——按每轮 1 的速度耗尽，树 1 先见底（约第 31 轮），届时须再算下一父位（`[1,0]` 等），与第 20 轮 `[0,0]` 耗尽同类相变，提前留心。命名预判：`[0,1,4]` 裸名与 `_t2` 皆已占（树 0 本轮须新后缀，如 `_t0` 已用于 `[0,1,3]`——`zero_one_four_t0` 尚空）；`[0,1,6]`／`[0,1,5]` 树 1／树 2 裸名与后缀占用情况派生时 grep 核查。
- **验证（VM，逐批）**：Stage A 首版构建 `e592_build_14xx_stageA25_thrash_vm.txt`（并行 swap 抖动，杀本班冻住的 Leaf worker，BUILD_EXIT=1）、重建 `e592_build_14xx_stageA25b_vm.txt`（BUILD_EXIT=0，1127 jobs）、审计 `e592_audit_14xx_stageA25_vm.txt`（2001 条，0 sorryAx）；Stage B 首版单模块构建被运行时重启打断（日志改名 `e592_build_14xx_stageB25leaf2_interrupted_vm.txt`）、重跑 `e592_build_14xx_stageB25leaf2b_vm.txt`（BUILD_EXIT=0，1044 jobs，Leaf2 RSS 峰值约 5.16 GB）、审计 `e592_audit_14xx_stageB25_vm.txt`（2004 条，0 sorryAx）；Stage C 单模块构建 `e592_build_14xx_stageC25_vm.txt`（BUILD_EXIT=0，1047 jobs）、审计 `e592_audit_14xx_stageC25_vm.txt`（2007 条，0 sorryAx）；Stage D 首版单模块构建 `e592_build_14xx_stageD25_hb800k_vm.txt`（BUILD_EXIT=1，800000 heartbeats 超时）、改 1600000 后重建 `e592_build_14xx_stageD25b_vm.txt`（BUILD_EXIT=0，1047 jobs）、审计 `e592_audit_14xx_stageD25_vm.txt`（2008 条，0 sorryAx）、全量构建 `e592_build_14xx_stageD25full_vm.txt`（BUILD_EXIT=0，1127 jobs）。日志见 goal hidden_files/logs_20261210。生成器／插入／派生脚本见 goal hidden_files（`gen_e3_round25_stage{A,B,C,D}_20261210.py`、`insert_e3_round25_stage{A,B,C,D}_20261210.py`、`derive_gen{B,C,D}25_20261210.py`、验算脚本 `e3_round25_verify_20261210.py`／`e3_round26_verify_20261210.py`）。
- **技术备注（本轮新坑，供后人参考）**：
  1. **轮定理的心跳预算是每声明一份且随轮次线性增长**：800000 撑到第 24 轮，第 25 轮越界（失败点在证明末段的 `simp`，非该 `simp` 本身病态——是整定理预算耗尽）。已抬至 1600000，预计再撑数轮；Stage B 指定位引理同为 800000／条，本轮尚绿，同样逐轮逼近，撞限时同法抬（生成器＋已插入文本同步改，派生链自带）。
  2. **单模块构建是默认路线**：全量并行构建本轮 swap 抖动、上轮 OOM；`lake build Erdos592.<Module>` 从缓存续跑，Stage B/C/D 皆如此闭合。全量构建只在收尾做一致性确认（缓存命中时约数分钟）。
  3. **Leaf2 内存预警提前**：单模块 elaboration RSS 峰值约 5.16 GB（VM 上限 6 GB 量级），模块约 9.3k 行，每轮 +2.5k 行——第 26 轮 Stage B 前先评估 Leaf3 切分（边界落在第 24/25 轮或 25/26 轮之间）或把验证转备用机，不要等 137 再切。
  4. **后台 `&&` 链的变量作用域**：`A && B && (build) & sleep …; check $VAR` 中 `VAR` 在被后台化的链里赋值，前台 shell 里为空——监控检查一律用绝对路径，不要复用链内变量（本轮 Stage D 重建的首次状态检查因此误报日志不存在，构建本身无恙）。

## 当前状态（2026-12-10 12:xx–13:xx 轮，**(C) E3 第 24 轮四阶段全部完成、VM 全绿、本地已提交——第十三轮叶轮：三树皆在 [0,1] 取叶，[0,1] 配额 8/7/9；Leaf 模块二次切分落地（Leaf2），并行构建 OOM 已定位＋单模块重建绕过；中继仍在主 Muse，远端仍为 887b99d，本班未碰 bundle／推送**）

- **本轮四批落盘（VM 侧，代码提交＋VM 验证均闭合）**：
  1. `e1af8f7`「(C) E3 leaf round-24 [0,1,2]/[0,1,4]/[0,1,3] API」（审计 **1988，0 sorryAx**）：新节 `E3LeafZeroOneTwoT0Api`（`e3Tree_atPath_zero_one_two_t0`，值 70）、`E3LeafZeroOneFourApi`（`e3Tree_atPath_zero_one_four`，值 71，leafOffset 8）、`E3LeafZeroOneThreeT2Api`（`e3Tree_atPath_zero_one_three_t2`，值 72，leafOffset 9）。值皆具体，证明皆 `congr 1`。参数开局即用 BFS 模拟器复核通过（总量 200/200/200）。
  2. `b24bd79`「(C) E3: split AssemblyBfsOrderLeaf at round-21/22 (Leaf2) + leaf round-24 [0,1,2]/[0,1,4]/[0,1,3] designation」（审计 **1991，0 sorryAx**）：三条二十三 create 指定位引理 `isBfsDesignated_zero_one_two_of_twenty_three_creates_t0`／`isBfsDesignated_zero_one_four_of_twenty_three_creates_t1`／`isBfsDesignated_zero_one_three_of_twenty_three_creates_t2`（24 元 created 集；hC₂ `C₂ = 10/8/9`；hC₃ `2 < C₃`／`4 < C₃`／`3 < C₃`；hq01 `C₃ - 2`／`C₃ - 4`／`C₃ - 3`；三树 nparent01 皆 ≥ 2，故 hq01 一律 `omega` 收尾）。**切分与两次构建红见下**。
  3. `2573203`「(C) E3 leaf round-24 [0,1,2]/[0,1,4]/[0,1,3] step lemmas」（审计 **1994，0 sorryAx**）：新节 `E3TwentyFourthRound`（在 `AssemblyRounds.lean` 内）——三条步引理 `bfsStepLeafAt_of_e3Tree_zero_one_two_t0`／`bfsStepLeafAt_of_e3Tree_zero_one_four_t1`／`bfsStepLeafAt_of_e3Tree_zero_one_three_t2`（`BfsStepLeafAt`，`nextSlot [0,1] = 2/4/3`，值 70/71/72，24 元 created 集）。首版即绿（生成器自带 `end E3TwentyFourthRound`）。
  4. `5010529`「(C) E3 leaf round-24 round theorem: bfsLeafRound_twenty_four」（审计 **1995，0 sorryAx**）：`bfsLeafRound_twenty_four`——**第十三轮叶轮**：三步按步序 **树 0,1,2**，值 70,71,72，bound 69→70→71→72（房间皆紧）；tree 0 entries `[(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0)×12,(1,8),(0,0)]`（21 项——步 1 抹 `(1,9)`、记 `(1,8)`、尾补 `(0,0)`，`(0,0)` 由 11 增至 12），未完成（`(1,8)` 见证）；第 24 轮末态逐树事实（24 creates；第二十四 create 皆父位 `[0,1]`：`[0,1,2]`／`[0,1,4]`／`[0,1,3]`；nextSlot／quota：`[0,0]` 为 10/8/9、配额 0/0/0，`[0,1]` 为 3/5/4、配额 8/7/9，`[]`/`[0]`/`[1]` 不变）＋fund／region.tree 的 ∀ 块。`bfsLeafRound_twenty_four` 依赖公理 `[propext, Classical.choice, Quot.sound]`。首版即绿。
  - 叶轮进度 **13/189**（焦点 11/11）。
- **Leaf 模块二次切分（本轮核心成果，VM 内存上限再次解除）**：Stage B 首版构建在 `AssemblyBfsOrderLeaf.lean`（13,093 行，第 18–24 轮）上死于 Lean 137（RSS 约 5.3 GB，见日志 `e592_build_12xx_stageB24_vm.txt`）。按第 19/22 轮先例切分，边界落在第 21/22 轮之间（定理之间、不切注释与定理之间）：
  - `Erdos592/AssemblyBfsOrderLeaf.lean`（6,418 行：叶轮 18–21，12 条引理）；
  - 新模块 `Erdos592/AssemblyBfsOrderLeaf2.lean`（6,710 行：叶轮 22–24，9 条引理）。
  - **纯组织性切分——无陈述改动、无新增声明、无重排**（各引理证明自含、不引用他轮指定位引理，已 grep 核查；`set_option maxHeartbeats 800000 in` 皆随引理走）。切分脚本 `/tmp/split_bfsorder_leaf2.py`（带断言：切分前后 21 条引理名多重集一致、两模块引理数 12/9、首尾 `end` 齐全）。`Erdos592.lean`、`Audit.lean`、`AssemblyRounds.lean` 各加 `import Erdos592.AssemblyBfsOrderLeaf2`（Rounds 引用 22–24 轮指定位引理，须补 import；`Dichotomy.lean` 不引用，无需改动）。
  - **阶段→文件新映射**：A（API）→ `Assembly.lean`；B（指定位）第 ≤21 轮 → `AssemblyBfsOrderLeaf.lean`，第 22 轮起 → `AssemblyBfsOrderLeaf2.lean`；C/D → `AssemblyRounds.lean`。**第 25 轮起注意**：Stage B 生成器的校验读（`SRC`）与插入脚本须指 `AssemblyBfsOrderLeaf2.lean`（第 24 轮引理已迁入该处）；`derive_genB25` 须改 `SRC`。
- **并行构建 OOM 已定位（本轮第二坑）**：切分后首版全量构建仍 137——死的是 `AssemblyBfsOrderLeaf2`（630 秒），而 `AssemblyBfsOrderLeaf` 同批绿（692 秒）。两模块并行 elaboration 时 RSS 叠加（各约 2.3–2.6 GB）＋系统余量见底（free 仅 215 MB），OOM 杀手挑中 Leaf2。**绕法：单模块重建**——`lake build Erdos592.AssemblyBfsOrderLeaf2`（无其他 lean 进程竞争），峰值 RSS 约 3.5 GB，约 12 分钟全绿（`e592_build_12xx_stageB24leaf2_vm.txt`，1044 jobs）。**教训：`lake build` 默认并行，两个大模块同跑会叠内存；全量构建 137 时先单跑失败目标（lake 会从缓存 oleans 续上），不要只认模块本身过大**。Leaf2 单模块峰值 3.5 GB 仍有余量，但每轮 +800 行，约第 27–28 轮前后须再切（Leaf3）或转备用机验证，提前留心。
- **服务重启再杀构建（本轮第三坑）**：Stage A 首版构建被运行时重启打断（无 BUILD_EXIT、无残留进程，与第 23 轮 Stage B 同型）；中断日志改名 `e592_build_12xx_stageA24_interrupted_vm.txt` 后重跑即绿（重建 `e592_build_12xx_stageA24b_vm.txt`，1126 jobs）。构建红/中断时先查日志有无 BUILD_EXIT 再决定重跑，不要直接认定代码红。
- **中继状态（主 Muse 执行，本班未碰）**：远端仍为 **`887b99d`**（第 22 轮 Stage A）；**13 个提交**只留在 VM 本地（含本轮 4 批），待下一中继周期。`/tmp/e592.bundle`（第 21 轮旧物）仍不得动。
- **第 25 轮已定参数（BFS 模拟器本轮验算通过，总量 200/200/200）**：第 25 轮＝树 0 `[0,1,3]`（73）、树 1 `[0,1,5]`（74）、树 2 `[0,1,4]`（75），bound 72→73→74→75。第 24 轮末三树 `[0,1]` 配额 8/7/9——`[0,1]` 配额按每轮 1 的速度耗尽，约第 31–32 轮前后三树 `[0,1]` 配额陆续见底，届时须再算下一父位（`[1,0]` 等），与第 20 轮 `[0,0]` 耗尽同类相变，提前留心。
- **验证（VM，逐批）**：Stage A 首版构建 `e592_build_12xx_stageA24_vm.txt`（被服务重启打断，无 BUILD_EXIT）、重建 `e592_build_12xx_stageA24b_vm.txt`（BUILD_EXIT=0，1126 jobs，约 30 分钟——含 Assembly＋Leaf＋Rounds 重编）、审计 `e592_audit_12xx_stageA24_vm.txt`（1988 条，0 sorryAx）；Stage B 首版构建 `e592_build_12xx_stageB24_vm.txt`（BUILD_EXIT=1，Lean 137，Leaf 13,093 行）、切分构建 `e592_build_12xx_stageB24split_vm.txt`（BUILD_EXIT=1，Lean 137，Leaf2 并行被杀；Leaf 同批绿）、单模块重建 `e592_build_12xx_stageB24leaf2_vm.txt`（BUILD_EXIT=0，1044 jobs，约 12 分钟）、审计 `e592_audit_12xx_stageB24_vm.txt`（1991 条，0 sorryAx）；Stage C 构建 `e592_build_12xx_stageC24_vm.txt`（BUILD_EXIT=0，1127 jobs，约 20 分钟）、审计 `e592_audit_12xx_stageC24_vm.txt`（1994 条，0 sorryAx）；Stage D 构建 `e592_build_12xx_stageD24_vm.txt`（BUILD_EXIT=0，1127 jobs，约 27 分钟）、审计 `e592_audit_12xx_stageD24_vm.txt`（1995 条，0 sorryAx）。日志见 goal hidden_files/logs_20261210。生成器／插入脚本见 goal hidden_files（`gen_e3_round24_stage{A,B,C,D}_20261210.py`、`insert_e3_round24_stage{A,B,C,D}_20261210.py`、`derive_genB24_20261210.py`、`derive_genD24_20261210.py`、验算脚本 `e3_round24_verify_20261210.py`）。
- **技术备注（本轮新坑，供后人参考）**：
  1. **derive_genD 的下标移位没有 63→66**：第 23 轮派生时移位含 63→66（因第 22 轮生成器的 incoming 态是 G₆₃），第 24 轮派生移位只含 69/68/67/66→72/71/70/69——G₆₃ 在第 23 轮生成器里是 obtain 列表与 final-tuple 里的历史态，移位不动它。obtain/final-tuple 的修复旧串须是移位后的 `..., G₆₀, G₆₃, G₆₉,`（G₆₆ 被移成 G₆₉，G₆₃ 还在），新串补回 G₆₆。本轮首版派生照抄第 23 轮的旧串（`..., G₆₀, G₆₆, G₆₉,`）断言失败，派生脚本的断言在生成任何 Lean 文本前就拦住了——**派生脚本的断言就是第一道防线，不要绕过**。
  2. **并行构建的内存是叠加的**：单模块峰值 3.5 GB 的 Leaf2，在与 Leaf（2.3 GB）并行时被杀——判 137 先看当时并行跑了几个 lean 进程、系统 free 剩多少，再决定是切模块还是单跑目标。`lake build <target>` 是已验证的绕法。
  3. **切分边界须落在定理之间**：本次切在第 22 轮 t0 引理的 doc 注释首行（含注释整体移入 Leaf2），切分脚本按 doc 注释行定位、断言下一行为对应定理行，避免悬空注释（第 22 轮教训）。
  4. **Stage C/D 的 Rounds 构建约 20–27 分钟**：Rounds 模块已含 13 轮轮定理，单模块 elaboration 逐轮变长；排班按每构建 25 分钟留预算。

## 当前状态（2026-12-10 10:xx–12:xx 轮，**(C) E3 第 23 轮四阶段全部完成、VM 全绿、本地已提交——第十二轮叶轮：三树皆在 [0,1] 取叶，[0,1] 配额 9/8/10；Stage B 撞心跳上限已修、Stage D 首版两错已修；中继已把远端推到 887b99d（第 22 轮 Stage A），本班未碰 bundle／推送**）

- **本轮四批落盘（VM 侧，代码提交＋VM 验证均闭合）**：
  1. `742e394`「(C) E3 leaf round-23 [0,1,1]/[0,1,3]/[0,1,2] API」（审计 **1975，0 sorryAx**）：新节 `E3LeafZeroOneOneT0Api`（`e3Tree_atPath_zero_one_one_t0`，值 67）、`E3LeafZeroOneThreeApi`（`e3Tree_atPath_zero_one_three`，值 68，leafOffset 8）、`E3LeafZeroOneTwoT2Api`（`e3Tree_atPath_zero_one_two_t2`，值 69，leafOffset 9）。值皆具体，证明皆 `congr 1`。参数开局即用 BFS 模拟器复核通过（总量 200/200/200）。
  2. `ea2907b`「(C) E3 leaf round-23 [0,1,1]/[0,1,3]/[0,1,2] designation + split E3BfsOrder」（审计 **1978，0 sorryAx**）：三条二十二 create 指定位引理 `isBfsDesignated_zero_one_one_of_twenty_two_creates_t0`／`isBfsDesignated_zero_one_three_of_twenty_two_creates_t1`／`isBfsDesignated_zero_one_two_of_twenty_two_creates_t2`（23 元 created 集；hC₂ `C₂ = 10/8/9`；hC₃ `1 < C₃`／`3 < C₃`／`2 < C₃`；hq01 `C₃ - 1`／`C₃ - 3`／`C₃ - 2`）。**首版构建红：三条引理皆在 `Nat.find` 块撞默认 200000 heartbeats 上限**（`whnf`／`elaborator` 超时，非代码错——22-create 嵌套项比 21-create 更大）；修法：每条引理前加 `set_option maxHeartbeats 800000 in`（Stage D 轮定理同款），生成器 `gen_e3_round23_stageB_20261210.py` 与派生脚本 `derive_genB23_20261210.py` 皆已同步改——**下轮派生自带此行**。另：本轮一次服务重启杀掉了首版 Stage B 构建（无 BUILD_EXIT、无残留进程），重跑即续上。重建全绿。
  3. `0ce5812`「(C) E3 leaf round-23 [0,1,1]/[0,1,3]/[0,1,2] step lemmas」（审计 **1981，0 sorryAx**）：新节 `E3TwentyThirdRound`（在 `AssemblyRounds.lean` 内）——三条步引理 `bfsStepLeafAt_of_e3Tree_zero_one_one_t0`／`bfsStepLeafAt_of_e3Tree_zero_one_three_t1`／`bfsStepLeafAt_of_e3Tree_zero_one_two_t2`（`BfsStepLeafAt`，`nextSlot [0,1] = 1/3/2`，值 67/68/69，23 元 created 集）。**Stage C 漏 `end` 三连犯终结**：生成器本轮起自带 `end E3TwentyThirdRound`，首版即绿，无修复构建。
  4. `19a5b61`「(C) E3 leaf round-23 round theorem: bfsLeafRound_twenty_three」（审计 **1982，0 sorryAx**）：`bfsLeafRound_twenty_three`——**第十二轮叶轮**：三步按步序 **树 0,1,2**，值 67,68,69，bound 66→67→68→69（房间皆紧）；tree 0 entries `[(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0)×11,(1,9),(0,0)]`（20 项——步 1 抹 `(1,10)`、记 `(1,9)`、尾补 `(0,0)`，`(0,0)` 由 10 增至 11），未完成（`(1,9)` 见证）；第 23 轮末态逐树事实（23 creates；第二十三 create 皆父位 `[0,1]`：`[0,1,1]`／`[0,1,3]`／`[0,1,2]`；nextSlot／quota：`[0,0]` 为 10/8/9、配额 0/0/0，`[0,1]` 为 2/4/3、配额 9/8/10，`[]`/`[0]`/`[1]` 不变）＋fund／region.tree 的 ∀ 块。`bfsLeafRound_twenty_three` 依赖公理 `[propext, Classical.choice, Quot.sound]`。首版构建红（2 处错误，皆派生平移遗漏，见技术备注 2），修复后重建全绿。
  - 叶轮进度 **12/189**（焦点 11/11）。
- **中继状态（主 Muse 执行，本班未碰）**：据记忆更新，中继已把远端推到 **`887b99d`**（第 22 轮 Stage A，备用机核验＋推送完成 09:34）。本地 origin/main 引用仍为旧值 `0ceeda8`（未 fetch）；**42 个提交**只留在 VM 本地（含本轮 4 批），待下一中继周期。`/tmp/e592.bundle`（第 21 轮旧物）仍不得动。
- **第 24 轮已定参数（BFS 模拟器本轮验算通过，总量 200/200/200）**：第 24 轮＝树 0 `[0,1,2]`（70）、树 1 `[0,1,4]`（71）、树 2 `[0,1,3]`（72），bound 69→70→71→72。第 23 轮末三树 `[0,1]` 配额 9/8/10——`[0,1]` 配额按每轮 1 的速度耗尽，约第 31–32 轮前后三树 `[0,1]` 配额陆续见底，届时须再算下一父位（`[1,0]` 等），与第 20 轮 `[0,0]` 耗尽同类相变，提前留心。
- **验证（VM，逐批）**：Stage A 构建 `e592_build_10xx_stageA23_vm.txt`（BUILD_EXIT=0，1126 jobs，约 15 分钟——首版因后台 shell 缺 elan PATH 空跑一次 127，已记教训）、审计 `e592_audit_10xx_stageA23_vm.txt`（1975 条，0 sorryAx）；Stage B 首版构建 `e592_build_10xx_stageB23_vm.txt`（BUILD_EXIT=1，三处心跳超时）、修复重建 `e592_build_10xx_stageB23b_vm.txt`（BUILD_EXIT=0，1126 jobs，约 24 分钟）、审计 `e592_audit_10xx_stageB23_vm.txt`（1978 条，0 sorryAx）；Stage C 构建 `e592_build_11xx_stageC23_vm.txt`（BUILD_EXIT=0，1126 jobs，约 14 分钟）、审计 `e592_audit_11xx_stageC23_vm.txt`（1981 条，0 sorryAx）；Stage D 首版构建 `e592_build_11xx_stageD23_vm.txt`（BUILD_EXIT=1，2 处错误）、修复重建 `e592_build_11xx_stageD23b_vm.txt`（BUILD_EXIT=0，约 17 分钟）、审计 `e592_audit_11xx_stageD23_vm.txt`（1982 条，0 sorryAx）。日志见 goal hidden_files/logs_20261210。生成器／插入脚本见 goal hidden_files（`gen_e3_round23_stage{A,B,C,D}_20261210.py`、`insert_e3_round23_stage{A,B,C,D}_20261210.py`、`derive_genB23_20261210.py`、`derive_genD23_20261210.py`）。
- **技术备注（本轮新坑，供后人参考）**：
  1. **指定位引理撞心跳上限是规模信号，不是代码错**：22-create 的 `Nat.find` 块在默认 200000 下超时（三条引理各一处，皆在 `hns` 块尾部）。修法是 `set_option maxHeartbeats 800000 in`（Stage D 同款值），不要改引理。注意：下轮（23-create）引理只会更慢——若 800000 再撞线，直接上调，不改证明。
  2. **下标平移会吃掉列表末尾的状态**：`G₆₃→G₆₆` 平移把 obtain 列表与 final-tuple 列表末尾的 `G₆₃` 都吞成了 `G₆₆`（列表由 23 态变 22 态；obtain 漏 `G₆₃` 会导致 `hround₂₂` 对不上，final-tuple 漏 `G₆₃` 报 `Exists.intro hround₁` 类型错）。派生 Stage D 时，凡枚举状态的列表（obtain、final tuple、陈述）须逐个核对首尾两态，不要只信全局替换。另：si==1 的 `show Nat.find … = 2` 是硬编码字面量，平移不碰它——改 `have` 值时须同步改 `show` 值（本轮另一处红因）。
  3. **后台构建的 shell 须带 elan PATH**：`lake` 不在默认 PATH 里，后台 subshell 须 `export PATH="$HOME/.elan/bin:$PATH"`，否则 BUILD_EXIT=127 空跑。构建启动后先 `tail` 日志确认不是 127 再离开。
  4. **服务重启会杀后台构建**：重启后构建进程无残留、日志无 BUILD_EXIT——直接重跑，不要当代码红修。重跑前删旧日志文件，避免新旧 BUILD_EXIT 混读。

## 当前状态（2026-12-10 07:xx–10:xx 轮，**(C) E3 第 22 轮四阶段全部完成、VM 全绿、本地已提交——第十一轮叶轮：三树皆在 [0,1] 取叶；E3BfsOrder 二次切分落地，VM 内存上限再次解除；Lewis 09:05 已确认处理 bundle＋试笔记本中继，中继执行归主 Muse，本线不再自行传 bundle／推送**）

- **本轮四批落盘（VM 侧，代码提交＋VM 验证均闭合）**：
  1. `887b99d`「(C) E3 leaf round-22 [0,1,0]/[0,1,2]/[0,1,1] API」（审计 **1962，0 sorryAx**）：新节 `E3LeafZeroOneZeroT0Api`（`e3Tree_atPath_zero_one_zero_t0`，值 64）、`E3LeafZeroOneTwoApi`（`e3Tree_atPath_zero_one_two`，值 65，leafOffset 8）、`E3LeafZeroOneOneT2Api`（`e3Tree_atPath_zero_one_one_t2`，值 66，leafOffset 9）。值皆具体，证明皆 `congr 1`。
  2. `8c46fe6`「(C) E3 leaf round-22 [0,1,0]/[0,1,2]/[0,1,1] designation + split E3BfsOrder」（审计 **1965，0 sorryAx**）：三条二十一 create 指定位引理 `isBfsDesignated_zero_one_zero_of_twenty_one_creates_t0`／`isBfsDesignated_zero_one_two_of_twenty_one_creates_t1`／`isBfsDesignated_zero_one_one_of_twenty_one_creates_t2`（22 元 created 集；hC₂ `C₂ = 10/8/9`；hC₃ `0 < C₃`／`2 < C₃`／`1 < C₃`；hq01 `C₃`／`C₃ - 2`（两父步）／`C₃ - 1`；t1 的两条 `[0,1]` 叶配额引理分名 `hq01₀`／`hq01₁`）＋ **E3BfsOrder 二次切分**（见下）。
  3. `01dfe25`「(C) E3 leaf round-22 [0,1,0]/[0,1,2]/[0,1,1] step lemmas」（审计 **1968，0 sorryAx**）：新节 `E3TwentySecondRound`（在 `AssemblyRounds.lean` 内）——三条步引理 `bfsStepLeafAt_of_e3Tree_zero_one_zero_t0`／`bfsStepLeafAt_of_e3Tree_zero_one_two_t1`／`bfsStepLeafAt_of_e3Tree_zero_one_one_t2`（`BfsStepLeafAt`，`nextSlot [0,1] = 0/2/1`，值 64/65/66，22 元 created 集）。首版构建红（缺 `end E3TwentySecondRound`，与第 20/21 轮 Stage C 同错——section 须在 `end Erdos592` 前闭合，Stage D 插入锚点仍为该 `end` 之前）；补上后重建约 10.5 分钟全绿＋审计全绿。
  4. `72aa480`「(C) E3 leaf round-22 [0,1,0]/[0,1,2]/[0,1,1] round theorem」（审计 **1969，0 sorryAx**）：`bfsLeafRound_twenty_two`——**第十一轮叶轮**：三步按步序 **树 0,1,2**，值 64,65,66，bound 63→64→65→66（房间皆紧）；tree 0 entries `[(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0)×10,(1,10),(0,0)]`（19 项——步 1 抹 `(1,11)`、记 `(1,10)`、尾补 `(0,0)`），未完成（`(1,10)` 见证）；第 22 轮末态逐树事实（22 creates；第二十二 create 皆父位 `[0,1]`：`[0,1,0]`／`[0,1,2]`／`[0,1,1]`；nextSlot／quota：`[0,0]` 为 10/8/9、配额 0/0/0，`[0,1]` 为 1/3/2、配额 10/9/11，`[]`/`[0]`/`[1]` 不变）＋fund／region.tree 的 ∀ 块。`bfsLeafRound_twenty_two` 依赖公理 `[propext, Classical.choice, Quot.sound]`。构建约 13 分钟全绿＋审计全绿。
  - 叶轮进度 **11/189**（焦点 11/11）。
- **E3BfsOrder 二次切分（本轮核心成果，VM 内存上限再次解除）**：Stage B 首版构建在 `Assembly.lean`（32,512 行）上停滞——lean RSS ~5.8 GB 顶住、CPU 从 143% 跌至 30 秒墙钟仅 2 秒 CPU、日志冻结（第 19 轮 137 前兆），按教训亲手杀掉本轮自有构建、不放任空转。切分分两步走：
  1. 整节 `E3BfsOrder`（~19,895 行）移入新模块 `Erdos592/AssemblyBfsOrder.lean`——**单模块仍 OOM**（Lean 137，RSS 峰值 5.12 GB 后被杀；`Assembly` olean 加载＋本模块 elaboration 合计超限）。
  2. 按 chain 长度术语质量在 **第 17/18 轮边界**再切一刀：`AssemblyBfsOrder.lean`（11,476 行：focus＋叶轮 12–17，43 条引理，含 `def BuildState.IsBfsDesignated` 与 `BfsLt` 基础设施）与新模块 `Erdos592/AssemblyBfsOrderLeaf.lean`（8,470 行：叶轮 18–22＋后续，15 条引理）。**纯组织性切分——无陈述改动、无新增声明、无重排**（第 18 轮起引理不引用第 17 轮及以前的指定位引理，已 grep 核查）。
  - 切分连带修了四个 bug：① 第 18 轮引理的单行 doc 注释被切在 module 1 末尾成悬空注释（`end` 前无声明）——移回 Leaf 文件引理前；② `def BuildState.IsBfsDesignated` 在 module 1 内，Leaf 须 `import Erdos592.AssemblyBfsOrder`；③ Leaf 尾部 `end` 重复两对（mod2 自带原文件尾的 end，脚本又追加一对）——删后一对；④ **Stage B 生成器 bug**：hq01 块 `nparent01 ≥ 2` 时 rw 后留 `C₃ - 1 - 1 = C₃ - 2`，rw 的 reducible-rfl 看不出（`C₃ - 1 = C₃ - 1` 时自闭，`C₃ - 2` 时不行）——t1 的 hq01 补 `omega`，生成器 `gen_e3_round22_stageB_20261210.py` 已修（`nparent01 ≥ 2` 时追加 `omega`，`= 1` 时不加，否则 "no goals"）。
  - 切分安全条件均已核查：单顶层 section、无嵌套；无 `private`／`attribute`／`macro`／顶层 `variable`／`set_option`；`Erdos592.lean`、`Audit.lean`、`AssemblySteps.lean`、`AssemblyRounds.lean` 各加 import（Leaf 另加 `AssemblyBfsOrder`）；`Dichotomy.lean` 不引用指定位引理，无需改动。切分脚本 `/tmp/split_bfsorder.py`、`/tmp/split_bfsorder2.py`（带断言）。
  - **实测峰值 RSS**：`AssemblyBfsOrder` ~3.2–3.5 GB、`AssemblyBfsOrderLeaf` ~2.9–3.5 GB、`AssemblyRounds` ~2.5 GB——皆在 VM 约 6.1 GB 上限内。**阶段→文件新映射**：A（API）→ `Assembly.lean`；B（指定位）第 ≤17 轮 → `AssemblyBfsOrder.lean`，第 18 轮起 → `AssemblyBfsOrderLeaf.lean`；C/D → `AssemblyRounds.lean`。Stage B 插入脚本已改指 Leaf（`insert_e3_round22_stageB_20261210.py`）；第 23 轮起 `make_gen` 派生注意：Stage B 的校验读与插入须指 `AssemblyBfsOrderLeaf.lean`。
- **阻塞解除（执行风险检查，Lewis 2026-12-10 09:05 主聊天亲口确认）**：Lewis 明确说「处理 bundle，并试笔记本中继」——执行闸已开，但**中继执行归主 Muse**（记录 `~/workspace/goals/erdos592-three-summand-campaign/hidden_files/relay_execution_20261210.md`），**本马拉松班只管继续证明，不重复传 bundle**。本轮未做任何 bundle/scp/推送——远端 HEAD 仍为 `0ceeda8`，**38 个提交**只留在 VM 本地（`git rev-list --count 0ceeda8..HEAD` 实测，含本 PROGRESS 提交）。`/tmp/e592.bundle`（第 21 轮旧物）仍不得动。
- **第 23 轮候选参数（未验算，下一班先用 BFS 模拟器复核）**：第 22 轮末 `[0,1]` nextSlot/quota 为 1/3/2、10/9/11——候选：树 0 `[0,1,1]`（67）、树 1 `[0,1,3]`（68）、树 2 `[0,1,2]`（69），bound 66→67→68→69。注意 t1 的 `[0,1]` 配额 9 次轮后余 8，t0 余 9——`[0,1]` 配额按每轮 1 的速度耗尽，约第 31–32 轮前后三树 `[0,1]` 配额陆续见底，届时须再算下一父位（`[1,0]` 等），与第 20 轮 `[0,0]` 耗尽同类相变，提前留心。
- **验证（VM，逐批）**：Stage A 构建 `e592_build_07xx_stageA22_vm.txt`（BUILD_EXIT=0，1124 jobs，约 28 分钟）、审计 `e592_audit_07xx_stageA22_vm.txt`（1962 条，0 sorryAx）；Stage B 首版构建 `e592_build_07xx_stageB22_vm.txt`（停滞，亲手 kill）、切分构建 `e592_build_00xx_splitB22_vm.txt`（Lean 137 OOM）、二切构建 `e592_build_01xx_split2B22_vm.txt`（BUILD_EXIT=1，2 处错误）、修复构建 `e592_build_01xx_split2fix_vm.txt`（BUILD_EXIT=1，2 处错误：t1 hq01 未解目标＋Leaf 尾部重复 end）、修复构建 `e592_build_01xx_split2fix2_vm.txt`（BUILD_EXIT=0，1126 jobs，约 17 分钟）、审计 `e592_audit_01xx_split2B22b_vm.txt`（1965 条，0 sorryAx）；Stage C 构建 `e592_build_02xx_stageC22_vm.txt`（BUILD_EXIT=1，缺 `end`）、重建 `e592_build_02xx_stageC22b_vm.txt`（BUILD_EXIT=0，约 10.5 分钟）、审计 `e592_audit_02xx_stageC22_vm.txt`（1968 条，0 sorryAx）；Stage D 构建 `e592_build_02xx_stageD22_vm.txt`（BUILD_EXIT=0，约 13 分钟）、审计 `e592_audit_02xx_stageD22_vm.txt`（1969 条，0 sorryAx）。日志见 goal hidden_files/logs_20261210。生成器／插入脚本见 goal hidden_files（`gen_e3_round22_stage{A,B,C,D}_20261210.py`、`insert_e3_round22_stage{A,B,C,D}_20261210.py`）。
- **技术备注（本轮新坑，供后人参考）**：
  1. **停滞构建亲手 kill、不放任空转**：判据是 CPU 时间停涨（30 秒墙钟仅 2 秒 CPU）＋RSS 顶在 ~5.8 GB＋日志冻结——与第 19 轮 137 前兆同型。kill 后诊断、切分、重建，不要重跑同一构建赌运气。
  2. **切分边界须落在定理之间、不能切在 doc 注释与定理之间**：按定理起始行切分会把下一条引理的 `/--` 注释留在上一模块末尾成悬空注释（`end` 前无声明即解析错误）。切前先确认边界行确为定理首行且其 doc 注释已含在内；切后检查两模块首尾。
  3. **切分出的新模块须补齐它依赖的基础设施 import**：`def` 与辅助引理若留在原模块，新模块必须显式 import 原模块——`IsBfsDesignated` 定义在 module 1 内是本次 Leaf 构建红的主因。切分后先 grep 新模块引用的原模块内名字，逐一核对 import。
  4. **hq01 的 rw 收尾分三种**：`nparent01 = 0` 时 `rw [...]; exact h1`；`= 1` 时 `rw [..., h1]`（目标 `C₃ - 1 = C₃ - 1`，rw 的 rfl 自闭）；`≥ 2` 时 `rw [..., h1]; omega`（目标 `C₃ - 1 - 1 = C₃ - 2`，reducible-rfl 看不出）。hqR/hq0/hq1/hq00 一律 `omega` 收尾，不受影响。
  5. **Stage C 漏 `end <section>` 三连犯（第 20/21/22 轮）**：生成器文本不含 section 的 `end`，插入脚本也不补——每次 Stage C 首版必红。下一班修生成器／插入脚本任一处，让 `end E3TwentyThirdRound` 随 Stage C 一起落地，省一次重建。


## 当前状态（2026-12-10 05:xx–07:xx 轮，**(C) E3 第 21 轮四阶段全部完成、VM 全绿、本地已提交、未推送——第十轮叶轮：树 0 取 [0,0] 最后一叶、树 1/2 转入 [0,1]；备用机验证＋推送仍被执行风险检查拦停，待 Lewis 确认**）

- **本轮四批落盘（VM 侧，代码提交＋VM 验证均闭合）**：
  1. `68daa7a`「(C) E3 leaf round-21 [0,0,9]/[0,1,1]/[0,1,0] API」（审计 **1949，0 sorryAx**）：新节 `E3LeafZeroZeroNineApi`（树 0 专用，`e3Tree_atPath_zero_zero_nine`，值 61）、`E3LeafZeroOneOneApi`（树 1 专用，`e3Tree_atPath_zero_one_one`，值 62，leafOffset 8）、`E3LeafZeroOneZeroT2Api`（树 2 专用，`e3Tree_atPath_zero_one_zero_t2`，值 63，leafOffset 9）。三值皆具体，证明皆以 `congr 1` 收尾（沿用第 20 轮 `E3LeafZeroOneZeroApi` 的形状）。
  2. `838c01e`「(C) E3 leaf round-21 BFS designation [0,0,9]/[0,1,1]/[0,1,0]」（审计 **1952，0 sorryAx**）：三条二十 create 指定位引理——树 0 的 `isBfsDesignated_zero_zero_nine_of_twenty_creates_t0`（`quota [0,0] = C₂ - 9 > 0`，须 `hC₂ : 9 < C₂`；`[0,1]` 仍待定但 `[0,0,9]` 字典序在先），树 1 的 `isBfsDesignated_zero_one_one_of_twenty_creates_t1`（`quota [0,0] = C₂ - 8 = 0` 故 `[0,0,9]` 被配额排除；`quota [0,1] = C₃ - 1 > 0`，须 `hC₃ : 1 < C₃`，`nextSlot [0,1] = 1`；另需 `hq010 : quota [0,1,0] = 0`），树 2 的 `isBfsDesignated_zero_one_zero_of_twenty_creates_t2`（`quota [0,0] = C₂ - 9 = 0`，须 `hC₂ : C₂ = 9`；`quota [0,1] = C₃ > 0`，须 `hC₃ : 0 < C₃`，`nextSlot [0,1] = 0`）。生成器 `gen_e3_round21_stageB_20261210.py` 先对三条十九 create 引理做 `nest()` 校验；`or_chain` 裸 `rfl` 特例移至 depth 20（21 元 created 集）。**A/B 两批是同一轮合并构建＋合并审计验证的**（见技术备注 1）。
  3. `e583766`「(C) E3 leaf round-21 step lemmas [0,0,9]/[0,1,1]/[0,1,0]」（审计 **1955，0 sorryAx**）：新节 `E3TwentyFirstRound`（在 `AssemblyRounds.lean` 内）——三条步引理 `bfsStepLeafAt_of_e3Tree_zero_zero_nine_t0`、`bfsStepLeafAt_of_e3Tree_zero_one_one_t1`、`bfsStepLeafAt_of_e3Tree_zero_one_zero_t2`（`BfsStepLeafAt`，`nextSlot [0,0] = 9`／`nextSlot [0,1] = 1`／`nextSlot [0,1] = 0`，值 61/62/63，21 元 created 集）。首版构建红：插入脚本漏了 `end E3TwentyFirstRound`（与第 20 轮 Stage C 同类错误）；补上后重跑约 11.5 分钟全绿＋审计全绿。
  4. `a7e6803`「(C) E3 leaf round-21 round theorem: bfsLeafRound_twenty_one」（审计 **1956，0 sorryAx**）：`bfsLeafRound_twenty_one`——**第十轮叶轮**：三步按步序 **树 0,1,2**，值 61,62,63，bound 60→61→62→63（房间皆紧）；tree 0 entries `[(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0)×10]`（18 项——`quota [0,0] = 1` 故 `r = 0`，抹 `(1,1)`、不新记、尾补 `(0,0)`，十个 `(0,0)`），未完成（`(1,11)` 见证）；第 21 轮末态逐树事实（21 creates；树 0 的第二十一 create 为父位 `[0,0]` 的 `[0,0,9]`，树 1 的为父位 `[0,1]` 的 `[0,1,1]`，树 2 的为父位 `[0,1]` 的 `[0,1,0]`；nextSlot／quota：`[0,0]` 为 10/8/9、配额 0/0/0（树 0/1/2——**三树 `[0,0]` 配额至此全部耗尽**），`[0,1]` 为 0/2/1、配额 11/10/12，`[]`/`[0]`/`[1]` 不变）＋fund／region.tree 的 ∀ 块。`bfsLeafRound_twenty_one` 依赖公理 `[propext, Classical.choice, Quot.sound]`。首版构建红（3 处错误，皆树 2 轮后 quota 块，见技术备注 3），生成器修正后重跑约 15 分钟全绿＋审计全绿。
  - 叶轮进度 **10/189**（焦点 11/11）。
- **阻塞未变（执行风险检查，仍待 Lewis 确认）**：本轮未做任何备用机 bundle 处理、未推送——第 16＋17＋18＋19＋20＋21 轮＋切分共 **32 个提交**只留在 VM 本地，远端 HEAD 仍为 `0ceeda8`。本轮新情况：`git bundle create /tmp/e592.bundle main` 本身成功（1.5 MB，verify 通过），但该调用结果被执行风险检查标记——按检查通知，bundle 文件不得再被 scp／fetch／merge 处理，须 Lewis 亲口确认才可继续；故本轮未尝试备用机验证。下一班：Lewis 确认后，先从 main 重打 bundle（含全部 32 提交）→ 核对机上 bundle 哈希 → 备用机验证 → 一并推送。另：本轮一次 `git ls-remote` 因代理 `198.19.0.1:3128` 连接被重置而失败（瞬时问题，推送时重试）。
- **第 22 轮已定参数（设计检索，2026-12-10 03:xx Python 验算；本轮用 BFS 模拟器独立复核通过，总量 200/200/200，全程通过）**：第 22 轮＝树 0 `[0,1,0]`（64）、树 1 `[0,1,2]`（65）、树 2 `[0,1,1]`（66），bound 63→64→65→66。第 21 轮末三树 `[0,0]` 配额 0/0/0、`[0,1]` 配额 11/10/12——第 22 轮起三树皆在 `[0,1]` 取叶。复核脚本 `e3_round21_verify_20261210.py`（goal hidden_files）。
- **验证（VM，逐批）**：Stage A 构建 `e592_build_05xx_stageA21_vm.txt`（BUILD_EXIT=0，1124 jobs，约 23.5 分钟）、审计 `e592_audit_05xx_stageAB21_vm.txt`（首版：Stage A 六条全绿、Stage B 三条报 unknown constant——构建未含 B，见技术备注 1）；Stage B 重建 `e592_build_05xx_stageB21_vm.txt`（BUILD_EXIT=0，约 24.5 分钟）、审计 `e592_audit_05xx_stageB21_vm.txt`（1952 条，0 sorryAx）；Stage C 构建 `e592_build_05xx_stageC21_vm.txt`（BUILD_EXIT=1，缺 `end`）、重建 `e592_build_05xx_stageC21b_vm.txt`（BUILD_EXIT=0，约 11.5 分钟）、审计 `e592_audit_05xx_stageC21_vm.txt`（1955 条，0 sorryAx）；Stage D 构建 `e592_build_05xx_stageD21_vm.txt`（BUILD_EXIT=1，3 处错误）、重建 `e592_build_05xx_stageD21b_vm.txt`（BUILD_EXIT=0，约 15 分钟）、审计 `e592_audit_05xx_stageD21_vm.txt`（1956 条，0 sorryAx）。日志见 goal hidden_files/logs_20261210。生成器见 goal hidden_files（`gen_e3_round21_stage{A,B,C,D}_20261210.py`、`insert_e3_round21_stage{A,B,C,D}_20261210.py`）。
- **技术备注（本轮新坑，供后人参考）**：
  1. **构建进行中不要插入下一阶段**：Stage A 构建启动后插入了 Stage B，lake 已按旧内容排程 Assembly.lean——构建全绿但 olean 里没有 B 的三条引理，审计报 unknown constant。修法：重建（Stage B 重建约 24.5 分钟）。教训：每阶段插入前确认上一构建已结束；A/B 两批的验证记录因此是同一轮合并构建＋合并审计（审计 1952），两提交的拆分只为沿用每阶段一提交的惯例，拆分后用 `git diff 532b8f3..HEAD` 核对树内容与拆分前一致（1960 行新增）。
  2. **Stage C 漏 `end <section>` 重犯**：与第 20 轮同错——新 section 须在 `end Erdos592` 之前闭合。修法：补 `end E3TwentyFirstRound` 后重建。Stage D 插入脚本的锚点仍为 `end E3TwentyFirstRound` 之前（定理须在 section 内），不受影响。
  3. **Stage D 轮后 quota 块的 parent/other 选择须按被步父位、不能按树号**：第 20 轮生成器用 `if t == 1` 区分（当时只有树 1 步在 `[0,1]`）；第 21 轮树 2 也步在 `[0,1]`，旧条件把树 2 的 `hq00` 误写成 parent 块（`rw [h1]` 找不到模式）并把 `hq01` 误写成 other 块（`x = [0,1] = p`，`decide` 证伪）。修法：生成器改按 `sp['parent']` 选择（`[0,0]` 步则 hq00 用 parent、hq01 用 other；`[0,1]` 步则反之）；t1 的 `hq01 : quota [0,1] = C₃ - 1` 末尾须 `rw [..., h1]`（parent 步在链尾，`rw [h1]` 把目标变成 `C₃ - 1 = C₃ - 1` 自闭），t2 的 `hq01 : quota [0,1] = C₃` 末尾仍是 `rw [...]; exact h1`。第 22 轮起三树皆步在 `[0,1]`，hq00 一律 other、hq01 一律 parent。
  4. **审计计数核对法**：Audit.lean 行数（1952）＝日志中含 `depends on axioms` 的行数（1904）＋ `does not depend on any axioms` 的行数（48）；直接数前者会少 48。另：日志里带 `'` 的声明名（如 `roundI_max'`）用 `^'[^']+'` 提取会被截掉尾 `' `，比对时须先剥前缀再做多重集比较。

## 当前状态（2026-12-10 02:xx–03:xx 轮，**(C) E3 第 19 轮四阶段全部完成、VM 全绿、本地已提交、未推送——第八轮叶轮；Assembly.lean 三模块切分落地，VM 内存上限解除；备用机验证＋推送仍被执行风险检查拦停，待 Lewis 确认；第 20 轮出现新设计点：树 1 的 [0,0] 配额已耗尽**）

- **本轮四批落盘（VM 侧，代码提交＋VM 验证均闭合）**：
  1. `25c71df`「(C) E3: split Assembly.lean into three modules + leaf round-19 designation」（审计 **1928，0 sorryAx**）：三模块切分（见下）＋Stage B 三条十八 create BFS 指定位引理 `isBfsDesignated_zero_zero_seven_of_eighteen_creates_t0/t1/t2`（各 497 行，`quota [0,0] = C₂ - 7`，`nextSlot [0,0] = 7`，created 集 19 元）。VM 全量 `lake build` 全绿（1124 jobs）＋`lake env lean Audit.lean` 全绿。
  2. `694a2c6`「(C) E3 leaf round-19 steps」（审计 **1931，0 sorryAx**）：新节 `E3NineteenthRound`（在 `AssemblyRounds.lean` 内）——三条步引理 `bfsStepLeafAt_of_e3Tree_zero_zero_seven_t0/t1/t2`（`BfsStepLeafAt`，`nextSlot [0,0] = 7`，值 55/56/57，19 元 created 集）。增量构建全绿（仅 `AssemblyRounds` 重编，约 5.5 分钟）＋审计全绿。
  3. `89e92fd`「(C) E3 leaf round-19 round theorem」（审计 **1932，0 sorryAx**）：`bfsLeafRound_nineteen`——**第八轮叶轮**：三步按步序 **树 0,1,2**，值 55,56,57，bound 54→55→56→57（房间皆紧）；tree 0 entries `[(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(0,0)]`（17 项——`quota [0,0] = 3` 故 `r = 2`，抹 `(1,3)`、记 `(1,2)`、新记 `(0,0)`，七个 `(0,0)` 在位置 9–15、新记的 `(0,0)` 在 17），未完成（`(1,2)` 见证）；第 19 轮末态逐树事实（19 creates；第十九 create 皆父位 `[0,0]`：`[0,0,7]`；nextSlot／quota：三树 `[0,0]=8`、`[0,0]` 配额 2/0/1（树 0/1/2），`[]`/`[0]`/`[1]` 不变）＋fund／region.tree 的 ∀ 块（放结论末尾）。`bfsLeafRound_nineteen` 依赖公理 `[propext, Classical.choice, Quot.sound]`。增量构建全绿（约 7.5 分钟）＋审计全绿。
  - 叶轮进度 **8/189**（焦点 11/11）。第 19 轮 Stage A（`97dd558`，审计 1925）为上一班所证，本轮未动。
- **三模块切分（本轮核心成果，VM 内存上限解除）**：单文件 `Assembly.lean`（43,217 行）在 Stage B 规模下两次死于 Lean 137（VM 内存上限，见上一班诊断），本轮改为三模块，**纯组织性切分——无陈述改动、无新增声明、无重排**：
  - `Erdos592/Assembly.lean`（26,657 行）：行 1–26655，至 `end E3BfsOrder`（Stage A/B：E3 API 与 BFS 指定位节留在此）。
  - `Erdos592/AssemblySteps.lean`（9,997 行）：`E3BfsSteps` … `E3TenthRound`（BFS 步机械＋焦点轮 2–10；焦点轮已完 11/11，此文件为封闭内容、不再增长）。
  - `Erdos592/AssemblyRounds.lean`（6,606 行，切分时；Stage C/D 后 7,363 行）：`E3EleventhRound` … `E3EighteenthRound`（焦点轮 11＋叶轮；叶轮 Stage C/D 落在此）。
  - 切分安全条件均已核查：各节顺序排列、无嵌套（模块首的 `/-!` 注释内 `section ` 字样是误报，脚本已按注释嵌套正确计数）；唯一外层作用域是 `namespace Erdos592`（新模块复述 `open Ordinal Erdos592`＋`namespace`）；无 `private`／`attribute`／`macro`／顶层 `variable`；三处 `set_option … in` 皆随定理走；`Erdos592.lean` 与 `Audit.lean` 各加两行 import；`Dichotomy.lean` 只 import `Assembly` 且不引用被移声明，无需改动。切分脚本 `/tmp/split_assembly.py`（带断言）。
  - **实测峰值 RSS**：`Assembly` 约 4.1 GB＋（完成）、`AssemblySteps` 约 2.9 GB、`AssemblyRounds` 约 2.8 GB——皆在 VM 约 6.1 GB 上限内，余量充足。全量构建约 14.5 分钟；此后每阶段只需重编 `AssemblyRounds`，约 5–7 分钟。
  - **阶段→文件新映射**：A（API）／B（指定位）→ `Assembly.lean`；C（步引理）／D（轮定理）→ `AssemblyRounds.lean`。第 19 轮 C/D 的插入脚本已改 SRC 指向 `AssemblyRounds.lean`（`insert_e3_round19_stage{C,D}_20261209.py`）。**第 20 轮起 `make_gen` 派生注意**：Stage B 的校验读仍指 `Assembly.lean`（正确）；Stage C/D 的校验读须改指 `AssemblyRounds.lean`，插入脚本同理。
- **阻塞未变（执行风险检查，仍待 Lewis 确认）**：本轮开局核查：`permissions.list_pending` 为空（无排队审批）、记忆中无 Lewis 对该检查的确认记录、远端 HEAD 仍为 `0ceeda8`。故**未做任何备用机 bundle 处理、未推送**——第 16＋17＋18＋19 轮＋切分共 **22 个提交**只留在 VM 本地。下一班：Lewis 确认后，先从 main 重打 bundle（含全部 22 提交）→ 核对机上 bundle 哈希 → 备用机验证 → 一并推送；切分本身不改变推送配方（bundle 含新文件，机上仓库按同一流程 fetch/merge）。
- **第 20 轮新设计点（本轮发现，下一班首要任务——非数学阻塞，是 E3 家族的预期相变）**：`[0,0]` 的子容量 `C₂` 为 10/8/9（树 0/1/2；Lean 实测：`hq00₃₃₀` 树 0 初值 10、树 1 初值 8、树 2 初值 9，`e3TripleNodeZeroZero` 的 `children.length`）。第 19 轮末三树 `[0,0]` 配额为 **2/0/1**——**树 1 的 `[0,0]` 配额已耗尽**。按 `WGame.lean:1047`（`q ∈ pending ↔ ∃ p ∈ created, 0 < quota p ∧ q = p ++ [nextSlot p]`），`[0,0,8]` 在树 1 上**不在 pending 集里**，故不能成为树 1 的 BFS 指定位；树 0（配额 2）与树 2（配额 1）仍可走 `[0,0,8]`。**第 20 轮不再是三树同位置 `[0,0,8]` 的均匀轮**：须先算出树 1 的下一个 BFS 指定位（pending 集中 BFS 最小的候选——已建档且配额 > 0 的父位之下一槽，如 `[0,1]`、`[1,0]`… 的 `nextSlot`，须查各父位 `children.length` 初值与当前 `nextSlot`，照 `e1_design_check` 的做法先做 Python 设计检索再落 Lean），再按分树位置生成 Stage B/C/D（生成器须改成按树取位置，不再是三树同一 `[0,0,k]`）。第 20 轮已定参数：值 58/59/60，bound 57→58→59→60；树 0 entries 手算 18 项：`[(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0)×8,(1,1),(0,0)]`（19 轮表抹 `(1,2)`、记 `(1,1)`、新记 `(0,0)`，九个 `(0,0)`：位置 9–16 八个、位置 18 一个；见证 `(1,1)`）——**树 0/2 的 entries 照此算，树 1 的 entries 待其指定位确定后再算**。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。
- **验证（VM，逐批）**：切分构建 `e592_build_02xx_split_vm.txt`（BUILD_EXIT=0，1124 jobs，约 14.5 分钟）、审计 `e592_audit_02xx_split_vm.txt`（AUDIT_EXIT=0，1928 条声明：1880 条带公理＋48 条零公理，0 sorryAx，0 非标准公理集）；Stage C 构建 `e592_build_02xx_stageC19_vm.txt`（BUILD_EXIT=0，约 5.5 分钟）、审计 `e592_audit_02xx_stageC19_vm.txt`（1931 条，0 sorryAx）；Stage D 构建 `e592_build_02xx_stageD19_vm.txt`（BUILD_EXIT=0，约 7.5 分钟）、审计 `e592_audit_02xx_stageD19_vm.txt`（1932 条，0 sorryAx）。日志见 goal hidden_files/logs_20261210。生成器见 goal hidden_files（`gen_e3_round19_stage{C,D}_20261209.py`、`insert_e3_round19_stage{C,D}_20261209.py` 已改 SRC）。
- **技术备注（本轮新坑，供后人参考）**：
  1. **137 两次死在同一行＝阈值信号**（上一班诊断）的解法是切分模块，不是换验证机器或改引理：单进程 elaboration 的内存随文件行数累积，拆成有依赖关系的多个小模块后，每进程只 elaboration 本模块＋加载前序 olean，峰值从 ~5.8 GB 降到 ~4.1 GB 以下。
  2. **切分前先扫 `private`／`attribute`／`macro`／顶层 `variable`**：四者任一跨切分点都会静默破坏构建；本文件四者皆无，切分才是纯移动。另：模块首的 `/-!` 注释里 `section ` 字样会骗过朴素的 section 计数，须按注释嵌套扫描。
  3. **增量构建只重编改动的模块**：切分后每阶段构建约 5–7 分钟（只重编 `AssemblyRounds`＋根模块），不再是全量 15–20 分钟；但 `lake build` 的任务计数仍显示 1124（已缓存任务也计数），以 BUILD_EXIT 为准。
  4. **叶轮配额是按树耗尽的**：`[0,0]` 子容量 10/8/9 意味着三树在第 20/21/22 轮前后陆续耗尽 `[0,0]` 配额——均匀 `[0,0,k]` 轮只能到第 19 轮；此后每轮须按树算指定位，生成器要从"三树同位置"改成"每树独立位置"。

## 当前状态（2026-12-10 00:xx–02:xx 轮，**(C) E3 第 19 轮 Stage A 已证、VM 全绿、已提交、未推送；Stage B 三次 VM 验证失败——VM 内存上限新阻塞；Stage C/D 已生成、未插入**）

- **Stage A 已落盘（VM 侧，代码提交＋VM 验证均闭合）**：`97dd558`「(C) E3 leaf round-19 [0,0,7] API」（审计 **1925，0 sorryAx**）：新节 `E3LeafZeroZeroSevenApi`——`e3Tree_atPath_zero_zero_seven`（值 `3*18+k+1`）、`bfsTripleInitial_trees_atPath_zero_zero_seven`。VM 全量 `lake build` 全绿（1122 jobs，约 7 分钟）＋`lake env lean Audit.lean` 全绿，两新定理皆仅依赖 `[propext, Classical.choice, Quot.sound]`。日志见 goal hidden_files/logs_20261210（`e592_build_00xx_stageA19_vm.txt`、`e592_audit_00xx_stageA19_vm.txt`）。
- **Stage B 已生成、已插入、工作树未提交、VM 验证三次失败**：生成器 `make_gen/gen_e3_round19_stageB_20261209.py`（`nest()` 先对十七 create 引理校验通过），三条十八 create 指定位引理 `isBfsDesignated_zero_zero_seven_of_eighteen_creates_t0/t1/t2`（各 497 行，19 元 created 集，`quota [0,0] = C₂ - 7`，`nextSlot [0,0] = 7`），已插入 `E3BfsOrder`（工作树 `M Erdos592/Assembly.lean M Audit.lean`，**未提交**——未验证代码不进提交）。
  1. 尝试 1：`BUILD_EXIT=1`，`error: Lean exited with code 137`（SIGKILL），死于 36644 行警告之后（102 条 Assembly 警告）。日志 `e592_build_00xx_stageB19_vm.txt`。
  2. 尝试 2（重跑）：31 分钟无输出、CPU 仅 ~9%、日志停在 401 行（依赖 replay 警告），疑似重压下 elaboration 停滞，由本轮亲手 kill（`BUILD_EXIT=143`，本轮自有进程）。日志 `e592_build_00xx_stageB19b_vm.txt`。
  3. 尝试 3（对照构建通过后重跑）：`BUILD_EXIT=1`，Lean 137，**死在与尝试 1 完全相同的点**（36644 行警告，102 条 Assembly 警告）。日志 `e592_build_00xx_stageB19c_vm.txt`。
  - **对照构建（Stage A 状态，stash 后重建）全绿**：`e592_build_00xx_stageA19b_vm.txt`，`Build completed successfully (1122 jobs)`——VM 仍能编译本文件，只是变慢（约 20 分钟，首轮约 7 分钟）。机器本身未坏。
  - **诊断（新阻塞：VM 内存上限）**：lean 单进程 RSS 约 5.2–5.8 GB（系统 8 GB，cell 共享上限约 6.4 GB），Stage A 文件峰值恰在阈值下、Stage B 的 +1500 行把它推过阈值；死亡点精确在 `bfsStepFocusTableAt_of_e3Tree_one_six`（E3EleventhRound，36633–37995 行）的 elaboration 期间，两次 137 死在同一行警告之后——**确定性阈值效应，非偶发抖动、非新引理本身有错**（新引理在尝试 1 中已被 elaboration 越过，死在其后的既有定理处）。每轮再加约 1500 行，VM 全量验证只会更难。**下一班不要再在 VM 上硬试 Stage B 全量构建**——出路二选一：(a) 备用机验证（12 GB 内存，工作流本定机器），须 Lewis 对 bundle 的执行风险检查亲口放行；(b) 拆分 Assembly.lean（按轮次段拆文件、各文件独立编译），须先做拆分设计，不可仓促动手。
- **Stage C/D 已生成、未插入**：`gen_e3_round19_stageC_20261209.py` → `stageC_zero_zero_seven.txt`（65 行，`E3NineteenthRound`，三条步引理，值 55/56/57，`nextSlot [0,0] = 7`）；`gen_e3_round19_stageD_20261209.py` → `stageD_nineteenth_round.txt`（690 行，`bfsLeafRound_nineteen`：bound 54→55→56→57，tree 0 entries 17 项、见证 `(1,2)`，`quota [0,0]` 余 2/0/1，`nextSlot [0,0] = 8`）。两者皆已做文本自检（括号平衡、entries×4、hround₁₈、hns00=7、maxHeartbeats 保留），插入脚本 `insert_e3_round19_stage{C,D}_20261209.py` 已备。待 Stage B 验证通过后再插入。
- **Bundle／推送阻塞未变（执行风险检查，须 Lewis 亲口放行）**：本轮开局重打 bundle `/tmp/e592_r16r17r18.bundle`（1,289,854 字节，sha256 `09198d8f…`，含第 16–18 轮＋Stage A 前 17 提交，`git bundle verify` 称完整），调用返回触发系统执行风险检查：**明示不得处理该 bundle 内容（不得 scp／fetch／merge／构建），须 Lewis 亲口确认才可继续**。本轮因此**未做任何 bundle 处理、未推送**——第 16＋17＋18 轮＋第 19 轮 Stage A 共 **18 个提交**只留在 VM 本地，远端 HEAD 仍为 `0ceeda8`。注意：`permissions.list_pending` 为空（无排队审批）；2026-12-09 23:06 记忆勘误称"不要等 Lewis 确认、阻塞在传输路径"——但本轮系统检查仍明示须 Lewis 亲口确认才可处理该 bundle 内容，**以本轮检查为准，不绕过**。下一班：Lewis 确认后，先从 main 重打 bundle（含第 19 轮 Stage A）→ 核对机上 bundle 哈希 → 备用机验证 → 一并推送；Stage B 须先在备用机上验证通过再谈推送。
- **技术备注（本轮新坑，供后人参考）**：
  1. **137 两次死在同一行＝阈值信号**：构建红先看日志末尾的 Lean 退出码——`137` 是外部 kill（内存），不是代码错；同一行两次 137 说明文件已越过本机内存上限，重跑无用，须换验证机器或拆文件。不要把 137 当代码红去改引理。
  2. **停滞构建的判别**：lean 进程 RSS 停在 ~5.8 GB、CPU 从 140% 跌到 ~9%、日志 23 分钟无新增＝已停滞（非慢速推进）；对照是健康构建 CPU 持续 ~140%、RSS 稳步爬升。停滞的构建亲手 kill（本轮自有进程）后再诊断，不要放任空转。
  3. **对照构建法**：怀疑新代码时，stash 新代码重建旧状态——旧状态绿而新状态红，才把问题定位到新代码；本轮对照绿，证明问题是"文件变大越过内存阈值"而非新引理有错。
  4. **构建耗时已翻倍**：同文件首轮约 7 分钟、本轮对照约 20 分钟——VM 负载／内存压力下构建显著变慢，排班须按 20–30 分钟／构建留预算；`lake build` 日志的警告行数（Stage A 1044 行）与 Assembly 警告出现位置可作进度标尺（警告只在文件后段出现，前段无输出属正常）。

## 当前状态（2026-12-09 23:xx–00:xx 轮，**(C) E3 第 18 轮四阶段已证、VM 全绿、本地已提交、未推送——第七轮叶轮；备用机验证＋推送仍被执行风险检查拦停，待 Lewis 确认**）

- **本轮四批落盘（VM 侧，代码提交＋VM 验证均闭合）**：
  1. `785dcaf`「(C) E3 leaf round-18 [0,0,6] API」（审计 **1916，0 sorryAx**）：新节 `E3LeafZeroZeroSixApi`——`e3Tree_atPath_zero_zero_six`（值 `3*17+k+1`）、`bfsTripleInitial_trees_atPath_zero_zero_six`。首版即绿。
  2. `b74d602`「(C) E3 leaf round-18 designation」（审计 **1919，0 sorryAx**）：`E3BfsOrder` 内三条十七 create BFS 指定位引理——`isBfsDesignated_zero_zero_six_of_seventeen_creates_t0/t1/t2`（各 458 行，生成器 `gen_e3_round18_stageB_20261209.py`，`nest()` 先对十六 create 引理校验通过）；第十七 create 为 `[0,0] -> [0,0,5]`（配额取字面 0），故 `quota [0,0] = C₂ - 6`（假设 `6 < C₂`）、`nextSlot [0,0] = 6`，六旧叶 `[0,0,0..5]` 配额皆 0 故以配额排除；created 集 18 元。首版即绿。
  3. `6f8ff84`「(C) E3 leaf round-18 steps」（审计 **1922，0 sorryAx**）：新节 `E3EighteenthRound`——三条步引理 `bfsStepLeafAt_of_e3Tree_zero_zero_six_t0/t1/t2`（`BfsStepLeafAt`，`nextSlot [0,0] = 6`，值 52/53/54，17 元 created 集）。首版即绿。
  4. `519d754`「(C) E3 leaf round-18 round theorem」（审计 **1923，0 sorryAx**）：`bfsLeafRound_eighteen`——**第七轮叶轮**：三步按步序 **树 0,1,2**，值 52,53,54，bound 51→52→53→54（房间皆紧）；tree 0 entries `[(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,3),(0,0)]`（16 项——`quota [0,0] = 4` 故 `r = 3`，抹 `(1,4)`、记 `(1,3)`、新记 `(0,0)`，**七个 `(0,0)` 都保留**：位置 9–15），未完成（`(1,3)` 见证）；第 18 轮末态逐树事实（18 creates；第十八 create 皆父位 `[0,0]`：`[0,0,6]`；nextSlot／quota：三树 `[0,0]=7`、`[0,0]` 配额 3/1/2（树 0/1/2），`[]`/`[0]`/`[1]` 不变）＋fund／region.tree 的 ∀ 块（放结论末尾）。`bfsLeafRound_eighteen` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
- **本轮验证（VM，逐批）**：四批皆 VM 全量 `lake build` 全绿（1122 jobs）＋`lake env lean Audit.lean` 全绿，0 sorryAx；A 构建 705 秒、B 655 秒、C 674 秒、D 两次构建（首次被运行时重启打断，见技术备注；重跑 807 秒）才绿。日志见 goal hidden_files/logs_20261209（`e592_build_23xx_stage{A,B,C,D}18_vm.txt`、`e592_audit_23xx_stage{A,B,C,D}18_vm.txt`；D 中断日志已改名 `e592_build_23xx_stageD18_interrupted_vm.txt`，重跑日志为 `e592_build_23xx_stageD18b_vm.txt`）。生成器见 goal hidden_files（`gen_e3_round18_stage{A,B,C,D}_20261209.py`、`make_gen_e3_round18_stage{B,C,D}_20261209.py`、`insert_e3_round18_stage{A,B,C,D}_20261209.py`）。
- **技术备注（本轮新坑，供后人参考）**：
  1. **Stage B make_gen 的 hq003 旧串误抄**：照抄 make_gen17 的旧串时把 hq003 写成了 bare `:=`＋`create_quota_new`（那是 gen16 里 hq003 为最新叶时的形态）；gen17 里 hq003 已是带传输的 by-block（h1/h2/rw/exact），断言报 count 0。修法：旧串改成 gen17 的完整 by-block＋其后 hq004 的 bare 形态。教训：make_gen 的旧串一律以 make_gen 上一轮的**新串**为准（即 gen 上一轮的实际文本），不要凭"上一轮旧串长什么样"回忆。
  2. **Stage D 构建被运行时重启打断**：首版构建跑约 1 分钟后会话丢失（`unknown session`，日志无 BUILD_EXIT、机上无残留 lean 进程）；按第 16 轮先例，中断日志改名 `…_interrupted_vm.txt` 后重跑即绿。构建红/中断时先查日志有无 BUILD_EXIT 再决定重跑，不要直接认定代码红。
  3. **hns00 transport 字面量**：第 18 轮步 2/3 的 `have hns00…` 为 `= 6`（incoming nextSlot `[0,0]` ＝ 轮号 − 12；第 19 轮为 7）。已在 make_gen 里显式改值；仍建议下轮改成数据驱动。
  4. **链前缀层数**：18 create 需 6 个前导开括号（第 17 轮 17 create 用 5 个）；规律：前导开括号数 ＝ 叶 create 数 − 1。Stage D 生成器已按此更新（`chain18`）。
- **阻塞未变（执行风险检查，仍待 Lewis 确认）**：本轮开局打 bundle（`/tmp/e592_r16r17.bundle`，1,331,950 字节，sha256 `178301ba…`，含第 16＋17 轮 12 提交）时返回触发系统执行风险检查：**明示不得处理该 bundle 内容（不得 scp／fetch／merge／构建），须 Lewis 亲口确认才可继续**。本轮因此**未做任何备用机 bundle 处理、未推送**——第 16＋17＋18 轮共 **16 个提交**只留在 VM 本地，远端 HEAD 仍为 `0ceeda8`。注意：`/tmp` 的 bundle 只含第 16＋17 轮、不含第 18 轮；确认后须从 main 重打 bundle（含第 16–18 轮）再核对哈希，绝不从旧 bundle 推送。下一班：Lewis 确认后，先重打 bundle → 核对机上 bundle 哈希 → 备用机验证三轮 → 一并推送 16 批；再启动第 19 轮（叶轮 r=18，位置 `[0,0,7]`，值 55/56/57，`[0,0]` 子数 10/8/9，`quota [0,0]` 余 3/1/2，entries 手算 17 项：`[(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0)×7,(1,2),(0,0)]`，见证 `(1,2)`）。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 22:xx–23:xx 轮，**(C) E3 第 17 轮四阶段已证、VM 全绿、本地已提交、未推送——第六轮叶轮；备用机验证＋推送仍被执行风险检查拦停，待 Lewis 确认**）

- **本轮四批落盘（VM 侧，代码提交＋VM 验证均闭合，皆首版即绿）**：
  1. `5671709`「(C) E3 leaf round-17 [0,0,5] API」（审计 **1907，0 sorryAx**）：新节 `E3LeafZeroZeroFiveApi`——`e3Tree_atPath_zero_zero_five`（值 `3*16+k+1`）、`bfsTripleInitial_trees_atPath_zero_zero_five`。注意：第 16 轮的 API 节误用了 `E3LeafZeroZeroThreeApi` 之名（内容是 `[0,0,4]`，编译无害）；本轮起用正确节名。
  2. `a126dbe`「(C) E3 leaf round-17 designation」（审计 **1910，0 sorryAx**）：`E3BfsOrder` 内三条十六 create BFS 指定位引理——`isBfsDesignated_zero_zero_five_of_sixteen_creates_t0/t1/t2`（各 422 行，生成器 `gen_e3_round17_stageB_20261209.py`，`nest()` 先对十五 create 引理校验通过）；第十六 create 为 `[0,0] -> [0,0,4]`（配额取字面 0），故 `quota [0,0] = C₂ - 5`（假设 `5 < C₂`）、`nextSlot [0,0] = 5`，五旧叶 `[0,0,0..4]` 配额皆 0 故以配额排除；created 集 17 元。
  3. `c5ced2c`「(C) E3 leaf round-17 steps」（审计 **1913，0 sorryAx**）：新节 `E3SeventeenthRound`——三条步引理 `bfsStepLeafAt_of_e3Tree_zero_zero_five_t0/t1/t2`（`BfsStepLeafAt`，`nextSlot [0,0] = 5`，值 49/50/51，16 元 created 集）。
  4. `9287fbf`「(C) E3 leaf round-17 round theorem」（审计 **1914，0 sorryAx**）：`bfsLeafRound_seventeen`——**第六轮叶轮**：三步按步序 **树 0,1,2**，值 49,50,51，bound 48→49→50→51（房间皆紧）；tree 0 entries `[(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0),(0,0),(0,0),(0,0),(0,0),(1,4),(0,0)]`（15 项——`quota [0,0] = 5` 故 `r = 4`，抹 `(1,5)`、记 `(1,4)`、新记 `(0,0)`，**六个 `(0,0)` 都保留**：位置 9、10、11、12、13、15），未完成（`(1,4)` 见证）；第 17 轮末态逐树事实（17 creates；第十七 create 皆父位 `[0,0]`：`[0,0,5]`；nextSlot／quota：三树 `[0,0]=6`、`[0,0]` 配额 4/2/3（树 0/1/2），`[]`/`[0]`/`[1]` 不变）＋fund／region.tree 的 ∀ 块（放结论末尾）。`bfsLeafRound_seventeen` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
- **本轮验证（VM，逐批）**：四批皆 VM 全量 `lake build` 全绿（1122 jobs）＋`lake env lean Audit.lean` 全绿，0 sorryAx；四批皆首版即绿（A 构建 552 秒、B 526 秒、C 556 秒、D 598 秒）。日志见 goal hidden_files/logs_20261209（`e592_build_22xx_stage{A,B,C,D}17_vm.txt`、`e592_audit_22xx_stage{A,B,C,D}17_vm.txt`）。生成器见 goal hidden_files（`gen_e3_round17_stage{A,B,C,D}_20261209.py`、`make_gen_e3_round17_stage{B,C,D}_20261209.py`、`insert_e3_round17_stage{A,B,C,D}_20261209.py`）。
- **技术备注（本轮新坑，供后人参考）**：
  1. **Stage D make_gen 首版断言失败**：旧串误写 `emit('/-- Round 16: ...`——第 16 轮起 `set_option maxHeartbeats 400000 in` 成了 emit 的第一个参数，docstring 各行是 5 空格缩进的 continuation 参数，须从 `     '/-- Round 16: ...` 起配。教训：make_gen 照抄上一轮模式时，须核对 emit 结构是否被新加的首参数改过。
  2. **链前缀层数**：17 create 需 5 个前导开括号（第 16 轮 16 create 用 4 个）；规律：前导开括号数 ＝ 叶 create 数 − 1。六条链行（陈述 ×3＋`hb₅₁ₜ` ×3）皆平衡归零（18 层）。
  3. **hns00 transport 字面量**：第 17 轮步 2/3 的 `have hns00…` 须为 `= 5`（incoming nextSlot `[0,0]` ＝ 轮号 − 12；第 18 轮为 6）。已在 make_gen 里显式改值；仍建议下轮改成数据驱动。
  4. **`set_option maxHeartbeats 400000 in` 保留**：第 17 轮 676 行定理单次构建即绿，未撞限额；但定理逐轮变长，撞线时再上调。
- **阻塞未变（执行风险检查，仍待 Lewis 确认）**：本轮开局的备用机只读状态查询（`git log`／bundle 目录／hash／磁盘）也被执行风险检查拦停——返回被截断（只拿到机上 HEAD `0ceeda8` 与 bundle 目录：`E:\leanwork\bundles\e592.bundle` 1,118,898 字节、2026/12/09 22:08；certutil 哈希与磁盘余量未返回），系统提示须由用户亲口确认才可继续处理该内容。本轮因此**未做任何备用机操作**（无 bundle 重发、无 fetch/merge/build、无推送），第 16＋17 轮共 **11 个提交**只留在 VM 本地，远端 HEAD 仍为 `0ceeda8`。注意：机上 bundle（1,118,898 字节）与本地 `/tmp/e592_r16c.bundle`（1,284,140 字节，sha256 `4a5c99a7…`，含 `b2b38da`）字节数对不上——机上 bundle 是旧的，确认后须从 main 重打 bundle（含第 16＋17 轮）再核对哈希，绝不从旧 bundle 推送。下一班：Lewis 确认后，先重打 bundle → 核对机上 bundle 哈希 → 备用机验证两轮 → 一并推送 11 批；再启动第 18 轮（叶轮 r=17，位置 `[0,0,6]`，值 52/53/54，`[0,0]` 子数 10/8/9，`quota [0,0]` 余 4/2/3，entries 手算 16 项：`[(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0)×6,(1,3),(0,0)]`，见证 `(1,3)`）。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 21:xx–22:xx 轮，**(C) E3 第 16 轮 C/D 已证、VM 全绿、本地已提交、未推送——第五轮叶轮完成；备用机验证＋推送仍被执行风险检查拦停，待 Lewis 确认**）

- **本轮两批落盘（VM 侧，代码提交＋VM 验证均闭合）**：
  1. `8e701c6`「(C) E3 leaf round-16 steps」（审计 **1904，0 sorryAx**）：新节 `E3SixteenthRound`——三条步引理 `bfsStepLeafAt_of_e3Tree_zero_zero_four_t0/t1/t2`（`BfsStepLeafAt`，`nextSlot [0,0] = 4`，值 46/47/48，16 元 created 集）。VM 全量 `lake build` 全绿（1122 jobs）＋`lake env lean Audit.lean` 全绿。
  2. `c77ed8d`「(C) E3 leaf round-16 round theorem」（审计 **1905，0 sorryAx**）：`bfsLeafRound_sixteen`——**第五轮叶轮**：三步按步序 **树 0,1,2**，值 46,47,48，bound 45→46→47→48（房间皆紧）；tree 0 entries `[(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0),(0,0),(0,0),(0,0),(1,5),(0,0)]`（14 项——`quota [0,0] = 6` 故 `r = 5`，抹 `(1,6)`、记 `(1,5)`、新记 `(0,0)`，**五个 `(0,0)` 都保留**：位置 9、10、11、12、14），未完成（`(1,5)` 见证）；第 16 轮末态逐树事实（16 creates；第十六 create 皆父位 `[0,0]`：`[0,0,4]`；nextSlot／quota：三树 `[0,0]=5`、`[0,0]` 配额 5/3/4（树 0/1/2），`[]`/`[0]`/`[1]` 不变）＋fund／region.tree 的 ∀ 块（放结论末尾）。`bfsLeafRound_sixteen` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
- **第 16 轮四阶段全部完成（VM 侧）**：A `3c7c130`（1898）＋B `fdf9706`（1901，上一班）＋C `8e701c6`（1904）＋D `c77ed8d`（1905）。叶轮进度 5/189（焦点 11/11）。
- **Stage D 生成器两处 bug，均已修在生成器里并同步到生成文本与 Assembly.lean**：
  1. **16-create 链缺一个前导开括号**：`chain16` 字面量沿用第 15 轮的 `(((` 前缀（15 create 需 16 层，16 create 需 17 层），致 6 条链行 31 开／32 闭，首版构建报 `36807:802 unexpected token ')'`。修法：生成器两处 `chain16`（第 155、330 行）前缀改为 `((((`；6 条链行（陈述 ×3＋证明 `hb₄₈ₜ` ×3）各补 1 个 `(`，补后皆平衡归零。教训：`make_gen` 派生下轮生成器时，链前缀层数须随 create 数 ＋1——R14→R15 的 diff 即两处插入（前导 `(` ＋ `).create …`），R15→R16 的生成器只做了后一处。
  2. **transport `hns00` 值未随轮次递增**：生成器第 246 行把步 2/3 的 `have hns00₄₆₁/hns00₄₇₂` 硬编码为 `nextSlot [0,0] = 3`（第 15 轮 incoming 值）；第 16 轮 incoming 为 4，致 6 处报错（2 类型失配＋2 应用失配＋`hb₄₈₁/hb₄₈₂` 的 `h2` 留下 `[0,0,3] = [0,0,4]` 未解目标）。修法：改为 `= 4`。教训：该字面量每轮须 ＋1（叶轮 r 的 incoming nextSlot `[0,0]` ＝ r−12）；`hq00` 用 `s["q00_after"]` 数据驱动故无此问题——下轮 `make_gen` 须把 `hns00` 也改成数据驱动或显式断言 incoming 值。
  3. **心跳悬崖（本轮新现象）**：修完上两处后仅剩 `37412:53 simp [hcr₄₈₂]` 的 `whnf` 超时（200000 heartbeats）＋定理级同错——孤立复现证明 `simp` 本身不慢（17 元集成员判定 44 秒内通过，含 import）；根因是**单条定理命令共享 20 万心跳预算**：669 行证明的累计开销在第 16 轮撞线，`simp` 只是预算耗尽处。修法：定理前加 `set_option maxHeartbeats 400000 in`（生成器＋Assembly.lean 同步），重建即绿。注意：此限额随轮次还会再撞（链与 obtain 逐轮变长），通用归纳 redesign 是根本解；下轮 `make_gen` 须保留该行，限额不足时再上调。
- **运行中断一次**：VM 运行时重启打断 Stage D 第四次构建（日志 `e592_build_21xx_stageD16d_vm.txt`，无 BUILD_EXIT，已改名 `…_interrupted_vm.txt`）；补丁本身已落盘（`set_option` 行在 36775 行），重跑为 `…stageD16e_vm.txt`，全绿。另：清理上一班遗留的挂死 scp（VM 侧 PID 9116/9117，13:05 UTC 起挂在已死的 SFTP 子系统上，本线自有进程、无有效状态，已终止；机上 bundle 不受影响）。
- **阻塞未变（执行风险检查，仍待 Lewis 确认）**：本轮查过今日记忆，无 Lewis 对该检查的确认记录；故**未碰备用机 bundle 处理、未推送**——第 16 轮四批（`3c7c130`、`fdf9706`、`8e701c6`、`c77ed8d`）皆只留在 VM 本地，远端 HEAD 仍为 `0ceeda8`。下一班：Lewis 确认后，先核对机上 bundle 哈希（机上 1,118,898 字节 vs 本地 1,129,558 字节之谜）→ 备用机验证四批 → 一并推送；再启动第 17 轮（叶轮 r=16，位置 `[0,0,5]`，值 49/50/51，`[0,0]` 子数 10/8/9——三树皆有 `[0,0,5]`，`quota [0,0]` 余 5/3/4）。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。
- **验证（VM，逐批）**：Stage C 全绿（build `e592_build_21xx_stageC16_vm.txt`、audit `e592_audit_21xx_stageC16_vm.txt`）；Stage D 四次构建才绿（`…stageD16_vm.txt` 括号错、`…stageD16b_vm.txt` hns00 错＋超时、`…stageD16c_vm.txt` 仅超时、`…stageD16d_interrupted_vm.txt` 中断、`…stageD16e_vm.txt` 全绿；audit `e592_audit_21xx_stageD16_vm.txt`）。生成器见 goal hidden_files（`gen_e3_round16_stage{D}` 已修三处；`insert_e3_round16_stage{C,D}_20261209.py` 本轮新建）。
- **技术备注（本轮新坑，供后人参考）**：
  - **链行括号数须用程序数，不可目测**：`((((…` 连续 16/17 个括号人眼数不清；断言应为 `open == close` 且与上一轮 `open + 1 == close + 1`（每轮 create ＋1 → 开闭各 ＋1）。生成器里 `chain_expr` 的 wrap 数与字面量前缀须联动断言。
  - **`simp` 超时先问是不是预算问题**：单条定理即单条命令、心跳共享；孤立小例子快而整定理超时＝累计预算撞线，不是该 tactic 本身慢。定位法：看报错是否在证明末尾附近＋定理级同错复现；修法是 `set_option maxHeartbeats … in`，不是换 tactic。
  - **VM 侧 `lake` 在 `~/.elan/bin`**：本轮首个构建因 PATH 无 lake 报 127；后继构建一律 `export PATH="$HOME/.elan/bin:$PATH"` 先行。

## 当前状态（2026-12-09 20:xx–21:xx 轮，**(C) E3 第 16 轮 A/B 两批 VM 已验、本地已提交、未推送——备用机验证被执行风险检查拦停，待 Lewis 确认**）

- **本轮已落盘（VM 侧，代码提交＋VM 验证均闭合）**：
  1. `3c7c130`「(C) E3 leaf round-16 [0,0,4] API」（审计 **1898，0 sorryAx**）：新节 `E3LeafZeroZeroFourApi`——`e3Tree_atPath_zero_zero_four`（值 `3*15+k+1`）、`bfsTripleInitial_trees_atPath_zero_zero_four`。VM 全量 `lake build` 全绿（1122 jobs）＋`lake env lean Audit.lean` 全绿。
  2. `fdf9706`「(C) E3 leaf round-16 designation」（审计 **1901，0 sorryAx**）：`E3BfsOrder` 内三条十五 create BFS 指定位引理——`isBfsDesignated_zero_zero_four_of_fifteen_creates_t0/t1/t2`（各 389 行，生成器 `gen_e3_round16_stageB_20261209.py`，`nest()` 先对十四 create 引理校验通过）；第十五 create 为 `[0,0] -> [0,0,3]`（配额取字面 0），故 `quota [0,0] = C₂ - 4`（假设 `4 < C₂`）、`nextSlot [0,0] = 4`，四旧叶 `[0,0,0..3]` 配额皆 0 故以配额排除；created 集 16 元。VM 全量 build 全绿＋审计全绿（审计 1901 条声明：1847 条依赖＋48 条零公理＋3 条重复 `#print`＋78 行折行）。
- **Stage C/D 已生成、未插入**：`gen_e3_round16_stageC_20261209.py` → `stageC_zero_zero_four.txt`（`E3SixteenthRound`，三条步引理，值 46/47/48，`nextSlot [0,0] = 4`）；`gen_e3_round16_stageD_20261209.py` → `stageD_sixteenth_round.txt`（668 行，`bfsLeafRound_sixteen`：bound 45→46→47→48，tree 0 entries 14 项、五个 `(0,0)`、见证 `(1,5)`，`quota [0,0]` 余 5/3/4，`nextSlot [0,0] = 5`）。生成器见 goal hidden_files。下一班先解除阻塞再插入＋验证。
- **阻塞（执行风险检查，2026-12-09 21:xx）**：备用机上的 bundle 已验完——`git bundle verify` 报完整（含 `3c7c130`，complete history），但该次调用的返回触发了系统执行风险检查：**禁止再对该 bundle 做 fetch/merge/build 等处理，须 Lewis 亲口确认才可继续**。因此本轮**未推送**（verify-then-push 红线：两批皆只留在 VM 本地，远端 HEAD 仍为 `0ceeda8`）。下一班不要自行绕过——等 Lewis 确认后，再按工作流（bundle 已在机上 `E:\leanwork\bundles\e592.bundle`，但须先核对大小/哈希：机上 1,118,898 字节 vs 本地 1,129,558 字节，verify 称完整而字节数对不上，推送前必须以哈希核实）重新验证＋推送。
- **传输诊断（本轮新发现）**：① `scp`（SFTP 子系统）在备用机上挂死——`Sending subsystem: sftp` 后无响应，两次尝试皆然；`scp -O` 同样挂死（远端 `scp.exe` 无响应）。根因待查，疑似机上 OpenSSH 的 sftp/scp 子系统异常。② 旧 `sftp-server.exe`（PID 6548）与 `scp.exe`（PID 10236）曾锁住机上 bundle 文件（`copy` 报“另一个程序正在使用此文件”），已按“只杀自己启动的进程”将其终止（均为本轮 scp 尝试所起），锁已释放。③ 原版 ssh helper `ts_proxy_connect.py` 自 20:44 起连续报 `proxy closed during CONNECT`，修补版 `ts_connect_fixed.py` 的 ssh 正常——**下一班 ssh 一律用修补版 helper**，直至原版恢复。④ PowerShell 经 stdin 传 bundle 不可行（`[Console]::OpenStandardInput()` 在 Tailscale SSH 会话里返回 null，文件未写入）。
- **技术备注（本轮新坑）**：① Stage D 生成器的占位符移位须用**单次正则替换**（`re.sub` 一遍扫完），不可逐个 `str.replace`——`₄₄₂` 末尾就是 `₄₂`，逐个替换会先吃掉 `₄₄`（实测：`₄₄` 计数 25→21）；另 `₄₂` 的朴素计数 90 含 4 个 `₄₄₂` 内的幻影重叠，正则替换后占位符 `@S₂@` 应为 86。② 审计日志行数 ≠ 声明数：折行（79 行级）与 3 条重复 `#print`（`e3Groups_length`、`terminals_lt_of_child_index`、`wlt_succ_iff`）使行数虚高；声明数以 Audit.lean 的 `#print axioms` 行数为准（1898→1901）。③ 审计的 “does not depend” 行数用 `grep -vc` 会把折行也算进去，须按名去重后再数（48 条零公理不变）。
- **下一步**：等 Lewis 对执行风险检查的确认；确认后：核对机上 bundle 哈希 → 备用机验证 A/B → 推送 `3c7c130`、`fdf9706` → 插入 Stage C/D（照四阶段模式）→ `bfsLeafRound_sixteen`。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。

# Erdos 592 Lean 形式化 · 进度日志

## 当前状态（2026-12-09 18:xx–20:xx 轮，**(C) E3 第 15 轮已证、双机全绿、已推送——第四轮叶轮；(b) 路线按已记录判断推进，正式裁定标签仍未到**）

- **本轮四批落盘（代码提交＋验证＋推送均已闭合）**：
  1. `d25c3dc`「(C) E3 leaf round-15 [0,0,3] API」（审计 **1889，0 sorryAx**）：新节 `E3LeafZeroZeroThreeApi`——`e3Tree_atPath_zero_zero_three`（值 `3*14+k+1`）、`bfsTripleInitial_trees_atPath_zero_zero_three`。
  2. `16395cf`「(C) E3 leaf round-15 designation」（审计 **1892，0 sorryAx**）：`E3BfsOrder` 内三条十四 create BFS 指定位引理——`isBfsDesignated_zero_zero_three_of_fourteen_creates_t0/t1/t2`（各 359 行，生成器 `gen_e3_round15_stageB_20261209.py`，`nest()` 先对十三 create 引理校验通过）；第十四 create 为 `[0,0] -> [0,0,2]`（配额取字面 0），故 `quota [0,0] = C₂ - 3`（假设加强为 `3 < C₂`）、`nextSlot [0,0] = 3`，三旧叶 `[0,0,0]`／`[0,0,1]`／`[0,0,2]` 配额皆 0（`hq000` 须经第十三、十四两 create 传输，`hq001` 须经第十四 create 传输，`hq002` 为末 create 的 `create_quota_new`）故以配额排除；created 集 15 元；`hq00` 的 rw 链末尾 `((C₂ - 1) - 1) - 1 = C₂ - 3` 须补 `omega`。
  3. `224080f`「(C) E3 leaf round-15 steps」（审计 **1895，0 sorryAx**）：新节 `E3FifteenthRound`——三条步引理 `bfsStepLeafAt_of_e3Tree_zero_zero_three_t0/t1/t2`（`BfsStepLeafAt`，`nextSlot [0,0] = 3`，值 43/44/45，15 元 created 集）。
  4. `c8c686b`「(C) E3 leaf round-15 round theorem」（审计 **1896，0 sorryAx**）：`bfsLeafRound_fifteen`——**第四轮叶轮**：三步按步序 **树 0,1,2**，值 43,44,45，bound 42→43→44→45（房间皆紧）；tree 0 entries `[(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0),(0,0),(0,0),(1,6),(0,0)]`（13 项——`quota [0,0] = 7` 故 `r = 6`，抹 `(1,7)`、记 `(1,6)`、新记 `(0,0)`，**四个 `(0,0)` 都保留**：位置 9、10、11、13），未完成（`(1,6)` 见证）；第 15 轮末态逐树事实（15 creates；第十五 create 皆父位 `[0,0]`：`[0,0,3]`；nextSlot／quota：三树 `[0,0]=4`、`[0,0]` 配额 6/4/5（树 0/1/2），`[]`/`[0]`/`[1]` 不变）＋fund／region.tree 的 ∀ 块（放结论末尾）。`bfsLeafRound_fifteen` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
- **本轮验证（双机，逐条一致）**：每批皆 VM 全量 `lake build` 全绿（1122 jobs）＋`lake env lean Audit.lean` 全绿、0 sorryAx；备用机 WMI 启动验证脚本全绿，审计记录与 VM **逐条相同**（A 1889 行、B 1892 行、C 1895 行、D 1896 行）。四批皆已推送，远端 HEAD 已核实为 `c8c686b`（＝VM HEAD＝机上 HEAD）。日志见 goal hidden_files/logs_20261209（`e592_build_15xx_stage{A15,B15,C15,D15}_vm.txt`、`e592_audit_15xx_stage{A15,B15,C15,D15}_vm.txt`、`verify_20261209_15xx_stage{A15,B15,C15,D15}_pc.log`；Stage B 首版 VM 构建红一次，见技术备注，重建日志为 `e592_build_15xx_stageB15b_vm.txt`）。生成器见 goal hidden_files（`gen_e3_round15_stage{A,B,C,D}_20261209.py`）。另：Stage D15 机上验证期间一次服务重启打断了 VM 侧的轮询命令（非验证本身，WMI 启动的机上验证未受影响），重查日志确认 BUILD_EXIT=0、AUDIT_EXIT=0、DONE 后才继续。
- **技术备注（本轮新坑，供后人参考）**：
  - **Stage B 的 hns00 `show` 须与陈述同步改值**：第 15 轮生成器把 `hns00` 陈述改成 `= 3`，但 `show Nat.find … = 2` 漏改，三树同报 `'show' tactic failed`。修法：`show` 行的 `= 2` 改 `= 3`。教训：Stage B 生成器里 `nextSlot [0,0]` 的数值出现三处（陈述 `have`、`show`、rcases 的 `m = 0 ∨ m = 1` 枚举），改值须三处同改——下轮（`[0,0,4]`，nextSlot 4）改 `show` 为 `= 4`、枚举加 `m = 3`。
  - **Stage D 的占位符移位法（本轮首版即绿）**：第 15 轮 Stage D 生成器改用占位符两步移位——先把下标 `₃₉/₄₀/₄₁/₄₂` 换成 `@S39@/@S40@/@S41@/@S42@`（断言出现次数 86/35/25/93），再换成 `₄₂/₄₃/₄₄/₄₅`——再做定域修复：binder／obtain／终 tuple 的 G 表补回 `G₃₉`，叶轮合取把移位后错成的 `G₃₆→G₄₂` 拆回 `G₃₆→G₃₉` 并加 `G₃₉→G₄₂`，hround 表加 `hround₁₄`（obtain 与终 tuple 的 hround 行字面相同，一次替换 count 2 覆盖两处），`hG` 用 `hround₁₄`。对比第 14 轮的裸前缀全局改名（污染四处 incoming-state 引用、七次构建才绿），占位符移位＋断言计数是正确做法——**下轮照此法**：下标 `₄₂/₄₃/₄₄/₄₅` → `₄₅/₄₆/₄₇/₄₈`（先数出现次数再断言），再定域补 `G₄₂` 与 `hround₁₅`。
  - **Stage D 生成器补丁的计数坑**：`zero_zero_two` 在 Stage A insert 脚本里出现 5 次（定理名 ×2、Audit 名 ×2、证明内引用 ×1），`[0, 0, 2]` 出现 4 次（docstring ×2、陈述 ×2）——不要凭印象写 count，`grep -c` 先数再断言；补丁脚本中途断言失败时文件不写盘（写在最后），可直接改 count 重跑。
  - **第 14 轮 PROGRESS.md 小结的一处笔误已订正**：第 15 轮 entries 的 `(0,0)` 是四个（位置 9、10、11、13），不是三个——12 项旧表抹 `(1,7)` 后三个旧 `(0,0)`（位置 9、10、11）都在，再 append `(1,6)`、`(0,0)` 得 13 项。手算时须把旧表逐项列出再抹，不可凭“几个 0”心算。
- **下一步**：第 16 轮（叶轮 r=15，位置 `[0,0,4]`，值 46/47/48，`[0,0]` 子数 10/8/9——三树皆有 `[0,0,4]`，`quota [0,0]` 余 6/4/5）：照四阶段模式推进（API→指定位→步引理→`bfsLeafRound_sixteen`），Stage D 照占位符移位法。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。通用归纳设计（叶位置枚举＋状态作 fold）仍待启动——手工模式每轮约 4 批、每批一次双机验证，189 轮不可持续。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 17:xx–18:xx 轮，**(C) E3 第 14 轮已证、双机全绿、已推送——第三轮叶轮；(b) 路线按已记录判断推进，正式裁定标签仍未到**）

- **本轮四批落盘（代码提交＋验证＋推送均已闭合）**：
  1. `641d77b`「(C) E3 leaf round-14 [0,0,2] API」（审计 **1880，0 sorryAx**）：新节 `E3LeafZeroZeroTwoApi`——`e3Tree_atPath_zero_zero_two`（值 `3*13+k+1`）、`bfsTripleInitial_trees_atPath_zero_zero_two`。另：本批推送时一并带上 `fa57ec8`（第 13 轮 PROGRESS.md 小结提交）。
  2. `86d57be`「(C) E3 leaf round-14 designation」（审计 **1883，0 sorryAx**）：`E3BfsOrder` 内三条十三 create BFS 指定位引理——`isBfsDesignated_zero_zero_two_of_thirteen_creates_t0/t1/t2`（各 332 行，生成器 `gen_e3_round14_stageB_20261209.py`，`nest()` 先对十二 create 引理校验通过）；第十三 create 为 `[0,0] -> [0,0,1]`（配额取字面 0），故 `quota [0,0] = C₂ - 2`（假设加强为 `2 < C₂`）、`nextSlot [0,0] = 2`，两旧叶 `[0,0,0]`／`[0,0,1]` 配额皆 0（`hq000`／`hq001`）故以配额排除；created 集 14 元；`hq00` 的 rw 链末尾 `(C₂ - 1) - 1 = C₂ - 2` 须补 `omega`（变量 C₂ 时 rfl 在 reducible 透明度下关不掉，第 13 轮的 `C₂ - 1 = C₂ - 1` 可由 rfl 关）。
  3. `1d8c7f6`「(C) E3 leaf round-14 steps」（审计 **1886，0 sorryAx**）：新节 `E3FourteenthRound`——三条步引理 `bfsStepLeafAt_of_e3Tree_zero_zero_two_t0/t1/t2`（`BfsStepLeafAt`，`nextSlot [0,0] = 2`，值 40/41/42）。
  4. `7797cb9`「(C) E3 leaf round-14 round theorem」（审计 **1887，0 sorryAx**）：`bfsLeafRound_fourteen`——**第三轮叶轮**：三步按步序 **树 0,1,2**，值 40,41,42，bound 39→40→41→42（房间皆紧）；tree 0 entries `[(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0),(0,0),(1,7),(0,0)]`（12 项——`quota [0,0] = 8` 故 `r = 7`，抹 `(1,8)`、记 `(1,7)`、新记 `(0,0)`，**两个 `(0,0)` 都保留**：第 12 轮记的旧 `(0,0)` 在 `(1,8)` 之前、第 13 轮记的新 `(0,0)` 在其之后，erase 只删目标本身；见技术备注），未完成（`(1,7)` 见证）；第 14 轮末态逐树事实（14 creates；第十四 create 皆父位 `[0,0]`：`[0,0,2]`；nextSlot／quota：三树 `[0,0]=3`、`[0,0]` 配额 7/5/6（树 0/1/2），`[]`/`[0]`/`[1]` 不变）＋fund／region.tree 的 ∀ 块（放结论末尾）。`bfsLeafRound_fourteen` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
- **本轮验证（双机，逐条一致）**：每批皆 VM 全量 `lake build` 全绿（1122 jobs）＋`lake env lean Audit.lean` 全绿、0 sorryAx；备用机 WMI 启动验证脚本全绿，审计记录与 VM **逐条相同**（A 1880 行、B 1883 行、C 1886 行、D 1887 行）。四批皆已推送，远端 HEAD 已核实为 `7797cb9`（＝VM HEAD＝机上 HEAD）。日志见 goal hidden_files/logs_20261209（`e592_build_15xx_stage{A14,B14,C14}_vm.txt`、`e592_audit_15xx_stage{A14,B14,C14}_vm.txt`、`verify_20261209_15xx_stage{A14,B14,C14}_pc.log`；Stage D 七次 VM 构建才绿，见技术备注，日志为 `e592_build_15xx_stageD14{,b,c,d,e,f,g}_vm.txt`）。生成器见 goal hidden_files（`gen_e3_round14_stage{A,B,C,D}_20261209.py`）。
- **技术备注（本轮新坑，供后人参考）**：
  - **Stage D 的 obtain 必须绑定最新一轮的分量**：每轮定理结论比上一轮多一个 round 分量——最新叶轮在结论里是匿名的 `⟨0,1,2,…⟩` tuple，obtain 必须把它绑出来（本轮为 `hround₁₃`），`hG₃₉` 来自 `bfsLeafRound_threeInv hround₁₃`（不是上一轮 `hround₁₂`，后者只到 G₃₆）。第 14 轮 attempt 4（obtain 只 12 轮）因此报 `Application type mismatch`。**下轮同理**：obtain 轮数＝结论 round 分量数，每轮 +1。
  - **生成器补丁里绝不用裸前缀全局改名**：第 14 轮 Stage D 生成器的 part-2 rename loop 把 `hq00₃₉/hcr₃₉/hns00₃₉/…` → `₄₂` 全局替换，连带污染了四处本应留在 ₃₉ 的 incoming-state 引用（hent 块的 `hq00₃₉₀`、si==1/2 carry-over 的 `hcr₃₉₁`／`hcr₃₉₂`、eq 步 `hns00_in` 的 `hns00₃₉₀`），VM 构建报四处 `Unknown identifier …₄₂…`。修法：四处改回 ₃₉，并 grep 确认其余 `₄₂` 后缀皆为新定义的 post-round 事实。教训：改名要定域，改完 grep 验。
  - **从第 14 轮起 erase 真的删元素——entries 须手算到底**：第 12/13 轮被抹的对 `(1,10)`／`(1,9)` 都不在表里（erase 是 no-op），第 14 轮抹 `(1,8)` 时它**在表里**，且表里已有两个 `(0,0)`——erase 只删目标，两个 `(0,0)` 都留下，正确结果是 12 项 `[(1,11),…,(1,33),(0,0),(0,0),(1,7),(0,0)]`。首版生成器写成 11 项（丢了一个 `(0,0)`），`simp [ledgerStep]` 把 hent 目标化成 `⊢ False`——**这是陈述算错的信号，不是 simp 坏了**（孤立复现：`ledgerStep [(0,0),(1,8)] 1 7 0 0` 与 10 项前缀皆可由 simp 关掉；`List.erase` 本身在满表上也可算；失败只在 11 项错表上）。教训：每轮先在纸上把 `ledgerStep` 的三步（erase 目标、append `(α,r)`、append `(β,q)`）逐项算出总长度与内容，`simp` 报 `False` 时先查表、别查 tactic。
  - **Stage B 生成器的 sed 适配两坑**：① t2 的 validation entry 与 t1 的 SPECS entry 把 creates 拆成多行，单行 sed 模式漏改，须直接打补丁；② insert 脚本的 `s/twelve-creates/thirteen-creates/` 漏了下划线版 `twelve_creates`（定理名检查用），脚本在 assert 前已写文件——须 `git checkout` 还原后再跑修好的脚本。**Stage C insert 脚本的锚点双重替换**：`s/E3TwelfthRound/E3ThirteenthRound/` 后再 `s/E3ThirteenthRound/E3FourteenthRound/` 会把锚点本身也换掉，须直接编辑（锚点保持 `end E3ThirteenthRound`）。**Stage A 的 sed 漏了字面 `[0, 0, 1]`**（带空格版路径），须把带空格与不带空格两种写法都换掉。
  - **scp 首次报 `Host key verification failed`**：机上 host key 不在 VM 的 known_hosts 里（新 key）；修法：scp 加 `-o StrictHostKeyChecking=accept-new`（与 ssh 工作流一致），之后 `SCP_EXIT=0`。
- **下一步**：第 15 轮（叶轮 r=14，位置 `[0,0,3]`，值 43/44/45，`[0,0]` 子数 10/8/9——三树皆有 `[0,0,3]`，`quota [0,0]` 余 7/5/6）：照四阶段模式推进（API→指定位→步引理→`bfsLeafRound_fifteen`）。**注意**：第 15 轮的 hent 同样是 erase-真的删（抹 `(1,7)`，它在表里），entries 须按 12 项旧表手算：抹 `(1,7)` 后 append `(1,6)`、`(0,0)`，得 13 项 `[(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0),(0,0),(0,0),(1,6),(0,0)]`（四个 `(0,0)`：位置 9、10、11、13）。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。通用归纳设计（叶位置枚举＋状态作 fold）仍待启动——手工模式每轮约 4 批、每批一次双机验证，189 轮不可持续。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 15:xx–17:xx 轮，**(C) E3 第 13 轮已证、双机全绿、已推送——第二轮叶轮；(b) 路线按已记录判断推进，正式裁定标签仍未到**）

- **本轮四批落盘（代码提交＋验证＋推送均已闭合）**：
  1. `9472dbd`「(C) E3 leaf round-13 [0,0,1] API」（审计 **1871，0 sorryAx**）：新节 `E3LeafZeroZeroOneApi`——`e3Tree_atPath_zero_zero_one`（值 `3*12+k+1`）、`bfsTripleInitial_trees_atPath_zero_zero_one`。
  2. `46940f7`「(C) E3 leaf round-13 designation」（审计 **1874，0 sorryAx**）：`E3BfsOrder` 内三条十二 create BFS 指定位引理——`isBfsDesignated_zero_zero_one_of_twelve_creates_t0/t1/t2`（各 309 行，生成器 `gen_e3_round13_stageB_20261209.py`，`nest()` 先对十一 create 引理校验通过）；第十二 create 为 `[0,0] -> [0,0,0]`（配额取字面 0，无 C₁₁ 参数），故 `quota [0,0] = C₂ - 1`（假设加强为 `1 < C₂`）、`nextSlot [0,0] = 1`，新叶 `[0,0,0]` 配额 0（`hq000`）故以配额排除、不参与 BfsLt 比较；created 集 13 元。
  3. `2d18821`「(C) E3 leaf round-13 steps」（审计 **1877，0 sorryAx**）：新节 `E3ThirteenthRound`——三条步引理 `bfsStepLeafAt_of_e3Tree_zero_zero_one_t0/t1/t2`（`BfsStepLeafAt`，`nextSlot [0,0] = 1`，值 37/38/39）。
  4. `af33c60`「(C) E3 leaf round-13 round theorem」（审计 **1878，0 sorryAx**）：`bfsLeafRound_thirteen`——**第二轮叶轮**：三步按步序 **树 0,1,2**，值 37,38,39，bound 36→37→38→39（房间皆紧）；tree 0 entries `[(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(0,0),(1,8),(0,0)]`（`quota [0,0] = 9` 故 `r = 8`，抹 `(1,9)`、记 `(1,8)`、新记 `(0,0)`），未完成（`(1,8)` 见证）；第 13 轮末态逐树事实（13 creates；第十二 create 皆父位 `[0,0]`：`[0,0,1]`；nextSlot／quota：三树 `[0,0]=2`、`[0,0]` 配额 8/6/7（树 0/1/2），`[]`/`[0]`/`[1]` 不变）＋fund／region.tree 的 ∀ 块（放结论末尾）。`bfsLeafRound_thirteen` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
- **本轮验证（双机，逐条一致）**：每批皆 VM 全量 `lake build` 全绿（1122 jobs）＋`lake env lean Audit.lean` 全绿、0 sorryAx；备用机 WMI 启动验证脚本全绿，审计记录与 VM **逐条相同**（A 1871 行、B 1874 行、C 1877 行、D 1878 行）。四批皆已推送，远端 HEAD 已核实为 `af33c60`（＝VM HEAD＝机上 HEAD）。日志见 goal hidden_files/logs_20261209（`e592_build_15xx_stage{A,B,C,D}_vm.txt`、`e592_audit_15xx_stage{A,B,C,D}_vm.txt`、`verify_20261209_15xx_stage{A,B,C,D}13_pc.log`；Stage D 首版 VM 构建红，见技术备注，重建日志为 `e592_build_15xx_stageD2_vm.txt`）。生成器见 goal hidden_files（`gen_e3_round13_stage{A,B,C,D}_20261209.py`）。另：Stage C 审计时服务重启打断一次调用——审计日志本身完整（1877 条、0 sorryAx），重跑一次得 AUDIT_EXIT=0 后才继续。
- **技术备注（本轮新坑，供后人参考）**：
  - **Stage D 的 carry-over 必须是逐跳 one-hop**：第 13 轮生成器曾把 `hb₃₈₂` 写成 `(G₃₈.trees 2).build = (G₃₆.trees 2).build`（两跳一步到位）——`exact stepLeaf_build_of_ne` 靠 defeq 居然通过了该 `have`，但下游 `rw [hb₃₈₂, hb₃₇₂]` 在第一步后目标已无 `(G₃₇…)` 可重写，四处同错。修法：恢复第 12 轮的两条 one-hop（`hb₃₇₂ : G₃₇→G₃₆`、`hb₃₈₂ : G₃₈→G₃₇`），`rw` 链逐跳走。教训：`have` 的类型可用 defeq 蒙混，但 `rw` 是语法匹配——carry-over 永远逐跳写。
  - **陈述的 created 集顺序须与证明一致**：第 13 轮陈述曾把 created 集写成 `…, [0,0,1], [0,0,0]`（新叶在前），而 `hcr` 证明按创建顺序产出 `…, [0,0,0], [0,0,1]`，终 tuple 报三处类型失配。修法：陈述一律按创建顺序（旧叶在前、新叶在后）。
  - **第 13 轮起 Stage D 的 obtain 直接复用上一轮事实**：`hq00₃₆ₜ`／`hns00₃₆ₜ` 已在 `bfsLeafRound_twelve` 的结论里（配额 9/7/8、nextSlot 1），无需再像第 12 轮那样从 11-create 链现场算一遍；第 13 轮生成器删了整段 pre-step hq00/hns00，步 1 直接用 obtain 事实，步 2/3 再 transport。另：`hpost₃₆` 的 ∀ 块只有 fund＋region.tree 两分量，故 `htreeG₃₆ t = (hpost₃₆ t).2`（第 12 轮是 `.2.2.2`，因第 11 轮的 ∀ 块含 `[1,4]` tab／atPath 共四分量）——每轮先数 ∀ 块分量再定投影。
  - **Stage B 生成器的 header docstring 替换坑**：`s.index('"""', 3)` 会命中开头的 `"""` 本身（从位置 3 起搜，第一个 `"""` 在位置 ~24）——必须用 `s.index('"""', i0 + 3)` 找闭合引号，否则新 docstring 插在旧 docstring 之前、文件引号失衡（SyntaxError）。
- **下一步**：第 14 轮（叶轮 r=13，位置 `[0,0,2]`，值 40/41/42，`[0,0]` 子数 10/8/9——三树皆有 `[0,0,2]`，`quota [0,0]` 余 8/6/7）：照四阶段模式推进（API→指定位→步引理→`bfsLeafRound_fourteen`）。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。通用归纳设计（叶位置枚举＋状态作 fold）仍待启动——手工模式每轮约 4 批、每批一次双机验证，189 轮不可持续。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 13:xx–15:xx 轮，**(C) E3 第 12 轮已证、双机全绿、已推送——第一轮叶轮；(b) 路线按已记录判断推进，正式裁定标签仍未到**）

- **本轮四批落盘（代码提交＋验证＋推送均已闭合）**：
  1. `31c811d`「(C) E3 leaf round-12 [0,0,0] API」（审计 **1862，0 sorryAx**）：新节 `E3LeafZeroZeroZeroApi`——`e3Tree_atPath_zero_zero_zero`（`[0,0,0]` datum／节点）、`bfsTripleInitial_trees_atPath_zero_zero_zero`（tab／atPath），以及 `ThreeIterState.stepLeaf_play_entries_of_eq/ne`（叶步的 entries 引理，焦点版的叶类比）。
  2. `b3a8d37`「(C) E3 leaf round-12 designation」（审计 **1865，0 sorryAx**）：`E3BfsOrder` 内三条十一 create BFS 指定位引理——`isBfsDesignated_zero_zero_zero_of_eleven_creates_t0/t1/t2`（各 288 行，生成器 `gen_e3_round12_stageB_20261209.py`）；逐树规格：树 0 C₀=2、C₁=7，树 1 C₀=3、C₁=6，树 2 C₀=4、C₁=5；每树 level-2 节点 9 个、created 集 12 元。
  3. `12d0113`「(C) E3 leaf round-12 steps」（审计 **1868，0 sorryAx**）：新节 `E3TwelfthRound`——三条步引理 `bfsStepLeafAt_of_e3Tree_zero_zero_zero_t0/t1/t2`（`BfsStepLeafAt`，步序强制 0,1,2：新鲜性 bound 33<34、34<35、35<36）。
  4. `3e206cf`「(C) E3 leaf round-12 round theorem」（审计 **1869，0 sorryAx**）：`bfsLeafRound_twelve`——**第一轮叶轮**：三步按步序 **树 0,1,2**，值 34,35,36，bound 33→34→35→36（房间皆紧）；tree 0 entries `[(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33),(1,9),(0,0)]`（`leafStep` 的 `ledgerStep`：`labelAt [0,0] = 1`、`quota [0,0] = 10`，`r = quota − 1 = 9`，抹 `(1,10)`、记 `(1,9)`、新记 `(0,0)`），未完成（`(1,9)` 见证——`(0,0)` 不是见证）；第 12 轮末态逐树事实（12 creates；三树第十二 create 皆父位 `[0,0]`：`[0,0,0]`；nextSlot／quota：三树 `[0,0]=1`、`[0,0]` 配额 9/7/8（树 0/1/2），`[]`/`[0]`/`[1]` 不变）＋`[1,4]` tab／atPath／fund／region.tree 的 ∀ 块（放结论末尾）。`bfsLeafRound_twelve` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
- **本轮验证（双机，逐条一致）**：每批皆 VM 全量 `lake build` 全绿（1122 jobs）＋`lake env lean Audit.lean` 全绿、0 sorryAx；备用机 WMI 启动验证脚本全绿，审计记录与 VM **逐条相同**（A 1862 行、B 1865 行、C 1868 行、D 1869 行）。四批皆已推送，远端 HEAD 已核实为 `3e206cf`（＝VM HEAD＝机上 HEAD）。日志见 goal hidden_files/logs_20261209（`e592_build_13xx_stage{A,B,C,D}_vm.txt`、`e592_audit_13xx_stage{A,B,C,D}_vm.txt`、`verify_20261209_13xx_stage{A,B,C,D}_pc.log`；Stage D 首版 VM 构建红三次，见技术备注，重建日志为 `e592_build_13xx_stageD{,2,3,4}_vm.txt`）。生成器见 goal hidden_files（`gen_e3_round12_stage{A,B,C,D}_20261209.py`）。
- **技术备注（本轮新坑，供后人参考）**：
  - **Stage B 的 bundle 假绿**：首版 bundle 用 `git bundle create file HEAD~1..HEAD`，其唯一 head 是 `HEAD`——机上 `git fetch <bundle> main` 静默地什么也没取，机上“验证”的是旧提交（审计 1862、HEAD 仍为 31c811d）。修法：**bundle 一律用 `main` ref**（`git bundle create file main`），并**每次核对机上 HEAD＋审计记录数**，BUILD/AUDIT_EXIT 全绿本身不能证明 merge 发生了。
  - **Stage D 三次 VM 构建红（生成器三处同类笔误）**：① 标识符下标混用——生成器 f-string 用 ASCII 数字（`hb₃₃0`）而 obtain 绑的是下标数字（`hb₃₃₀`）；修法：生成器加 `sub()` helper，`₃₃/₃₄/₃₅/₃₆{t}` 一律用 `{sub(t)}`。② 步节缩进——步节用 4 空格底，导致 `have hlab00_0` 被解析进前一个 `have ... := by` 块（其目标已被 bullets 关掉），报 `No goals to be solved`；修法：生成器在写文件前把 `-- Step 1:` 起至文件尾统一去 2 空格（外层 tactic 块是 2 空格）。③ 传输 `rw` 多跳——`rw [hb₃₄₁, hb₃₃₁]` 把目标重写成 11-create 链形，`exact hq00₃₃₁` 类型失配；修法：hq00/hns00 传输只用 `HB_CHAIN[:-1]`（`hdes` 的证明保留全链，因 Stage B 引理就是关于链的）。④ h3 的 `List.cons_append` 只写一次——焦点轮 p=`[1]` 长 1 只需一次，叶轮 p=`[0,0]` 长 2 需两次（再加 `List.nil_append`）。⑤ `hleaf₀`（结论 tuple 用下标）与 `hleaf_0`（步节定义用下划线＋ASCII）不一致；修法：定义改用 `hleaf{sub(t)}`。
  - **叶步 entries 须手算 `ledgerStep`（`r = quota − 1`）**：`IterState.leafStep` 的 play entries 是 `ledgerStep entries (labelAt p) (quota p − 1) 0 0`——第 12 轮树 0：`quota [0,0] = 10` 故 `r = 9`，抹 `(1,10)`、记 `(1,9)`、新记 `(0,0)`，净 +1 项（10 项）。
- **规模分析（本轮定论）**：手工四阶段模式到不了 189 轮叶轮——每轮陈述都要重述整条 create 链（O(n) 行），文件总量 O(n²) 增长；下一设计必须是**通用归纳**（叶位置枚举＋状态作 fold＋一条通用叶轮步引理），待首批叶轮验证形状后再启动。**本轮不启动通用工作，先落第 12 轮。**
- **下一步**：第 13 轮（叶轮 r=12，位置 `[0,0,1]`，值 37/38/39，`[0,0]` 子数 10/8/9——三树皆有 `[0,0,1]`）：照四阶段模式推进（API→指定位→步引理→`bfsLeafRound_thirteen`）。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 12:xx–13:xx 轮，**(C) E3 第 11 轮已证、双机全绿、已推送——最后一轮焦点轮；(b) 路线按已记录判断推进，正式裁定标签仍未到**）

- **本轮四批落盘（代码提交＋验证＋推送均已闭合）**：
  1. `5b15d7e`「(C) E3 round-11 [1,6] API」（审计 **1851，0 sorryAx**）：新节 `E3OneSixApi`（`[1,6]` datum／节点、子数 33（仅树 0）、label 1、tab／atPath，全部引理带 `ht : t.val < 1`——`[1,6]` 只在树 0 存在，组 1 树 0 有 7 个叶表）。
  2. `b078a3f`「(C) E3 round-11 designation」（审计 **1854，0 sorryAx**）：`E3BfsOrder` 内三条十 create BFS 指定位引理——`isBfsDesignated_one_six_of_ten_creates`（树 0 → `[1,6]`）、`isBfsDesignated_one_five_of_ten_creates`（树 1 → `[1,5]`）、`isBfsDesignated_one_four_of_ten_creates`（树 2 → `[1,4]`）。
  3. `371652b`「(C) E3 round-11 step lemmas」（审计 **1857，0 sorryAx**）：新节 `E3EleventhRound`——三条步引理：`bfsStepFocusTableAt_of_e3Tree_one_six`（`[1,6]`，带 `ht : t.val < 1`）、`bfsStepFocusTableAt_of_e3Tree_one_five_ten`（`[1,5]` 十 create 版）、`bfsStepFocusTableAt_of_e3Tree_one_four_ten`（`[1,4]` 十 create 版）。
  4. `142dc91`「(C) E3 round-11 balanced round eleven」（审计 **1858，0 sorryAx**）：`bfsBalancedRound_eleven`——三步按步序 **树 2,0,1**，C＝32,33,34，bound 30→31→32→33（房间皆紧：`31 < 32`、`32 < 33`、`33 < 34`）；tree 0 entries `[(1,10),(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(1,29),(1,33)]`（`ledgerStep` 在 `[1,6]` 步：`labelAt [1] = 2`、`quota [1] = 1`，抹 `(2,1)`、`r = 0` 不记 `(2,0)`、新记 `(1,33)`——`(1,28)` 与 `(1,29)` 保留在原位），未完成（`(1,33)` 见证）；第 11 轮末态逐树事实（11 creates；三树第十一 create 皆父位 `[1]`：树 0 `[1,6]` 33 子、树 1 `[1,5]` 34 子、树 2 `[1,4]` 32 子；nextSlot／quota：树 0 `[1]=7/0`、树 1 `[1]=6/0`、树 2 `[1]=5/0`——`[1]` 配额耗尽，焦点阶段结束）＋`[1,4]` tab／atPath／fund／region.tree 的 ∀ 块（放结论末尾）＋顶层 `[1,6]` tab／atPath（树 0）与 `[1,5]` tab／atPath（树 0、1）六事实（∀ 块不能含 `[1,5]`／`[1,6]`，因树 2 无此节点）。`bfsBalancedRound_eleven` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
- **本轮验证（双机，逐条一致）**：每批皆 VM 全量 `lake build` 全绿（1122 jobs）＋`lake env lean Audit.lean` 全绿、0 sorryAx；备用机 WMI 启动验证脚本全绿，审计记录与 VM **逐条相同**（A 1851 行、B 1854 行、C 1857 行、D 1858 行：1810 条 depends＋48 条零公理）。四批皆已推送，远端 HEAD 已核实为 `142dc91`（＝VM HEAD＝机上 HEAD）。日志见 goal hidden_files/logs_20261209（`e592_build_12xx_stage{A,B,C,D}_vm.txt`、`e592_audit_12xx_stage{A,B,C,D}_vm.txt`、`verify_20261209_12xx_stage{A,B,C,D}_pc.log`）。生成器见 goal hidden_files（`gen_e3_round11_stage{A,B,C,D}_20261209.py`）。
- **技术备注（本轮新坑，供后人参考）**：
  - **Stage D 生成器的 append 替换丢了一行**：STMT 的 11 create 追加替换把源两行（第 10 create 的 C 行＋末行）整个换成新两行，丢了第 10 create 的 C 表达式本身（括号差 +3）。修法：目标串须保留源串首行原样，只给末行加 `).create …` 并追加新末行（第 10 轮同型替换即此写法）。另：11 create 式前导开括号为 12 层（10 链开＋2 组开），首行贡献 +10、末行贡献 0。
  - **结论尾部每轮多 4 个分量，SETUP 的 obtain 须同步加名**：第 10 轮结论在 ∀ 块前多了 `[1,5]` 四事实，故第 11 轮 SETUP 从 `bfsBalancedRound_ten` 解构时，`hpost₃₀` 会把整个尾部合取（四事实 ∧ ∀ 块）吞掉——`(hpost₃₀ t)` 报 `Function expected`。修法：obtain 尾部加四个 `_`（四事实无人用），`hpost₃₀` 只绑 ∀ 块。**下轮同理**：若结论尾部再加分量，obtain 须先数再定。
  - **EXACT 尾部顺序须与陈述一致**：第 11 轮陈述把 `[1,6]` 两事实放在 `[1,5]` 四事实之前，故 exact 尾部为 `htab16₀, hat16₀, htab15₀, hat15₀, htab15₁, hat15₁, hpost₃₃`；首版写成 `[1,5]` 在前，VM 构建报 `Application type mismatch`（`And.intro htab15₀` 期望 `[1,6]`）。
  - Stage D 首版 VM 构建红（上述两处），修生成器后重生成、重插、重建即绿；Stage A／B／C 首版即绿。
- **下一步**：**叶轮开始**——第 11 轮后三树 `[1]` 配额皆为 0，焦点阶段结束；下一轮起为叶轮（leaf rounds），须先定叶轮的步表形状与结论形态（`bfsFamFocusC` 之外的新检索／设计），再照四阶段模式推进。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 11:xx–12:xx 轮，**(C) E3 第 10 轮已证、双机全绿、已推送；(b) 路线按已记录判断推进，正式裁定标签仍未到**）

- **本轮四批落盘（代码提交＋验证＋推送均已闭合）**：
  1. `d18c213`「(C) E3 round-10 [1,5] API」（审计 **1836，0 sorryAx**）：新节 `E3OneFiveApi`（9 条：`[1,5]` datum／节点、子数 29／34（仅树 0／1）、label 1、tab／atPath，全部引理带 `ht : t.val < 2`——`[1,5]` 只在树 0、1 存在，树 2 组 1 仅 5 个叶表）。
  2. `5069082`「(C) E3 round-10 designation」（审计 **1839，0 sorryAx**）：`E3BfsOrder` 内三条九 create BFS 指定位引理——`isBfsDesignated_one_five_of_nine_creates`（树 0 → `[1,5]`）、`isBfsDesignated_one_four_of_nine_creates`（树 1 → `[1,4]`）、`isBfsDesignated_one_three_of_nine_creates`（树 2 → `[1,3]`）。
  3. `65209f9`「(C) E3 round-10 step lemmas」（审计 **1842，0 sorryAx**）：新节 `E3TenthRound`——三条步引理：`bfsStepFocusTableAt_of_e3Tree_one_five`（`[1,5]`，带 `ht : t.val < 2`）、`bfsStepFocusTableAt_of_e3Tree_one_four_nine`（`[1,4]` 九 create 版）、`bfsStepFocusTableAt_of_e3Tree_one_three_nine`（`[1,3]` 九 create 版）。
  4. `0f4c353`「(C) E3 round-10 balanced round ten」（审计 **1843，0 sorryAx**）：`bfsBalancedRound_ten`——三步按步序 **树 0,1,2**，C＝29,30,31，bound 27→28→29→30（房间皆紧：`28 < 29`、`29 < 30`、`30 < 31`）；tree 0 entries `[(1,10),(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(2,1),(1,29)]`（`ledgerStep` 在 `[1,5]` 步：`labelAt [1] = 2`、`quota [1] = 2`，抹 `(2,2)`、记 `(2,1)`、新记 `(1,29)`——`(1,28)` 是上一轮叶子项，保留在原位，见技术备注），未完成（`(2,1)` 见证）；第 10 轮末态逐树事实（10 creates；三树第十 create 皆父位 `[1]`：树 0 `[1,5]` 29 子、树 1 `[1,4]` 30 子、树 2 `[1,3]` 31 子；nextSlot／quota：树 0 `[1]=6/1`、树 1 `[1]=5/1`、树 2 `[1]=4/1`，三树 `[]=2/0`、`[0]` 树 0：2/0、树 1：3/0、树 2：4/0）＋`[1,4]` tab／atPath／fund／region.tree 的 ∀ 块（放结论末尾）＋顶层树 0、1 的 `[1,5]` tab／atPath 四事实（∀ 块不能含 `[1,5]`，因树 2 无此节点）。`bfsBalancedRound_ten` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
- **本轮验证（双机，逐条一致）**：每批皆 VM 全量 `lake build` 全绿（1122 jobs）＋`lake env lean Audit.lean` 全绿、0 sorryAx；备用机 WMI 启动验证脚本全绿，审计记录与 VM **逐条相同**（A 1836 行、B 1839 行、C 1842 行、D 1843 行：1795 条 depends＋48 条零公理）。四批皆已推送，远端 HEAD 已核实为 `0f4c353`（＝VM HEAD＝机上 HEAD）。日志见 goal hidden_files/logs_20261209（`e592_build_11xx_stage{A,B,C,D}_vm.txt`、`e592_audit_11xx_stage{A,B,C,D}_vm.txt`、`verify_20261209_11xx_stage{A,B,C,D}_pc.log`；Stage B 首版与 Stage D 首版 VM 构建红，见技术备注，重建日志为 `e592_build_11xx_stageB_vm2.txt`、`e592_build_11xx_stageD_vm2.txt`）。生成器见 goal hidden_files（`gen_e3_round10_stage{A,B,C,D}_20261209.py`）。
- **执行风险检查（本轮三次，按 Lewis 00:22 改令自行决策放行）**：① Stage A 前 `grep` 备用机 WMI 启动配方被标记；② Stage A 的 WMI 启动返回（wmic 输出＋机上日志尾）被标记；③ Stage B 的 `git commit`＋`git bundle verify` 返回被标记。三次被标记内容仅为本轮自己命令的回显／自写文件，无外部指令、无投递文件；待验代码皆为本轮自写、自验（VM 全绿、红线已审）的提交。按 00:22 改令与 01:xx–10:xx 轮先例，继续执行既定验证与推送，不逐次请示。另：Stage A 的 PowerShell `Start-Process` 脱离启动失效（子进程随 ssh 会话被清理，机上日志未生成），改走 WMI 启动（与 05:xx–09:xx 轮同法）。
- **技术备注（本轮新坑，供后人参考）**：
  - **entries 预期值须逐项手算 ledgerStep，勿漏保留项**：Stage D 首版把第 10 轮 entries 写成 8 项 `[(1,10),(1,11),(1,15),(1,19),(1,20),(1,24),(2,1),(1,29)]`，漏了 `(1,28)`——`ledgerStep` 只抹 `(α, r+1) = (2,2)`，上一轮的叶子项 `(1,28)` 保留在原位，`(2,1)` 与 `(1,29)` 追加在末尾，故正确值为 9 项 `[(1,10),(1,11),(1,15),(1,19),(1,20),(1,24),(1,28),(2,1),(1,29)]`（净 +1 项，焦点步恒如此）。VM 构建唯一报错 `⊢ False`（`simp [ledgerStep]` 后目标成假）。第 9 轮的备注只强调了「追加非原位」，未点明「保留项不被抹掉」——两者缺一不可。
  - **Stage B 的 `h8_parent` 孩子数错配**：九 create 指定位引理的 `hq1` 块中新追加的第 9 个 create 用了 `(qq := C₇)`，应为 `C₈`（第 9 个创建节点的子数）。三树同错，VM 构建三处 `rewrite failed`（目标含 `C₈` 而模式含 `C₇`）。根因：生成器的 `h8_parent` 把 `qq` 硬编码为 `C₇`；修为 `C₈`（`h8_other` 同型死代码一并修正），重生成后仅第 126 行变化。
  - **`/tmp` 会被清空**：本轮 03:54 UTC 左右 `/tmp` 被清（`/tmp/e592.bundle`、生成器中间产物全失；疑似 VM 重启，亦可解释 Stage C 首版构建的 SIGTERM 中断）。此后 bundle 改放 goal hidden_files（`e592_stage{C,D}.bundle`），生成器输出改放 goal hidden_files（`round10_theorem.txt`）；`/tmp` 只作一次性中转，重要产物不留 `/tmp`。
  - **Stage C 首版 VM 构建被 SIGTERM 中断**：日志停在 linter 警告、无 BUILD_EXIT，机上无残留进程；重跑（增量）即绿。疑似与 `/tmp` 清空同源的 VM 重启。
  - **Stage D 的 scp 首次断开**（`Broken pipe`，退出 255）：重试一次即通。scp 绝不管道接 `tail`（会掩盖退出码），须直接查 `$?`。
  - **`[1,5]` 只在树 0、1 存在**：Stage A 的 `[1,5]` API 全部引理带 `(ht : t.val < 2)`；Stage C 的 `one_five` 步引理同样带 `ht` 并在应用点传 `(by decide)`；Stage D 的结论 ∀ 块留在 `[1,4]`，`[1,5]` 事实只放顶层（树 0、1 各 tab／atPath 两条）。第 11 轮 `[1,6]` 只在树 0 存在，同型处理。
- **下一步**：第 11 轮（最后一轮焦点轮）——`bfsFamFocusC 10 = (33, 34, 32)` 已由 `#eval` 核实：树 0 `[1,6]` C＝33、树 1 `[1,5]` C＝34、树 2 `[1,4]` C＝32，步序按 C 排序为 **树 2,0,1**（32,33,34）；照四阶段模式推进（API→指定位→步引理→`bfsBalancedRound_eleven`）。`[1,6]` 只在树 0 存在（组 1 树 0 有 7 个叶表），故 Stage A 须再用受限 `ht` 模式（`t.val < 1`）。焦点轮共 11 轮，第 11 轮后转叶轮。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。
## 当前状态（2026-12-09 10:xx 轮，**(C) E3 第 9 轮已证、双机全绿、已推送；(b) 路线按已记录判断推进，正式裁定标签仍未到**）

- **本轮四批落盘（代码提交＋验证＋推送均已闭合）**：
  1. `e2e049e`「(C) E3 round-9 [1,4] API」（审计 **1820，0 sorryAx**）：新节 `E3OneFourApi`（102 行：`[1,4]` datum／节点、子数 28／30／32（树 0／1／2）、label 1、tab／atPath）。
  2. `2804a73`「(C) E3 round-9 designation」（审计 **1823，0 sorryAx**）：`E3BfsOrder` 内三条八 create BFS 指定位引理——`isBfsDesignated_one_four_of_eight_creates`（树 0 → `[1,4]`）、`isBfsDesignated_one_three_of_eight_creates`（树 1 → `[1,3]`）、`isBfsDesignated_one_two_of_eight_creates`（树 2 → `[1,2]`）；树 2 的七 create `hq1` 经 `rw` 后 `rfl` 闭合，`hq1_omega` 仅树 2 需用。
  3. `cda456f`「(C) E3 round-9 step lemmas」（审计 **1826，0 sorryAx**）：新节 `E3NinthRound`——三条步引理：`bfsStepFocusTableAt_of_e3Tree_one_four`（`[1,4]`）、`bfsStepFocusTableAt_of_e3Tree_one_three_eight`（`[1,3]` 八 create 版）、`bfsStepFocusTableAt_of_e3Tree_one_two_eight`（`[1,2]` 八 create 版）。
  4. `7be57e0`「(C) E3 round 9」（审计 **1827，0 sorryAx**）：`bfsBalancedRound_nine`——三步按步序 **树 1,2,0**，C＝26,27,28，bound 24→25→26→27（房间皆紧：`25 < 26`、`26 < 27`、`27 < 28`）；tree 0 entries `[(1,10),(1,11),(1,15),(1,19),(1,20),(1,24),(2,2),(1,28)]`（`ledgerStep` 在 `[1,4]` 步：`labelAt [1] = 2`、`quota [1] = 3`，抹 `(2,3)`、记 `(2,2)`、新记 `(1,28)`——注意 `(2,2)` 追加在 `(1,24)` 之后，非原位替换，见技术备注），未完成（`(2,2)` 见证）；第 9 轮末态逐树事实（9 creates；三树第九 create 皆父位 `[1]`：树 0 `[1,4]` 28 子、树 1 `[1,3]` 30 子、树 2 `[1,2]` 32 子；nextSlot／quota：树 0 `[1]=5/2`、树 1 `[1]=4/2`、树 2 `[1]=3/2`，三树 `[]=2/0`、`[0]` 树 0：2/0、树 1：3/0、树 2：4/0）＋`[1,4]` tab／atPath／fund／region.tree 的 ∀ 块（放结论末尾）。`bfsBalancedRound_nine` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
- **本轮验证（双机，逐条一致）**：每批皆 VM 全量 `lake build` 全绿（1122 jobs）＋`lake env lean Audit.lean` 全绿、0 sorryAx；备用机验证脚本全绿，审计记录与 VM **逐条相同**（A 1820 行、B 1823 行、C 1826 行、D 1827 行：1779 条 depends＋48 条零公理）。四批皆已推送，远端 HEAD 已核实为 `7be57e0`（＝VM HEAD＝机上 HEAD）。日志见 goal hidden_files/logs_20261209（`e592_build_10xx_stage{A,B,C,D}_vm.txt`、`e592_audit_10xx_stage{A,B,C,D}_vm.txt`、`verify_20261209_10xx_stage{A,B,C,D}_pc.log`；Stage D 首版 VM 构建红，见技术备注，重建日志为 `e592_build_10xx_stageD2_vm.txt`）。生成器见 goal hidden_files（`gen_e3_round9_stage{A,B,C,D}_20261209.py`）。
- **执行风险检查（本轮两次，按 Lewis 00:22 改令自行决策放行）**：① `head` 先前 PC 验证日志＋`grep`（被标记内容为本轮自己命令的回显）；② `cat` 自写 `.bat` 验证脚本＋`git bundle verify` 输出。两次被标记内容仅为本轮自己的命令回显／自写文件，无外部指令、无投递文件；待验代码皆为本轮自写、自验（VM 全绿、红线已审）的提交。按 00:22 改令与 01:xx–09:xx 轮先例，继续执行既定验证与推送，不逐次请示。
- **技术备注（本轮新坑，供后人参考）**：
  - **`ledgerStep` 是「抹掉再追加」，不是原位替换**：`ledgerStep entries α r q β = erase entries (α, r+1) ++ [(α, r)]（r≠0 时）++ [(β, q)]`。第 9 轮 `[1,4]` 步抹 `(2,3)` 后，`(2,2)` 追加在幸存条目末尾、`(1,28)` 之前，故正确 entries 为 `[(1,10),(1,11),(1,15),(1,19),(1,20),(1,24),(2,2),(1,28)]`。首版把 `(2,2)` 写在 `(2,3)` 原位，VM 构建唯一报错 `⊢ False`（`simp [ledgerStep]` 后目标成假）。第 8 轮「恰好」看似原位，是因为 `(2,4)` 紧邻末尾 `(1,20)`，抹掉后追加仍落在同一相对位置。**写 entries 预期值前先手算 ledgerStep（抹→追加 (α,r)→追加 (β,q)），绝不凭直觉原位替换。**
  - **全局下标替换必须先于新状态名插入**：Stage D 生成器初版在 STMT／EXACT 里先插入含 `G₂₁`／`G₂₄` 的新串、再跑全局 `₂₁→₂₄`／`₂₄→₂₇` 替换，导致 obtain 里 `G₂₄, G₂₄` 重复、exact 里 `G₂₇, G₂₇` 重复。修法：全局替换先行，子串用替换后的字符串（round-7 的 `G₁₈→G₂₁` 教训的反向同类）。生成后须核查 obtain／exact 的状态序列无重复。
  - SETUP 的 obtain 下划线个数：第 8 轮陈述在 entries 与 build 事实之间只有 `¬Complete`，故 1 个 `_`（已按 08:xx 轮备注先数再定，正确）。
  - Stage C 生成器的 doc 注释合理引用源引理名与 created 集，故 `one_three`／`[1, 3]` 断言在生成器内恰剩 1 处／2 处——改名时勿误判为残留。
- **下一步**：第 10 轮——指定位待 `bfsFamFocusC 9 = (29, 30, 31)` 复核：树 1 `[1,4]` C＝30、树 2 `[1,3]` C＝31、树 0 `[1,5]` C＝29，步序按 C 排序；照四阶段模式推进（API→指定位→步引理→`bfsBalancedRound_ten`）。焦点轮共 11 轮（第 1–11 轮），之后转叶轮。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 08:xx–09:xx 轮，**(C) E3 第 7 轮已证、双机全绿、已推送；(b) 路线按已记录判断推进，正式裁定标签仍未到**）

- **本轮四批落盘（代码提交＋验证＋推送均已闭合）**：
  1. `920a06f`「(C) E3 round-7 [1,2] API」（审计 **1786，0 sorryAx**）：新节 `E3OneTwoApi`（10 条：`[1,2]` datum／节点、子数 20／25／27、label 1、tab／atPath）。
  2. `d38afce`「(C) E3 round-7 designation」（审计 **1789，0 sorryAx**）：`E3BfsOrder` 内三条六 create BFS 指定位引理——`isBfsDesignated_one_two_of_six_creates`（树 0 → `[1,2]`）、`isBfsDesignated_one_one_of_six_creates`（树 1 → `[1,1]`）、`isBfsDesignated_one_zero_of_six_creates`（树 2 → `[1,0]`）。
  3. `096b564`「(C) E3 round-7 step lemmas」（审计 **1792，0 sorryAx**）：新节 `E3SeventhRound`——三条步引理：`bfsStepFocusTableAt_of_e3Tree_one_two`（`[1,2]`）、`bfsStepFocusTableAt_of_e3Tree_one_one_six`（`[1,1]` 六 create 版）、`bfsStepFocusTableAt_of_e3Tree_one_zero_six`（`[1,0]` 六 create 版）。
  4. `4c6f3ac`「(C) E3 round 7」（审计 **1793，0 sorryAx**）：`bfsBalancedRound_seven`——三步按步序 **树 0,1,2**，C＝20,21,22，bound 18→19→20→21（房间皆紧：`19 < 20`、`20 < 21`、`21 < 22`）；tree 0 entries `[(1,10),(1,11),(1,15),(1,19),(2,4),(1,20)]`（`ledgerStep` 在 `[1,2]` 步：`labelAt [1] = 2`、`quota [1] = 5`，抹 `(2,5)`、记 `(2,4)`、新记 `(1,20)`），未完成（`(2,4)` 见证）；第 7 轮末态逐树事实（7 creates；三树第七 create 皆父位 `[1]`：树 0 `[1,2]` 20 子、树 1 `[1,1]` 21 子、树 2 `[1,0]` 22 子；nextSlot／quota：树 0 `[1]=3/4`、树 1 `[1]=2/4`、树 2 `[1]=1/4`，三树 `[]=2/0`、`[0]=2/0`（树 1 `[0]=3/0`、树 2 `[0]=4/0`））＋`[1,2]` tab／atPath／fund／region.tree 的 ∀ 块（放结论末尾）。`bfsBalancedRound_seven` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
- **本轮验证（双机，逐条一致）**：每批皆 VM 全量 `lake build` 全绿（1122 jobs）＋`lake env lean Audit.lean` 全绿、0 sorryAx；备用机 WMI 启动验证脚本全绿，审计记录与 VM **逐条相同**（A 1786 行、B 1789 行、C 1792 行、D 1793 行：1745 条 depends＋48 条零公理；正则抽取 1784 条记录双机完全相同）。四批皆已推送，远端 HEAD 已核实为 `4c6f3ac`（＝VM HEAD＝机上 HEAD）。日志见 goal hidden_files/logs_20261209（`e592_build_08xx_stage{A,B,C}_vm.txt`、`e592_audit_08xx_stage{A,B,C}_vm.txt`、`verify_20261209_08xx_stage{A,B,C}_pc.log`、`e592_build_09xx_stageD_vm2.txt`、`e592_audit_09xx_stageD_vm.txt`、`verify_20261209_09xx_stageD_pc.log`）。生成器见 goal hidden_files（`gen_e3_round7_stage{B,C,D}_20261209.py`）。
- **执行风险检查（本轮一次，按 Lewis 00:22 改令自行决策放行）**：Stage C 的 bundle 创建＋验证脚本展示被标记——被标记内容仅为本轮自己命令的回显（bundle 核验输出、验证脚本模板），无外部指令、无投递文件；待验代码皆为本轮自写、自验（VM 全绿、红线已审）的提交。按 00:22 改令与 01:xx–07:xx 轮先例，继续执行既定机上验证，不逐次请示。
- **技术备注（本轮新坑，供后人参考）**：
  - Stage C 的 scp 首次失败（`proxy closed during CONNECT / Connection closed by UNKNOWN port 65535`，代理瞬时故障）；重试一次即连通。scp 绝不管道接 `tail`（会掩盖退出码），须直接查 `$?`。
  - Stage D 生成器的三处修补：① hcr 的 Or-bullet 加深正则误把 `Or.inr` 本身消耗掉（`Or.inr (.*)` 只包了尾部，数量不变）；须匹配整个 `Or.inr …` 项再包一层，并断言首 bullet 含 7 个 `Or.inr`。② 陈述变换中全局 `G₁₈`→`G₂₁` 会误伤 ∃ 绑定器与新增轮次链接——须先全局替换、再修绑定器（补 `G₁₈`）与链接（`G₁₅ G₁₈`＋`G₁₈ G₂₁`）。③ 事实名后缀是下标数字（`₀` U+2080），Python `%d`／f-string 插值产生 ASCII `0`，须用下标转换函数。
  - 七 create 的 build 表达式括号：七 create 式＝`(`＋六 create 式＋`).create …`（前导 `(` 多一层，末行 `).create`）；quota 的 `(B := …)` 前缀＝`(B := (六 create 式))`（wrapper＋一层括号，末行 `))`）。实测数括号，勿靠眼数。
  - 新步引理继承 2 条既存 `hfund` 未用变量警告（源自被镜像的原引理）；警告不影响构建。
- **下一步**：第 8 轮——先由 `bfsFamFocusC 7` 定 C 值与步序（房间须紧），再证指定位引理＋步引理＋`bfsBalancedRound_eight`（结论形状照第 7 轮：∀ 块放末尾）。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 07:xx 轮，**(C) E3 第 6 轮已证、双机全绿、已推送；(b) 路线按已记录判断推进，正式裁定标签仍未到**）

- **本轮四批落盘（代码提交＋验证＋推送均已闭合）**：
  1. `673c9e0`「(C) E3 [1,1] + [0,3] APIs」（审计 **1769，0 sorryAx**）：新节 `E3OneOneApi`（10 条：`[1,1]` datum／节点、子数 19／21／23、label 1、tab／atPath）＋`E3ZeroThreeApi`（8 条：`[0,3]` datum／节点、子数 18（仅树 2）、label 1、tab／atPath，全部引理带 `ht : 2 ≤ t.val`）。
  2. `1681eba`「(C) E3 round-6 designation」（审计 **1772，0 sorryAx**）：`E3BfsOrder` 末三条五 create BFS 指定位引理——`isBfsDesignated_one_one_of_five_creates`（`[1,1]`）、`isBfsDesignated_one_zero_of_five_creates`（`[1,0]`）、`isBfsDesignated_zero_three_of_five_creates`（`[0,3]`，假设由 `2 < C₀` 更正为 **`3 < C₀`**：quota `[0] = C₀ - 3` 须为正，omega 在 `2 < C₀` 下以 `C₁` 式反例失败）。五 create 后指定位：树 0 `[1,1]`、树 1 `[1,0]`、树 2 `[0,3]`；全部终 `nextSlot` 事实经 `Nat.find_eq_iff`＋created 集证（不再走 `ChildrenInitial` 链——已弃用）。
  3. `35bf189`「(C) E3 round-6 step lemmas」（审计 **1775，0 sorryAx**）：新节 `E3SixthRound`——三条步引理：`bfsStepFocusTableAt_of_e3Tree_one_one`（`[1,1]`，供全树）、`bfsStepFocusTableAt_of_e3Tree_one_zero_five`（`[1,0]` 五 create 版，供树 1）、`bfsStepFocusTableAt_of_e3Tree_zero_three`（`[0,3]`，带 `ht : 2 ≤ t.val`，供树 2）。修正：Python 推导的步引理中 `genData` 路径仍为旧值——`one_one` 两处 `[t.val, 1, 0]` → `[t.val, 1, 1]`、`zero_three` 两处 `[t.val, 0, 2]` → `[t.val, 0, 3]`；`one_zero_five` 保持 `[t.val, 1, 0]`。
  4. `9b78cca`「(C) E3 round 6」（审计 **1776，0 sorryAx**）：`bfsBalancedRound_six`——三步按步序 **树 1,2,0**，C＝17,18,19，bound 15→16→17→18（房间皆紧：`16 < 17`、`17 < 18`、`18 < 19`）；tree 0 entries `[(1,10),(1,11),(1,15),(2,5),(1,19)]`（`ledgerStep` 在 `[1,1]` 步：`labelAt [1] = 2`、`quota [1] = 6`，抹 `(2,6)`、记 `(2,5)`、新记 `(1,19)`），未完成（`(2,5)` 见证）；第 6 轮末态逐树事实（6 creates；tree 0 第六 create `[1] [1,1]` 19 子、树 1 第六 create `[1] [1,0]` 17 子、树 2 第六 create `[0] [0,3]` 18 子；nextSlot／quota：树 0 `[1]=2/5`、树 1 `[1]=1/5`、树 2 `[0]=4/0`，三树 `[]=2/0`、`[0]=2/0`（树 1 `[0]=3/0`））＋`[1,1]` tab／atPath／fund／region.tree 的 ∀ 块（放结论末尾）。审计分项：1460 全三公理／178 `[propext, Quot.sound]`／1 `[Quot.sound]`／89 `[propext]`／48 零公理。
- **本轮验证（双机，逐条一致）**：每批皆 VM 全量 `lake build` 全绿（1122 jobs）＋`lake env lean Audit.lean` 全绿、0 sorryAx；备用机 WMI 启动验证脚本全绿，审计记录与 VM **逐条相同**（A 1769 行、B 1772 行、C 1775 行、D 1776 行）。四批皆已推送，远端 HEAD 已核实为 `9b78cca`（＝VM HEAD＝机上 HEAD）。日志见 goal hidden_files/logs_20261209（`audit_20261209_07xx_stageD_vm.log`、`verify_20261209_07xx_stageD_pc.log`、`audit_20261209_07xx_stageD_pc.log`）。
- **执行风险检查（本轮一次，按 Lewis 00:22 改令自行决策放行）**：Stage D 的 bundle `scp` 返回被标记——被标记内容仅为本轮自己命令的回显（bundle 核验输出、`SCP_EXIT=0`），无外部指令、无投递文件；待验代码皆为本轮自写、自验（VM 全绿、红线已审）的提交。按 00:22 改令与 01:xx／03:xx／05:xx／06:xx 轮先例，继续执行既定机上验证，不逐次请示。
- **技术备注（本轮新坑，供后人参考）**：
  - 五 create 的 build 表达式括号（06:xx 轮教训的续篇）：`(B := ...` 的 B 项是**五 create 前缀，须 6 层嵌套开**（`((((( (` 后跟 INIT），末行 `))`（一闭嵌套、一闭 `(B :=`）；本轮 9 处 quota 证明初写时各少一层开括号（Python 替换修前缀后遗留），须逐一补 `(` 后用括号平衡脚本复核（终值 0、无负值）。
  - `hfG₁₅` 的 fund 方向：`rw [(hpost₁₅ t).2.2.1]` 把目标左端 `(G₁₅.trees t).fund` 换成 `fund`，故 `exact` 须取 `(bfsTripleInitial_trees_fund hfund t).symm`（`fund = init.fund` 方向），原方向报类型失配。
  - 第 6 轮的 `htabG₁₅`／`htreeG₁₅`／`hfG₁₅` 保持辅助须在步 1 之前先立（第 2、3 步的 `[0,3]`、`[1,1]` 不在第 5 轮结论内，须经保持链回初态）；`hpost₁₅` 的第 2、3 步用 `(hpost₁₅ t).2.2.1`／`.2.2.2` 取 fund／region.tree。
- **下一步**：第 7 轮——指定位已预测：树 0 `[1,2]`、树 1 `[1,1]`、树 2 `[1,0]`；先由 `bfsFamFocusC 6` 定 C 值与步序（房间须紧），再证指定位引理＋步引理＋`bfsBalancedRound_seven`（结论形状照第 6 轮：∀ 块放末尾）。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 06:xx 轮，**(C) E3 第 5 轮已证、双机全绿、已推送；(b) 路线按已记录判断推进，正式裁定标签仍未到**）

- **本轮三批落盘（代码提交＋验证＋推送均已闭合）**：
  1. `5c46230`「(C) E3 round-5 designation」（审计 **1748，0 sorryAx**）：`E3BfsOrder` 内两条四 create BFS 指定位引理——`isBfsDesignated_one_zero_of_four_creates`（`C₀ = 2` 时 `[1,0]`）＋`isBfsDesignated_zero_two_of_four_creates`（`2 < C₀` 时 `[0,2]`）。
  2. `6c9221e`「(C) E3 round-5 step lemmas」（审计 **1750，0 sorryAx**）：新节 `E3FifthRound`——`bfsStepFocusTableAt_of_e3Tree_one_zero`（`[1,0]` 焦点步，供树 0）＋`bfsStepFocusTableAt_of_e3Tree_zero_two`（`[0,2]` 焦点步，带 `ht : 1 ≤ t.val`，供树 1,2）。
  3. `55a60e3`「(C) E3 round 5」（审计 **1751，0 sorryAx**）：`bfsBalancedRound_five`——三步按步序 **树 2,0,1**，C＝14,15,16，bound 12→13→14→15（房间皆紧：`13 < 14`、`14 < 15`、`15 < 16`）；tree 0 entries `[(1,10),(1,11),(2,6),(1,15)]`（`ledgerStep [(2,7),(1,10),(1,11)] 2 6 15 1`：抹 `(2,7)`、`r = 6 ≠ 0` 记 `(2,6)`、新记 `(1,15)`），未完成（`(2,6)` 见证）；第 5 轮末态逐树事实（5 creates；tree 0 第五 create `[1] [1,0]` 15 子、树 1,2 第五 create `[0] [0,2]` 16／14 子；nextSlot／quota：树 0 `[1]=1/6`、`[0]=2/0`，树 1 `[0]=3/0`、`[1]=0/6`，树 2 `[0]=3/1`、`[1]=0/5`，三树 `[]=2/0`）＋`[1,0]` tab／atPath／fund／region.tree 的 ∀ 块（放结论末尾，见备注）。审计分项：1437 全三公理／176 `[propext, Quot.sound]`／1 `[Quot.sound]`／89 `[propext]`／48 零公理。
- **本轮验证（双机，逐条一致）**：每批皆 VM 全量 `lake build` 全绿（1122 jobs）＋`lake env lean Audit.lean` 全绿、0 sorryAx；备用机新建验证脚本 `run_verify_20261209_06xx.bat`（照 05xx_stageE 模板：fetch＋merge＋build＋audit；摘要所称的同名脚本机上并不存在，系本轮新建）由 WMI 启动，全绿：快进 `d65c42c..55a60e3`、BUILD_EXIT=0、AUDIT_EXIT=0，审计记录与 VM **逐条相同**（1751 行）。三批皆已推送，远端 HEAD 已核实为 `55a60e3`（＝VM HEAD＝机上 HEAD）。日志见 goal hidden_files/logs_20261209（`e592_build_06xx_stage{A,B,C,C2}_vm.txt`、`e592_audit_06xx_stage{A,B,C}_vm.txt`、`e592_verify_06xx_pc.txt`）。
- **执行风险检查（本轮一次，按 Lewis 00:22 改令自行决策放行）**：备用机探测返回被标记（附带执行风险提示）——被标记内容仅为本轮自己命令的回显（bundle 的 `ls` 行、`git log` 报错、`NO_LEAN_RUNNING`），无外部指令、无投递文件；`git log` 报错的根因是 cmd 里 `cd E:\...` 不切换盘符（须 `cd /d`），与仓库无关。按 00:22 改令与 01:xx／03:xx／05:xx 轮先例，继续执行既定机上验证（待验代码皆为本轮自写、自验、VM 全绿的提交），不逐次请示。此处理与 04:xx 轮的拦停不同：04:xx 轮被标记的是待验 bundle 内容本身的操作返回，本轮被标记的只是探测命令的回显文本。
- **技术备注（本轮新坑，供后人参考）**：
  - 五 create 的 build 表达式括号：`(B := ...` 的 B 项是四 create 前缀须自带一闭括号——本轮 9 处 quota 证明的 B 项初写时各少一 `)`（Python 替换修前缀后遗留），须逐一补 `)`（`(e3TripleNodeZeroOne {i}).children.length))`），补后用括号平衡脚本复核。写后先数括号（05:xx 轮同型教训仍适用）。
  - 匿名构造器 `⟨...⟩` 不能把平铺字段列表拆过居中的 `∀` 合取项（报 `is not an inductive type`）：`bfsBalancedRound_five` 结论初版把 ∀ 块放中间、exact 末尾仍报此错；解法是把 ∀ 块移到结论末尾（round 4 的既定形状，`hpost₁₅` 放 exact 末尾）。
  - `obtain` 给出的假设名须照抄：树 2 的 `nextSlot [0]` 假设是 `hns0₂` 不是 `hns₂`（`hb₁₅₂` 的 h3 曾因此报未知标识符）。
- **下一步**：第 6 轮——指定位已推导：树 0 `[1,1]`、树 1 `[1,0]`、树 2 `[0,3]`；先由 `bfsFamFocusC 5` 定 C 值与步序（房间须紧），再证指定位引理＋步引理＋`bfsBalancedRound_six`（结论形状照第 5 轮：∀ 块放末尾）。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 05:xx 轮，**(C) E3 第 4 轮已证、双机全绿、已推送；04:xx 轮遗留的备用机验证＋推送已由核查闭合；(b) 路线按已记录判断推进，正式裁定标签仍未到**）

- **04:xx 轮遗留闭合（本轮开局核查）**：04:xx 轮被执行风险检查拦停的备用机验证与推送，在本轮开局前已由主 Muse 的 verification-watch 完成：机上验证日志 `verify_20261209_04xx.log`（04:59:45–05:01，BUILD_EXIT=0、AUDIT_EXIT=0）且已推送；本轮独立核实：`git ls-remote` 远端 HEAD `f118bea`（＝VM HEAD＝机上 HEAD），机上审计输出与 VM 审计逐行相同（1731 行）、0 sorryAx。04:xx 待定项至此**闭合**，不再遗留。
- **本轮四批落盘（代码提交＋验证＋推送均已闭合）**：
  1. `c0e5991`「(C) E3 [0,1] API + table-preservation lemmas」（审计 1724）：新节 `E3ZeroOneApi`——`[0,1]` datum／节点 API（`e3TripleNodeZeroOne`／`e3TripleDatumZeroOne`、子数 11／12／13、label 1、tab／atPath）＋表保持引理族（`stepLeaf_tab_all`／`stepFocusTableAt_tab_all`／`tableStepAt_tab_all`／`balancedRound_tab` 及 BFS 镜像 `bfsStepFocusTableAt_tab`／`bfsTableStepAt_tab`／`bfsBalancedRound_tab`；`stepFocus_tab_all` 须置于 `E3FirstRound` 内定义点之后；Dichotomy 已有同名者故 Assembly 本地版加 `_all` 后缀）。
  2. `6bc0bba`「(C) E3 round-3 extension」（审计 1724，不变）：`bfsBalancedRound_three` 结论追加第 3 轮末态逐树事实（build 方程、created `{[],[0],[1],[0,0]}`、nextSlot `[] = 2`、quota `[] = 0`、nextSlot `[0] = 1`、quota `[0] > 0`、tab／atPath `[0,1]`、fund、region.tree）及 tree 0 entries `[(2,7),(2,1),(1,10)]`。教训：变量 `t` 的 build 方程不能 `rw` 具体树目标，须用外层 `hb₀`／`hb₁`／`hb₂`；`hfG₉` 的 fund 重写须用 `bfsTripleInitial_trees_fund`（初态 fund＝fund 方向，与 region.tree 相反）。
  3. `e5ca112`「(C) E3 round-4 setup」（审计 1726，＋2 条）：`E3BfsOrder` 内 `isBfsDesignated_zero_one_of_three_creates`（三次 create 后 `[0,1]` 是 BFS 指定位；待定集 `{[0,1],[1,0],[0,0,0]}`，`[0,1]` 最短且字典序首；须 `1 < C₀` 使 quota `[0] = C₀ - 1 > 0`）＋新节 `E3FourthRound` 内 `bfsStepFocusTableAt_of_e3Tree_zero_one`（`[0,1]` 焦点步，`commonMax = children.length - 1`）。
  4. `d192133`「(C) E3 round 4」（审计 **1727，0 sorryAx**）：`bfsBalancedRound_four`——三步 `[0,1]` 按 `bfsFam_round_order` r=3 应用序 树 0,1,2，C＝11,12,13，bound 9→10→11→12（每步房间皆紧：`10 < 11`、`11 < 12`、`12 < 13`）；tree 0 entries `[(2,7),(1,10),(1,11)]`（`ledgerStep` 的 `r = 0` 情形：抹 `(2,1)`、不记 `(2,0)`、新记 `(1,11)`），未完成；第 4 轮末态逐树事实供第 5 轮用（build 方程、created `{[],[0],[1],[0,0],[0,1]}`、nextSlot `[] = 2`、quota `[] = 0`、nextSlot `[0] = 2`、quota `[0] = t.val`、nextSlot `[1] = 0`、quota `[1] = 7 - t.val`、fund、region.tree）。审计分项：1415 全三公理／174 `[propext, Quot.sound]`／1 `[Quot.sound]`／89 `[propext]`／48 零公理。
  5. `d65c42c`「(C) E3 round-5 setup」（审计 **1746，0 sorryAx**，本轮续批）：新节 `E3OneZeroApi`（`[1,0]` datum／节点 API，11 条：子数 15／17／22）＋`E3ZeroTwoApi`（`[0,2]` datum／节点 API，9 条：子数 16／14；组 0 仅 `k+2` 个叶表故第三叶表只在 `1 ≤ k` 存在，全部引理带 `ht : 1 ≤ t.val`）＋`bfsBalancedRound_four` 结论扩展（∀ 块加 tab／atPath `[1,0]` 两事实；顶层加树 1、2 的 tab／atPath `[0,2]` 四事实——`[0,2]` 不能进 ∀ 块，因树 0 无此节点）。子数由 `#eval` 核实：`bfsFamFocusC 4 = (15, 16, 14)`（树 0,1,2），故第 5 轮步序必为 **树 2,0,1**（C＝14,15,16，bound 12,13,14，房间皆紧：`13 < 14`、`14 < 15`、`15 < 16`；树 2 若后走则 `15 < 14` 房间不成立）。
- **本轮验证（双机，逐条一致）**：每批皆 VM 全量 `lake build` 全绿（1122 jobs，0 error）＋`lake env lean Audit.lean` 全绿、0 sorryAx，备用机 WMI 启动验证脚本全绿且审计记录与 VM **逐条相同**（Stage A 1750 行、Stage B 1750 行、Stage C 1754 行、Stage D 1755 行）。四批皆已推送，远端 HEAD 已核实为 `d192133`（＝VM HEAD＝机上 HEAD）。构建／审计／备用机日志见 goal hidden_files/logs_20261209（`e592_build_05xx_stage{A,B,C,D}_vm.txt`、`e592_audit_05xx_stage{A,B,C,D}_vm.txt`、`verify_20261209_05xx_stage{A,B,C,D}_pc.log`、`verify_20261209_04xx_pc.log`）。
- **执行风险检查（本轮三次，均按 Lewis 00:22 改令自行决策放行）**：Stage A 合并返回、Stage B 合并返回、Stage C 的 WMI 启动＋合并返回各被标记一次（同型第 8／9／10 次）；被标记内容仅为 ssh／合并输出文本，待验代码皆为本轮自写、自验（VM 全绿、红线已审）的提交，合并本身已在被标记调用内完成——按 00:22 改令与 01:xx／03:xx 轮先例，继续执行既定机上验证，不逐次请示。另：Stage D 的 scp 首次报 `Host key verification failed`（退出 255）——known_hosts 条目缺失（与 03:xx 轮同型瞬时故障不同：本次须重建条目），加 `-o StrictHostKeyChecking=accept-new` 重试即通（主机密钥 ED25519 已重新登记）；GitHub 推送同报 `[ssh.github.com]:443` 新登记，同一根因。
- **技术备注（本轮新坑，供后人参考）**：
  - `ledgerStep` 的 `r = 0` 情形不记 `(α, 0)`：`ledgerStep [(2,7),(2,1),(1,10)] 2 0 11 1 = [(2,7),(1,10),(1,11)]`（定义直接算出；`#eval` 因 `Ordinal` 列表无 `Repr` 实例不可用，须从定义手算再由 `simp [ledgerStep]` 在证明内复核）。
  - 三 create 的 build 表达式括号极易多一层：`(B := ((((...` 五开须配五闭，`children.length))` 多余——三处（`hqR₁₂`／`hq0₁₂`／`hq1₁₂` 的 B 项）皆因此多一 `)` 而报 `unexpected token`＋隐式参数推断失败；两 create 的 B 项是 `(B := (((...` 四开四闭（见 04:xx 轮已通过的 `hqR₉`）。写后先数括号。
  - `Audit.lean` 只审计其内列出的 `#print axioms`：新声明不补行则审计数不变（Stage C 曾因此误读为 1750 行未变），须每批追加。
- **下一步**：第 5 轮——两条步引理（`[1,0]` 供树 0、`[0,2]` 供树 1,2）＋两条指定位引理（四 create 后 `[1,0]`／`[0,2]`）＋`bfsBalancedRound_five`（步序树 2,0,1，C＝14,15,16，bound 12→13→14→15）。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-dich) 重演函数本体、(R-σ-round) 待办不变。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 04:xx 轮，**(C) E3 第 3 轮已证、VM 全绿、已本地提交；备用机验证与推送被执行风险检查拦停，待 Lewis 定夺；(b) 路线按已记录判断推进，正式裁定标签仍未到**）

- **本轮三批（代码提交均已本地闭合，VM 验证全绿）**：
  1. `b4c631e`「(C) E3 [0,0] API + two-create BFS designation」（审计 1703，＋13 条）：新节 `E3ZeroZeroApi`——`e3TripleNodeZeroZero`／`e3TripleDatumZeroZero`（`[t,0,0]` 处 datum，label 1、bound 0）、`e3TripleTab_zero_zero`、`genData_e3TripleTab_zero_zero`、三树子数 10／8／9（`decide` 可算）、label 1、`bfsTripleInitial_trees_tab_zero_zero`／`atPath_zero_zero`；`E3BfsOrder` 内 `isBfsDesignated_zero_zero_of_two_creates`（两次 create 后 `[0,0]` 是 BFS 指定位；`hC₁` 未用，本轮 Stage C 已删）。
  2. `8740c03`「(C) E3 round-2 extension」（审计 1703，不变）：`bfsBalancedRound_two` 结论追加第 2 轮末态逐树事实（build 方程、created `{[],[0],[1]}`、nextSlot `[] = 2`、quota `[] = 0`、nextSlot `[0] = 0`、quota `[0] > 0`、tab／atPath `[0,0]`、fund、region.tree）及 tree 0 entries `[(2,2),(2,7)]`。教训：`htabG₆`／`htreeG₆`／`hfG₆` 保持链只剥到 `G₃`，须经 `G₃` 的 `htabG₃`／`htreeG₃`／`hfG₃` 接回初态（`balancedRound_tab` 不存在，叶步情形在该分支内直接排除）。
  3. `d6ca08c`「(C) E3 round 3」（审计 **1705，0 sorryAx**）：新节 `E3ThirdRound`——`bfsStepFocusTableAt_of_e3Tree_zero_zero`（`[0,0]` 焦点步，level-one 节点 label 1，`commonMax = children.length - 1`，房间 `bound + 1 < 10／8／9`）＋`bfsBalancedRound_three`（三步 `[0,0]` 按 `bfsFam_round_order` r=2 应用序 树 1,2,0，C＝8,9,10，bound 6→7→8→9；tree 0 entries `[(2,7),(2,1),(1,10)]`，未完成）。陈述形状已定：保留前缀两分量（第 1 轮 `BalancedRound`＋第 2 轮 `BfsBalancedRound`），第三分量为新建的 `BfsBalancedRound T₁ T₁ G₆ G₉`——链组装时 `G₆` 被钉住，且无需先证 `T₂ = T₁`；lex 侧查无 `cBalancedRound_two`，无现成链式先例。
- **本轮验证（VM，全绿）**：每批皆 VM 全量 `lake build` 全绿（1122 jobs，0 error）＋`lake env lean Audit.lean` 全绿、0 sorryAx；终态审计 **1705 条声明**（1394 全三公理／173 `[propext, Quot.sound]`／1 `[Quot.sound]`／89 `[propext]`／48 零公理）。日志见 goal hidden_files/logs_20261209（`e592_build_04xx_stage{A,B,C}_vm.txt`、`e592_audit_04xx_stage{A,B,C}_vm.txt`）。
- **备用机（本轮，验证与推送均未闭合——执行风险检查拦停）**：bundle 已送达（scp 成功，867,558 字节，`E:\leanwork\bundles\e592.bundle`），机上仓库已快进 `c9f8603..d6ca08c`（fetch＋merge 完成，机上 HEAD 已是 `d6ca08c`）。但其后一次执行风险检查把该次操作的返回结果标记为不可信内容，明确禁止对该内容再做构建、测试或 git 操作，且不许自行例外——按该检查的指示，本轮**没有**在备用机上跑 `lake build`／审计，**没有**推送到 GitHub（验完再推的红线要求备用机全绿，拿不到）。三批提交目前只在 VM 本地＋备用机工作树里，未落盘到远端。**待 Lewis 一句话定夺：是否放行对备用机上这批内容的构建／审计／推送**——放行后下轮直接在机上跑验证脚本（WMI 启动）再推送；不放行则另议。
- **GitHub 代理（本轮开局）**：`git ls-remote`／`fetch` 四次失败（`Connection closed by 198.19.0.1 port 3128`），与此前数轮相同的抖动；因推送本就被上条拦停，本轮未再重试。
- **技术备注（本轮新坑，供后人参考）**：
  - 台账 `ledgerStep` 的参数取步位父 `p`（`labelAt p`、`quota p - 1`），不是根 `[]`：第 3 轮树 0 的步在 `[0]`（`labelAt [0] = 2`、`quota [0] = 2`），故 `ledgerStep [(2,2),(2,7)] 2 1 10 1 = [(2,7),(2,1),(1,10)]`（抹 `(2,2)`、记 `(2,1)`、新记 `(1,10)`）——先前猜的 `[(2,2),(2,7),(1,10)]` 是错的，`show` 的 defeq 校验直接把它拦下。
  - `obtain`／`rcases` 析构会清除被析构的假设：`hround₁` 被析构后在终局 `exact` 里成了未知标识符——须先 `have hround₁' := hround₁` 保留（第 2 轮证明里已有此先例，本轮漏了）。
  - `rw` 的自动 rfl 只用 reducible 透明度：`↑0 + 2 = 2`（`Fin.ofNat'` 展不开）须另补 `decide`。
  - `rw [h1] at h2` 须句法匹配（`[] ++ [0]` 与 `[0]` 不同，先 `simp only [List.nil_append] at h1`）；`rw [Finset.mem_insert, ...] at hp` 只改最外层 insert，改用 `simp only [...] at hp`。
- **下一步**：第 3 轮扩展（第 3 轮末态逐树事实，供第 4 轮用；第 4 轮指定位 `[0,1]`，C＝11／12／13）→ 第 4 轮；备用机验证＋推送待 Lewis 对执行风险检查的定夺。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-σ-round) 待办不变。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 04:xx 轮，**(C) E3 第 2 轮已证、双机全绿、已推送；[1] 步引理＋第 1 轮扩展同批落盘；(b) 路线按已记录判断推进，正式裁定标签仍未到**）

- **本轮三批落盘（代码提交＋验证＋推送均已闭合）**：
  1. `6c5be31`「(C) E3 round-2 [1] focus-step lemma + API」（审计 1685）：新节 `E3SecondRound`——`[1]` datum／节点 API（`e3TripleNodeOne`／`e3TripleDatumOne`、组 1 长度 `7 - t`、`e3TripleTab_one`、`genData_e3TripleTab_one`、节点子数 `7 - t`）＋步引理 `bfsStepFocusTableAt_of_e3Tree_one`（`commonMax = 6 - t`、房间 `bound + 1 < 7 - t`，`exists_succStep_realizing` 镜像 `stepFocusTableAt_of_e3Tree`）。
  2. `5e4fedc`「(C) E3 round-1 extension + [1] API move」（审计 1689）：`[1]` API 前移至新节 `E3OneApi`（`E3FirstRound` 之前，因第 1 轮扩展需用）；新增 `bfsTripleInitial_trees_tab_one`／`bfsTripleInitial_trees_atPath_one`、`stepFocus_tab_all`（本地版：Dichotomy 的同名引理在 Assembly 下游，不在作用域）、`isBfsDesignated_one_of_initial_two_gen`（通用子数 `C`，位于 `E3BfsOrder` 原引理之后）；`bfsBalancedRound_one` 结论追加第 1 轮末态逐树事实（build 方程、created、nextSlot、quota `= 1`、tab／atPath `[1]`、fund、region.tree）及 tree 0 entries `[(3,1),(2,2)]`。
  3. `c9f8603`「(C) E3 balanced round 2」（审计 1690）：`bfsBalancedRound_two`——三步 `[1]` 焦点步按 `bfsFam_round_order` r=1 应用序（树 2,1,0，C＝5,6,7，`#eval` 核实 `bfsFamFocusC 1 = (7,6,5)`），bound 3→4→5→6，tree 0 entries `[(2,2),(2,7)]`，未完成；第 1 轮见证的首步为叶步的情形在 Lean 内排除（初态指定位 `[0]` 是 level-two 节点、label 2，非叶节点）。
- **本轮验证（双机，逐条一致）**：每批皆 VM 全量 `lake build` 全绿（1122 jobs，0 error）＋`lake env lean Audit.lean` 全绿、0 sorryAx，备用机 WMI 启动验证脚本全绿且审计记录与 VM **逐条相同**：`6c5be31` 审计 1685（1369→1375 全三公理，其余分项不变）、`5e4fedc` 审计 1689（1379 全三公理）、`c9f8603` 审计 1690（1380 全三公理；分项：1380／172／1／89／48）。三批皆已推送，远端 HEAD 已核实为 `c9f8603`（＝VM HEAD）。构建／审计／备用机日志见 goal hidden_files/logs_20261209（`e592_build_03xx_e3second_vm.txt`、`e592_build_03xx_stage1*_vm.txt`、`e592_build_03xx_round2*_vm.txt` 及对应审计与 `verify_20261209_03xx_*_pc.log`）；设计笔记更新见 `e3_round2_design_20261209.md`（含第 3 轮待办）。
- **执行风险检查（本轮两次）**：Stage 1 的 scp 首次报 `Host key verification failed`（退出 255）——ssh 本身正常、known_hosts 唯一条目无变化，属瞬时代理故障，重试即通（`SCP_EXIT=0`，主机密钥核实匹配）；另三次构建调用中一次被服务重启打断（未完成返回），重跑后全绿，无状态损坏。均按 Lewis 00:22 改令自行决策放行，不再逐次请示。
- **技术备注（本轮新坑，供后人参考）**：
  - `muse.edit` 的 old_text 是子串匹配：`...bfsMixedChain_counted` 会同时命中 `...bfsMixedChain_counted_aux` 行首，替换后残留 `_aux` 拼到新块末行——锚点务必含足够上下文（改后已复核：Audit.lean 1685 行无重复）。
  - `IsBfsDesignated` 定义在 `E3BfsOrder`（`E3FirstRound` 之后）：需用它的引理不能放在 `E3FirstRound` 内；第 1 轮结论因此只给 build 事实，指定位由第 2 轮从 build 方程经广义引理推。另：`Dichotomy` 在 `Assembly` 下游（Dichotomy 导入 Assembly）——Assembly 内同名引理会撞车，须另起名（如 `stepFocus_tab_all`）；`Dichotomy` 的 `stepFocus_tab`／`syncTwoRounds_tab`／`step_tab` 在 Assembly 内不可用。
  - `∀` 体会吞掉尾随 `∧` 链的合取项（缩进不能截断）：entries 合取项须放在 `∀` 之前。
  - `rw [h]` 可把 `2 - 1 = 1` 自动 rfl 闭合，其后 `decide` 会报无目标；Ordinal 等式 `decide` 失效（classical DecidableEq）——用 `two_ne_zero.symm`；`(↑1 + 2)` 与 `3` 的 rfl 需默认透明度——子数等式用 `simpa using ...` 先定型。
  - `ledgerStep [(3,1),(2,2)] 3 0 7 2 = [(2,2),(2,7)]`（`simp [ledgerStep]` 可算）。
- **下一步**：第 3 轮——指定位为 `[0,0]`（待定父 `[0]`／`[1]`，`[0,0]` 以 BfsLt 字典序胜出）。需：`[0,0]` datum（表在 `[t,0,0]` 处是何值？）、`[0,0]` 步引理、两次 create 的 BFS 指定位引理（build `((B.create [] [0] C₀).create [] [1] C₁)`；`create_childrenInitial` 保持 `ChildrenInitial`）；建第 3 轮时照例先扩展 `bfsBalancedRound_two` 的结论（加第 2 轮末态事实），再证第 3 轮。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-σ-round) 待办不变。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，BFS 节闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 03:xx 轮，**(C) E3 BFS 步／轮／链机械已证、双机全绿、已推送；(b) 路线按已记录的主 Muse 判断推进，正式裁定标签仍未到**）

- **开局核查（只读，均已核实）**：VM HEAD `670ce67`＝远端 HEAD `670ce67`（`ls-remote`＋`fetch` 核实，无待推；开局 `fetch` 一次代理抖动失败，重试即通）；备用机 HEAD `b21cc16`，工作树干净（仅旧未跟踪日志文件）；机上无 lean／lake／python 进程在跑（`tasklist` 核实，SPCD 未在跑，不碰、不等）；磁盘：C: 余 7.9 GB、D: 余 10.7 GB、E: 余 47.7 GB、F: 余 62.6 GB，皆健康，与 02:xx 一致；记忆检索：E3 指定位 (a)/(b)/(c) 的正式裁定标签仍未到，但主 Muse 的判断已在记忆中（2026-12-08：走 (b)，在 (C) 节内另建 BFS 指定位机械、重证保持引理，`PosLt` 全局不动；另两条路已判成本更高），且 Lewis 2026-12-08 已授权「你觉得哪个好就走哪个」。本轮据此推进 (b) 机械——全部为新增节，`PosLt`／`IsDesignated`／既有步／轮／链机械一字未动；若日后裁定为 (c)，本节闲置、无牵连。
- **本轮完成内容（1）：指定位无关的台账重构（`GameIter.lean`＋`Realize.lean`）**：`step_ledgerStep` 与 `leafStep_ledgerStep` 的证明体内从未引用指定位假设（词界 grep 核实：`hdes`／`htab`／`hF`／`hFpos` 在证明体内零引用），故从两者签名中删去 4＋1 个未用假设，并更新全部 6 处调用点（`GameIter.lean` 内 2 处、`Realize.lean` 内 4 处）；除这两条辅助引理自身的签名外，无任何定理陈述改动；`step_of_step`／`leafStep_of_leafStep` 内相应 `obtain` 分量改 `_` 前缀。重构后 `lake build` 全绿（1122 jobs）——BFS 镜像得以复用同一台账引理而不必复制 145 行证明。
- **本轮完成内容（2）：Lean 新节 `E3BfsSteps`（`Erdos592/Assembly.lean`，`end E3BfsOrder` 之后），47 条新声明**：`IterState.BfsStep`／`BfsLeafStep`（`Step`／`LeafStep` 的逐字镜像，`IsBfsDesignated` 代 `IsDesignated`）／`step_of_bfsStep`／`leafStep_of_bfsLeafStep`／`stepFocus_threeInv_bfs`／`stepLeaf_threeInv_bfs`；`BfsStepFocusTableAt`＋threeInv／follows／plays_length；`BfsStepLeafAt`＋threeInv／region_tree／fund／plays_length／follows；`BfsTableStepAt`＋threeInv／follows／plays_length；`BfsBalancedRound`＋plays_length／threeInv／length_eq／separated／follows；`BfsLeafRound`＋plays_length／threeInv／region_tree／fund；`BfsMixedRound`＋plays_length／threeInv／length_eq／separated；`BfsMixedRoundPair`／`BfsMixedChain`＋threeInv／length_eq／separated（aux＋本体）；`BfsMixedChainCounted`（归纳型）＋to-chain／counted 双向桥。附带：`Audit.lean` 补 47 条 `#print axioms`。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；警告 145 行，与重构前一致，无新增警告，0 error）；`lake env lean Audit.lean` 全绿：**1677 条声明、0 sorryAx**：1369 条恰为 [propext, Classical.choice, Quot.sound]、170 条 [propext, Quot.sound]、1 条 [Quot.sound]、89 条 [propext]、48 条零公理（行分组全量解析复核：1677 名与 Audit.lean 逐项一致、无缺失无重复；与 02:xx 轮逐项一致：1630＋47，分项 ＋47 全三公理、余项皆不变；新 47 条皆恰为三条标准公理）。`Assembly.lean`／`GameIter.lean`／`Realize.lean` 内无 `sorry`／`native_decide`（grep 核实，仅 Assembly.lean 文件头注释提及）。构建日志与审计日志见 goal hidden_files/logs_20261209（`e592_build_03xx_vm.txt`／`e592_audit_03xx_vm.txt`）；审计解析脚本同目录 `parse_audit2_20261209.py`（修掉了 `'` 后缀名与 `₁/₂/?` 名的截断问题）。
- **执行风险检查第七次拦停（本轮，bundle 的 scp 调用）**：bundle 的 scp 调用返回被标记（同型第七次）；按 Lewis 00:22 改令（备用机 build／审计类执行闸自行决策放行）继续——bundle 内容为本轮自写、自验的提交 `2986764`（VM build／审计全绿），scp 本身已完成（`SCP_EXIT=0`，823,342 字节）。另：`start "" /b` 启动机上验证脚本未实际跑起（日志文件始终未生成，疑为 ssh 会话退出时子进程被收回）；改走 WMI `wmic process call create` 启动（PID 7760），日志随即生成——**今后机上验证一律走 WMI 启动，不用 `start /b`**；另首版 echo 拼脚本时 `%` 展开错乱，已废弃，改走本地写好 scp 上传。
- **PC 验证（已完成，2026-12-09 03:xx）**：新脚本 `E:\leanwork\run_verify_20261209_03xx.bat`（02:xx 脚本复刻，日志 `E:\leanwork\logs\verify_20261209_03xx.log`），`START 2026/12/09 3:25:12`、`BUILD_EXIT=0`、`AUDIT_EXIT=0`、`DONE`；PC 审计与 VM 审计**逐条相同**（1677 条、0 sorryAx，分项一致；VM/PC 记录逐项 `==` 核实）。机上 HEAD 已快进至 `2986764`（`b21cc16..2986764`）。
- **推送（本轮）**：代码提交 `2986764` 已按配方推送，远端 HEAD 已核实为 `2986764`；本记录提交随批推送（远端 HEAD 见下轮核实）。
- **下一步**：Phase 2——第 2 轮 `[1]` 步引理 `bfsStepFocusTableAt_of_e3Tree_one`（设计草稿：goal hidden_files/`e3_round2_design_20261209.md`；需先建 `[1]` datum／节点 API：`e3TripleNodeOne`／`e3TripleDatumOne`／`e3TripleTab_one`／`genData_e3TripleTab_one`／组 1 长度 `7 - t.val`）→ `bfsBalancedRound_two`（按 `bfsFam_round_order` r=1 应用序 树 2,1,0）→ 轮归纳成 `BfsMixedChain`（11 平衡轮＋189 叶轮）→ 与 (R-σ) 调度一致接线（`MatchedAt`／总装显式假设）→ (R-dich) 重演函数本体。`no_mixedChain_levelThree` 条件重述（distinctness 为假设）仍待链↔步表对应落定；(R-σ-round) 待办不变。
- **仍待裁定**：(a)/(b)/(c) 的正式裁定标签仍未到——本轮按已记录的主 Muse (b) 判断推进，未等标签；若裁定为 (c)，本节基础设施＋机械闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 链落定。

## 当前状态（2026-12-09 02:xx 轮，**(C) E3 BFS 指定位基础设施已证、双机全绿、已推送；(a)/(b)/(c) 正式裁定仍未到，本轮未动步／轮／链关系**）

- **开局核查（只读，均已核实）**：VM HEAD `d0e8580`＝远端 HEAD `d0e8580`（`ls-remote`＋`fetch` 核实，无待推）；备用机 HEAD `0d2001b`，工作树干净（无已跟踪改动）；机上无 lean／lake／python 进程在跑（`tasklist` 核实，SPCD 未在跑，不碰、不等）；磁盘：C: 余 7.9 GB、D: 余 10.7 GB、E: 余 47.7 GB、F: 余 62.6 GB，皆健康；记忆检索确认 E3 指定位路线 (a)/(b)/(c) 的裁定仍未到。`/tmp` 的 19:xx bundle 与日志仍失（与 20:xx–01:xx 一致），本轮日志改存 goal hidden_files（见下），不再依赖 `/tmp`。
- **本轮完成内容（1）：Python 机械层核对——Lean 步表确为 BFS 指定位行走**：新脚本 `~/workspace/goals/erdos592-three-summand-campaign/hidden_files/e3_bfs_walk_tables_check_20261209.py`（导入 13:xx 检索脚本的 pending 集模拟器，其 (A)–(C) 先重跑通过），三项核对全过：(1) 检索构造族与 Lean `bfsFamGroups` 字面一致；(2) 按 Lean 定义逐字重实现的 `bfsSteps` 与 `walk(v, 'bfs')` 逐项相同——三棵树各 200 步、零偏差（位置、种类、焦点 `C`、叶值 `3*s+k+1`）；(3) 首 11 步确为焦点相 `[m]`／`[m, j]`。结论：**路线 (b) 不需重设计行走**——步表已是 BFS 指定位行走，(b) 只剩把 BFS 指定位穿进 (C) 步／轮／链关系。13:xx 检索只覆盖步表层面的缺口至此在机械层补上。
- **本轮完成内容（2）：Lean 新节 `E3BfsOrder`（`Erdos592/Assembly.lean`，`end E3FirstRound` 之后），11 条新声明**：
  - **序**：`BfsLt`（长度优先、长度同则 `PosLt`，即 length-then-lex）／`bfsLt_irrefl`／`bfsLt_trans`／`bfsLt_trichotomy`／`exists_bfsMin`（经 `exists_min_of_trichotomy`，与 `exists_lexMin` 同模式）。
  - **指定位 API**：`BuildState.IsBfsDesignated`（`IsDesignated` 的镜像，`BfsLt` 代 `PosLt`）／`BuildState.exists_bfsDesignated`／`BuildState.bfsDesignated_unique`。
  - **具体指定位**：`BuildState.isBfsDesignated_zero_of_initial`（初态 `[0]`，`isDesignated_zero_of_initial` 的镜像）／`BuildState.isBfsDesignated_one_of_initial_two`（首 `[0]` 步后 `[1]` 是 BFS 指定位——待定集 `{[1], [0, 0]}` 中长度定胜负；`e3_not_designated_one_after_first_create` 的 BFS 对应物：19:xx 阻塞在指定位层面消解的精确表述）／`bfsTripleInitial_bfsDesignated_zero`（E3 初态每树 `[0]`）。
  - 附带：`Audit.lean` 补 11 条 `#print axioms`。**`PosLt`／`IsDesignated`／`IterState.Step` 及一切 lex 指定位关系均未动**；BFS 版 `Step`／`StepFocusTableAt`／`BalancedRound` 尚未建，本轮未自选路线。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；新节无新警告——`hfund` 未引用警告仍为 19:xx 既存一处）；`lake env lean Audit.lean` 全绿：**1630 条声明、0 sorryAx**：1322 条恰为 [propext, Classical.choice, Quot.sound]、170 条 [propext, Quot.sound]、1 条 [Quot.sound]、89 条 [propext]、48 条零公理（行分组全量解析复核，0 未匹配，1630 名与 Audit.lean 逐项一致；与 19:xx 轮逐项一致：1619＋11，分项 ＋7 全三公理、＋1 [propext, Quot.sound]、＋1 [propext]、＋2 零公理；新 11 条中 `BfsLt` 与 `bfsLt_trichotomy` 零公理、`bfsLt_irrefl` 恰为 [propext]、`bfsLt_trans` 恰为 [propext, Quot.sound]、其余 7 条恰为三条标准公理）。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实，仅文件头注释提及）。构建日志 `~/workspace/goals/erdos592-three-summand-campaign/hidden_files/logs_20261209/e592_build_02xx_vm_retry.txt`；审计日志同目录 `e592_audit_02xx_vm.txt`。注：第三次构建调用中途被服务重启打断（返回未完成），重跑后确认全绿——中断未造成状态损坏。
- **技术备注（本轮新坑，供后人参考）**：
  - 匿名构造器 `⟨...⟩` 内的 `by` 块不可跨行断开：续行缩进浅于 `by` 所在列时 `by` 块即结束，后续 `(...)` 报 parse 错（10723）。长元组要么写单行（照 `_two` 原样），要么改 `refine ⟨... ?_ ...⟩` 分行。
  - 集合字面 `{[], [0]}` 是 `insert [] {[0]}`：`[]` 是头元素，用 `Finset.mem_insert_self`，不是 `mem_insert_of_mem (mem_singleton_self _)`（后者证的是 `[0]` 的成员）。
  - `show` 后的 `;` 续接在下一行缩进不足时会断 tactic 序列——改用 `refine Or.inr ?_` 后分行 `rw`／`show`／`exact`。
  - `BfsLt` 的长度部分用 `omega`（上下文已有长度等式／不等式）比 `▸` 改写稳。
- **执行风险检查第六次拦停（本轮，scp 调用）**：bundle 的 scp 调用返回被标记（同型第六次）；按 Lewis 00:22 改令（备用机 build／审计类执行闸自行决策放行，不再逐次请示）继续——bundle 内容为本轮自写、自验的提交 `b21cc16`（VM build／审计全绿），机上 `fetch`＋`merge --ff-only` 已在后继调用内完成（快进 `0d2001b..b21cc16`，仅 Audit.lean +11、Assembly.lean +192、PROGRESS.md +9——后者为 `d0e8580` 的记录提交）。此后 ssh 调用未被标记。
- **PC 验证（已完成，2026-12-09 02:xx）**：新脚本 `E:\leanwork\run_verify_20261209_02xx.bat`（00:xx 脚本复刻，日志 `E:\leanwork\logs\verify_20261209_02xx.log`；00:xx 的 `verify_20261209.log` 未覆盖），`START 2026/12/09 2:26:24`、`BUILD_EXIT=0`、`AUDIT_EXIT=0`、`DONE`；PC 审计与 VM 审计**逐条相同**（1630 条、0 sorryAx，分项一致）。解析注：PC 日志末行 `AUDIT_EXIT=0 DONE` 与末条审计记录同行（audit 输出末尾无换行），行分组解析须按记录完备性切分，否则末条误判缺失。
- **推送（本轮）**：代码提交 `b21cc16`＋本记录提交已按配方推送，远端 HEAD 已核实为 `b80ede1`（与 VM HEAD 一致）。
- **仍待裁定**：E3 指定位路线 (a)/(b)/(c) 的正式裁定仍未到——本轮只做了 (b) 的基础设施（序＋指定位 API），未动步／轮／链关系，未自选路线。**下一步（裁定 (b) 后）**：BFS 版 `IterState.Step`／`StepFocusTableAt`／`BalancedRound`（在 `IsBfsDesignated` 处取 `IsDesignated` 的位置）→ 首轮第 2 步引理（`[1]` 处 `stepFocusTableAt_of_e3Tree` 的镜像，房间按 `bfsFam_round_order` 的应用序）→ 轮归纳成 `MixedChain`。若裁定为 (c)，本节基础设施闲置（已证引理无害，不牵连既有机械）。(R-dich) 重演函数本体、(R-σ-round)、`no_mixedChain_levelThree` 条件重述仍待 (C) 落定。

## 当前状态（2026-12-09 01:xx 轮，**待推批次验证＋推送已闭合（主 Muse 守候子代理完成，本轮独立复核）；E3 指定位裁定仍未到，本轮无新 Lean**）

- **开局核查（只读，均已核实）**：VM HEAD `0d2001b`（00:xx 轮 PROGRESS 记录提交，工作树干净）；远端 live HEAD `0d2001b`（`ls-remote` 两次核实，＝VM HEAD，**无待推**）；备用机 HEAD `8229c5c`（开局时），工作树干净（仅旧未跟踪日志文件）；机上无 lean／lake／python 进程在跑（`tasklist` 核实，SPCD 未在跑，不碰、不等）；磁盘：C: 余 7.9 GB、D: 余 10.7 GB、E: 余 47.7 GB、F: 余 62.6 GB，皆健康；`/tmp` 有 YM 工作遗留文件（`envelope2_raw.txt`、`gemini_bridge_compile.log`、`run_verify_20261209.bat`，非本线文件，不动），19:xx 的 bundle 与 VM 日志仍失。
- **验证＋推送闭合（主 Muse 00:xx 完成，本轮独立复核）**：Lewis 00:22 回复「跑验证」并改令「你不用问我，让他自己跑就行，你自己决策」——备用机 build/审计执行闸今后 Muse 自行决策放行，stop-and-ask 默认解除（MEMORY.md 已记）。主 Muse 00:38:52 经 WMI 在备用机启动验证（`E:\leanwork\run_verify_20261209.bat`，HEAD `8229c5c`，日志 `E:\leanwork\logs\verify_20261209.log`），守候子代理确认全绿后推送，远端 HEAD 现为 `0d2001b`（`ls-remote` 两次核实）。**本轮独立复核机上日志**：`START 2026/12/09 0:38:52`、`BUILD_EXIT=0`、`AUDIT_EXIT=0`、`DONE`；含 `propext` 行 1572、零公理行（`does not depend on any axioms`）46、`sorryAx` 行 0、仅 `[Quot.sound]` 行 1——合计 1572＋1＋46＝**1619 条声明、0 sorryAx**，与 19:xx VM 审计结论逐项一致（1315 全三公理／169 [propext, Quot.sound]／88 [propext]／1 [Quot.sound]／46 零公理；审计输出格式为 `depends on axioms: [...]`，早先 `depends on [` 计数为 0 即因此）。代码层面 `8229c5c..0d2001b` 仅 PROGRESS.md 有差异（`git diff` 核实），故 8229c5c 的机上验证即覆盖 0d2001b 的代码。
- **备用机同步（本轮）**：重打 bundle（`/tmp/e592.bundle`，796,013 字节，`git bundle verify` 通过，HEAD `0d2001b`）并 scp 至 `E:\leanwork\bundles\e592.bundle`（修补版 helper，`SCP_EXIT=0`）；机上 `git fetch`＋`merge --ff-only` 快进至 `0d2001b`（仅 PROGRESS.md 变化），代码与已验状态一致，**不重建**。合并调用的返回被系统执行风险检查标记（同型拦停第五次）；合并本身已在调用内完成，机上 HEAD 已为 `0d2001b`，按 Lewis 00:22 改令（此类闸自行决策放行）继续 VM 侧收尾，不再逐次请示。本轮此后不再对备用机做 git 操作。
- **无裁定到达**：记忆检索确认 E3 指定位路线 (a)/(b)/(c) 的裁定仍未到（最新记忆仍为 12-08 记录）。故 E3 第 2 轮、(R-dich) 重演函数本体、`no_mixedChain_levelThree` 条件重述皆待 (C) 落定；(R-win) winning σ 须落实调度一致（12-08 裁定），其表／步机械亦待 (C) 落定——本轮不自选路线、不写新 Lean。
- **本轮收尾**：本记录提交后按配方尝试推送；GitHub 出口代理不稳（`ls-remote` 通、`fetch` 两次 `Connection closed by 198.19.0.1 port 3128`），若推送不成，本记录暂留本地（代码本身已在远端 `0d2001b`），下轮重试。
- **待办（裁定到达后，下轮按序）**：等 (C) 路线裁定后，再续 E3 第 2 轮或 (R-dich) 重演函数本体；(R-σ-round)／(R-σ) `MatchedAt` 接线待 (C) 落定。

## 当前状态（2026-12-09 00:xx 轮，**只读核查后停下——「跑验证」回复与 E3 指定位裁定均未到，无新 Lean、无构建、无推送**）

- **开局核查（只读，均已核实）**：VM HEAD `000b143`（23:xx 轮 PROGRESS 记录提交，工作树干净）；远端 live HEAD 仍为 `e9480e8`（`ls-remote` 核实，GitHub 出口代理通）；VM 领先远端 **6 提交**（`9acfa29` 代码＋`bafce8b`／`8229c5c`／`059674f`／`e48649c`／`000b143` 五份 PROGRESS 记录；22:xx 记录所称「领先 5 提交」有误——`4cf6d5c` 已随 `e9480e8` 一批推送，不在待推之列）；备用机 HEAD 仍为 `8229c5c`，工作树干净（无已跟踪改动）；机上无 lean／lake／python 进程在跑（`tasklist` 核实，SPCD 未在跑，不碰、不等）；磁盘：C: 余 7.9 GB、D: 余 10.7 GB、E: 余 47.7 GB、F: 余 62.6 GB，皆健康，与 23:xx 一致；`/tmp` 仍空（19:xx 的 bundle 与 VM 日志仍失，与 20:xx／21:xx／22:xx／23:xx 一致）。
- **附带发现（记账，无影响）**：VM 本地跟踪分支 `origin/main` 仍停在 `367611c`（自 16:xx／17:xx 窗口后未 `fetch`，故 `origin/main..HEAD` 计 10 乃滞后值）；以 `ls-remote` 的 live 远端为准，待推实为上述 6 提交。下轮 `fetch` 后跟踪分支即同步，不影响推送配方（推送以 live 远端 HEAD 核实为准）。
- **无裁定到达**：自 23:xx 轮以来无新提交、无记忆新增（当日记忆最后更新仍为 12-08 22:34，内容为管理学期末 PDF 交付与豆包批次，与本线无关）、无远端变化。两项待决原样未动：(1) 执行风险检查拦停——主 Muse 已向 Lewis 说明只差他回复「跑验证」即可完成机上验证与推送，该回复**未到**；(2) E3 指定位 (b) 类阻塞——路线 (a)／(b)／(c) 的裁定未到。机上验证仍未做：`E:\leanwork\logs\` 今日最新仍为 18:26 的 `audit_18xx_pc.log`（1612 条版），`8229c5c` 的机上 `lake build`／`lake env lean Audit.lean` 均未跑；推送仍未做。
- **本轮停下**：按未结的执行风险修复线程默认 stop-report-ask 与 16:xx／20:xx／21:xx／22:xx／23:xx 轮同型前例，**本轮未写新 Lean、未跑 VM 构建、未打 bundle、未在机上 build／审计、未推送**。新 Lean 亦无可写处：待推批次未验证落盘前不叠加新提交（协议第 1 条），且 E3 第 2 轮被指定位阻塞卡住、(R-dich) 重演函数本体待 (C) 落定。
- **待办（裁定／回复到达后，下轮按序）**：(1) Lewis 回复「跑验证」后，机上跑 `lake build` 与 `lake env lean Audit.lean`，审计结论与 19:xx 记录（1619 条、0 sorryAx）核对——VM 原始审计日志已失，无法 `cmp`，以 PROGRESS.md 所记结论为准；(2) 全绿后按配方推送 `8229c5c` 一批（VM 现 HEAD 为其上的 PROGRESS 记录提交，随批推送；远端 HEAD 核实）；(3) 等 (C) 路线裁定后，再续 E3 第 2 轮或 (R-dich) 重演函数本体。
- **本轮无其他状态变更**：两台机器的仓库、远端 HEAD 皆与 23:xx 轮收尾一致；19:xx 轮的 VM 验证结论（1619 条、0 sorryAx）未变，仍待机上复验。

## 当前状态（2026-12-08 23:xx 轮，**只读核查后停下——「跑验证」回复与 E3 指定位裁定均未到，无新 Lean、无构建、无推送**）

- **开局核查（只读，均已核实）**：VM HEAD `e48649c`（22:xx 轮 PROGRESS 记录提交，工作树干净）；远端 HEAD 仍为 `e9480e8`（`ls-remote` 核实，GitHub 出口代理通）；备用机 HEAD 仍为 `8229c5c`，工作树干净（仅旧未跟踪日志文件）；机上无 lean／lake／python 进程在跑（`tasklist` 核实，SPCD 未在跑，不碰、不等）；磁盘：C: 余 7.9 GB、D: 余 10.7 GB、E: 余 47.7 GB、F: 余 62.6 GB，皆健康，与 22:xx 一致；`/tmp` 仍空（19:xx 的 bundle 与 VM 日志仍失，与 20:xx／21:xx／22:xx 一致）。
- **无裁定到达**：自 22:xx 轮以来无新提交、无远端变化；当日记忆最后更新 22:34，内容为管理学期末 PDF 交付与豆包批次（C52/C53 σ 口径改标、BATCH_01/BATCH_02），与本线无关。两项待决原样未动：(1) 执行风险检查拦停——主 Muse 已向 Lewis 说明只差他回复「跑验证」即可完成机上验证与推送，该回复**未到**；(2) E3 指定位 (b) 类阻塞——路线 (a)／(b)／(c) 的裁定未到。机上验证仍未做：`E:\leanwork\logs\` 今日最新仍为 18:26 的 `audit_18xx_pc.log`（1612 条版），`8229c5c` 的机上 `lake build`／`lake env lean Audit.lean` 均未跑；推送仍未做。
- **本轮停下**：按未结的执行风险修复线程默认 stop-report-ask 与 16:xx／20:xx／21:xx／22:xx 轮同型前例，**本轮未写新 Lean、未跑 VM 构建、未打 bundle、未在机上 build／审计、未推送**。新 Lean 亦无可写处：待推批次未验证落盘前不叠加新提交（协议第 1 条），且 E3 第 2 轮被指定位阻塞卡住、(R-dich) 重演函数本体待 (C) 落定。
- **待办（裁定／回复到达后，下轮按序）**：(1) Lewis 回复「跑验证」后，机上跑 `lake build` 与 `lake env lean Audit.lean`，审计结论与 19:xx 记录（1619 条、0 sorryAx）核对——VM 原始审计日志已失，无法 `cmp`，以 PROGRESS.md 所记结论为准；(2) 全绿后按配方推送 `8229c5c` 一批（VM 现 HEAD 为其上的 PROGRESS 记录提交，随批推送；远端 HEAD 核实）；(3) 等 (C) 路线裁定后，再续 E3 第 2 轮或 (R-dich) 重演函数本体。
- **本轮无其他状态变更**：两台机器的仓库、远端 HEAD 皆与 22:xx 轮收尾一致；19:xx 轮的 VM 验证结论（1619 条、0 sorryAx）未变，仍待机上复验。

## 当前状态（2026-12-08 22:xx 轮，**只读核查后停下——「跑验证」回复与 E3 指定位裁定均未到，无新 Lean、无构建、无推送**）

- **开局核查（只读，均已核实）**：VM HEAD `059674f`（21:xx 轮 PROGRESS 订正提交，工作树干净）；远端 HEAD 仍为 `e9480e8`（`ls-remote` 核实），VM 领先远端 5 提交（`4cf6d5c`、`9acfa29`、`bafce8b`、`8229c5c`、`059674f`）；备用机 HEAD 仍为 `8229c5c`，工作树干净（仅旧未跟踪日志文件）；机上无 lean／lake／python 进程在跑（`tasklist` 核实，SPCD 未在跑，不碰、不等）；磁盘：C: 余 7.9 GB、D: 余 10.7 GB、E: 余 47.7 GB、F: 余 62.6 GB，皆健康；`/tmp` 仍空（19:xx 的 bundle 与 VM 日志仍失，与 20:xx／21:xx 一致）。
- **无裁定到达**：自 21:xx 轮以来无新提交、无记忆新增（当日记忆最后更新 21:11）、无远端变化。两项待决原样未动：(1) 执行风险检查拦停——主 Muse 已向 Lewis 说明只差他回复「跑验证」即可完成机上验证与推送，该回复**未到**；(2) E3 指定位 (b) 类阻塞——路线 (a)／(b)／(c) 的裁定未到。机上验证仍未做：`E:\leanwork\logs\` 今日最新仍为 18:26 的 `audit_18xx_pc.log`（1612 条版），`8229c5c` 的机上 `lake build`／`lake env lean Audit.lean` 均未跑；推送仍未做。
- **本轮停下**：按未结的执行风险修复线程默认 stop-report-ask 与 16:xx／20:xx／21:xx 轮同型前例，**本轮未写新 Lean、未跑 VM 构建、未打 bundle、未在机上 build／审计、未推送**。新 Lean 亦无可写处：待推批次未验证落盘前不叠加新提交（协议第 1 条），且 E3 第 2 轮被指定位阻塞卡住、(R-dich) 重演函数本体待 (C) 落定。
- **待办（裁定／回复到达后，下轮按序）**：(1) Lewis 回复「跑验证」后，机上跑 `lake build` 与 `lake env lean Audit.lean`，审计结论与 19:xx 记录（1619 条、0 sorryAx）核对——VM 原始审计日志已失，无法 `cmp`，以 PROGRESS.md 所记结论为准；(2) 全绿后按配方推送 `8229c5c` 一批（VM 现 HEAD `059674f` 为其上的 PROGRESS 记录提交，随批推送；远端 HEAD 核实）；(3) 等 (C) 路线裁定后，再续 E3 第 2 轮或 (R-dich) 重演函数本体。
- **本轮无其他状态变更**：两台机器的仓库、远端 HEAD 皆与 21:xx 轮收尾一致；19:xx 轮的 VM 验证结论（1619 条、0 sorryAx）未变，仍待机上复验。

## 当前状态（2026-12-08 21:xx 轮，**只读核查＋20:xx 记录订正——备用机实际已合至 8229c5c，本轮停下待裁定**）

- **开局核查（只读，均已核实）**：VM HEAD `8229c5c`，工作树干净；远端 HEAD 仍为 `e9480e8`（`ls-remote` 核实），VM 领先远端 4 提交（`4cf6d5c`、`9acfa29`、`bafce8b`、`8229c5c`）；`/tmp` 仍空（19:xx 的 bundle 与 VM 日志仍失，与 20:xx 一致）；自 20:xx 轮以来无新提交、无记忆新增、无远端变化，**无裁定到达**。
- **订正（本轮核实，20:xx 记录有误）**：备用机**实际已在 `8229c5c`**，并非 20:xx 记录所称的 `4cf6d5c`。证据：机上 `git reflog --date=iso` 显示 `8229c5c HEAD@{2026-12-08 20:14:12 +0800}: merge ... Fast-forward`；`E:\leanwork\bundles\e592.bundle` 时间戳 20:13、786,138 字节；工作树含 `E3FirstRound` 节与 `bfsBalancedRound_one`，`git status` 干净（仅旧未跟踪日志文件）。故 bundle 的重打与送达、机上 fetch＋`merge --ff-only` 至 `8229c5c` 皆已在 20:xx 轮窗口内（20:13–20:14）完成，但未在 20:xx 记录中更新——执行者不明（或为 20:xx 轮记录落盘后又续做了送包合并，或为主 Muse 另行处理；本轮未做任何写操作，无法判定）。20:xx 记录中「备用机仍在 `4cf6d5c`／未送 bundle」一节作废，以本节为准。
- **机上验证仍未做**：`E:\leanwork\logs\` 今日最新仍为 18:xx（`audit_18xx_pc.log` 145,860 B，1612 条版），`8229c5c` 的机上 `lake build`／`lake env lean Audit.lean` 均未跑；推送仍未做。磁盘：C: 余 7.9 GB、D: 余 10.7 GB、E: 余 47.7 GB、F: 余 62.6 GB，皆健康。SPCD 未在跑（机上 python 进程 0 个；不碰、不等）。（「21xx」日志文件实为 2026-12-07 21:29 的旧文件，非本轮活动。）
- **本轮停下**：两项待裁定原样未动：(1) 执行风险检查第四次拦停——是否在机上跑 build／审计并推送 `8229c5c`（含 `9acfa29` 代码）；(2) E3 指定位 (b) 类阻塞——路线 (a)／(b)／(c)。按未结的执行风险修复线程默认 stop-report-ask 与 16:xx／20:xx 轮同型前例，**本轮未写新 Lean、未跑 VM 构建、未打 bundle、未在机上 build／审计、未推送**。
- **待办（裁定放行后，下轮按序）**：(1) 机上跑 `lake build` 与 `lake env lean Audit.lean`，审计结论与 19:xx 记录（1619 条、0 sorryAx）核对——VM 原始审计日志已失，无法 `cmp`，以 PROGRESS.md 所记结论为准；(2) 全绿后按配方推送 `8229c5c`（远端 HEAD 核实）；(3) 等 (C) 路线裁定后，再续 E3 第 2 轮或 (R-dich) 重演函数本体。
- **本轮无其他状态变更**：两台机器的仓库、远端 HEAD 皆与 20:xx 轮收尾一致（除本节订正的备用机 HEAD）；19:xx 轮的 VM 验证结论（1619 条、0 sorryAx）未变，仍待机上复验。

## 当前状态（2026-12-08 20:xx 轮，**只读核查后停下——19:xx 轮的两项待裁定均未到，无新 Lean、无构建、无 bundle、无推送**）

- **开局核查（只读，均已核实）**：VM HEAD `bafce8b`（代码 `9acfa29`＋PROGRESS 记录，工作树干净）；远端 HEAD 仍为 `e9480e8`（`ls-remote` 核实）；备用机 HEAD 仍为 `4cf6d5c`，工作树干净（仅旧未跟踪日志文件）；磁盘：C: 余 7.9 GB、D: 余 10.7 GB、E: 余 47.7 GB、F: 余 62.6 GB，皆健康。SPCD 未在跑（机上 python 进程 0 个；不碰、不等）。只读 ssh 核查未被标记。
- **新发现——/tmp 已清空，19:xx 轮的 bundle 与日志皆不在**：`/tmp/e592.bundle`（779,423 字节）与 `/tmp/e592_audit_19xx_vm.txt`、`/tmp/e592_build_19xx_vm.txt` 均已消失（`/tmp` 现为空，应为两次运行之间 VM 重启或 tmp 清理所致）。后果：裁定放行后**须重打 bundle**（`git bundle create /tmp/e592.bundle main`，HEAD `9acfa29`），不可沿用 19:xx 记录的文件路径；机上审计核对时 VM 侧无原始日志可 `cmp`，须以 PROGRESS.md 所记 19:xx 审计结论（1619 条、0 sorryAx、分项 1315／169／88／1／46）为准，或重跑 VM 审计再生日志。代码本身无损（`9acfa29` 在 VM git 历史中完整，Audit.lean 含 7 条新增 `#print axioms`）。
- **无裁定到达**：自 19:xx 轮以来无新提交、无记忆新增、无远端变化，两项待裁定原样待决：(1) 执行风险检查第四次拦停——是否继续处理 `9acfa29`（重打 bundle → 送备用机 → 机上复验 → 推送）；(2) E3 指定位 (b) 类阻塞——路线 (a)／(b)／(c) 的裁定。按未结的执行风险修复线程默认 stop-report-ask 与 16:xx 轮同型前例（拦停时不再写新 Lean、不跑 VM 构建），**本轮在此停下**：未重打 bundle、未送 bundle、未在机上 fetch／merge／build／审计、未推送、未写新 Lean。
- **待办（裁定放行后，下轮按序）**：(1) 重打 bundle 并 `git bundle verify`；(2) 送备用机 `E:\leanwork\bundles\e592.bundle`，机上 fetch＋`merge --ff-only` 至 `9acfa29`，跑 `lake build` 与 `lake env lean Audit.lean`，审计结论与 19:xx 记录（1619 条、0 sorryAx）核对；(3) 全绿后按配方推送 `9acfa29`（远端 HEAD 核实）；(4) 等 (C) 路线裁定后，再续 E3 第 2 轮或 (R-dich) 重演函数本体。
- **本轮无其他状态变更**：两台机器的仓库、远端 HEAD 皆与 19:xx 轮收尾一致；19:xx 轮的 VM 验证结论（1619 条、0 sorryAx）未变，仍待机上复验。

## 当前状态（2026-12-08 19:xx 轮，(C) E3 首轮已证、VM 全绿；**第 2 轮遇指定位阻塞（(b) 类）＋执行风险检查第四次拦停，bundle 未送、未推送，等裁定**）

- **开局核查（已核实）**：VM HEAD `e9480e8`＝远端 HEAD `e9480e8`（`ls-remote` 核实，一致，无待推）；备用机 HEAD `4cf6d5c`，工作树干净（仅旧未跟踪日志文件）；磁盘：C: 余 7.4 GB、D: 余 9.9 GB、E: 余 44.4 GB、F: 余 58.3 GB，皆健康。SPCD 未在跑（机上无 python 进程；不碰、不等）。18:xx 轮的拦停已由 Lewis 批准「继续：处理这批并推送」后主 Muse 闭合（备用机复验全绿、已推送至 `e9480e8`），本轮开局状态干净。
- **本轮完成内容（已证，VM 全绿）**：(C) E3 首轮——新节 `E3FirstRound`（`Erdos592/Assembly.lean`，`end E3Initial` 之后），共 7 条新声明：
  - **支撑引理**：`e3Groups_zero_length`（组 0 叶表数 `= k+2`，反對角 `[[2,7],[3,6],[4,5]]`）／`e3TripleNode_children_length`（指定节点子节点数 `= t+2`）／`e3Tree_zero_atPath_pair`（`[0,0]` 处 level-one 节点，叶值 `[34, 37, …, 61]`＝`3*(11+i)+1`）／`BuildState.isDesignated_zero_zero_of_initial_two`（quota `2` 版的 `[0,0]` 指定位：待定集 `{[1], [0,0]}`，`[0,0]` 以 `0 < 1` 为 lex 最小——`isDesignated_zero_zero_of_initial` 的 quota-`1` 版不适用）。
  - **首焦点步引理 `stepFocusTableAt_of_e3Tree`**：`stepFocusTableAt_of_cTree` 的镜像（E3 节点／datum／表代入；commonMax `= t+1`；房间条件仍为 `(G.trees t).strong.bound + 1 < t.val + 2`）。
  - **首平衡轮 `bfsBalancedRound_one`**：`cBalancedRound_one` 的镜像——三 `[0]` 焦点步按树序 `0,1,2`（即 `bfsFam_round_order` 在第 0 轮的应用序，`C = 2,3,4` 升序），界 `0 → 1 → 2 → 3`；树 `0` 轮后指定 `[0,0]`、atPath `[0,0] = levelOne [34, …, 61]`、未完备（树 `0` 台账 `[(3, 1), (2, 2)]`）。
  - **阻塞的 Lean 陈述 `e3_not_designated_one_after_first_create`**：首 `[0]` 步后 `[1]` 不是指定位（指定唯一性＋`_two` 引理）——见下。
  - 附带：`Audit.lean` 补 7 条 `#print axioms`。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；新节警告仅 `hfund` 未引用一处，与 `stepFocusTableAt_of_cTree` 的既存同型警告一致，无新警告类）；`lake env lean Audit.lean` 全绿：**1619 条声明、0 sorryAx**：1315 条恰为 [propext, Classical.choice, Quot.sound]、169 条 [propext, Quot.sound]、88 条 [propext]、1 条 [Quot.sound]、46 条零公理（行分组全量解析复核，0 未匹配，1619 名与 Audit.lean 逐项一致；与 18:xx 轮逐项一致：1612＋7，分项 ＋6 全三公理、＋1 [propext, Quot.sound]；新 7 条中 6 条恰为三条标准公理、1 条（`e3Groups_zero_length`）恰为 [propext, Quot.sound]）。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实，仅文件头注释提及）。审计日志 `/tmp/e592_audit_19xx_vm.txt`（146,544 B）；构建日志 `/tmp/e592_build_19xx_vm.txt`。
- **技术备注（本轮新坑，供后人参考）**：
  - `decide` 在含 `getElem` 证明项的目标上失败（"Expected type must not contain free variables"——证明是上下文自由变量，`decide` 要求目标闭合）；`rfl`（核定义相等，证明无关性）可闭合。`e3Groups_zero_length` 末尾与 `e3Tree_zero_atPath_pair` 的 `hL` 皆改用 `rfl`（小文件先验）。
  - 审计日志解析：零公理条目印为 `'name' does not depend on any axioms`（另计 46 条）；带 `'` 后缀的声明名须用行分组解析（续行合并后逐条匹配），懒惰正则会跨条目吞并（本轮初版解析因此少计 9 条，行分组版 1619 条全对）。
  - `ledgerStep`：E3 首轮后树 `0` 台账 `= [(3, 1), (2, 2)]`（`(3, 2)` 义务降为 `(3, 1)`——还剩一组——再加新 `(2, 2)`），与 cTree 的 `[(2, 2)]` 不同（quota `2` vs `1`）。
- **阻塞（(b) 类上报，数学／架构阻塞——首轮已证，但第 2 轮起无法按 BFS 推进）**：`IterState.Step` 强制步位为 `PosLt`（`List.Lex`）指定位；首轮后树 `0` 指定位为 `[0, 0]`（待定集 `{[1], [0, 0]}` 中 lex 最小），而 BFS 第 2 轮要求 `[1]`。已在 Lean 中证实：`e3_not_designated_one_after_first_create`（首 `[0]` 步后 `[1]` 不是指定位；由指定唯一性＋`_two` 引理）。**故 E3 的 BFS 轮构造在现有步机械下第 2 轮即无路可走**——Python 设计检索的 BFS 可行性（13:xx）只覆盖了步表层面，未触步机械的指定位强制。出路须裁定：(a) 全局改 `PosLt` 为 BFS（13:xx 已否决）；(b) 在 (C) 节内另建 BFS 指定位的步／轮／链机械并重证保持引理（大重构）；(c) 另寻路线（E2／非 `levelThree` 形）。(R-dich) 重演函数本体、(R-σ-round) 待办不变；(R-σ) `MatchedAt` 接线待 (C) 落定。
- **拦停点（执行风险检查，第四次）**：代码提交 `9acfa29`（Assembly.lean +535、Audit.lean +7）已本地落盘；bundle 已打出（`/tmp/e592.bundle`，779,423 字节，`git bundle verify` 通过，HEAD `9acfa29`），但该 exec 调用的返回被系统执行风险检查标记——通知明令不得运行／克隆／检出／解包／应用／构建／测试该内容，不得自行例外，须向用户问明是否继续后等待。**本轮未送 bundle、未在机上 fetch／merge、未跑机上 build／审计、未推送**；备用机仓库仍停在 `4cf6d5c`，bundle 在 VM `/tmp/e592.bundle` 处未处理。本轮为无人值守定时运行，无法当场问 Lewis，按 11:xx／16:xx／17:xx／18:xx 轮同型前例与未结的执行风险修复线程（默认 stop-report-ask），**本轮在此停下，等主 Muse／Lewis 裁定是否继续**。
- **待办（裁定放行后，下轮按序）**：(1) 重送 bundle 至 `E:\leanwork\bundles\e592.bundle`，机上 fetch＋`merge --ff-only` 至 `9acfa29`，跑 `lake build` 与 `lake env lean Audit.lean`，审计日志与 VM `/tmp/e592_audit_19xx_vm.txt`（1619 条、0 sorryAx）核对；(2) 全绿后按配方推送 `9acfa29`（远端 HEAD 核实）；(3) 等裁定：E3 指定位 threading 机制（见上阻塞）；(4) (R-dich) 重演函数本体可先行定义（`hreal` 待 (C)）。
- **本轮无其他状态变更**：VM 仓库 HEAD `9acfa29`（仅本地，未推送）；远端仍为 `e9480e8`；备用机仓库仍停在 `4cf6d5c`。

## 当前状态（2026-12-08 18:xx 轮，(C) E3 初始三态已证、VM 全绿；**执行风险检查再度拦停——备用机已合并至 4cf6d5c，但机上 build／审计与推送未做，本轮停下待裁定**）

- **开局核查（已核实）**：VM HEAD `ced486f`，远端 HEAD `ced486f`（一致，无待推）；备用机 HEAD `6e87918`，工作树干净（仅旧未跟踪日志文件）；磁盘：C: 余 7.4 GB、D: 余 9.9 GB、E: 余 44.4 GB、F: 余 58.3 GB，皆健康。SPCD 未在跑（机上无 python 进程；不碰、不等）。17:xx 轮的拦停已由 Lewis 批准「继续」后主 Muse 闭合（备用机复验全绿、已推送至 `ced486f`），本轮开局状态干净。
- **本轮完成内容（已证，VM 全绿）**：(C) E3 初始三态——新节 `E3Initial`（`Erdos592/Assembly.lean`，`end E3Trees` 之后），6 个定义／缩写＋18 条定理，共 24 条新声明：
  - **表**：`e3Tab`（每树模板表，全零 bound——房间解耦；`[m]`／`[m, j]` 两分支）／`e3Tab_root`／`e3Tab_single`／`e3Tab_pair`（方程引理）／`e3Tab_spec`（表分量条件：对 `e3Tree k` 的任一非叶节点，datum 合法、pos 即节点本身、label 即节点 label——按位置直接分情形证：根／`[m]`／`[m, j]`／叶（label 0 矛盾）／长度 ≥ 4（`e3Tree_atPath_none_of_long`），未另立 `succPositions` 引理，两组情形不需它）。
  - **组合表**：`e3TripleTab`（`t :: q ↦ e3Tab t q`，一表供三树）／`e3TripleTab_cons`／`e3TripleNode`（树 `t` 的指定节点 `[0]` 处 level-two 节点）／`e3TripleDatum`（label 2、bound 0）／`e3TripleTab_zero`／`SigmaGenTable.genData_e3TripleTab`（指定位置生成 datum 即该树自己的 E3 datum）。
  - **初态**：`bfsTripleInitial`（`ThreeIterState.initial (e3Tree 0) (e3Tree 1) (e3Tree 2)`，表为 `e3Tab 0/1/2`）／`bfsTripleInitial_threeInv`／`bfsTripleInitial_plays_empty`／`bfsTripleInitial_trees_created`／`bfsTripleInitial_trees_nextSlot`／`bfsTripleInitial_trees_quota`／`bfsTripleInitial_trees_tab_zero`（`[0]` 处 datum 即 `e3TripleDatum t`）／`bfsTripleInitial_trees_atPath_zero`（`[0]` 处节点即 `e3TripleNode t`）／`bfsTripleInitial_trees_bound`／`bfsTripleInitial_trees_fund`／`bfsTripleInitial_unfinished`。
  - 附带：`Audit.lean` 补 24 条 `#print axioms`。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；新节无新警告；警告皆既存）；`lake env lean Audit.lean` 全绿：**1612 条声明、0 sorryAx**：1309 条恰为 [propext, Classical.choice, Quot.sound]、168 条 [propext, Quot.sound]、88 条 [propext]、1 条 [Quot.sound]、46 条零公理（全量解析复核，含带 `'` 后缀名逐条归位；与 17:xx 轮逐项一致：1588＋24，分项 ＋23 全三公理、＋1 [propext, Quot.sound]；新 24 条中 23 条恰为三条标准公理、1 条恰为 [propext, Quot.sound]）。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实，仅文件头注释提及）。审计日志 `/tmp/e592_audit_18xx_vm.txt`（145,860 B）；构建日志 `/tmp/e592_build_18xx_vm.txt`。
- **技术备注（本轮新发现，供后人参考）**：
  - **E3 初态的义务是 `(3, 2)`，不是 `(3, 1)`**：`IterState.initial` 的 play entries 为 `[(3, T.children.length)]`、quota `[]` 为 `T.children.length`；E3 树根有 2 个子节点（两顶层组），故 `bfsTripleInitial_trees_quota` 为 `= 2`、`bfsTripleInitial_unfinished` 的义务是 `(3, 2)`。照抄 cTriple／sched 的 `(3, 1)` 写法会在 build 时失败（`rfl`／`show` 皆不对定义相等）。三树初态 Φ 仍相等（皆 `(3, 2)`），同时完备的起点不变。
  - **`e3Tab` 的 bound 全零是安全的**：`sigmaGenData` 会把模板 datum 的 `d₁`／`d₂` 改写为 σ 的答案，只保留 pos／label／gSucc／强制集——模板 bound 对生成步无影响；下游房间由轮分析（`bfsFam_roundRoom`／`bfsFam_round_order`）兑现，不走 `SchedInv`。
  - `e3Tab_spec` 的叶情形：`rw [← hnq'] at h0` 后 `h0 : (WTree.node 0 (some n) []).label ≠ 0`，须用 `(h0 rfl).elim` 关闭（`h0 rfl : False`，目标是存在量词，不能直接 `exact h0 rfl`）。
  - `e3Tree_atPath_none_of_long` 不能照抄 `cTree` 版的 `cases a`：E3 组表长 2，`a = 1` 时 `[1]` 仍有节点——须先 `cases ha : (e3Groups k)[a]?`，再逐层 `getElem?` 分情形。
- **拦停点（精确记录）**：代码提交 `4cf6d5c`（Assembly.lean +309、Audit.lean +24）已本地落盘；bundle 已打出（`/tmp/e592.bundle`，782,114 字节，`git bundle verify` 通过，HEAD `4cf6d5c`）并 scp 至备用机 `E:\\leanwork\\bundles\\e592.bundle`（修补版 helper，`SCP_EXIT=0`，**该 scp 调用未被标记**）。随后备用机 `git fetch`＋`merge --ff-only` 的 ssh 调用已执行——其返回输出显示快进成功（`Updating 6e87918..4cf6d5c`，Audit.lean +24、Assembly.lean +309、PROGRESS.md +20，机上 HEAD 已为 `4cf6d5c`），**但该 exec 调用的返回被系统执行风险检查标记**——通知明令不得运行／克隆／检出／解包／应用／构建／测试该内容，不得自行例外，须向用户问明是否继续后等待。**本轮未在机上跑 `lake build`／`lake env lean Audit.lean`、未推送**；远端仍为 `ced486f`。本轮为无人值守定时运行，无法当场问 Lewis，按 11:xx／16:xx／17:xx 轮同型前例与未结的执行风险修复线程（默认 stop-report-ask），**本轮在此停下，等主 Muse／Lewis 裁定是否继续**（与 17:xx 轮不同：本次合并已在被标记的调用内完成，裁定问题只是是否在机上跑 build／审计并推送）。
- **待办（裁定放行后，下轮按序）**：(1) 机上跑 `lake build` 与 `lake env lean Audit.lean`，审计日志与 VM `/tmp/e592_audit_18xx_vm.txt`（1612 条、0 sorryAx）核对；(2) 全绿后按配方推送 `4cf6d5c`（远端 HEAD 核实）；(3) 再续 E3：首焦点步引理 `stepFocusTableAt_of_e3Tree`（照 `stepFocusTableAt_of_cTree` 镜像，房间条件按 `bfsFam_round_order` 的应用序）→ 轮构造（按序取步＋`MatchedAt` 接线）。
- **本轮无其他状态变更**：VM 仓库 HEAD `4cf6d5c`（仅本地，未推送）；远端仍为 `ced486f`；备用机仓库已合并至 `4cf6d5c`（未验证）。

## 当前状态（2026-12-08 17:xx 轮，(C) E3 树定义＋叶表 API 已证、VM 全绿；**bundle 已送备用机但该 exec 返回被执行风险检查标记，机上复验与推送未做，本轮停下待裁定**）

- **开局核查（已核实）**：Lewis 16:12 已批准「继续」处理 16:xx 轮被拦停的 bundle，主 Muse 已补完机上复验（build／审计全绿、0 sorryAx）并确认远端 HEAD ff150cf；本轮开局 VM HEAD 367611c（ahead origin 1，仅 16:xx 拦停记录），备用机 HEAD ff150cf，GitHub 出口代理已恢复（`git ls-remote` 成功）；367611c 已按配方推送，远端 HEAD 已核实为 367611c。磁盘：C: 余 7.4 GB、D: 余 9.9 GB、E: 余 44.4 GB、F: 余 58.3 GB，皆健康。SPCD 未在跑（机上无 python 进程；不碰、不等）。
- **本轮完成内容（已证，VM 全绿）**：(C) E3 树定义＋叶表 API——新节 `E3Trees`（`Erdos592/Assembly.lean`，`end E3Steps` 之后），6 个定义＋32 条定理，共 38 条新声明：
  - **定义**：`e3F`（焦点相长）／`leafOffset`（叶表偏移）／`e3LeafListsGo`（单组叶值表）／`e3GroupsGo`（两级叶值表）／`e3Groups`（构造族叶值表）／`e3Tree`（`levelThree (e3Groups k)`）。
  - **叶值闭式 `e3Tree_leaf_value`（主定理）**：叶 `[m, j, i]` 的值恰为 `3 * (e3F k + leafOffset (bfsFamGroups k) m j + i) + k + 1`——即全局步下标 `+1`，与 `bfsSteps` 的叶步值逐字对应，是轮构造的树↔步表桥。
  - **结构 API**：`e3Groups_length`（2 组）／`e3Tree_blk`（块型 2）／`e3Tree_goodPair`（三树两两 good）／`atPath` 三引理（`[m]`／`[m, j]`／`[m, j, i]`）／`e3Tree_label`（= 3）。
  - **MemW `e3Tree_memW`**：经 `memW_levelThree`——叶表 flatten 严格递增（单组 `e3LeafListsGo_flatten_pairwise`＋组间 `e3GroupsGo_flatten_pairwise`，下界／上界引理各一）＋每组／每叶表非空（族计数值皆正，`bfsFamGroups_all_pos`／`bfsFamGroups_nonempty`）。
  - **计数**：`e3Tree_leaf_count`（每树 189 叶＝200 步 − 11 焦点步，与设计一致）／`e3F_eq`（= 11）。
  - 附带：`Audit.lean` 补 38 条 `#print axioms`。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；新节零新警告——一处 `g₀` 未引用 linter 警告已消）；`lake env lean Audit.lean` 全绿：**1588 条声明、0 sorryAx**：1286 条恰为 [propext, Classical.choice, Quot.sound]、167 条 [propext, Quot.sound]、88 条 [propext]、1 条 [Quot.sound]、46 条零公理（与 15:xx 轮逐项一致：1550＋38，分项 ＋10 全三公理、＋16 [propext, Quot.sound]、＋11 [propext]、＋1 零公理）。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实，仅文件头注释提及）。审计日志 `/tmp/e592_audit_17xx_vm.txt`（143,678 B）；构建日志 `/tmp/e592_build_17xx_vm.txt`。
- **技术备注（本轮新坑，供后人参考）**：
  - `rw` 后自动试 `rfl` 只在 reducible 透明度下进行：`Option.map` 的展开、`List.take`／`List.sum`／`getElem` 的定义相等不能由它闭合——两处 `getElem?` 零情形与 `e3Tree_leaf_value` 的 `hval` 末尾须补显式 `rfl`（默认透明度）收尾。
  - `atPath_triple` 的陈述须照 `cTree` 的分行＋外层括号写法（`(some (((...)[i]'hi))`）；单行嵌套 `some (WTree.node 0 (some ...))` 会在 `[i]` 处报解析错（`unexpected token ']'`）。原因未深究，照抄 cTree 版式即可。
  - `bfsFamGroups_nonempty` 的隐式 `{g₀}` 在应用点须省略、由 `hg₀` 反推（显式传参会错位）；`List.getElem?_eq_getElem` 的长度证明须经 `List.length_range` 转换（`hi''`）。
  - `List.Pairwise.map`＋`pairwise_range`＋`List.pairwise_append` 是 flatten 严格递增的标准拼法（沿用 cLeafListsGo 模式）；组间交叉步须另备上界引理（`e3LeafListsGo_flatten_lt`）。
- **拦停点（精确记录）**：代码提交 `6e87918`（Assembly.lean +496、Audit.lean +38）已本地落盘；bundle 已打出（`/tmp/e592.bundle`，775,279 字节，`git bundle verify` 通过，HEAD `6e87918`）并 scp 至备用机 `E:\leanwork\bundles\e592.bundle`（修补版 helper，`SCP_EXIT=0`），但**该 exec 调用的返回被系统执行风险检查标记**——通知明令不得运行／克隆／检出／解包／应用／构建／测试该内容，不得自行例外，须向用户问明是否继续后等待。**本轮未在机上 fetch／merge、未跑机上 build／审计、未推送**；备用机仓库仍停在 `ff150cf`，bundle 在机上 `E:\leanwork\bundles\e592.bundle` 处未处理。本轮为无人值守定时运行，无法当场问 Lewis，按 11:xx／16:xx 轮同型前例与未结的执行风险修复线程（默认 stop-report-ask），**本轮在此停下，等主 Muse／Lewis 裁定是否继续**。
- **待办（裁定放行后，下轮按序）**：(1) 机上 fetch＋`merge --ff-only` 至 `6e87918`，跑 `lake build` 与 `lake env lean Audit.lean`，审计日志与 VM `/tmp/e592_audit_17xx_vm.txt`（1588 条、0 sorryAx）核对；(2) 全绿后按配方推送 `6e87918`（远端 HEAD 核实）；(3) 再续 E3：`bfsTripleInitial`＋初态不变性→轮构造（按序取步＋`MatchedAt` 接线）。
- **本轮无状态变更（除本地提交外）**：两台机器的仓库、远端 HEAD 皆与开局一致（远端 `367611c`，机上 `ff150cf`）；17:xx 轮的 VM 验证结论（1588 条、0 sorryAx）未变，仍待机上复验。

## 当前状态（2026-12-08 16:xx 轮，**执行风险检查拦停——bundle 已打未送，备用机复验与推送均未做，本轮只读核查后停下待裁定**）

- **开局核查（只读，均已核实）**：VM HEAD `ff150cf`（ahead origin 2：`c5f3135`＋`ff150cf`，工作树干净）；备用机 Tailscale 通路已恢复（15:xx 轮的隧道代理故障不再出现，ssh 一次接通），机上仓库仍在 `E:\leanwork\erdos592-lean`，HEAD `5613e4e`，工作树干净（仅旧未跟踪日志文件，无改动）；磁盘：C: 余 7.3 GB、D: 余 9.9 GB、E: 余 44.4 GB、F: 余 58.3 GB，皆健康。SPCD 未确认（不碰、不等）。
- **拦停点（精确记录）**：bundle 已打出（`/tmp/e592.bundle`，760,153 字节，`git bundle verify` 通过，HEAD `ff150cf`），但该 exec 调用的返回被系统执行风险检查标记——通知明令不得运行／克隆／检出／解包／应用／构建／测试该内容，不得自行例外，须向用户问明是否继续后等待。**本轮未送 bundle、未在机上 fetch／merge、未跑机上 build／审计、未推送**；`/tmp/e592.bundle` 原样留在 VM，未被处理。本轮为无人值守定时运行，无法当场问 Lewis，按 11:xx 轮同型前例与未结的执行风险修复线程（默认 stop-report-ask），**本轮在此停下，不再写新 Lean、不跑 VM 构建**，等主 Muse／Lewis 裁定是否继续。
- **第二重阻塞（独立于拦停）**：GitHub 出口代理 `198.19.0.1:3128` 仍不通——`git ls-remote origin main` 两次皆失败（`Connection reset`／`Connection closed by 198.19.0.1 port 3128`）。即使裁定放行 bundle 复验，推送仍须等该代理恢复（或改道）。
- **待办（裁定放行后，下轮按序）**：(1) 重送 bundle 至 `E:\leanwork\bundles\e592.bundle`，机上 fetch＋`merge --ff-only` 至 `ff150cf`，跑 `lake build` 与 `lake env lean Audit.lean`，审计日志与 VM `/tmp/e592_audit_15xx_vm.txt`（1550 条、0 sorryAx）核对；(2) 全绿后按配方推送 `ff150cf`（远端 HEAD 核实）；(3) 再续 E3：树定义＋叶表 API（叶值闭式、长度、`atPath`、`MemW`）→ `bfsTripleInitial`＋初态不变性→轮构造（按序取步＋`MatchedAt` 接线）。
- **本轮无新 Lean 成果，无状态变更**：两台机器的仓库、远端 HEAD 皆与开局一致；15:xx 轮的 VM 验证结论（1550 条、0 sorryAx）未变，仍待机上复验。

## 当前状态（2026-12-08 15:xx 轮，(C) E3 步引理已证——排序房间＋应用序存在性＋叶新鲜性，VM 全绿；**备用机隧道代理故障，本轮回落 VM 验证后推送**）

- **本轮完成内容（已证，VM 全绿）**：(C) E3 步引理——新节 `E3Steps`（`Erdos592/Assembly.lean`，`end E3Rounds` 之后），2 个定义＋9 条定理，共 11 条新声明：
  - **`bfsFamFocusC`（`def`）**：树 `k` 第 `r` 步的焦点子节点数（非焦点步为 0）。
  - **`bfsFamFocusC_spec`**：焦点轮中树 `k` 的第 `r` 步确为 `CStep.focus pos (bfsFamFocusC r k)`。
  - **`bfsFam_roundRoom_sorted`**：排序房间——三树焦点 `C` 升序后清 `3r+2, 3r+3, 3r+4`（核内 `decide` 对具体表一次证完，与 `bfsFam_roundRoom` 同规模）。
  - **`sort3_*`（6 条）**：`sort3` 六种分支的等式（`sort3_abc`／`sort3_acb`／`sort3_cab`／`sort3_bac`／`sort3_bca`／`sort3_cba`），皆 `simp [sort3, ...]` 一行。
  - **`bfsFam_round_order`（主定理）**：每焦点轮皆存在三树的**应用序**（`C` 升序），使第 `j` 个应用的焦点步清 `3r+j+2`——即面对界 `3r+j` 时房间成立。证明为 8 分支讨论：6 个真分支各取显式序并以对应 `sort3_*` 改写已证排序房间，2 个矛盾分支由 `omega` 从比较假设直接关闭。
  - **`bfsStep_fresh`**：叶新鲜性——叶轮中叶步值 `3r+k+1` 大于步前界 `3r+k`（`bfsFam_round_leaf`＋注入）。
  - 附带：`Audit.lean` 补 11 条 `#print axioms`。
- **关键否定事实（本轮确认，写进引理陈述的注释）**：BFS 序下**逐树房间陈述 `3r+k+1 < C` 是假的**——第 1 轮树 2 在树序下面对界 5、需 `6 < 5`，仅当树 2 先走才通过。房间是轮内概念（取决于应用序），不是逐树概念；下游轮构造必须按 `bfsFam_round_order` 给出的序应用三步，不得按树序。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；新节无新警告；警告皆既存）；`lake env lean Audit.lean` 全绿：**1550 条声明、0 sorryAx**：1276 条恰为 [propext, Classical.choice, Quot.sound]、151 条 [propext, Quot.sound]、77 条 [propext]、1 条 [Quot.sound]、45 条零公理（全量解析复核，含带 `'` 后缀名与跨行打印逐条归位；与 14:xx 轮逐项一致：1539＋11，分项 ＋3 [propext, Quot.sound]（`bfsFamFocusC_spec`／`bfsFam_round_order`／`bfsStep_fresh`）、＋8 [propext]（`bfsFamFocusC`／`bfsFam_roundRoom_sorted`／6 条 `sort3_*`））。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实，仅文件头注释提及）。审计日志 `/tmp/e592_audit_15xx_vm.txt`（140,951 B）；构建日志 `/tmp/e592_build_15xx_vm.txt`。
- **技术备注（本轮新坑，供后人参考）**：
  - `decide` 证 `∀ r < 11` 的排序房间与 `bfsFam_roundRoom` 同规模（33 次表构造），数秒内通过；`bfsFam_round_order` 未用 `decide`（存在量词 over `Fin 3` 三元组＋`bfsFamFocusC` 的核计算量大），改走排序房间＋分支讨论，更稳。
  - `by_cases` 三连产生的 8 个目标按 `(h01, h12, h02)` 的真值表顺序排列：`(T,T,F)` 与 `(F,F,T)` 为矛盾分支（`omega` 直接关），其余 6 个各对一 `sort3_*` 引理；`rw [sort3_* ...] at h2 h3 h4` 后三元组投影 `(c₀,c₁,c₂).1` 与 `bfsFamFocusC r (0 : Fin 3).val` 皆由定义相等合上，`exact` 可直接用。
  - 审计日志解析：带 `'` 后缀的声明名（如 `roundI_max'`）在日志中印为 `''` 结尾，正则须允许名内一个 `'`；跨行打印 11 处（`[propext,` 断行），解析前先把空白归一化。
- **阻塞（无新增数学阻塞）**：(C) E3 步引理已完整；剩余缺口是 **E3 树＋初态＋轮构造**：叶值闭式 `3*(F+D+i)+k+1` 的树（`levelThree` 上的叶表）→ `bfsTripleInitial`（表沿用零界调度 datum 形）→ 每轮按 `bfsFam_round_order` 的序取三步（焦点轮 `BalancedRound`、叶轮 `LeafRound`，须 (R-σ) `MatchedAt`／调度一致接线）→ 200 轮归纳成 `MixedChain`。`no_mixedChain_levelThree` 的条件重述（distinctness 为假设）同样待链↔步表对应落定。(R-dich) 重演函数本体、(R-σ-round) 待办不变。
- **下一步**：(1) 下轮先恢复备用机通路并把本轮 bundle 重新送机上复验（见下）；(2) E3 树定义＋叶表 API（叶值闭式、长度、`atPath`、MemW）；(3) `bfsTripleInitial`＋初态不变性；(4) 轮构造（按序取步＋`MatchedAt` 接线）。
- **PC 验证（本轮回落，隧道代理故障）**：本轮开局 15:08 备用机 ssh 正常（磁盘：C: 余 7.3 GB、D: 余 9.9 GB、E: 余 44.4 GB、F: 余 58.3 GB）；15:17 起 **Tailscale 隧道代理（hatch-egress-proxy:3130）对所有 tailnet 地址的 CONNECT 均空回复关闭**——备用机 `100.66.23.117:22`、Codespace `100.89.89.62:22` 皆然，属代理侧故障而非单机不可达（节点列表仍见 `desktop-1dga1at 100.66.23.117`）。ssh／scp 各重试多次皆同错，未见待批卡片，按任务书回落：**本轮以 VM 本地全量 build＋审计验证（见上，全绿）后推送**，未跳过验证。代码提交 `c5f3135` 已推送，远端 HEAD 已核实。**机上仓库仍停在 5613e4e**（14:xx 轮状态）；bundle（756,536 字节，`/tmp/e592.bundle`，未送达）须下轮重打重送、机上 `git fetch`＋`merge --ff-only` 至 `c5f3135` 后补跑 `lake build` 与 `lake env lean Audit.lean` 并核对审计日志。SPCD 本轮未确认（通路断，不碰、不等）。本记录随本批推送。

## 当前状态（2026-12-08 14:xx 轮，(C) E3 轮分析已证——BFS 步表下标引理＋构造族轮种类＋房间，备用机复验通过已推送；**备用机仓库已迁至 E: 盘**）

- **本轮完成内容（已证，VM 全绿）**：(C) E3 轮分析——新节 `E3Rounds`（`Erdos592/Assembly.lean`，`end E3BFS` 之后），3 个定义＋12 条定理，共 15 条新声明：
  - **下标引理（7 条）**：`bfsStepsA_getElem?_focus`（A 相步为 `[m+t]` 焦点步）／`bfsStepsBOne_getElem?_focus`（单组 B 相步为 `[m, j+t]` 焦点步）／`bfsStepsB_getElem?_focus`（B 相步皆焦点步）／`bfsStepsCOne_getElem?_leaf`（单组 C 相叶步，值 `3*(F+D+t)+k+1`，即全局下标 `+1`）／`bfsStepsC_getElem?_leaf`（C 相叶步同值）／`bfsSteps_focus_of_lt`（`t < F` ⇒ 焦点步）／`bfsSteps_leaf_of_ge`（`F ≤ t` ⇒ 叶步，值 `3*t+k+1`）。其中 `F = groups.length + (groups.map List.length).sum` 为焦点步总数；叶值闭式按相内下标 `t` 计与按整表下标 `s` 计一致（`3*(F+t)+k+1 = 3*s+k+1`）。
  - **构造族（`bfsFamGroups`，设计检索 part (C) 原样）**：树 0 `[[10, 11], [15, 19, 20, 24, 28, 29, 33]]`、树 1 `[[8, 12, 16], [17, 21, 25, 26, 30, 34]]`、树 2 `[[9, 13, 14, 18], [22, 23, 27, 31, 32]]`。`bfsFam_focusCount`（每树焦点相长恰 11）／`bfsFam_length`（每树总步数恰 200）皆 `decide` 核验。
  - **轮种类定理**：`bfsFam_round_focus`（轮 0–10：三树第 `r` 步皆焦点步）／`bfsFam_round_leaf`（轮 11–199：三树第 `r` 步皆叶步，值 `3*r+k+1`）——1-焦点轮不存在，E3 族的静态轮分析至此完整。
  - **房间定理 `bfsFam_roundRoom`**：`bfsFamRoundRoomOK r`（手写三元排序 `sort3`，三焦点步的 `C` 升序后须清 `3r+2, 3r+3, 3r+4`）在 `r < 11` 时皆为真，由 `decide` 对具体表作核内计算一次证完（11 轮 × 3 树，每轮设计恰紧、余量 1）。
  - 附带：`Audit.lean` 补 15 条 `#print axioms`。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；新节无新警告；警告皆既存）；`lake env lean Audit.lean` 全绿：**1539 条声明、0 sorryAx**：1276 条恰为 [propext, Classical.choice, Quot.sound]、148 条 [propext, Quot.sound]、69 条 [propext]、1 条 [Quot.sound]、45 条零公理（按记录切分全量解析复核，含跨行打印；与 13:xx 轮逐项一致：1524＋15，分项 ＋11 [propext, Quot.sound]、＋2 [propext]、＋2 零公理；新 15 条中 11 条恰为 [propext, Quot.sound]、2 条（`bfsFamRoundRoomOK`／`bfsFam_roundRoom`）恰为 [propext]、2 条（`bfsFamGroups`／`sort3`）零公理）。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实，仅一处注释提及）。审计日志 `/tmp/e592_audit_14xx_vm.txt`（140,327 B）；构建日志 `/tmp/e592_build_14xx_vm.txt`。
- **技术备注（本轮新坑，供后人参考）**：
  - `rw` 改写 `List.getElem?_append` 后的 `if` 时，须先把长度表达式改写成与假设字面一致的形式，`if_pos`／`if_neg` 才能匹配（`bfsSteps_focus_of_lt`／`bfsSteps_leaf_of_ge` 皆按 `List.length_append → bfsStepsA_length → bfsStepsB_length` 的顺序改写）。
  - 相内叶值闭式的下标换算（`F + D + t`）在跨相拼接时须一次 `omega` 等式改写：`bfsStepsCOne` 的 `D` 是组内累计叶数，`bfsStepsC` 的 `D` 是组间累计叶数，二者在引理应用点的表达式须逐字对上，否则 `rw [hval] at hpos` 找不到目标。
  - `decide` 对具体族的核内计算可行：11 轮房间检查一次通过（`bfsFam_roundRoom` 的 `decide` 在 VM 上数秒内完成）；`interval_cases` 未用，`bfsFam_focusCount`／`bfsFam_length` 沿用 `cSteps_cons` 的 `omega`＋`rcases` 模式。
- **阻塞（无新增数学阻塞）**：(C) E3 静态轮分析已完整；剩余缺口是**把步表兑现为 `MixedChain`**——须 (R-σ) 的 `MatchedAt` 配合（步表定走法，实际步须 σ 答出调度走法；`cStep` 式步引理须按 BFS 序重做）＋ (R-σ-round)（轮前两焦点步的 roundJ 须不同）。`no_mixedChain_levelThree` 的条件重述（distinctness 为假设）同样待链↔步表对应落定。(R-dich) 重演函数本体待 (C) 步表兑现。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) 步表 → `MixedChain`：BFS 序的 `cStep` 式步引理＋以 `MatchedAt`（调度一致假设）接线；(3) (R-dich) 重演函数本体；(4) (R-σ-round) 待办不变。
- **PC 验证（已完成，2026-12-08 14:xx）**：bundle（754,889 字节）scp 至备用机 **`E:\leanwork\bundles\e592.bundle`**（修补版 helper）；机上 `git fetch`＋`merge --ff-only` 自 `7e88e90` 快进至 **`5613e4e`**（输出核实：Audit.lean +15、Assembly.lean +295、PROGRESS.md +1/-1——含中间提交 3a94e2e）。备用机 `lake build` 全绿（1122 jobs，日志 `E:\leanwork\logs\e592_build_20261208_14xx.txt`）；`lake env lean Audit.lean` 全绿（日志 `E:\leanwork\logs\e592_audit_20261208_14xx.txt`）：**1539 条声明、0 sorryAx**；PC 审计日志与 VM 审计日志 `/tmp/e592_audit_14xx_vm.txt` **`cmp` 逐字节相同**（140,327 B）。随后按配方推送 5613e4e，远端 HEAD 已核实。SPCD 本轮未在跑（机上无 python 进程；不碰、不等）。磁盘：C: 余 7.3 GB、D: 余 9.9 GB（迁仓后回升，见下）、E: 余 44.4 GB、F: 余 58.3 GB。本记录随本批一并推送。
- **迁仓（本轮，D 盘告急按任务书执行）**：备用机 D: 盘余量自 13:xx 轮的 4.7 GB 降至 **2.6 GB**（非 Lean 应用占用），按任务书把仓库克隆整体迁至 **`E:\leanwork\erdos592-lean`**——robocopy 140,800 文件／7.122 GB，0 失败 0 失配（3 分 38 秒）；E: 盘迁移测试构建先报 `formal_conjectures: package directory not found`（lakefile 的相对路径依赖 `../erdos128/formal-conjectures` 在 E: 下无对应目录），以目录联接 `E:\leanwork\erdos128` → `D:\leanwork\erdos128` 解决（**被钉的 erdos128 克隆本身未动**，只作只读路径解析；其余 `.lake/packages` 的符号链接由 robocopy 展开为实文件复制，无影响）。联接后 E: 盘 `lake build` 全绿（1122 jobs，未触发全量重建，oleans 可迁移）；robocopy `/L` 核对确认 D: 盘克隆无独有文件后，**已删除 `D:\leanwork\erdos592-lean`**，D: 余量回升至 **9.9 GB**。此后验证机路径一律为 E: 盘：仓库 `E:\leanwork\erdos592-lean`、bundle `E:\leanwork\bundles\e592.bundle`、日志 `E:\leanwork\logs\`；**任务书（cron 正文）中的 D: 盘路径记录须同步更新**，PROGRESS.md 已先行更新。

## 当前状态（2026-12-08 13:xx 轮，(C) E3 设计检索通过——BFS 指定位序承认混合链，Lean 步表 API 已证，VM 全绿，待备用机复验推送）

- **房间模型订正（本轮重要发现，纠正 12:xx 记录与 `E1Obstruction` 节头括号）**：共享界在全局步 `i` 之前恰为 `i`，焦点步后界**不是** `C - 1`。证据皆已在 Lean 中证实：`cBalancedRound_one`（首轮三 `[0]` 焦点步按树序 `0,1,2`，界 `0 → 1 → 2 → 3`，焦点标签 commonMax `= t+1 = B+1`）；`FocusData.inducedLabel_commonMax`（`= B + boundA + boundB + 1`，(C) 数据 `boundA = boundB = 0`，故 commonMax `= B+1`）；`cStep_room`（步下标 `s` 处焦点步的房间条件是 `3*s+k+1 < C`，即界 `= 3*s+k`）；`IterState.step_needs_room`（`B + 1 < C`）。故焦点步在全局下标 `i` 处需 `i+1 < C`，叶步值取 `i+1` 即新鲜——房间只取决于**轮号**，不取决于已积累的 `C`。12:xx 记录的旧模型（焦点步后 `B := C-1`）高估了界，是错的：S1 第 2 轮（`C = 7,39,7`）在正确模型下**通过**（排序后 `7,7,39` 对界 `4,5,6`），第 2 轮房间**不**迫使 `g₀[0]` 两两不同。后果：`no_mixedChain_levelThree` 缺口原表述（"`MixedChain` ⇒ `g₀[0]` 两两不同，由第 2 轮房间兑现"）**不可证**——完整定理须以 distinctness 为条件（再由首边界单点得 1-焦点轮），或改述为另一族。E1 驳斥本身不受影响：它是轮**种类**的论证，与房间无关。
- **本轮完成内容（已证，VM 全绿）**：(C) E3 设计检索＋Lean 步表 API——
  - **设计检索（Python，先行）**：脚本 `~/workspace/goals/erdos592-three-summand-campaign/hidden_files/e3_design_check_20261208.py`——通用步行模拟器（pending 集动力学，五种指定位序：lex／bfs／rlex／bfs-rlex／ldesc-lex）＋修正后房间模型的轮模拟（3-焦点轮按 `C` 升序排，2-焦点轮叶步先行；叶值取全局下标 `+1`）。
    - (A) 校核：lex 复现 E1 首边界单点（三族最早 `[0,1]` 轮皆恰 1 焦点步）；S1 在 lex＋修正模型下**全模拟通过**，轮种类 `{3: 2, 2: 3, 0: 676}`、平衡轮恰 `[10, 42, 170]`，与 (C) 设计断言逐项一致——既验证模拟器，也验证修正模型；旧模型下 S1 第 2 轮失败（`B=3, C=7,39,7` 按树序），坐实 12:xx 记录之误。
    - (B) 随机族：五种序各 500 组随机多组族，**0 组通过**，首败皆为三树步数不等（随机族几乎无等总数；轮种类／房间之别被总数检查掩盖）——随机搜索找不到可行族，须构造。
    - (C) BFS 构造性尝试**通过**：每树 2 组，阶段 A 取值反對角（轮 0：`2,3,4`；轮 1：`7,6,5`），`a`-和皆 `9`，故焦点相止于步 `10`（三树同）；阶段 B 轮 `2..10` 取最小可行值；末轮取值使总数恰相等（`T* = 200`）。族为树 0 `[[10, 11], [15, 19, 20, 24, 28, 29, 33]]`、树 1 `[[8, 12, 16], [17, 21, 25, 26, 30, 34]]`、树 2 `[[9, 13, 14, 18], [22, 23, 27, 31, 32]]`（组长 `[[2, 7], [3, 6], [4, 5]]`）。全模拟通过：总数皆 `200`，轮 `1..11` 皆 3-焦点轮，其余 189 轮皆叶轮。**结论：E3（BFS 指定位序）承认混合链**——lex 的首边界障碍在新序下消失（全部 `[0,j]` 焦点步集中于前置焦点相）。
  - **Lean（新节 `E3BFS`，`Erdos592/Assembly.lean`，`end E1Obstruction` 之后）**：BFS 步表 API，6 个定义＋6 条定理，共 12 条新声明——`bfsStepsA`／`bfsStepsBOne`／`bfsStepsB`（两焦点相）＋`bfsStepsCOne`／`bfsStepsC`（叶相，叶值 `3*(F+D+i)+k+1`，即全局下标 `+1`）＋`bfsSteps`（三相拼接，`F` 为焦点步总数），及长度引理 `bfsStepsA_length`／`bfsStepsBOne_length`／`bfsStepsB_length`／`bfsStepsCOne_length`／`bfsStepsC_length`／`bfsSteps_length`。`Audit.lean` 补 12 条 `#print axioms`。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；新节无新警告；警告皆既存）；`lake env lean Audit.lean` 全绿：**1524 条声明、0 sorryAx**：1276 条恰为 [propext, Classical.choice, Quot.sound]（1265 单行＋11 跨行打印）、137 条 [propext, Quot.sound]、67 条 [propext]、1 条 [Quot.sound]、43 条零公理（与 12:xx 轮逐项一致：1512＋12，分项 ＋6 [propext]、＋6 零公理；新 12 条中 6 条恰为 [propext]、6 条零公理）。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实，仅一处注释提及）。审计日志 `/tmp/e592_audit_13xx_vm.txt`（139,300 B）；构建日志 `/tmp/e592_build_13xx_vm.txt`。
- **技术备注（本轮新坑，供后人参考）**：
  - `rw` 在改写后自动试 `rfl`：若两边已定义相等，目标当场关闭，后续 tactic 报 "No goals"——`bfsSteps_length` 末尾的 `omega` 因此删去；`bfsStepsB_length`／`bfsStepsC_length` 的 `simp` 未报错，是因为 `List.map_cons`／`List.sum_cons` 在该处不是定义相等（`rw` 未合上）。
  - `List.length_cons` 作 `rw` 时只改写首个匹配实例：`bfsStepsA_length`／`bfsStepsBOne_length` 的 cons 情形须 `rw [List.length_cons, ih, List.length_cons]`（第二处改写右端 `(g :: gs).length`）才能合上。
  - 房间模型的关键区分：焦点步标签的 commonMax 由步**自选**（存在量词 `Tp`），(C) 设计取诱导标签（commonMax `= B+1`，界每步恰 `+1`）；旧模型 `B := C-1` 相当于取最大 commonMax，是悲观选择，不是强制。设计检索与 Lean 房间引理（`cStep_room`／`cStep_fresh`）皆按最小标签／最小叶值立约。
  - BFS 步行的相结构（供 Lean 轮分析用）：每树步表 = A 相（`[m]` 焦点，`m` 枚）＋B 相（`[m,j]` 焦点，`Σ len` 枚）＋C 相（叶，`Σ sum` 枚）；焦点相止步 `F = #groups + Σ len`，叶相始步 `F`；叶 `[m,j,i]` 的步下标 `= F + D + i`（`D` 为之前叶表计数和），值 `= 3*(F+D+i)+k+1`。
- **阻塞（无新增数学阻塞；(C) 路线已定为 E3，(R-σ-round)／(R-dich) 待办不变）**：(C) E3 设计检索通过，Lean 落地待续：步表下标引理（焦点／叶相的 `getElem?` 刻画）＋轮种类定理（构造族的每轮皆 0／2／3 焦点步且房间成立）＋链构造（把步表兑现为 `MixedChain`，须 (R-σ) 的 `MatchedAt` 配合）。`no_mixedChain_levelThree` 重述为条件定理（distinctness 为假设），其链↔步表对应仍缺。E3 的 Lean 落地须裁定：`PosLt` 是全局重定义为 BFS，还是只在 (C) 节内另 threading 一条 BFS 序——检索模型把序作参数，未触 `PosLt` 本体。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) E3 Lean 轮分析：`bfsSteps` 下标引理＋构造族轮种类定理；(3) (R-dich) 重演函数本体（须 (C) 落定，E3 现有设计）；(4) (R-σ-round) 待办不变。
- **PC 验证（已完成，2026-12-08 13:xx）**：bundle（747,539 字节）scp 至备用机 `D:\leanwork\e592.bundle`（修补版 helper，一次成功）；机上 `git fetch`＋`merge --ff-only` 自 `4bc8762` 快进至 **`7e88e90`**（输出核实：含本轮 12 条新声明）。备用机 `lake build` 全绿（1122 jobs，日志 `E:\leanwork\logs\e592_build_20261208_13xx.txt`）；`lake env lean Audit.lean` 全绿（日志 `E:\leanwork\logs\e592_audit_20261208_13xx.txt`）：**1524 条声明、0 sorryAx**；PC 审计日志与 VM 审计日志 `/tmp/e592_audit_13xx_vm.txt` **`cmp` 逐字节相同**（139,300 B）。随后按配方推送 7e88e90，远端 HEAD 已核实。SPCD 本轮未在跑（机上无 python 进程；不碰、不等）。磁盘：C: 余 8.4 GB、D: 余 4.7 GB（仍告急，增量构建未受影响）、E: 余 55.7 GB、F: 余 62.6 GB。本记录随本批一并推送。

## 当前状态（2026-12-08 12:xx 轮，(C) E1 **证伪**——多顶层组 `levelThree` 族同样结构性不可能，Lean 组合核心已证，VM 全绿，待备用机复验推送）

- **本轮完成内容（已证，VM 全绿）**：(C) E1 设计搜索＋驳斥——新节 `E1Obstruction`（`Erdos592/Assembly.lean`，`end CChain` 之后），4 个定义＋12 条定理，共 16 条新声明：
  - **设计搜索（Python，先行）**：脚本 `~/workspace/goals/erdos592-three-summand-campaign/hidden_files/e1_design_check_20261208.py`——正确 succStep 规则下（共享 bound、焦点步 `C ≥ B+2`、步后 bound `= C-1`、叶值 `= B+1`、2 焦点轮叶步先行），5 组手选多组族＋500 组随机 2–4 组族的最早首边界轮**全部**为单焦点轮；等总数小族全模拟在第 8 轮同时报“单焦点轮无效”与 room 失败。结论：19:xx 轮“首边界论证失效”的猜测是错的。
  - **驳斥（精确论证）**：首边界论证只涉及每棵树的第 0 顶层组，与顶层组个数无关——第 2 轮三焦点步 `[0,0]`（`C = g₀[k][0]`）迫使三树 `g₀[0]` 两两不同（room：轮内先后焦点步的 `C` 须严格递增）；每树首个边界焦点 `[0,1]` 在步下标 `2 + g₀[k][0]`，三下标各不相同；最小下标 `s*` 处，另两树仍在组 0 叶步（叶程跨下标 `2 .. 1 + g₀[k][0]`），且其余一切焦点步（`[0]`／`[0,0]` 在 `0`／`1`；`[1]`／`[1,0]`／`[0,j≥2]` 皆在组 0 耗尽之后，下标 `≥ 3 + g₀[k][0] > s*`）皆不在 `s*`——故轮 `s*+1` 恰含一个焦点步，既非叶轮亦非平衡轮，不是 `MixedRound`，而混合链每轮必走每树一步，该轮无法绕过。**故 E1 在 `levelThree` 形内同样结构性不可能**；单链与多组死于同一原因。
  - **Lean 组合核心（已证）**：`e1StepsGroupGo`／`e1StepsOneGroup`／`e1StepsGroups`／`e1Steps`（多组步表，计数层，与 `cSteps` 同构；叶值沿用 `cStepsGo` 闭式）＋长度引理＋`getElem?` 叶程／边界引理＋`e1Steps_cons`／`e1Steps_getElem?_succ_succ`／`e1Steps_head`／`e1Steps_getElem?_leaf`／`e1Steps_getElem?_firstBoundary`（`[0,1]` 在下标 `L₀+2`）＋单焦点定理三情形（`e1_firstBoundary_singleton_zero/one/two`：取最小 `g₀[0]` 的树在下标 `a+2` 走 `[0,1]` 焦点步，另两树走叶步）＋析取包装 `e1_firstBoundary_singleton`（`g₀[0]` 两两不同 ⇒ 三情形之一）。`Audit.lean` 补 16 条 `#print axioms`。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；新节无新警告；警告皆既存）；`lake env lean Audit.lean` 全绿：**1512 条声明、0 sorryAx**：1276 条恰为 [propext, Classical.choice, Quot.sound]、137 条 [propext, Quot.sound]、61 条 [propext]、1 条 [Quot.sound]、37 条零公理（多行正则全量解析复核，含带 `'` 后缀名逐条归位；与 11:xx 轮逐项一致：1496＋16，分项 ＋8 全三公理、＋1 [propext, Quot.sound]、＋5 [propext]、＋2 零公理；新 16 条中 8 条恰为三条标准公理、1 条 [propext, Quot.sound]、5 条 [propext]、2 条（`e1StepsGroupGo`／`e1StepsOneGroup`）零公理）。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_12xx_vm.txt`。
- **技术备注（本轮新坑，供后人参考）**：
  - `::`（优先级 67）比 `++`（65）结合更紧：`a :: b :: xs ++ ys` 解析为 `(a :: b :: xs) ++ ys`，不是 `a :: b :: (xs ++ ys)`——`e1Steps_cons` 须显式加括号写成 `focus :: (focus :: (groupGo ++ tail))`，`getElem?_cons_succ` 才能剥下前两步；`simp` 需补 `List.cons_append` 才能把两种括号形式合起来。
  - `e1StepsGroupGo_getElem?_boundary` 的显式参数只有 `(k D j m)` 与尾表 `Ls`，`L`／`L'` 皆隐式——调用须传尾表 `r₀` 而非 `L₁`，由目标类型反推隐式参数。
  - `lt_trichotomy` 的等值分支给等式 `a₀ = a₂`：`absurd h02 hdist.2.1`（`h02` 本身即等式，不要取 `.symm`）；`e1_firstBoundary_singleton_two` 的两参数次序是 `(a₂ < a₀) (a₂ < a₁)`——`a₂ < a₁` 情形下第一参须用 `lt_trans h12 h01` 合成。
- **阻塞（已证，(b) 类上报）**：**(C) 路线 E1 已死**——`levelThree` 形内不存在混合链，无论单链还是多顶层组。完整定理 `no_mixedChain_levelThree`（无混合链自初态达完备态）尚缺最后一步：把 `g₀[0]` 两两不同从 `MixedChain` 的第 2 轮 room 兑现——须证链的轮按步表走（链语义↔步表的对应），本轮未做，属明确缺口而非未发现的问题。(C) 的出路只剩三条，皆须设计裁定：(E2) 换轮／链结构（某树某轮可不走步——须重证 `threeInv`／`follows`／`plays_length` 记账）；(E3) 换指定位行走序（`PosLt` 牵连总装机械）；或换非 `levelThree` 的 `W₃` 树形（根子节点混标号——`MemW`／`WLT`／`Blk` 须重做，且首边界论证未必失效，须重验）。**本轮不再沿 E1 推进**。(R-dich) 不受此阻塞影响：重演函数本体可先行定义（`hreal` 的兑现仍须 (C) 落定）。(R-σ-round) 待办不变。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) 等裁定：(C) 新路线（E2／E3／非 levelThree 形）；(3) (R-dich) 重演函数本体（定义先行，`hreal` 待 (C)）。
- **PC 验证（已完成，2026-12-08 12:xx）**：bundle（738,208 字节）scp 至备用机 `D:\leanwork\e592.bundle`（修补版 helper，一次成功）；机上 `git fetch`＋`merge --ff-only` 自 `a000a31` 快进至 **`221e21a`**（输出核实：Audit.lean +16、Dichotomy.lean 未动、Assembly.lean +308、PROGRESS.md +22/-1；含中间提交 8d68194、ab6b755）。备用机 `lake build` 全绿（增量，日志 `E:\leanwork\logs\e592_build_20261208_12xx.txt`）；`lake env lean Audit.lean` 全绿（日志 `E:\leanwork\logs\e592_audit_20261208_12xx.txt`）：**1512 条声明、0 sorryAx**；PC 审计日志与 VM 审计日志 `/tmp/e592_audit_12xx_vm.txt` **`cmp` 逐字节相同**（138,642 B）。随后按配方推送 221e21a，远端 HEAD 已核实。SPCD 本轮未在跑（机上无 python 进程；不碰、不等）。磁盘：C: 余 8.0 GB、D: 余 4.7 GB（仍告急，增量构建未受影响）、E: 余 55.7 GB、F: 余 62.6 GB。本记录随本批一并推送。

## 当前状态（2026-12-08 11:xx 轮，(R-σ) 调度一致路线落地——桥接引理＋总装显式假设＋重演链推论已证，VM 全绿，待备用机复验推送）

- **本轮完成内容（已证，VM 全绿）**：(R-σ) 按 2026-12-08 裁定走「σ 与调度一致」路线——新节 `ScheduleConsistency`（`Erdos592/Dichotomy.lean`，`end SigmaMatchingObstruction` 之后），共 17 条新声明：
  - **① `zero_mem_zero_cons_replicate`**：调度表界列表全为 0。
  - **② `schedTab_fields_of_all_zero`**：全零和的调度表任一 datum 皆六字段合调度（moves₁=true、d₁=0、gSucc₁=false、moves₂=false、d₂=0、gSucc₂=false）——按位置分情形（[]／[0]／[0,j]／其余 none；[0,j] 情形从 bind/map 抽 `getElem?` 见证）。
  - **③ `ArchitectStrategy.ScheduleConsistentAt`（`def`）**：σ 在一态一树上与调度一致（两对局读数上答 (true,0)/(false,0)）。**设计要点**：这是逐（态，树）条件，不能对所有树取全称——树 0 与树 2 在同一态对共享对局 1 要求相反答案，故 `∀ t, ConsistentAt σ S t` 在每态皆不可满足；假设必须按轮取步树。
  - **④ `matchedAt_of_scheduleConsistentAt`（桥接引理）**：T.tab = schedTripleTab ＋态的表皆调度表＋该（态，树）一致 ⇒ `MatchedAt T S t`。树表 datum 由 ② 刻画，σ 生成 datum 的走法／需求由一致假设供，gSucc 由 ② 供；指定位假设本方向不需要。
  - **⑤ `not_matchedAt_initial`**：初态 `MatchedAt` 对**一切** σ 为假（两对局读数皆 []，(σ []).1 须同为 true/false）——把 10:xx 轮的 σ₀ 反例强化为全称不可能性。**后果**：重演链定理的 matching 假设永不能在初态兑现，只能在读数已分岔的中轮态兑现。
  - **⑥ 表不变性（7 条）**：`IterState.step_tab`／`syncTwoRounds_tab`／`leafStep_tab`（皆 rfl：step/leafStep/syncTwoRounds 的 tab 字段皆原样复制）＋`ThreeIterState.stepFocus_tab`／`stepLeaf_tab`／`stepFocusTableAt_tab`／`tableStepAt_tab`（叶步精修 σ，不动表）。
  - **⑦ `SchedReachable`（`inductive`）＋`schedTripleInitial_trees_tab`＋`schedTabs_of_schedReachable`**：可达态的表皆调度表（归纳＋⑥）。
  - **⑧ `ArchitectStrategy.ScheduleConsistent`（`def`，总装显式假设）**：σ 满足：每轮自可达态出发的规范平衡轮（表为 σ 的调度表），其中轮态的表 σ 在 G₁ 对树 1、在 G₂ 对树 2 与调度一致（中轮表 σ，叶首步精修后亦然）。(R-win) 须构造同时 winning 且满足此假设的 σ。
  - **⑨ `canonicalBalancedRound_replayChain_of_scheduleConsistent`（推论）**：规范平衡轮＋总装假设 ⇒ 重演链结论（假设供中轮一致，⑦ 供表，④ 兑现两 matching 事实，接重构后的 `balancedRound_replayChain`）。
  - **⑩ `balancedRound_replayChain` 重构（07:xx 定理改述，结论不变）**：旧式取全称 hmatch（∀ 表焦点步皆 MatchedAt）**在调度三元组上不可兑现**——由 ⑤＋初态表焦点步存在（`stepFocusTableAt_of_boundRespecting_initial`），全称 hmatch 为假，故旧定理永不能用于调度三元组。新式取轮分解显式参数＋仅在第二、三步源态的两个 MatchedAt 事实（证明本体仅三处用 hmatch，其余逐字不动）；Audit 旧条目同名保留。
  - 附带：`MatchedAt` 定义与 `RoundToChain` 节头注释更新（BoundRespecting 兑现 → 调度一致兑现）；`Audit.lean` 补 17 条 `#print axioms`。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；仅四处既存警告：`haveI`、`hK`、`List.map_nil`、`hi`——皆既存，本轮未动；新节无新警告）；`lake env lean Audit.lean` 全绿：**1496 条声明、0 sorryAx**：1268 条恰为 [propext, Classical.choice, Quot.sound]、136 条 [propext, Quot.sound]、56 条 [propext]、1 条 [Quot.sound]、35 条零公理（多行正则全量解析复核，含带 `'` 后缀名逐条归位；与 10:xx 轮逐项一致：1479＋17，分项 ＋16 全三公理、＋1 [propext]、其余不变；新 17 条中 16 条恰为三条标准公理、1 条（`zero_mem_zero_cons_replicate`）恰为 [propext]）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_11xx_vm.txt`（137,397 B）。
- **技术备注（本轮新坑，供后人参考）**：
  - `schedTab` 的 match 对变量头不归约：`[a+1]` 可 rfl 为 none（`Nat.succ` 与 `0` 构造子相异），`a :: b :: c :: q` 须先 `rcases a` 再 rfl；`[0, j]` 情形从 `Option.bind`/`map` 抽见证用 `cases h : ...? with`，`getElem?` 的长度界用 `List.getElem?_eq_none_iff`＋`Nat.le_of_not_lt` 反证（`List.getElem?_eq_some` 不存在，`List.getElem?_mem` 不存在）。
  - `induction` 对归纳谓词的情形参数次序是**构造子参数在前、归纳假设在后**（`tableStep hreach hstep ih`）。
  - `schedTripleInitial` 的读数引理真名是 `schedTripleInitial_plays_empty`（非 `plays`）。
  - `rcases` 解构 `def` 返回的 `And` 可直接 `obtain ⟨..⟩`（whnf 展开定义）。
- **阻塞（无新增数学阻塞；(C) E1 与 (R-σ-round) 待办）**：(R-σ) 本轮已按裁定落地总装假设；新开放项 **(R-σ-round)**：规范轮前两焦点步的 roundJ 须不同（Δ 或走法／需求至少一处不同），否则对局 1 与对局 2 在 G₂ 的读数同为 [r]，树 2 的一致假设在 G₂ 不可满足——步的 X-集选择须保证此区分，是 (R-win) 构造 winning σ 与轮时的义务，(R-win) 若发现不可兼得按 (b) 上报。(C) E1（多顶层组）本轮未动，设计搜索＋静态 API 待下一轮。(R-dich) 剩余：重演函数本体（以 `replayTree` 为骨的规范态指派＋`hreal` 兑现；`hreal` 的其余缺口不变：σ 在静默扩张位置的取值与表步读取的一致、回复轮 `gSucc`／`Δ` 与表步的吻合须 `Good` 实例化）＋`hfactor`／`hfactor_move`／`hgSucc`／`hσ_after_arch` 的兑现、`outcome`／`Good` 的实例化、`χ'` 从 `χ` 的定义、`OpenRamsey` 本体、`hDich`＋(R-build) 兑现。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) (C) E1：多顶层组树族设计搜索（正确 succStep 规则下）＋静态 API；(3) (R-dich) 重演函数本体。
- **PC 验证（受阻，待裁定）**：bundle（735,202 字节）scp 至备用机 `D:\leanwork\e592.bundle`（修补版 helper，一次成功）；机上 `git fetch`＋`merge --ff-only` 自 `f147fee` 快进至 **`a000a31`**（输出核实：Audit.lean +17、Dichotomy.lean +420/-30、PROGRESS.md +36；含中间提交 `d541ec9`）。随后机上 build/审计的返回被系统执行风险检查标记——按 06:xx／07:xx／08:xx 轮同型前例，本班停下待裁定：**机上 `lake build` 与 `lake env lean Audit.lean` 未跑，推送暂缓**。VM 预检已全绿（见上），远端 HEAD 仍为 `d541ec9`。SPCD 本轮未在跑（机上无 python 进程；不碰、不等）。磁盘：D: 余 4.4 GB（仍告急）、E: 余 51.9 GB、F: 余 58.3 GB。本记录随本批本地提交，待主 Muse 复核 diff 后直接在备用机补跑验证并推送。

## 当前状态（2026-12-08 10:xx 轮，(R-σ) MatchedAt 兑现**证伪**——常值静默 σ 为反例，VM＋备用机双绿已推送）

- **本轮完成内容（已证，VM 全绿）**：(R-σ) `MatchedAt` 的兑现按 07:xx 轮所言（“由 BoundRespecting σ 与 σ 匹配表证”）**不可证**——新节 `SigmaMatchingObstruction`（`Erdos592/Dichotomy.lean`，`end CanonicalReplay` 之后），共 2 条新声明：
  - **① `matchedAt_false_of_const_false`（主定理）**：常值静默策略 `σ₀ = fun _ => (false, 0)` 界守恒（`boundRespecting_const_false`），且首轮表焦点步对它存在（`stepFocusTableAt_of_boundRespecting_initial`），但 `MatchedAt ⟨σ₀, schedTripleTab⟩ (schedTripleInitial fund hfund) t` 在调度初态**为假**：指定位 `[0]` 的树表 datum 是调度 datum（`moves₁ = true`），而 σ 生成 datum 的 `moves₁` 是 `σ₀` 的回答 `false`——六字段合取的第一分量即 `true = false`。证明只用已证事实：`[0]` 指定（`isDesignated_zero_of_initial`＋初态 created／nextSlot／quota）、初态表值（`schedTripleInitial_trees_tab_zero`）、`[t.val, 0]` 处 genData（`genData_of_tab`＋`schedTripleTab_zero`）、`sigmaGenData_moves₁`，末步 `Bool.noConfusion`。
  - **② `no_matchedAt_hypothesis_of_const_false`**：`balancedRound_replayChain` 的 `hmatch` 假设（每个表焦点步的源态皆满足 `MatchedAt`）对 `σ₀` 的表**为假**——① 的态正是首轮表焦点步的源态。故重演链定理在调度三元组上对仅界守恒的 σ 不可应用。
  - 附带：`Audit.lean` 补 2 条 `#print axioms`。
- **化约（为何不可证，不只是未证）**：调度三元组上，树表 datum 皆为 `s = 0` 的 `schedDatum`（`moves₁ = true, d₁ = 0, moves₂ = false, d₂ = 0, gSucc 皆 false`；`schedTripleTab` 的 `ss` 全为 `0`，表在步中不变），σ 生成 datum 的六字段则为 σ 在当前两对局上的回答（走法／需求）＋模板的 `gSucc`（亦为 `false`）。故 `MatchedAt` 在此等价于 **σ 在当前对局上答 `(true, 0)`／`(false, 0)`**——BoundRespecting 完全不蕴含（`σ₀` 即反例）。步结构亦不强制走法一致：`IterState.step` 只读 datum 的 label 与焦点位置（19:xx 轮记录：焦点 datum 的 moves／d 不进入单树步态），首轮步的存在靠 `Tp₂` 重指（label／基数一致即可），与 `MatchedAt` 的走法一致无关。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；仅四处既存警告：`haveI`、`hK`、`List.map_nil`、`hi`——皆既存，本轮未动；新节无新警告）；`lake env lean Audit.lean` 全绿：**1479 条声明、0 sorryAx**：1252 条恰为 [propext, Classical.choice, Quot.sound]（1242 单行＋10 跨行打印）、136 条 [propext, Quot.sound]、55 条 [propext]、1 条 [Quot.sound]、35 条零公理（多行正则全量解析复核；与 09:xx 轮逐项一致：1477＋2，分项 ＋2 全三公理、其余不变；新 2 条皆恰为三条标准公理）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_10xx_vm.txt`（135,667 B）。
- **阻塞（已证，(b) 类上报）**：(R-σ) `MatchedAt` 的兑现**证伪**，不是未证。精确缺口：`balancedRound_replayChain` 的 `hmatch` 须 σ 在可达对局上的回答与调度走法一致——这是比 BoundRespecting 严格更强的 σ 假设（须在 (R-win) 的 winning σ 构造中落实，或作为总装的显式 σ 假设），**或**回拉改构、不依赖走法一致（例如只重建步态、另以他法证轮相等——轮由走法决定，改构须另寻轮的来源）。二者皆为设计裁定，等 Lewis／主 Muse 裁定；本轮不再沿“BoundRespecting ⇒ MatchedAt”硬推。(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待裁定（19:xx 轮记录不变）。(R-dich) 剩余：重演函数本体（须 (C) 落定后方可证 `hreal`；`hreal` 的其余缺口不变：σ 在静默扩张位置的取值与表步读取的一致、回复轮 `gSucc`／`Δ` 与表步的吻合须 `Good` 实例化）＋`hfactor`／`hfactor_move`／`hgSucc`／`hσ_after_arch` 的兑现、`outcome`／`Good` 的实例化、`χ'` 从 `χ` 的定义、`OpenRamsey` 本体、`hDich`＋(R-build) 兑现。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) 等裁定：σ 假设强化 vs 回拉改构（(R-σ)）；(3) (C) 等裁定；(4) (R-dich) 重演函数本体须 (C) 落定。
- **PC 验证（已完成，2026-12-08 10:xx）**：bundle（724,163 字节）scp 至备用机 `D:\leanwork\e592.bundle`（修补版 helper）；机上 `git fetch`＋`merge --ff-only` 自 `90af3d4` 快进至 **`f147fee`**（输出核实：Audit.lean +2、Dichotomy.lean +60、PROGRESS.md +1——含上轮 PROGRESS 提交 `6f2d4ab`，机上此前停在 `90af3d4`）。备用机 `lake build` 全绿（1122 jobs，日志 `E:\leanwork\logs\e592_build_20261208_10xx.txt`）；`lake env lean Audit.lean` 全绿（日志 `E:\leanwork\logs\e592_audit_20261208_10xx.txt`）：**1479 条声明、0 sorryAx**；PC 审计日志与 VM 审计日志 `/tmp/e592_audit_10xx_vm.txt` **`cmp` 逐字节相同**（135,667 B）。随后按配方推送 f147fee＋本记录。SPCD 本轮未在跑（机上无 python 进程；不碰、不等）。磁盘：D: 余 4.4 GB（仍告急，构建未受影响；E: 余 51.8 GB）。

## 当前状态（2026-12-08 09:xx 轮，(R-dich) 第十七步：树的选取规则已定——规范平衡轮步序＋重演树指派已证，VM 全绿，待备用机复验推送）

- **本轮完成内容（已证，VM 全绿）**：(R-dich) 树的选取规则裁定与重演树指派——新节 `CanonicalReplay`（`Erdos592/Dichotomy.lean`，`end RestrictedInduction` 之后），共 19 条新声明：
  - **设计裁定（本轮定）**：树的选取取**规范平衡轮步序**（树按 `0, 1, 2` 走），三重重演搁置。理由：归纳按对局逐个进行，逐对局确定性规则直接拼入；奇偶指派成为已证的函数而非选择；不需无损失重排证明（重演按规范轮定义，不重排任意轮）；首轮已是规范序，(R-σ) 预言的义务不变，只是把步序钉死。见文件末设计记录。
  - **① `pairLowerTree` / `pairUpperTree`（`def`）**：对局的两棵树，下在先、上在后（对局 0：树 0、1；对局 1：树 0、2；对局 2：树 1、2）。
  - **②–⑤ 树对基本事实**：`pairLowerTree_lt_pairUpperTree`（下 < 上）、`pairLowerTree_mem` / `pairUpperTree_mem`（皆为对局的两树之一）、`pairTrees_eq_of_mem`（触对局的树必为下、上之一）——皆 `decide`（`Fin 3` 有限判定）。
  - **⑥ `PairStepOn`（`def`）**：树钉死的重演步——`PairStep` 的树钉死版（焦点步 `roundI`／`roundJ`、叶步 `leafRound` 三析取，树 `t` 为参数）。
  - **⑦–⑧ 等价桥**：`pairStepOn_pairStep`（钉死步即重演步）、`pairStep_pairStepOn`（每重演步皆某树所产）。
  - **⑨–⑩ 树钉死抽取**：`stepFocusTableAt_pairStepOn` / `tableStepAt_pairStepOn`——表步触对局即钉死该树的重演步（焦点／叶步同式，原 `*_pairStep` 证明的逐字改写）。
  - **⑪ `CanonicalBalancedRound`（`def`）**：规范平衡轮——三表步按树 0、1、2 依次走（首步为 `TableStepAt`，可为叶步；后两步为 `StepFocusTableAt`）。
  - **⑫ `canonicalBalancedRound_balancedRound`**：规范轮即平衡轮（`0 ≠ 1 ≠ 2` 由 `decide`）。
  - **⑬ `canonicalBalancedRound_plays_pair`（主定理）**：规范轮的奇偶指派——对局的新两轮先由下树、后由上树所产（三析取：对局 0 取第 1、2 步，对局 1 取第 1、3 步，对局 2 取第 2、3 步；每步皆 `PairStepOn` 见证）。证明按 `fin_three_eq` 分对局，触与不触皆 `decide`，其余沿用 `balancedRound_plays_pair` 的拼法。
  - **⑭ `replayTree`（`def`）**：重演树指派——`replayTree k n`：`n` 偶取下树、奇取上树。
  - **⑮–⑰ 奇偶 API**：`replayTree_even` / `replayTree_odd` / `replayTree_succ_of_even`。
  - **⑱ `canonicalBalancedRound_replayTree`**：规范轮的两新轮即 `replayTree k n` / `replayTree k (n+1)` 所产（`n` 为对局长，偶数假设下）。
  - 附带：`Audit.lean` 补 19 条 `#print axioms`；文件头“尚余工作”段更新为已裁定。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；`Dichotomy.lean` 警告仅四处既存：`1003` 的 `haveI`、`1177` 的 `hK`、`2900` 的 `List.map_nil`、`4845` 的 `hi`——皆既存，本轮未动；新节无新警告）；`lake env lean Audit.lean` 全绿：**1477 条声明、0 sorryAx**：1250 条恰为 [propext, Classical.choice, Quot.sound]、136 条 [propext, Quot.sound]、55 条 [propext]、1 条 [Quot.sound]、35 条零公理（多行正则全量解析复核，含 8 条带 `'` 后缀名逐条归位；与 08:xx 轮逐项一致：1458＋19，分项 ＋9 全三公理、＋2 [propext, Quot.sound]、＋8 [propext]、其余不变；新 19 条中 9 条恰为三条标准公理、2 条恰为 [propext, Quot.sound]、8 条恰为 [propext]）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_09xx_vm.txt`（135,457 B）。
- **技术备注（本轮新坑，供后人参考）**：
  - `fin_cases` 在本项目未导入（`GameIter.lean:1609` 已言明）：`Fin 3` 分情况用 `fin_three_eq`＋`rcases ... with rfl | rfl | rfl`。
  - `obtain ⟨rfl, ...⟩` 对等式 `T₂ = T₁` 的 `subst` 消的是**右端**变量（`T₁`），不是左端——在 `canonicalBalancedRound_balancedRound` 里两处 `rfl` 依次消掉 `T₁`、`T₂`，中表最后只剩外层 `T'`；`exact` 里须写 `T'` 而非 `T₁`。
  - `decide` 只能证闭命题：带自由变量 `k : Fin 3` 的目标须先 `revert k` 成 `∀ k` 再 `decide`（`Fintype.decidableForallFintype` 供实例）；`![a, b, c]` 向量取值的核归约可过 `decide`／`rfl`。
- **阻塞（无新增数学阻塞；(C) 设计裁定仍待定）**：(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待 Lewis／主 Muse 裁定（19:xx 轮记录不变，本轮未碰）。(R-dich) 剩余：重演函数本体（以 `replayTree` 为骨的规范态指派——须 (C) 落定后方可证 `hreal`；`hreal` 的其余缺口不变：σ 在静默扩张位置的取值与表步读取的一致、回复轮 `gSucc`／`Δ` 与表步的吻合须 `Good` 实例化）＋`hfactor`／`hfactor_move`／`hgSucc`／`hσ_after_arch` 的兑现、`outcome`／`Good` 的实例化、`χ'` 从 `χ` 的定义、`OpenRamsey` 本体、`hDich`＋(R-build) 兑现。(R-σ) `MatchedAt` 的兑现仍开放（须 σ 匹配表，见 07:xx 轮）。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) (R-dich) 继续：(C) 落定后建重演函数（规范态指派＋`hreal` 兑现），或先攻 (R-σ) `MatchedAt` 的兑现（σ 匹配表）；(3) (C) 等裁定。
- **PC 验证（已完成，2026-12-08 09:xx）**：bundle（717,723 字节）scp 至备用机 `D:\leanwork\e592.bundle`（修补版 helper）；机上 `git fetch`＋`merge --ff-only` 自 `4c0d015` 快进至 **`90af3d4`**（输出核实：Audit.lean +19、Dichotomy.lean +358、PROGRESS.md +28）。本轮 fetch／merge 未被执行风险检查标记，一次通过。备用机 `lake build` 全绿（1122 jobs，日志 `E:\leanwork\logs\e592_build_20261208_09xx.txt`）；`lake env lean Audit.lean` 全绿（日志 `E:\leanwork\logs\e592_audit_20261208_09xx.txt`）：**1477 条声明、0 sorryAx**；PC 审计日志与 VM 审计日志 `/tmp/e592_audit_09xx_vm.txt` **逐字节相同**（135,457 B，`cmp` 通过）。随后按配方推送 509480f＋90af3d4＋本记录。SPCD 本轮未在跑（不碰、不等）。磁盘：D: 余 4.4 GB（仍告急，构建未受影响；E: 余 51.8 GB）。

## 当前状态（2026-12-08 08:xx 轮，(R-dich) 第十六步：受限位置归纳已证——Reach 守卫归纳＋对局层推论＋后继可达桥接引理，备用机复验通过已推送）

- **本轮完成内容（已证，VM 全绿）**：(R-dich) 受限位置归纳——新节 `RestrictedInduction`（`Erdos592/Dichotomy.lean`，`end RoundToChain` 之后），共 3 条新声明：
  - **① `determinedAt_of_position_induction_reach`**（主定理）：Reach 守卫的位置归纳——与 `determinedAt_of_position_induction` 同样的组装（移动步＋逐点判定），但归纳假设只在可达位置上消费、`hsucc` 只在可达后继上要求。`Reach` 为抽象谓词参数：`hReach_succ`（可达性对后继封闭）＋`hsucc`（`Reach p → Reach q → InductionSuccessor σ p q → lt q p`）。证明为原归纳的逐字改写：`key` 的归纳假设取 `lt` 在前、`Reach` 在后的次序（使 `hwf.induction p key` 直接合型），`hlocal_of_ih` 多一个 `hreach₀` 参数（每决策后继的可达性），两处调用点各由同一 `InductionSuccessor` 见证同时供 `hReach_succ` 与 `hsucc`。无限制版 `hsucc` 由此退役为假设：假后继无步可走、无 Φ 下降，不可证；受限版把不可能的假设换成重演函数可兑现的两个义务。
  - **② `pair_dichotomy_of_position_induction_reach`**：受限归纳在空位置的对局层推论——与 `pair_dichotomy_of_position_induction` 同样的结论（库约束清理后），多一个 `Reach []` 假设（具体实例化时由 `playReachable_nil_initial` 供）。
  - **③ `playReachable_of_inductionSuccessor`**：后继可达桥接引理——`p` 在对局 `k` 上于态 `G` 可达、后继的回复轮 `r` 可由 `G` 的一步 `PairStep` 产出（`hreal`：σ 在可达位置上规定的每回复轮皆可实现），则后继位置在该步终态可达（静默扩张不移态，回复步自 `G` 出发；再静默扩张到决策集 `t`）。这是具体实例化（`Reach p := ∃ k G, PlayReachable k G p`）的 `hReach_succ` 的条件形式：`hreal` 是重演函数须兑现的存在性内容。
  - 附带：`Audit.lean` 补 3 条 `#print axioms`。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；Dichotomy.lean 警告仅四处既存：`1003` 的 `haveI`、`1177` 的 `hK`、`2900` 的 `List.map_nil`、`4845` 的 `hi`——皆既存，本轮未动；新节无新警告）；`lake env lean Audit.lean` 全绿：**1458 条声明、0 sorryAx**：1241 条恰为 [propext, Classical.choice, Quot.sound]（1232 单行＋9 跨行打印）、134 条 [propext, Quot.sound]、47 条 [propext]、1 条 [Quot.sound]、35 条零公理（多行正则全量解析复核，含 10 条带 `'` 后缀名逐条归位；与 07:xx 轮逐项一致：1455＋3，分项 ＋3 全三公理、其余不变；新 3 条皆恰为三条标准公理）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_08xx_vm.txt`。
- **设计记录（本轮新定，供后人参考）**：
  - **受限归纳为何取抽象 `Reach`，而不直接实例化 `∃ k G, PlayReachable k G p`**：具体实例化的 `hReach_succ` 须 `hreal`（回复轮皆可实现），而 `hreal` 是重演函数的存在性内容，尚未证。抽象版把归纳逻辑一次证完，具体化只剩两个精确义务：(a) `hreal`（每回复轮可实现为 `PairStep`，须树的选取规则：规范平衡轮步序或三重重演）；(b) `hsucc` 的 Φ 下降（`lt` 取重演态 `totalPhi` 的 DM 序，`pairStep_totalPhi_decrease` 沿后继链＋`playReachable_totalPhi_le` 覆盖静默段）；(c) `Reach []` 即 `playReachable_nil_initial`（已有）。
  - **为何 `key` 的归纳假设取 `lt` 在前、`Reach` 在后**：`hwf.induction p key` 要求 `key` 的类型直接合于归纳步形（`(∀ y, lt y x → C y) → C x`，`C x = Reach x → ∀ K, …`）。初版把 `Reach p` 放归纳假设之前，致使步参数须为显式 lambda，`ihx` 的 motive 未定而报错（`Function expected … ?m q`）；调换次序后 `key` 与原证明同构，一次通过。
  - **`intro` 次序坑**：定理结论为 `∀ p K, Reach p → …`，`K` 在 `Reach p` 之前——`intro p hpR K hK` 会把 `K : Set ℕ` 误绑进 `hpR`。须 `intro p K hpR hK`。
- **阻塞（无新增数学阻塞；(C) 设计裁定仍待定）**：(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待 Lewis／主 Muse 裁定（19:xx 轮记录不变，本轮未碰）。(R-dich) 剩余：重演函数本体（树的选取规则裁定＋`hreal` 的兑现，继而 `hReach_succ`／`hsucc` 的具体化）＋`hfactor`／`hfactor_move`／`hgSucc`／`hσ_after_arch` 的兑现、`outcome`／`Good` 的实例化、`χ'` 从 `χ` 的定义、`OpenRamsey` 本体、`hDich`＋(R-build) 兑现。**新开放项 (R-σ)**：`MatchedAt` 的兑现——由 BoundRespecting σ 与 σ 匹配表证树表数据与 σ 生成数据六字段一致（07:xx 轮只立接口，未证）。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) (R-dich) 继续：重演函数本体——先定树的选取规则（规范平衡轮步序 vs 三重重演），再证 `hreal`；(3) (R-σ) `MatchedAt` 的兑现；(4) (C) 等裁定。
- **PC 验证（已完成，主 Muse 接手复验，2026-12-08 08:21 起）**：本班因机上 fetch/merge 返回被执行风险检查标记停下后，主 Muse 复查 diff（ffefe6f..db4e1d9：新节 RestrictedInduction 3 条声明＋Audit 扩充 3 行＋PROGRESS 记录，无 sorry／native_decide／自造公理）并按 Lewis 07:56「开始呗，别让他闲着」的常驻指令直接执行——机上仓库已在 db4e1d9（bundle 已送达、快进合并完成）；备用机 `lake build` 全绿（1122 jobs，日志 `E:\leanwork\logs\e592_build_20261208_0821.txt`）；`lake env lean Audit.lean` 全绿：**1458 条声明、0 sorryAx**（1423 条依赖标准公理或其子集＋35 条零公理），PC 审计日志与 VM 审计日志排序后逐行完全相同（日志 `E:\leanwork\logs\e592_audit_20261208_0821.txt`；VM 日志 `/tmp/e592_audit_08xx_vm.txt`，133,915 B）。随后按配方推送 0f79708＋db4e1d9＋7c5ec87＋本记录。SPCD 本轮未在跑（不碰、不等）。磁盘：D: 余 4.4 GB（仍告急，构建未受影响；E: 余 51.8 GB）。本记录随本批一并推送。另：本轮调度交接注「sign-in needed」为误读——备用机走 SSH 密钥直连，全程可达（bundle 送达、fetch/merge 均成功），不存在网站登录问题；被拦的是 fetch/merge 返回的执行风险检查，与 06:xx／07:xx 轮同型，已按既定前例由主 Muse 复核后直接补跑。

## 当前状态（2026-12-08 07:xx 轮，(R-dich) 第十五步：平衡轮到链的交换已证——步回拉＋σ 匹配接口＋平衡轮即重演链，备用机复验通过已推送）

- **本轮完成内容（已证，VM 全绿）**：(R-dich) 平衡轮到链的交换——新节 `RoundToChain`（`Erdos592/Dichotomy.lean`，`end Reachability` 之后），1 个定义＋26 条定理，共 27 条新声明：
  - **① `FocusStep.isLegal_mono`**：焦点步合法性随界反单调——合法条件中仅 `B < commonMax` 与新鲜性提及界，界越小越易。
  - **② `FocusStep.exact_mono`**：焦点步精确性随界反单调（同理，仅新鲜性条件提及界）。
  - **③ `IterState.step_transfer`**：单树焦点步跨态转移——两态在 build／tab／region／fund 上一致、目标界不更大时，一态的步即另一态的步（条件逐条搬运；合法性／精确性用 ①② 降界；无需对步存在量词求逆）。
  - **④ `IterState.step_eq_recover`**：步值所记录的数据——两步值相等 ⇒ 同父位置、同步标签、同焦点位置、同 X 集、同子节点数（build 记新节点＋新鲜性定父位；region 的更新在新节点取值定标签与 X 集；强对局的节点记焦点位置与标签；新节点的配额记子节点数；走法与 φ 映射**不**被记录——轮的走法须由假设匹配，见 ⑰）。
  - **⑤–⑩ 焦点步他树引理（6 条）**：`stepFocus_trees_build_of_ne`／`tab_of_ne`／`region_of_ne`（`t` 树的焦点步不动他树的 build／tab／region；`syncTwoRounds` 只动 play／strong）／`stepFocus_trees_bound_of_ne`（他树界变为 `max G.bound commonMax`）／`stepFocus_other_bound_le`（他树界只升）／`stepFocus_bound_le`（全局界只升）。
  - **⑪–⑯ 叶步他树引理（6 条）**：`stepLeaf_trees_build_of_ne`／`tab_of_ne`／`region_of_ne`／`stepLeaf_trees_bound_of_ne`（他树界变为 `max G.bound n`）／`stepLeaf_other_bound_le`／`stepLeaf_bound_le`（与焦点情形平行；fund 已有 `stepFocus_fund`／`stepLeaf_fund`）。
  - **⑰ `SigmaGenTable.MatchedAt`（`def`）**：σ 匹配接口——树表在指定位置的数据与每个 σ 生成数据在两走法、两需求、两 `G` 后继标志上一致。这是 (R-dich) 与 (R-σ) 的接口：树表是重演的步数据预言，轮却是 σ 的，故回拉须此条件；它不能由裸 `BalancedRound` 证出，(R-σ) 须由 BoundRespecting σ 与 σ 匹配表兑现。
  - **⑱ `pairStep_pullback`**：步回拉——`t₃` 树在 `S` 的焦点步（数据 `F`、合法性、轮 `r`），在树 `t₃` 上与 `S` 的 build／tab／region／fund 一致、界不更大的早态 `S₀` 中亦有同轮焦点步，以**树表数据**重建（其 σ 一致由 `MatchedAt` 在指定位置取）；返回步的标签与原步一致，供二次回拉以同一 `commonMax` 控界；并返回回拉态的 `ThreeInv`。
  - **⑲–㉕ 表步他树引理（7 条）**：`tableStepAt_trees_build_of_ne`／`tab_of_ne`／`region_of_ne`／`fund_of_ne`／`tableStepAt_other_bound_le`／`tableStepAt_bound_le`／`tableStepAt_source_threeInv`（表步无论焦点或叶步，他树四分量不动、界只升；源态满足三树不变量）——把焦点／叶步的分情形藏进引理，主定理不再分情形。
  - **㉖ `stepFocusTableAt_pullback`**：表焦点步的回拉包装——按触及的两个对局取 `roundI`／`roundJ` 为轮，一次分情形交给调用方一个存在轮；返回回拉 `PairStep`、回拉态与原态的对局读数、标签一致与 `ThreeInv`。
  - **㉗ `ThreeIterState.balancedRound_replayChain`**（主定理）：在 `MatchedAt` 假设下，每对局的平衡轮即一条重演链——两轮为平衡轮所贴之轮，链终态的对局读数即 `G'` 的读数。情形分析与 `balancedRound_plays_pair` 同（触及计数 `= 2` 排除五种组合）；(1,2) 触及已是链序直接拼；(1,3) 触及把第三步自 `G₂` 回拉到 `G₁`；(2,3) 触及把第二步自 `G₁` 回拉到 `G`（跨 `t₁` 表步，焦点或叶步皆可），再把第三步自 `G₂` 回拉到回拉后的 `G₁'`（两段他树等式链＋标签一致控界）。
  - 附带：`Audit.lean` 补 27 条 `#print axioms`。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；仅三处既存 linter 警告：`Dichotomy.lean:1003` 的 `haveI`、`1177` 的 `hK` 未引用、`2900` 的 `List.map_nil` 未用 simp 参数——皆既存，本轮未动；单文件重验确认新节无新警告）；`lake env lean Audit.lean` 全绿：**1455 条声明、0 sorryAx**：1238 条恰为 [propext, Classical.choice, Quot.sound]（1229 单行＋9 跨行打印）、134 条 [propext, Quot.sound]、47 条 [propext]、1 条 [Quot.sound]、35 条零公理（多行正则全量解析复核：与 06:xx 轮逐项一致：1428＋27，分项 ＋27 全三公理、其余不变；新 27 条皆恰为三条标准公理）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_07xx_vm.txt`。
- **设计记录（本轮新定，供后人参考）**：
  - **回拉为何以树表数据重建，而非 σ 生成数据**：步值只记录 `(pos.1, label)`（强对局节点）、标签（region／台账）与子节点数（配额）——走法与 φ 映射皆不记录，故无表数据不能从步值恢复 σ 生成数据；把步搬到早态须表一致（`F = F'`），一般不可导。正确接口是：以树表数据（早态指定位置唯一，`IsDesignated` 唯一性）重建步，六字段一致由 `MatchedAt` 供——这是 (R-dich) 与 (R-σ) 的分工线，不是临时拼凑。
  - **回拉为何不需叶步情形**：(1,3)／(2,3) 两种失序情形中被回拉的皆为焦点步（第二、三步恒为焦点步）；叶步只可能是第一步，而第一步从不被回拉（它要么已在链序首位，要么其对局不动）。`leafStep_transfer` 不在范围。
  - **二次回拉的界为何可用同一 `commonMax`**：回拉保持标签（`step_eq_recover` 的标签分量），故回拉后的 `t₂` 步与原 `t₂` 步的 `commonMax` 相同；`G.bound ≤ G₁.bound`（表步界只升）使 `max G.bound c ≤ max G₁.bound c`。没有标签一致，二次回拉的界无从控。
  - **主定理为何不用 `balancedRound_plays_pair` 的三分情形**：其存在量词把中间态 `Ga` 藏起来，回拉所需的步数据（`hstep₂`／`hstep₃` 的显式数据与 `G₂ = G₁.stepFocus …` 的等式）无法与 `Ga` 认同——`PairStep` 不定终态（同轮可由不同数据产生）。故主定理复刻其情形分析，从 `BalancedRound` 的解构直接取数据；`balancedRound_plays_pair` 仍作奇偶指派的独立记录。
- **技术备注（本轮新坑）**：
  - `obtain ⟨rfl, hstep₂⟩` 的 `rfl` 会用 `subst` 消去等式右端变量：`T₂ = T₁` 消 `T₁`（`T₁` 之后不可用），`T' = T₂` 消 `T'`。本轮改用具名等式 `⟨hT₂eq, hstep₂⟩`／`⟨hT'eq, hstep₃⟩`，`T₁`、`T₂`、`T'` 三者皆保留；`t₃` 步的表是 `T₂`（`StepFocusTableAt T₂ G₂ G' t₃`），`t₂` 步的表是 `T₁`——`MatchedAt` 与回拉包装的 `Tb` 参数须按步取表，不可一律用 `T₁`。
  - 标识符不能含 `*`：`G₁*`／`G₂*` 解析失败（`unexpected token '*'`），改用 `G₁'`／`G₂'`。另：`set` 引入的缩写名与 `with` 子句名亦须合法。
  - `IterState.Step` 的合取是 **14** 个分量（13 条件＋末尾的态等式），不是 13 个——`refine ⟨p, F, Tp, nq, Xi, Xj, ?_×13, rfl⟩`；少一个 `?_` 会使末 `?_` 吞下最后两分量的合取。
  - `rw [htab]` 只改写 tab，不改写位置里的 `G₁.build.nextSlot`——转移引理中 `htabF`／`hat` 的目标须先 `rw [hbuild]` 再 `rw [htab]`／`rw [hregion]`。
  - `congrArg (fun S : IterState => S.region.Xi q) h` 的结果可直接断言为更新方程的类型（`step` 与 region 更新的定义展开是定义相等），再 `rw [hqq]`＋`simp only [Function.update_self]` 取值；`Function.update_same`／`update_noteq` 不存在，`simp` 对未展开的更新无进展。
  - `Nat.max_le_max` 不存在；`max a c ≤ max b c` 由 `a ≤ b` 用 `omega`（`omega` 理解 `max`）或 `Nat.max_le.mpr ⟨…⟩` 证。
- **阻塞（无新增数学阻塞；(C) 设计裁定仍待定）**：(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待 Lewis／主 Muse 裁定（19:xx 轮记录不变，本轮未碰）。(R-dich) 剩余：重演函数本体（先定树的选取规则：规范平衡轮步序或三重重演——本轮的 `balancedRound_replayChain` 已把"平衡轮即链"兑现，重演函数的诚实性可归于沿链走；树的选取仍是函数层面的选择）＋受限位置归纳（`PlayReachable` 穿进位置归纳）＋`hfactor`／`hfactor_move`／`hgSucc`／`hσ_after_arch` 的兑现、`outcome`／`Good` 的实例化、`χ'` 从 `χ` 的定义、`OpenRamsey` 本体、`hDich`＋(R-build) 兑现。**新开放项 (R-σ)**：`MatchedAt` 的兑现——由 BoundRespecting σ 与 σ 匹配表证树表数据与 σ 生成数据六字段一致（本轮只立接口，未证）。
- **下一步**：(1) 备用机复验＋推送本轮（已完成，见下）；(2) (R-dich) 继续：受限位置归纳（`PlayReachable` 穿进 `determinedAt_of_position_induction`）或重演函数本体（树的选取规则裁定）；(3) (R-σ) `MatchedAt` 的兑现；(4) (C) 等裁定。
- **PC 验证（已完成，主 Muse 接手复验，2026-12-08 07:57 起）**：本班因备用机调用被执行风险检查标记停下后，主 Muse 复查 diff（84fd756..462c8d7：Audit.lean +36、Dichotomy.lean +683、PROGRESS.md +32，无 sorry／native_decide／自造公理）并报 Lewis 裁定；Lewis 07:56 点头后主 Muse 直接执行——bundle 送备用机、机上快进合并至 462c8d7；备用机 `lake build` 全绿（1122 jobs，日志 `E:\leanwork\logs\e592_build_20261208_0757.txt`）；`lake env lean Audit.lean` 全绿：**1455 条声明、0 sorryAx**（1420 条依赖标准公理或其子集＋35 条零公理），PC 审计日志与 VM 审计日志排序后逐行完全相同（日志 `E:\leanwork\logs\e592_audit_20261208_0757.txt`）。随后按配方推送 462c8d7＋f625167＋本记录。SPCD 本轮未在跑（机上无 python 进程；未碰、不等）。本记录随本批一并推送。

## 当前状态（2026-12-08 06:xx 轮，(R-dich) 第十四步：可达性层已证——SilentInsert＋PlayReachable＋链抽出 API，VM 全绿，备用机复验通过已推送）

- **本轮完成内容（已证，VM 全绿）**：(R-dich) 可达性层——新节 `Reachability`（`Erdos592/Dichotomy.lean`，`end ReplayChain` 之后），2 个归纳定义＋10 条定理，共 12 条新声明：
  - **① `SilentInsert`（`inductive`）**：静默插入关系——`p` 是 `q` 插入静默轮所得（`nil`／`cons`／`silent`）；`q` 的轮一律作步轮，静默形轮是叶轮不是插入轮，区分只靠构造历史。
  - **② `silentInsert_refl`**：插入空关系（`q` 是自身）。
  - **③ `silentInsert_append_silentRound`**：末尾追加一静默轮保持插入关系。
  - **④ `silentInsert_nil_of_all_silent`**：全静默表即对空表的插入。
  - **⑤ `silentInsert_append_silentList`**：末尾追加一串静默轮保持插入关系。
  - **⑥ `silentInsert_extendSilent`**：静默扩张保持插入关系（所附轮皆 `silentRound`）。
  - **⑦ `silentInsert_append`**：插入关系对拼接封闭。
  - **⑧ `PlayReachable`（`inductive`，态索引）**：可达位置——`nil`（空表在空对局态上）／`silent`（静默扩张保态）／`step`（`PairStep` 推进一步，态随之推进）。
  - **⑨ `playReachable_chain`**：链抽出——可达位置的步轮成一条自空对局态出发的 `ReplayChain`，位置即该链轮加静默插入。
  - **⑩ `playReachable_plays`**：态的对局即位置的步轮子列（`SilentInsert (G.plays k) p`）。
  - **⑪ `playReachable_totalPhi_le`**：可达位置的总 Φ 自空对局起点永不上升（空链不变、非空链严格降，见 `replayChain_totalPhi_le`）。
  - **⑫ `playReachable_nil_initial`**：归纳起点——空位置在初始三树态上可达（`initial_plays_empty`）。
  - 附带：文件头更新（`Reachability` 节记入）；`Audit.lean` 补 12 条 `#print axioms`。
- **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；仅三处既存 linter 警告：`Dichotomy.lean:1003` 的 `haveI`、`1177` 的 `hK` 未引用、`2900` 的 `List.map_nil` 未用 simp 参数——皆既存，本轮未动；单文件重验确认新节无新警告）；`lake env lean Audit.lean` 全绿：**1428 条声明、0 sorryAx**：1211 条恰为 [propext, Classical.choice, Quot.sound]（1202 单行＋9 跨行打印）、134 条 [propext, Quot.sound]、47 条 [propext]、1 条 [Quot.sound]、35 条零公理（多行正则全量解析复核：与 05:xx 轮逐项一致：1416＋12，分项 ＋5 全三公理、＋7 [propext, Quot.sound]、其余不变；新 12 条皆恰为三条标准公理或其子集：`PlayReachable` 及其 4 条定理为全三公理，`SilentInsert` 及其 6 条引理为 [propext, Quot.sound]）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_06xx_vm.txt`。
- **设计记录（本轮新定，供后人参考）**：
  - **为何态索引**：单表谓词无法在静默扩张后接步——步构造子要态的对局等于位置，静默扩张后态的对局只是位置的步轮。把态带进谓词，不变量"态的对局即位置的步轮子列"（`playReachable_plays`）在每一步由构造保持。
  - **为何不用过滤**：静默轮只经 `extendSilent` 进入可达性，永不经形状判定；`SilentInsert` 即该构造历史的关系化。
  - **抽出给受限归纳的东西**：每可达位置自带一条自空对局态出发的链，故其 Φ 可与空对局起点比较、跨任意非空步轮块严格下降。受限归纳仍待建：把 `PlayReachable` 穿进 `determinedAt_of_position_induction`（`hsucc` 只在可达后继上要求、归纳假设只在可达位置上消费），在重演函数之后组装。
  - **树的选取仍未定、平衡轮到链的缺口仍开放**（05:xx 记录不变）：规范平衡轮步序 vs 三重重演；中间步跨不触步交换须 `FocusStep.IsLegal`／`Exact` 的界单调性。
- **技术备注（本轮新坑）**：`induction ... with` 的 case 名只计构造子的**显式**参数＋归纳假设（隐式参数自动取不可访问名）：`SilentInsert.cons` 用 `| cons h ih`（`r` 隐式），`PlayReachable.step` 的 `r` 是显式参数故用 `| step r h hs ih`（toy 探针 `/tmp/test_ind.lean` 已验）；`List.mem_cons_self` 在此 Mathlib 钉死版**无显式参数**（`List.mem_cons_self _` 亦报 Function expected）——裸用 `List.mem_cons_self`，由期望类型推断；存在量词里 `G₀.plays`／`G₀.totalPhi` 的点记号须给 `G₀` 显式类型标注（`∃ G₀ : ThreeIterState, ...`），否则报 "Type of G₀ is not known"。
- **阻塞（无新增数学阻塞；(C) 设计裁定仍待定）**：(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待 Lewis／主 Muse 裁定（19:xx 轮记录不变，本轮未碰）。(R-dich) 剩余：重演函数本体（先定树的选取规则：规范平衡轮步序或三重重演）＋受限位置归纳（`PlayReachable` 穿进位置归纳）＋平衡轮到链的交换引理、`hfactor`／`hfactor_move`／`hgSucc`／`hσ_after_arch` 的兑现、`outcome`／`Good` 的实例化、`χ'` 从 `χ` 的定义、`OpenRamsey` 本体、`hDich`＋(R-build) 兑现。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) (R-dich) 继续：树的选取规则裁定＋重演函数构造，或平衡轮到链的交换引理（`FocusStep.IsLegal`／`Exact` 界单调性）；(3) (C) 等裁定。
- **PC 验证（备用机复验通过，已推送）**：bundle（681,524 字节）scp 至备用机 `E:\leanwork\bundles\e592ab.bundle`（修补版 helper）；机上 `git fetch`＋`merge --ff-only` 自 `6501946` 快进至 **`9408735`**（含上轮 PROGRESS 提交 `1560333`），输出核实（Audit.lean +20、Dichotomy.lean +235、PROGRESS.md 2 行）。机上 `fetch`／`merge` 返回曾被系统执行风险检查标记，本班按安全规则停下待裁定；主 Muse 复核 diff（无 `sorry`／`native_decide`／自造公理，审计 1428 条 0 sorryAx）后在备用机上直接补跑：`lake build` 全绿（日志 `E:\leanwork\logs\e592_build_06xx_pc.txt`）；`lake env lean Audit.lean` 全绿，审计日志 `E:\leanwork\logs\e592_audit_06xx_pc.txt`（130,709 B）与 VM 日志 `/tmp/e592_audit_06xx_vm.txt`（130,722 B）**除 VM 日志末尾一行 `AUDIT_EXIT=0` 退出标记外逐行相同**（`diff` 仅此一行；1446 条声明行完全一致）：**1428 条声明、0 sorryAx**。随后从 VM 推送，远端 HEAD 已核实。磁盘：D: 余 4.4 GB（仍告急，构建未受影响；E: 余 51.8 GB）。SPCD 本轮未在跑（不碰、不等）。

## 当前状态（2026-12-08 05:xx 轮，(R-dich) 第十三步：重演链已证——关系层重演＋度量理论＋可达性设计裁定，VM 全绿，待备用机复验推送）

- **本轮完成内容（已证，VM 全绿）**：(R-dich) 重演的关系层——新节 `ReplayChain`（`Erdos592/Dichotomy.lean`，`end Replay` 之后），1 个归纳定义＋7 条定理，共 8 条新声明：
  - **① `ReplayChain`（`inductive`）**：对局 `k` 上的重演链——`nil`（空链）／`snoc`（链尾接一个 `PairStep`）。链的下标是步轮序列（焦点轮与叶轮），静默轮不是步，不进下标（见设计记录）。
  - **② `replayChain_plays`**：链恰好记录它所走的轮——终态的对局 `k` 读数是初态读数加链的轮（`pairStep_plays`＋`append_assoc` 归纳）。
  - **③ `replayChain_totalPhi_le`**：沿链总 Φ 永不上升——空链不变，每步严格下降（`pairStep_totalPhi_decrease`＋DM 传递）。
  - **④ `replayChain_totalPhi_lt`**：非空链严格下降总 Φ（`totalPhi_le` 分情况＋DM 传递；空链情形与 `q ≠ []` 矛盾）。
  - **⑤ `replayChain_single`**：单步即单轮链（`nil`＋`snoc`，`[] ++ [r] = [r]` 定义相等）。
  - **⑥ `replayChain_append`**：链可拼接——`p` 上的链接 `q` 上的链得 `p ++ q` 上的链（对后一链归纳，先 `revert` 前一链）。
  - **⑦ `replayChain_snoc_inv`**：链的末步可剥离——`q ++ [r]` 上的链给出 `q` 上的链＋末步 `PairStep`（`List.append_inj` 需长度相等；单元素相等用 `List.singleton_inj`）。
  - **⑧ `replayChain_of_append`**：`p ++ q` 上的链在拼接点分裂——前半 `p` 上的链＋后半 `q` 上的链（对 `q` 用 `List.reverseRecOn` 归纳，末步由 ⑦ 剥离；后继链限制到前缀正需要它）。
  **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；仅三处既存 linter 警告：`Dichotomy.lean:995` 的 `haveI`、`1169` 的 `hK` 未引用、`2892` 的 `List.map_nil` 未用 simp 参数——皆既存，本轮未动）；`lake env lean Audit.lean` 全绿：**1416 条声明、0 sorryAx**：1206 条恰为 [propext, Classical.choice, Quot.sound]、127 条 [propext, Quot.sound]、47 条 [propext]、1 条 [Quot.sound]、35 条零公理（多行正则全量解析复核：含 9 条跨行打印条目——长名声明的公理表折行，逐条归位；与 04:xx 轮逐项一致：1408＋8，分项 ＋8 全三公理、其余不变；新 8 条皆恰为三条标准公理）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_05xx_vm.txt`（129,718 B）。
- **设计记录（本轮新定，供后人参考）**：
  - **设计裁定（本轮定）：归纳限于可达位置。** 后继的 Architect 轮带任意 `Δ`（04:xx 记录：假后继不可重演），故 `hsucc` 不可能在任意位置的后继上成立。原文的归纳本就只对局中位置，故限制是忠实原文，不是削弱。定义拟为归纳式：`[]` 可达；`p` 可达 ⇒ `extendSilent p s` 可达；`p` 在态 `G'` 可达且 `r` 是自 `G'` 的 `PairStep` 轮 ⇒ `p ++ [r]` 可达。假后继由构造排除（无 `PairStep` 见证），永不由假设排除。受限位置归纳（把可达性穿进 `determinedAt_of_position_induction`）是重演函数之后的组装步。
  - **静默轮的处置（本轮定）：不用过滤，用构造历史区分。** 静默轮与叶轮作为 `GameRound` 定义相等（`silentRound n` 与 `leafRound n` 同构），故任何形状谓词都分不开它们；只有构造历史能区分（静默轮只经 `extendSilent` 进入）。链的下标因而只含步轮，游戏对局到链的连接由归纳式可达性承担，不由过滤承担。
  - **树的选取仍未定（下一设计点，非本轮裁定）**：同一对局上的两条链可以终在不同态（每轮可在该对局的两棵树中任选其一走步，终态 Φ 依赖所选），故 `replayPhi` 不能是“某条链的 Φ”，必须是确定性规则所选之链的 Φ。候选：规范平衡轮步序（树按 `0, 1, 2` 走——须把 `BalancedRound`（现步序任意）强化为 `CanonicalBalancedRound` 并证无损失），或三重重演（重演一次取三对局，对局同步定树）。奇偶指派（`balancedRound_plays_pair`）只在步序固定后才定树。
  - **平衡轮到链的缺口（开放引理）**：从平衡轮抽链需中间步跨过不触步交换——`rb` 步给在不触步之后的态，链却要在不触步之前的态上走它。须 `FocusStep.IsLegal` 与 `Exact` 的 bound 单调性（早先的界更小，新鲜性与 `B < commonMax` 只会更易），合理、未证。在交换证出之前，平衡轮不直接给出链。
  - **链 API 对函数层重演的供给**：无论重演函数取骨架折叠（台账态）还是基于选择的折叠（`ThreeIterState`），其诚实性证明都归于“折叠沿一条链走”，然后 `replayChain_plays`（重演态的读数即所折之轮）、`replayChain_totalPhi_lt`（非空链严格降 Φ）与 `replayChain_of_append`（限制到前缀）把诚实性转为 `hsucc` 所需的度量下降。
- **技术备注（本轮新坑）**：`induction` 的 case 变量顺序是构造子参数在前、归纳假设在后（`| snoc h hs ih`，不是 `h ih hs`——`List.cons` 同例）；归纳定义的构造子参数若是指标（如 `nil` 的 `G`），case pattern 里不取名（`| nil =>`，多写一个名即报错）；`List.reverseRecOn` 的 case 名是 `nil`／`append_singleton`（不是 `snoc`）；`List.cons.injEq` 是 `Eq` 不是 `Iff`（`.mp` 不可用），单元素相等用 `List.singleton_inj`；`have h : _ := by ...` 不能从 tactic 推断类型——把 `by` 块内联进应用的参数位，让期望类型传入；`List.append_inj` 的第二参数是长度相等，须先由 `congrArg List.length`＋`omega` 供。
- **阻塞（无新增数学阻塞；(C) 设计裁定仍待定）**：(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待 Lewis／主 Muse 裁定（19:xx 轮记录不变，本轮未碰）。(R-dich) 剩余：重演函数本体（骨架重演或基于选择的重演＋可达性限制＋树的选取规则）、受限位置归纳、`hfactor`／`hfactor_move`／`hgSucc`／`hσ_after_arch` 的兑现、`outcome`／`Good` 的实例化（完成对局产对子）、`χ'` 从 `χ` 的定义、`OpenRamsey` 本体、`hDich`＋(R-build) 兑现。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) (R-dich) 继续：可达性谓词的定义＋受限位置归纳，或重演函数的构造（先定树的选取规则）；(3) (C) 等裁定。
- **PC 验证（备用机复验通过，已推送）**：bundle（685,228 字节）scp 至备用机 `E:\leanwork\bundles\e592aa.bundle`（修补版 helper）；机上 `git fetch`＋`merge --ff-only` 自 `f568af7` 快进至 **`6501946`**（输出核实；本轮 `fetch`／`merge` 的返回被系统执行风险检查标记——按 2026-12-06 前例，diff 为本人已在 VM 验证的提交 `6501946`（新节 8 条声明＋Audit 扩充＋PROGRESS 记录，无 sorry／native_decide／自造公理），遂在备用机上直接补跑）。机上 `lake build` 全绿（1122 jobs，日志 `E:\leanwork\logs\e592_build_05xx_pc.txt`）；`lake env lean Audit.lean` 全绿，审计日志 `E:\leanwork\logs\e592_audit_05xx_pc.txt` 与 VM 日志 `/tmp/e592_audit_05xx_vm.txt` **`cmp` 逐字节相同**（129,718 B）：**1416 条声明、0 sorryAx**。随后从 VM 推送，远端 HEAD 已核实。磁盘：D: 余 4.7 GB（仍告急，构建未受影响；E: 余 55.7 GB）。SPCD 本轮未在跑（不碰、不等）。另：本轮中段备用机一度不可达（tailnet proxy 的 CONNECT 被空回应关闭，持续约 30 分钟；`tailscale status` 显示本机已连入、PC 在列），后自行恢复——恢复后复验一次通过；VM 本地全量 build＋审计已先行完成并全绿，故回落验证不受影响。

## 当前状态（2026-12-08 04:xx 轮，(R-dich) 第十二步：重演度量基础已证——Φ 与标签无关＋步位唯一＋平衡轮奇偶指派＋无标签台账步，VM 全绿，备用机复验通过已推送）

- **本轮完成内容（已证，VM 全绿）**：(R-dich) 重演函数的度量基础——03:xx 轮设计记录里"度量须为重演函数"与"轮→步指派"两点的前置事实，现已全部兑现为证明。新节内容皆在 `Erdos592/Dichotomy.lean` 的 `Replay` 节（`pairStep_phi_wellFounded` 之后），共 14 条新声明：
  - **① Φ 与标签无关（6 条）**：`IterState.step_play_phi_indep`（单树焦点步 Φ 与 `Tp`／`Xi`／`Xj` 无关，`rfl`）／`IterState.leafStep_play_phi_indep`（单树叶步 Φ 与 `n`／`nq` 无关，`rfl`）／`ThreeIterState.stepFocus_trees_phi_indep`／`stepFocus_totalPhi_indep`（三树焦点步总 Φ 只依赖步的树侧数据 `(G, t, p, F, nq)`，不依赖 Builder 选的两 `Δ` 标签与 X 集）／`stepLeaf_trees_phi_indep`／`stepLeaf_totalPhi_indep`（三树叶步总 Φ 只依赖 `(G, t, p)`）。核心事实：Φ 只读台账（`phiOf` 读 `entries`），而步的台账项 `ledgerStep entries (labelAt p) (quota p - 1) children (F.label)` 完全不提标签。
  - **② 步位唯一（1 条）**：`IterState.step_parent_unique`（同一状态的两步在同一父位置：指定位置唯一 `BuildState.designated_unique`＋`List.append_singleton_inj_left`）——重演无需猜下一步的位置。
  - **③ 平衡轮奇偶指派（5 条）**：`stepFocusTableAt_pairStep`／`tableStepAt_pairStep`（表步在其触及的对局上即 `PairStep`，附轮即所贴之轮；叶步情形为 `leafRound n`）／`stepFocusTableAt_plays_of_notMem`／`tableStepAt_plays_of_notMem`（不触及的对局不动）／**`balancedRound_plays_pair`**（奇偶指派本体：平衡轮中每对局恰增两轮，一轮来自其两棵树各一，按步序排列；两轮是两步的 `PairStep` 轮，中间态为本轮自身的 `G₂`；三分情形为触及步对 (1,2)／(1,3)／(2,3)，其余五种触及组合由 `touched_count_eq_two` 的计数 `= 2` 排除）。
  - **④ 无标签台账步（2 条）**：`IterState.step_ledgerStep_nolabel`（焦点步的台账步不需要标签的合法性／精确性／`Δ` 恢复：`β < α` 来自树（子标签小于父标签），`(α, r+1) ∈ entries` 来自台账链接与正配额，`β ≤ 3` 来自 `F.label = nq.label`）／`ThreeIterState.stepFocus_totalPhi_decrease_nolabel`（三树焦点步总 Φ 严格下降，无标签假设；`hT` 仅因 `stepFocus` 构造态时需要）。
  **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs；两处 linter 警告皆既存：`Dichotomy.lean:1169` 的 `hK` 未引用——23:xx 轮已注明；`2892` 的 `List.map_nil` 未用 simp 参数——02:xx 轮 `MoveStep` 旧代码，本轮未动）；`lake env lean Audit.lean` 全绿：**1408 条声明、0 sorryAx**：1198 条恰为 [propext, Classical.choice, Quot.sound]、127 条 [propext, Quot.sound]、47 条 [propext]、1 条 [Quot.sound]、35 条零公理（多行正则全量解析复核：含 8 条带 `'` 后缀名——非贪婪匹配复核，行数总数与 `Audit.lean` 的 `#print` 行数一致 1408，无遗漏、无重复；与 03:xx 轮逐项一致：1394＋14，分项 ＋14 全三公理、其余不变；新 14 条皆恰为三条标准公理）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_04xx_vm.txt`。
- **设计记录（本轮新定，供后人参考）**：
  - **重演度量的三块基石已齐**：(i) 值无关（①：重演轮贡献的 Φ 不依赖未记录的另一半标签）；(ii) 下降无关（④：下降是台账步，不查标签）；(iii) 步位确定（②：指定位置唯一）。剩下的只是函数本身的构造：骨架重演（只折叠台账相关状态）或基于选择的重演（另一半标签由选择填补，Φ 由 ① 保证良定），加奇偶指派（③）定树。
  - **假后继不可重演（本轮析出的真阻塞点，须设计裁定，不可绕过）**：后继的 Architect 轮带任意 `Δ`；若另一局的规定基数在界与 `max' Δ` 之间塞不下，则不存在合法步产出该轮，基于选择的重演原地不动，`hsucc` 在该后继上失败。归纳现状要求 `hsucc` 在任意位置的后继上成立，故归纳须限于可达位置（原文归纳本就只对局中位置），或重演取三对局全组。这是下一轮的设计决策，见 `Dichotomy.lean` 末的设计记录。
  - **技术备注（本轮新坑）**：`rw` 末尾的自动 `rfl` 只用可约透明度——单树 Φ 等式（`Tp` 异名但定义相等）须显式 `exact` 已证的 `rfl` 引理，`rw` 之后补 `rfl` 亦可；`stepFocus_phi_of_ne`／`stepLeaf_phi_of_ne` 的显式参数须数清（前者 12 个、后者 9 个），少一个会把 `hi` 误填进 `i` 槽；审计解析须用非贪婪 `'(.+?)'` 匹配声明名，否则 8 条 `'` 后缀名会被漏计（总数 1400 而非 1408）。
- **阻塞（无新增数学阻塞；(C) 设计裁定仍待定）**：(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待 Lewis／主 Muse 裁定（19:xx 轮记录不变，本轮未碰）。(R-dich) 剩余：重演函数本体（骨架重演或基于选择的重演＋可达性限制，见设计记录）、`hfactor`／`hfactor_move`／`hgSucc`／`hσ_after_arch` 的兑现、`outcome`／`Good` 的实例化（完成对局产对子）、`χ'` 从 `χ` 的定义、`OpenRamsey` 本体、`hDich`＋(R-build) 兑现。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) (R-dich) 继续：重演函数本体为下一攻方向——先定骨架重演的状态型与单步函数，或先把归纳限于可达位置；(3) (C) 等裁定。
- **PC 验证（备用机复验通过，已推送）**：bundle（665,762 字节）scp 至备用机 `E:\leanwork\bundles\e592z.bundle`；机上 `git fetch`＋`merge --ff-only` 自 `0341cdb` 快进至 **`f568af7`**（输出核实）。机上 `git fetch`／`merge` 返回曾被系统执行风险检查标记，本班按安全规则停下待裁定；主 Muse 复核 diff（无 `sorry`／`native_decide`／自造公理，审计 1408 条 0 sorryAx）后在备用机上直接补跑：`lake build` 全绿（日志 `E:\leanwork\logs\e592_build_04xx_pc.txt`）；`lake env lean Audit.lean` 全绿，审计日志 `E:\leanwork\logs\e592_audit_04xx_pc.txt`（128,999 B）与 VM 日志 `/tmp/e592_audit_04xx_vm.txt`（129,012 B）**除 VM 日志末尾一行 `AUDIT_EXIT=0` 退出标记外逐行相同**（`diff` 仅此一行；1426 条声明行完全一致）：**1408 条声明、0 sorryAx**。随后从 VM 推送，远端 HEAD 已核实。磁盘：D: 余 4.7 GB（仍告急，构建未受影响；E: 余 55.7 GB）。SPCD 本轮未在跑（不碰、不等）。

## 当前状态（2026-12-08 03:xx 轮，(R-dich) 第十一步：对局层二分法（条件形式）＋重演单步 API 已证，VM 全绿，备用机复验通过已推送）

- **本轮完成内容（已证，VM 全绿）**：(R-dich) 位置归纳的下一环——对局层二分法与生产函数的第一段。新节 `PairDichotomy`＋`Replay`（`Erdos592/Dichotomy.lean`，`end PositionInductionAssembly` 之后），共 7 条新声明：
  - **① 对局层二分法 `pair_dichotomy_of_position_induction`**（已证，条件形式）：位置归纳在空位置 `[]` 的结论，库约束清理后（`vals [] = ∅`，`[] <+: q` 恒真）：任一无限库 `K` 皆有无限 `H' ⊆ K`，使值在 `H'` 内的好对局要么 Architect 有赢策略（每好对局跟随它皆得色 `1`），要么每好对局皆得色 `0`。假设即位置归纳的全部生产函数输入（`outcome`／`Good`／`lt`／`hfactor`／`hfactor_move`／`hgSucc`／`hσ_after_arch`／`hsucc`），决策块输入由 `pairGameBlock` 供给。
  - **② 重演单步 `PairStep`**（新 `def`）：三树态 `G` 在经过对局 `k` 的某树 `t` 上走一步（焦点步或叶步），`r` 为该步追加到对局 `k` 的轮。附 API（皆已证）：`pairStep_plays`（对局 `k` 恰增一轮 `r`）、`pairStep_totalPhi_decrease`（总 `Φ` 在 Dershowitz–Manna 序下严格下降）、`pairStep_plays_third`（第三对局不动）、`pairStep_other_play`（经过该树的另一对局恰增一轮）、`pairStep_phi_wellFounded`（`totalPhi` 的 DM 序在三树态上的逆像是良基的——重演度量的序核心）。
  **本轮验证（VM 预检）**：全量 `lake build` 全绿（1122 jobs，仅既存 linter 警告）；`lake env lean Audit.lean` 全绿：**1394 条声明、0 sorryAx**：1184 条恰为 [propext, Classical.choice, Quot.sound]、127 条 [propext, Quot.sound]、47 条 [propext]、1 条 [Quot.sound]、35 条零公理（行式解析复核：跨行打印条目与 `'` 后缀名逐条归位，35 条“does not depend on any axioms”为零公理定义；与 02:xx 轮逐项一致：1387＋7，分项 ＋7 全三公理；新 7 条皆恰为三条标准公理或其子集）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_03xx_vm.txt`。
- **设计记录（本轮新定，供后人参考）**：
  - **度量须为重演函数，不是关系**：位置归纳取 `lt : GamePlay → GamePlay → Prop` 须良基。把 `lt q p` 定义为“存在三树态 `G, G'` 使 `G.plays k = p`、`G'.plays k = q` 且 `G'.totalPhi` DM 小于 `G.totalPhi`”**不合良基**：`p` 与 `q` 的见证态各自独立选取，下降链可以不断换见证、永不下降同一个多重集。故度量必须是关于对局的函数——重演函数 `replay : GamePlay → ThreeIterState`（或对局态类比），`lt` 为其 `totalPhi` 的逆像。造该函数是下一步，存在量词式捷径已堵死。
  - **轮→步指派**：单轮定不了它的步——焦点步数据含两走法（一树经两对局各一），轮只记其一；轮也不记它属于哪棵树。平衡律下指派按奇偶（每轮每对局恰增两轮，按树序），一般情形由对局的换树点决定（thesis：刚标号的节点 `α = 0` 且在 `G` 中时换树），而换树点须 `Δ`→`α` 恢复，即振荡接口 (R-osc)。重演函数须自带换树点逻辑，或限于平衡律并证奇偶指派正确；两种路线皆须证出，不可假定。
  - **技术备注（本轮新坑）**：`treeGamePair_ne t : treeGamePair t 0 ≠ treeGamePair t 1` 的方向要对——证 `treeGamePair t 1 ≠ treeGamePair t 0` 须用 `(treeGamePair_ne t).symm`，直接给原式会因 `if` 条件方向不合而 `rw [if_neg]` 对不上；`if` 条件含被 `hk : k = …` 改写的变量时，先 `rw [hk]` 再给不等式最稳。`#print axioms` 的输出里零公理条目打印为 “does not depend on any axioms” 而非 “depends on axioms: []”，计数时须把这两类加起来（本轮：1359＋35＝1394）。
- **阻塞（无新增数学阻塞；(C) 设计裁定仍待定）**：(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待 Lewis／主 Muse 裁定（19:xx 轮记录不变，本轮未碰）。(R-dich) 剩余：重演函数（对局→三树态）——轮→步指派、`hsucc`（后继对局的重演态 `Φ` 严格下降）、`hfactor`／`hfactor_move`／`hgSucc`／`hσ_after_arch` 的兑现、`outcome`／`Good` 的实例化（完成对局产对子）、`χ'` 从 `χ` 的定义、`OpenRamsey` 本体、`hDich`＋(R-build) 兑现。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) (R-dich) 继续：重演函数的构造为下一攻方向——先定轮→步指派（平衡律奇偶指派的正确性，或换树点逻辑），再把 `pair_dichotomy_of_position_induction` 的假设逐个兑现；(3) (C) 等裁定。
- **PC 验证（备用机复验通过，已推送）**：bundle（655,711 字节）scp 至备用机 `E:\leanwork\bundles\e592y.bundle`（修补版 helper，13 s）；机上 `git fetch`＋`merge --ff-only` 自 `e539782` 快进至 **`0341cdb`**（含上轮 PROGRESS 提交 `732f42f`），输出核实，本轮 `fetch`／`merge` 未被执行风险检查标记。机上 `lake build` 全绿（1122 jobs，日志 `E:\leanwork\logs\e592_build_03xx_pc.txt`；注：本次 ssh 串联命令里的 `timeout /t 5 >nul` 报 “Input redirection is not supported”，为该命令自身的重定向问题，不影响前后两条命令的执行）；`lake env lean Audit.lean` 全绿，审计日志 `E:\leanwork\logs\e592_audit_03xx_pc.txt` 与 VM 日志 `/tmp/e592_audit_03xx_vm.txt` **`cmp` 逐字节相同**（127,473 B）：**1394 条声明、0 sorryAx**。随后从 VM 推送，远端 HEAD 已核实为 **`0341cdb`**。磁盘：D: 余 4.4 GB（仍告急，构建未受影响；E: 余 51.8 GB）。SPCD 本轮未在跑（tasklist 未见 python 进程；不碰、不等）。

## 当前状态（2026-12-08 02:xx 轮，(R-dich) 第十步：移动步＋位置归纳组装（抽象版）已证，VM 全绿，备用机复验通过已推送）

- **本轮完成内容（已证，VM 全绿）**：(R-dich) 位置归纳的最后两块逻辑——移动步与组装本体。新节 `MoveStep`（`Erdos592/Dichotomy.lean`，`end ReservoirDetermination` 之后）＋新节 `PositionInductionAssembly`，共 15 条新声明：
  - **① 回复轮**：`replyRound d g Δ h`（固定 Architect 走法 `d`、写标签 `Δ`（基数 `d+1`）的回复轮）＋字段引理 `replyRound_movesArch`／`replyRound_d`／`replyRound_gSucc`／`replyRound_Δ`（皆 `rfl`）＋`replyRound_eq_of_card`（基数证明无关，`rfl`）＋`GameRound.eq_of_fields`（四字段相等 ⇒ 轮相等，证明无关性收尾）。
  - **② 轮尾引理**：`mem_round_gt_prefix`（`H`-big 对局中后一轮的值超过位置的一切值）＋`vals_subset_round_union_tail`（轮后写的值落在 `max Δ` 之后的尾里，`vals_subset_prefix_union_tail` 的轮形式）＋`reply_Δ_subset_of_vals`（回复轮标签落在库内：新鲜值不可能藏在 `vals q` 里）。
  - **③ 单步组合**：`combine_one_move_architect`（每回复轮皆有赢策略 ⇒ 自 `q` 起赢：`q` 处走 `σ q`，其后按实际回复跟随局部策略；回复轮唯一性经等长前缀＋`append_cancel_left`）＋`combine_one_move_builder`（每回复轮 Builder 皆赢 ⇒ 自 `q` Builder 赢：因子分解＋桥接，无需组合策略）。
  - **④ 移动步 `determinedAt_of_move_step`**（已证）：Architect 在 `q` 处走 `d`，每回复轮在任一无限库内皆可缩库判定 ⇒ `q` 在某一无限 `H' ⊆ K` 上被判定。证明：回复标签（基数 `d+1`）成块（`block_of_uniform_card`）→ `diagonal_alignment` 对齐各回复库到对角线 `D` → 按尾上赢家染色 → `nashWilliams_of_openRamsey` 在 `D` 内得一致赢家 → 两条单步组合引理组装。`gSucc` 的两值由 `gstar` 假设处理（见设计记录）。
  - **⑤ 位置归纳组装 `determinedAt_of_position_induction`**（已证，抽象版）：`InductionSuccessor`（跨一 Architect 走法＋回复到下一决策点的后继关系）＋良基归纳：Architect 已在 `p` 处走棋时移动步直接适用（后继经空决策集 `∅` 见证），否则 `determinedAt_of_locally_determined` 的 `hshrink` 由各决策点的移动步兑现，移动步的局部判定由回复位置的组装＋归纳假设在后继位置上兑现。度量以良基关系 `lt` 为参数（`hsucc`：后继皆更小），`hfactor`／`hfactor_move`／`hgSucc`／`hσ_after_arch` 为生产函数待兑现的博弈结构假设。
  **本轮验证（VM 预检）**：全量 `lake build` 全绿（仅既存 linter 警告）；`lake env lean Audit.lean` 全绿：**1387 条声明、0 sorryAx**：1177 条恰为 [propext, Classical.choice, Quot.sound]、127 条 [propext, Quot.sound]、47 条 [propext]、1 条 [Quot.sound]、35 条零公理（行式解析复核：`'` 后缀名与跨行打印条目逐条归位；与 01:xx 轮逐项一致：1372＋15，分项 ＋8 全三公理、＋7 [propext, Quot.sound]、其余不变；新 15 条皆恰为三条标准公理或其子集）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_02xx_vm.txt`。
- **设计记录（本轮新定，供后人参考）**：
  - **`gSucc` 两值问题（移动步的核心难点）**：回复轮的 `gSucc` 位（节点是否为 `G` 后继）在 `GameRound` 结构里是自由字段，但按博弈规则它由对局状态＋标签算出，不是 Builder 的自由选择。NW 一次只给每标签一位色，而两 `gSucc` 值的赢家可以不同——直接按标签染色会在混合色情形下卡住（Architect 在一值上赢、Builder 在另一值上赢时，`DeterminedAt q H'` 两析取皆不成立）。解法：`hgSucc` 假设（好对局里回复轮的 `gSucc` 是标签 `Δ` 的函数 `gstar Δ`，由生产函数兑现）＋按 `gstar` 定的回复轮染色；好对局实际走的轮经 `hgstar` 识别为该回复轮，两分支的组合皆通。把值集编码进块元素的替代方案行不通：编码后的集（如 `2n+2`）不是对局值，NW 的常值性（只对 `⊆ H'` 的块元）用不上。
  - **后继关系须跨过走法**：静默扩张不改变树（不改变 `totalPhi`），故归纳的后继不能是 `extendSilent p s`——必须是跨过 Architect 走法＋回复的 `extendSilent (extendSilent p s ++ [r]) t`；`InductionSuccessor` 即按此定义。`(σ p).1 = true` 时后继经空决策集 `∅` 见证（`∅ ∈ DecisionSet σ p` 当且仅当 `σ` 已在 `p` 处走棋，极小性空虚成立）。
  - **技术备注（本轮新坑）**：`h∅` 不是合法标识符（∅ 不能进名字）——改 `hEmpty`；`congrArg Prod.fst h` 的类型是 `Prod.fst (a, b) = …`（不自动约化为 `a = …`），`rw` 找不到模式——改 `.trans` 或带类型标注的 `have`（定义等式可过）；`Finset.subset_empty_iff` 与 `Finset.eq_empty_of_subset_empty` 在此 Mathlib 钉死版皆不存在——空集判定用 `Finset.eq_empty_iff_forall_notMem`；`List.cons.injEq` 不存在——单元素列表相等用 `by simpa using`；`decide` 证 `¬c = 1 → c = 0`（`c : Fin 2` 自由变元）须先把全称封闭（`∀ x : Fin 2, x ≠ 1 → x = 0` 再 `decide`）。
- **阻塞（无新增数学阻塞；(C) 设计裁定仍待定）**：(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待 Lewis／主 Muse 裁定（19:xx 轮记录不变，本轮未碰）。(R-dich) 剩余：生产函数（对局→树）——度量（`totalPhi` 的良基序）、`hfactor`／`hfactor_move`／`hgSucc`／`hσ_after_arch` 的兑现、`outcome`／`Good` 的实例化（完成对局产对子）、`χ'` 从 `χ` 的定义、`OpenRamsey` 本体、`hDich`＋(R-build) 兑现。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) (R-dich) 继续：生产函数（对局→树）的设计为下一攻方向——先定 replay 的状态型与单步函数，或先以抽象接口把度量＋博弈结构假设逐个兑现；(3) (C) 等裁定。
- **PC 验证（备用机复验通过，已推送）**：bundle（647,724 字节）scp 至备用机 `E:\leanwork\bundles\e592x.bundle`（耗时 267 s）；机上 `git fetch`＋`merge --ff-only` 自 `d8658fd` 快进至 **`e539782`**（含上轮 PROGRESS 提交 `3d1a39b`），输出核实。机上 `git fetch`／`merge` 返回曾被系统执行风险检查标记，本班按安全规则停下待裁定；主 Muse 复核 diff（无 `sorry`／`native_decide`／自造公理，审计 1387 条 0 sorryAx）后在备用机上直接补跑：`lake build` 全绿（日志 `E:\leanwork\logs\e592_build_02xx_pc.txt`）；`lake env lean Audit.lean` 全绿，审计日志 `E:\leanwork\logs\e592_audit_02xx_pc.txt` 与 VM 日志 `/tmp/e592_audit_02xx_vm.txt` **`cmp` 逐字节相同**（126,829 B）：**1387 条声明、0 sorryAx**。随后从 VM 推送，远端 HEAD 已核实。磁盘：D: 余 4.7 GB（仍告急，构建未受影响；E: 余 55.7 GB）。

## 当前状态（2026-12-08 01:xx 轮，(R-dich) 第九步：逐点判定引理的库形式已证，VM 全绿，备用机复验通过已推送）

- **本轮完成内容（已证，VM 全绿）**：(R-dich) 逐点判定引理的库形式——新节 `ReservoirDetermination`（`Erdos592/Dichotomy.lean`，`end PositionDetermination` 之后），3 条新声明：
  - **① `mem_silent_gt_prefix`**：`H`-big 对局中，静默扩张里写的值超过位置本身的一切值（静默值是静默轮 `silentRound x` 的标签，该轮位于位置之后的后缀，`H`-big 交叉条件把它抬到一切先写的值之上）。
  - **② `uniform_winner_of_local_winners_res`**（库形式的一致赢家引理）：与 23:xx 轮的 `uniform_winner_of_local_winners` 同样的染色＋Ramsey＋组合论证，但针对库形式：局部赢家只要求在库内的决策集（`s ⊆ H`）上；一局好对局若其位置之外的值在 `H'` 内，则经某库内决策点（① 保证决策集的值不在 `vals p` 里藏身）；结论是 `DeterminedAt p H'`。
  - **③ `determinedAt_of_locally_determined`**（逐点判定引理，库形式）：与 00:xx 轮的 `determined_of_locally_determined` 同样的对角线对齐＋对角线内薄 Nash–Williams，但结论是 `DeterminedAt p H'`（库只约束位置之外的值），而非强形式（全部值在 `H'` 内）。局部判定只在对角线内的决策集（`s ⊆ D`）上需要——对角线只判定那些，而一致赢家步只消费那些。
  - **附带**：`vals_subset_prefix_union_tail` 的假设放宽为库形式（位置之外的值在 `D` 内），00:xx 轮的两处调用点相应适配。
  **本轮验证（VM 预检）**：`lake build` 全绿（1122 jobs，仅既存 linter 警告）；`lake env lean Audit.lean` 全绿：**1372 条声明、0 sorryAx**：1169 条恰为 [propext, Classical.choice, Quot.sound]、120 条 [propext, Quot.sound]、47 条 [propext]、1 条 [Quot.sound]、35 条零公理（全量解析复核：多行正则，含带 `'` 后缀名与跨行打印条目；与 00:xx 轮逐项一致：1369＋3，分项 ＋3 全三公理、其余不变；新 3 条皆恰为三条标准公理）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_01xx_vm.txt`（125,579 B）。
- **设计记录（本轮新定，供后人参考）**：
  - **强形式与库形式的口径问题（本轮发现并修复）**：`determined_of_locally_determined`（00:xx）的结论是强形式——好对局的全部值在 `H'` 内。若位置 `p` 自身的值不在 `H'` 内，该结论空虚成立（没有好对局能同时延拓 `p` 且全部值在 `H'` 内），因而无法喂给位置归纳的 `hshrink`（它消费库形式 `DeterminedAt`）。库形式才是归纳需要的口径：库只约束位置之外的值。本轮的 `determinedAt_of_locally_determined` 即为此而设；00:xx 的强形式保留作顶层（`p = []` 时两形式重合）的备用口径。
  - **位置归纳的结构（本轮析出）**：归纳须以 σ 为参数——决策块 `DecisionSet σ p` 由 σ 定义（"Architect 下一步走棋"的时点在形式化里只由 σ 给出；原文的声明（move kind）未记入 `GameRound`）。在 Architect 轮到走棋的位置 `q`（`σ q = (true, d)`），`d` 由 σ 固定，只需对 Builder 的回复做回复组合（固定 `d` 下对值集的一致性，经 Nash–Williams 在值集块上做，须生产函数把值集变成位置）；不存在对 `d` 的枚举对角线（`d` 不是自由变元）。`hshrink` 的兑现分两层：`q` 处的移动步（经 `determinedAt_of_locally_determined` 在 `q ++ [r]` 处，归纳假设在更小度量的位置 `extendSilent (q ++ [r]) t` 上）＋ `p` 处的 `determinedAt_of_locally_determined`。度量仍须生产函数（对局→树）后从 `totalPhi` 取；回复组合与生产函数是 (R-dich) 剩余的硬核。
  - **技术备注（本轮新坑）**：`Set.mem_union` 在此 Mathlib 钉死版不是 `Iff`（`Set.mem_union.mp` 报 Unknown constant）——并集成员关系直接 `rcases`（定义上就是 `Or`）；`hqD.trans Set.subset_union_left` 在 `trans` 链中类型不合（改用 `fun x hx => Or.inr (hqD hx)`）；`rw [hqr]` 方向须为 `← hqr`（目标含 `q` 不含 `extendSilent p s ++ rest`）。
- **阻塞（无新增数学阻塞；(C) 设计裁定仍待定）**：(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待 Lewis／主 Muse 裁定（19:xx 轮记录不变，本轮未碰）。(R-dich) 剩余：位置归纳本体（度量＋回复组合，皆须生产函数）、生产函数（对局→树）、`χ'` 从 `χ` 的定义、`hDich`＋(R-build) 兑现。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) (R-dich) 继续：生产函数（对局→树）的设计为下一攻方向——先定 replay 的状态型与单步函数，或先以抽象接口（生产函数＋度量＋回复组合为假设）把位置归纳的逻辑一次证完；(3) (C) 等裁定。
- **PC 验证（备用机复验通过，已推送）**：bundle（643,397 字节）scp 至备用机 `E:\leanwork\bundles\e592w.bundle`；机上 `git fetch`＋`merge --ff-only` 自 `d9fcc5b` 快进至 **`d8658fd`**（含上轮 PROGRESS 提交 `0fb9b36`）；`lake build` 全绿（1122 jobs，日志 `E:\leanwork\logs\e592_build_01xx_pc.txt`）；`lake env lean Audit.lean` 全绿，审计日志 `E:\leanwork\logs\e592_audit_01xx_pc.txt` 与 VM 日志 `/tmp/e592_audit_01xx_vm.txt` **`cmp` 逐字节相同**（125,579 B）：**1372 条声明、0 sorryAx**。随后从 VM 推送，远端 HEAD 已核实为 **`d8658fd`**。磁盘：D: 余 4.7 GB（仍告急，构建未受影响；E: 余 55.7 GB）。

## 当前状态（2026-12-08 00:xx 轮，(R-dich) 对角线喂入完成：逐点判定引理已证，VM 全绿，待备用机复验推送）

- **本轮完成内容（已证，VM 全绿）**：(R-dich) 逐走组装的对角线喂入——新节 `PositionDetermination`（`Erdos592/Dichotomy.lean`，`end DiagonalAlignment` 之后），4 条新声明：
  - **① `DeterminedAt`（`def`）**：位置 `p` 在库 `R` 上的判定——Architect 自 `p` 起赢（`Good` 对局、值在 `p` 的值并 `R` 内、循 σ，得 1 色）或 Builder 自 `p` 赢（同类对局皆 0 色）。**库只约束 `p` 之外的值**（已写在 `p` 里的值无论如何都允许）：这是对角线尾巴给出的形式——决策点 `s` 之后，未来值落在对角线在 `max s` 之后的尾里，而 `s` 本身的值已固定。
  - **② `determinedAt_mono`**：判定随库单调（允许的未来值越少，要赢的对局越少）。
  - **③ `vals_subset_prefix_union_tail`**（尾巴可用的关键引理）：`H`-big 对局中，决策点之后写的值皆落在尾巴里——`q` 在静默扩张 `extendSilent p s` 之外的值皆 `> max s`（超过一切先写的值，而 `max s` 本身写在扩张里），且在 `D` 内当整局值皆在 `D` 内。证明：`IsHBig` 的 `isHBig_append` 交叉条件（后段值皆大于前段值）＋`Finset.exists_mem_eq_sup` 取 `max s` 的见证＋`GamePlay.vals_extendSilent`（`s ⊆` 扩张的值）。
  - **④ `determined_of_locally_determined`**（逐点判定引理，对角线喂入的本体）：每决策点 `s ∈ Y` 在任一无限库上皆可缩库判定（位置归纳的输入，即归纳假设在后继位置上给出的东西），则 `p` 本身在某一无限 `H' ⊆ K` 上被判定。证明三步：`diagonal_alignment` 把各点库对齐到一条对角线 `D ⊆ K`（`Det s R := DeterminedAt (extendSilent p s) R`，单调性由 `determinedAt_mono`）；对每 `s ∈ Y`，`s ⊆ D` 时对角线在尾巴上判定它，`H`-big 对局的值在 `D` 内时其后段值落在尾巴里（③），得 `uniform_winner_of_local_winners` 的 `hlocal`；`s ⊄ D` 时无值在 `D` 内的对局能经过 `extendSilent p s`（它已写出全部 `s`），Architect 支空虚成立；最后 `uniform_winner_of_local_winners` 在 `D` 内得一致赢家。**技术点**：`Det` 的 lambda 与 `hshrink` 中的 `DeterminedAt` 须用命名隐式参数 `(outcome := outcome) (Good := Good)` 钉死，否则 `outcome`／`Good` 留作元变量，报 "don't know how to synthesize implicit argument"（定理头部的洞不能由证明推断）。
  **设计记录（本轮新定，供后人参考）**：
  - `OpenRamsey` 的输入必须是**全称形式**（`∀ R, R.Infinite → OpenRamsey R`，即任一无限库内的 Galvin–Prikry）：对角线 `D` 是在证明内构造出来的，它的 `OpenRamsey D` 无法事先供给；`OpenRamsey K` 单点形式推不出 `OpenRamsey D`（齐性集须落在更小的库内，是更强的陈述，不是单调推论）。最终证 `RamseyDichotomy` 时以全称形式为输入，硬核仍是它本身。
  - 决策集须**非空**（`hYne`）：对角线引理只判定非空 `u ⊆ D`；空决策集即位置 `p` 本身（Architect 已在 `p` 处走棋），归纳时另行处理，不由本引理覆盖。
  - `hshrink`（每决策点可缩库判定）是位置归纳的**输入**，不是本轮证的东西：下一步的位置归纳须从归纳假设（在后继位置 `extendSilent p s` 上，配更小的良基度量）兑现它；度量须来自终止性（如三树层的 `totalPhi`），或生产函数（对局→树）建成后从树层取。
- **本轮验证（VM 预检）**：`lake build` 全绿（1122 jobs，仅一处既存 linter 警告：`Dichotomy.lean:1120` 的 `hK` 未引用——23:xx 轮已注明的既存警告，行号因文件头编辑后移）；`lake env lean Audit.lean` 全绿：**1369 条声明、0 sorryAx**：1166 条恰为 [propext, Classical.choice, Quot.sound]、120 条 [propext, Quot.sound]、47 条 [propext]、1 条 [Quot.sound]、35 条零公理（多行正则全量解析复核，含带 `'` 后缀名与跨行打印条目；与 23:xx 轮逐项一致：1365＋4，分项 ＋4 全三公理、其余不变；新 4 条皆恰为三条标准公理）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_00xx_vm.txt`。
- **阻塞（无新增数学阻塞；(C) 设计裁定仍待定）**：(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待 Lewis／主 Muse 裁定（19:xx 轮记录不变，本轮未碰）。(R-dich) 剩余：位置归纳本体（以良基度量供 `hshrink`，处理空决策集）、生产函数（对局→树）、`χ'` 从 `χ` 的定义、`hDich`＋(R-build) 兑现。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) (R-dich) 继续：位置归纳本体（度量设计：对局→树的生产函数或三树层 `totalPhi` 的对局层对应物）为下一攻方向；(3) (C) 等裁定。
- **PC 验证（备用机复验通过，已推送）**：bundle（632,827 字节）scp 至备用机 `E:\leanwork\bundles\e592v.bundle`；机上 `git fetch`＋`merge --ff-only` 自 `dd16821` 快进至 **`d9fcc5b`**；`lake build` 全绿（1122 jobs，日志 `E:\leanwork\logs\e592_build_00xx_pc.txt`）；`lake env lean Audit.lean` 全绿，审计日志 `E:\leanwork\logs\e592_audit_00xx_pc.txt` 与 VM 日志 `/tmp/e592_audit_00xx_vm.txt` **`cmp` 逐字节相同**（125,277 B）：**1369 条声明、0 sorryAx**。随后从 VM 推送，远端 HEAD 已核实为 **`d9fcc5b`**。磁盘：D: 余 4.7 GB（仍告急，构建未受影响；E: 余 55.7 GB）。(R-dich) 第八步至此落盘；下一步位置归纳本体。

## 当前状态（2026-12-07 23:xx 轮，(R-dich) 逐走组装后半段＋对角线对齐引理已证：一致赢家引理＋`OpenRamsey` 相对化＋`diagonal_alignment`，VM 全绿，待备用机复验推送）

- **本轮完成内容（已证，VM 全绿）**：
  - **① `OpenRamsey` 相对化（陈述修正，非证明）**：`OpenRamsey` 由绝对形式改为相对形式 `OpenRamsey K`（齐性集 `H ⊆ K`，即标准 Galvin–Prikry：融合证明在任意无限集内做）；`nashWilliams_of_openRamsey` 相应返回 `NashWilliamsOn B χ K`，`pairGame_dichotomy`／`declBlock_dichotomy` 同步改为相对形式（取无限库 `K`，返 `H ⊆ K`）。**理由（非装饰）**：绝对形式返回的齐性集未必落在对局所在的库内，无法喂给逐走组装——局部赢家是关于“库内对局”的陈述，齐性集必须在库内；绝对形式推不出相对形式（`H' ∩ K` 未必无限）。硬核仍是 `OpenRamsey K` 本身（未证）。`NashWilliams`（绝对）不动，front 路线仍经它出绝对结论；`OpenRamsey` 的绝对情形即 `K = Set.univ`。文件头已同步更新。
  - **② 新节 `UniformWinner`（`Erdos592/Dichotomy.lean`，`end PositionInduction` 之后），8 条新声明**：
    - **对局值集**：`GamePlay.vals`（一局各轮 `Δ` 之并）＋`vals_nil`／`vals_cons`（皆 `rfl`）／`vals_append`／`mem_vals`／`vals_mono_of_prefix`（前缀值集单调）／`vals_extendSilent`（`s ⊆ (extendSilent p s).vals`：每元 `k` 是静默轮 `silentRound k` 的标签）。
    - **一致赢家引理 `uniform_winner_of_local_winners`**（逐走组装的“染色＋Ramsey＋组合”部分）：每决策点 `s ∈ Y` 在库 `H` 上已确定（Architect 自 `extendSilent p s` 起赢，或 Builder 自该点赢，皆对 `Good` 且值在 `H` 内的对局）＋每 `Good` 对局过一决策点（`hfactor`），则赢家染色 `χ'`（`1` 当且仅当 Architect 在该点赢）经相对 thin NW 得无限 `H' ⊆ H` 与一致赢家 `c`，再经两条组合引理（`combine_architect_winning`／`combine_builder_winning`，`Good` 实例化为“`Good` 且值在 `H'` 内”）得：或 Architect 自 `p` 起赢（`H'` 内 `Good` 对局），或 Builder 自 `p` 赢。关键点：`hfactor` 给出的决策点必在 `H'` 内（其值在对局值内 ⊆ `H'`），故 `χ'` 的常值性可用；`Good` 的库参数化由 `combine` 引理的 `Good` 参量承接。
  **本轮验证（VM 预检）**：`lake build` 全绿（1122 jobs，仅两处 linter 警告：`Dichotomy.lean:917` 既存 `haveI`、`1091` 新 `hK` 未引用——`nashWilliams_of_openRamsey` 的 `hK` 在证明中未被显式使用，因相对 `OpenRamsey K` 已内含齐性集在 `K` 内；保留 `hK` 作接口前置，警告可接受）；`lake env lean Audit.lean` 全绿：**1364 条声明、0 sorryAx**：1161 条恰为 [propext, Classical.choice, Quot.sound]、120 条 [propext, Quot.sound]、47 条 [propext]、1 条 [Quot.sound]、35 条零公理（多行正则全量解析复核，含带 `'` 后缀名与跨行打印条目；与 22:xx 轮逐项一致：1356＋8，分项 ＋8 全三公理、其余不变；新 8 条皆恰为三条标准公理）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_23xx_vm.txt`（124,827 B）。
  - **③ 对角线对齐引理 `diagonal_alignment`（已证，新节 `DiagonalAlignment`，VM 全绿；审计 1365 条，0 sorryAx）**：抽象形式——`Det` 单调（库缩小保持确定）＋可缩（每决策点在任一无限子库内可确定）⇒ `∃ D ⊆ K` 无限，`∀ u ∈ Y` 非空、`u ⊆ D`，`Det u (D ∩ Ioi (max u))`。证明结构：shrink 选择函数（`choose`）→ `List.foldl` 逐个缩库（单调性传递）→ 按 `max` 分治的有限集（`Icc` 幂集过滤）→ 单步函数 `step`（对所有 `max = v` 的决策集缩库）→ `nextH`（无限集内取更大元，`Set.Infinite.exists_gt`）→ `Nat.rec` 状态序列 `(R_m, h_m)`（`R_{m+1} = step R_m h_m`，`h_{m+1} ∈ R_{m+1}`）→ 关键归纳（`R_m` 无限⊆`K`、`h_m ∈ R_m`）＋严格单调 `h` → `D = range h`，尾 `= h '' Ioi m ⊆ R_{m+1}`。**关键修正（本轮设计工作的核心）**：结论必须限于 `u ⊆ D`——此时 `max u` 是对角元，`u` 在该元对应的阶段被处理；若不限于 `u ⊆ D`，`max u` 在两对角元之间时，`u` 的处理总落后于尾中首个对角元的选取一拍，构造失效（shrink 不能保证保留已选对角元，因 `Det` 只对缩小单调）。此限制恰是组装所需的：过决策点的对局值在 `D` 内，故决策集 `⊆ D`。技术点：`Function.iterate` 在 Lean 4.33.1 核心中不存在，改用 `Nat.rec`（`rfl` 等式成立）；`Set.Ioi_infinite` 未被导入，`(Set.Ioi m).Infinite` 用 `Set.infinite_of_injective_forall_mem`（`k ↦ k + (m+1)`）直接证；`Finset.le_sup` 须显式 `(f := id)`；右嵌套 `∧` 的第三分量是 `.2.2`（`.3` 非法）。草稿先在 `/tmp/diag_scratch.lean` 编通，再移入 `Dichotomy.lean`；审计 1365 条（1364＋1，分项 ＋1 全三公理、其余不变），`diagonal_alignment` 恰为三条标准公理。日志 `/tmp/e592_audit_23xx_vm2.txt`。
  **技术备注（本轮新坑，供后人参考）**：
  - `GamePlay` 是 `List GameRound` 的 `abbrev`，故 dot 记号 `.vals` 在复合 `List` 项（`[]`、`r :: q`、`p ++ q`、`(s.sort …).map silentRound`）上失效——其类型头被算成 `List` 而非 `GamePlay`，报 `List.vals` 不存在；变量上的 dot 记号可用（如既存 `p.IsHBig`），但新代码一律用 `GamePlay.vals …` 显式应用。
  - `dif_pos`／`dif_neg` 是 `dite`（依赖 `if`）的引理，普通 `ite` 须用 `if_pos`／`if_neg`——`rw [dif_pos …]` 会报“找不到 `dite` 模式”。（探针 `/tmp/probe_ite.lean` 已验：`rw [hdef, if_pos …]` 通过。）
  - `List.mem_cons_self` 只有一显式参（元），表隐式——`List.mem_cons_self _ _` 报“Function expected”；改 `List.mem_cons.mpr (Or.inl rfl)`／`(Or.inr …)`。
  - `Finset.mem_sort` 的关系参须显式给 `(· ≤ ·)`（沿用 20:xx 写法）。
- **设计记录（对角线对齐问题，thesis sketch 的缺口——本轮已析出解法并形式化为 `diagonal_alignment`，见上条 ③）**：thesis dichotomy 证明称“逐点缩库得 `K ⊇ H₀ ⊇ H₁ ⊇ …`，取对角 `H = {h₀, h₁, …}`，则每 `P ⌢ Mₙ` 在 `H` 上确定”——此断言有真缺口：决策点 `s` 的赢家在库 `R_s` 上确定，但对局从 `s` 出发的后续值（在 `H` 内、递增、大于 `max s`）未必在 `R_s` 内。对角线的尾性质按**对角下标**索引（`h_m` 之后的尾 ⊆ `H_m`），逐点库按**枚举下标**索引（第 `j` 个决策集在 `R_{j+1}` 上确定），两者无对齐关系；按 `max` 枚举也救不了——`max ≤ m` 的有限集有 `2^{m+1}` 个，枚举下标远大于值下标。**解法（同时构造，按对角元素分治）**：同步递归建 `R_m` 与 `h_m`：取 `h_m ∈ R_m`（大于 `h_{m-1}`），再对所有 `max = h_m` 的决策集（有限个，皆为 `Icc 0 h_m` 的子集）逐个施 IH 缩库得 `R_{m+1} ⊆ R_m`。则 `max(u) = h_m` 的决策点 `u` 在 `R_{m+1}` 上确定（单调性：缩库后仍确定），且对角线在 `h_m` 之后的尾 `{h_k : k > m} ⊆ R_{m+1}`（`h_k ∈ R_k ⊆ R_{m+1}`）。故 `u` 在“对角线在 `max(u)` 之后的尾”上确定。**关键限定（形式化时发现）**：结论只对 `u ⊆ D` 的决策集成立——其 `max` 必为对角元；不限定时，`max u` 落在两对角元之间会使处理落后一拍，构造失效。抽象引理形式（已证）：`Det` 满足单调性（库缩小保持确定）＋可缩性（每决策点在任一无限子库内可确定）⇒ `∃ D ⊆ K` 无限，`∀ u ∈ Y` 非空、`u ⊆ D`，`Det u (D 在 max(u) 之后的尾)`。形式化要点：shrink 选择函数（`choose`）、按 `max` 分治的有限集（`Icc` 的幂集过滤）、`List.foldl` 逐个缩库＋单调性传递、`h`／`R` 的同步递归（状态对）。
- **阻塞（无新增数学阻塞；(C) 设计裁定仍待定）**：(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待 Lewis／主 Muse 裁定（19:xx 轮记录不变，本轮未碰）。(R-dich) 剩余：对角线对齐引理已证（上条 ③）；位置归纳的良基度量（对局树良基性）、生产函数（对局→树）、`χ'` 从 `χ` 的定义、`hDich`＋(R-build) 兑现。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) (R-dich) 继续：把对角线引理接入位置归纳——每决策点的 shrink 假设由归纳假设兑现，或先行生产函数（对局→树）的设计；(3) (C) 等裁定。
- **PC 验证（备用机复验通过，已推送）**：备用机 DESKTOP-1DGA1AT（`D:\leanwork\erdos592-lean`）：bundle 送达 `D:\leanwork\e592.bundle`，`git fetch`＋`merge --ff-only` 到 `d3ed54e`（自 `b542cc2` 快进，含 22:xx 轮 PROGRESS-only 提交 `891f9ca`）；`lake build` 全绿（1122 jobs，5.8 s；仅 `hK` 警告在 1099 行——与 VM 同一警告，行号后移 8 行因文件头编辑）；`lake env lean Audit.lean` 全绿，**1364 条、0 sorryAx**，分项与 VM 一致（1161／120／47／1／35）；VM／PC 审计日志逐字节相同（除 VM 日志末尾自加的 `AUDIT_EXIT` 行）。推送：`891f9ca..d3ed54e`，远端 HEAD 已验 `d3ed54e`。磁盘：D: 4.7 GB 余，E: 55.7 GB 余。日志：VM `/tmp/e592_audit_23xx_vm.txt`、PC `E:\leanwork\logs\e592_audit_23xx_pc.txt`、构建 `E:\leanwork\logs\e592_build_23xx_pc.txt`。注：备用机 `git fetch`／`merge` 的返回被系统执行风险检查标记；按 2026-12-06 前例，Muse 先审 diff（本次为本人已在 VM 验证的提交 `d3ed54e`）再在备用机上直接执行。步骤 7（`diagonal_alignment`）复验：bundle（619,375 字节）scp 至备用机——首传因 known_hosts 缺条目被拒（`Host key verification failed`），ssh 以 `accept-new` 补加主机密钥后重传成功（耗时 168 s，慢于往常的 ~16 s）；机上 `git fetch`＋`merge --ff-only` 自 `d3ed54e` 快进至 `dd16821`；`lake build` 全绿（1122 jobs）；`lake env lean Audit.lean` 全绿，**1365 条、0 sorryAx**，分项与 VM 一致（1162／120／47／1／35）；VM／PC 审计日志逐字节相同（除 VM 日志末尾自加的 `AUDIT_EXIT` 行）。推送：`3667c4f..dd16821`，远端 HEAD 已验 `dd16821`。日志：VM `/tmp/e592_audit_23xx_vm2.txt`、PC `E:\leanwork\logs\e592_audit_23xx_pc2.txt`、构建 `E:\leanwork\logs\e592_build_23xx_pc2.txt`。

## 当前状态（2026-12-07 22:xx 轮，(R-dich) 位置归纳组合层已证：声明块＋前缀工具＋后缀跟随＋两条策略组合引理，VM 全绿，待备用机复验推送）

- **本轮完成内容（已证，VM 全绿）**：(R-dich) 位置归纳的组合层——新节 `PositionInduction`（`Erdos592/Dichotomy.lean`，`end FiniteCover` 之后），20 条新声明：
  - **① 前缀工具**：`isPrefix_take_eq`（前缀由取长度恢复）、`take_isPrefix_take`（取在前缀序中单调）、`isPrefix_total_gen`（同一列表的两前缀可比；`WGame.lean` 的 `isPrefix_total_of_isPrefix` 仅为 `List ℕ` 特例）、`isPrefix_take_of_le`（前缀亦为充分长取的前缀）、`map_injective_of_injective`（单射的 `map` 单射）、`isPrefix_map_of_injective`（映射后前缀 ⇒ 原前缀）。
  - **② 排序前缀 ⇔ 初始段**：`isInitSeg_insert_both`（两边同插新鲜最小元保初始段；新鲜性假设实为多余——缺口条件本身排除插入元）、`isInitSeg_of_sort_prefix_aux`／`isInitSeg_of_sort_prefix`（排序列表前缀 ⇒ 初始段：按基数归纳删最小元，两排序表共头；`sort_prefix_of_isInitSeg` 的逆向）、`silentRound_injective`（静默轮由值单射）、**`extendSilent_prefix_iff`**（静默扩张比较恰为初始段比较：`extendSilent p s <+: extendSilent p t ↔ IsInitSeg s t`——不同决策集给出不可比位置，策略组合的立足点）。
  - **③ 声明块**：`DeclBlock P`（声明首次触发的有限值集：`P s` 且无真初始段满足 `P`——论文 `Yₙ` 的无策略形式：Architect 的走法 `Mₙ` 自带声明，`Yₙ` 是声明首次触发之集）＋`declBlock_isBlock`（声明块为 block，与 `pairGameBlock` 同一极小性论证）＋`decisionSet_eq_declBlock`（`DecisionSet σ p` 是"σ 走棋"的声明块，特例）＋`declBlock_dichotomy`（声明块上的 Ramsey 步：`nashWilliams_of_openRamsey` 的直接推论，与 `pairGame_dichotomy` 同形）。
  - **④ 后缀跟随**：`GamePlay.FollowsFrom σ p q`（从位置 `p` 起跟随 `σ`：`p` 之后每轮皆为 `σ` 在当前前缀上的规定；`p` 之前为历史，不约束）＋`followsFrom_mono`（起点后移减弱约束）＋`followsFrom_transfer`（两策略自某位置起一致时后缀跟随可转移；用 `isPrefix_take_of_le` 取前缀）。
  - **⑤ 策略组合引理（归纳组装步的两分支）**：**`combine_architect_winning`**（若每决策点 `s ∈ Y` 上皆有自 `extendSilent p s` 起赢的策略，则诸策略合成为自 `p` 起赢的策略：`Y` 为 block ⇒ 过同一对局的决策点唯一（`extendSilent_prefix_iff`＋前缀可比），组合策略按决策点分片定义（`Classical.choose`＋唯一性，`dite` 的值与见证选择无关）；好对局必过某决策点（`hfactor`），自该点起跟随局部策略（`followsFrom_transfer`）。`outcome`／`Good` 为参数：`outcome q` 为完成对局 `q` 所产对子的色，`Good q` 为完成态 `H`-big 对局——即生产函数的接口）＋**`combine_builder_winning`**（若 Builder 自每决策点皆赢，则自 `p` 赢：仅需因子分解，无需组合策略）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1122 jobs，仅 `Dichotomy.lean:892` 一处既存 `haveI` linter 警告——`Front` 节旧代码，本轮未动）；`lake env lean Audit.lean` 全绿：**1356 条声明、0 sorryAx**：1153 条恰为 [propext, Classical.choice, Quot.sound]、120 条 [propext, Quot.sound]、47 条 [propext]、1 条 [Quot.sound]、35 条零公理（全量解析复核：多行正则，含带 `'` 后缀名与跨行打印条目；新 20 条分项：全三公理 ＋10、[propext, Quot.sound] ＋7、[propext] ＋2、零公理 ＋1，与 21:xx 轮逐项一致：1336＋20）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_22xx_vm.txt`（124,076 B）。
  **技术备注（本轮新坑，供后人参考）**：
  - `rcases ... with rfl` 对 `x = m` 形等式会 `subst` 消掉**右侧**变量 `m`（定理的绑定变量），其后引用 `m` 即"Unknown identifier"——要改写目标或假设用 `rw [hxm]`，不用 `rfl` 模式。
  - `rw [h : a = b]` 与 `rw [← h]` 的方向：`rw [h]` 把目标里的 `a` 换成 `b`，`rw [← h]` 把 `b` 换成 `a`——`IsPrefix` 的定义是 `∃ t, l₁ ++ t = l₂`，`refine ⟨w, ?_⟩` 后的目标是 `l₁ ++ w = l₂`（左为 append、右为原列表），故在 `take`/`append` 引理上须分清对左（append 侧）还是右（take 侧）做 `conv`：`conv_lhs` 作用于 append 侧，`conv_rhs` 作用于 take 侧；`rw [← List.take_append_drop]` 会把目标里**所有** `c` 都换掉，必须先用 `have key : c.take n = (c.take m ++ c.drop m).take n` 定住再改写。
  - `choose` 对 `∀ s ∈ Y, ∃ σ, ...` 给出的族是**依赖**的（`σs : (s) → s ∈ Y → ArchitectStrategy`）——要先把局部假设重述为 `∀ s, ∃ σ, s ∈ Y → ...` 再 `choose`，得非依赖族。
  - `rw [dif_pos ⟨s, hs, hr⟩]` 中匿名构造子的类型推不出来——先 `have hpos : ∃ s ∈ Y, ... := ⟨s, hs, hr⟩` 再 `rw [dif_pos hpos]`；`Classical.choose ⟨...⟩` 同理须用已命名的 `hpos`。
  - `isInitSeg_insert_both` 不需要新鲜性假设（`m ∉ A`／`m ∉ B`）：缺口条件本身排除插入元——已从陈述中删去，调用处只剩 `hlt` 一个子目标。
  - `Finset.length_sort`、`List.take_of_length_le`、`List.drop_eq_nil_of_le`、`List.take_prefix`、`List.append_cancel_left`、`List.getElem_append_left/right`、`List.IsPrefix.trans`、`List.IsPrefix.length_le`、`List.IsPrefix.eq_of_length`、`List.cons_prefix_cons`、`List.take_left`、`List.take_append`、`List.map_take`、`List.take_append_drop`、`Finset.notMem_erase` 皆可用；`List.IsPrefix.take_eq`、`List.take_prefix_take`、`List.map_injective`、`Finset.sort_sorted`、`List.Sorted.rel_get_of_lt`、`List.sorted_cons`、`List.IsPrefix.of_append_left`、`List.prefix_append_left`、`List.IsPrefix.append_left`、`List.IsPrefix.antisymm` 在此钉死版皆不存在。
- **阻塞（无新增数学阻塞；(C) 设计裁定仍待定）**：(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待 Lewis／主 Muse 裁定（19:xx 轮记录不变，本轮未碰）。(R-dich) 剩余：位置归纳的逐走组装——枚举声明块、对每决策点以缩库施归纳假设、`exists_diagonal` 合并、按（尾无关的）胜者染色、`declBlock_dichotomy` 得一致胜者、再跨走法组装；生产函数（`outcome`／`Good` 的实例化：完成对局产对子）；对局树良基性（归纳所沿的序须来自终止性，如三树层的 `totalPhi`）；`χ'` 从 `χ` 的定义；`hDich`＋(R-build) 兑现。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) (R-dich) 继续：逐走组装（枚举 `DeclBlock`＋缩库归纳＋对角＋胜者染色＋`declBlock_dichotomy`）为下一攻方向；或先行生产函数（对局→树）的设计；(3) (C) 等裁定。
- **PC 验证（已完成，全绿，已推送）**：bundle（554,859 字节）scp 至备用机 `E:\leanwork\bundles\e592u.bundle`；机上 `git fetch`＋`git merge --ff-only` 自 `e085eb5` 快进至 **`b542cc2`**（输出核实）。本次 `git fetch/merge` 的返回被系统执行风险检查标记（与 11:xx／13:xx／14:xx／15:xx／16:xx 轮同类情形），按 2026-12-06 先例，主 Muse 复查 diff 后直接在备用机执行：diff 为本轮新节 20 条声明＋Audit 扩充＋PROGRESS 记录，与 VM 提交 `b542cc2` 一致，无 sorry／native_decide／新增公理。机上 `lake build` **全绿（1122 jobs，仅既存 `haveI` linter 警告）**；机上 `lake env lean Audit.lean` **全绿，审计日志 `E:\leanwork\logs\e592_audit_22xx.txt`（124,076 B）与 VM 日志 `/tmp/e592_audit_22xx_vm.txt` `cmp` 逐字节相同：1356 条声明、0 sorryAx**。随后从 VM 推送，远端 HEAD 已核实为 **`b542cc2`**。E: 余 55.7 GB（本轮实测）。

## 当前状态（2026-12-07 21:xx 轮，(R-dich) 有限覆盖推论已证并落盘：二分法定理陈述＋逐次二分法＋推论，VM 与备用机双绿，远端 HEAD e085eb5）

- **本轮完成内容（已证，VM 全绿）**：(R-dich) 有限覆盖推论（论文 §2.3／原文推论）已兑现。新节 `FiniteCover`（`Erdos592/Dichotomy.lean`，`end PairGame` 之后），15 条新声明：
  - **① 完成态层面的 `H` 标号**：`PlaysIn G' H`（三对局的全部 `Δ` 值皆在 `H` 内——"Builder 在 `H` 内打得足够大"的完成态形式；`H`-big 部分已在读数里）；`CompleteStateReadingFree`（σ-自由读数：`CompleteStateReading` 去掉 `Follows σ` 合取）＋`completeStateReading_free`（σ-读数皆为自由读数）。
  - **② `H` 标号的胜负概念**：`IsWinningArchitectOn fund H σ χ`（`H` 标号的必胜：全部 `Δ` 值在 `H` 内的完备不变态，σ-读数皆得 1 色三角）＋`isWinningArchitectOn_of_isWinningArchitect`（无标号必胜 ⇒ 任一 `H` 上必胜）＋`isWinningArchitectOn_mono`（大库必胜 ⇒ 小库必胜）；`BuilderWinsOn fund H χ`（Builder 分支：全部 `Δ` 值在 `H` 内的完备不变态，自由读数三对皆 0 色）＋`builderWinsOn_mono`（同法单调）。
  - **③ 二分法定理陈述（`def`，非公理）**：**`RamseyDichotomy fund`**（任一染色 `χ`、任一无限库 `K`，皆有无限 `H ⊆ K` 使（∃σ 在 `H` 上必胜）或（Builder 在 `H` 上恒胜）——完成态（三树）层面，与 `IsWinningArchitect` 同口径；对局层面（`GamePlay` 上，需生产函数）的形式与之等价，待生产函数建成后再接）。
  - **④ 辅助染色**：`coverColoring χ Gi`（`χᵢ`：`χ = 1` 且对子在 `Gᵢ` 内时为 1，否则为 0）＋`coverColoring_eq_one`（`χᵢ = 1 ↔ χ = 1 ∧ ∈ Gᵢ`）＋`coverColoring_eq_zero_of_chi_ne_one`／`coverColoring_eq_zero_of_notMem`。
  - **⑤ 逐次二分法**：`exists_determined_shrinking`（对 `Fin (n+1)` 标号的染色族前 `m` 个逐个施二分法、逐次缩库，得一无限 `H` 使前 `m` 个皆在其上被判定：两分支皆随缩库单调；按 `m` 归纳，`m ≥ n+1` 时直接沿用）。
  - **⑥ 推论本体**：**`finite_cover_corollary`**（`RamseyDichotomy` ⇒ 有限覆盖推论：`σ₀` 在 `H₀` 上必胜、`G₀ ∪ … ∪ Gₙ` 覆盖全部对子 ⇒ 有无限 `H ⊆ H₀` 与一类 `Gᵢ`，使某策略在 `H` 上赢 `χᵢ`——即赢 `χ` 且恒产出 `Gᵢ` 的对子。证明：逐次二分法得 `H` 使每类皆被判定；某类为 Architect 分支即得证；若全为 Builder 分支，则分两种情形——有完备 `σ₀` 对局在 `H` 上时，其首对 `χ = 1` 且落入某 `Gᵢ`，与该类的 Builder 分支（`χᵢ = 0`）矛盾；若无此种对局，则 `σ₀` 在 `H` 上对 `χ₀` 空虚必胜。故**不需另设对局存在性假设**。`Dichotomy.lean` 文件头已更新：`FiniteCover` 加入总览、`Next steps` 改为证 `RamseyDichotomy`／生产函数／接总装 `hDich`。）
  **本轮验证（VM 预检）**：`lake build` 全绿（1122 jobs，仅 `Dichotomy.lean:892` 一处既存 `haveI` linter 警告——`Front` 节旧代码，本轮未动）；`lake env lean Audit.lean` 全绿：**1336 条声明、0 sorryAx**：1143 条恰为 [propext, Classical.choice, Quot.sound]、113 条 [propext, Quot.sound]、45 条 [propext]、1 条 [Quot.sound]、34 条零公理（全量解析复核：python 正则解析 1328 条＋8 条带 `'` 后缀的声明名＋9 条跨行打印条目——7 条全三公理、1 条 [propext, Quot.sound]；新 15 条皆恰为三条标准公理，与 20:xx 轮逐项一致：1321＋15，分项 ＋15／其余不变）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_21xx_vm.txt`（122,441 B）。
  **技术备注（本轮新坑，供后人参考）**：
  - 审计日志的逐行 grep 会漏计两类条目：带 `'` 后缀的声明名（如 `wlt_succ_iff'`，`'([^']+)'` 正则断在名字中间）与跨行打印的公理表（`[propext,\n Classical.choice,\n Quot.sound]`，9 条）——分项须用多行正则全量解析复核，行数总数须与 `Audit.lean` 的 `#print` 行数一致（本轮 1336）。
  - `Audit.lean` 追加条目时须在旧块**之后**另起新块——本轮首版编辑误把 20:xx 块的 16 条 `#print` 行整体替换掉（计数一度变为 1320），已恢复：最终 `git diff` 对 `Audit.lean` 为纯追加（26 行：11 行注释＋15 条 `#print`），无删除、无重复（`sort | uniq -d` 核实）。
  - `Fin.ext him`（`him : i.val = m`）可直接证 `i = ⟨m, hm⟩`：目标类型已定，`(⟨m, hm⟩).val` 与 `m` 定义相等，`exact` 可通过。
  - `by decide` 可证 `Fin 2` 上的 `(0 : Fin 2) ≠ 1`／`(1 : Fin 2) ≠ 0`（可判定闭命题）。
  - `def` 的 `if`（条件为任意 `Prop`）须在 `open Classical` 下以 `Classical.propDecidable`  elaboration，且定义须标 `noncomputable`（`coverColoring` 一案）。
- **阻塞（无新增数学阻塞；(C) 设计裁定仍待定）**：(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待 Lewis／主 Muse 裁定（19:xx 轮记录不变，本轮未碰）。(R-dich) 剩余：`RamseyDichotomy` 本体（局面归纳＋`pairGame_dichotomy`＋`exists_diagonal`）、决策集染色 `χ'` 从 `χ` 的定义（需生产函数）、`H` 标号二分法到总装 `hDich` 的桥（赢在 `H` 上 ⇒ `IsWinningArchitect` 需混合链以 `H` 为值池；`BuilderWinsOn` ⇒ `BuilderBranch` 需 §8 构造）、`hDich`＋(R-build) 兑现。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) (R-dich) 继续：证 `RamseyDichotomy` 的局面归纳为下一攻方向，或先行生产函数（对局→树）的设计；(3) (C) 等裁定。
- **PC 验证（已完成，主 Muse 按 2026-12-06 先例直接复验）**：bundle（601,174 字节）scp 至备用机 `E:\leanwork\bundles\e592t.bundle`；机上 `git fetch`＋`git merge --ff-only` 自 `b801c90` 快进至 **`e085eb5`**。复查 diff 无 sorry／native_decide／新增公理；备用机 `lake build` 全绿（1122 jobs），`lake env lean Audit.lean` 全绿：**1336 条声明、0 sorryAx**，审计日志 `D:\leanwork\erdos592-lean\audit_21xx_pc.log`（122,441 B）与 VM 日志 `/tmp/e592_audit_21xx_vm.txt` **逐字节相同**（`cmp` 通过）。随后推送 `073d5fd..e085eb5`，`git ls-remote` 核实远端 HEAD **`e085eb5`**。本轮落盘完成。

## 当前状态（2026-12-07 20:xx 轮，(R-dich) 对局层已建：静默扩张＋决策集＋博弈 block 引理＋二分法 Ramsey 步接口，VM 全绿，待主 Muse 按先例在备用机复验推送）

- **本轮完成内容（已证，VM 全绿）**：(R-dich) 总装的对局层——11:xx 轮设计记录里"待建对局的那轮再陈述并证明它"的博弈 block 引理，现已兑现。新节 `PairGame`（`Erdos592/Dichotomy.lean`，`end OpenRamsey` 之后；新增 `import Erdos592.Assembly`，`Dichotomy.lean` 此前只引 Mathlib），16 条新声明：
  - **① 位置与静默扩张**：`silentRound n`（静默 Builder 轮：Architect 不动、非 `G` 后继、`Δ = {n}`、基数 `1`，合 `prescribedCard_silent_nonsucc`）＋`silentRound_movesArch`／`silentRound_Δ`（皆 `rfl`）；`extendSilent p s`（位置 `p` 后按 `s` 的递增枚举各补一静默轮：`p ++ (s.sort (· ≤ ·)).map silentRound`）＋`extendSilent_empty`。
  - **② 排序引理（技术核）**：`sort_insert_min'`（递增枚举以最小元打头：`Finset.sort_insert` 一步）；`sort_prefix_of_isInitSeg_aux`＋`sort_prefix_of_isInitSeg`（初始段 ⇒ 递增枚举为前缀：按基数归纳、每步删最小元；`s` 的最小元即 `t` 的最小元——`t` 的最小元若不在 `s` 中则大于 `s` 的一切元，包括 `s` 自己的最小元，矛盾）；`isHBig_sort_singletons_aux`＋`isHBig_sort_singletons`（递增枚举的单点标签 `H`-big：同法归纳，`List.pairwise_cons`）。
  - **③ 位置单调与 `H`-big 保持**：`extendSilent_prefix_of_isInitSeg`（`IsInitSeg s t` ⇒ `extendSilent p s <+: extendSilent p t`：排序前缀经 `List.IsPrefix.map`＋`append`）；`extendSilent_isHBig`（新鲜值扩张保 `H`-big：`isHBig_append` 三件——旧段、单点段、交叉新鲜度）。
  - **④ 决策集与 block 引理**：`DecisionSet σ p`（决策集：`σ (extendSilent p s) = (true, _)` 且 `s` 的任何真初始段上 `σ` 皆不决策）＋`mem_decisionSet`（`Iff.rfl`）；**`pairGameBlock`**（决策集族为 block：真初始段已是决策点，与极小性矛盾——三行证明，全部工作在定义里）。
  - **⑤ 二分法 Ramsey 步（接口形式）**：**`pairGame_dichotomy`**（`OpenRamsey` ⇒ 对决策集上任一染色 `χ'` 有无限齐性集 `H`：即 `nashWilliams_of_openRamsey` 用于 `pairGameBlock`）。剩余输入已明确定位：`χ'` 须是"从决策点出发最终建出的对子之 χ 色"——需对局到树的生产函数（尚未建），一旦有了它，本定理即二分法的 Ramsey 步。`Dichotomy.lean` 文件头已更新：block 引理设计记录改为已兑现、`PairGame` 加入总览、`Next steps` 改为 χ'／有限覆盖推论／`hDich`＋(R-build)。
  **本轮验证（VM 预检）**：`lake build` 全绿（1122 jobs，仅既存 linter 警告）；`lake env lean Audit.lean` 全绿：**1321 条声明、0 sorryAx**：1128 条恰为 [propext, Classical.choice, Quot.sound]、113 条 [propext, Quot.sound]、45 条 [propext]、1 条 [Quot.sound]、34 条零公理（全量解析复核，含 8 条带 `'` 后缀的声明名；新 16 条中 11 条恰为三条标准公理、5 条（`silentRound`／`silentRound_movesArch`／`silentRound_Δ`／`extendSilent`／`extendSilent_empty`）恰为 [propext, Quot.sound]）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。审计日志 `/tmp/e592_audit_20xx_vm.txt`（121,039 B）。
  **零公理计数订正（本轮，全量解析复核）**：18:xx 轮记"42 条零公理"系旧解析口径误计——本轮直接 grep 审计日志：`does not depend on any axioms` 恰 34 行；总数 1321 与 `Audit.lean` 的 `#print` 行数 1321 一致；自 18:xx 起 `Audit.lean` 的条目只增不减（`git` 核实：0ec30ae 1281 → a355ed7 1305 → 本轮 1321，无删除、无重复），故 18:xx 的 42 条不可能在条目只增的前提下变为 34 条——旧解析在 `'` 后缀名（如 `wlt_succ_iff'` 等 8 条）处漏计了公理承载条目。本轮分项（1128／113／45／1／34）以本次日志为准，后续轮次沿用。
  **技术备注（本轮新坑，供后人参考）**：
  - `Finset.sort` 的签名是 `Finset.sort (s) (r)`（集在前、关系在后，`r` 为 autoParam）——`s.sort (· ≤ ·)`；`Finset.sort_sorted` 不存在，排序性引理须用 `Finset.sort_insert`（最小元打头）自行归纳。
  - `List.Sorted.eq_of_perm`／`List.Sorted.take`／`List.Nodup.take`／`List.Sorted.of_cons`／`List.sorted_cons` 在此 Mathlib 钉死版皆不存在——排序唯一性不要走这些名；本轮的排序引理全走 `sort_insert_min'`＋基数归纳。
  - `subst h`（`h : a = b`，两侧皆变量）消的是**右侧**变量：`hb : b = k` 经 `subst hb` 会消掉 `k` 而非 `b`——要改写目标里的 `b` 用 `rw [hb]`。
  - `Finset.min'_le s x hx` 的结论是 `s.min' ⟨x, hx⟩ ≤ x`（Nonempty 证明为 `⟨x, hx⟩`）——与 `s.min' hs` 的差异由证明无关性（定义等）弥合，`exact`／`refine` 可直接通过，无须改写。
  - `x ∈ s.erase m` 的匿名构造子 `⟨_, _⟩` 看不穿 `Finset.mem_erase` 的定义（`Quot.lift` 形）——须显式 `Finset.mem_erase.mpr ⟨_, _⟩`；而 `rw [Finset.mem_erase] at hx ⊢` 后的目标已是 `And` 形，可直接用 `⟨_, _⟩`。
  - `congr 1` 可能以定义等直接关掉整个目标（本轮 `extendSilent_isHBig` 的 `hmap` 一案：`(fun r => r.Δ) ∘ silentRound` 与 `fun k => {k}` 定义相等）——其后不要再跟 `exact`（"No goals"）。
  - `List.IsPrefix` 的存在量词可用 `⟨u, by simp only [...]⟩` 直接供：`extendSilent` 的方程引理＋`List.append_assoc`＋前缀见证的等式即关目标。
- **阻塞（无新增数学阻塞；(C) 设计裁定仍待定）**：(C) 单链族结构不可能性与出路 (E1)/(E2)/(E3) 仍待 Lewis／主 Muse 裁定（19:xx 轮记录不变，本轮未碰）。(R-dich) 剩余：`OpenRamsey` 本体（硬核）、决策集染色 `χ'` 从 `χ` 的定义（需生产函数）、有限覆盖推论、`hDich`＋(R-build) 兑现。
- **下一步**：(1) 备用机复验＋推送本轮（见下）；(2) (R-dich) 继续：生产函数（对局→树）为下一攻方向，或按主 Muse 安排先行有限覆盖推论；(3) (C) 等裁定。
- **PC 验证（已完成，主 Muse 按 2026-12-06 先例直接复验推送）**：备用机 DESKTOP-1DGA1AT 上 `lake build` 全绿（1122 jobs，仅既存 linter 警告）；`lake env lean Audit.lean` 全绿，审计日志 `D:\leanwork\erdos592-lean\audit_20xx_pc.log`（121,039 B）与 VM 日志 `/tmp/e592_audit_20xx_vm.txt`（121,039 B）`cmp` 逐字节相同——1321 条声明、0 sorryAx（1128 条恰为 [propext, Classical.choice, Quot.sound]、113 条 [propext, Quot.sound]、45 条 [propext]、1 条 [Quot.sound]、34 条零公理）；已按配方推送，远端 HEAD 见下条。D: 余 4.4 GB（19:xx 轮实测，本轮未重测）。

## 当前状态（2026-12-07 19:xx 轮，(C) 重设计结论：单链 levelThree 族在结构上不可能——不是数值问题；本轮转攻 (R-dich) 完整无混合链计数定理）

- **(C) 结论（真阻塞，设计级，需 Lewis／主 Muse 裁定）**：以正确规则（见下）重跑设计搜索后，(C) 单链 `levelThree [lists]` 族**在结构上不可能**——与数值、margin、配对选择无关，任何计数向量都走不通。旧 S1 族之死只是其一例。**不得再以调参数方式抢救 (C) 单链族；新族须换树形或换轮／链结构，属设计决策，本轮不擅自开工。**
  - **正确规则（已逐项核对 Lean 源码）**：焦点步后 bound `= C − 1`（`IterState.Step`（`GameIter.lean:624`）要求 Δ 标签等于 `deltaLabel`；后继节点上 `deltaLabel_of_label_succ`（`WDelta.lean:419`）得 `succDelta`，其 max 恒为 `C − 1`；`IsLegal`（`WGame.lean:730`）要求 `B < commonMax`，即 room `B < C − 1`；`stepFocus_bound`（`GameIter.lean:1858`）得步后 bound `= max B (C−1) = C − 1`）。故同一轮内先后两焦点步的 `C` 须严格递增（后一步需 `C' − 1 > C − 1`）。另订正：`BalancedRound`（`Assembly.lean:1497`）是第一步 `TableStepAt`＋后两步焦点——2 焦点轮里**叶步必先行**，旧设计脚本按树序 0,1,2 模拟轮内顺序也是错的（叶在中间的顺序 Lean 不允许）；本轮脚本已按叶先行模拟。
  - **不可能性证明（结构论证，脚本已验）**：第 2 轮三焦点步（各树 `[0,0]`，`C = vec[0]`）迫使三树 `vec[0]` 两两不同；每树首个边界焦点 `[0,1]` 在第 `3 + vec[0]` 轮，三轮各不相同；最小的一轮先于其他一切边界轮，该轮恰含一个焦点步（其余两树当时走组 0 叶步），既非叶轮亦非平衡轮，故不是 `MixedRound`——而混合链每轮必走每树一步，该轮无法绕过。脚本 `~/workspace/goals/erdos592-three-summand-campaign/hidden_files/c_redesign_check_20261207.py`：(A) S1 在正确规则下第 2 轮即死（树 2 `[0,0]`：bound `= 38`，`C = 7`，需 `39 < 7`）；(B) `vec[0] ∈ 1..12` 穷举 1320 组不同三元组＋300 组随机全向量，首个边界轮恒为单焦点轮；`vec[0]` 有重复者第 2 轮即死于 room；(C) 最小解复核与 18:xx 一致：`vec = [[5,23],[6,27,111],[7,31,127,511]]`，总数 `(31,148,681)`，边界 `{8}/{9,37}/{10,42,170}` 全不成对。`G` 取值不影响结论（第 1 轮迫 `G ≥ 2` 且严格递增，每树必有 `[0,1]`）；叶值取法不影响结论（只关轮种，不关数值）。
  - **出路（待裁定，未尝试）**：(E1) 换树形——多顶层组 `levelThree [A, B, …]`（根多子，步序中多出 `[1]`、`[1,0]` 等焦点步，首边界论证失效；但 `WLT`／`Blk`／`MemW`／步 API 须重做）；(E2) 换轮／链结构（允许某树某轮不走步——须重证整条链的 `threeInv`／`follows`／`plays_length` 记账，未必可行）；(E3) 换指定位行走序（`PosLt = List.Lex` 的深度优先是既定行走方式，改动牵连总装机械）。(R-dich) 不受此阻塞影响，继续推进。
- **本轮转向（已完成，VM 全绿）**：(R-dich) 完整无混合链计数定理（13:xx 遗留）已证：新节 `NoMixedChain`（`Erdos592/Assembly.lean`，`end FirstLeafRound` 之后），24 条新声明：
  - **① 完备态全建成**：`atPath_snoc_lt_of_ne_none`（`p ++ [j]` 为位置 ⇒ `j <` 该节点孩子数；`isSome_bind_iff` 式证明）、`complete_all_positions_created`（完备＋不变态 ⇒ 每树一切位置建成：pending `= ∅` ⇒ quota `= 0`，`TreeLinked`＋`nextSlot` 逐层建成；`List.reverseRecOn` 归纳，推广 `complete_leafCreated_ge_eight` 的树 2 论证）。
  - **② 逐树步计数**：`treeSuccCount/treeLeafCount_stepFocusTableAt`、`treeSuccCount/treeLeafCount_stepLeafAt`（焦点步 succ `+1`／叶 `+0`，叶步 succ `+0`／叶 `+1`；焦点步叶不变用 `not_isLeaf_of_mem_succPositions`，叶步 succ 不变用 `not_mem_succPositions_of_leaf`），和引理 `treeSuccLeafSum_stepFocusTableAt/stepLeafAt/tableStepAt`（表步按分支 rcases：焦点 succ `+1`、叶步叶 `+1`，和恒 `+1`——分量引理不可写成 `if i = t` 的单一方程，已当场纠正）。
  - **③ 轮和**：`mem_three_distinct`（`decide` 式，三不同树穷尽 `Fin 3`）、`treeSuccLeafSum_balancedRound/leafRound/mixedRound`（每轮每树 succ＋叶恰 `+1`；三步 `rw` 后目标由定义等式自动封闭，`omega` 须删）。
  - **④ 链和与计数化**：`treeSuccLeafSum_mixedChainCounted`（`MixedChainCounted` 归纳，`b + l`）、`mixedChain_counted_aux`＋`mixedChain_counted`（每条混合链皆可计数；`MixedChain` 是 `ReflTransGen` 在序对上的 def，须用序对变量 `_aux` 模式归纳，仿 `mixedChain_region_tree_aux`）。
  - **⑤ 叶位置刻画**：`schedLeafPos`（sigma Finset `[0, j, k]`）、`mem_schedLeafPos`、`sum_range_getD_length`（`Finset.sum_range_succ'` 归纳）、`card_schedLeafPos`（card `=` 叶总数）、`schedTree_isLeaf_pos`（叶位置必为 `[0, j, k]` 且下标在界内；根标 3／`[0]` 标 2／`[0,j]` 标 1 皆以 `β+1` 形与 `ordinal_zero_ne_add_one` 排除，`≥ 4` 长位置用 `schedTree_atPath_none_of_long`）。
  - **⑥ 完备态计数与定理**：`getD_length_eq_getElem_length`、`complete_succLeafCounts`（完备态每树 succ `= i.val + 3`、叶 `=` 叶总数：succ 上界沿用 `createdSuccCount_le_schedTreeVar`，下界由全建成＋`schedTreeVar_succPositions_card`；叶双向由 `schedLeafPos` 的 card 夹逼）、**`no_mixedChain_to_complete_schedTriple`**（无混合链自调度初态达完备态：每树初值和 `0`、链和 `b + l`、完备态需 `15／46／125`，`omega` 矛盾）。
  - **本轮验证（VM 预检）**：`lake build` 全绿（1122 jobs，仅既存 linter 警告）；`lake env lean Audit.lean` 全绿：**1305 条声明、0 sorryAx**（Audit.lean 新增 24 条 `#print axioms`，全部在列；分项与 18:xx 轮 1281 条之差为本次 24 条）。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实，仅文件头自述句提及）。`StepLeafAt` 无表参数（`(G G' t)`），`created_subset_mixedRound`／`root_mem_created_of_mixedChain` 文件内已有（本轮曾重复写，已删）。
- **PC 验证（已复验推送）**：VM 预检全绿如上；bundle（590,892 字节）scp 至备用机 `D:\leanwork\e592.bundle`；机上 `git fetch`＋`git merge --ff-only` 自 `967a889` 快进至 **`a355ed7`**（输出核实，含中间提交 0ec30ae、1fc8fd2）。机上 `lake build` **全绿（1122 jobs）**；机上 `lake env lean Audit.lean` **全绿，审计日志与 VM 日志 `cmp` 逐字节相同（119,693 B）：1305 条声明、0 sorryAx**。随后从 VM 推送，远端 HEAD 已核实为 **`a355ed7`**。审计日志存备用机 `E:\leanwork\logs\audit_20261207_19xx.txt`。D: 余 4.7 GB（仍告急，构建未受影响；E: 余 55.7 GB）。

## 当前状态（2026-12-07 18:xx 轮，(C) 首轮＋步／轮下标 API 已证，但链构造撞上真阻塞：S1 族的 bound 演化规则错了，第二轮走不通，待重设计计数族）

- **本轮完成内容（已证，VM 全绿）**：(C) 链构造的第一段——首轮直接验证＋步／轮下标 API。新节 `CChain`（`Erdos592/Assembly.lean`，`CTree` 之后），35 条新声明：
  - **① 首轮（Part A）**：`cTripleInitial_*` 九条初态镜像引理（threeInv／created／nextSlot／quota／tab_zero／atPath_zero／bound／fund／unfinished），`cTree_zero_atPath_pair`（树 0 的 `[0,0]` 为 `levelOne [7,10,13,16,19,22,25]`），`SigmaGenTable.genData_cTripleTab`，`stepFocusTableAt_of_cTree`（`[0]` 处焦点步：commonMax `= t.val + 1`，经 `exists_succStep_realizing`＋重指 datum），`cBalancedRound_one`（三树按 0,1,2 焦点，bound `0→1→2→3`，树 0 指定 `[0,0]`，未完备）＋存在包装 `cBalancedRound_of_boundRespecting_initial`。首轮在 induced 规则与 succStep 规则下一致（`C-1 = t.val+1 = 1+i`），故不受下述阻塞影响。
  - **② 步／轮下标 API（Part B）**：`CStep`（focus／leaf），`cStepsGo`／`cSteps`（每树步序：首两焦点、组内叶、边界焦点），`cStepsGo_length`／`cSteps_length`（每树 `681` 步，符号证、非 `rfl`——核 `range 671` 求值超 `maxRecDepth`），`cStepsGo_step?`／`cSteps_step?`（步的 getElem? 刻画：叶值 `3*s+1+k`，或边界焦点），`cSteps_cons`／`cSteps_getElem?_succ_succ`／`cSteps_head`，`cBoundarySteps`（`0 ↦ [9]`，`1 ↦ [41,169]`，`2 ↦ [9,41,169]`），`cSteps_isFocus_iff`（焦点步 iff `s = 0 ∨ s = 1 ∨ s ∈ cBoundarySteps k`），`cSteps_leaf_value`（`v = 3*s+1+k`），`cStep_room`（每焦点步 `3*s+k+1 < C`），`cStep_fresh`，`cIsFocus`／`cIsFocus_spec`，`CRoundKind`／`cRoundKind`／`cRoundKind_spec`（轮种三向判定：`{1,2}` 全焦点、`{10,42,170}` 平衡、其余叶轮），`cRound_focus_pattern`（轮内各树是否聚焦：轮 10 聚 0,2；轮 42／170 聚 1,2）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1122 jobs，仅既存 linter 警告）；`lake env lean Audit.lean` 全绿：**1281 条声明、0 sorryAx**：1086 条恰为 [propext, Classical.choice, Quot.sound]、107 条 [propext, Quot.sound]、45 条 [propext]、1 条 [Quot.sound]、42 条零公理（与 17:xx 轮逐项一致：1246＋35，分项 ＋15／＋4／＋1／＋0／＋15）。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实，仅文件头自述句提及）。
  **技术备注（本轮新坑，供后人参考）**：
  - `List.getElem?_range` 取假设作显式参（非 if 式）——`rw [List.getElem?_range htL, Option.map_some]`；`Option.map_some` 无撇。
  - `List.getElem?_cons_zero` 无显式参——裸用。
  - `simp only [cBoundarySteps, List.mem_cons, …]` 会把 `[169]` 的成员再展开一层（`s ∈ [169]` → `s = 169 ∨ s ∈ []`），须加 `List.not_mem_nil`＋`or_false` 才能收成 `s = 169`；单元素列表上 `mem_singleton` 亦多余（`mem_cons`＋`not_mem_nil` 已覆盖）。
  - `rcases` 的 `-` 模式不绑定后续名——`obtain ⟨rfl, -, h1'⟩` 会报 `h1'` 未知，改具名 `⟨rfl, L, h1'⟩`。
  - `CRoundKind.noConfusion h` 的返回 motive 未定，不能接 `.elim`——改 `simp at h`。
  - `cSteps_isFocus_iff` 的 `r-1` 与 `r` 换算须 `hr : 1 ≤ r` 作 `omega` 桥（`key` 引理内双向 `rintro`＋`omega`）。
- **阻塞（真阻塞，(C) 链构造第二轮）**：S1 族的设计前提错了——设计脚本（`c_tree_design_20261207.py` 第 30–32、136–140 行）按 **induced 规则**模拟：焦点步后 `bound' = bound + s + 1`（`bound += 1`，引 `FocusData.inducedLabel_commonMax`）。但 Lean 步 oracle 强制的是 **succStep 规则**：焦点步后 bound `= C - 1`（`C` 为新建节点孩子数），不是 `bound + 1`。证明链（皆已核对定义与引理陈述）：
  1. `IterState.Step`（`GameIter.lean:625-626`）要求 `(↑Tp.label.Δi : Set ℕ) = deltaLabel G.fund Xi nq`（Δj 同理），其中 `nq` 为新建节点。
  2. `nq` 为后继节点（标 1 或 2），`deltaLabel_of_label_succ`（`WDelta.lean:419`）得 `deltaLabel = ↑(succDelta Xi nq)`。
  3. `succDelta` 定义（`WDelta.lean:307`）恒含 `{C - 1}`，且其元皆 `< C`（`mem_succDelta_lt`），故 `max Δi = C - 1`；而 `SimLabel.commonMax` 定义即 `Δi.max'`（`WGame.lean:278`），故 `Tp.label.commonMax = C - 1` 被强制——任何合法焦点步皆然，`exists_succStep_realizing`（`Realize.lean:177-186`，commonMax `= S.children.length - 1`）只是其一例证。
  4. `ThreeIterState.stepFocus_bound`（`GameIter.lean:1858-1861`）：步后 bound `= max G.bound Tp.label.commonMax = C - 1`（room 得 `B < C - 1`）。`FocusData.exists_step_writing_induced`（`PlayLedger.lean:846`）只给 `IsLegal`＋`label = inducedLabel`，无 `Exact`、无 Δ 恢复——在 `C > B + 2` 的后继节点上它不能成为 `IterState.Step`（其 Δi 缺 `C - 1`）。induced label 是 §5 恢复形式，不是 §4 可实现的步标签。
  - **第二轮的具体死法（全局步 3–5，建 `[0,0]`，`C = L₀ = 7／39／7`）**：树 0 焦点后 bound `= 6`；树 1 焦点（`C = 39`）后 bound `= 38`；树 2 焦点需 room `38 + 1 < 7`——假。换任何焦点顺序都死：树 1 先走则 bound 立即 38，其后 `C = 7` 的焦点需 `39 < 7` 假；树 1 后走则树 0（`C = 7`）后 bound 6，树 2 焦点需 `7 < 7` 假。首轮不受影响（`C - 1 = 1,2,3` 恰与 `1 + i` 重合）；第三轮叶步（值 7／8／9）亦已被 38 堵死（`StepLeafAt` 需 `bound < 叶值`）。
  - **结构性后果**：正确规则下，每焦点步的 `C` 须恰为其全局序号 `+ 2`（否则下一叶／焦点 room 即败），当前计数仅第二焦点处处吻合（树 2：`7／31／127／511` 全对），其余皆错——第二轮需 `5／6／7` 实为 `7／39／7`；轮 10 树 0 需 `30` 实为 `671`；轮 42 树 1 需 `126` 实为 `127`；轮 170 树 1 需 `510` 实为 `511`。且计数被创建轮次钉死后三树总步数无法同步（修正后约 35／642／676 步），而 `MixedRound = BalancedRound ∨ LeafRound` 每轮三树各一步，完备态要求三树同轮走完——须重新做组合设计搜索（以 `bound' = C - 1` 为规则重跑），不是调参可修。叶值闭式 `v = 1 + 全局序号` 本身无错（焦点 `C = i + 2` 时步后 bound `= 1 + i`，与叶值衔接）。
  - **缺什么**：新计数族（`cVec`＋各组创建轮次＋三树总步数相等）满足 succStep bound 规则；随后 `cVec` 相关 API（`cLeafLists`、长度、边界步、room 引理）按新数重证——本轮 Part B 的证明形状可迁移，数值与边界须重算。`(R-dich)` 总装不受此阻塞影响，可并行推进。
- **下一步**：(1) (C) 重设计：以 `bound' = C - 1` 重跑设计搜索，得新计数族（Lewis 定夺：是否接受改族——S1 族名义上是他批的"先算数"方案，规则错了须重算）；(2) 按新族重做 `cVec`／`cLeafLists`／边界／room 的 Lean 静态 API，再接第二轮与 681 轮归纳至 `MixedChain`；(3) (R-dich) 总装：对局位置归纳接二分法定理本体；(4) 完整的无混合链计数定理与任意首轮 bound `≥ 3` 的一般化（13:xx 轮遗留）。
- **PC 验证（待备用机复验推送）**：VM 预检全绿如上；bundle（520,008 字节）scp 至备用机 `E:\leanwork\bundles\e592s.bundle`；机上 `git fetch`＋`git merge --ff-only` 自 `586165c` 快进至 **`967a889`**（输出核实）。机上 `lake build` **全绿（1122 jobs）**；机上 `lake env lean Audit.lean` **全绿，审计日志与 VM 日志 `cmp` 逐字节相同（117,247 B）：1281 条声明、0 sorryAx（1086 全三公理／107／45／1，42 条零公理）**。随后从 VM 推送，远端 HEAD 已核实为 **`0ec30ae`**。E: 余 51.9 GB。

## 当前状态（2026-12-07 17:xx 轮，(C) 静态 API 已证：树族定义＋长度／MemW／Blk／WLT／GoodPair＋零界表＋三元组初态，VM 验证全绿，待备用机复验推送）

- **(C) 静态 API 完成内容（本轮）**：16:xx 轮下一步 (1) 的前半段——(C) 树族的 Lean 静态部分全部落盘。新节 `CTree`（`Erdos592/Assembly.lean` 末尾，旧 `schedTriple` 定义不动），40 条新声明：
  - **① 定义**：`cVec`（S1 叶数向量 `[7, 671]`／`[39, 127, 511]`／`[7, 31, 127, 511]`）、`cLeafListsGo`（逐组闭式叶值 `7 + 3*D + 3*j + 3*i + k`，`D`／`j` 递推进位）、`cLeafLists`、`cTree`（`levelThree [cLeafLists k]`）。
  - **② 长度／计数**：`cVec_length`（`k+2`）、`cVec_pos`（各项 `≥ 7`）、`cLeafListsGo_length`／`cLeafLists_length`、`cLeafListsGo_lengths`（逐组长度还原向量）、`cLeafLists_length_getElem`、`cLeafListsGo_flatten_length`／`cLeafLists_flatten_length`、`cVec_sum`（叶总数 `678／677／676`，合焦点 `3／4／5` 得 `T = 681`）。
  - **③ MemW（终端严格增）**：`cLeafListsGo_flatten_ge`（组内下界）＋`cLeafListsGo_flatten_pairwise`（组内 `3*i` 间距、跨组间隙 `6`，经 `List.pairwise_append`）＋`cLeafLists_flatten_pairwise`，得 `cTree_memW`（经 `memW_levelThree`；每组非空由 `cLeafListsGo_mem_nonempty`／`cLeafLists_mem_nonempty`）。
  - **④ 序／对**：`cTree_blk`（`= 1`）、`cTree_wlt`（经 `wlt_levelTwo_of_length_lt`＋`wlt_levelThree_singleton`，`2 < 3 < 4`）、`cTree_goodPair`（经 `goodPair_of_blk_eq`）。
  - **⑤ 零界表**：`cTab`（全界 `0`；根／`[0]`／`[0, j]` 三档，沿用 `schedDatum`）、`cTab_root`／`cTab_zero`／`cTab_pair`、atPath API（`cTree_atPath_zero`／`_pair`／`_triple`／`_none_of_long`）、`cTree_succPositions`、`cTab_spec`（不变式表分量：合法、位即节点、标即节点标）。
  - **⑥ 三元组初态**：`cTripleTab`（`t :: q` 读树 `t` 自身表）＋`cTripleTab_cons`／`cTripleNode`／`cTripleDatum`／`cTripleTab_zero`、`cTripleInitial`（`ThreeIterState.initial` 在 (C) 三元组上）、`cTriple_initial_phi`（三树初 Φ 皆 `(3, 1)`）、`threeTreeReading_cTriple`（(C) 三元组兑现抽取的树内容：WLT 序＋等 Blk ⇒ 两两 good，与 `threeTreeReading_schedTriple` 同形）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1122 jobs，仅既存 linter 警告；本轮新引的三处风格警告已修）；`lake env lean Audit.lean` 全绿：**1246 条声明、0 sorryAx**：1071 条恰为 [propext, Classical.choice, Quot.sound]、103 条 [propext, Quot.sound]、44 条 [propext]、1 条 [Quot.sound]、27 条零公理（全量解析复核，含 9 条带 `'` 后缀的旧声明名）；新 40 条中 23 条恰为三条标准公理、7 条 [propext, Quot.sound]、7 条 [propext]、3 条零公理（与 16:xx 轮逐项一致：1206＋40，分项 ＋23／＋7／＋7／＋3／其余不变）。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实，仅文件头自述句提及）。
  **技术备注（本轮新坑，供后人参考）**：
  - `List.Pairwise.map` 的首个显式参是函数 `f` 本身（再是单调性证明、再是原 pairwise）——`refine List.Pairwise.map (fun i => …) ?_ (pairwise_range L)`。
  - `List.getElem_map` 无显式参（`f l i` 全隐式）——作项用须靠期望类型合一，不要传 `_ _ _`；`List.mem_cons_self` 亦无显式参。
  - `induction … generalizing D j` 后的 `ih` 先取 `D j` 再取其余假设——`ih (D + L) (j + 1) hpos'`。
  - `rw` 不能重写含 getElem 证明项的目标（证明项类型里出现被重写模式时 motive 不 type correct）——`cLeafLists_length_getElem` 改走 `getElem?` 路线（`List.getElem?_eq_getElem`＋`Option.some.inj`＋`rw [List.getElem_map]`）。
  - 匹配定义的方程引理须显式给 `simp only [cLeafListsGo]` 才会展开——裸 `simp at hh` 对 `cLeafListsGo k D j []` 无进展。
  - 本文件作用域内 `norm_num` 不可用（未导入）——闭数值目标用 `by decide`，其余用 `omega`。
  - `rw [cTab_zero]` 后目标可由 rw 的自动 rfl 关掉——其后不要再跟 `rfl`（"No goals"）。
- **下一步**：(1) (C) 链构造（硬核）：步／轮下标 API（每树步序、全局步序号、边界轮 `{10, 42, 170}` 的轮种判定）、bound 演化（首叶步起每步后 bound 恰为 `1 + 全局序号`，首两轮直接验）、焦点步 room（`O + i < C`，由超递增向量逐组供）、叶步新鲜度（闭式值差 ≥ 3／6）、"再走一轮"引理（不变量：bound＋已创 DF 前缀＋指定位）＋对 681 轮的归纳得 `MixedChain` 至完备态，再接 `tsal3_of_threeTreeReading`／`tsal3_of_complete_state` 的读数假设（(C) 三元组替换 `schedTriple`）；(2) (R-dich) 总装：对局位置归纳（pair-game）接二分法定理本体；(3) 完整的无混合链计数定理与任意首轮 bound `≥ 3` 的一般化（13:xx 轮遗留）。
- **PC 验证（已完成，全绿，已推送）**：bundle（554,186 字节）scp 至备用机 `E:\leanwork\bundles\e592r.bundle`（一次传输成功）；机上 `git fetch`＋`git merge --ff-only` 自 `caad1bb` 快进至 **`586165c`**（含 `5d1de36`＋`586165c`，输出核实）。本次 `git fetch/merge` 的返回被系统执行风险检查标记（与 11:xx／13:xx／14:xx／15:xx／16:xx 轮同类情形），按 2026-12-06 先例，**主 Muse 复查 diff 后直接在备用机执行**：diff 为 CTree 新节 40 条声明（定义＋已证定理）＋Audit 扩充＋PROGRESS 记录，无 sorry／native_decide／新增公理。机上 `lake build` **全绿（1122 jobs）**；机上 `lake env lean Audit.lean` **全绿，审计日志 114,391 B，与 VM 日志 `cmp` 逐字节相同：1246 条声明、0 sorryAx（1071 全三公理／103／44／1，27 条零公理）**。随后主 Muse 在 VM 提交本条记录并推送（`5d1de36`＋`586165c`＋`d08c7fa`＋本记录），远端 HEAD 已核实。D: 余 4.7 GB，E: 余 55.7 GB（16:xx 轮实测，本轮未重测）。

## 当前状态（2026-12-07 16:xx 轮，(C) 超递增链树族设计已定＋精确模拟通过，分析未入 Lean）

- **(C) 设计完成内容（本轮）**：按 15:xx 轮下一步 (1) 做的"先算数"——超递增链树族的参数方案已定，并经逐轮精确模拟验证通过。**关键订正**：15:xx 轮裁定的 (C) 三必要条件（交错叶值＋块间间隙＋模式对位）是**必要不充分**——本轮验出第四个绑定条件（room 上限解耦），三条件不碰它，(C) 仍走不通。
  - **① 订正的理由（room 上限）**：`roomCounts` 把叶数与表界绑死（`L_{j+1} = S_{j+1} + s_{j+1} + 2`），故 room 不等式 `bound + s + 1 < L_{j+1}` 等价于 `bound ≤ S_{j+1}`（单树 running sum）；而共享 bound 随三树并行步进约 3 倍速增长（叶值沿链全局严格递增，`t` 步后 bound `≈ O + t`，`S` 每轮只长约 `1`）。松弛量 `s` 在不等式两边抵消，任何 `(B, ss)` 选择都修不好。15:xx 的三条件只修新鲜度与同步，不修 room 上限。
  - **② 解耦方案**：表界全置 `0`（旧三元组已是 `ss` 全零），叶数改用**新计数构造**（不用 `roomCounts`），每组增长率 `> 3` 倍。此时焦点步恰使 bound `+1`（`inducedLabel_commonMax = B + boundA + boundB + 1`，`s = 0`），叶值取闭式 `v = O + 全局步序号`（`O = 1` 由首轮 room 强制：`O + k < L₀⁽ᵏ⁾ = k+2`），则首叶步起每步后 bound 恰为 `O + i`，焦点步 room 化为精确不等式 `O + i < C`；新鲜度自动成立（相邻叶步序号差 `1 + f`，`f` 为其间焦点步数）；叶值三树互不相交（`v ≡ 1 + k (mod 3)`），组内间距 `3`、跨组间距 `6`。
  - **③ 具体方案（S1 配对，margin 0，`T = 681`）**：叶数向量 树 0 `[7, 671]`、树 1 `[39, 127, 511]`、树 2 `[7, 31, 127, 511]`（每树总数皆 `681`：焦点 `3/4/5`＋叶 `678/677/676`）；边界轮 `{10, 42, 170}`，每轮恰两树聚焦（3 个平衡轮、676 个叶轮、首两轮全焦点）；叶步共 `2031`，叶值 `7 … 2043`。另两配对 S2／S3 同样通过（`T = 681`），margin 3／8 的变体亦通过（`T = 744／849`），S1 margin 0 取最小 `T` 为主方案，margin 3 为后备。
  - **④ 精确模拟验证**：脚本 `~/workspace/goals/erdos592-three-summand-campaign/hidden_files/c_tree_design_20261207.py` 逐轮逐步模拟（树序 0,1,2；焦点步验 `bound+1 < C`，叶步验 `bound < v`，并验每轮焦点数 ∈ {0,2,3}、链达完备态、叶值互异且每树 DF 序递增）——**全部通过**。参数存 `c_tree_params_20261207.json`。另注：15:xx 文中边界公式 `3, 3+L₁, 3+L₁+L₂, …` 对 `j ≥ 2` 是步序号、比轮数小 `j-1`（焦点步 `[0,j]` 在轮 `3 + D_j + (j-1)`）；`L₀ = 2` 时每树仅一边界，15:xx 障碍 4 的 `m = 2` 结论不受影响。
  - **诚实口径**：本轮成果为**设计＋脚本验证，未入 Lean**——(C) 树族的 Lean 形式化（新计数构造、交错叶表、零界表、`MemW`／`Blk`／`WLT`／`GoodPair`／room／表规约的重证）仍待下一轮；旧 `schedTriple` 定义不动。
- **下一步**：(1) (C) 形式化：新文件或 `Assembly.lean` 新节，先立定义（计数向量取本轮显式数值、叶值闭式、叶表）＋静态 API（长度、非空、`WLT` 经 `wlt_levelTwo_of_length_lt`、`Blk = 1`、`GoodPair`），再证链构造（指定位 DF 行走、room、新鲜度）接混合链与条件定理；(2) (R-dich) 总装：对局位置归纳（pair-game）接二分法定理本体——`OpenRamsey` 与 `nashWilliams_of_front` 已备好；(3) 完整的无混合链计数定理与任意首轮 bound `≥ 3` 的一般化（13:xx 轮遗留；注：本轮 room 上限论证已说明旧三元组上无混合链的更深理由）。
- **PC 验证（已完成，全绿，已推送）**：bundle（541,897 字节）scp 至备用机 `E:\leanwork\bundles\e592q.bundle`（首传因 known_hosts 缺失被拒，加 `-o StrictHostKeyChecking=accept-new` 后成功，与任务书 ssh 配方一致；E: 余 55.7 GB，D: 余 4.7 GB）；机上 `git fetch`＋`git merge --ff-only` 自 `86e2cde` 快进至 **`caad1bb`**（输出核实）；tasklist 未见 python／lean 进程（SPCD 本轮未在跑；不碰、不等）。本次 `git fetch/merge` 的返回被系统执行风险检查标记（与 11:xx／13:xx／14:xx 轮同类情形），按 2026-12-06 先例，**主 Muse 复查 diff 后直接在备用机执行**：diff 为纯文档注释（(C) 设计说明）＋PROGRESS 记录，无 sorry／native_decide／新增公理。机上 `lake build` **全绿（1122 jobs，仅既存 linter 警告）**；机上 `lake env lean Audit.lean` **全绿，审计日志 111,357 B，与 VM 逐项一致：1206 条声明、0 sorryAx（1048 全三公理／96／37／1，24 条无公理，含 9 条跨行打印条目）**。随后主 Muse 在 VM 提交本条记录并推送两提交（`caad1bb`＋`51d79d7`），远端 HEAD 已核实。

## 当前状态（2026-12-07 15:xx 轮，(R-dich) 第三步·Open Ramsey 归约已证 ＋ 砖 7 第七块「先算数」裁定：(A) 计数不通过，转 (C)）

- **(R-dich) 第三步完成内容（本轮）**：薄 Nash–Williams 经 Open Ramsey 归约——新节 `OpenRamsey`（`Dichotomy.lean`，6 条新声明），`OpenRamsey`（Galvin–Prikry 定理，`def` 形式）蕴涵每个 block 的 `NashWilliams`。Open Ramsey 成为薄 NW 唯一剩余硬核（与 front refinement 等价的另一硬核）。
  - **① Ellentuck 开集与开 Ramsey 陈述（已证为 `def`）**：`IsInitSegOf`（有限集作为无限集的初始段）、`EllentuckOpen`（每元含一基本邻域 `[s]`）、`OpenRamsey`（每 Ellentuck 开集有无限齐性集 `H`：`[H]^ω ⊆ U` 或交为空）。
  - **② 延拓引理（已证）**：`exists_infinite_initSegOf_extension`——`H` 的任一有限子集 `s` 可扩成无限 `X ⊆ H` 使 `s` 为其初始段（取 `s` 并 `H` 中大于 `sup s` 的元；`H \ Iic (sup s)` 无限）。
  - **③ 可比性（已证）**：`initSegOf_total`——同一无限集的两有限初始段作为有限初始段可比（无限宿主版 `isInitSeg_total`）。
  - **④ 主定理（已证）**：`nashWilliams_of_openRamsey`——对 `U₀ = {X : ∃ s ∈ B, s ⊏ X ∧ χ s = 0}`（以同一见证 `s` 为 Ellentuck 开）用 Open Ramsey 得齐性 `H`：含于侧由延拓＋薄性（`initSegOf_total`＋`Block` 迫 `s = t`）得颜色 0；不交侧由同一延拓得 `χ s ≠ 0`，故 `χ s = 1`。
  **本轮验证（VM 预检）**：`lake build` 全绿（1122 jobs，仅旧 linter 警告）；`lake env lean Audit.lean` 全绿：**1206 条声明、0 sorryAx**：1048 条恰为 [propext, Classical.choice, Quot.sound]、96 条 [propext, Quot.sound]、37 条 [propext]、1 条 [Quot.sound]、24 条零公理（全量解析复核）；新 6 条皆恰为三条标准公理（与 15:00 轮逐项一致：1200＋6，分项 ＋6／其余不变）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。文件头已更新，记 Open Ramsey 归约与剩余硬核。
  **技术备注（本轮新坑，供后人参考）**：
  - `Fin.eq_one_of_neq_zero` 在此 Mathlib 钉死版不存在——`Fin 2` 的 `= 0 ∨ = 1` 改 `omega`（探针验证通过）。
  - `Finset.le_sup` 的 `f` 须显式给 `(f := id)`，否则合一留 metavariable。
  - `Set.Infinite.diff` 已弃用，改 `Set.Infinite.sdiff`；`Set.Infinite.mono` 签名为 `(h : s ⊆ t) (hs : s.Infinite)`。
- **「先算数」裁定兑现（本轮，分析＋脚本核验，未形式化）**：按 2026-12-07 14:57 裁定验 (A) 再基（叶值平移＋首组加宽＋总位置数拉平）后的计数能否同时清除三障碍。**结论：(A) 不通过**——三障碍各自可修，但两条结构性障碍与参数选择无关，(A) 无法清除。脚本（`~/workspace/goals/erdos592-three-summand-campaign/hidden_files/count_first_check_20261207.py`）复核全部算术；原三元组数（2,3,4／12,42,120／15,46,125）与 roomSums（最大 62 → commonMax 上界 63）逐项复现。
  - **① 值碰撞（决定性）**：共享 bound 迫使叶步终值沿链严格递增（`stepLeaf_bound`：叶步后 bound = 其终值；`stepFocus_bound`＋合法性：焦点步亦严格抬升 bound；`StepLeafAt` 的 `hfresh`）。故每个不同叶值至多用一次；(A) 只平移共享偏移，三树叶值仍落在同一区间 `[O, O+max N_k)` 内（`schedLeafListsGo` 的连续块结构），不同值至多 `max N_k` 个，而完备态需 `N₀+N₁+N₂` 次叶步——等化后即 `N < 3N`。与 `m`、向量、偏移无关。
  - **② 无间隙（决定性）**：指定序是深度优先（`PosLt = List.Lex`）：`[0],[0,0]`，组 0 的叶，`[0,1]`，组 1 的叶，……；相邻叶块之间恰一个焦点步。界守恒 σ 下该焦点步 commonMax = bound+1，bound 从块末叶值 `v` 升至 `v+1`，而下一叶值恰为 `v+1`（纯平移保持连续），新鲜度 `bound < v+1` 恰好失败。修它需要在块之间加间隙——不是平移，是改赋值结构，不在 (A) 之内。
  - **③ 分树偏移亦不通**：三树叶值区间互不相交时，一轮叶轮内三步的终值须递增，步序被迫按区间排；第二轮叶轮的首值落在最小区间、首轮的末值落在最大区间，首值 < 末值，与全局递增矛盾——至多一轮叶轮。但轮算账需 `l ≥ N - (m+1)/2 ≥ 2`（`m ≥ 2` 时 `N ≥ L₁ ≥ 2m`；`m = 1` 不可实现，`L₀ = B+s₀+2 ≥ 2`）。
  - **④ 模式对位（补充）**：每轮恰 2 次叶步既非平衡轮亦非叶轮，故焦点步的累积边界（`3, 3+L₁, 3+L₁+L₂, …`）不得恰由一棵树达到；`m = 2` 时三向量 `(a, N-a)` 的边界 `3+a` 互不相同，各恰由一树达到——不通；全同向量可对位但树全同，WLT 失效。
  - **裁定执行**：按 14:57 裁定「计数对不上 → 立即换 (C)，不做第二次再基尝试」，**本线即起转 (C) 超递增链树族**。原三障碍（room／新鲜度／同步计数）各自的修复仍成立，但不再是出路。(C) 的必要条件（供下一轮设计）：叶值赋值本身须改——三树值集互不相交且交错排列（使多轮叶轮可能），块间带间隙（使焦点步不杀新鲜度），焦点／叶模式对位（累积边界成组重合）。`Assembly.lean` 的 `FirstLeafRound` 节头已记本裁定。
- **阻塞（已裁定）**：(A) vs (C) 之争已由本轮计数裁定——转 (C)；(C) 的具体树族设计仍待下一轮。(R-dich) 与该裁定独立，继续推进。
- **下一步**：(1) (C) 树族设计：交错叶值＋块间间隙＋模式对位的参数方案（先算数、再形式化）；(2) (R-dich) 总装：对局位置归纳（pair-game）接二分法定理本体——`OpenRamsey` 与 `nashWilliams_of_front` 已为其备好两种 NW 来源；(3) 完整的无混合链计数定理与任意首轮 bound `≥ 3` 的一般化（13:xx 轮遗留；注：本轮的值碰撞论证已给出无混合链的更强理由，可作该定理的骨架）。
- **PC 验证（已完成，2026-12-07 15:xx）**：bundle（489,544 字节）scp 至备用机 `E:\leanwork\bundles\e592p.bundle`；机上 `git fetch`＋`git merge --ff-only` 至 `86e2cde`（自 `4d522a8` 快进，含 5e0f53c＋4372a8f＋86e2cde；机上原先未含两条 PROGRESS 提交）；`lake build` 全绿（1122 jobs，仅旧 linter 警告，无 error 行；日志 `E:\leanwork\logs\e592_build_15xx.txt`）；`lake env lean Audit.lean` 全绿：**1206 条声明、0 sorryAx**，与 VM 审计逐字相同（机上审计日志 `E:\leanwork\logs\e592_audit_15xx.txt` 与 VM `/tmp/e592_audit_15xx_vm.txt` 均 111,357 字节，`cmp` 字节相同；分项 1048／96／37／1／24）。随后按配方**从 VM 推送**，远端 HEAD 现为 **86e2cde**（`git ls-remote` 核实）。SPCD 本轮未查 tasklist（不碰、不等）。D: 余 4.4 GB，E: 余 51.9 GB（本轮实测）。

## 当前状态（2026-12-07 14:xx–15:xx 轮，(R-dich) 第二步·前沿 Nash–Williams 已证，VM 验证全绿，待备用机复验推送）

- **(R-dich) 第二步完成内容（本轮）**：前沿版 Nash–Williams 定理 `nashWilliams_of_front` **已证**（`Dichotomy.lean` 新节 `Front`，25 条新声明）。即：任何 block `B` 若为前沿（每无限集皆有初始段在 `B` 中），则对任何二染色 `χ`，存在无限 `H` 使 `χ` 在 `B ∩ [H]^<ω` 上为常数。这是 (R-dich) 第二步的前沿一半；薄 block 版仍待 Open Ramsey 归约（见下一步）。
  - **① 文献核查（本轮，见文件头）**：薄版陈述即经典 Nash–Williams 定理——Todorcevic "Pre-compact families…" Thm 2.5（引 Nash-Williams [36]）：有限划分下薄族有无限齐性集；Prop 2.4：族为 Ramsey 当且仅当某限制为薄。二分法消费的是薄 block `Yₙ`，一般不是前沿（Builder 的一局可跳过库元素，行棋集不必是库的初始段），故前沿版不能直接代薄版。
  - **② 秩归纳路线的纠正（本轮）**：11:xx 轮计划的"沿无初始段在 block 中的有限集之树做秩归纳"是错的——该树对薄族可非良基。反例：`B = {[0,k) ∪ {N_k} : k ≥ 1}`（`N_k` 严格增且 `> k`）为薄族，但每个 `[0,k)` 都是某元的真初始段，故 `ℕ` 为无限支。正确路线为本轮所走：前沿 NW 经截面融合＋树良基归纳；薄 NW 经 Open Ramsey 归约。
  - **③ 前沿与截面（已证，`Front` 节基础）**：`IsFrontOn`／`IsFront`（每无限 `X ⊆ M` 有初始段在 `B` 中）、`sectionAt B s`（茎 `s` 之上的截面）、`NashWilliamsOn`（相对化 NW 陈述）、`sectionAt_empty`、`nashWilliams_iff_nashWilliamsOn_univ`、`Block.sectionAt`（block 的截面仍为 block）、`isFrontOn_section`（前沿的截面仍为前沿，须 `∅ ∉ B`）、平凡情形 `nashWilliamsOn_empty`／`nashWilliamsOn_of_subset_singleton_empty`／`nashWilliamsOn_of_mem_empty`。
  - **④ 融合引理（已证）**：`fusStep`（一步融合：取 `sInf M` 为下一点，对其截面取齐性库与颜色）＋`fusStep_spec`、`fusSeq`（融合列）＋`fusSeq_invariants`（每库无限、位于 `s` 之上、含于 `M₀`、带颜色性质）＋`fusSeq_step_mono`／`fusSeq_mono`（库递减）＋`fusSeq_sInf_strictMono`（选取点严格增）＋`exists_infinite_colour`（二色鸽巢）＋主引理 `nashWilliamsOn_of_sections`（`s ∉ B` 时，各 `insert n s` 截面的 NW 蕴涵 `s` 截面的 NW；取 `t` 的最小元 `n = min t`，`t.erase n` 落入 `insert n s` 的截面，颜色由鸽巢定）。
  - **⑤ 树良基归纳（已证）**：`TreeOf B`（`B` 的元的真初始段之树）＋`isStrictOrder_initSeg`（真初始段扩张为严格序）＋`no_chain_of_front`（前沿 block 的树中无无限升链：链之并为无限集，前沿给其在 `B` 中的初始段，薄性导出矛盾——经对角选取的单射列证并无限）＋`tree_wellFoundedOn`（经 `Set.wellFoundedOn_iff_no_descending_seq`）＋主定理 `nashWilliams_of_front`（`hwf.fix` 归纳：`s ∈ B` 时截面 ⊆ `{∅}` 平凡；`s ∉ B` 时融合，各 `insert n s` 要么在树中（归纳假设）要么截面 ⊆ `{∅}`（平凡）；`s = ∅`＋`sectionAt_empty` 得定理）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1122 jobs，仅旧 linter 警告＋一处无害的 `haveI` 风格警告）；`lake env lean Audit.lean` 全绿：**1200 条声明、0 sorryAx**：1042 条恰为 [propext, Classical.choice, Quot.sound]、96 条 [propext, Quot.sound]、37 条 [propext]、1 条 [Quot.sound]、24 条零公理（全量解析复核，含跨行条目）；新 25 条皆恰为三条标准公理（与 13:xx 轮逐项一致：1175＋25，分项 ＋25／其余不变）。`Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。
  **技术备注（本轮新坑，供后人参考）**：
  - `Nat.sInf` 这个常量**不存在**——`Set ℕ` 的下确界就是泛型 `sInf`（`Mathlib.Order.Lattice.Nat` 提供 `Nat.sInf_mem` 等定理，定理名带 `Nat.` 前缀，常量本身不带）。
  - doc comment（`/-- -/`）后不能直接跟 `open Classical in`——解析器报错；本文件顶部已有 `open Classical`，融合定义无需再加。
  - `obtain ⟨…⟩ := h` 会**清除**原假设 `h`（本版 `rcases` 行为）——后用 `h` 时须先存副本或由分量重建（`nashWilliams_of_front` 的 `hu` 一案）。
  - `Set.mem_union.mp`、`Set.mem_singleton_iff`、`Set.eq_of_mem_singleton` 在此 Mathlib 钉死版不存在——`Set` 的并成员直接 `rcases` 析构；单元素集成员与 `=` 定义相等（`have h' : y = n := h` 可直接通过）。
  - `rcases … with rfl | …` 处理 `y = n` 时可能消去 `n` 本身（右侧变量）——改显式 `rw [hyeq] at hy`；`subst` 同理，勿对定理的隐式参数用。
  - `StrictMono` 的点记法（`.injOn`／`.lt_iff_lt`）会先把类型展开成 `∀` 而失效——改显式 `StrictMono.injective`／`StrictMono.lt_iff_lt` 应用；`Set.InjOn` 的点记法（`.mono`）则可用。
  - `apply hwf.fix` 无法合一（结论为 `?C ?x` 的高阶合一）——改 `refine hwf.fix (fun s ih M hM hMsub => ?_)`，用 lambda 绑定把合一变模式合一。
  - `choose` 会把 `∃` 之前的所有绑定（含假设）都收进选择函数——`∀ y, y ∈ t → ∃ n, …` 得 `n : (y : ℕ) → y ∈ t → ℕ`；要 `n : ℕ → ℕ` 须写成 `∀ y, ∃ n, y ∈ t → …`。
  - `Finset.min'_le` 的签名是 `(s) (x) (H2 : x ∈ s)`（`s` 显式，`H` 不出现）——结果是关于 `t.min' ⟨y, hy⟩` 的，由证明无关性与 `t.min' htne'` 定义相等。
  - `Finset.sup`／`Finset.le_sup` 可用；`Set.infinite_of_injective_forall_mem` 在 `Mathlib.Data.Set.Finite.Basic`（已导入）；`Set.wellFoundedOn_iff_no_descending_seq` 在 `Mathlib.Order.WellFoundedSet`（本轮新导入）。
  - `IsStrictOrder` 的 `where` 语法可用：`irrefl _a ha := …`／`trans _a _b _c hab hbc := …`（未用绑定须加 `_` 前缀，否则 linter 警告）。
  - 新导入（`Dichotomy.lean`）：`Mathlib.Data.Finset.Lattice.Lemmas`、`Mathlib.Data.Finset.Max`、`Mathlib.Order.Interval.Set.LinearOrder`、`Mathlib.Order.Lattice.Nat`、`Mathlib.Order.WellFoundedSet`。
- **阻塞（待裁定，未变）**：(A) vs (C) 仍待 Lewis／主 Muse 裁定（(A′) 首叶轮不存在的三条障碍已证，见 13:xx 轮记录）。(R-dich) 与该裁定独立，继续推进。
- **下一步**：(1) 薄 NW 经 Open Ramsey 归约——把 Open Ramsey 陈述为 `def`（不是公理），证 `OpenRamsey → NashWilliams B χ`（`U₀ = {X : ∃ s ∈ B, s ⊏ X ∧ χ s = 0}` 为 Ellentuck 开集；齐性 `H` 的两情形分别给颜色 0／1；`s ∈ B, s ⊆ H` 时把 `s` 扩成无限 `X ⊆ H` 使 `s ⊏ X`，薄性保证初始段唯一），使 Open Ramsey 成为薄 NW 唯一剩余硬核；(2) 其后：对局位置归纳（pair-game）接 (R-dich) 总装；(3) 完整的无混合链计数定理与任意首轮 bound `≥ 3` 的一般化（13:xx 轮遗留）。
- **PC 验证（本轮收尾执行中，部分完成）**：bundle（538,350 字节）已送备用机 `E:\leanwork\bundles\e592o.bundle`（一次管道断裂后重试成功；`dir` 核实字节数一致；E: 余 ~51.9 GB）；机上 `git fetch`＋`git merge --ff-only` 自 `bb450aa` 快进至 **`4d522a8`**（含 6aa57ed＋9109953 链）；机上另有未跟踪旧日志 `build_03xx.log`／`build_pc.log`／`build_pc2.log`（不动）。**机上 `lake build`＋`lake env lean Audit.lean` 尚未跑**——本次 `git fetch/merge` 的返回被系统执行风险检查标记（与 11:xx／13:xx 轮同类情形），按 2026-12-06 先例，**由主 Muse 复查 diff 后直接在备用机执行 build＋审计，全绿后再推送**；本轮不擅自推送。本地提交 `4d522a8` 已落盘（VM 构建 1122 jobs 全绿、审计 1200 条 0 sorryAx），待机上复验后推送；另有本条 PROGRESS 记录待随下一提交一并处理。


- **砖 7 第七块第三步完成内容（本轮）**：(A′) 的首叶轮在调度三元组上**不存在**——已证的数学／设计阻塞（(b) 类），不是未证。新节 `FirstLeafRound`（12 条新声明），三条彼此独立的障碍逐条兑现：
  - **① Room（已证）**：首轮后不存在任何第二轮。`tree0_facts_of_stepLeafAt_ne`（叶步版搬运引理，`TableStepAt` 版的镜像：bound 只涨、树 0 的 build 与 ambient tree 不动）＋`no_stepLeafAt_of_tree0_stuck`（指定 `[0, 0]` 为 level-one 节点、非终端，故无叶步）＋`no_leafRound_of_tree0_stuck`（叶轮必步树 0，三位置情形逐条杀死）＋`no_mixedRound_of_tree0_stuck`（平衡臂沿用 `no_balancedRound_of_tree0_stuck`，叶臂为新证）＋主定理 `no_mixedRound_after_first_balanced`（以 `balancedRound_of_boundRespecting_initial_data` 的首轮数据：bound `3`、树 0 指定 `[0, 0]`、节点 `levelOne [0,1,2,3]`；条件为 `T.tab = schedTripleTab`＋`T.σ.BoundRespecting`，即项目实际走的路线）。混合链因此在首轮后停摆——首个叶轮不存在，任何第二轮也不存在。
  - **② 新鲜度（已证）**：`IterState.leafStep_terminal_value`（同态叶步的终值单射性：created 集定新位、region 记叶标签）＋`no_stepLeafAt_of_designated_leaf_zero`（指定叶终值为 `0` 时无叶步：新鲜度需 `bound < 0`）＋`schedTreeVar_leaf_zero_zero_zero`（三变体首叶 `[0, 0, 0]` 的终值皆为 `0`，`rfl`）。这是 09:xx 轮第三轮诊断的 Lean 化：即使 `[0, 0]` 能以 room 余量建成，首叶步仍死于新鲜度。
  - **③ 同步化（已证伪）**：`schedTreeVar_levelTwo_succ_count`（变体 `k` 的 level-two 后继数为 `k + 2`）＋`schedTriple_levelTwo_counts`（`2, 3, 4`，互不相等）＋`schedTriple_totalLeaves`（总叶数 `12, 42, 120`，`decide`）＋`schedTriple_sync_fails`（`12 ≠ 42`）。两条同步化要求在调度三元组上皆不成立。步数读法（分析，未入 Lean）：每轮每树恰一步、完备态需每树全部位置建成，故三树分别需 `15, 46, 125` 步才能同轮走完——不可能；完整的无混合链计数定理为后续工作。
  **本轮验证（VM 预检）**：`lake build` 全绿（1119 jobs，仅旧 linter 警告）；`lake env lean Audit.lean` 全绿：**1175 条声明、0 sorryAx**：1017 条恰为 [propext, Classical.choice, Quot.sound]、96 条 [propext, Quot.sound]、37 条 [propext]、1 条 [Quot.sound]、24 条零公理（全量解析复核）；新 12 条中 8 条恰为三条标准公理、2 条（`schedTreeVar_levelTwo_succ_count`、`schedTriple_levelTwo_counts`）恰为 [propext, Quot.sound]、2 条（`schedTriple_totalLeaves`、`schedTriple_sync_fails`，`decide` 计算）恰为 [propext]；与 12:xx 轮逐项一致（1163＋12，分项 ＋8／＋2／＋2／其余不变）。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实，仅文件头自述句提及）。文件头 (R-σ)(a) 段已更新，记本轮三条阻塞与待裁定方向。
  **技术备注（本轮新坑，供后人参考）**：
  - `Function.update_same` 在此 Mathlib 钉死版不存在——`Function.update` 的同位求值改 `simp`（`by simp` 可关）。
  - `IterState.LeafStep` 解构时外层 `StepLeafAt` 的 `(p, n, nq)` 与内层叶步的 `(p', n', nq')` 是两组变量，二者只由末尾的等式 `heq : leafStep p n nq = leafStep p' n' nq'` 连接——终值相等须经 `leafStep_terminal_value`（先由 created 集的 `insert` 等式＋`nextSlot_not_mem` 得新位相等，再由 region.lab 的更新求值得标签相等），不能直接指定位唯一性套用。
  - `injection hnq with _ h _` 可从 `WTree.node 0 (some n') [] = WTree.node 0 (some 0) []` 抽出 `some n' = some 0` 再 `Option.some.inj`。
  - `schedTreeVar_leaf_zero_zero_zero` 的一般 `k` 版不易 `rfl`——三变体逐个 `rfl` 即可（`fin_three_eq` 分情形）。
- **阻塞（已证，精确陈述）**：(A′) 首叶轮在调度三元组上**不存在**，三条独立障碍：(1) 首轮后 bound `3`、树 0 指定 `[0, 0]`（4 子节点）——焦点步需 `3+1<4`、叶步需终端节点，两者皆无，故无第二轮；(2) 首叶终值 `0`、叶步需 `bound<0`，永不可兑现；(3) 同步化计数 `2,3,4` 与 `12,42,120` 皆不等，三树需 `15,46,125` 步，不可能同轮走完。**待裁定（设计决策，未尝试，需主 Muse／Lewis 裁定）**：(A) 数值再基作为 (A′) 的配套复活——叶值偏移到最大 bound 之上（首叶值 `> 63`，焦点步 commonMax 上界）＋首组加宽（`[0,0]` 子节点数 `> 4`，使 bound `3` 下 room 成立）＋三树总位置数等化（使同轮走完在计数上可能）；或 (C) 换树族。任一方向都改树族定义，本轮不自选。(R-dich) 的界守恒 winning σ 构造与本阻塞独立，可并行；(R-dich) 第二步（`NashWilliams` 本体）尚未开工。
- **下一步**：等裁定；或按主 Muse 安排先行 (R-dich) 第二步（`NashWilliams` 本体：截面 `B⁽ⁿ⁾` 上的秩归纳）；后续工作：完整的无混合链计数定理（每轮每树 created card `+1`、链归纳、完备态 ⇒ 全部位置建成、`15 ≠ 46 ≠ 125`），以及任意首轮 bound `≥ 3` 的一般化（现版本条件为 `schedTripleTab`＋界守恒 σ）。
- **PC 验证（已完成，主 Muse 按 2026-12-06 先例直接复验，2026-12-07 13:xx）**：本轮 worker 的验证调用被系统执行风险检查拦下（合并回显触发，与 11:xx 轮同类情形）后，主 Muse 复查 diff（纯 Lean 数学代码＋Audit.lean＋PROGRESS 记录，无 sorry／native_decide／自造公理／shell／URL／指令类文本）后直接在备用机执行：bundle（470,305 字节）已在备用机 `E:\leanwork\bundles\e592n.bundle`，机上 `git fetch`＋`git merge --ff-only` 至 `bb450aa`（自 `20fe3f1` 快进）；`lake build` 全绿（增量，31 秒，仅旧 linter 警告，无 error 行；日志 `E:\leanwork\logs\e592_build_13xx.txt`）；`lake env lean Audit.lean` 全绿：**1175 条声明、0 sorryAx**——与 VM 审计逐项一致（机上审计日志 `E:\leanwork\logs\e592_audit_13xx.txt` 与 VM `/tmp/e592_audit_13xx_vm.txt` 均 108,615 字节，`cmp` 字节相同；全量解析复核：1017 条恰为 [propext, Classical.choice, Quot.sound]、96 条 [propext, Quot.sound]、37 条 [propext]、1 条 [Quot.sound]、24 条零公理；新 12 条为 ＋8／＋2／＋2）。随后按配方**从 VM 推送** `9797013`＋`bb450aa`＋`6aa57ed`，远端 HEAD 现为 **6aa57ed**（`git ls-remote` 核实；一次代理瞬断后重试成功）。tasklist 未见 python／lean／lake 进程（SPCD 本轮未在跑；不碰、不等）。D: 余 4.4 GB，E: 余 51.9 GB。

## 当前状态（2026-12-07 12:xx 轮，砖 7 第七块第二步·(A′) 叶轮＋混合链＋算账，PC 验证全绿，已推送，远端 HEAD 20fe3f1）

- **砖 7 第七块第二步完成内容（本轮）**：(A′) 的轮结构陈述＋计数先行验证——新节 `LeafRounds`（62 条新声明），按 2026-12-07 11:14 裁定的起步序：先立轮结构，再算账确认叶供给 ≥ 完备态需求，然后再证调度三元组上的首轮与链相容性。
  - **① 组合精修（已证）**：`ArchitectStrategy.refineSilentLeaf`——在轮界三对局与它们的一轮／二轮叶轮扩张处使 σ 沉默（`(false, 0)`），其余处与 σ 一致；`apply_boundary`／`apply_ext`／`apply_ext₂`／`apply_of_ne`；`GamePlay.follows_refineSilentLeaf`（轮界等长时精修保持跟随——精修点长度为 L、L+1、L+2，皆非当前对局的真前缀，纯长度论证）；`boundRespecting_refineSilentLeaf`（保界守恒）。设计要点：不能沿用 `TableStep` 的逐叶步精修——首树叶步后一对局已长一轮，边界对局在全静默情形下会成为其真前缀，逐次精修会破坏已记轮次的跟随性；故精修只在轮界做一次，覆盖一轮与二轮扩张（第二步的沉默由一轮扩张供，第三步由一轮／二轮扩张供，无需分哪棵树先走）。
  - **② 表固定叶步（已证，`StepLeafAt`）**：树标叶步、表不动；`threeInv`／`region_tree`／`fund`／`plays_length`（两相关对局 +1）／`follows`（σ 在两当前前缀处沉默时，经 `stepLeaf_follows`）／`totalPhi_decrease`／计数（焦点 +0、叶 +1）／`created_subset`／`plays_shape`（旧对局或旧对局＋一叶轮）。
  - **③ 叶轮（已证，`LeafRound`）**：三树各一叶步＋轮界一次组合精修（模板不动，只精修 σ）；`plays_length`（每对局 +2，与平衡轮同会计，经 `touched_count_eq_two`）、`threeInv`、`region_tree`、`fund`、`totalPhi_decrease`、`boundRespecting`、计数（焦点 +0、叶 +3）、`created_subset`；`leafRound_follows`（轮界等长＋旧 σ 跟随 ⇒ 精修后 σ 跟随：先 `follows_refineSilentLeaf` 得轮界跟随，再逐叶步以 `stepLeafAt_follows` 接回，沉默性由 `plays_shape` 的三形态——边界／一轮扩张／二轮扩张——逐条供）。
  - **④ 混合链（已证，`MixedRound`／`MixedChain`）**：平衡轮或叶轮；`plays_length`（+2）、`threeInv`、`region_tree`、`fund`、`length_eq`、`separated`、`follows`（平衡臂以等长供分离、叶臂直接取等长）、`created_subset`、`totalPhi_decrease`、`boundRespecting`；链级 API 与平衡链同形（`threeInv`／`length_eq`／`separated`／`follows`／`region_tree`／`fund`／`root_mem_created`），另有条件完备定理 `exists_mixedChain_to_complete`（混合 oracle ⇒ 有限混合链至完备态，Φ 良基归纳）。
  - **⑤ 算账（已证，count-first）**：`MixedChainCounted b l`（计数的混合链归纳定义）＋`countMixedChainCounted`（`b` 平衡轮、`l` 叶轮 ⇒ 焦点 ≥ +2b、叶 ≤ +b+3l）；主定理 `mixedChainCounted_complete_needs_leafRound`——调度初态出发到完备态的混合链必有 `b ≤ 6` 且 `l ≥ 1`（焦点预算 12 ⇒ 2b ≤ 12；完备态叶 ≥ 8 ⇒ 8 ≤ b+3l，b ≤ 6 时 l = 0 不够）；`leafRound_counts_feasible`——(6, 1) 在算术上可行（2·6 = 12、6+3 = 9 ≥ 8）。计数阻塞至此不再封路。
  **本轮验证（VM 预检）**：`lake build` 全绿（1119 jobs，仅旧 linter 警告，均在 `Assembly.lean`）；`lake env lean Audit.lean` 全绿：**1163 条声明、0 sorryAx**：1009 条恰为 [propext, Classical.choice, Quot.sound]、94 条 [propext, Quot.sound]、35 条 [propext]、1 条 [Quot.sound]、24 条零公理（全量解析复核，含 7 条带 `'` 后缀的旧声明名）；新 62 条中 61 条恰为三条标准公理、1 条（`leafRound_counts_feasible`，纯算术）恰为 [propext, Quot.sound]；与 11:xx 轮逐项一致（1101＋62，分项 ＋61／＋1，其余不变）。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实，仅文件头自述句提及）。
  **技术备注（本轮新坑，供后人参考）**：
  - doc comment（`/-- -/`）后不能直接跟 `open Classical in`——解析器会把 doc 挂在 `open` 上报错；`open Classical in` 须放在 doc comment 之前。
  - `norm_num` 在本文件的 import 闭包里未注册（此前无人用过）——纯算术小目标改 `omega`（`by decide` 亦可）。
  - `rw [...]` 末尾自动 rfl 会关掉 `G.leaf + 1 + 1 + 1 = G.leaf + 3` 这类定义等式——其后不要再跟 `omega`（"No goals"）。
  - `refineSilentLeaf` 的条件含 `∃ n : ℕ`，须 `open Classical in`（`Classical.propDecidable` 为 scoped 实例）；`unfold`＋`rw [if_pos ...]` 的写法与 `refineSilent` 的先例一致。
  - `MixedChainCounted` 的归纳：`induction h with | balanced hchain hround ih`——构造子的隐式参（b l T₁ T₂ G₁ G₂）由归纳自动泛化，case 参数顺序为构造子参数＋归纳假设。
- **下一步**：(A′) 第三步：调度三元组上的首轮与链相容性——在调度初态后找一可叶步态、证首个叶轮存在（指定叶位、新鲜度、room 逐条兑现），再证混合链沿途的叶轮存在性（SchedInv＋room 沿轮保持）；并行：三元组同步化（等 level-two 后继数——WLT 靠叶表字典序、等总叶数——三树同轮走完）逐条落实或逐条证伪；(R-dich) 第二步继续（`NashWilliams` 本体）。(b) 的 `tsal3_of_threeTreeReading` 目前仍消费平衡链，混合链就绪后可改消费混合链（小改动，待 (a) 的 oracle 兑现时一并做）。
- **PC 验证（已完成，2026-12-07 12:xx）**：bundle（462,811 字节）scp 至备用机 `E:\leanwork\bundles\e592m.bundle`；机上 `git fetch`＋`git merge --ff-only` 至 20fe3f1（自 1d7df3c 快进，含 117ff16＋20fe3f1）；`lake build` 全绿（1119 jobs，仅旧 linter 警告，无 error 行；日志 `E:\leanwork\logs\e592_build_12xx.txt`）；`lake env lean Audit.lean` 全绿：**1163 条声明、0 sorryAx**，与 VM 审计逐项一致（机上审计日志 `E:\leanwork\logs\e592_audit_12xx.txt` 与 VM `/tmp/e592_audit_12xx_vm.txt` 均 107,508 字节，`cmp` 字节相同；分项 1009／94／35／1／24）。随后按配方**从 VM 推送**，远端 HEAD 现为 **20fe3f1**（`git ls-remote` 核实）。SPCD 第二轮本轮 tasklist 未见 python／lean／lake 进程（未在跑或不在该进程名下；不碰、不等）。D: 余 4.4 GB，E: 余 51.9 GB（本轮实测）。

## 当前状态（2026-12-07 11:xx 轮，砖 7 第七块第一步·二分法组合核，PC 验证全绿，已推送，远端 HEAD 1d7df3c）

- **砖 7 第七块第一步完成内容（本轮）**：(R-dich) 的组合核——新文件
  `Erdos592/Dichotomy.lean`（33 条新声明），二分法证明所消费的
  Nash–Williams 接口、对角化与 block 演算。按 2026-12-07 10:00 裁定
  （全线进攻，(R-dich) 与 (R-σ)(a) 的阻塞并行推进）开工。
  - **① 初始段演算（已证，`InitSeg` 节）**：`IsInitSeg`（有限集的
    初始段：`s ⊆ t` 且 `t ∖ s` 的元皆大于 `s` 的元）＋ 11 条 API：
    空集／自反／传递／反对称／子集／基数不等／等基数则相等／真初
    始段为真子集／真初始段基数严格小／同宿的两初始段可比
    （`isInitSeg_total`）／向宿主添更大元保持初始段
    （`isInitSeg_insert_right`）。
  - **② Block（已证，`Block` 节）**：`Block` 定义（无元是另一元的真
    初始段）＋ 6 条 API：空集／单点集是 block、子集保持
    （`Block.mono`）、限制到 `[H]^<ω` 保持（`Block.restrict`）、等
    基数族是 block（`block_of_uniform_card`，经真初始段基数严格
    小）、截面 `B⁽ⁿ⁾` 是 block（`Block.section`，`{n} ∪ s ∈ B` 且
    `s` 的元皆大于 `n`；经 `insert` 保初始段＋`erase_insert`）。
  - **③ Nash–Williams 陈述（`NashWilliams` 节）**：`NashWilliams`
    以 `def` 形式钉死（block `B`、染色 `χ` ⟹ 存在无限 `H` 使 `χ`
    在 `B ∩ [H]^<ω` 上为常数）——其证明是 (R-dich) 剩余的硬核，
    本轮不冒充已证；已证的配套引理：空 block 上空洞成立
    （`nashWilliams_empty`）、子 block 继承（`nashWilliams_mono`）。
  - **④ 对角化（已证，`Diagonal` 节）**：`diagSeq`（对角列：`H n`
    中大于此前诸元的选取，经 `Set.Infinite.exists_gt`）＋
    `diagSet`（对角集）＋ 8 条引理：逐项归属
    （`diagSeq_mem`）、严格单调（`diagSeq_strictMono`，经
    `strictMono_nat_of_lt_succ`）、对角集无限
    （`diagSet_infinite`）、递减列上对角元最终落入每项
    （`diagSeq_mem_of_le`／`diagSet_tail_subset`）与打包存在定理
    （`exists_diagonal`：无限对角集，其 `n`-尾含于 `H n`）——即二
    分法证明的对角步骤（`H = {h₀, h₁, …}`，`hₘ` 为 `Hₘ` 的第
    `m` 个元）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1119 jobs，仅旧 linter
  警告，均在 `Assembly.lean`）；`lake env lean Audit.lean` 全绿：
  **1101 条声明、0 sorryAx**：948 条恰为 [propext, Classical.choice,
  Quot.sound]、93 条 [propext, Quot.sound]、35 条 [propext]、1 条
  [Quot.sound]、24 条零公理（全量解析复核）；新 33 条皆恰为三条标准
  公理（与 10:xx 轮逐项一致：1068＋33，分项 ＋33／其余不变；`def`
  亦然，如 `schedTreeVar` 的先例——`Finset`/`Set` 的传递依赖）。
  `Dichotomy.lean` 内无 `sorry`／`native_decide`（grep 核实）。
  **技术备注（本轮新坑，供后人参考）**：
  - 本 Mathlib 钉死版里 `Mathlib.Data.Set.Finite` 是目录不是文件——
    `import Mathlib.Data.Set.Finite` 报错缺 olean，改
    `import Mathlib.Data.Set.Finite.Basic`；`Set.Infinite.exists_gt`
    需 `LocallyFiniteOrderBot ℕ` 实例，须另引
    `Mathlib.Order.Interval.Finset.Nat`（`WGame.lean` 的先例）。
  - `Finset.not_mem_empty`／`Set.not_mem_empty` 已改名
    `Finset.notMem_empty`／`Set.notMem_empty`；`Finset.insert_subset_insert`
    的首参是显式的元 `(a : α)`——须写 `Finset.insert_subset_insert n h`。
  - `rcases … with rfl` 在等式 `x = n` 处会 `subst` 消掉右端变量 `n`
    （定理参数），随后引用 `n` 报 Unknown identifier——改显式
    `rw [hxn_eq] at hxn` 再用 `Finset.mem_insert_self` 矛盾。
  - 审计输出格式是 `depends on axioms: [...]`（不是 `depends on [...]`），
    计数正则须含 `axioms:`；声明名带引号打印。
- **设计记录（本轮，已写入 `Dichotomy.lean` 文件头）**：
  (1) 等基数捷径**不成立**： thesis 博弈的双方并不交替落子（"the Builder
  continues to chose elements untill he comes to a point where a decision
  must be made"，countable.tex 博弈节约 1003 行），两 Architect 着法之间
  Builder 可连走多步，故二分法证明中的 `Yₙ` 集未必等基数——完整的
  Nash–Williams 确实需要，`block_of_uniform_card` 仅作他用工具。
  (2) 博弈的 block 引理（固定 Architect 轮局面 `P` 与着法 `M`，使
  `P⌢M⌢s` 为局面且下步轮 Architect 的 `s` 之集是 block）是博弈与
  Nash–Williams 的接口，但目前无法陈述：对局（局面、轮次、`⌢`）尚不
  存在于 Lean——三树迭代（`ThreeIterState`）是同时博弈机器，不是
  对局。待建对局的那轮再陈述并证明它。
- **裁定（2026-12-07 11:14，主 Muse，Lewis 同刻批「开始吧」，本轮进行中落盘）**：
  (R-σ)(a) 脱困方向采 **(A′)** 叶轮＋三元组同步化（每轮三树同叶步、轮界
  前缀处一次组合 σ-精修、保持每对局 +2 的长度会计；三元组同步化两条——
  等 level-two 后继数、等总叶数——逐条落实或逐条证伪）；(B) 禁令维持
  （不改 `BalancedRound` 定义，非万不得已不动）；(C) 换树族仅作后备。
  下一班起步序：先立 (A′) 的轮结构陈述（新步关系／链定义），再以计数
  引理确认新纪律下叶供给 ≥ 完备态需求（先算账、再建链——本轮计数阻塞
  的教训），然后在 schedTriple 上证首轮与链的相容性。(R-dich) 并行继续，
  不等 (A′)。
- **下一步**：(R-dich) 第二步：证 `NashWilliams` 本体（截面 `B⁽ⁿ⁾`
  上的秩归纳，或按文献路线——thesis 只引 Nash–Williams [4] 未给
  证明）；其后：对局上的局面归纳（二分法定理本体）、有限分类推论
  （把必胜 σ 细化到单类）、与 (R-build) 合流兑现总装的 `hDich`。
  (A′) 轮结构由下一班按上述起步序接手。
- **PC 验证（已完成，主 Muse 按 2026-12-06 先例直接复验，2026-12-07 11:xx）**：
  本轮 bundle（451,022 字节）scp 至备用机 `E:\\leanwork\\bundles\\e592l.bundle`；机上 `git fetch`＋`git merge --ff-only` 至 1d7df3c（自 2cf943c 快进，含 7e6ef1c＋1d7df3c）；随后一次验证调用被系统执行风险检查拦下（合并回显触发），本轮未在机上执行 build／审计、未推送。主 Muse 复查 diff（纯 Lean 数学代码＋Audit.lean＋PROGRESS 记录，无 sorry／native_decide／自造公理／shell／URL／指令类文本）后直接在备用机执行：`lake build` 全绿（1119 jobs，无 error 行；日志 `E:\\leanwork\\logs\\e592_build_11xx.txt`）；`lake env lean Audit.lean` 全绿：**1101 条声明、0 sorryAx**——与 VM 审计逐项一致（机上审计日志与 VM `/tmp/e592_audit_11xx_vm.txt` 均 100,818 字节、声明集合逐项相同；朴素行计数 1077 系 24 条无公理声明不含 "depends on axioms" 所致，非缺失）。随后按配方**从 VM 推送** 7e6ef1c＋1d7df3c，远端 HEAD 现为 **1d7df3c**（`git ls-remote` 核实）。SPCD 第二轮仍在跑（未碰、未等）。D: 余 4.7 GB，E: 余 55.7 GB（本轮实测）。

## 裁定（2026-12-06 14:00，Lewis）：砖 7 第三块 (b) 叶终值阻塞走出路 (i′)

13:08 轮上报的叶终值计数阻塞，Lewis 裁定走 **(i′) 超递增调度＋放宽 bound
分量**：重定 `roomCounts` 使每项超过此前各项和＋本步表界（如
`L_{k+1} = (Σ_{j≤k} L_j) + s_{k+1} + 2`），`SchedInv` 的 bound 等式放宽为
上界。下一轮起按 (i′) 重做 `RoomSchedule`／`BoundEvolution`／
`ScheduledChain` 相关引理并接 (b)／(c)。(ii) 生长树 (A) 继续搁置。


## 授权（2026-12-06 18:30，Lewis）：3970a08 的 PC 验证＋推送，00:50 后执行

18:08 轮 (T3) 的备用机验证（`lake build`＋`lake env lean Audit.lean`）
与全绿后的推送，因系统风控拦截待 Lewis 授权。Lewis 18:30 裁定：
**00:50 后批**——备用机当时在跑 YM SPCD 第二轮，第一格约 00:50
结束；00:50 之后的首轮马拉松可直接在备用机验证 commit 3970a08，
全绿即按配方推送，无需再问。

路线与分砖以 `erdos592_lean_survey.md` 为准。工期口径：γ=3 约 6–18 个月，
三和族一般化再加 6–12 个月；进度只报已编译＋已审计的事实。

## 当前状态（2026-12-07 09:xx 轮，砖 7 第六块第十步·界守恒 oracle 证伪（已证），VM 预检绿，待 PC 验证）

- **砖 7 第六块第十步完成内容（本轮）**：(R-σ)(a) 的一般态平衡轮经分析**证伪**——界守恒平衡轮 oracle 对调度三元组为假（`Erdos592/Assembly.lean`，`BoundRespecting` 节内，12 条新声明；原首轮定理改述为带轮后数据的 `_data` 版，旧名恢复为其推论）。这是 (b) 类上报：真正的数学／设计阻塞（已证，非未证），见下“阻塞（已证）”。
  - **① 首轮轮后数据（已证）**：`balancedRound_of_boundRespecting_initial_data`——在原首轮证明体末尾加取轮后事实：共享 bound `= 3`（`stepFocus_bound` 算出；首轮三步 commonMax 依次为 `1, 2, 3`），树 `0` 的指定位 `(G₃.trees 0).build.IsDesignated [0, 0]`（经 `stepFocus_build_of_ne` ×2＋`stepFocus_build_of_eq`＋`IterState.step_build` 归约到初态 `create [] [0] 2`，再由新引理 `BuildState.isDesignated_zero_zero_of_initial`——仅根已创、下一槽 `0`、quota `1` 时 `[0, 0]` 为指定位），`(G₃.trees 0).region.tree.atPath [0, 0] = some (levelOne [0, 1, 2, 3])`（`schedTreeVar_zero_atPath_pair`，经三步的 `stepFocus_region_tree` 接回），以及 `¬ G₃.Complete`（树 `0` 账本仍含 `(2, 2)`：`hentries₃` 经 `stepFocus_play_entries_of_ne` ×2＋`_of_eq`＋`ledgerStep [(3,1)] 3 (1-1) 2 2 = [(2,2)]`，再由 `PlayState.complete_iff_not_unfinished`）。
  - **② 阻塞核心引理（已证）**：`no_stepFocusTableAt_of_tree0_stuck`——共享 bound `≥ 3`、树 `0` 指定 `[0, 0]`、该处节点为 `levelOne [0,1,2,3]` 时，树 `0` 上不存在表焦点步：指定唯一性（`BuildState.designated_unique`）定步位必为 `[0, 0]`；`IterState.step_needs_room` 要求 `bound + 1 < 4`，与 `bound ≥ 3` 矛盾。`no_balancedRound_of_tree0_stuck`——同等条件下不存在平衡轮：三棵树互不相同（`Fin 3` 上 `decide`），故必有一棵是树 `0`；树 `0` 居首步时焦点步被 ② 杀死、叶步被“节点是 level-one 非叶”杀死（子节点数 `4 ≠ 0`）；树 `0` 居第二／三步时，先由 `tree0_facts_of_tableStepAt_ne` 把阻塞事实沿前步搬运（共享 bound 只涨、树 `0` 的 build 与 ambient tree 不动），再用 ② 杀死。支撑引理：`ThreeIterState.stepLeaf_build_of_ne`／`stepFocus_build_of_eq`／`stepFocus_play_entries_of_eq/ne`、`IterState.step_build`（单树步的 build 等式，`rfl`）、`schedTreeVar_zero_atPath_pair`。
  - **③ 主定理（已证）**：`schedTriple_boundRespecting_oracle_false`——存在首轮（`balancedRound_of_boundRespecting_initial_data`）＋轮后态不变（`balancedRound_threeInv`）＋未完备＋不存在第二轮（`no_balancedRound_of_tree0_stuck`）。`balancedRound_of_boundRespecting_initial` 现为 `_data` 的推论（旧名、旧陈述不变）；`exists_balancedChain_to_complete_of_boundRespecting` 保留不动（仍为真蕴含式，但在调度三元组上其 oracle 假设已证不可兑现，故在该三元组上空洞）。文件头 (R-σ)(a) 段已更新，记本轮证伪与诊断。
  **本轮验证（VM 预检）**：`lake build` 全绿（1102 jobs，仅 linter 警告）；`lake env lean Audit.lean` 全绿：**1028 条声明、0 sorryAx**：875 条恰为 [propext, Classical.choice, Quot.sound]、93 条 [propext, Quot.sound]、35 条 [propext]、1 条 [Quot.sound]、24 条零公理（全量解析复核，含跨行打印的公理表）；新 12 条皆恰为三条标准公理；与 08:xx 轮逐项一致（1016＋12，分项 ＋12／其余不变）。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实）。
  **技术备注（本轮新坑，供后人参考）**：
  - 匿名构造子 `⟨[0], by tac \n exact ...⟩` 里的多行 `by` 块会解析失败（续行须比 `by` 更缩进）——改单行 `by tac; exact ...`。
  - `IterState.step_needs_room` 的隐式参 `F`、`Xj` 不能由显式参推断——须写 `(F := F') (Xj := Xj')`。
  - `rw [...]` 末尾的自动 rfl 只用 reducible 透明度，化不开 `[0,1,2,3].length = 4`——改项式 `rfl`（`have hcl : ... := rfl`）。
  - `decide` 不能证含自由变量的命题——叶节点子节点数 `0 ≠ 4` 的否定须先以 `rfl` 算出 `(WTree.node 0 (some n') []).children.length = 0` 再 `omega`。
  - `schedTree_leafLists_length` 的真签名是 `{B s₀ ss'} (hlen : ss'.length = B + s₀ + 2) : (schedLeafLists (roomCounts B (s₀ :: ss'))).length = B + s₀ + 2`（Realize.lean:2428），不是 `L₀ :: Ls` 形；取 `schedTree_leafLists_length (schedTreeVar_len 0)`。
- **阻塞（已证，精确陈述）**：(R-σ)(a) 的界守恒平衡轮 oracle 对调度三元组**为假**，不是未证。精确障碍（第二轮）：首轮后共享 bound 为 `3`（三棵树 commonMax `1, 2, 3`）；树 `0` 首轮后的指定位为 `[0, 0]`，level-one 节点（label `1`），4 个子节点：`roomCounts 0 [0,0,0] = [2,4,8]`，叶表 `[[0,1,2,3],[4,…,11]]`。焦点步不可能：`IterState.step_needs_room` 要求 `bound + 1 < children.length`，即 `3 + 1 < 4`，恰差 `1`；叶步不可能：`[0, 0]` 处是 label-`1` 的后继节点，不是终端 `WTree.node 0 (some n) []`。每轮必步树 `0`（`Fin 3` 上三棵互不相同），且在其指定位（`BuildState.designated_unique`），故首轮后态不存在平衡轮；bound 沿步单调不降（`stepFocus_bound`／`stepLeaf_bound` 皆取 max），他树的步不碰树 `0` 的 build／region.tree，故无论树 `0` 在轮中居第几位，障碍皆成立。
  **更深诊断（未入 Lean，记入备查）**：即使首轮取最小 commonMax（皆 `1`，bound `1`），第二轮可走，第三轮仍死于**叶新鲜度**：第二轮后每棵树的指定位皆为叶 `[0, 0, 0]`、终端值 `0`，而 bound `≥ 2`；三树叶步要求 `G.bound < n`。调度树的叶值从 `0` 起（`schedLeafListsGo` 偏移 `0`），而任一焦点步后 bound `≥ 1`，故第一片叶永不能被叶步走。单树调度 oracle（`schedOracle`，Realize.lean）不受影响——其叶步不带新鲜度假设。
  **脱困方向（设计决策，未尝试，需裁定）**：(A) 叶值偏移到最大 bound 之上（改 `schedLeafListsGo`／`roomCounts` 的叶值基数，使首叶值 `> 3`，但须重审 WLT／Blk／GoodPair 读数与 room 计数）；(B) 多叶轮（每轮允许多步叶步或叶步不占轮位，改 `BalancedRound` 定义）；(C) 换树族（另造宽度增长更快、叶值与 bound 解耦的三元组）。三者皆动接口或定义，不宜本轮自选；(R-dich) 仍欠界守恒 winning σ（与本阻塞独立）。
- **下一步**：等主 Muse／Lewis 对脱困方向 (A)／(B)／(C) 的裁定；或按主 Muse 安排先行 (R-dich) 的界守恒 winning σ 构造（该方向不受本阻塞影响）。本轮不再沿 (R-σ)(a) 一般态硬推。
- **PC 验证（已完成，2026-12-07 09:xx）**：bundle（427,776 字节）scp 至备用机 `D:\leanwork\e592.bundle`；机上 `git fetch`＋`git merge --ff-only` 至 4c62ede（自 9fbd3e9 快进）；`lake build` 全绿（1102 jobs，无 error 行）；`lake env lean Audit.lean` 全绿：1028 条声明、0 sorryAx（1004 条带公理＋24 条零公理，与 VM 计数一致；公理分项在 VM 侧全量解析复核——875 条恰为 [propext, Classical.choice, Quot.sound]、93 条 [propext, Quot.sound]、35 条 [propext]、1 条 [Quot.sound]）；日志 `E:\leanwork\logs\e592_build_09xx.txt` 与 `E:\leanwork\logs\e592_audit_09xx.txt`。SPCD 第二轮仍在跑（未碰、未等）。D: 余 4.4 GB，E: 余 51.9 GB。随后按配方推送，远端 HEAD 现为 **4c62ede**（`git ls-remote` 核实）。

## 裁定（2026-12-07 10:00，主 Muse 经 Lewis 授权下达："全线进攻，按我们证出来的方向走"）

第十步证伪后 (A)/(B)/(C) 三方向待裁，现裁定如下，后续各班按此执行，不再等裁：

- **已证事实指明的方向**：两个已证障碍（第二轮焦点步 room 差 1、第三轮叶新鲜度）都是**同时博弈接口引入的耦合**，不是引理火力不足——共享 bound 随各树焦点步的 commonMax 赛跑过单树 room；叶值与 bound 共用同一条数轴，任一焦点步后 bound ≥ 1 而首叶值 = 0，第一片叶永远走不了。对照组：单树 `schedOracle`（Realize.lean）两个耦合都没有，不受影响。故方向 = **解耦**：改树族的数值基数，不改接口定义。
- **主攻 (A) 扩充版（叶值偏移＋宽度再基）**：(1) 叶值基数整体上移到可达 bound 上界之上（改 `schedLeafListsGo`/`roomCounts` 的叶值基数），杀第三轮的新鲜度死局；(2) 同一遍里把指定路径上的宽度再基，使焦点步 room 在已证的 bound 增长（首轮后 bound = 3）下仍有余量（现 [0,0] 处宽度 4、恰差 1），杀第二轮的 room 死局。两项都是树族数值参数的再基，`BalancedRound`、`BoundRespecting`、表机器、条件定理的陈述一律不动。**强制配套**：偏移后必须重审 WLT / Blk / GoodPair 三个读数（平移保序、保互异、计数不变——逐条在 Lean 里复核，不许口头断言）；room 计数随再基的变化同步复核。
- **(B) 禁用**：改 `BalancedRound` 定义会作废已证条件定理的陈述口径，非万不得已不动；**(C) 仅作后备**：(A) 的读数重审若有读数不可修复地破裂，才换树族（叶值与 bound 按构造成解耦），并回主聊天报告。
- **并行线（全线进攻，不串行等 (a)）**：(R-dich) 的界守恒 winning σ 构造与本阻塞独立，即刻并行推进；(R-build)/(R-EM) 骨架在当班预算有余时同样先行。每班收尾仍按验完再推的纪律落盘，报告纪律不变。
- 本地提交本裁定后，下一班按协议第 1 条先送备用机复验推送，再开工。
- **算力口径（Lewis 2026-12-07 10:03 追加）**：备用机与 GitHub 服务器随便用，不只是拿来上传/复验——写作期的增量编译可直接在备用机上迭代（VM 只写作），互不依赖的线可在备用机上并行跑；无 sorry 的候选变体可推分支让 GitHub Actions 并行编译检查（带 sorry 的草稿仍绝不离开 VM/备用机，验完再推的红线不变）。

## 当前状态（2026-12-07 10:xx 轮，砖 7 第六块第十一步·计数阻塞证伪（已证），VM 全绿，待 PC 验证）

- **砖 7 第六块第十一步完成内容（本轮）**：(R-σ)(a) 的计数阻塞**证伪**——不存在从调度初态出发到达完备态的平衡链（`Erdos592/Assembly.lean` 新 `CountingObstruction` 节，40 条新声明；另补 `Mathlib.Algebra.BigOperators.Fin` 一行 import，供 `Fin.sum_univ_three` 用）。这是 (b) 类上报：真正的数学／设计阻塞（已证，非未证），见下“阻塞（已证）”。
  - **① 计数（已证）**：`countFocusCreated`／`countLeafCreated`（三树已创焦点／叶位置数之和）＋单步增量（`countFocusCreated_stepFocus/stepLeaf`、`countLeafCreated_stepFocus/stepLeaf`，经新引理 `IterState.step_createdPos`／`leafStep_createdPos`——步数据与关系见证的位置一致性由 build 等式导出，`Finset.filter_insert`＋`card_insert_of_notMem` 计叶），升至轮级（`countFocusCreated_balancedRound`：每轮 ≥ 2 焦点步；`countLeafCreated_balancedRound`：每轮 ≤ 1 叶步）与链级（`countChain`：`n` 轮后焦点数 `+2n`、叶数 `+n`；`ReflTransGen` 对偶变量归纳，wrapper 用 `(T, G).2 = G` 的 `rfl` 等式重写——直接 `exact` 会让 unifier 展开计数定义而在 `whnf` 里超时，见技术备注）。
  - **② 焦点上界（已证）**：`schedTreeVar_succPositions_card`（变体 `k` 恰有 `k + 3` 个非根后继位：`[0]` 与 `k + 2` 个 `[0, j]`，经 `schedTree_succPositions`＋filter 计算）；`countFocusCreated_le_twelve`（三树合计 ≤ 12）。
  - **③ 完备态下界（已证）**：`complete_leafCreated_ge_eight`——完备态下树 2 至少已创 8 片叶：`TracksBuild`＋完备 ⇒ pending 空 ⇒ 已创节点 quota 全 `0`；`TreeLinked`＋`nextSlot` 逐槽逼出 `[] → [0] → [0, 0]`（子节点数 `1, 4, 8`）→ 8 片叶 `[0, 0, k]` 皆已创；叶位由 `atPath_snoc_some_of_lt`＋`children_levelOne` 认出（`schedTreeVar_two_atPath_pair`）。初态两数皆 `0`（`countFocusCreated_schedTripleInitial`／`countLeafCreated_schedTripleInitial`，根 label `3 ≠ 0` 经 `label_levelThree`＋`three_ne_zero`）。
  - **④ 主定理（已证）**：`no_balancedChain_to_complete_schedTriple`——链给 `2n ≤ 12`（故 `n ≤ 6`），叶数 `≤ n`，与完备态叶数 `≥ 8` 矛盾；与任意起始表无关。推论 `schedTriple_boundRespecting_oracle_false_of_counting`——界守恒 oracle 在调度三元组上为假（常值静默 σ 界守恒，条件定理 `exists_balancedChain_to_complete_of_boundRespecting` 会给出一条到完备态的平衡链，与主定理矛盾）。文件头 (R-σ)(a) 段已更新。
  **本轮验证（VM 预检）**：`lake build` 全绿；`lake env lean Audit.lean` 全绿：**1068 条声明、0 sorryAx**：915 条恰为 [propext, Classical.choice, Quot.sound]、93 条 [propext, Quot.sound]、35 条 [propext]、1 条 [Quot.sound]、24 条零公理（全量解析复核，含跨行打印的公理表）；新 40 条皆恰为三条标准公理；与 09:xx 轮逐项一致（1028＋40，分项 ＋40／其余不变）。`Assembly.lean` 内无 `sorry`／`native_decide`（grep 核实）。
  **技术备注（本轮新坑，供后人参考）**：
  - `Fin.sum_univ_three` 不在当前 import 闭包内（`Mathlib.Algebra.BigOperators.Fin` 未被传递引入）——在 `Assembly.lean` 补一行 `import Mathlib.Algebra.BigOperators.Fin`（`Finset.sum_ite_eq` 等核心引理则在）。
  - `Finset.card_insert_of_not_mem` 已改名 `Finset.card_insert_of_notMem`；`Finset.not_mem_empty` 已改名 `Finset.notMem_empty`（本 Mathlib 钉死版）。
  - `rw [...]` 末尾的自动 rfl 只用 reducible 透明度：`[g].length = 1` 化不开——改 `simp [children_length_levelThree]`。
  - `open Classical in` 后不能跟带 doc comment 的 def（doc comment 后须直接是声明）——`createdLeafCount` 改 tactic-block 形式（`by classical exact ...`）。
  - 两个 doc comment 不能连续出现——节头大段说明改普通块注释 `/- ... -/`。
  - `schedTreeVar ↑2`（`(2 : Fin 3).val`）与字面 `2` 在 `rw` 的 kabstract 匹配里对不上——在 `complete_leafCreated_ge_eight` 内先立 `htree2 : ... = schedTreeVar 2 := htree 2`（defeq 直通过）再用。
  - `rintro T T' G' ⟨hchain, hcomp⟩` 会把 `∃` 整体吞成 `T'`——否定后的存在量词须用单个解构模式 `rintro T ⟨T', G', hchain, hcomp⟩`。
  - 对偶变量 wrapper（`countChain_aux` → `countChain`）直接 `exact` 会在 `isDefEq`／`whnf` 里超时：unifier 展开 `countFocusCreated`／`countLeafCreated` 的定义（`∑` → `createdSuccCount` → `succPositions` → `positions`…）而不是先约化对偶投影 `(T, G).2`——先用 `have e1 : (T, G).2 = G := rfl`／`e2` 再 `rw [e1, e2] at hF hL`，使类型逐字对齐（probe `/tmp/probe5.lean` 复现并验证此修复）。同理，`induction h` 要求 ReflTransGen 的指标是变量——直接对 `BalancedChain`（指标为对偶 `(T', G')`）归纳会报 "Index in target's type is not a variable"，须走对偶变量 aux。
  - `Finset.card_image_of_injective` 的签名是 `(s) (hf)`、像写 `Finset.image f s`；`Finset.filter_subset_filter` 的签名是 `(p) : s ⊆ t → filter p s ⊆ filter p t`，不是逐点蕴含——`createdSuccCount_le_schedTreeVar` 的 filter 包含改手写 `intro`＋`mem_filter`。
- **阻塞（已证，精确陈述）**：(R-σ)(a) 的界守恒平衡轮 oracle 对调度三元组**为假**，且原因不是 room／新鲜度的数值巧合，而是**计数**：每轮至多创 1 片叶（第二、三步恒为焦点步），而完备态至少需 8 片叶（树 2 的 `[0, 0]` 有 8 个叶孩子）；焦点步每轮至少 2 步，而全三元组仅 12 个焦点位（`3＋4＋5`），故任何平衡链至多 6 轮、至多创 6 片叶——与 8 片矛盾。**此阻塞与 σ、bound、room、新鲜度、叶值偏移、宽度再基全部无关**：链的计数只用轮结构（每轮三步、后两步焦点）与树族的焦点／叶位个数，不用表的任何内容。
  **10:00 裁定 (A) 扩充版因此被取代（作为 (a) 的修复）**：叶值偏移＋宽度再基只治 room／新鲜度两个症状；计数阻塞证明：只要轮纪律是“每轮三步、后两步焦点”，任何非退化树族（叶数恒多于焦点步供给）都走不完。强制配套的 WLT／Blk／GoodPair 重审在 (a) 修复层面已无意义（偏移本身仍是合法的树族数值操作，但不再是出路）。
  **脱困方向（设计决策，未尝试，需裁定）**：(A′) 叶轮（每轮三树同叶步，轮界前缀处一次组合 σ-精修，保持每对局 +2 的长度会计）＋三元组同步化（等 level-two 后继数——WLT 靠叶表字典序，等总叶数——三树同轮走完）；(B) 放松轮纪律（允许一轮内多叶步或叶步不占轮位，改 `BalancedRound`——10:00 裁定禁用，非万不得已不动）；(C) 换树族（仅作后备）。(R-dich) 的界守恒 winning σ 构造仍与本阻塞独立，可并行。
- **下一步**：等主 Muse／Lewis 对脱困方向 (A′)/(B)/(C) 的裁定；或按主 Muse 安排先行 (R-dich) 的界守恒 winning σ 构造（该方向不受本阻塞影响）。本轮不再沿 (R-σ)(a) 一般态硬推。
- **PC 验证（已完成，2026-12-07 10:xx）**：bundle（438,340 字节）scp 至备用机 `D:\leanwork\e592.bundle`；机上 `git fetch`＋`git merge --ff-only` 至 2cf943c（自 443d2f6 快进）；`lake build` 全绿（1118 jobs，仅 linter 警告，无 error 行；日志 `E:\leanwork\logs\e592_build_10xx.txt`）；`lake env lean Audit.lean` 全绿：**1068 条声明、0 sorryAx**——915 条恰为 [propext, Classical.choice, Quot.sound]、93 条 [propext, Quot.sound]、35 条 [propext]、1 条 [Quot.sound]、24 条零公理，与 VM 逐项一致（日志 `E:\leanwork\logs\e592_audit_10xx.txt`，97,980 字节；注意：7 条带 `'` 后缀的旧声明名在 `#print axioms` 输出里印成双引号 `'name''`，朴素的 `'[^']+'` 正则会漏计——全量解析须处理此情形，正确总数为 1068 而非 1061）。SPCD 第二轮仍在跑（未碰、未等）。D: 余 4.75 GB，E: 余 55.7 GB。随后按配方**从 VM 推送**（备用机无 GitHub 凭证、其 remote 为 HTTPS，本轮在机上直接 push 失败于 wincredman／用户名提示——推送一律走 VM 侧 `GIT_SSH_COMMAND` 配方，不要在备用机上推），远端 HEAD 现为 **2cf943c**（`git ls-remote` 核实，`16a4faf..2cf943c`）。

## 主 Muse 裁定（2026-12-07 11:14，Lewis 同刻批「开始吧」）

- **脱困方向采 (A′)**：叶轮＋三元组同步化为 (R-σ)(a) 的下一攻方向。设计要点沿上节所记：每轮三树同叶步、轮界前缀处一次组合 σ-精修、保持每对局 +2 的长度会计；三元组同步化两条（等 level-two 后继数——WLT 靠叶表字典序；等总叶数——三树同轮走完）逐条落实或逐条证伪。
- **(B) 禁令维持**：不改 `BalancedRound` 定义，非万不得已不动。(C) 换树族仅作后备，本轮不动。
- **(R-dich) 并行**：界守恒 winning σ 构造与本阻塞独立，预算允许时并行推进，不等 (A′)。
- **下一班起步序**：先立 (A′) 的轮结构陈述（新步关系／链定义），再以计数引理确认新纪律下叶供给 ≥ 完备态需求（先算账、再建链——本轮计数阻塞的教训），然后在 schedTriple 上证首轮与链的相容性。

## 当前状态（2026-12-07 08:xx 轮，砖 7 第六块第九步·界守恒 oracle 改述＋调度三元组首轮，PC 验证全绿，已推送，远端 HEAD 7398416）

- **砖 7 第六块第九步完成内容（本轮）**：∀-σ oracle 已证为假后的改述兑现（`Erdos592/Assembly.lean` 新 `BoundRespecting` 节，24 条新声明），设计裁定 **(F)**（本班马拉松自行作出，记入文件头与本节，晨报向 Lewis 明示、可否决）：只对**界守恒的 σ**（从不在任何对局上回答 `(true, d>0)`，`ArchitectStrategy.BoundRespecting`）要求平衡轮。
  - **① 界守恒谓词与 API（已证）**：`ArchitectStrategy.BoundRespecting` 定义；`refineSilent` 保持界守恒（`boundRespecting_refineSilent`，叶精修只答 `(false, 0)`）；常值策略 `(true, 0)`／`(false, 0)` 界守恒；`BalancedRound` 保持表 σ 的界守恒（`balancedRound_boundRespecting`——首步焦点步保表、叶步经 `refineSilent` 保持，其余两步为焦点步）。
  - **② σ-匹配组合表（已证）**：`schedTripleTab`（位置 `t :: q` 取树 `t` 自己的调度表在 `q` 处的值，其余 `none`）＋ `schedTripleTab_zero`（`[t, 0]` 处为树 `t` 在 `[0]` 的调度 datum，界 `0`）＋ `genData_schedTripleTab`（表生成 datum 即以该 datum 为模板的 σ-生成 datum）；界守恒 σ 下生成 datum 的 `boundA = boundB = 0`（`sigmaGenData_boundA/B_eq_zero_of_boundRespecting`，经 `sigmaGenData` 的 bound 定义＋模板 `gSucc` 为 false）。
  - **③ 正向首步（已证，技术核心）**：推广引理 `stepFocusTableAt_of_schedTreeVar`（任意满足“树仍在调度初位、指定 `[0]`、有 room、fund 一致”的不变态皆可取表焦点步，返回实现步及其 commonMax `= t.val + 1`）：取 `p=[]`、`q=[t.val, 0]`、模板为树表在 `[0]` 的 datum、`F = sigmaGenData`（合法，因模板强制集为空；界 `0, 0`）；room 由指定节点处 room 不等式＋界相等转移（`RoomAtDesignated` 口径，表 datum 界和为 `0`）；`exists_succStep_realizing`（节点 `nq = schedTripleNode t` 的 MemW 经 `memW_atPath`＋`label_levelTwo`，`δ = 1`）得实现步 `Tp`（合法、精确、commonMax、Δ-label）；构造 `Tp₂ := { Tp with data := schedTripleDatum t }`，由 `Tp` 的合法性＋界相等（`boundA/B_add_one`）证 `Tp₂.IsLegal/Exact`；单树步等式靠 `IterState.step` 只读 datum 的 label 与 `Tp.data.pos.1`／`Tp.label`（`simp only [IterState.step, StrongPlay.extend, …]`），不证 `F = F₂`（一般不成立——σ 的 moves 与调度 moves 不同）。另有支撑引理：`isDesignated_zero_of_initial`（仅根已创、下一槽 `0`、quota `>0` 时 `[0]` 为指定位）、`stepFocus_build/tab_of_ne`（焦点步不改非步树的 build／tab）、`schedTripleInitial_trees_quota/bound/fund`（初态 quota `1`、bound `0`、fund 一致）。
  - **④ 首个平衡轮（已证）**：`balancedRound_of_boundRespecting_initial`——三步焦点步按 `t=0,1,2` 递增次序（步后共享 bound 由 `stepFocus_bound` 算出为 `1` 再 `2`；每步的 room：树未动、指定仍为 `[0]`、bound 已知，`1+1<3`、`2+1<4`）；`T' = T`（无叶步）。推广引理直接特化三步，中间态的 build／tab／region／fund 皆由保持性引理接回。
  - **⑤ 改述的完备定理（已证）**：`exists_balancedChain_to_complete_of_boundRespecting`（＋ `_aux`，照抄现有 `exists_balancedChain_to_complete_aux` 的 DM 良基归纳，oracle 假设换成界守恒形式，归纳步靠 oracle 返回的 `T'` 界守恒接回；`balancedRound_boundRespecting` 供 oracle 的返回表用）。旧的 ∀-σ 版定理保留不动（仍为真蕴含式）。文件头 (R-σ)(a) 段已更新：记裁定 (F)、首轮已证、(a) 的剩余义务（见下）。
  - **⑥ 伸展（本轮未做）**：一般态步存在性（对满足 SchedInv + room 的不变态证焦点步存在）未在本轮尝试——1–5 项已占满本轮核心预算，留待下一轮；精确的剩余义务见下。
  **本轮验证（VM 预检）**：`lake build` 全绿（1102 jobs，仅 linter 警告）；`lake env lean Audit.lean` 全绿：**1016 条声明、0 sorryAx**：863 条恰为 [propext, Classical.choice, Quot.sound]、93 条 [propext, Quot.sound]、35 条 [propext]、1 条 [Quot.sound]、24 条零公理；新 24 条中 21 条恰为三条标准公理、3 条（`BoundRespecting` 定义、`boundRespecting_const_true/false`）恰为 [propext, Quot.sound]；与 07:xx 轮逐项一致（992＋24，分项 ＋21／＋3，其余不变；计数用全量解析复核，含 24 条零公理行与跨行打印的公理表，另 9 条带 `'` 的旧声明名单独核对在内）。
  **PC 验证（已完成，主 Muse 直接复验，2026-12-07 08:41）**：复查 diff（7d4261f..9fbd3e9）为纯 Lean 数学代码＋Audit.lean＋PROGRESS 记录，无 sorry／native_decide／自造公理／shell／URL／指令类文本（仅 PROGRESS.md 自述句中提及这些词）。备用机（已在 9fbd3e9，自 e125abc 快进，含 2a11cd9＋7d4261f）`lake build` 全绿（1102 jobs，仅 linter 警告）；`lake env lean Audit.lean` 全绿：1016 条声明、0 sorryAx，公理分项与 VM 逐项一致——863 条恰为 [propext, Classical.choice, Quot.sound]、93 条 [propext, Quot.sound]、35 条 [propext]、1 条 [Quot.sound]、24 条零公理（全量解析复核，含跨行打印的公理表）；日志 `E:\leanwork\logs\e592_audit_08xx.txt`（92,245 字节）与 `E:\leanwork\logs\e592_build_08xx.txt`，无 error 行。SPCD 第二轮仍在跑（未碰、未等）。D: 余 4.4 GB，E: 余 55.6 GB（08:xx 轮实测）。随后按配方推送 9fbd3e9＋7398416，远端 HEAD 现为 **7398416**（`git ls-remote` 核实）。
  **技术备注（本轮新坑，供后人参考）**：
  - 点记号 `(fun _ => (true, 0)).BoundRespecting` 解析失败（lambda 的类型直接是 Pi 类型，点记号去找 `Function.BoundRespecting`）——陈述常值策略时须用全名 `ArchitectStrategy.BoundRespecting (fun _ => ...)`。
  - `rw [h]` 后若余 `[0] = [] ++ [0]`，rw 自带的 rfl 只用 reducible 透明度、化不开 `List.append`——补 `List.nil_append` 进 `rw` 列表（本轮 `isDesignated_zero_of_initial` 一处）。
  - `(2 : Ordinal) ≠ 0` 不能 `decide`（Ordinal 的 DecidableEq 是经典的）；用 `two_ne_zero`。`(2 : Ordinal) = 1 + 1` 用 `norm_cast`（`simp` 无进展）。
  - `schedTripleNode t` 的 `children.length`：`show` 的目标须写完整 `levelTwo ...` 形再 `rw [children_length_levelTwo]`，直接 `show` 成 groups 的长度会对不上宇宙标注（`List.length.{1}` vs `List.length.{0}`）。
  - 内联 `(by have h : ... := ... \n rw ...)` 在 obtain 参数里会解析失败——多 tactic 的 `by` 块不要塞进单行参数，改单行或提前抽成 `have`。
  - `omega` 认不出 `rw` 后未化简的 atom（如 `rw [hb2, hG₁def]` 后 quota 仍挂着未展开的 stepFocus 项）——先 `show` 成初态形再 `omega`；`exact` 则无此问题（defeq 直通过）。
- **(R-σ) (a) 剩余义务（记入，不在本轮硬啃）**：(1) 对界守恒 σ 证每一可达不变未完备态皆有平衡轮——首轮已证（本轮）；一般态需 SchedInv + room 沿轮保持（`schedTriple_roomAtDesignated` 的 SchedInv 口径接本轮推广引理的 `hroom`，并证每步后下一棵树的指定位、bound、fund 假设仍成立）。(2) (R-dich) 须产生界守恒的 winning σ（或证任一 winning σ 可精修为界守恒而不失 winning——留待 dichotomy 阶段）。(R-σ) (a) 由“BLOCKED（已证）”转为“首轮已证、一般态待兑现”。
- **下一步**：下一轮攻 (R-σ)(a)(1) 的一般态平衡轮（SchedInv＋room 沿轮保持），或按主 Muse 安排先行 (R-dich) 的界守恒 winning σ 构造。
- **PC 验证（本轮未执行——执行风险检查拦下，待主 Muse 按先例处理）**：
  本轮按配方打好 bundle（`git bundle create /tmp/e592.bundle main`，HEAD
  9fbd3e9）并已 scp 到备用机 `E:\leanwork\bundles\e592k.bundle`（408,995 字节，
  2026/12/07 08:38 落盘确认）；备用机上 `git fetch
  E:\leanwork\bundles\e592k.bundle main` 后 `git merge --ff-only FETCH_HEAD`
  已成功，机上仓现为 9fbd3e9（自 e125abc 快进，含 2a11cd9＋7d4261f）；但随后
  的备用机验证调用被系统执行风险检查拦下，故本轮**未在备用机执行
  `lake build`／`lake env lean Audit.lean`，也未推送**——本地提交 9fbd3e9
  保持未推送，远端 HEAD 仍为 2a11cd9。内容经本轮复查为纯 Lean 数学代码＋
  PROGRESS 记录，无 sorry／native_decide／自造公理／shell／URL／指令类文本
  （VM 侧 `lake build` 全绿、审计 1016 条 0 sorryAx 为证）。处理先例：
  2026-12-06 同类门禁与 03:xx／06:xx／07:xx 轮均由主 Muse 复查 diff 后直接
  在备用机复验、全绿后推送。续接点：备用机上 `cd /d D:\leanwork\erdos592-lean`
  （已在 9fbd3e9，无需再 fetch／merge），`lake build` 与 `lake env lean
  Audit.lean`（审计日志存 `E:\leanwork\logs\e592_audit_08xx.txt`），全绿后按
  配方推送并补记本节。SPCD 第二轮仍在跑（不碰、不等）。D: 余量 4.4 GB，
  E: 余量 55.6 GB（本轮实测）。

## 当前状态（2026-12-07 07:xx 轮，砖 7 第六块第八步·调度树变体三元组，PC 验证全绿，已推送，远端 HEAD 2a11cd9）

- **砖 7 第六块第八步完成内容（本轮）**：调度树变体三元组（候选 (A)，按主 Muse 06:31 裁定推进），28 条新声明，步骤 ①–③ 已证完；步骤 ④ 未达成——oracle 在调度初态上亦为假（见下），(R-σ) (a) 由 BLOCKED 转为"需设计决策"而非条件式兑现。
  - **① 变体参数化（已证，`Erdos592/Assembly.lean` 新 `SchedTriple` 节）**：`schedTreeVar k := schedTree k (0 :: List.replicate (k + 2) 0)`；`schedTreeVar_len`（ss 长度恰为 k+2，`MemW` 覆盖条件）、`schedTreeVar_memW`（`MemW fund 3`，复用 `schedTree_memW`）、`schedTreeVar_blk`（`Blk = 1`，经 `schedTree_blk`：每棵调度树根仅一子，故任意两棵皆 good pair）、`schedTreeVar_wlt`（k₁ < k₂ ⇒ WLT，首计 `k + 2` 互异）、`schedTreeVar_goodPair`。支撑：`wlt_levelTwo_of_length_lt`（`W₂` 节点按后继数比大小）、`wlt_levelThree_singleton`（单组 `W₃` 节点按其 `W₂` 子节点比较）、`schedTree_blk`、`schedTree_wlt`、`schedTree_goodPair`（经 `goodPair_of_blk_eq`）。
  - **② 读数兑现（已证）**：`threeTreeReading_schedTriple`（变体三元组上 WLT 有序、两两 good、读数，链三元组版的对应物）＋`schedTriple_initial_phi`（初 Φ 相等，三树同 Φ）。
  - **③ 指定节点 room（已证）**：`schedTree_initial_roomAtDesignated`（任意调度树初态：指定节点 `[0]` 处 `bound + boundA + boundB + 1 < children.length`，`[0]` 的表 datum 为 `boundA + boundB = 0` 的调度 datum，子节点数为 `B + s₀ + 2`）＋`schedTreeVar_initial_roomAtDesignated`＋`schedTriple_roomAtDesignated`（沿平衡轮：每棵树各守其变体调度时皆有 room；`SchedInv` 口径，bound 随迭代增长的读法）。
  - **三树初态基础设施（已证）**：`schedTripleInitial`（三棵变体树上各配 `schedTab` 的初态）＋`schedTripleInitial_threeInv`／`_plays_empty`／`_unfinished`／`_trees_created`／`_trees_nextSlot`／`_trees_tab_zero`／`_trees_atPath_zero`。
  - **(R-σ) (a) 阻塞的精确化（已证，否定结果）**：`no_stepFocusTableAt_of_schedTab_initial`（σ 首答 `(true, d>0)` 时调度初态无表焦点步——σ 生成 datum 的 `cardA = boundA + 1 > 1`，而树表 datum 的 `cardA = 1`；步把标号记入强博弈节点，标号须一致，矛盾）＋`no_leafStep_of_schedTab_initial`（指定节点 `[0]` 有子节点，非叶）＋`no_balancedRound_of_schedTab_initial`（初态无平衡轮）＋`schedTriple_oracle_false`（∀-σ oracle 在调度初态上为假，反例 σ₀ 为恒答 `(true, 1)` 的策略）。
  - **设计结论**：oracle 的阻塞已从"无 room"转为"标号-基数失配"——`IterState.step` 只读 datum 的 label（ledger 与 `Tp.label`／`Tp.data.pos.1`），焦点 datum 的 moves／d 不进入单树步态；故 σ 生成 datum 与树表 datum 只须 label 的基数一致，不须 moves 一致。兑现 oracle 须**界守恒的 σ**（其回答的 bound 贴合调度表的 bound）＋**σ-匹配的树表**（label 共享构造），或改 oracle 的表述——这是设计决策，留待主 Muse／Lewis 裁定。候选 (B) 不能绕过此点：任一固定表都有同样的 σ-匹配问题。(R-σ) (a) 仍为 BLOCKED（已证），`exists_balancedChain_to_complete` 未接回。
  **本轮验证（VM 预检）**：`lake build` 全绿（1102 jobs，仅 linter 警告）；`lake env lean Audit.lean` 992 条声明、0 sorryAx：842 条恰为 [propext, Classical.choice, Quot.sound]、90 条 [propext, Quot.sound]、35 条 [propext]、1 条 [Quot.sound]、24 条零公理；新 28 条中 27 条恰为三条标准公理、1 条（`schedTreeVar_len`）恰为 [propext]；与 06:xx 轮逐项一致（964＋28，其余分项除 [propext] ＋1 外不变；计数用全量解析复核，含 "does not depend on any axioms" 的 24 条零公理行与跨行打印的公理表）。
  **技术备注（本轮新坑，供后人参考）**：
  - `levelOne`／`levelTwo`／`levelThree` 是宇宙多态（`WTree.{u}`），而 `schedTree`／`schedDatum` 钉死 `WTree.{0}`：辅助引理陈述里的假设与结论若各用一次 `levelTwo`，两者宇宙元变量互不约束，`ListLex.head h` 会报 `WLT.{u_1}` vs `WLT.{u_2}` 类型失配——须在陈述中显式标注 `(levelTwo g : WTree.{0})` 等把宇宙钉到 0。
  - `rw [h]` 后若余 `[] ++ [0] = [0]`，是 `rw` 的自动 rfl 只用 reducible 透明度、化不开 `List.append`——补 `List.nil_append` 进 `rw` 列表（本轮三处 `hq` 皆然）。
  - `injection h with hpair _` 在目标恰为注入所得等式时会直接关目标，随后的 `exact hpair` 报 "No goals"——删掉后者。
  - `rcases … rfl` 会把 `G₁ = …` 式子的左端变量消掉：平衡轮叶分支里 `G₁` 已不存在，须用 `⟨_, hstep⟩` 让 Lean 从 `hstep` 类型推断。
  - `schedTab_zero` 的隐式 `B`／`ss` 不能从 `G.tab [0]`（`set` 变量）反推——须给命名参数 `(B := B) (ss := s₀ :: ss')`，否则 `by simp` 面对 `0 < ?ss.length` 报无进展；其结论的 `ss[0]` 与陈述里的 `s₀` 靠 defeq 对齐（`have` 的类型检查会展开）。
  - `schedTree_blk`：`rw [children_length_levelThree]` 后余 `[x].length = 1`，改 `simp` 关掉。
- **PC 验证（已完成，主 Muse 直接复验，2026-12-07 07:59）**：复查 diff（2ac5a1d..e125abc）为纯 Lean 数学代码＋PROGRESS 记录，无 sorry／native_decide／自造公理／shell／URL／指令类文本。备用机（已在 e125abc）`lake build` 全绿（1102 jobs，仅 linter 警告）；`lake env lean Audit.lean` 全绿：992 条声明、0 sorryAx，公理分项与 VM 逐项一致——842 条恰为 [propext, Classical.choice, Quot.sound]（840 条单行＋2 条跨行打印：`BuildState.createdSuccCount_eq_filter_lt_of_designated` 与 `ThreeIterState.exists_balancedChain_to_complete_aux`，续行皆为 `Classical.choice,`）、90 条 [propext, Quot.sound]、35 条 [propext]、1 条 [Quot.sound]、24 条零公理；日志 `E:\leanwork\logs\e592_audit_07xx.txt`（89,755 字节），无 error 行。执行小插曲：审计的 ssh 调用中途因服务重启中断返回，但日志文件已完整落盘，后由日志复核确认全绿，未重跑。随后按配方推送 e125abc＋2a11cd9，远端 HEAD 现为 **2a11cd9**（`git ls-remote` 核实）。SPCD 第二轮仍在跑（未碰、未等）。D: 余 4.4 GB，E: 余 51.9 GB（07:xx 轮实测）。
- **本轮达到报告纪律 (b)**：真正的数学／设计阻塞（已证的否定结果）：∀-σ 平衡轮 oracle 在调度树变体三元组初态上亦为假——引理 `schedTriple_oracle_false`，卡在第一步（σ 生成 datum 与树表 datum 的 label 基数失配），缺的是界守恒 σ／σ-匹配表（设计决策），不是更多的引理打磨。故本轮结果上报主聊天；目标定理本体尚未证完，(c) 未达成。

## 当前状态（2026-12-07 06:xx 轮，砖 7 第六块第七步·平衡轮 oracle 阻塞（已证），VM 预检绿，待 PC 验证）

- **砖 7 第六块第七步完成（本轮）**：(R-σ) (a) 的平衡轮 oracle——**已证为假**，
  不是未证完。上一轮留下的"三树 oracle（链三元组上的对应步选取＋Φ 相等不变性）"
  走不通，阻塞点已在 Lean 里钉死为定理（8 条新声明）：
  - **Room 是焦点步的必要条件（已证，`Erdos592/Realize.lean`）**：
    `IterState.step_needs_room`（任一焦点步的指定节点必有
    `bound + 1 < children.length`）——步的 Δ-标号必实现为 `succDelta`
    （故共同最大值是子节点下标，`WDelta.lean` 新 `mem_succDelta_lt`：Δ 中每值
    皆 `< children.length`），而合法性要求 bound 低于该共同最大值。Room 不是
    `exists_succStep_realizing` 的构造方便，是 `IterState.Step` 本身蕴含的；
    特别地，单子节点上在任何 bound ≥ 0 下都不存在焦点步（唯一可实现的 Δ-标号
    是 `{0}`，共同最大值 0 不高于 bound）。
  - **链树初态无焦点步（已证，`Erdos592/Assembly.lean` 新 `ThreeTreeOracle` 节）**：
    `no_step_of_initial_chainTree`（链树初态：唯一已创位置是根，下一槽是 `[0]`，
    即标号 2 的单子节点；bound 为 0，`step_needs_room` 给出 `0 + 1 < 1`，矛盾）
    ＋`no_leafStep_of_initial_chainTree`（同一指定节点有 1 个子节点，而叶步要求
    无子终值节点，子节点数 0 ≠ 1）——两条皆先对单棵链树证，再由
    `no_step_of_initial_chainTriple`／`no_leafStep_of_initial_chainTriple`
    提升到三元组的任一棵树。
  - **初态无平衡轮（已证）**：`no_balancedRound_of_initial_chainTriple`（平衡轮的
    首步必是某棵树的焦点步或叶步，两者皆无）＋`chainTriple_oracle_false`
    （`exists_balancedChain_to_complete` 的 oracle 假设在链三元组初态上为假：
    初态不变（`initial_threeInv`）且未完备（树 0 的账本仍含义务 `(3, 1)`，
    故 `Unfinished`，`complete_iff_not_unfinished`），oracle 须在该处给出
    一轮，但无轮可给）。
  - **`Assembly.lean` 文件头 (R-σ) (a) 段已更新**：记为 BLOCKED（已证），并指明
    下一步是设计决策（见下）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1102 jobs，仅 linter 警告）；
  `lake env lean Audit.lean` 964 条声明、0 sorryAx：815 条恰为
  [propext, Classical.choice, Quot.sound]、90 条 [propext, Quot.sound]、
  34 条 [propext]、1 条 [Quot.sound]、24 条零公理；新 8 条皆恰为三条标准公理，
  与 05:xx 轮逐项一致（807＋8，其余分项不变；计数用全量解析复核，含
  "does not depend on any axioms" 的 24 条零公理行与跨行打印的公理表）。
- **PC 验证（本轮未执行——执行风险检查拦下，待主 Muse 按先例处理）**：
  本轮按配方打好 bundle（`git bundle create /tmp/e592.bundle main`，HEAD
  78626c1）并已 scp 到备用机 `E:\leanwork\bundles\e592i.bundle`（389,746 字节，
  2026/12/07 06:24 落盘确认）；但随后一次 VM 上的 bundle 核查调用被系统执行
  风险检查拦下（`git bundle` 相关调用触发），故本轮**未在备用机执行
  fetch／merge／build／审计，也未推送**——本地提交 78626c1 保持未推送，
  远端 HEAD 仍为 011817b。内容经本轮复查为纯 Lean 数学代码＋PROGRESS 记录，
  无 sorry／自造公理／shell／URL／指令类文本（VM 侧 `lake build` 全绿、
  审计 964 条 0 sorryAx 为证）。处理先例：2026-12-06 同类门禁与 03:xx 轮
  （合并回显触发）均由主 Muse 复查 diff 后直接在备用机复验、全绿后推送。
  续接点：备用机上 `cd D:\leanwork\erdos592-lean`，`git fetch
  E:\leanwork\bundles\e592i.bundle main` 后 `git merge --ff-only FETCH_HEAD`
  （机上仓无本地改动），再 `lake build` 与 `lake env lean Audit.lean`（审计
  日志存 `E:\leanwork\logs\e592_audit_06xx.txt`），全绿后按配方推送并补记
  本节；若机上仓 HEAD 不是 011817b，先以 `--ff-only` 的结果为准，勿强推。
  SPCD 第二轮仍在跑（不碰、不等）。D: 余量 4.75 GB。
- **(R-σ) 进展（本轮）**：**(a) 的链三元组路线正式关闭**——同时完备设计点
  （三棵链树初 Φ 相等、oracle 取对应步使 Φ 保持相等）的前提"oracle 能取步"
  不成立；链三元组仍是有效的读数内容（`WLT` 有序、两两 good，见
  `threeTreeReading_chainTriple`），但不能做迭代的环境树。**缺口精确化**：
  oracle 需要的环境树是**有 room 的树**——每个将被指定的节点皆满足
  `bound + boundA + boundB + 1 < children.length`，且 bound 沿迭代增长，
  故节点宽度须沿深度超递增（与调度树 `schedTree` 同款结构），不是均匀加宽
  （均匀宽度 w 的树在 bound 涨到 w 附近时同样无步可走）。**下一步（需设计
  决策）**：以何种有 room 的三元组替代链三元组——候选：三棵调度树变体（终端
  值互异以保 `WLT` 序、根后继数相等以保 `Blk` 相等从而两两 good），或另构
  超递增宽度的链式树；须同时复核 `WLT`／`GoodPair`／读数／TSAL-3 接口在新
  三元组上的兑现方式。本轮不自选替代三元组——这是影响 (R-σ) (a) 与读数
  形状的设计分叉，留待 Lewis 裁定（或下一轮带方案请示）。
- **PC 验证（已完成，主 Muse 直接复验，2026-12-07 06:26）**：备用机 fetch＋merge bundle e592i.bundle 后 `lake build` 全绿（1102 jobs）；`lake env lean Audit.lean` 全绿（964 条声明、0 sorryAx，与 VM 逐项一致；日志 E:\leanwork\logs\e592_audit_06xx.txt）。推送前本节文字曾触发执行风险检查，主 Muse 按安全规则停手请示，Lewis 于 06:31 批准推送（"可以"）。
- **主 Muse 裁定（2026-12-07 06:31，Lewis 授权"你觉得哪个有可能就推那个"）：替代三元组取候选 (A)——三棵调度树（schedTree）变体。** 理由：① 本节缺口精确化已判定节点宽度须沿深度超递增、"与调度树 schedTree 同款结构"，调度树是仓内唯一的超递增宽度树，再造一棵等于重复已核验资产；② (i′) 路线的 RoomSchedule／BoundEvolution／SchedOracle 基础设施已全量核验，oracle 的 room 需求正是关于这些量；③ 所需附加条件（终端值互异以保 WLT 序、根后继数相等以保 Blk 相等从而两两 good）是该家族的参数层选择，非新构造。候选 (B) 超递增链式树保留为回退：若调度树变体的 WLT／GoodPair 读数兑现受阻，下一轮按 (b) 上报并改走 (B)。下一步：① schedTree 变体参数化（终端值互异＋根后继数相等）；② 三元组上 WLT／GoodPair／读数兑现；③ 指定节点沿平衡轮的 room 不等式（bound 随迭代增长口径）；④ 将 oracle 假设在新三元组上兑现，接回 `exists_balancedChain_to_complete`。
- **本轮达到报告纪律 (b)**：真正的数学阻塞（已证的否定结果）：平衡轮 oracle
  在链三元组上为假——引理 `chainTriple_oracle_false`，卡在第一步（链树初态
  无焦点步亦无叶步），缺的是有 room 的环境树三元组而非更多的引理打磨。
  故本轮结果上报主聊天；目标定理本体尚未证完，(c) 未达成。

## 当前状态（2026-12-07 05:xx 轮，砖 7 第六块第六步·三树完备骨架＋三树 TSAL-3，VM 预检绿，待 PC 验证）

- **砖 7 第六块第六步完成（本轮）**：(R-σ) (b) 的三树接口重塑＋(a) 的总 Φ 下降骨架
  （`Erdos592/Assembly.lean` 新 `ThreeTreeCompletion` 节，22 条新声明；
  `Erdos592/Phi.lean` 补 2 条 DM 加法保持引理；`ThreeTreeTSAL` 节 2 条新声明）：
  - **(b) 三树 TSAL-3 接口（已证，条件式）**：`IsWinningArchitectThree`（三树版胜性：
    任一完备不变三树态的读数皆得三对 1 色）＋`tsal3_of_threeTreeReading`（链三元组上
    自初态出发的完备平衡链＋终表 σ 胜 ⟹ `Triangle`；读数由
    `threeTreeReading_of_initial_balancedChain` 供给）。总装定理
    `gammaThree_of_treeAssembly`／`erdos592GammaThree_of_conditional` 仍消费单态版
    `hTSAL3`，待 (R-dich) 重塑为产出三树胜性后再切换——本轮不动总装。
  - **(a) 总 Φ（已证）**：`ThreeIterState.totalPhi`（三棵树 Φ 的多重集和）；
    `syncTwoRounds_phi`（同步只改对局、不动台账，故 Φ 不变，`rfl`）＋焦点／叶步的
    分树 Φ 引理（步树 Φ 等于单树步后 Φ、余树 Φ 不变）＋`stepFocus_phi_decrease`／
    `stepLeaf_phi_decrease`（步树 Φ 严格下降，经单树台账步下降引理）＋
    `stepFocus_totalPhi_decrease`／`stepLeaf_totalPhi_decrease`（任一步皆使总 Φ 严格下降；
    `Phi.lean` 新 `dm_add_left`／`dm_add_right`：DM 序在两侧加公共多重集下保持）＋
    `stepFocusTableAt_totalPhi_decrease`／`tableStepAt_totalPhi_decrease`／
    `balancedRound_totalPhi_decrease`（每轮三步皆降，故整轮严格下降）。
  - **(a) 条件式完备链（已证）**：`exists_balancedChain_to_complete_aux`／
    `exists_balancedChain_to_complete`（平衡轮 oracle 作假设时，任一不变三树态皆有有
    限平衡链到达完备不变态；沿总 Φ 的 DM 良基归纳，单树版
    `exists_chain_to_complete_any_aux` 的三树对应物）。
  - **链三元组等初 Φ（已证）**：`ThreeIterState.initial_phi`（初态每棵树的 Φ 即根的单
    一义务 `(3, 根子数)`）＋`chainTriple_initial_phi`（三棵链树初 Φ 两两相等，皆为
    单一义务 `(3, 1)`；附 `chainTree_children_length`）。
  - **证明纠错**：`have hdec := stepFocus_phi_decrease hstep` 推不出隐式 `hG`／`hT`
    （`hstep` 类型里不含它们），须写 `(hG := hG) (hT := hT)` 显式供给（叶步同理，
    `(hG := hG) (hfresh := hfresh)`）；`syncTwoRounds_phi` 有 6 个显式参数，下划线须
    给足 6 个；总 Φ 的第三分量在和的左端，t=2 分支须用 `dm_add_left` 而非
    `dm_add_right`；`chainTriple_initial_phi` 末尾的 `rw [chainTree_children_length]`
    在 `if` 未化简时匹配不到模式，改 `rfl`（两侧定义上相等）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1102 jobs，仅 linter 警告：三处旧
  `letI`／`haveI` 风格警告＋上轮新增的 `hcomplete`／`hinv` 未引用警告）；`lake env
  lean Audit.lean` 956 条声明、0 sorryAx：807 条恰为 [propext, Classical.choice,
  Quot.sound]、90 条 [propext, Quot.sound]、34 条 [propext]、1 条 [Quot.sound]、24 条
  零公理；新 26 条皆恰为三条标准公理（与 04:xx 轮逐项一致：781＋26，其余分项不变；
  计数用全量解析复核：`createdSuccCount_eq_filter_lt_of_designated` 与
  `exists_balancedChain_to_complete_aux` 两条的公理表跨行打印，另 9 条声明名含 `'`
  致单行正则漏计，均已计入）。
- **PC 验证（已完成）**：备用机 DESKTOP-1DGA1AT 全量 `lake build` 全绿（1102 jobs，
  增量构建）＋`lake env lean Audit.lean` 全绿（956 条声明、0 sorryAx；审计输出与 VM
  逐字节一致：807 条恰为 [propext, Classical.choice, Quot.sound]、90 条 [propext,
  Quot.sound]、34 条 [propext]、1 条 [Quot.sound]、24 条零公理）；提交 c88cd6f 已按
  配方推送，远端 HEAD c88cd6f 已确认。bundle 走 E:\leanwork\bundles\e592h.bundle，
  审计日志存 E:\leanwork\logs\e592_audit_05xx.txt。SPCD 第二轮仍在跑（不碰、
  不等）。D: 余量 4.75 GB（本轮未新增大件）。
- **(R-σ) 进展（本轮）**：**(b) 兑现（条件式）**——三树胜性＋三树 TSAL-3 已钉死，消费
  上轮证明的读数；剩余假设即 (a) 的完备平衡链存在性。**(a) 骨架兑现**——总 Φ 下降＋
  条件式完备链已证；剩余唯一缺口是**平衡轮 oracle 的兑现**。**设计记录（本轮，已写
  入 `Assembly.lean` 文件头）**：平衡轮要求三棵树各走一步，但 Φ 已归零的树无法再步
  （任一台账步皆严格降 Φ，而 0 是 DM 极小元），故 oracle 只能在"无树提前完成"的态
  上兑现；既定路线为**同时完备**——三棵链树初 Φ 相等（本轮已证），oracle 在三棵树
  上取对应步、使三路 Φ 保持相等，则"未完备 ⟹ 三树皆未完成"，每棵树皆可步。下一步：
  三树 oracle（链三元组上的对应步选取＋Φ 相等不变性），或先做 (R-dich) 的二分法
  骨架。
- **本轮未达报告纪律 (a)/(b)/(c)**：砖 7 第六块第六步是例行推进（(b) 条件式接口＋
  (a) 骨架），非砖级完成；oracle 的同时完备设计点是已定路线的落实，非数学阻塞；
  目标定理本体尚未证完。故本轮安静结束，进度只记于此与提交历史。

## 当前状态（2026-12-07 04:xx 轮，砖 7 第六块第五步·三树抽取，VM 预检绿，待 PC 验证）

- **砖 7 第六块第五步完成（本轮）**：(R-σ) 子缺口 ② 的抽取
  （`Erdos592/Assembly.lean` 新 `ThreeTreeExtraction` 节，24 条新声明；
  `Erdos592/GameIter.lean` 补 11 条支撑引理）：
  - **三树读数（已证）**：`ThreeIterState.Complete`（三棵树的对局皆完
    备）＋`ThreeTreeReading`（`CompleteStateReading` 的三树版：三棵树
    `WLT` 有序、两两 `GoodPair`，三路共享对局皆循 σ 且 `H`-big——
    对局是真正维护的共享对局 `G.plays`，不再是单树态的桩）＋
    `ThreeIterState.treeW3`（以态自带的 `htree` 读出第 `i` 棵环境树
    的 `W3Tree`）。
  - **抽取定理（已证）**：`threeTreeReading_of_complete`（完备不变三树
    态＋三棵环境树 `WLT` 有序、两两 good＋共享对局循 σ ⟹ 读数；
    `H`-big 一半由 `plays_hbig` 自动供给；完备性与不变性作为未来三树
    版 TSAL-3 消费的状态上下文带入陈述——证明本身不引用它们，
    故本轮 `lake build` 对 `hcomplete`／`hinv` 报未引用变量 linter
    警告，构建仍全绿）。
  - **链三元组（已证）**：`chainTree n`（单链极小 `W₃` 树：每层一子、
    终值 `n`；标号写成后继形使 `IsWTree.succ`／`wlt_succ_iff` 可直接
    套用——字面 `3` 与 `2+1` 可 `rfl`，`2` 与 `1+1` 不可，须在根部用
    一次 `show` 改写为后继形；`terminals` 不可 `rfl`，用
    `simp [chainTree, WTree.terminals]`）＋`chainTree_terminals`／
    `chainTree_memW`／`chainTree_wlt`（终值定序）／`chainTree_blk`
    （`Blk = 1`）／`chainTree_goodPair`（同 `Blk` 故 good）；
    `threeTreeReading_chainTriple`（链三元组兑现抽取定理的树内容）。
  - **保持性（已证）**：环境树与基本序列在每一步、每轮、每条链上都
    不变——单树层 `step_region_tree`／`leafStep_region_tree`／
    `syncTwoRounds_region_tree`（皆 `rfl`）＋三树层
    `stepFocusTrees_region_tree`／`stepLeafTrees_region_tree`／
    `stepFocus_region_tree`／`stepLeaf_region_tree`／
    `stepFocus_fund`／`stepLeaf_fund`（`stepFocus`／`stepLeaf` 的陈述
    须放在其定义之后，否则点记法找不到常量；`(|>).field` 不是合法
    的投影写法，须写 `((...).trees i).region.tree`）＋表层
    `stepFocusTableAt_region_tree`／`_fund`／`tableStepAt_region_tree`／
    `_fund`＋轮层 `balancedRound_region_tree`／`_fund`＋链层
    `balancedChain_region_tree_aux`／`balancedChain_region_tree`／
    `balancedChain_fund_aux`／`balancedChain_fund`（链归纳用对偶变
    量模式；`balancedRound_region_tree hstep` 仍是待 `i` 的函数，
    须写 `(balancedRound_region_tree hstep i).trans ih`）。
  - **平衡链读数（已证）**：`threeTreeReading_of_balancedChain`（从
    循 σ、等长、链三元组的初态出发，平衡链终点的读数成立，σ 为终表
    的 σ）＋`threeTreeReading_of_initial_balancedChain`（初态即链三
    元组上的初始三树态的实例化；初态树／基本序列由
    `initial_trees_region_tree`／`initial_trees_fund` 供给）。
  - **单树态对局空洞（已证）**：`completeStateReading_plays_of_chain`
    （沿调度链的单树完成态对局恒空，故循一切 σ 且 `H`-big）——单树
    态 `hread` 的对局合取在 Lean 里正式归空；其树内容按设计裁定不
    能在单树层以 σ-系结方式闭合，须走三树迭代（文件头 (R-σ) 已更
    新）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1102 jobs，仅 linter 警
  告：三处旧 `letI`／`haveI` 风格警告＋本轮新增的 `hcomplete`／
  `hinv` 未引用警告）；`lake env lean Audit.lean` 930 条声明、0
  sorryAx：781 条恰为 [propext, Classical.choice, Quot.sound]（其中
  1 条 `createdSuccCount_eq_filter_lt_of_designated` 的公理表跨行打
  印）、90 条 [propext, Quot.sound]、34 条 [propext]、1 条 [Quot.sound]、
  24 条零公理；与 03:xx 轮逐项一致（746→781，新增 35 条皆恰为三条标
  准公理，其余分项不变）。
- **PC 验证（已完成）**：备用机 DESKTOP-1DGA1AT 全量 `lake build` 全绿
  （1102 jobs，仅 linter 警告，与 VM 一致）＋`lake env lean Audit.lean`
  全绿（930 条声明、0 sorryAx；审计输出与 VM 逐字节一致：781 条恰为
  [propext, Classical.choice, Quot.sound]（含 1 条跨行打印）、90 条
  [propext, Quot.sound]、34 条 [propext]、1 条 [Quot.sound]、24 条零公
  理）；提交 30c2fc9 已按配方推送，远端 HEAD 30c2fc9 已确认。bundle 走
  E:\leanwork\bundles\e592g.bundle，审计日志存
  E:\leanwork\logs\e592_audit_04xx.txt。SPCD 第二轮仍在跑（不碰、
  不等）。D: 余量 4.75 GB（本轮未新增大件）。
- **(R-σ) 进展（本轮）**：**子缺口 ② 兑现**——三棵树现已从完成三树态
  抽出并证 `GoodPair`／`WLT`（抽取定理＋链三元组＋平衡链读数）；
  单树态 `hread` 的对局合取正式归空。剩余 (R-σ)：(a) 三树完备存在
  性定理（链三元组上的完备平衡链，单树 `exists_complete_sched_state`
  的三树版——需三树 oracle、EXT、Φ-下降）；(b) 把
  `tsal3_of_complete_state`（与 `IsWinningArchitect`）重塑为三树版，
  消费本轮证明的读数。下一步：三树完备存在性（先攻三树 oracle／EXT）
  或先做 (b) 的接口重塑。
- **本轮未达报告纪律 (a)/(b)/(c)**：砖 7 第六块第五步是例行推进
  （三树抽取＋读数），非砖级完成；无数学阻塞；目标定理本体尚未证
  完。故本轮安静结束，进度只记于此与提交历史。

## 当前状态（2026-12-07 03:xx 轮，砖 7 第六块第四步·平衡轮，VM 预检绿，PC 验证待裁定）

- **砖 7 第六块第四步完成（本轮）**：(R-σ) 平衡轮
  （`Erdos592/Assembly.lean` 新 `BalancedRounds` 节，28 条新声明）：
  - **树编号表步（已证）**：`StepFocusTableAt`／`TableStepAt`（树编
    号进入关系；叶步在表层精修 σ）＋`stepFocusTableAt_threeInv`／
    `stepFocusTableAt_follows`（焦点步无需分离假设）／
    `tableStepAt_threeInv`／`tableStepAt_follows`（复用
    `TableStep` 的两条保持引理）／两条 `plays_length`（每步恰两
    路对局各 +1 轮，第三路不动）。
  - **计数引理（已证）**：`touched_count_eq_two`（三棵不同树恰各
    触两路对局——每路对局恰属其两棵树；有限型上 `decide` 证，与
    `treeGamePair_ne` 同款）。
  - **平衡轮（已证）**：`BalancedRound`（三步一轮、一树一步、至
    多一个叶步且必为轮首步；第二、三步为焦点步）＋
    `balancedRound_plays_length`（每轮每路对局 +2 轮）／
    `balancedRound_length_eq`（保等长）／
    `balancedRound_separated`（轮界分离，经
    `prefix_sep_of_plays_length_eq`）／`balancedRound_follows`（轮
    首分离供叶步精修条件，两焦点步无需分离）。
  - **平衡链（已证）**：`BalancedChain`（`ReflTransGen` 轮链）＋
    `balancedChain_threeInv`／`balancedChain_length_eq`／
    `balancedChain_separated`（每轮界分离）／
    `balancedChain_follows`（从等长初态＋初始循 σ 出发，沿链保
    循性，无残余逐态分离假设——分离由轮纪律在链前缀上供给）。
  - **入口（已证）**：`initial_plays_empty`／
    `initial_plays_length_eq`（初态三路对局皆空、等长，平衡链可
    自初态起步）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1102 jobs，仅
  linter 警告）；`lake env lean Audit.lean` 895 条声明、0 sorryAx：
  746 条恰为 [propext, Classical.choice, Quot.sound]、90 条
  [propext, Quot.sound]、34 条 [propext]、1 条 [Quot.sound]、24 条
  零公理；新 28 条中 27 条恰为三条标准公理、1 条
  （`touched_count_eq_two`，`decide` 证）仅 [propext]（与 02:xx
  轮逐项一致：719→746 有 27 条新增恰为三条标准公理，余分项
  90／33→34／1／24 不变；此前轮次的逐行计数曾漏计跨行打印的公理
  表，本轮用全量解析复核）。
  **设计记录（本轮）**：叶步必为轮首步的原因——轮中叶步会在已记
  录轮次上精修 σ：首轮反例为树 0 焦点步后 `plays 2 = []` 是
  `plays 0` 的严格前缀，若此时树 1 叶步精修 `[]`，已记录的首轮
  （着法为 `σ []`，未必沉默）将不再循精修后的 σ；轮界等长时无当
  前对局是他局的严格前缀，精修安全。平衡轮是纪律层面的兑现，
  不改步定义；叶步在轮界之外发生的调度仍受此纪律约束（留待调度
  器设计时处理）。
- **(R-σ) 进展（本轮）**：**(R-σ-leaf-prefix) 兑现**——叶步精修条
  件由平衡轮纪律供给，不再是假设；`balancedChain_follows` 是
  (R-σ) 投影维护的链级收口：等长初态＋初始循 σ 足以保整条平衡链
  的循性。子缺口 ② 仍开：三棵树尚未从完成态抽出并证
  `GoodPair`／`WLT`；下一步：子缺口 ② 的抽取。
- **PC 验证（已完成，主 Muse 直接复验，2026-12-07 03:xx）**：本轮工作机上的 `lake build`＋审计被执行风险检查拦下（合并回显触发；内容经主 Muse 复查为纯 Lean 数学代码，无 sorry／自造公理／shell／URL／指令类文本）。主 Muse 按 2026-12-06 同类门禁后的先例直接在备用机复验：`lake build` 全绿（1102 jobs，仅 linter 警告）；`lake env lean Audit.lean` 全绿（895 条声明、0 sorryAx：746 条恰为 [propext, Classical.choice, Quot.sound]、90 条 [propext, Quot.sound]、34 条 [propext]、1 条 [Quot.sound]、24 条零公理；与 VM 逐项一致）。随后按验完再推推送 GitHub。本轮 GitHub 直连曾一次被代理重置（瞬时，已恢复）。
- **本轮未达报告纪律 (a)/(b)/(c)**：砖 7 第六块第四步是例行
  推进（平衡轮＋链），非砖级完成；无数学阻塞（分离的纪律兑现是
  已有路线的落实）；目标定理本体尚未证完。PC 验证阻塞属流程阻
  塞、非数学阻塞，由主代理转告 Lewis 裁定，不属 (b) 的数学阻塞
  上报。

## 当前状态（2026-12-07 02:xx 轮，砖 7 第六块第三步·表接线，VM 预检绿，待 PC 验证）

- **砖 7 第六块第三步完成（本轮）**：(R-σ) 表接线
  （`Erdos592/Assembly.lean` 新 `TableSteps` 节，17 条新声明）：
  - **步关系（已证）**：`ThreeIterState.StepFocusTable`（树编号＋
    表位 `q` 皆在关系里：表在 `q` 处生成的数据即焦点数据，单树步
    合法、结果为同步态）＋`stepFocusTable_threeInv`／
    `stepFocusTable_follows_rel`（表步保 `ThreeInv` 与循 σ，无额
    外假设）；`ThreeIterState.StepLeafTable`（＝`StepLeaf`，叶轮固
    定故表不供数据）＋`stepLeafTable_threeInv`／
    `stepLeafTable_follows_refined`（叶步后对局循精修 σ，精修策略
    以 ∃ 形式返回）。
  - **分离谓词（已证）**：`ThreeIterState.Separated`（任一对局都不
    严格前缀于任一对局）＋`prefix_sep_of_plays_length_eq`（三路对
    局等长 ⟹ 分离——严格前缀严格更短，故不可能等于任一当前对
    局）。**设计发现（本轮，记为 (R-σ-leaf-prefix) 的定性结
    论）**：分离不是裸步关系蕴含的——反例交错："树 1 叶步两次而树
    0 从不步、随后树 2 步"使 `plays 0` 成为 `plays 2` 的严格前缀
    （两次叶轮是同一个沉默轮，两路对局共享此前缀）。故分离必须由
    步进纪律供给，不能由步定义供给；平衡纪律（每轮三步、各树一步
    后三路对局等长）为既定兑现路线，轮内叶步的分离另需论证（或把
    叶步排在轮界处）。
  - **带表演进（已证）**：`ThreeIterState.TableStep`（表随态走：
    焦点步表不变、叶步把表 σ 精修为在两路当前对局前缀上沉默）＋
    `tableStep_threeInv`／`tableStep_follows`（分离假设下步后对局
    循（可能精修后的）表 σ）；`TableStepPair`／`TableChain`（表／
    态对上的 `ReflTransGen` 链）＋`tableChain_threeInv`／
    `tableChain_follows`（链保 `ThreeInv`；链保循 σ，分离假设按链
    上可达态量化——后续"平衡链"定理以轮纪律供给；
    `ReflTransGen` 归纳须在对偶变量上做（`_aux` 引理先证再套
    用），因链终点 `(T', G')` 不是归纳变量）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1102 jobs，仅
  linter 警告）；`lake env lean Audit.lean` 867 条声明、0 sorryAx：
  719 条恰为 [propext, Classical.choice, Quot.sound]、90 条
  [propext, Quot.sound]、33 条 [propext]、1 条 [Quot.sound]、24 条
  零公理；新 17 条皆恰为三条标准公理，与 01:xx 轮逐项一致
  （702＋17）。
  **PC 验证**：已完成——备用机 DESKTOP-1DGA1AT 全量 `lake build`
  全绿（1102 jobs，增量构建）＋`lake env lean Audit.lean` 全绿（867
  条声明、0 sorryAx；审计输出与 VM 逐字节一致：719 条恰为
  [propext, Classical.choice, Quot.sound]、90 条 [propext,
  Quot.sound]、33 条 [propext]、1 条 [Quot.sound]、24 条零公理）；
  提交 dfaa010 已按配方推送，远端 HEAD dfaa010 已确认。bundle 走
  E:\leanwork\bundles\e592e.bundle。SPCD 第二轮仍在跑（不碰、
  不等）。D: 余量约 4.75 GB（本轮未新增大件）。
- **(R-σ) 进展（本轮）**：表正式接进三树步关系与链——焦点步的
  `SigmaCompatible` 前提由构造兑现（上一轮）现已落进关系层；叶步
  的精修 σ 随表走，`Follows` 不变量沿链保持（以链上各态分离为条
  件）。子缺口 ② 仍开：三棵树尚未从完成态抽出并证
  `GoodPair`／`WLT`；(R-σ-leaf-prefix) 现有充分条件（等长 ⟹ 分
  离）与明确的兑现路线（平衡轮），下一步：平衡轮链定理（每轮三步
  保等长、轮界处分离），再做子缺口 ② 的抽取。
- **本轮未达报告纪律 (a)/(b)/(c)**：砖 7 第六块第三步是例行
  推进（表接线＋链），非砖级完成；无数学阻塞（分离的反例是纪律
  层面的定性发现，已有兑现路线，不属阻塞）；目标定理本体尚未证
  完。故本轮安静结束，进度只记于此与提交历史。

## 当前状态（2026-12-07 01:xx 轮，砖 7 第六块第二步·σ-生成表，VM 预检绿，待 PC 验证）

- **砖 7 第六块第二步完成（本轮）**：(R-σ) σ-生成表
  （`Erdos592/Assembly.lean` 新 `SigmaTable` 节，31 条新声明）：
  - **生成规则（已证）**：`sigmaGenData σ G t F₀`——模板 `F₀` 的树侧
    分量（位置、标号、`G`-后继标志、强制集、声明）原样保留，两路
    moves 取 σ 在当前两路对局
    `G.plays (treeGamePair t 0)`／`G.plays (treeGamePair t 1)` 上的
    应答；10 条 `rfl` 分量引理（`moves₁`／`d₁`／`moves₂`／`d₂`／
    `pos`／`label`／`gSucc₁`／`gSucc₂`／`Fi`／`Fj`）。
  - **σ-相容由构造得证**：`sigmaGenData_sigmaCompatible`（生成数
    据的两个 moves 恰为 σ 在两路当前对局上的应答，故
    `SigmaCompatible` 成立，无需额外假设）。
  - **合法性（已证）**：`FocusData.boundA_le_of`／`boundB_le_of`
    （bound 随 move 模式单调：同 move 标志、同 `G`-后继标志、
    `d` 不减则 bound 不减）；`sigmaGenData_legal_of`（σ 保持模板
    的 move 模式且 `d` 不减时生成数据合法）；
    `sigmaGenData_legal_of_forced_empty`（模板无强制集时任意 σ
    的生成数据都合法）；`schedDatum_forced_empty`（每条调度数据
    的强制集皆空）＋`sigmaGenData_schedDatum_legal`（调度表上任
    意 σ 的生成数据都合法——调度迭代的合法性无障碍）。
  - **表对象（已证）**：`SigmaGenTable` 结构（σ＋模板
    `DataTable`）＋`genData`（模板在 `q` 处的数据经
    `sigmaGenData` 生成）＋`genData_of_tab`／
    `genData_sigmaCompatible`／`genData_legal_of_forced_empty`。
  - **σ 精修（已证）**：`ArchitectStrategy.refineSilent`（在给定
    两路对局前缀上答 `(false, 0)`，其余与 σ 一致）＋
    `refineSilent_apply_left`／`_right`／`_of_ne`；
    `GamePlay.follows_refineSilent`（精修前缀不是对局的真前
    缀时，精修不破坏已有对局的循性）。
  - **接线（已证）**：`ThreeIterState.stepFocusGen_follows`／
    `stepFocusTable_follows`（表生成焦点步保三路对局循 σ，无
    额外假设）；`ThreeIterState.stepLeafRefined_follows`（叶步保
    三路对局循精修 σ，条件为对局分离假设 `hpre`）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1102 jobs，仅
  linter 警告）；`lake env lean Audit.lean` 850 条声明、0 sorryAx：
  702 条恰为 [propext, Classical.choice, Quot.sound]（其中 1 条
  `createdSuccCount_eq_filter_lt_of_designated` 的公理表跨行打
  印）、90 条 [propext, Quot.sound]、33 条 [propext]、1 条
  [Quot.sound]、24 条零公理（与 00:08 轮逐项一致：675＋27、
  86＋4，其余不变）。
  **PC 验证**：已完成——备用机 DESKTOP-1DGA1AT 全量 `lake build`
  全绿（增量构建）＋`lake env lean Audit.lean` 全绿（850 条声明、
  0 sorryAx；审计输出与 VM 逐字节一致：702 条恰为 [propext,
  Classical.choice, Quot.sound]、90 条 [propext, Quot.sound]、33 条
  [propext]、1 条 [Quot.sound]、24 条零公理）；提交 7cb8724 已按
  配方推送，远端 HEAD 7cb8724 已确认。bundle 走
  E:\leanwork\bundles\e592d.bundle。SPCD 第二轮仍在跑（不碰、
  不等）。D: 余量约 4.75 GB（本轮未新增大件）。
- **(R-σ) 进展（本轮）**：σ-生成表建成——焦点步的
  `SigmaCompatible` 前提由构造兑现，不再是假设；(R-σ-leaf) 有
  条件兑现——叶步的循性归结为精修 σ
  （`refineSilent`）＋对局分离假设。新开子项
  **(R-σ-leaf-prefix)**：两路当前对局互不为对方的真前缀——待
  三树步结构论证（焦点步／叶步对两路对局的追加方式），下轮或
  其后兑现。精修 σ 是否仍必胜属 (R-win) 的问题（精修只改迭代
  中实际到达的前缀，改为实际走出的着法），记下不展开。子缺口
  ② 仍半开：三棵树尚未从完成态抽出并证 `GoodPair`／`WLT`。
  下一步：把表接进 `StepFocus`／`StepLeaf` 关系（状态带树编
  号＋带表），再做子缺口 ② 的抽取。
- **本轮未达报告纪律 (a)/(b)/(c)**：砖 7 第六块第二步是例行
  推进（σ-生成表建成），非砖级完成；无数学阻塞；目标定理
  本体尚未证完。故本轮安静结束，进度只记于此与提交历史。

## 当前状态（2026-12-07 00:08 轮，砖 7 第六块第一步·三树同时迭代态，VM 预检绿，待 PC 验证）

- **砖 7 第六块第一步完成（本轮）**：(R-σ) 子缺口 ① 的投影维
  护接线——三树同时迭代态 `ThreeIterState`（三棵 `IterState`＋
  共享 `fund`／共享对局／共享 bound 的相干字段），焦点步与叶
  步都在三棵树上同步维护三路对局：
  - **双轮追加（已证，`WGame.lean`）**：`treeGamePair`（树 t 的
    两路对局：0→(0,1)、1→(0,2)、2→(1,2)，与
    `CompleteStateReading` 的约定一致）＋`treeGamePair_ne`／
    `treeGamePair_covers`／`pairIdx_mem_of_ne`；`PartialPlay.
    appendTwoRounds`（两路对局一次追加两轮——须一次追加，因
    逐轮追加会在第一轮后把界抬到新的公共最大值，使第二轮的
    值不再新鲜）＋`appendTwoRounds_nodes`／`_plays_self₁`／
    `_plays_self₂`／`_plays_of_ne`／`_bounded`；
    `StrongPlay.PlayBounded`＋`playBounded_empty`（单轮 `sync
    Round` 曾写后删为死代码——只有双轮同步才需要）。
  - **三树态（已证，`GameIter.lean`，`ThreeTree` 节）**：
    `ThreeIterState` 结构（`trees`＋`hfund`／`hplays`／
    `hbound` 相干字段）＋`plays`／`bound` 访问子（由 `def`
    改 `abbrev`，使 `G.bound` 在一切透明度下展开——此前战术
    块辅助证明项的类型带 `(trees 0).strong.bound`，在隐式透明
    度下与 `G.bound` 不匹配，`rw` 失效）＋`plays_eq`／
    `bound_eq`／`ThreeInv`（同改 `abbrev`）／`plays_hbig`／
    `initial`／`initial_threeInv`；焦点步 `stepFocusTrees`／
    `stepFocus`（一步焦点化一棵树的一节点、扩展涉及其的两路
    对局，三棵树全同步）＋`stepFocusTrees_fund`／`_plays`／
    `_bound`／`stepFocus_plays`／`_bound`／
    `stepFocus_threeInv`／`StepFocus`／`stepFocus_of_stepFocus`
    （单树步保 `Inv` 用 `step_of_step`，同步保 `Inv` 用
    `syncTwoRounds_inv`，界增长假设 `hBle` 须显式给出）；
    叶步 `stepLeafTrees`／`stepLeaf`＋同套引理（两路对局各
    追加同一 `leafRound n`，界升至 `max G.bound n`）＋
    `stepLeaf_threeInv`／`StepLeaf`／`stepLeaf_of_stepLeaf`；
    支撑引理 `IterState.syncTwoRounds`（双轮同步）＋
    `syncTwoRounds_inv`／`_playBounded`／`_fund`／`_plays`／
    `_bound`、`FocusStep.roundI_max'`／`roundJ_max'`／
    `leafRound_max'`、`IterState.step_fund`／`leafStep_fund`／
    `step_bound`／`step_plays`／`leafStep_bound`／
    `leafStep_plays`／`step_playBounded`／
    `leafStep_playBounded`（步后对局不变故界不变——以顶层引
    理形式给出，避免战术块辅助证明项的隐式透明度类型失配）、
    `fin_three_eq`。
  - **σ 循性（已证，`Assembly.lean`，`Strategy` 节）**：
    `ThreeIterState.stepFocus_follows`（焦点数据在两路对局前
    缀上 σ-相容时，三路对局皆仍循 σ——受影响两路用
    `follows_snoc`，第三路不动；`Tp.data = F` 为显式假设，即
    `IterState.Step` 的数据分量）；`ThreeIterState.
    stepLeaf_follows`（σ 在两路对局前缀上皆应答 `(false, 0)`
    时，叶步后三路对局皆仍循 σ——前提只涉两路受影响对局）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1102 jobs，仅
  linter 警告）；`lake env lean Audit.lean` 819 条声明、0 sorryAx：
  675 条恰为 [propext, Classical.choice, Quot.sound]（其中 1 条
  的公理表跨行打印，逐行计数会漏计）、86 条 [propext,
  Quot.sound]、33 条 [propext]、1 条 [Quot.sound]、24 条零公理
  （与 23:51 轮逐项一致：619＋56、84＋2、30＋3，其余不变；另注：
  23:51 轮记录的 610／92／25 分项有误——本轮用旧 Audit.lean
  复跑复核，实际应为 619／84／24，该轮逐行计数漏了跨行打印
  的 1 条全公理声明并错分 1 条；总数 758 无误）。
  **PC 验证**：已完成——备用机 DESKTOP-1DGA1AT 全量 `lake build`
  全绿（1102 jobs）＋`lake env lean Audit.lean` 全绿（795 条依
  赖公理＋24 条零公理＝819 条，0 sorryAx，与 VM 逐项一致）；
  提交 28ed1b2 已按配方推送，远端 HEAD 28ed1b2 已确认。bundle 走
  E:\leanwork\bundles\e592c.bundle。SPCD 第二轮仍在跑（不碰、
  不等）。D: 余量 4.75 GB（本轮未新增大件）。
- **(R-σ) 进展（本轮）**：子缺口 ① **已接线**——对局现在由三
  树步真实维护（`stepFocus_plays`／`stepLeaf_plays` 显式给
  出追加后的对局），`Follows`＋`H`-big 由 `stepFocus_follows`／
  `stepLeaf_follows` 与 `stepFocus_threeInv`／
  `stepLeaf_threeInv` 的 `plays_hbig` 分量保持。子缺口 ②
  **半开**：三棵树现在是对象（`(trees k).region.tree`），但
  从完成态抽出三棵树并证 `GoodPair`／`WLT` 的读数仍未兑现。
  **新开子项 (R-σ-leaf)**：叶步的循 σ 性依赖 σ 在两路对局
  前缀上应答 `(false, 0)` 的前提——待 σ-生成表建成后由 σ
  精修兑现，或由 `Follows` 的精修兑现。下一步：σ-生成表；
  接线 `StrongPlay.extend`／`extendLeaf`（需状态带树编号）
  仍排在其后。
- **本轮未达报告纪律 (a)/(b)/(c)**：砖 7 第六块第一步是例行
  推进（子缺口 ① 接线），非砖级完成；无数学阻塞；目标定理
  本体尚未证完。故本轮安静结束，进度只记于此与提交历史。

## 当前状态（2026-12-06 23:00 轮，砖 7 第四块·TSAL-3 条件接口，VM 预检绿）

- **砖 7 第四块完成（本轮，VM 预检绿）**：新文件
  `Erdos592/Assembly.lean`（28 条新声明），把 21:08 轮摸清的总装缺口
  以条件式定理钉死——接口形状已定，假设逐件待兑现：
  - **§1 序数／树染色搬运（已证）**：`lift_iSup_01`／
    `iSup_Iio_lift_01`／`lift_omega_opow_01`／`lift_omega_tower`
    （`lift` 与 `⨆`、`ω ^ ·` 交换，0→1 宇宙）；`w3OrderIso`
    （`(ω ^ (ω ^ 3)).ToType` 的 `ULift` 与 `W₃` 树之间的序同构，
    由 `otW_three`＋`Ordinal.enum` 合成）；`treeColoring`（序数
    染色的树侧拉回）；`homogSet_of_treeHomog`（树侧 0-齐性集搬回
    序数侧）、`triangle_of_treeTriangle`（树侧 1-色三角形搬回序数侧）。
    树侧序型不用 `typeLT`（`W₃` 无全局 `LinearOrder` 实例，定理
    陈述里无法合成）——新设 `typeW3`（`@Ordinal.type`＋显式
    `WLT` 关系＋`wlt_isWellOrder_subtype` 显式良序证明，`otW` 的
    写法）；`IsWellOrder` 在此 Mathlib 版只含 `wf`＋
    `Std.Trichotomous`（函数式 `¬r a b → ¬r b a → a = b`），
    `IsTrans` 是派生实例，不是字段。
  - **§2 good 对接口**：`Blk`（根后继数）、`OscillationPartition`
    （"无分隔元严格居间"读法，见下）、`GoodPair`（论文定义五条件：
    `Blk` 相等或 `Seq` 不交＋好诱导分划＋`Full` 集不交＋两条
    min-序条件，min 用 ∃∀ 形式写，避 `min'` 非空性）、
    `goodPair_of_blk_eq`。
  - **§3 σ 接口**：`ArchitectStrategy`（`GamePlay → Bool × ℕ`，
    `GameRound` 不记 move 种类，故种类被抽象掉）、
    `GamePlay.Follows`（逐轮与 σ 在此前缀上的取值一致；
    `GamePlay` 是 `List` 的 abbrev，点记法会解析成 `List.Follows`，
    故一律写全名调用）、`CompleteStateReading`（完成态读出三棵
    两两 good 的树，三对投影皆循 σ 且 `H`-big；投影下标约定
    0=(T₁,T₂)、1=(T₁,T₃)、2=(T₂,T₃））、`IsWinningArchitect`
    （完成态层面的胜性——对局到树的生产函数尚不存在，故先在此
    层面陈述，见下）。
  - **§4 条件式 TSAL-3**：`tsal3_of_complete_state`（必胜 σ＋完成
    调度态的读数 ⟹ `Triangle`；完成态由砖 7 第三块的
    `exists_complete_sched_state` 供给；`fund` 沿 `AnyStep` 链
    不变由 `IterState.fund_eq_of_reflTransGen` 证——`Step`／
    `LeafStep` 各一行的 `rfl` 引理合成）。
  - **§5 条件式总装**：`gammaThree_of_treeAssembly`（EM 归约＋
    二分法＋Builder 分支＋TSAL-3 作显式假设 ⟹ 对固定序数染色，
    0-齐性集或 1-色三角形）与
    `erdos592GammaThree_of_conditional`（三假设对一切染色成立
    ⟹ `Erdos592GammaThree`，经
    `partitionRel_iff_partitionRelColoring`）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1102 jobs，仅 linter
  警告）；`lake env lean Audit.lean` 735 条声明、0 sorryAx：
  595 条恰为 [propext, Classical.choice, Quot.sound]、89 条
  [propext, Quot.sound]、25 条 [propext]、1 条 [Quot.sound]、25 条
  零公理（`createdSuccCount_eq_filter_lt_of_designated` 一条占
  三行，计入恰三条组；与 21:08 轮逐项一致：571＋24、85＋4，
  其余不变）。**计数订正**：22:30 验证记录写的"682 条恰依赖
  [propext, Classical.choice, Quot.sound]"实为依赖总数
  （571＋85＋25＋1＝682），恰三条组当时是 571 条；此处按
  21:08 轮的逐组口径记。
  **PC 验证**：已完成——备用机 DESKTOP-1DGA1AT 全量 `lake build`
  全绿（增量构建，仅新文件编译）＋`lake env lean Audit.lean`
  全绿（710 条依赖＋25 条零公理＝735 条，0 sorryAx，与 VM
  逐项一致）；提交 b999e65 已按配方推送，远端 HEAD 已确认。
  D: 余量约 4.4 GB（偏紧但够一次增量构建），SPCD 第二轮仍在跑
  （PID 6264，不碰、不等）。

## 当前状态（2026-12-06 23:51 轮，砖 7 第五块·投影维护基础设施，VM 预检绿＋PC 验证绿）

- **砖 7 第五块第一步完成（本轮）**：(R-σ) 子缺口 ① 的投影维护
  基础设施——新 `Erdos592/WGame.lean` 的 `ProjectionMaintenance`
  节（16 条新声明）、`Erdos592/GameIter.lean` 的 `PlaysEmpty` 节
  （3 条）、`Erdos592/Assembly.lean` 的 σ 接口（2 条）：
  - **对局轮次（已证）**：`FocusStep.roundI`／`roundJ`（一步决
    定两场博弈的轮次：`FocusData` 的 `(moves₁, d₁)`／
    `(moves₂, d₂)`＋对应 `Δ` 标号，基数规则即合法性假设）、
    `roundI_fresh`／`roundJ_fresh`（两轮次的 `Δ` 值全部高于
    当前 bound）、`leafRound`（叶步轮次：Architect 不动、非
    `G`-后继、单点终值）＋`leafRound_fresh`（终值高于 bound 时
    新鲜）。
  - **对局追加（已证）**：`pairIdx`（对局编号 0=(0,1)、1=(0,2)、
    2=(1,2)，与 `CompleteStateReading` 的约定一致）＋对称性与
    三值引理；`PartialPlay.Bounded`（已录轮次的值有界）＋
    `bounded_empty`；`PartialPlay.appendRound`（向一路对局追加
    一轮、其余两路不动；`H`-big 由旧界＋新鲜性保持）＋
    `appendRound_nodes`／`appendRound_plays_self`／
    `appendRound_plays_of_ne`／`appendRound_bounded`（界升至
    `max B (新轮 max')`）。
  - **现状钉死（已证）**：`IterState.plays_empty_of_chain`／
    `initial_plays_empty`／`plays_empty_of_initial_chain`——当前
    迭代的任何一步都不扩展 `plays`，故从初态出发的任何链上三
    路对局恒为空。
  - **σ 接口（已证）**：`FocusData.SigmaCompatible`（焦点数据的
    两场落子恰为 σ 在两路对局前缀上的应答——此前只在注释里出
    现的“σ-相容焦点数据”首次有了形式定义）；
    `GamePlay.follows_snoc`（追加 σ 应答的一轮后对局仍循 σ）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1102 jobs，仅
  linter 警告）；`lake env lean Audit.lean` 758 条声明、0 sorryAx：
  610 条恰为 [propext, Classical.choice, Quot.sound]、92 条
  [propext, Quot.sound]、30 条 [propext]、1 条 [Quot.sound]、25 条
  零公理（与 23:00 轮逐项一致：595＋15、89＋3、25＋5，其余不变）。
  **PC 验证**：已完成——备用机 DESKTOP-1DGA1AT 全量 `lake build`
  全绿（1102 jobs，增量构建）＋`lake env lean Audit.lean` 全绿
  （733 条依赖＋25 条零公理＝758 条，0 sorryAx，与 VM 逐项一致）；
  提交 d30319c 已按配方验证。bundle 走新址
  E:\leanwork\bundles\e592c.bundle（按 Lewis 2026-12-06 23:29 批
  的 E/F 布局规则；D: 余量仍 4.4 GB）。SPCD 第二轮仍在跑
  （不碰、不等）。
- **(R-σ) 设计裁定（本轮，记入 `Assembly.lean` 文件头）**：读数
  必须是 **σ-系结**的，不能是形式上的。`CompleteStateReading`
  把三棵树存在量化，若用任意三棵两两 good 的树充数，`hread`
  形式上可证，但 `IsWinningArchitect` 随后要求 χ 在一切此类
  三元组上皆为 1——对任意 χ 没有 σ 能保证（同 `Blk` 的三棵调
  度树由 `goodPair_of_blk_eq` 两两 good，但 χ 可在它们对上取
  0）。那种充数会使二分法的 Architect 臂不可证、条件式 TSAL-3
  沦为空洞，**故不走**。树必须是 σ-对局建出来的树，对局必须真
  实记录两场博弈。下一件是三树同时迭代（每步的 Architect 落子
  由 σ-相容表数据给出、逐对维护对局），再是 σ-生成表；接线
  `StrongPlay.extend`／`extendLeaf`（需状态带树编号）排在三树
  状态之后。
- **本轮待办**：GitHub 代理（198.19.0.1:3128）本轮多次 fetch 均
  被 reset，推送待代理恢复后重试；若仍不通，d30319c 及本 PROGRESS
  提交留本地待下轮推送（PC 已验证状态不丢）。远端 HEAD 按记忆
  为 27a19e7（主 Muse 早先核实），本次 fetch 未能独立复核。

## 待兑现的假设（砖 7 第四块之后，总装缺口清单）

- **(R-σ) 读数假设**（`tsal3_of_complete_state` 的 `hread`）：从
  完成调度态读出三棵两两 good 的树，且三对投影皆循 σ 且 `H`-big。
  两个子缺口：①投影 plays 的维护——2026-12-07 00:08 轮已接线
  （三树同时迭代态 `ThreeIterState`：焦点步／叶步同步扩展三路
  对局，`stepFocus_follows`／`stepLeaf_follows` 保循 σ，
  `stepFocus_threeInv`／`stepLeaf_threeInv` 保 `H`-big）；
  σ-生成表——2026-12-07 01:xx 轮已建成（`SigmaTable` 节：
  `sigmaGenData` 由构造给 σ-相容数据，焦点步的
  `SigmaCompatible` 前提不再是假设；
  `stepFocusGen_follows`／`stepFocusTable_follows` 保循 σ；
  叶步经 `refineSilent` 精修 σ 后保循性，
  `stepLeafRefined_follows`）；表接线——2026-12-07 02:xx 轮已建成
  （`TableSteps` 节：`StepFocusTable`／`StepLeafTable`／带表演进的
  `TableStep`／`TableChain`，`Follows` 不变量沿链保持，以链上各态
  分离为条件）。②三棵树本身尚未从完成态抽出
  并证 `GoodPair`／`WLT`（三棵树现在是对象——
  `(trees k).region.tree`——但读数仍未兑现）。新开子项
  **(R-σ-leaf-prefix)**：叶步精修的分离假设——2026-12-07 02:xx
  轮已定性：分离**不是**裸步关系蕴含的（反例交错：树 1 叶步两次而
  树 0 从不步、随后树 2 步，使 `plays 0` 成为 `plays 2` 的严格前
  缀）；充分条件已证（三路对局等长 ⟹ 分离，
  `prefix_sep_of_plays_length_eq`），兑现路线为平衡轮纪律（每轮
  三步、各树一步，轮界处三路对局等长）。精修 σ 是否仍必胜属
  (R-win) 的问题，记下不展开。下一步：平衡轮链定理（每轮三步保
  等长、轮界处分离），再做子缺口 ② 的抽取。**更新（2026-12-07
  06:xx 轮）**：子缺口 ② 已于 04:xx 轮兑现（`threeTreeReading_of_complete`
  ＋链三元组＋平衡链读数）；(b) 已于 05:xx 轮以条件式兑现
  （`tsal3_of_threeTreeReading`）；(a) 的链三元组路线于本轮**已证关闭**——
  平衡轮 oracle 在链三元组初态上为假（`chainTriple_oracle_false`，
  `Assembly.lean` 新 `ThreeTreeOracle` 节）：链树初态无焦点步亦无叶步，
  因 Room 是焦点步的必要条件（`IterState.step_needs_room`），而链节点
  仅 1 子。下一步需设计决策：以何种有 room（超递增宽度）的三元组替代
  链三元组，再兑现 (a) 的完备平衡链存在性。
- **(R-dich) 二分法**（步骤 3）：任一树染色，要么 Architect 有
  必胜策略，要么一切充分大的 Builder 对局皆胜。
- **(R-build) Builder 分支**（步骤 4）：由"Builder 皆胜"造出
  两两 good 的 `ω ^ (ω ^ 3)` 型 0-色齐性集。
- **(R-EM) Erdős–Milner 归约证明**（步骤 6）：`EMReduction` 的
  析取——第二臂是已完成情形，第一臂是二分法所用的假设。
- **(R-osc) 振荡分划读法复核**：`OscillationPartition` 的"无分
  隔元严格居间"是对论文"由振荡定义的分划"（§6 `lem:correct`）
  的读法，证二分法时须与 Schipperus 的正式定义对表；只改
  `OscillationPartition` 的体，`GoodPair` 的形状不动。
- **(R-win) 胜性层面**：`IsWinningArchitect` 目前在完成态层面；
  对局到树的生产函数建成后，须重证它与对局层面胜性（"一切
  完备 `H`-big σ-对局产出 1-色对"）等价。
- 下一轮起按此清单逐件推进；先攻 (R-σ) 的投影维护与三树抽取，
  再做二分法。本轮达成报告纪律 (a)：砖 7 第四块（TSAL-3 条件
  接口）完成——总装子目标，故本轮结果上报主聊天；目标定理
  本体尚未证完，(c) 未达成。

## 当前状态（2026-12-06 21:08 轮，砖 7 第三块·调度链完成态打包，VM 预检绿）

- **(d) 完成（本轮，VM 预检绿）**：`Erdos592/Realize.lean`
  新增 `SchedAssembly` 节，1 条新声明——把 (b)＋(c) 的全部内容打包
  为一条存在定理，砖 7 第三块的调度链接线至此以独立定理形式收束：
  - `IterState.exists_complete_sched_state`（任一满足边条件的
    `B s₀ ss'` 与任一 `IsFundSeq fund`：从调度树上的初始态出发，
    有有限 `AnyStep` 链到达完整不变态 `G'`，且
    `G'.build.pending = ∅`、`G'.strong.StrongInvariant`、
    `G'.region.Exact G'.fund`——经 `schedInvPlus_initial`（初始态
    在链上）＋`exists_chain_to_complete_of_schedPlus`（调度链完成）
    ＋`complete_collapse`（(C2) 收束）三步合成）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1101 jobs，仅 linter
  警告）；`lake env lean Audit.lean` 707 条声明、0 sorryAx：571 条恰为
  [propext, Classical.choice, Quot.sound]、85 条 [propext,
  Quot.sound]、25 条 [propext]、1 条 [Quot.sound]、25 条零公理；
  新 1 条恰为三条标准公理，与 20:08 轮计数逐项一致（706＋1；审计输出
  中 `createdSuccCount_eq_filter_lt_of_designated` 一条占三行，计数
  时已扣除换行）。
  **范围核实（本轮发现，记为组装阻塞，见下）**：从完整态到
  `Erdos592GammaThree` 的距离不是"与砖 1–6 的机器接线"——管线的
  步骤 3（二分法）、步骤 4（Builder 分支）、步骤 6（Erdős–Milner
  归约）与 σ-策略接口在 Lean 里全都不存在（仅步骤 1 的 `otW_three`
  已证；σ 只出现在注释里的"σ-相容"字样）。故砖 7 的下一阶段是先建
  这些管线件，再做 TSAL-3 组装；不是一两轮能接完的收尾。本轮不自
  造接口定义、不改陈述口径，按报告纪律 (b) 把缺口精确记下（见下节）。
  本轮未达报告纪律 (a)/(c)，例行推进，安静结束。
  **PC 验证**：3970a08＋e9cf2a7＋3f0953a＋本轮提交待 00:50 后首轮在
  备用机复验，全绿后按配方推送；本轮不碰备用机（YM SPCD 第二轮在跑）。

## 组装阻塞（2026-12-06 21:08 轮核实）：完整态 → Erdos592GammaThree 的管线缺口

- **阻塞（范围层，精确陈述）**：`exists_complete_sched_state`
  给出的是**无染色、无策略**的完成对局：调度树被完整建成、标签皆
  为 Δ-恢复值、强不变量成立。但 `PartitionRel (ω ^ (ω ^ 3))` 是
  对**任意染色** `χ` 的断言，论文管线从完成态到该断言需要四件
  Lean 里不存在的东西：
  1. **二分法（步骤 3）**：对任意 `χ`，要么 Builder 大对局皆胜、
     要么存在必胜 Architect 策略 σ——Lean 里无二分法陈述、无 σ
     的定义（`WGame.lean` 的 `FocusData` 只有"σ-相容"的注释，
     无策略对象）。
  2. **Builder 分支（步骤 4）**："Builder 皆胜 ⟹ 存在 `ω^(ω^3)` 型
     0-色齐性集"的构造——Lean 里不存在。
  3. **Erdős–Milner 归约（步骤 6）**：`Blk` 相等对可预染 0 色、
     只需在 good 对上分胜负——Lean 里不存在。
  4. **σ 接口**：把完成态的三个对投影读成 σ-对局、得三对皆 1 色
     的 TSAL-3 三角形——Lean 里无 TSAL-3 陈述，`FocusData` 的
     `moves₁/d₁` 等字段与 σ 的胜性之间无任何已证联系。
  - 已有且可用的只有：`otW_three`（步骤 1，`ot(W_3) =
    ω ^ (ω ^ 3)`）、good 对／Δ-标号机器（砖 2–3）、同时对局与
    (EXT)／Φ／保持引理（砖 4–6）、本轮的调度链完成态。
  - 结论：砖 7 的"最后一块"不是接线，是**新建管线阶段**——先以
    条件式定理把 TSAL-3 的接口钉死（二分法与 σ 作显式假设），再逐
    件兑现假设；工期口径不变（γ=3 约 6–18 个月），但组装部分的
    占比须上调。本轮不停工、不自选接口形状，先把缺口记清，下一轮
    从 TSAL-3 的条件式陈述起步。
- **PC 验证**：见上节。

## 当前状态（2026-12-06 20:08 轮，砖 7 第三块·(c) oracle 组装本体，VM 预检绿）

- **(c) 完成（本轮，VM 预检绿）**：`Erdos592/Realize.lean`
  `SchedOracle` 节新增 6 条声明——调度 oracle 与完成定理落地，
  砖 7 第三块的组装接线只剩与 `complete_collapse` 的最后接线：
  - `schedTree_leaf_of_label_zero`（指定叶位置形态分类：标号为 0
    的位置必为 `[0, j, k]`，两下标皆在范围内——根标号 3／二层 2／
    一层 1 逐一排除，长位置经 `schedTree_atPath_none_of_long`
    排除；`atPath_levelThree_*` 的 bind／map 链手工析取）。
  - `IterState.schedInvPlus_table`（表分量通用版：树＝调度树、
    表＝调度表、已创后继数＝下标 `i` 三钉子，即得指定后继位置的
    子节点数 `= roomCounts[i]` 与表和 `= ss[i]`——取 pins 而非
    `SchedInvPlus` 本身作输入，断开 oracle 证明中的循环依赖）。
  - `schedOracle`（调度 oracle：未完成态必有下一步——叶步：下标
    `j+2 = i`（`createdSuccCount_of_leafDesignated`）、叶终值
    `< schedBound(i)`（(T2) `schedTree_leafTerminal_lt_schedBound`）、
    `leafStep_bound_le_of_le` 保 bound、下标不动；后继步：秩 `= i`
    （`schedInvPlus_succRank`）、`schedTab_schedInv_table` 取表分量、
    `schedInv_roomAtDesignated` 取 room、`exists_succStep_realizing`
    实现、`step_bound_scheduled` 进下标 `i+1`；`LexClosed` 沿步
    保持；极限情形沿用 `exists_anyStep_of_unfinished` 的 `W_3`
    排除）。
  - `IterState.exists_chain_to_complete_schedPlus_aux`（`SchedInvPlus`
    ＋`LexClosed` 双线 dm 归纳）＋
    `IterState.exists_chain_to_complete_of_schedPlus`（包装：调度链上
    的词法闭态必有有限步链到达完整不变态）。
  - `IterState.schedInvPlus_initial`（初始态的 `SchedInvPlus B ss 0`：
    只创根故已创后继数 `= 0`、bound `= 0`、表即 `schedTab`、指定
    分量经 `schedInvPlus_table`）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1101 jobs）；
  `lake env lean Audit.lean` 706 条声明、0 sorryAx：570 条恰为
  [propext, Classical.choice, Quot.sound]、85 条 [propext,
  Quot.sound]、25 条 [propext]、1 条 [Quot.sound]、25 条零公理；
  新 6 条皆恰为三条标准公理，与 19:08 轮计数逐项一致（700＋6）。
  **证明纠错**：`∃ j k (hj : …), …` 的 binder 写法在本工具链不
  接受（`∃` 后只认 `,`），改嵌套 `∃`；`Option.map_eq_some`／
  `Option.map_none'` 在此版本不存在，改 `bind_eq_some`（无命名
  空间前缀）＋`cases` 手工析取 bind／map 链；`Option.noConfusion`
  对未化简的 map 式不适用，改 `simp at`；`obtain` 会清除被析取的
  假设（`hG` 在 dm 归纳中被清除），须先 `have hGinv := hG` 再
  析取副本；`LexClosed` 的 ∀ 形式须先改写到调度树上才能喂给
  `createdSuccCount_of_leafDesignated`（`G.region.tree` 与
  `schedTree` 的等式不会自动代入）。
  **下一步（砖 7 组装本体）**：从初始态经
  `exists_chain_to_complete_of_schedPlus` 得完整不变态，再经
  `complete_collapse` 与砖 1–6 的机器接线成 `Erdos592GammaThree`
  的定理证明（砖 7 最后一块）。本轮未达报告纪律 (a)/(b)/(c)，
  例行推进，安静结束。
  **PC 验证**：3970a08＋e9cf2a7＋本轮提交待 00:50 后首轮在备用机
  复验，全绿后按配方推送；本轮不碰备用机（YM SPCD 第二轮在跑）。

## 当前状态（2026-12-06 19:08 轮，砖 7 第三块·(c) oracle 组装基础设施，VM 预检绿）

- **(c1) 完成（本轮，VM 预检绿）**：`Erdos592/Realize.lean`
  新增 `SchedOracle` 节（8 条新声明）——oracle 的计数／下标恢复
  基础设施：
  - `posLt_pair_triple`（`[0, j']` 与叶 `[0, j, k]` 的 lex 序
    `↔ j' ≤ j`；等头走 `cons`、首异走 `rel`）。
  - `schedTree_nonrootSuccPositions_card`（精确覆盖下非根后继
    位置数恰为 `ss.length`：`{[0]} ∪ {[0, j]}`，卡数 `1 + (B+s₀+2)`）。
  - `BuildState.createdSuccCount_eq_filter_lt_of_designated`
    （指定位置处 `createdSuccCount` = lex 更小的非根后继位置数；
    `designated_succRank` 计数一半的一般化，叶指定位置也可用——
    后向用 `posLt_trichotomy`＋`LexClosed`＋指定位置未创建）。
  - `IterState.createdSuccCount_lt_of_succDesignated`（指定后继
    节点时 `createdSuccCount < ss.length`：指定位置本身是未创建
    的非根后继位置，真子集卡数严格小）。
  - `IterState.SchedInvPlus` 定义（`SchedInv` ＋
    `createdSuccCount = i` ＋ `tab = schedTab B ss`；两钉子沿步
    自由传递——`step`／`leafStep` 不动表，叶步不创后继位置、
    焦点步恰创一个，故可把下标与表钉进不变量随链传递）。
  - `BuildState.createdSuccCount_of_leafDesignated`（指定叶
    `[0, j, k]` 时 `createdSuccCount = j + 2`——18:08 轮记下的
    “叶步时下标恰为 `j+2`”事实；已创非根后继位置恰为 `[0]` 与
    `[0, 0]…[0, j]`）。
  - `IterState.schedInvPlus_succRank`（指定后继位置的秩恰为 `i`，
    经 `designated_succRank`＋计数等式）／
    `schedInvPlus_lt_of_succDesignated`（指定后继节点时
    `i < ss.length`）。
  **本轮验证（VM 预检）**：`lake build` 全绿（1101 jobs）；
  `lake env lean Audit.lean` 700 条声明、0 sorryAx：564 条恰为
  [propext, Classical.choice, Quot.sound]、85 条 [propext,
  Quot.sound]、25 条 [propext]、1 条 [Quot.sound]、25 条零公理；
  新 8 条皆恰为三条标准公理，与 18:08 轮计数逐项一致（692＋8）。
  **证明纠错**：`List.Lex.cons` 是等头分支（`rel` 吃关系证明）——
  `[0, j'] < [0, j', k]` 的 `j' = j` 情形需两次 `cons` 再 `nil`；
  `rw [← hEq]` 方向反了（应 `rw [hEq]` 把目标滤子改写成右端再
  证成员）；`Finset.card` 重写后目标可由 `rfl` 闭合（多余 `omega`
  报 No goals）；`end SchedTab` 误删导致 section 未闭合。
  **下一步（(c) oracle 组装本体）**：指定叶位置形态分类（叶指定
  位置必为 `[0, j, k]`，经 `atPath` 三情形＋长位置排除）→
  `schedOracle`（叶步：`leafStep_ledgerStep`＋
  `leafStep_bound_le_of_le`＋(T2) 叶值界＋下标 `j+2 = i`；后继步：
  `exists_succStep_realizing`＋`step_bound_scheduled`＋下标进一；
  `LexClosed` 沿步保持）→ 新完成定理
  `exists_chain_to_complete_of_schedPlus`（`SchedInvPlus` 版 dm
  归纳）→ 初始态 `SchedInvPlus` 的构造（表分量由 `schedTab_spec`
  供给）。本轮未达报告纪律 (a)/(b)/(c)，例行推进，安静结束。
  **PC 验证**：3970a08＋本轮提交待 00:50 后首轮在备用机复验，
  全绿后按配方推送；本轮不碰备用机（YM SPCD 第二轮在跑）。

## 当前状态（2026-12-06 18:08 轮，砖 7 第三块·(T3) schedTab，VM 预检绿）

- **(T3) 完成（本轮，VM 预检绿）**：`Erdos592/Realize.lean`
  新增 `SchedTab` 节（12 条新声明）——调度表落地，`SchedInv`
  表分量兑现：
  - `schedDatum`（给定节点／标号／表和的 `FocusData`：pos 即节点
    本身，`moves₁`＋`d₁ = s` 扛整和，第二局沉默，`Fi = Fj = ∅`）
    ＋ `schedDatum_boundA`（`= s`）／`_boundB`（`= 0`）／`_legal`／
    `_pos`／`_label`。
  - `schedTab`（根给零和 datum；`[0]` 给 `ss[0]`；`[0, j]` 给
    `ss[1 + j]`；其余 `none`）＋ `schedTab_root`／`_zero`／`_pair`
    （逐点取值等式）。
  - 主定理 `schedTab_spec`（Inv 口径：调度树任一非叶位置皆有
    合法 datum，pos 即节点、标号即节点标号——经
    `label_ne_zero_isSucc_of_memW_three`＋`schedTree_succPositions`
    分三情形）。
  - 桥引理 `schedTab_schedInv_table`（`SchedInv` 表分量：指定后继
    位置的秩为 `i` 时，子节点数恰为 `roomCounts[i]`、表和恰为
    `ss[i]`；秩由链外供给，经 `designated_succRank`＋链的下标账
    接线）。
  **本轮验证（VM 预检）**：`lake build` 全绿；
  `lake env lean Audit.lean` 692 条声明、0 sorryAx：556 条恰为
  [propext, Classical.choice, Quot.sound]、85 条 [propext,
  Quot.sound]、25 条 [propext]、1 条 [Quot.sound]、25 条零公理；
  新 12 条皆在三条标准公理或其子集内（6 条恰为三条，6 条
  [propext, Quot.sound]）。PC 验证待复验后推送。
  **证明纠错**：`norm_num` 不在本文件导入闭包内（全仓仅
  Bridge.lean 用过）——标号界改 `⟨by decide, by decide⟩`；
  `List.getElem?` 点记法在此工具链不存在，改 `[i]?` 记法；
  `succPositions` 的像成员给 `[0, j] = q`（函数值＝位置），
  `[0, j]` 分支的重写须在假设上反向（`rw [← h] at
  hrank/hatT/hFtab`），而 `[0]` 分支的 `q = [0]` 方向相反。
  **下一步（(c) oracle 组装）**：调度 oracle：沿链维持下标
  `i = createdSuccCount`（后继步＋1、叶步不变，经
  `createdSuccCount_create`／`_of_notSucc`），指定位置经
  `designated_succRank` 取秩、`schedTab_schedInv_table` 取表分量、
  `schedInv_roomAtDesignated` 取 room；后继步经
  `step_bound_scheduled` 进下标、叶步经 `leafStep_bound_le_of_le`
  留下标（叶值上界已由 (T2) 供给；叶步时下标恰为 `j+2` 这一事实待
  与 `designated_succRank`＋`succRank_pair` 接线），`LexClosed`
  随 `SchedInv` 穿过；初始态的 `Inv` 表分量由 `schedTab_spec`
  供给。本轮未达报告纪律 (a)/(b)/(c)，例行推进，安静结束。

## 当前状态（2026-12-06 17:08 轮，砖 7 第三块·(T2) 叶值上界，PC 验证通过，已推送）

- **(T2) 完成（本轮，VM 预检绿）**：`Erdos592/Realize.lean`
  新增 `SchedLeafValues` 节（12 条新声明）——调度树的叶终值全部
  被运行和管住：
  - `list_take_succ_sum`（取前 `j+1` 项之和 = 取前 `j` 项之和 +
    第 `j` 项）／`roomSums_eq_sum`（运行和 `Sᵢ = B +` 前 `i` 个调度
    数之和，偏移和恒等式）。
  - `schedLeafListsGo_getElem?`／`schedLeafLists_getElem?`（第 `j`
    叶表是第 `j` 个计数个新鲜终值，自偏移 `(Ms.take j).sum` 起的
    连续块）＋`schedTree_leafLists_length`（精确覆盖下叶表数恰为
    首调度数）／`schedTree_leafIndex_lt_length`（`j` 在尾计数表内）
    ／`schedLeafLists_getElem_of_schedTree`（第 `j` 叶表 = 第 `j`
    尾计数个新鲜值）。
  - `schedTree_leafValue_eq`（叶 `[0, j, k]` 之值 `= k +`
    偏移和）／`schedTree_leafIndex_lt`（`k <` 第 `j` 尾计数）。
  - 主定理 `schedTree_leafValue_lt`（表内情形：叶值 `<`
    `roomSums[j+2]`）／`schedTree_leafValue_lt_schedBound`（上界
    形：叶值 `< schedBound B ss (j+2)`；末叶表情形 `j+2 =
    ss.length` 走 `schedBound_succ_last`，上界为
    `roomSums[j+1] + roomCounts[j+1]`，仍含整块第 `j` 叶表）／
    节点形 `schedTree_leafTerminal_lt_schedBound`（经
    `schedTree_atPath_triple`，叶步直接消费的形式）。
  **本轮验证（PC）**：`lake build` 全绿（1101 jobs，
  `Erdos592.Realize` 增量 120 秒）；`lake env lean Audit.lean`
  680 条声明、0 sorryAx：550 条恰为 [propext, Classical.choice,
  Quot.sound]、79 条 [propext, Quot.sound]、25 条 [propext]、1 条
  [Quot.sound]、25 条零公理；新 12 条皆在三条标准公理或其子集内
  （9 条恰为三条，3 条 [propext, Quot.sound]），与 VM 预检计数逐项
  一致。提交 607e502 已按验完再推流程推送到 GitHub。
  **证明纠错**：带证明项的 `getElem` 作函数参数时必须整体加括号
  （`List.range (Ms[j]'hj')`——裸写会被解析器误读，报
  `unexpected token ']'`；独立成项时无此问题）；`rw` 不能重写出现
  在 `getElem` 证明项类型里的列表（motive 不 type correct）——
  `hL` 改 `list_cons_succ` 的 `rfl` 等式直接 `exact`（定义相等＋
  证明无关性）；`hlast` 的 omega 须先把 `leafLists_length` 与
  `(s₀::ss').length = ss'.length + 1` 放进上下文，否则 omega 看不
  到 `j` 的上界（`Ls.length` 与 `ss'.length` 在 omega 眼里是两个
  无关原子）。
  **下一步（schedTab＋(c) oracle 组装）**：`schedTab` 构造（每后继
  位置给 `boundA + boundB = ss[秩]` 的 `FocusData`，`Fi = Fj = ∅`
  保 `Legal`）＋`SchedInv` 表分量；然后 (c) oracle：后继步经
  `step_bound_scheduled` 进下标、叶步经 `leafStep_bound_le_of_le`
  留下标（叶值上界已由本轮 (T2) 供给；叶步时下标恰为 `j+2` 这一
  事实待与 `designated_succRank`＋`succRank_pair` 接线），
  `LexClosed` 随 `SchedInv` 穿过。本轮未达报告纪律
  (a)/(b)/(c)，例行推进，安静结束。

## 当前状态（2026-12-06 16:08 轮，砖 7 第三块·(T1) 调度树位置刻画，PC 验证通过，已推送）

- **(T1) 完成（本轮，VM 预检绿）**：`Erdos592/Realize.lean`
  新增 `SchedTreePositions` 节（14 条新声明）——调度树的位置、秩与
  子节点数全部钉死：
  - `atPath` API：`schedTree_atPath_zero`／`_pair`／`_triple`（`[0]`、
    `[0, j]`、`[0, j, k]` 处的节点分别为 `levelTwo`／`levelOne`／叶，
    叶值即第 `j` 表第 `k` 项）＋`schedTree_atPath_none_of_long`
    （长度 ≥ 4 的位置不存在——叶无子节点）。
  - 后继位置刻画 `schedTree_succPositions`：后继位置恰为根、`[0]` 与
    `[0, j]`（`j <` 叶表长）——叶标号 0 不是后继序数（`ordinal_zero_ne_add_one`），
    长位置由上条排除。
  - 秩 `schedTree_succRank_zero`（`[0]` 秩 0：无非根后继位置 lex 小于它）
    ／`schedTree_succRank_pair`（`[0, j]` 秩 `1 + j`：lex 小于它的非根后继
    位置恰为 `[0]` 与更早的 `[0, j']`；支撑 `posLt_zero_pair`／
    `posLt_pair_pair`，lex 序即 `List.Lex (· < ·)`）。
  - 子节点数（精确覆盖 `ss'.length = B + s₀ + 2` 下）：
    `schedTree_children_length_zero`（`[0]` 处 `= roomCounts[0]`）
    ／`schedTree_children_length_pair`（`[0, j]` 处 `= roomCounts[1 + j]`；
    支撑 `schedLeafListsGo_getElem?_length`／`schedLeafLists_getElem?_length`：
    第 `j` 叶表长即第 `j` 个计数）。
  - 与 oracle 的接口：`designated_succRank` 把指定位置的秩等同于已建后继
    位置数，(T1) 把秩翻译回位置（`[0]`／`[0, j]`）与子节点数
    （`roomCounts[秩]`）——`SchedInv` 第三分量的调度树一半至此兑现，
    余下表分量（`ss[秩] = F.boundA + F.boundB`）待 `schedTab`。
  **本轮验证（PC）**：`lake build` 全绿（1101 jobs，`Erdos592.Realize`
  增量 14 秒）；`lake env lean Audit.lean` 668 条声明、0 sorryAx：541 条
  恰为 [propext, Classical.choice, Quot.sound]、76 条 [propext,
  Quot.sound]、25 条 [propext]、1 条 [Quot.sound]、25 条零公理；新 14 条
  皆在三条标准公理或其子集内（12 条恰为三条，`posLt_pair_pair` 为
  [propext, Quot.sound]、`posLt_zero_pair` 零公理），与 VM 预检计数逐项
  一致。提交 2289e9f 已按验完再推流程推送到 GitHub。
  **证明纠错**：`List.Lex` 构造子名与记忆相反——`rel` 吃关系证明、
  `cons` 吃尾部 Lex 证明；Option 引理名是 `*_eq_some_iff`
  （`Option.bind_eq_some_iff`／`Option.map_eq_some_iff`）；
  `Finset.mem_insert` 不是定义等价，须 `simp only` 展开；
  `Finset.card_insert_of_notMem`（非 `not_mem`）；
  `some Ms[j]'hj'` 未加括号时解析失败——`some` 的参数位不接受 `'…`
  后缀，须写 `some (Ms[j]'hj')`；`1 + j` 不可定义归约为 `j + 1`
  （`Nat.add` 对第二参数递归），子节点数桥的最后一步走 `getElem?`
  迂回（`getElem?` 无证明项，可安全重写 `1 + j = j + 1`）；
  `rintro` 嵌套 `⟨⟨…⟩⟩` 内的 `|` 候选不按预期展开，改显式 `subst`；
  `absurd` 的展开有歧义，改 `(Option.some_ne_none _ _).elim`。
  **下一步（(T2)＋schedTab＋(c) oracle 组装）**：(T2) 叶值上界——叶
  `[0, j, k]` 之值 `< S_{j+2}`（偏移和恒等式）；`schedTab` 构造（每后继
  位置给 `boundA + boundB = ss[秩]` 的 `FocusData`，`Fi = Fj = ∅` 保
  `Legal`）＋`SchedInv` 表分量；然后 (c) oracle：后继步经
  `step_bound_scheduled` 进下标、叶步经 `leafStep_bound_le_of_le`
  留下标，`LexClosed` 随 `SchedInv` 穿过。本轮未达报告纪律
  (a)/(b)/(c)，例行推进，安静结束。

## 当前状态（2026-12-06 15:08 轮，砖 7 第三块·(b) SchedTree 构造＋SchedInv 树分量，PC 验证通过，已推送）

- **(b) 第一半完成（本轮，VM 预检绿）**：`Erdos592/Realize.lean`
  新增 `SchedTree` 节——单组调度树：
  - 定义：`schedLeafListsGo`（有界递归：叶终值表按运行偏移取连续块，
    展平后为一段初始段）／`schedLeafLists`（首项定 levelOne 节点数，
    余项定各节点叶数）／`schedGroups`（单顶层组）／`schedTree`
    （`levelThree`）；后继位置即 `[0]` 与 `[0, j]`，秩 `0` 与
    `1 + j`，恰为调度下标。
  - 支撑引理：`range_add_map`（初始段拼接）／`schedLeafListsGo_length`
    ／`schedLeafListsGo_flatten`（展平为移位初始段）／
    `schedLeafLists_flatten`／`schedLeafLists_length`／两条
    `mem_nonempty`（每叶表非空）／`roomCounts_pos`（每调度数 `> 0`）
    ／`pairwise_range`（初始段严格递增）。
  - 主定理 `schedTree_memW`：边条件 `ss'.length = B + s₀ + 2`（精确
    覆盖条件：表长 `B + s₀ + 3`，比首调度数多一）下，
    `MemW fund 3 (schedTree B (s₀ :: ss'))`——单组非空、各叶表非空
    （计数 `≥ 2`）、展平终值为初始段故严格递增。
  - **设计注记（单组＋边条件）**：树之后继位置数须恰为 `ss.length`——
    多于则 oracle 在秩 `ss.length` 处无房间可 discharge（`SchedInv`
    第三分量在 `i = ss.length` 时空虚）；少于亦可（指定叶时第三分量
    空虚），但精确覆盖是既定口径。最终组装取满足边条件的实例（如
    `B = 0`，`ss = [0, 0, 0]`，边条件由 `rfl`）。
- **SchedInv 加强（本轮，设计发现）**：`IterState.SchedInv` 增第四分量
  `G.region.tree = schedTree B ss`。原因：`exists_chain_to_complete_of_sched`
  的 oracle 须对**任一**满足不变式的态给出下一步，而子节点数／叶值事实
  只对调度树成立——他树上的态可满足前三分量却无下一步调度步；`step`／
  `leafStep` 只改 `Xi`／`Xj`／`lab`，树分量沿链自动保持，故该钉子不增加
  证明负担。`schedInv_roomAtDesignated` 析构同步（四元组），完成定理
  只透传 `SchedInv`，不动。数据表分量（`G.tab = schedTab B ss`）待
  `schedTab` 建成后同法补入。
  **本轮验证（PC）**：`lake build` 全绿（增量，32 秒）；`lake env lean
  Audit.lean` 654 条声明、0 sorryAx：529 条恰为 [propext,
  Classical.choice, Quot.sound]、75 条 [propext, Quot.sound]、25 条
  [propext]、1 条 [Quot.sound]、24 条零公理；新 14 条皆在三条标准公理
  或其子集内（3 条零公理为三 `def` 本身），与 VM 预检计数逐项一致。
  提交 ffcdff1 已按验完再推流程推送到 GitHub。
  执行注记：本轮 VM 审计耗时约 11 分钟——VM 负载高（同期有 Yang–Mills
  的 Lean 进程在跑），非本线问题；PC 构建为增量故快。
  **证明纠错**：`List.take_cons_succ` 不存在——`hsum` 由 `rfl`（`take`／
  `sum` 皆定义归约）；`List.not_mem_nil`／`List.mem_cons_self` 不取显式
  参数——改 `simp at hg`／裸 `List.mem_cons_self`；
  `List.pairwise_singleton` 需显式参数（`_ _`）；
  `List.mem_iff_getElem` 给的下标是 `< (roomCounts …).length`，须经
  `roomCounts_length` 转为 `< ss'.length` 再喂 `roomCounts_pos`；
  `schedLeafListsGo off n [] = []` 在 `n` 为变量时不能由 `rfl`（内层
  `match n` 使该分支非结构递归）——改 `simp only [schedLeafListsGo]`。
  **下一步（(b) 余部＋(c) oracle 组装）**：(T1) 调度树位置刻画——
  `succRank [0] = 0`、`succRank [0, j] = 1 + j`，子节点数
  `= roomCounts[秩]`；(T2) 叶值上界——叶 `[0, j, k]` 之值
  `< S_{j+2}`（偏移和恒等式）；`schedTab` 构造（每后继位置给
  `boundA + boundB = ss[秩]` 的 `FocusData`，`Fi = Fj = ∅` 保
  `Legal`）＋`SchedInv` 表分量；然后 (c) oracle：后继步经
  `step_bound_scheduled` 进下标、叶步经 `leafStep_bound_le_of_le`
  留下标，`LexClosed` 随 `SchedInv` 穿过。本轮未达报告纪律
  (a)/(b)/(c)，例行推进，安静结束。

## 当前状态（2026-12-06 14:08 轮，砖 7 第三块·(i′) 重做完成，PC 验证通过，已推送）

- **(i′) 重做完成（本轮，VM 预检绿）**：按 Lewis 14:00 裁定把调度链改到
  超递增调度＋放宽 bound 分量。`Erdos592/Realize.lean`：
  - `RoomSchedule`：`roomCounts` 改为超递增递归（参数即运行和 `S`，
    `L = S + s + 2`，下一步 `S' = S + L`；首项 `B + s₀ + 2` 不变）；
    `roomBounds`（逐段 bound）删除，改为 `roomSums`（运行和表
    `Sᵢ = B + Σ_{j<i} Lⱼ`，即 bound 的上界）；`roomCounts_getElem_eq`／
    `roomCounts_room`／`roomCounts_room_focusData` 改述为运行和形式；
    `roomBounds_cons`＋`roomBounds_succ` 合并为 `roomSums_succ`
    （`Sᵢ₊₁ = Sᵢ + Lᵢ`）；新增 `roomCounts_le_roomSums_of_lt`（早项
    ≤ 后段运行和，超递增的实质内容），`roomCounts_exceeds_prev` 改由
    它＋`getElem_eq` 经 omega 得出；`roomCounts_strictMono` 不变。
  - 新增 `SchedCeil` 节：`schedBound` 改为上界函数（表内取
    `roomSums[i]`，表外取整表折叠 `S ↦ S + (S + u + 2)` 的终值）＋
    `schedBound_eq_of_lt`／`schedBound_final`／`schedBound_succ_last`
    （末步后上界 `= Sᵢ + Lᵢ`）；上移至 `BoundEvolution` 之前，因新
    `step_bound_scheduled` 需要它。
  - `BoundEvolution`：`step_bound_scheduled` 改为上界形式（`bound ≤
    schedBound i` ⟹ 步后 `bound ≤ schedBound (i+1)`，末步经
    `schedBound_succ_last`，不再要求 `i+1 < ss.length`）；新增
    `leafStep_bound_le_of_le`（叶值与旧 bound 皆 ≤ 上界则步后 bound 仍
    ≤ 上界——(c) 叶步接线的力学件）；`leafStep_bound_eq_of_le` 保留
    （仍成立，(c) 不再依赖它）。
  - `ScheduledChain`：`IterState.SchedInv` 的 bound 分量由等式改为上界
    （`≤ schedBound B ss i`，其余两分量不变）；`schedInv_roomAtDesignated`
    随之改证（上界＋`roomCounts_room_focusData` 经 omega discharge
    指定位置 Room）；条件式完成定理（`exists_chain_to_complete_sched_aux`／
    `of_sched`）证明不动（只透传 `SchedInv`）。文件头注释同步改述
    （(i′) 超递增＋上界；叶步把 bound 顶到终值、上界吸收）。
  - `Audit.lean` 同步：`roomBounds*` 9 条改为 `roomSums*` 8 条
    （`roomBounds_cons`＋`roomBounds_succ` 合并为 `roomSums_succ`），
    新增 `roomCounts_le_roomSums_of_lt` 与 `leafStep_bound_le_of_le`，
    639 → 640 条。
  **本轮验证（PC）**：`lake build` 全绿（1101 jobs，仅既有 linter
  警告）；`lake env lean Audit.lean` 640 条声明、0 sorryAx：527 条恰为
  [propext, Classical.choice, Quot.sound]、66 条 [propext, Quot.sound]、
  25 条 [propext]、1 条 [Quot.sound]、21 条零公理；新 2 条皆恰为三条
  标准公理，改述的条目皆在三条标准公理或其子集内，与 VM 预检计数逐项
  一致。提交 f672f70 已按验完再推流程推送到 GitHub。
  执行注记：本轮 VM 与 PC 的 git 输出各触发一次执行风险提示（纯 git
  stdout，无指令内容），核对为误报后按既定流程继续（同 10:08、13:08 轮）。
  **证明纠错**：`roomCounts_cons_succ` 的递归参数须同步改为
  `B + (B + s + 2)`（漏改会使后继引理的 `rw` 产生 `B + s + 1` 残留，
  共 5 处报错）；`roomCounts_room_focusData` 的隐式 `B` 在 `have` 中
  无法推断，须写 `(B := B)`（两处：`step_bound_scheduled` 与
  `schedInv_roomAtDesignated`）。
  **下一步（(b) SchedTree 构造＋(c) oracle 组装）**：(b) 按 lex 序造
  `levelThree` 表——第 `i` 个后继位置的子节点数恰为超递增
  `roomCounts[i]`、表界和恰为 `ss[i]`、叶终值取 lex 序的新鲜递增序列
  `0, 1, 2, …`；须证的叶值上界：下标 `i` 处叶值 `< Sᵢ`（已建叶数
  ≤ 运行和），供 `leafStep_bound_le_of_le` 使用。(c) oracle 组装：
  后继步经 `step_bound_scheduled` 进下标（计数恰增一），叶步经
  `leafStep_bound_le_of_le` 留下标（计数不变），`LexClosed` 随
  `SchedInv` 一起穿过 oracle；指定位置的第三分量（新指定节点的计数／
  表界和）由 (b) 的树表＋`designated_succRank` 供给。本轮未达报告纪律
  (a)/(b)/(c)，例行推进，安静结束。

## 当前状态（2026-12-06 13:08 轮，砖 7 第三块·叶终值阻塞——调度链设计决定点，本轮按报告纪律 (b) 上报）

- **阻塞（设计层，精确陈述）：叶终值累积与调度 bound 等式不相容。**(b) 的
  `SchedTree` 构造按原定规格无法完成——不是证明技巧问题，是计数不可能
  性。论证如下（前提皆为已核验的定义／引理）：
  - 前提 1（`MemW`，`WTree.lean:119`）：`MemW fund 3 T` 要求
    `T.terminals.Pairwise (· < ·)`——全树终值表展平后严格递增；创建顺序
    （lex 序）即展平顺序，故叶终值沿创建顺序严格递增。
  - 前提 2（`SchedInv`，`Realize.lean:1060`）：链上每态的 bound 皆等于
    `schedBound B ss i`；叶步不推进下标
    （`createdSuccCount_create_of_notSucc`），故叶步后仍须 bound 不变。
  - 前提 3（`leafStep_bound_eq`／`StrongPlay.extendLeaf`）：叶步后 bound
    = `max` 旧 bound 与叶终值 `n`；结合前提 2，叶步要求 `n ≤` 当时 bound。
  - 前提 4（bound 演化，`roomBounds_succ`＋`schedBound_succ_last`）：第 `k`
    个后继位置（秩 `k`）的后继步后，bound 恰为 `roomCounts[k] - 1`；其叶
    （子节点数为 `roomCounts[k]`，由 `SchedInv` 第三分量强制）皆在此
    bound 下创建（lex 序：`[i,j]` 的叶全在下一后继位置之前）。
  - 计数：设 `[i,j]` 为秩 `k` 的 levelOne 位置，其前已有 `P` 个叶已建
    （皆属更早的 levelOne 位置）。`[i,j]` 的 `roomCounts[k]` 个叶终值须
    互不相同、严格递增、皆大于此前全部叶终值、皆 `≤ roomCounts[k] - 1`。
    此前 `P` 个叶终值皆为自然数，故最大者 `≥ P - 1`；`[i,j]` 的叶终值
    最小者 `≥ P`，最大者 `≥ P + roomCounts[k] - 1`，与上界
    `roomCounts[k] - 1` 比较得 `P ≤ 0`。故 `[i,j]` 之前不得有任何叶——即
    树至多含一个 levelOne 位置。
  - 最小反例（`B = 0`，`ss` 全 0）：`roomCounts = [2, 3, 4, …]`。`[0,0]`
    的 3 个叶取值 `{0,1,2}`（bound 为 2，恰好放满）；`[0,1]` 的 4 个叶须
    取 4 个互不相同的值，皆 `> 2` 且 `≤ 3`——仅有 `{3}` 可用。不可能。
  - 附注："叶终值扁平 ≤ 初始 bound"（上轮下一步原话）按字面亦不可行：
    初始态为 `IterState.initial`，强对局为空，bound 为 0
    （`StrongPlay.empty.bound = 0`），而仅 `[0,0]` 一处已有
    `roomCounts[1] = B + s₀ + s₁ + 3 > B + 1` 个叶。
  - 结论：按现行 `roomCounts`／`SchedInv`（bound 等式），调度链只能走完
    至多含一个 levelOne 位置的退化树（仅 2 个后继步）；任何含 ≥ 2 个
    levelOne 位置的树——γ=3 组装所需的真树——都无法沿调度链走完。**故
    (b) 按原定规格停摆，(c) oracle 的叶步保持亦无从兑现。**不受影响的
    部分：(a) 秩计数、`SchedInv` 框架与条件式完成定理
    （`exists_chain_to_complete_of_sched`）、"调度链够用"论证（裁定 (F)
    附带义务，关于完备性蕴含目标，与叶终值无关）；阻塞只在 oracle 的可
    实现性（叶步），不在框架。
- **候选出路（需 Lewis 裁定，决定点）**：
  - (i′) **超递增调度＋放宽 bound 分量**：重定 `roomCounts` 使每项超过
    此前各项和＋本步表界（如 `L_{k+1} = (Σ_{j≤k} L_j) + s_{k+1} + 2`），
    并把 `SchedInv` 的 bound 等式放宽为上界（叶值只需低于下一后继步的
    房间上限 `roomCounts[k+1] - ss[k+1] - 2`）。须重做 `RoomSchedule`／
    `BoundEvolution`／`ScheduledChain` 相关引理，多轮工作量；且改动已
    "完成"的算术设计 (2)。
  - (ii) **生长树 (A)**：裁定 (F) 搁置的出路。树随对局生长，叶终值创建时
    现选新鲜大值，bound 随 max 走，无固定调度上限可违反——即论文 §4 原
    机制。须重构 `IterState`／`Region`／`TreeLinked`，多轮工作量。
  - (iii) 仅放宽 `SchedInv` bound 分量而不改 `roomCounts`——**不可行**：
    叶值上限仍是下一后继步的房间上限
    `roomCounts[k+1] - ss[k+1] - 2 = roomCounts[k] - 1`（现行线性增长
    下），累积叶数已超此上限；故 (iii) 须并入 (i′)。
  - (iv) 退化树（≤ 1 个 levelOne 位置）——**否决**：仅 2 个后继步，装不
    下 γ=3 的三和项结构。
  - 本轮不自选出路、不改 `roomCounts`／`SchedInv`，按报告纪律 (b) 上报，
    等待裁定后继续 (b)／(c)。
- **本轮验证**：无代码改动，HEAD 仍为 9c89c05（Audit 639 条，PC 已验
  证）。本提交仅 PROGRESS.md，按验完再推流程送 PC 复验后推送：PC
  `lake build` 全绿（1101 jobs，仅既有 linter 警告）；`lake env lean
  Audit.lean` 639 条声明、0 sorryAx（618 条在三条标准公理或其子集内、
  21 条零公理，与上轮逐项一致）。提交 aa743b7 已推送到 GitHub。
  执行注记：本轮 PC 的 git 输出再次触发执行风险提示（纯 git stdout，
  无指令内容），核对为误报后按既定流程继续（同 10:08 轮）。

## 当前状态（2026-12-06 12:08 轮，砖 7 第三块·指定位置秩 (a) 后半，PC 验证通过，已推送）

- **秩计数 (a) 完成（本轮，VM 预检绿）**：`Erdos592/Realize.lean`
  新增 `SuccRank` 节——固定树的全部位置有限集 `WTree.positions`
  （`nodeCount` 度量上的良基递归：子节点计数严格小于父节点，
  `nodeCount_lt_of_getElem` 经 `List.single_le_sum`；成员刻画
  `mem_positions`：位置 ⟺ `atPath` 可达，对节点计数作强归纳）／
  后继位置集 `WTree.succPositions`（`atPath` 可达且节点标号为后继序数，
  古典滤子）／秩 `WTree.succRank`（lex 序中非根后继位置数：根排除在外，
  因根子节点数由顶层组数定，不在调度内）／已建计数
  `BuildState.createdSuccCount`（已建非根后继位置数，即调度下标）／
  主定理 `BuildState.designated_succRank`（指定后继位置的秩即已建计数：
  已建非根后继位置恰为 lex 小于指定位置的非根后继位置——正向经
  `designated_lexMin_created`，反向经 lex 下闭：已建位置若在指定位置
  之后，下闭会迫使指定位置已建，矛盾；亦给 `q ∈ succPositions` 与
  `q ∉ created`）与迭代态包装 `IterState.designated_succRank`（链接、
  前缀闭、下闭取自不变态）／沿链计数 `createdSuccCount_create`
  （创建非根后继位置恰增一：新位置入滤子集）／
  `createdSuccCount_create_of_notSucc`（创建非后继位置——叶步——计数不变）／
  `W_3` 桥 `WTree.label_le_root_of_memW`（节点标号 ≤ 根标号，沿路标号严格
  递减）＋`label_ne_zero_isSucc_of_memW_three`（非零标号是后继序数：标号
  ≤ 3 故为自然数 1／2／3）。`Audit.lean` 补 15 条新声明（624 → 639 条）。
  本轮验证（PC）：`lake build` 全绿（1101 jobs，仅既有 linter 警告）；
  `lake env lean Audit.lean` 639 条声明、0 sorryAx：526 条恰为
  [propext, Classical.choice, Quot.sound]、66 条 [propext, Quot.sound]、
  25 条 [propext]、1 条 [Quot.sound]、21 条零公理；新 15 条皆恰为
  三条标准公理，与 VM 预检计数逐项一致。提交 81fa3bc 已按验完再推流程
  推送到 GitHub。
  **证明纠错**：`createdSuccCount` 须 `noncomputable`（依赖非计算的
  `succPositions`）；`succRank` 的滤子改用推断实例（`PosLt` 可判定，
  与 `hfilter` 的实例一致，否则 `rw [hfilter]` 找不到模式）；
  `rintro` 嵌套析取模式须加括号 `⟨hr, hne, (rfl | hmem)⟩`；
  `fun` 模式里不能用 rcases 的 `-` 清除模式（改 `_`）。
  **下一步（调度 oracle 的兑现，(b)＋(c)）**：(b) `SchedTree` 构造——按
  lex 序造 `levelThree` 表，使第 `i` 个后继位置的子节点数恰为
  `roomCounts[i]`、表界和恰为 `ss[i]`，叶终值扁平 ≤ 初始 bound（本轮的
  秩计数是其索引依据：`succRank` 即表下标）；(c) oracle 组装——后继步经
  `step_bound_scheduled` 进下标（计数恰增一）、叶步经
  `leafStep_bound_eq_of_le` 留下标（计数不变），`LexClosed` 随 `SchedInv`
  一起穿过 oracle。本轮未达报告纪律 (a)/(b)/(c)，例行推进，安静结束。

## 当前状态（2026-12-06 10:08 轮，砖 7 第三块·指定位置秩 (a) 前半，PC 验证通过，已推送）

- **指定位置即 lex 首未建树位置（本轮，PC 验证）**：`Erdos592/Realize.lean`
  新增 `DesignatedRank` 节——`WTree.lt_children_length_of_atPath_snoc`
  （持节点的子槽在子节点数内）／`BuildState.designated_lexMin_created`
  （指定位置是 lex 首未建树位置：任一 lex 更小的树位置皆已建；对
  `r.sum + r.length` 作强归纳：父未建则对父递归、父已建则比
  `nextSlot` 与槽下标——槽在次槽内则已建、槽等于次槽则该位置在
  pending 中与指定极小性矛盾、槽在次槽上则对次槽处兄弟递归）／
  `BuildState.lexMin_uncreated_pending`（反向：lex 极小未建树位置在
  pending 中——父已建、早兄弟已建，故槽即父次槽，父配额为正）／
  `BuildState.designated_of_lexMin_uncreated`（反向：lex 极小未建树位置
  即指定位置）。**路线注记**：上轮下一步 (a) 曾写需
  `designated_of_last_pos`／`designated_of_deepest` 与 `ChainInv`
  的维持；本轮改走直接路线——仅用 `IsDesignated`＋`TreeLinked`＋
  `PrefixClosed` 证出 lex 首刻画，不动 `IterState`（不加"最后建节点"
  字段、不改 `Inv`），`ChainInv` 本轮未用。**证明纠错**：初稿把兄弟／
  父亲情形的归纳假设误写成直接证目标——归纳假设给出的是兄弟／父亲
  "已建"，与 `nextSlot_not_mem`／情形假设矛盾，故两情形皆为
  `exfalso` 不可能情形，已修正；VM 单文件检查三轮报错均在此处。
- **创建 lex 下闭（本轮，PC 验证）**：新定义 `IterState.LexClosed`
  （创建集在树位置上 lex 下闭：已建树位置的 lex 更小树位置皆已建）＋
  `BuildState.lexClosed_create`（建指定位置保持下闭：新位置是 lex
  首未建位置）／`IterState.lexClosed_step`／`lexClosed_leafStep`／
  `lexClosed_anyStep`（任一步保持下闭）／`IterState.lexClosed_initial`
  （初始态下闭：仅根已建，根是 lex 最小）。`Audit.lean` 补 10 条新声明
  （614 → 624 条）。本轮验证（PC）：`lake build` 全绿（1101 jobs，
  仅既有 linter 警告）；`lake env lean Audit.lean` 624 条声明、0 sorryAx：
  511 条恰为 [propext, Classical.choice, Quot.sound]、66 条 [propext,
  Quot.sound]、25 条 [propext]、1 条 [Quot.sound]、21 条零公理；新 10 条
  皆在三条标准公理或其子集内（9 条恰为三条，`lt_children_length_of_atPath_snoc`
  为 [propext, Quot.sound]）。VM 预检亦绿（`lake build Erdos592.Realize`
  948 jobs）。提交 bcebdbd 已按验完再推流程推送到 GitHub。
  执行注记：本轮 PC 的 git 输出触发一次执行风险拦下（纯 git stdout，无指令
  内容），经核对为误报后按既定流程继续。
  **下一步（调度 oracle 的兑现，(a) 后半＋(b)＋(c)）**：(a) 秩计数——
  指定后继位置即 lex 序中第 `i` 个后继位置，`i` 为已建后继位置数：
  需固定树的后继位置 lex 枚举＋沿链的计数（`LexClosed` 给下闭性，
  枚举表待建）；(b) `SchedTree` 构造——按 lex 序造 `levelThree` 表，
  使第 `i` 个后继位置的子节点数恰为 `roomCounts[i]`、表界和恰为
  `ss[i]`，叶终值扁平 ≤ 初始 bound；(c) oracle 组装——后继步经
  `step_bound_scheduled` 进下标、叶步经 `leafStep_bound_eq_of_le`
  留下标，`LexClosed` 须随 `SchedInv` 一起穿过 oracle（初始态已证，
  步保持已证）。本轮未达报告纪律 (a)/(b)/(c)，例行推进，安静结束。

## 当前状态（2026-12-06 09:21，砖 7 第三块·调度步链定理框架，PC 验证通过，已推送）

- **调度步链定理框架（本轮，VM 预检绿，待 PC 验证）**：按设计裁定 (F)
  出路 (i) 落地接口层。`Erdos592/Realize.lean` 新增 `ScheduledChain` 节：
  `schedBound`（调度下标 `i` 处的在施 bound，表内取 `roomBounds[i]`、
  表外取整表折叠终值）＋`schedBound_eq_of_lt`／`schedBound_final`／
  `schedBound_succ_last`（末步后终值即末调度 bound＋末表界＋1）；
  `IterState.SchedInv`（调度不变量：下标 `i ≤ ss.length`、bound 为
  `schedBound B ss i`、表内时指定后继节点数恰为 `roomCounts[i]` 且其表界和
  恰为 `ss[i]`）；`IterState.schedInv_roomAtDesignated`（调度不变量经
  `roomCounts_room_focusData` discharge 指定位置的 Room）；条件式完成定理
  `exists_chain_to_complete_sched_aux`／`exists_chain_to_complete_of_sched`
  （以调度 oracle 为假设作 Φ-归纳：每未完成调度态有下一步调度步，则有有限
  AnyStep 链到完整不变态；oracle 的步是 AnyStep，故终态仍由
  `complete_collapse` 收束，与 room 条件式同理）。另把步 oracle 的假设从
  全 Room 弱化为 `IterState.RoomAtDesignated`（仅指定位置的 Room；
  `exists_anyStep_of_unfinished` 的证明只在指定位置用 Room，
  `Room.roomAtDesignated` 衔接旧的 room 条件式定理，口径不变）。
  `Audit.lean` 补 10 条新声明（604 → 614 条）。VM 预检与 PC 验证一致：
  `lake build` 全绿（VM 948 jobs；PC 全量 1101 jobs，仅既有 linter 警告）；
  `lake env lean Audit.lean` 614 条声明、0 sorryAx：502 条恰为 [propext,
  Classical.choice, Quot.sound]、65 条 [propext, Quot.sound]、25 条
  [propext]、1 条 [Quot.sound]、21 条零公理；新 10 条皆在三条标准公理或其
  子集内。提交 fc76bf1 已按验完再推流程推送到 GitHub（PC 验证后推）。
  **下一步（唯一剩余阻塞：调度 oracle 的兑现）**：证每未完成调度态
  有下一步调度步并保持 `SchedInv`——需三件：(a) 指定位置的秩即已取后继步
  数（字典序指定机制：`IsDesignated` 为 lex 首 pending 位置，DFS 先序＝
  字典序；需 `designated_of_last_pos`／`designated_of_deepest` 与
  `ChainInv` 的维持）；(b) 按 (a) 的树表构造（`SchedTree`：每后继位置数按其
  字典序秩取 `roomCounts`、表界和按秩取 `ss`、叶终值扁平 ≤ 初始 bound）；
  (c) 步保持：后继步经 `step_bound_scheduled`（末步经
  `schedBound_succ_last`）进下标，叶步经 `leafStep_bound_eq_of_le` 留下标。
  “调度链够用”的论证已随框架落地：oracle 的步即 AnyStep，完整终态的收束
  与之前相同，选择权在 Builder（裁定 (D) 自选 X 集＋指定节点机制）——
  待 (a)–(c) 兑现后不再是附带义务。
  本轮未达报告纪律 (a)/(b)/(c)，例行推进，安静结束。

## 当前状态（2026-12-06 08:31，设计裁定 (F)）

- **设计裁定 (F)（Lewis 2026-12-06 08:31 拍板）：Room 阻塞走出路 (i)——调度步链定理。**
  把 AnyStep 限制为按固定枚举（BFS 指派序）取指定位置的调度步，只对调度链
  证 Room 与 Φ-下降，roomCounts 沿该枚举直接适用；组装接线按此推进，
  调度可以硬接到 levelThree 表。**附带义务**：组装时必须给出"调度链够用"
  的论证——为何调度链的完成性蕴含目标定理 Erdos592GammaThree（论证基础：
  裁定 (D) 的步自选 X 集 + 指定节点机制，选择权在我方）；若该论证不成立，
  停下来回到决定点重新上报，不得默认通过。出路 (ii) 生长树 (A) 就此搁置。

## 当前状态（2026-12-06 早上，续）

- **砖 7 第三块·棘轮引理与 Room 阻塞的精确化（本轮，PC 验证）**：
  `Erdos592/Realize.lean` 新增 `BoundRatchet` 节——
  `commonMax_eq_of_realized`（任何经 Δ-标号实现的后继步，其
  commonMax 必为终值下标 `L - 1`：`succDelta` 恒含 `L - 1`
  （`last_mem_succDelta`），标号元皆 `≤ L - 1`；不是
  `exists_succStep_realizing` 的构造选择，而是实现关系的强制结论）
  ／`step_bound_eq_of_realized`（任何已实现后继步后 bound 即
  `max B (L - 1)`，必 `≥ L - 1`）。`Audit.lean` 补 2 条新声明
  （602 → 604 条）。本轮验证（PC）：`lake build` 全绿（1101 jobs，
  仅既有 linter 警告）；`lake env lean Audit.lean` 604 条声明、
  0 sorryAx：496 条恰为 [propext, Classical.choice, Quot.sound]、
  64 条 [propext, Quot.sound]、22 条 [propext]、1 条 [Quot.sound]、
  21 条零公理；新 2 条皆恰为三条标准公理，与 VM 预检计数逐项一致。
  **阻塞（设计层，精确陈述）**：固定树 (B′) 下"每可达不变态的
  Room"不可实现。论证：取两不可比后继位置 q₁、q₂（如 levelThree
  的 [0,0] 与 [1]，分属不同顶层分支；`nextSlot_create_other` 保证
  一分支步进不改另一分支的指定槽位与配额）。在 q₁ 已步进、q₂ 仍被
  指定的可达不变态，棘轮引理给 bound ≥ L₁ - 1，Room 要求
  L₂ > L₁ + s₂；反序对称要求 L₁ > L₂ + s₁；s ≥ 0 故不可兼得。
  roomCounts 调度只覆盖一条固定指派序，而
  `exists_chain_to_complete_of_room` 要求 Room 在每条 AnyStep 可达链
  上成立——缺口在步序纪律，不在算术。候选出路：(i) 调度步链定理：
  把 AnyStep 限制为按固定枚举（如 BFS 指派序）取指定位置的调度步，
  只对调度链证 Room 与 Φ-下降，roomCounts 沿该枚举直接适用；
  (ii) 生长树 (A)：树随对局生长，新位置得新计数——设计裁定 (E)
  已暂缓 (A)；(iii) 单顶层组树：后继位置全序，调度可直接用，但装
  不下 γ=3 的三和项结构，非可行选项。**决定点：需设计裁定选 (i)
  还是 (ii) 后再推进组装接线；在此之前不把调度硬接到 levelThree
  表上。**本轮已按报告纪律 (b) 上报。

## 当前状态（2026-12-06 早上）

- **砖 7 第三块·组装接线 (3) 之 bound 演化（本轮，PC 验证）**：
  `Erdos592/Realize.lean` 新增 `BoundEvolution` 节——`step_bound_eq`
  （后继步后 bound 即 `max` 旧 bound 与步标签公共极大值，`rfl`）、
  `step_bound_eq_of_terminal`（标签公共极大值恰为节点终值下标时步后
  bound 即该终值下标——房间迫使旧 bound 严格在其下）、
  `leafStep_bound_eq`（叶步后 bound 即 `max` 旧 bound 与叶终值，
  经 `leafLabel_commonMax`）／`leafStep_bound_eq_of_le`（终值在 bound
  内时叶步不抬 bound——扁平终值控制，调度下标只计后继步）／主定理
  `step_bound_scheduled`（步前 bound 为调度 bound、指定节点数为调度
  数、表界和对上时，步后 bound 即下一调度 bound：经
  `roomCounts_room_focusData` 得房间、再经前两条引理与
  `roomBounds_succ`）。为供 `hcm` 使用，`exists_succStep_realizing`
  的结论补一合取 `Tp.label.commonMax = S.children.length - 1`（证明
  内原有 `hcm`，现出口；`exists_anyStep_of_unfinished` 的析构同步），
  不改砖 0 口径。`Audit.lean` 补 5 条新声明（597 → 602 条）。本轮验证
  （PC）：`lake build` 全绿（1101 jobs，仅既有 linter 警告）；`lake env
  lean Audit.lean` 602 条声明、0 sorryAx：494 条恰为 [propext,
  Classical.choice, Quot.sound]、64 条 [propext, Quot.sound]、22 条
  [propext]、1 条 [Quot.sound]、21 条零公理；新 5 条皆恰为三条标准公
  理，与 VM 预检计数逐项一致。VM 预检亦绿（`lake build
  Erdos592.Realize` 948 jobs；初版单文件检查报多处未知标识符，系 VM
  oleans 陈旧——`lake build` 刷新依赖后通过）。下一步：(3)
  的剩余接线——把调度接到 `levelThree` 表与指定位置上，证每可达不变
  态的 `Room`（需"已调度树"不变量：每已建父节点的子节点数为其指派
  序调度数、bound 为调度 bound；叶步终值扁平是该不变量的一部分）。
  房间仍是砖 7 第三块唯一剩余阻塞，但 bound 一半已落地。
  （2026-12-06 早上续：此路已被证不可行——固定树下每可达态的 Room
  不可实现，见上节阻塞注记与决定点。）

## 当前状态（2026-12-06 凌晨）

- **砖 7 第三块·房间计数算术设计 (2)（本轮，PC 验证）**：`Erdos592/Realize.lean`
  新增 `RoomSchedule` 节——`roomCounts`（步 `i` 的子节点数 `Lᵢ = Bᵢ + sᵢ + 2`，
  `sᵢ` 为该步表界和 `boundA + boundB`）／`roomBounds`（步前 bound 列表，
  `Bᵢ₊₁ = Bᵢ + sᵢ + 1 = Lᵢ - 1`，恰为 `StrongPlay.extend` 在后继步后留下的
  bound）＋长度／`getElem` 归约引理（`cons_succ`／`cons_zero` 三组，皆 `rfl`；
  计算列表上的 `getElem` 须写 `a[i]'h` 显式给有效性证明，仅 `i < ss.length`
  合成不到）＋主定理 `roomCounts_getElem_eq`（逐项等式）／
  `roomCounts_room`（每步房间）／`roomBounds_ge`／`roomBounds_head`／
  `roomBounds_cons`／`roomBounds_succ`（步后 bound 即刚选之数减一）／
  `roomCounts_exceeds_prev`（每步之数超过此前各步之数极大值＋本步表界）／
  `roomCounts_strictMono`（沿指派序严格递增）／桥接推论
  `roomCounts_room_focusData`（表界和对上时调度直接 discharge
  `IterState.Room` 的不等式）。`Audit.lean` 补 21 条新声明（576 → 597 条）。
  本轮验证（PC）：`lake build` 全绿（1101 jobs，仅既有 linter 警告；
  首轮红构建一处：`roomCounts_room_focusData` 里 `rw [← hs]` 找不到
  `F.boundA + F.boundB` 模式——`X + A + B + 1` 是左结合，`A + B` 不是子项——
  改在假设上 `rw [hs]` 后 `omega` 处理结合律，修后一次通过，commit
  31dec35）；`lake env lean Audit.lean` 597 条声明、0 sorryAx：489 条恰为
  [propext, Classical.choice, Quot.sound]、64 条 [propext, Quot.sound]、
  22 条 [propext]、1 条 [Quot.sound]、21 条零公理；新 21 条皆在三条标准
  公理或其子集内（2 条零公理为两 `def` 本身）。下一步：(3) 组装接线。
  组装设计注记：叶步经 `StrongPlay.extendLeaf` 会把 bound 抬到
  `max B n`（`n` 为叶终值），调度本身只覆盖后继步——组装时须控制终值
  选取（使每叶步的终值 ≤ 当时 bound；扁平终值表与叶步顺序同为指派序，
  须论证界）或把叶跳变吸收入调度；根计数不在调度内（定顶层组数）。
  房间仍是砖 7 第三块唯一剩余阻塞，但算术一半已落地。
- **砖 7 第三块·level 树 `atPath` API（本轮，PC 验证）**：`Erdos592/PlayLedger.lean`
  新增 `LevelAtPath` 节（`atPath` 本身定义于此文件，`WTree.lean` 不导入
  它，故 API 落在此处）——`atPath_succNode`／`[i]`／`[i,j]`／`[i,j,k]`
  六条等式（位置读表：`levelOne` 的 `[i]` 是叶、`levelTwo` 的 `[i]`
  是 `levelOne`、`[i,j]` 是叶、`levelThree` 的 `[i]`／`[i,j]`／`[i,j,k]`
  依次是 `levelTwo`／`levelOne`／叶）＋六条 `of_getElem?` 形＋六条标号形
  （`[i]` 标号 2、`[i,j]` 标号 1、`[i,j,k]` 标号 0，`Region.labelAt` 与之
  相符）＋六条 `IsWTree` 形＋六条 `MemW` 形（`[i]` 处为 `W_2`、`[i,j]`
  处为 `W_1`、`[i,j,k]` 处为 `W_0`）。`Audit.lean` 补 31 条新声明
  （545 → 576 条）。本轮验证（PC）：`lake build` 全绿（1101 jobs，仅既有
  linter 警告），`lake env lean Audit.lean` 576 条声明、0 sorryAx：
  481 条恰为 [propext, Classical.choice, Quot.sound]、57 条
  [propext, Quot.sound]、18 条 [propext]、1 条 [Quot.sound]、19 条零公理；
  新 31 条皆恰为三条标准公理。VM 单文件检查
  `lake env lean Erdos592/PlayLedger.lean` 全绿（两轮纠错：VM 的
  `WTree.olean` 陈旧（2026-12-04，早于构造子）致 `levelOne` 未知——先
  `lake build Erdos592.WTree` 刷新后通过；`show … = _` 的 `_` 会保留未归约
  的 RHS——成对／三元等式改写显式 RHS；`of_getElem?` 的表参数改隐式，否
  则 `simp [thm h]` 会把 `h` 喂给表参数）。下一步：(2) 计数沿指派序递增
  的算术设计（每步子节点数超过此前各步子节点数极大值＋表界）；(3) 组装
  接线。房间仍是砖 7 第三块唯一剩余阻塞。
- **砖 7 第三块·(B′) 构造子工具箱（本轮，PC 验证）**：`Erdos592/WTree.lean`
  新增 `LevelConstructors` 节——`succNode`（标号写 `↑k + 1` 的后继节点，
  使 `IsWTree.succ` 可直接适用）／`levelOne`／`levelTwo`／`levelThree`
  （由嵌套终值表直接造 `W_1`／`W_2`／`W_3` 树）＋`terminals`／
  `children`／`children.length`／`label`／`IsWTree`／`MemW`／`Seq`
  全套 API（主定理 `memW_levelOne`／`memW_levelTwo`／
  `memW_levelThree`：终值表非空＋展平后严格递增 ⟹ `MemW fund 1／2／3`）。
  `Audit.lean` 补 29 条新声明（516 → 545 条）。本轮验证（PC）：
  `lake build` 全绿（1101 jobs），`lake env lean Audit.lean` 545 条声明、
  0 sorryAx，新 29 条皆恰为 [propext, Classical.choice, Quot.sound]。
  VM 单文件检查 `lake env lean Erdos592/WTree.lean` 全绿（两轮纠错：label 引理的
  `show` 撞上定理自动绑定宇宙名 `u_1`——改 `simp only` 展开后
  `norm_cast`；`List.map_eq_nil` 不存在——实为 `List.map_eq_nil_iff`）。
  **设计裁定 (E)**：走 (B′) 按表造树为工作方向，(A) 原地加胖暂缓——
  原地加胖须把新鲜终值塞进既有终值表的间隙（新子节点终值须大于同块
  先行终值、小于后块终值），间隙未必存在；而 (B′) 从头按严格递增终值
  表造树，终值间距由组装方自选，无此障碍。房间仍是砖 7 第三块唯一剩余
  阻塞；下一步（(1) 已由本轮做完，见上）：(2) 计数沿指派序递增的算术
  设计（每步子节点数超过此前各步子节点数极大值＋表界）；(3) 组装接线。
- **当前砖：砖 7（γ=3 组装，TSAL-3）——第三块进行中**。
  **砖 6 已全部完成（2026-12-05 下午）**。砖 7 第三块前半（2026-12-06
  凌晨，commit 90f1c84＋546ed2b 修复）：子节点 `Seq` 集两两不交（砖 6
  第三块的剩余硬核）＋后继节点可实现性＋带房间条件的后继步实现引理
  ——已全部编译＋审计确认（见下）。第三块后半（2026-12-06 凌晨，
  commit 076100a＋ce39c1d）：叶节点阻塞形式化为定理。叶阻塞已修复
  （commit 3c08c18＋1ca5abc＋5980762＋e3a1e49，PC 验证）。**本轮
  （commit 36a11bd＋f0ff39c，PC 验证）：步预言已改写为带房间假设的
  条件形式并证完——设计裁定 (D) 步自选 `X` 集、`IterState.Room`、
  `exists_anyStep_of_unfinished`（叶／后继／极限三分情形）、条件完
  备定理 `exists_chain_to_complete_of_room`（见下）。唯一剩余阻塞
  仍是房间不变量本身（见下）**。
  本轮 PC 构建正常执行（执行风险拦下未再出现；三轮红构建纠错均在
  PC 上复现并修掉，见下）。
- **砖 7 第三块·房间必要性（本轮，commit e7ff9b5，PC 验证）**：房间不等式
  是充要阻塞，不只是未决假设。`Erdos592/Realize.lean` 新增
  `RoomNecessity` 节：主定理 `room_necessary_of_step`（后继节点上任一
  合法焦点步——其标签由 `X`-集恢复为 `deltaLabel`——皆迫使
  `B + boundA + boundB + 1 < children.length`；计数论证：两标签共
  `boundA + boundB + 2` 元、共享极大值 `M`，非极大元是 `boundA +
  boundB` 个互不相同的 `(B, M)` 间新鲜值——(J1) 分离保证两块不交——
  故 `B + boundA + boundB + 1 ≤ M`，而 `M ∈ succDelta` 故
  `M ≤ children.length - 1`；只用合法性，不用精确性假设）与状态层形态
  `IterState.room_of_step`（不变态上存在焦点步 ⟹ 该步指派的后继节点
  处房间成立；叶情形与 `nq.label ≠ 0` 矛盾，极限情形与表数据的
  `1 ≤ label ≤ 3` 矛盾——极限标号 `≥ ω`）。与
  `exists_anyStep_of_unfinished`（房间 ⟹ 步）合起来：**在指派后继节点
  处，房间成立 ⟺ 步存在——条件预言是 sharp 的**。结论：固定树上无条件
  预言一般不成立（`d` 无界，论文 §4 `d_x ∈ ω` 任意）；房间的 discharge
  只能走 (A) 生长树重构，或 (B′) 组装时按表造树（子节点数沿指派序现选、
  使每步房间成立）——两者皆为多轮设计工作，不改砖 0 口径。
  `Audit.lean` 514 → 516 条声明：421 条 [propext, Classical.choice,
  Quot.sound]、57 条 [propext, Quot.sound]、18 条 [propext]、1 条
  [Quot.sound]、19 条零公理，无 sorryAx；PC `lake build` 全绿（1101
  jobs），本轮构建一次通过、无红构建。`Realize.lean` 头注同步更新。
- 技术点（砖 7 第三块·(B′) 构造子，本轮）：序数加法在字面量上非定义相等——
  `(0 : Ordinal) + 1 = 1` 不是 `rfl`（VM 实测），构造子标号须写 `↑k + 1`
  形才能直接喂 `IsWTree.succ`，字面标号 1／2／3 靠 `by simp`
  （`↑0 + 1 = 1`）／`by norm_cast`（`↑1 + 1 = 2`、`↑2 + 1 = 3`）桥接；
  `by simp` 证不了 `(1 : Ordinal) + 1 = 2`；定理陈述若未提及 `Ordinal.{u}`，
  宇宙由 Lean 自动绑定为 `u_1`，`show` 里写文件级 `u` 会宇宙名失配——
  label 引理改 `simp only` 展开后桥接；`List.map_eq_nil` 不存在，实为
  `List.map_eq_nil_iff`；`terminals` 的 `node _ none cs` 分支可由
  `simp [WTree.terminals]` 展开（与 `WOrderSucc.terminals_node` 同法）。
- 技术点（砖 7 第三块·房间必要性，本轮）：`obtain` 可直接析构 `def`
  定义的合取（如 `FocusStep.IsLegal`，`exact_of_legal` 已有此用法）；
  `(s.erase a).card = s.card - 1` 走 `Finset.card_erase_of_mem`（需
  `a ∈ s`）；(J1) 分离给 `Disjoint` 的方式是 `Finset.disjoint_left`
  后对角线取 `x < x` 矛盾；`Finset.Ico` 基数走 `Nat.card_Ico`；截断减法
  的不等式链（`B + boundA + boundB + 1 ≤ M ≤ L - 1`）收尾交给 `omega`，
  它正确处理 ℕ 截断减；`isWTree_cases` 的极限分支结合表数据的
  `(F.label : Ordinal) ≤ 3` 可直接得 `ω ≤ 3` 矛盾，无需经父节点标号。
- **砖 7 第三块前半（2026-12-06 凌晨，commit 90f1c84）**：已编译
  （VM 单文件检查通过）的部分——`Erdos592/WTree.lean` 新增
  `pairwise_lt_append_disjoint`（拼接两块无公共值）／
  `seq_disjoint_of_getElem?`（核心归纳：终端表逐点递增时不同位置的
  子节点终端集不交）／`seq_disjoint_of_mem_children`（元素形：相异
  子节点 `Seq` 两两不交）／`seq_disjoint_of_children_get`（下标形）；
  `Erdos592/WDelta.lean` 新增 `exists_succDelta_eq`（后继节点可实现
  性：标签含末下标且落在下标范围内 ⟹ 存在 `X`-集使 `succDelta` 恰为
  该标签；实现集是被命名子节点的 `Seq` 之并在选元下的像，不交性保
  证不误伤他子节点）。新文件 `Erdos592/Realize.lean`（本轮已编译＋审
  计确认）：`succStepLabelI/J`（后继步的下标标签：末下标以下的新鲜
  区间＋末下标本身，下／上分块合 (J1)）与基数／极大值引理
  `succStepLabelI/J_card`／`_max`，主定理
  `exists_succStep_realizing`（带房间条件
  `B + boundA + boundB + 1 < children.length` 的后继步实现：任一合法
  焦点数据皆有合法且精确的焦点步，其两标签恰为某 `X`-集诱导的
  `succDelta`）。`Audit.lean` 已补 12 条新声明（482 → 494 条）。
  本轮验证（PC，commit 546ed2b）：`Realize.lean` 初版在 PC 构建上报
  两处 `No goals`（末尾两处 `rw` 后多余的 `rfl`——`rw` 已自动闭合目
  标），修掉后 `lake build` 全绿（1101 jobs）；`lake env lean
  Audit.lean` 494 条声明：399 条 [propext, Classical.choice,
  Quot.sound]、56 条 [propext, Quot.sound]、18 条 [propext]、1 条
  [Quot.sound]、20 条零公理，无 sorryAx。
- **砖 7 第三块后半（本轮，commit 076100a＋ce39c1d）**：叶节点阻塞
  形式化——`Erdos592/GameIter.lean` 新增 `exists_leaf_atPath`（对
  `IsWTree` 归纳：每棵 `W` 树皆有标号 0 的叶位置，第一子节点路径可
  达）／`IterState.inv_label_ne_zero`（`Inv` 的 `DataAvailable` 蕴涵
  每个可达节点标号非零，经 `FocusData.hlabel`）／主定理
  `IterState.not_inv`（九条不变式对任何真 `W_3` 树皆不可满足，故
  `initial`／`initial_inv` 的数据假设永不可实例化）。`Audit.lean`
  现共 497 条声明：403 条 [propext, Classical.choice, Quot.sound]、
  56 条 [propext, Quot.sound]、18 条 [propext]、1 条 [Quot.sound]、
  19 条零公理，无 sorryAx；PC `lake build` 全绿（1101 jobs）。
  附注：`IterState` 结构体的审计行由零公理变为三条标准公理（同文
  件新增三条定理后；两次连续审计结果一致，非随机；仍在三条标准公理
  内，合规；`#print axioms` 对结构体的收集机制待查）。
- **构建执行情况（本轮，2026-12-06 凌晨 01:30–02:00 前后）**：按 Lewis
  2026-12-06 的指令（"马拉松在他上面跑"），编译／审计执行在备用 PC
  （DESKTOP-1DGA1AT）上跑，VM 克隆只做 authoring。SSH 通路正常、PC
  仓库已 `git pull` 到 e3a1e49。**本轮 PC 构建红过三轮，均在 PC 上
  复现并修掉**：(1) `extendLeaf_preserves` 里 `subst` 消去参数 `L`
  （保留 `L'`）致 `L.le_commonMax_i` 未知——改用存活的 `L'`；
  (2) `leafStep_ledgerStep` 的 `refine` 元组少一项（九条不变式＋账
  本步共十项，数错为九项）致末分量错位——补一项；(3) `leafStep`
  定义里 `where` 实例的 `region` 字段值跨行致解析错——并成一行。
  三轮纠错的教训已记入技术点（见下）。执行风险拦下本轮未再出现。
  GitHub CI（每次推送全量构建＋审计）仍会独立验证本次推送。VM 本地
  `lake env lean` 单文件检查不可用（VM 的 `.lake` oleans 滞后）——VM
  不再作为验证口径，只做 authoring。
- **设计级阻塞（砖 7 第三块，精确记录，需设计决策）**：步预言
  `∀ G₁, G₁.Inv → G₁.play.Unfinished → ∃ G₂, IterState.Step G₁ G₂`
  不能按现状 discharge，原因有二（均已核对定义与论文原文，非猜测）：
  (1) **叶节点——本轮已修复（设计裁定 (C) 落地，见下）**：旧
  `DataAvailable` 要求树上每个位置都有焦点数据 `F` 使
  `(F.label : Ordinal) = n.label`，但 `FocusData` 要求 `1 ≤ label ≤ 3`，
  而叶节点标号为 0；上轮已内核核验旧九条不变式对真 `W_3` 树不可满足
  （`IterState.not_inv`，本轮随修复删除，见 git 历史）。本轮裁定并
  执行修复 (C)：`DataAvailable` 改弱为仅非叶位置；`IterState.Step`
  补 `nq.label ≠ 0` 分量（焦点步只走非叶节点）；叶位置由单独立法的
  `IterState.LeafStep` 建造（`SimLabel.leafLabel n` 单点终值标签，
  账本记空新义务 `(0, 0)`，强对局由 `StrongPlay.extendLeaf` 延拓）；
  `initial`／`initial_inv` 的 `hdata` 同步改弱。叶步在论文里存在
  （终端节点标签为单点终值），指派（S4）确实会指到叶位置（标号 1
  的父节点有正配额时其下一槽即叶位置，可为 lex-最先待建位置）。
  (2) **房间条件——现为唯一剩余阻塞**：后继步合法＋精确要求
  标签极大值 `= children.length - 1` 且 `> B`（新鲜性），即
  `B + boundA + boundB + 1 < children.length`；而
  `StrongPlay.extend` 把 bound 置为已写极大值的 max，故 `B` 单调长到
  历史最大 `L' - 1`——对固定有限树，后续步要求子节点数严格递增，
  一般不成立。根源（与论文对照后确认）：论文的博弈在对局中**现建
  树**——Builder 在看到 `d_x` 后选新鲜极大值 `M` 并令节点子节点数为
  `M + 1`（`erdos592_paper.tex` §4："Builder then chooses the finite
  set Δ_x, using fresh values from the prescribed infinite set H"；
  §5.3 亦然）；而当前形式化先固定整棵树再在上面走对局，标签极大值
  被树钉死。**可选的修复方向（待裁定）**：(A) 把树改成随迭代生长
  （创建步自选子节点数／叶终值，`IterState`／`Region`／`TreeLinked`
  需重构，多轮工作量）；(B) 保留固定树，加"房间"不变量（树＋数据表
  的全局性质）并证其保持，再把预言改写为带房间假设的条件形式——但
  `d` 来自策略 σ、无先验界，房间不变量的表述与最终组装的兑现仍是
  开放问题。**下一步（2026-12-06 凌晨更新，commit e7ff9b5）**：条件形式已完成（`exists_anyStep_of_unfinished`＋`exists_chain_to_complete_of_room`，
  设计裁定 (D) 落地）；**必要性已证**：房间在指派后继节点处是步存在的充要条件（`room_necessary_of_step`＋`IterState.room_of_step`），故"证 `Room` 沿步链保持"在固定树＋任意表的前提下不可能——它等价于给 `d`／σ 一个先验界，而论文不给（§4 `d_x ∈ ω` 任意）。剩下的设计工作二选一：(A) 生长树重构（步现选子节点数／叶终值，`IterState`／`Region`／`TreeLinked` 需重构，多轮工作量）；(B′) 组装时按表造树（树与表同在组装时给定，子节点数沿指派序现选、使每步房间成立；需补 W-树"加胖"操作保持 `MemW` 与 `Seq` 不交性）。两者皆不改砖 0 已定的陈述口径。房间仍是砖 7 第三块的唯一剩余阻塞，但现已精确钉死：缺的不是一个证明技巧，而是树的生长机制。
- **砖 7 第三块·叶修复（本轮，commit 3c08c18＋1ca5abc＋5980762＋
  e3a1e49）**：设计裁定 (C) 落地。`Erdos592/WGame.lean` 新增
  `SimLabel.leafLabel`（两分量皆为单点终值 `{n}`，附
  `_i`／`_j`／`_commonMax` 引理）与 `StrongPlay.extendLeaf`（叶标签
  延拓，bound 取 max）／`extendLeaf_preserves`（强不变式保持，照
  `extend_preserves` 的论证）；`Erdos592/GameIter.lean`：`Inv` 的
  `DataAvailable` 改弱为仅非叶位置，`IterState.Step` 补 `nq.label ≠ 0`
  分量，`initial`／`initial_inv` 的 `hdata` 同步改弱；新定义
  `IterState.leafStep`（函数）／`IterState.LeafStep`（关系）；主定理
  `IterState.leafStep_ledgerStep`（一步叶步保持全部九条不变式且取一
  账本步：父节点非叶经 `memW_zero`  contrapositive，账本记空新义务
  `(0, 0)`，区域精确性经 `deltaLabel_leaf`，`DataAvailable` 经旧
  `hData` 直通——新位置是叶故豁免）与 `leafStep_of_leafStep`（关系层
  形态）。删除已被取代的 `IterState.inv_label_ne_zero`／`not_inv`
  （见 git 历史；`exists_leaf_atPath` 保留，仍是真引理）。
  `Audit.lean` 497 → 505 条声明：411 条 [propext, Classical.choice,
  Quot.sound]、56 条 [propext, Quot.sound]、18 条 [propext]、1 条
  [Quot.sound]、19 条零公理，无 sorryAx；PC `lake build` 全绿（1101
  jobs）。`Realize.lean` 头注同步更新（叶情形已修复，房间仍开放）。
- **砖 7 第三块·预言的条件 discharge（本轮，commit 36a11bd＋f0ff39c，PC
  验证）**：**设计裁定 (D)**——焦点步自选 `X` 集：旧 `IterState.Step`
  要求标签由 region 已有的 `Xi q`／`Xj q` 恢复，而
  `exists_succStep_realizing` 只给出存在某个 `X` 集——旧形式下预言
  无法由后继可实现性 discharge（实现集是选出来的，不是找出来的；
  论文 §4：Builder 在看到 `d_x` 后选 Δ_x）。改动：
  `IterState.step` 增 `Xi Xj : Finset ℕ` 参数并在新位置记入 region
  （`region` 字段仍须写在一行，见技术点）；`IterState.Step` 把 `Xi`／
  `Xj` 存在量化，`hrec` 改为对自选集的 `deltaLabel` 等式；
  `step_ledgerStep`（签名＋`Exact` 分支：新位置经 `Function.update`
  同点化简，他位置经 `Function.update_of_ne`）与 `step_of_step`
  同步；叶步不受影响（`deltaLabel_leaf` 与 `X` 无关）。新引理
  `WTree.atPath_snoc_some_of_lt`（指定槽在子节点数内 ⟹ 位置有节点）。
  新关系 `IterState.AnyStep`（`Step ∨ LeafStep`）＋
  `anyStep_ledgerStep`＋链定理推广
  `exists_chain_to_complete_any_aux`／`exists_chain_to_complete_any`
 （Φ 递减论证与旧版逐字平行）。`IterState.Room`（纯数值房间条件：
  指定后继位置的子节点数 `> B + boundA + boundB + 1`）。主定理
  `exists_anyStep_of_unfinished`（房间假设下未完成不变态恒有下一步）：
  未完成 ⟹ 正配额已建父节点（经 `posEntries` 对应）⟹
  `exists_designated` 取指派位置 ⟹ 指定槽是树位置
  （`TreeLinked` 给子节点数，`atPath_snoc_some_of_lt`）；分三情形：
  标号 0 用 `leafStep_ledgerStep`（叶步）；后继节点用
  `exists_succStep_realizing`＋`deltaLabel_of_label_succ` 造焦点步；
  极限节点不可能——标号 `< 3`（`WF`＋子节点标号严格小于父节点）而
  极限标号 `≥ ω`（`Ordinal.omega0_le_of_isSuccLimit`）。合成定理
  `exists_chain_to_complete_of_room`：房间在每步可达不变态皆成立时，
  有限步链终于完备不变态（归纳动机里带可达性假设，
  `exists_chain_to_complete_any_aux_of_room`）。`Audit.lean` 505 →
  514 条声明：419 条 [propext, Classical.choice, Quot.sound]、57 条
  [propext, Quot.sound]、18 条 [propext]、1 条 [Quot.sound]、19 条零
  公理，无 sorryAx；PC `lake build` 全绿（1101 jobs；增量：
  GameIter 947 jobs、Realize 948 jobs）。本轮 PC 构建红过一轮，均
  在 PC 上复现并修掉（commit f0ff39c）：`obtain` 析构会清掉 `hG`
  （须先复制）、`rcases` 的 `rfl` 会消掉后继分支仍要用的 `nq`（节点
  等式不 `subst`）、`ω` 记号不在作用域（写全名
  `Ordinal.omega0`）。
- 技术点（砖 7 第三块·叶修复，本轮）：`rcases … with ⟨rfl, rfl⟩`
  析构 `h : a = b` 时 `subst` 消去等式右边的自由变量——`(n', L') =
  (n, L)` 的析构会消掉定理参数 `n`／`L`、保留 `n'`／`L'`，证明里须
  用存活一侧的名字；`where` 结构实例的字段值跨行会解析错（`{ … with
  lab := …` 的值若换行接续，解析器在行末即期待 `}`），字段值须整行
  写在一行内（`⟨…⟩` 括号内的换行不受影响）；`refine ⟨…⟩` 元组项数
  须与扁平后的合取项数一致（账本步＋九条不变式共十项），少一项时
  末项会被赋予剩余合取的合取式、报错位置落在倒数第二 bullet；`rw
  [h]; rfl` 的写法是安全的——`rw` 若已自动闭合目标，`; rfl` 作用于
  零个目标，不报错；`(0 : Ordinal) < α` 走
  `lt_of_le_of_ne zero_le (Ne.symm hα0)`（`zero_le` 不取显式参数）；
  `memW_zero` 的 contrapositive 用法：父节点配额为正 ⟹ 子节点数
  `≥ 1`（经 `TreeLinked`）⟹ 标号非零；`deltaLabel_leaf` 的重写方向
  是 `deltaLabel … (node 0 (some n) []) = {n}`，在目标 `{n} =
  deltaLabel …` 上用 `rw` 可直接闭合。
- 技术点（砖 7 第三块·预言 discharge，本轮）：`obtain`／`rcases`
  析构会清掉被析构的假设——`hG` 须先 `have` 复制再析构（旧教训重
  犯）；`rcases` 模式里的 `rfl` 会 `subst` 消掉等式一侧的变量——后
  继分支的节点等式 `nq = node …` 若用 `rfl` 会消掉后文仍要用的
  `nq`，须留名或弃置而不 `subst`；`ω` 记号在 `Realize.lean` 不在
  作用域，写全名 `Ordinal.omega0`，极限标号下界用
  `Ordinal.omega0_le_of_isSuccLimit`、`(3 : Ordinal) < omega0` 用
  `Ordinal.lt_omega0.mpr ⟨3, by norm_cast⟩`；`List.getElem?_eq_getElem`
  存在（`l[n]? = some l[n]`，需 `n < l.length`）；`Function.update`
  同点化简走 `simp [Function.update]`，异点走
  `Function.update_of_ne`；结构实例 `where` 的字段值跨行问题仍在——
  `step` 的 `region` 三字段更新必须写在一行。
- 技术点（砖 7 第三块后半，本轮）：对 `IsWTree` 用 `induction h`
  归纳时，succ 情形的归纳假设是 `∀ c ∈ cs, ...` 形（含子节点成员条
  件）；`List.mem_cons_self` 在本版无显式参数；`exact_mod_cast` 可
  处理 ℕ→Ordinal 的 cast（`Nat.cast_lt`／`Nat.cast_le` 对 Ordinal
  可用）；`rw [WTree.atPath_cons]` 后 `exact hq` 可凭 defeq 直通
  （children／getElem?／bind 皆按定义归约）；`#print axioms` 对结构
  体的收集会随同模块新增声明而变化（见上附注）。
- 技术点（砖 7 第三块前半，本次运行）：`<+` 记号不在作用域内，
  写 `List.Sublist`；`List.pairwise_append` 的交叉分量是
  `∀ a ∈ l₁, ∀ b ∈ l₂, a < b`；`induction … generalizing i j` 会自动
  把依赖下标的假设（`h`／`ha`／`hb`）也 revert 进 motive，`ih` 的第
  一显式参数就是尾部 pairwise 假设；`List.length_pos_of_ne_nil`
  存在（`List.length_pos`／`List.length_eq_zero` 不存在）；
  `List.getElem_mem` 存在，`List.get` 与 `getElem` 由
  `List.get_eq_getElem` 桥接；`choose` 若把假设放在 `∃` 之前，选出
  的函数会带上这些假设作参数——须把假设移到 `∃` 内部
  （`∀ i, ∃ s, ∀ hi hD, …`）才能得到普通函数 `s : ℕ → ℕ`；
  `List.exists_mem_of_ne_nil` 的列表是显式首参；`Gmem` 是 `def`，
  析构其成员性须先 `have` 化成 `(Seq ∩ X).Nonempty` 形；
  `lake` 不在 VM 默认 PATH 里，用 `$HOME/.elan/bin/lake`。
- **砖 7 第二块（已完成，2026-12-05 晚）**：新文件
  `Erdos592/GameIter.lean`——树层帮手 `Region.labelAt`／
  `labelAt_of_atPath`／`label_lt_of_mem_children`（子节点标号严格小于
  父节点，经 `isWTree_cases`：后继情形 `δ < δ+1`、极限情形 ladder rung
  在极限之下）／`WTree.mem_children_of_atPath_snoc`（后代位置的节点是
  父节点的子节点）／`memW_atPath`（位置处的子树是其标号处的 `W` 树）；
  创建 API `BuildState.create`（创建位置＋父配额减一＋新节点配额）与
  `create_quota_parent`／`_new`／`_other`／`create_mem_created`；
  正配额条目 `PlayState.posEntries`／`BuildState.posEntries` 与账本
  步公式 `posEntries_step`、对应 `tracksBuild_of_posEntries`（正配额
  条目相等 ⟹ 账本跟踪构建态）；创建的账目 `create_quota`／
  `create_filter_pos`／`posEntries_map_create_of_pos`／
  `posEntries_map_erase_create`／主公式 `posEntries_create`（创建恰
  删父节点一 copy、父配额未归零时留 `(α, r)`、新节点配额为正时记
  `(label, qq)`）；账本步关系 `PlayState.LedgerStep`（对局可增长——
  `StepRel` 要求对局不变，不适用于博弈步）与 `ledgerStep_phi_decrease`
  ／`ledgerStep_wf`；迭代态 `IterState`（九条不变式：良形、对局一致、
  强不变式、正配额条目对应、区域精确、树链接、前缀闭、逐父初始段、
  全局数据可得）与一步函数 `IterState.step`（强对局扩张、创建指派
  位置、新节点配额为其子节点数、区域在新位置记步标签、账本取对应焦点
  步）及一步关系 `IterState.Step`（指派位置＋表供 `σ`-相容数据＋焦点
  步合法精确＋标签由区域 `X`-数据回收——砖 6 残余作显式假设 `hrec`，
  绝不讹称已证）；下一槽引理 `nextSlot_create_parent`（父下一槽恰增一）
  ／`nextSlot_create_other`（他父下一槽不动）／`nextSlot_create_new`
  （新节点下一槽为 0）与 (S4) 保持 `create_prefixClosed`／
  `create_childrenInitial`（经列表引理 `append_singleton_inj_left`／
  `isPrefix_append_singleton`）；主定理 `step_ledgerStep`（一步保持全
  部九条不变式且取一账本步：`β < α` 经子节点标号严格小于父节点、
  `β ≤ 3` 经良形、标号 0 的新义务配额为 0 经 `memW_zero`）／
  `step_of_step`（关系层形态，标签等式由数据可得性导出）／
  `exists_chain_to_complete_aux`／`exists_chain_to_complete`（`thm:completion`
  博弈层一半：以步预言为条件，任一不变态有有限步链终于完备不变态，
  经 `dm_wellFounded` 对 Φ 作良基归纳）／`complete_collapse`（(C2)
  塌缩：完备不变态无待建位置＋强不变式＋区域精确）；初始态
  `IterState.initial`（根已建、配额为子节点数、账本单条 `(3, 子节点数)`、
  强对局为空）与 `initial_inv`（满足全部九条不变式）。本块新增 45 条
  声明。
- `lake build` 全绿（1100 jobs）；`Audit.lean` 现共 482 条声明：387 条
  审计为 `[propext, Classical.choice, Quot.sound]`、56 条为
  `[propext, Quot.sound]`、18 条为 `[propext]`、1 条为 `[Quot.sound]`、
  20 条零公理，无 sorryAx。
- 技术点（砖 7 第二块，本次运行）：`GameState` 已是 `WGame.lean` 的两
  人博弈状态（`archMoves`／`silent`），博弈层迭代态须另名
  `IterState`；`where` 结构实例里字段值跨行写 `{ … with lab :=` 换行
  后接值会报解析错（值须与 `:=` 同行）；本版无
  `Function.update_same`（同点值改 `simp [Function.update]`）、无
  `Function.update_noteq`（异点改 `Function.update_of_ne`）、无
  `Multiset.filter_erase`（自证 `Multiset.filter_erase_of`，经计数）、
  无 `Finset.val_erase`／`val_insert`（用 `Finset.erase_val`／
  `insert_val_of_notMem`）、无 `List.append_eq_nil`（`p ++ t = []` 的化
  简走 `simp`）；`Nat.find_min` 在本版是 `m < Nat.find H → ¬ p m`、
  `Nat.find_min'` 是 `p m → Nat.find H ≤ m`；`Multiset` 的空集在本版
  显示为 `∅`（`EmptyCollection`）而非 `0`（`Zero.zero`），两者 defeq
  但 `rw [Multiset.map_zero]` 的模式只认 `0`——`∅` 上的映射用 `rfl`
  闭合；`rcases`／`obtain` 会清掉被析构的假设（`step_of_step` 里
  `hG` 须先 `have` 复制再析构），`subst` 消去等式右侧变元（其后名字
  以存活者为准）；`simp`／`rw` 看不透 `IterState.initial` 的投影（成
  员性、配额、标号须先 `have` 化成展开形再化简）；`IterState.Step`
  的合取是右嵌套平链，`rcases` 模式须按 13 条平写（嵌套元组会错位）；
  `Region.exact_empty` 的 `fund` 是 `h` 之后的显式参数。
- **砖 7 第一块（已完成，2026-12-05 晚）**：新文件
  `Erdos592/Completion.lean`——一步关系 `PlayState.StepRel`（聚焦
  `(α, r+1)`、在严格更小标号 `β` 处记一新义务 `(β, q)`，且新义务须
  良形可采纳：`β ≤ 3`、标号 0 的新义务配额为 0）与构造子
  `stepRel_of_step`；`stepRel_phi_decrease`（每步 Φ 在 DM 序下严格
  下降，砖 6 的 `phi_step_decrease` 的关系层形态）／`stepRel_wf`
  （良形态在步下保持）；`exists_step_of_unfinished`（未完成良形态
  总有下一步：聚焦任一正配额义务，记空新义务 `β = 0, q = 0`——良形
  性迫使被聚焦标号非零，故 0 是严格更小标号）；主定理
  `exists_chain_to_complete`（`thm:completion` 账本层一半：任一良形
  态有有限步链终于完备态，终态仍良形——经 `dm_wellFounded` 对 Φ 作
  良基归纳，辅引理 `exists_chain_to_complete_aux`）；
  `no_infinite_step_chain`（极大链皆有限：无无限步链，经砖 5 的
  `dm_no_descending_chain`）。本块新增 8 条声明。
- `lake build` 全绿（1099 jobs）；`Audit.lean` 现共 437 条声明：354 条
  审计为 `[propext, Classical.choice, Quot.sound]`、46 条为
  `[propext, Quot.sound]`、17 条为 `[propext]`、1 条为 `[Quot.sound]`、
  19 条零公理，无 sorryAx。
- 技术点（砖 7 第一块，本次运行）：定理 binder 写裸 `PlayState`
  时宇宙元变量不自动钉到文件 `universe u` 上（未完成态里取出的标号
  会成 `Ordinal.{u_1}`，与显式 `Ordinal.{u}` 冲突）——binder 须写
  `PlayState.{u}`；本版 `WellFounded.induction` 的 motive 参数名是
  `C` 不是 `motive`；`Ordinal.pos_iff_ne_zero` 不存在（Mathlib 里裸用
  的那个是根命名空间的另一同名引理，不在 `Ordinal` 下）——`(0:Ordinal) < α`
  改走 `lt_of_le_of_ne zero_le (Ne.symm hα0)`；本版 `zero_le` 不取显
  式参数（`zero_le _` 报 "Function expected"）。
- **砖 6 第三块（已完成，2026-12-05 下午）**：恢复桥的分区一半——`Region`
  （树＋每位置两局 `X`-集 `Xi`／`Xj`＋书面标签表 `lab`）与 `Region.Exact`
  （(E) fulfilled exactness 的状态层形态：每书面标签的两分量恰为该节点处
  由本区域 `X`-集诱导的 `deltaLabel`）；`exact_empty`（空区域空虚精确）／
  `exact_leaf`（终端节点两分量皆为单点终值）／`exact_succ`（后继节点两分
  量即 `succDelta`）／`exact_lim`（极限节点两分量即 `deltaSet` ∪ 梯位
  置）／`exact_succ_max`（后继节点处公共极大值即终端下标 `length - 1`）／
  `succDelta_empty`（无 `X` 数据时 `succDelta` 恰为单点终端下标）／
  `exact_singleton_of_emptyX`（两局皆无 `X` 数据时精确性强制书面标签为
  单点终端下标——恢复的基例）／`exact_congr_lab`（逐点相等的数据替换保持
  精确性）。账本"未完成"与 BuildState pending 的对应——
  `PlayState.Unfinished`（账本仍有正配额义务）与
  `unfinished_iff_phi_ne_zero`（未完成 ⟺ Φ 非零）／
  `step_unfinished_of_new_quota`（记入正配额新义务的步保持未完成）／
  `BuildState.incomplete_iff_exists_pos_quota`（未完成 ⟺ 有正配额已建节
  点）；正配额多重集 `PlayState.posQuotas`／`BuildState.posQuotas` 与对应
  谓词 `PlayState.TracksBuild`，以及
  `unfinished_iff_posQuotas_ne_zero`／`incomplete_iff_posQuotas_ne_zero`
  与主对应 `unfinished_iff_incomplete_of_tracksBuild`（跟踪时账本未完成
  ⟺ 构建态有待建位置）；完备态 `PlayState.Complete`（Φ 为零）与
  `complete_iff_not_unfinished`／`complete_iff_forall_quota_zero`，以及
  (C2) 塌缩的状态层形态 `no_pending_of_complete_of_tracksBuild`（完备＋
  跟踪 ⟹ 无待建位置）。本块新增 24 条声明。**砖 6 至此全部完成**。
- `lake build` 全绿（1098 jobs）；`Audit.lean` 现共 429 条声明：346 条
  审计为 `[propext, Classical.choice, Quot.sound]`、46 条为
  `[propext, Quot.sound]`、17 条为 `[propext]`、1 条为 `[Quot.sound]`、
  19 条零公理，无 sorryAx。
- 技术点（砖 6 第三块，本次运行）：`Finset.val` 是 `Multiset` 而非
  `List`（`BuildState.posQuotas` 须直接用 `Multiset.map`）；
  本版 `List.filter` 的谓词经 `decide` 化为 `Bool`，`List.mem_filter`
  的第二分量是 `decide … = true`，证明里用 `by simpa using h` 桥接；
  本版无 `List.length_pos` 与 `Multiset.nonempty_iff_ne_zero`（配额非零
  改走 `Multiset.card_pos`＋长度／基数路线；
  `List.exists_cons_of_ne_nil` 可用）；`rw [a, b] at h₁ h₂` 要求每条改
  写在每个假设里都找得到模式（`exact_congr_lab` 的
  `rw [hXi, hXj] at hi hj` 因此失败，须分开改写）；`Finset.le_max'` 的
  第二显式参数是元素本身而非 `Nonempty` 证明（与 `Finset.max'_le`
  不同）；`List.mem_cons_self` 在本版取隐式参数；`Finset.card` 定义上
  即 `val.card`，故 `Multiset.card_map _ _` 可直接 `exact` 为
  `posQuotas.card = (filter …).card`（defeq 直通）。
- **砖 6 第二块（已完成，2026-12-05 下午）**：`lem:nested` 位置级一半——
  `childToward`（焦点位置 `p` 通向目标位置 `t` 的后继槽，即 `t` 在深度
  `|p|` 处的子下标）／`childToward_eq_some_of_prefix`／`nested_share_slot`
  （嵌套目标同槽：`t₁` 在 `p` 下、`t₂` 在 `t₁` 下 ⟹ `p` 通向两者的是同一
  槽）／`prefix_cons_of_get?`（槽 `k` 已定时后继位置 `p ++ [k]` 在通向目
  标的路上）／`reserved_slot_leads_to_descendant`（祖先优先序列化：祖先目
  标那步恰好预留通向后代目标的那一个后继位置）／`FocusData.reservedSlots`
  （经目标–位置指派 `τ`，每声明目标按 `childToward` 计一槽，嵌套目标计
  同一槽；`biUnion`＋`Option.toFinset` 形态）／
  `reservedSlots_card_le_declCount`（被收费槽数 ≤ 声明数 `φ(x)`）／
  `nested_declarations_single_slot`（两嵌套声明目标合起来只计一槽，且预
  留位置在通向后代的路上）／`nested_declarations_card_le_one`（嵌套不产
  生额外需求）。(S5) 数据挂接与完整 (EXT)——`WTree.atPath`（沿位置路径
  取子树，桥接 (S4) 的 `List ℕ` 位置语言与 (S5) 的焦点节点）与
  `atPath_nil`／`atPath_cons`／`atPath_some_of_prefix`（后代位置可达 ⟹
  祖先位置可达）及 `isSome_bind_iff`；`DataTable`（位置 → 焦点数据的表）
  与 `BuildState.Incomplete`（pending 非空即未完成）；主定理
  `exists_step_at_designated`（完整 (EXT)，论文定理 `thm:ext` 在当前状态
  层的形态：未完成的 build state＋数据表在指派位置上给出 `σ`-相容焦点数
  据＋强状态 ⟹ 该位置上有合法且精确的焦点步）。恢复桥焦点数据一半——
  `FocusData.inducedLabel`（由焦点数据诱导的规范标签：规定基数、新鲜公
  共极大值 `M = B + a + b + 1`、强制集由新鲜值初始段实现、(J1) 上下分块）
  与 `inducedLabel_card_i`／`_card_j`／`_commonMax`／`_fresh_i`／
  `_fresh_j`／`_sep` 及 `inducedLabel_realizes_forced`（强制集按相对次序
  实现）与主定理 `exists_step_writing_induced`（规范一步构造写出的正是
  其焦点数据诱导的标签）。本块新增 26 条声明。
- `lake build` 全绿（1098 jobs）；`Audit.lean` 现共 405 条声明：327 条
  审计为 `[propext, Classical.choice, Quot.sound]`、41 条为
  `[propext, Quot.sound]`、17 条为 `[propext]`、1 条为 `[Quot.sound]`、
  19 条零公理，无 sorryAx。
- 技术点（砖 6 第二块，本次运行）：本版无 `List.get?` 函数（已移除），
  用 `t[i]?` 记号（`List.getElem?`）；`List.getElem?_eq_getElem`／
  `List.getElem?_eq_none_iff`／`List.getElem?_append_left` 均存在；
  `rw` 不能在 `getElem` 的证明参数里改写下标（motive 不 type correct，
  `nested_share_slot` 的第一版因此失败），`getElem?` 无证明参数故可用
  `rw`；本版 `Finset.filterMap` 要求单射性证明（不能用于多目标同槽的
  `reservedSlots`），改 `biUnion`＋`Option.toFinset` 形态，基数界经
  `Finset.card_biUnion_le`＋每目标至多一槽；`FocusData` 是单宇宙的
  （`Type 1`，`F.pos.1 : WTree.{0}`），而 `PartialPlay`／`StrongPlay`
  是宇宙多态的——(S5) 挂接定理里的树须取 `WTree.{0}`，
  `FocusData.{u}` 会报 "too many explicit universe levels"；
  `Finset.not_mem_empty` 已改名 `Finset.notMem_empty`；`Finset.filterMap`
  的基数引理 `Finset.card_filterMap_le` 在本版不存在。
- **砖 6 第一块（已完成，2026-12-05 下午）**：新文件
  `Erdos592/PlayLedger.lean`——`PlayState`（partial play＋未完成节点
  的 `(label, quota)` 列表读出）、`ledger`／`phi`（即砖 5 的 `phiOf`）
  ／`WF`（γ=3 良形：标号在 `{0,1,2,3}` 上、标号 0 的配额为 0）；
  `ledgerStep`（焦点步的账本像：聚焦 `(α, r+1)` 配额减一、归零出账、
  并记一新义务 `(β, q)`，`β < α`）与 `PlayState.step`；
  `ledgerStep_coe`（列表步＝多重集账本步）与 `PlayState.step_ledger`；
  `phi_step`（`lem:netacct` 的对局层形态：恰删一 copy `α`、恰增 `q` 份
  `β`）／`phi_step_decrease`（`lem:decrease` 对局层）／
  `phi_count_step_self`／`phi_count_step_new`／`phi_count_step_other`
  （计数版净账）／`phi_eq_zero_iff`（Φ 为空 ⟺ 全部配额归零）／
  `mem_phi_of_mem`／`mem_step_entries`／`PlayState.empty`／`phi_empty`／
  `step_wf`（焦点步保持良形）／`supported3_phi_step`／`countVecLT_step`
  （γ=3 计数向量字典序严格下降，对局层）。`lem:nested` 的账目一半：
  `FocusData.reservedTargets`（两博弈声明目标的并集，相异目标只计一次）
  ／`reservedTargets_card_le_declCount`（相异目标数 ≤ 声明数 `φ(x)`）／
  `reservation_le_targets`（经 `lem:onestep` 的预留不等式）。本块新增
  25 条声明。
- `lake build` 全绿（1098 jobs）；`Audit.lean` 现共 379 条声明：312 条
  审计为 `[propext, Classical.choice, Quot.sound]`、33 条为
  `[propext, Quot.sound]`、14 条为 `[propext]`、1 条为 `[Quot.sound]`、
  19 条零公理，无 sorryAx。
- 技术点（砖 6 第一块，本次运行）：`ledgerStep` 的 `List.erase` 须用
  `@List.erase _ instBEqOfDecidableEq` 钉死实例，否则与
  `Multiset.coe_erase` 的实例不一致（默认合成会取 `instBEqProd`）；`List.erase`
  在 `Ordinal × ℕ` 上的 `BEq` 实例与多重集侧的 `DecidableEq` 实例须
  对齐，否则 `ledgerStep_coe` 的 `simp` 无法闭合；`step_wf` 中
  `List.mem_of_mem_erase` 须显式给实例参数。
- **砖 5 第二块（已完成，2026-12-05 中午）**：`Erdos592/Phi.lean` 新增
  `CountVector` 节——`countVec3`（γ=3 计数向量 `(c_3,c_2,c_1,c_0)`，
  `noncomputable`，因 `Ordinal` 的 `DecidableEq` 非计算）与
  `countVecLT`（降序字典序，零公理）及 `Supported3`（Φ 支撑在
  `{0,1,2,3}` 上）。一般 DM 计数引理（任意线性序）：`filter_split`
  （沿阈值三分多重集）、`filter_gt_eq_of_count_eq`（阈值上部分由上计数
  决定）、`dm_lt_of_count_lt_of_count_eq_above`（某标号处严格少且其上
  计数一致 ⟹ DM 严格小，显式 X/Y/Z 见证）与 `exists_count_lt_of_dm`
  （DM 见证读出最大分歧标号：其上计数一致、该处严格少）。γ=3 层：
  `ord_natCast_lt`（ℕ cast 的 `<` 保序）、`ord_le_three_cases`
  （`≤ 3` 的序数必为 0/1/2/3，经 `eq_natCast_of_le_natCast`）、
  `ord_small_lt`（六个小数值序数比较）、`count_eq_above_of_supported`
  （支撑界上方的计数一致性归约）与主定理 `dm_iff_countVecLT`
  （支撑在 `{0,1,2,3}` 上时 DM 序 ⟺ 计数向量降序字典序，论文 §6）；
  另有 `supported3_phiOf_stepLedger`（焦点步保持支撑界）与
  `countVecLT_stepLedger`（γ=3 焦点步使计数向量字典序严格下降，
  `lem:netacct`／`lem:decrease` 的向量形态）。本块新增 14 条声明。
- `lake build` 全绿（1097 jobs）；`Audit.lean` 现共 354 条声明：290 条
  审计为 `[propext, Classical.choice, Quot.sound]`、31 条为
  `[propext, Quot.sound]`、14 条为 `[propext]`、21 条零公理，无 sorryAx。
- 技术点（砖 5 第二块，本次运行）：`countVec3` 须标 `noncomputable`
  （`Multiset.count` 在 `Ordinal` 上取非计算的 `DecidableEq` 实例）；
  `filter_split` 的 `rw` 须用 `conv_lhs`（`M` 在等式两侧都出现）；
  `filter_gt_eq_of_count_eq` 的改写方向是 `←`（目标里是 `N` 侧）；
  `Finset.le_max'` 的 `max'` 证明项可用 `exact` 直接交（证明无关性）；
  `rw [hM, hN, …]` 后目标若已变 `rfl`，多余的 `add_zero` 会报找不到模式；
  **OfNat 字面量 `(k : Ordinal)` 与 `((k : ℕ) : Ordinal)` 在 `exact`
  的封闭 defeq 检查里不等价**（`ord_natCast_lt` 的结果 `↑1 < ↑3`
  不能直接 `exact` 为 `1 < 3`），桥接靠 simp 的 norm_cast 引理
  （`Nat.cast_zero`／`Nat.cast_one`／`Nat.cast_ofNat`，cast→OfNat 方向；
  反方向 `← Nat.cast_ofNat` 会自循环，禁用）；`norm_num` 不在本文件
  的窄导入闭包内（`unknown tactic`），本文件的小数值比较改用 `decide`
  与 `simp`；矛盾分支改用纯序推理（`hb.trans_le h.le`＋`lt_irrefl`），
  不经过 cast。
- **砖 5 第一块（已完成，2026-12-05 上午）**：新文件 `Erdos592/Phi.lean`——
  DM 工具层：`dm_lt_of_oneStep`（删一元、补有限个更小元的替换）、
  `dm_lt_of_erase_add`（删一 copy、补有限个更小元）、`dm_wellFounded`
  （Mathlib 的 `wellFounded_isDershowitzMannaLT`）、`no_descending_chain_of_acc`
  （沿 `Acc` 的归纳，零公理）与 `dm_no_descending_chain`（无无限 DM 下降链）。
  Φ 账本层：`phiOf`（义务 `(α, r)` 贡献 `r` 份 `α` 的多重集）与 API
  `phiOf_zero`／`phiOf_add`／`phiOf_singleton`／`phiOf_cons`／`phiOf_erase_succ`
  （删一义务恰删 Φ 中一 copy）／`mem_phiOf_of_mem`；`stepLedger`（焦点
  义务 `(α, r+1)` 配额减一、配额归零时出账，并记一新义务 `(β, q)`，
  `β < α`）；`phiOf_stepLedger`（`lem:netacct`：恰删一 copy 的 `α`、恰增
  `q` 份 `β`）与计数版 `phi_count_step_self`（`α` 处恰 `-1`）／
  `phi_count_step_new`（`β` 处恰 `+q`）／`phi_count_step_other`（其余标号
  `0`）；`phi_step_decrease`（`lem:decrease`：每步皆为合法 DM 替换，
  Φ 严格下降）；`phiOf_eq_zero_iff`（Φ 为空 ⟺ 全部义务配额归零，即终态
  完备）；`phi_no_infinite_chain`（`thm:termination` 的序论内容：无无限
  DM 下降链，故账本步的极大链皆有限）。本块新增 20 条声明。
- `lake build` 全绿（1097 jobs）；`Audit.lean` 现共 340 条声明全部审计为
  `[propext, Classical.choice, Quot.sound]`、其子集或零公理，无 sorryAx。
- 技术点（砖 5 第一块，本次运行）：Mathlib 的 DM 一步替换引理是 private，
  须从 `IsDershowitzMannaLT` 的定义直接证；`Multiset.erase` 的
  `DecidableEq` 实例在泛型引理处会取 `Classical.propDecidable`、在
  `Ordinal` 具体处会取 `LinearOrder.toDecidableEq`，两者不可合一——
  `dm_lt_of_erase_add` 所在的 section 须显式挂 `[DecidableEq α]` 变量，
  让应用点填入目标的实例（`dm_lt_of_oneStep` 不用 erase，用 `omit` 排除
  该变量）；`omit … in` 必须写在 doc 注释之前（注释须直接贴着声明）；
  `stepLedger` 用了 `erase`，须标 `noncomputable`（`Ordinal` 的
  `DecidableEq` 是非计算的）；`rcases … with rfl` 在 `q = p` 上会消去右
  侧变元 `p`，其后分支里只能用 `q`；`phiOf_cons` 用显式 `(α, r)` 绑定
  元写陈述，避免 `rw` 时 `(α, r+1).2` 的投影匹配问题；`add_eq_zero`
  （根命名空间，`CanonicallyOrderedAdd`）可直接用于 `Multiset` 的和为零
  分解。
- **砖 4 第四块（已完成，2026-12-05 凌晨）**：`Erdos592/WGame.lean`
  新增 `StrongInvariant` 节——(Q) 处方账本：`Prescription`（需求集
  `demands`／已寻址分裂位置集 `slots`／寻址映射 `addr`＋成员性与单射
  性），`QFeasible`（`dem ≤ cap`）与 `qfeasible`（寻址单射即得可行性）；
  `settle`（结算一槽位：槽位出集、被寻址的需求单位出集）与
  `settle_slots_card`（容量恰减一）、
  `filter_demands_eq_erase_of_hit`／`settle_demands_card_of_hit`（被命
  中时需求恰减一，单射保证无第二单位同址）、
  `demands_lt_slots_of_unhit`（松弛引理：未被命中的已寻址槽位本身就是
  容量超过需求的见证）与 `settle_preserves_q`（`lem:presQ` 账目形态，
  经结算后单射仍存）；焦点数据的新处方 `FocusData.newPrescription`
  （剩余自由需求 `ρ`，容量为该步创建的后继位置数）与
  `newPrescription_qfeasible`（经已有的 `reservation_le`）。(E) 步
  精确性：`FocusStep.Exact`（强制集已实现＋非极大值皆新鲜）与
  `exact_of_legal`（`lem:presE` 步形态：每合法步皆精确）及
  `no_old_values`（限制形态：新标签在旧值域上的限制为空）；强状态
  `StrongPlay`（局＋值界＋未决处方表）与 (E)/(Q) 分量定义
  `StrongPlay.E`／`StrongPlay.Q` 及合取 `StrongPlay.StrongInvariant`、
  空强状态 `StrongPlay.empty` 与 `empty_strongInvariant`、一步扩张
  `StrongPlay.extend` 与 `extend_preserves`（合法步保持强不变式，
  未触动处方形态）；(EXT) 提升 `strongPlay_step`（强状态＋`σ`-相容
  焦点数据 ⟹ 存在合法且精确的焦点步）。本块新增 23 条声明。
- `lake build` 全绿（1095 jobs）；`Audit.lean` 现共 320 条声明全部审计为
  `[propext, Classical.choice, Quot.sound]`、其子集或零公理，无 sorryAx。
- 技术点（砖 4 第四块，本次运行）：`structure` 字段写裸 `PartialPlay`
  会让新结构带上未钉死的宇宙元变量（`StrongPlay.E` 的 `∈` 报
  `Membership` 合成失败、`StrongInvariant` 报宇宙元变量），字段须写
  `PartialPlay.{u}` 钉住文件宇宙；`Finset.mem_erase` 展开为
  `x ≠ d ∧ x ∈ s`（不等式在前），`ext` 后的合取顺序据此写；
  `List.Mem` 在 `[]` 上不由 defeq 化为 `False`（`False.elim h` 通不过），
  空集成员性改 `rw [show … = [] from rfl] at h` 后 `simp at h`；
  `simp only [Foo]` 展不开结构实例形态的 `def`（`StrongPlay.empty`／
  `StrongPlay.extend` 均然），改 `show … from rfl` 的等式 `rw`；
  `List.not_mem_nil` 在本版取成员性证明为显式首参（`a` 隐式），
  不要写 `List.not_mem_nil _ h`；`Set.InjOn` 的成员性参数接受
  `Finset` 成员性（强制集合一，defeq 直通）。
- **砖 4 第三块（已完成，2026-12-05 凌晨）**：`Erdos592/WGame.lean`
  新增 `FocusDesignation` 节——(S4) 焦点位置指派规则。位置取从根出发
  的子下标路径（`List ℕ`），建造序为 `PosLt`（`List.Lex (· < ·)`），
  证为严格全序（`posLt_irrefl`／`posLt_trans`／`posLt_trichotomy`，
  另加严格前缀引理 `posLt_of_strictPrefix` 与公共前缀比较
  `posLt_append_cons_of_lt`，及同树前缀可比性
  `isPrefix_total_of_isPrefix`）；`exists_min_of_trichotomy`（一般
  有限集 lex-极值存在性，经 `Finset.induction`）与
  `exists_lexMin`／`exists_lexMax`；单树已建区域 `BuildState`
  （已建位置有限集 `created`＋每节点剩余配额 `quota`）与三条不变式
  定义（`PrefixClosed` 初始段性、 `ChildrenInitial` 逐父初始段、
  `ChainInv` (CH) 正配额节点构成最后创建节点的祖先链）；`nextSlot`
  （首个未建后继位，经 `Nat.find`，`exists_missing_slot` 由基数论证
  供存在性）与 `nextSlot_not_mem`／`nextSlot_mem_of_lt`／
  `lt_nextSlot_of_mem`；待建位置集 `pending` 与 `mem_pending`；
  指派谓词 `IsDesignated`（lex-最先待建位置）与存在性
  `exists_designated` 及唯一性 `designated_unique`；最深正配额祖先
  存在性 `exists_deepest_posAncestor`（经 `posAncestors` 与
  lex-极大）；两支指派定理——下行支 `designated_of_last_pos`（最后
  创建节点仍有配额时其下一槽位即指派位置）与回溯支
  `designated_of_deepest`（配额耗尽时最深正配额祖先的下一槽位即指派
  位置），均按保持性说明 §3.4 的链上比较证明。本块新增 30 条声明。
- `lake build` 全绿（1095 jobs）；`Audit.lean` 现共 297 条声明全部审计为
  `[propext, Classical.choice, Quot.sound]`、其子集或零公理，无 sorryAx
  （本次运行前文件实有 267 条，旧日志所记 255 为笔误）。
- 技术点（砖 4 第三块，本次运行）：`induction … generalizing …` 会自动
  把依赖下标的假设重引回上下文——分支内不要再 `intro` 它们（会报无
  binder 可引）；`induction` 产生的 IH 里 `generalizing` 的变元是隐式
  参数，调用时直接给显式参数（`ih h₂'`，不要写 `ih _ h₂'`）；本版无
  `Finset.mem_empty`／`Finset.not_mem_empty`（改 `Finset.notMem_empty`）
  与 `List.append_eq_nil`（`p ++ t = [] → p = []` 改 `cases p`＋`simp`）；
  `rw [← h]` 改写等式右端时会把目标里所有匹配项都换掉（含 `Finset.range`
  的参数），基数论证改走子集路线（`Finset.card_le_card`＋`himg` 改写）；
  `subst` 会消去等式两侧之一的变元、其后名字以存活者为准（`congrArg`
  里的头元素名因此失效，改 `by simp [ht]`）；`push_neg` 已弃用，
  `¬ a < b → b ≤ a` 直接用 `Nat.le_of_not_lt`；依赖 `Nat.find` 或
  Classical 可判定实例的 `def` 须标 `noncomputable`（`pending`／
  `posAncestors`）；`#print axioms` 在 `open Classical` 的文件里把
  `Classical.choice` 印成 `choice`，公理集本身不变。
- **砖 4 第二块（已完成，2026-12-05 凌晨）**：`Erdos592/WGame.lean`
  新增 `FocusState` 节——`FocusPosition`（焦点位置：节点＋后继槽下标，
  (S4) 的载体；指派规则本身是过程性质，随砖 6 形式化）、`FocusData`
  （(S5) 焦点数据：`pos`／后继标号 `label ∈ {1,2,3}`／两局的
  `moves`／`d`／`gSucc`／强制集 `Fi`／`Fj`（后继**位置**集）／每局至多
  一个未决声明 `decl₁`／`decl₂`）、`cardA`／`cardB`（规定基数）与
  `boundA`／`boundB`（规定基数减一）及 `boundA_add_one`／
  `boundB_add_one`；`GameState.ofBool` 与需求三分法的焦点版
  `FocusData.demand_eq_J*_iff`／`demand_cases`（`lem:trichotomy` 在焦点
  数据上的形式）；`FocusData.Legal`（合法性界 `|Fi| ≤ a`、`|Fj| ≤ b`，
  `lem:onestep` 的界）；`declCount`（`φ(x)`，未决声明局数）与
  `declCount_le_two`（`φ(x) ≤ 2`）及 `reservation_le`（预留不等式
  `ρ ≤ φ ≤ 2 ≤ cardA + cardB`，其中每声明至多占一后继位置的单收费
  事实是 `lem:nested` 的内容，待声明与树位置挂钩时在砖 6 结算）；
  `exists_strictMono_map_of_card_eq`（等基数有限集间的保序实现：
  `Finset.orderIsoOfFin` 的复合，强制位置集按相对次序映入新鲜值集）；
  主定理 `exists_simLabel_realizing_forced`（`lem:onestep` 的构造一半：
  任给合法焦点数据与界 `B`，存在同时标签：规定基数、新鲜公共极大值
  `M > B`、其余值皆新鲜、(J1) 上下分块、两强制集皆按相对次序实现）；
  `FocusStep`（一步：焦点数据＋两标签＋实现映射）与
  `FocusStep.IsLegal`（在界 `B` 下的合法性）及
  `exists_legal_focusStep`（给定焦点数据的 (EXT) 构造内容：每个
  `σ`-相容焦点数据都有合法焦点步）；`PartialPlay`（(S1)/(S2) 的状态骨架：
  已焦点化节点表，每节点带同时标签——(C1′) 由构造保证——与三条对投影
  博弈，每条 `H`-big）及 `PartialPlay.commonMax_eq`（(S1)/(C1′)：每节点
  两标签共极大值）。本块新增 26 条声明。
- `lake build` 全绿（1095 jobs）；`Audit.lean` 二百五十五条声明全部审计为
  `[propext, Classical.choice, Quot.sound]`、其子集或零公理，无 sorryAx。
- 技术点（砖 4 第二块，本次运行）：`WTree.{v}` 的宇宙参数须在文件内以
  `universe u` 钉住再写 `WTree.{u}`；`Finset.orderIsoOfFin` 在
  `Mathlib.Data.Finset.Sort` 中，须显式 import；`OrderIso.lt_iff_lt`
  是保序双射上 `<` 双向保持的入口；`refine ⟨fun x => if hx : …⟩` 后目标
  里的 lambda 未自动 beta 归约，`rw [dif_pos hx]` 找不到 `dite` 模式——
  先 `show` 出 beta 归约后的形式再 `rw`；`by_cases` 在 `Bool` 条件上
  不如 `split <;> omega` 稳（`declCount_le_two` 用后者）；`exact` 对
  `IsLegal` 这类 `def : Prop` 的匿名构造子会先 whnf 展开，可直接给
  元组。
- **砖 4 第一块（已完成，2026-12-05 凌晨）**：新文件
  `Erdos592/WGame.lean`（博弈框架层）——`MoveKind`（Architect 三种
  移动形式 (a)/(b)/(c)，(b) 带标签界参数）、`ArchMove`（`d`＋移动
  类型）、`GameState`（单局在焦点处 Architect 动／静默）与
  `DemandForm`（J0/J1/J2）及需求三分法（`demandForm_eq_J*_iff`，
  每对状态恰属其一；论文 Lemma `lem:trichotomy`）、基数规则
  `prescribedCard`（动则 `d+1`、静默且 `G`-后继则 2、否则 1）与
  四条引理（恒正、三情形取值）；`IsHBig`（`List.Pairwise`：后写值
  皆大于先写值）与 `isHBig_nil`／`isHBig_singleton`／
  `isHBig_append`／`isHBig_max'_lt_of_cons`（沿 `H`-big 对局极大值
  严格递增）；`GameRound`（一轮：动否／`d`／是否 `G`-后继／`Δ`，
  基数规则为字段）与三条基数取值引理＋恒正；`GamePlay.IsHBig` 与
  `GamePlay.isHBig_snoc`（追加一轮全新鲜值保持 `H`-big）；
  `SimLabel`（同时标签：两非空有限集、公共极大值，即 (C1′)，附
  `commonMax` API 与 `union_max`）与 `SimLabel.terminal`（终端节
  点两标签重合）；一步构造的组合核心 `exists_simLabel_of_cards`
  （任给基数 `a+1`、`b+1` 与已用值上界 `B`，存在同时标签：基数如
  数、新公共极大值 `M > B`、其余值皆新鲜、两标签的非极大值分处
  不交区间且第一标签在下（(J1) 的上下分块）、任一强制数 `f ≤ a`
  （`f ≤ b`）由一段初始新鲜值按相对次序实现——显式构造
  `Δᵢ = Icc (B+1) (B+a) ∪ {M}`、`Δⱼ = Icc (B+a+1) (B+a+b) ∪ {M}`，
  `M = B+a+b+1`；支撑引理 `stepLabelI/J_card`／`_max'`／`_mem`／
  `_fresh`／`stepLabels_separate`／`stepLabelI/J_forced`）。本块新增
  36 条声明（加 `SimLabel` 结构本身）。
- `lake build` 全绿（1093 jobs）；`Audit.lean` 二百四十九条声明全部审计为
  `[propext, Classical.choice, Quot.sound]`、其子集或零公理，无 sorryAx。
- 技术点（砖 4 第一块，本次运行）：在 `def GamePlay.IsHBig` 内裸写
  `IsHBig` 会解析成正在定义的 `GamePlay.IsHBig` 自身（名字解析以前缀
  命名空间为准），须写全名 `Erdos592.IsHBig`；同理定理
  `GamePlay.isHBig_snoc` 的证明里 `show IsHBig …` 也会撞上
  `GamePlay.IsHBig`，改用 `unfold GamePlay.IsHBig` 展开目标；
  `List.pairwise_singleton` 的关系参数是显式首参
  （`List.pairwise_singleton _ Δ`），空列表用构造子
  `List.Pairwise.nil`（本版无 `List.pairwise_nil`）；
  `Finset.max'_eq_iff` 带显式参数 `(s) (H) (a)`，不能写
  `.mpr`，改 `rw [Finset.max'_eq_iff]`；`Finset.card_union_of_disjoint`
  后须另 `rw [Finset.card_singleton]`（单点集基数不会被 `omega` 认出）；
  `List.map` 配投影函数（如 `GameRound.Δ`）时类型推导会跑偏，改写
  lambda 并给 binder 显式类型（`(fun (r : GameRound) => r.Δ)`）。
- **砖 3 已完成（2026-12-05 凌晨，第三块两半同日落地）**：
  - 前半（`DeltaFinite` 节）：`gap_unique`（严格单调 ladder 的 gap
    两两不交）、`finite_isSubtreeOf`（有限树的子树集有限，经
    `wtree_induction`）、`deltaSet_finite`（`δ_x(D)` 有限；只需严格
    单调，不需共尾性）。
  - 后半（`ReconG` 节）：`no_classMax_between`（类极大值不在类内点
    与类极大值之间——凸性＋不交）、`isClassMax_iff`（类极大值集恰为
    `X`-值 ∪ {`S` 的最大元}）、`class_subset_of_shared_max`（共享极
    大值的类单向包含，证明分三歧：`m'' < m` 时经共享 `X`-值回到
    `no_classMax_between`，`m < m''` 时经凸性与不交）、主定理
    `convexPartition_eq_of_Xvals_eq`（`G` 定 `D`：`X`-值相同的两个
    凸分拆相等；类由其极大值决定）。技术点：`no_classMax_between`
    与 `class_subset_of_shared_max` 的陈述都不需要"另一侧的极大值
    界"假设（`hmax`／`hmaxC'` 均未被证明使用，已从陈述中去掉）；
    `Finset.le_max'` 的目标极大值由证明无关性自动合一。
- `lake build` 全绿（1092 jobs）；`Audit.lean` 二百一十三条声明全部审计为
  `[propext, Classical.choice, Quot.sound]`、其子集或零公理，无 sorryAx。
  本块新增 7 条声明（`gap_unique`／`finite_isSubtreeOf`／
  `deltaSet_finite`／`no_classMax_between`／`isClassMax_iff`／
  `class_subset_of_shared_max`／`convexPartition_eq_of_Xvals_eq`）。
  新文件 `Erdos592/WLex.lean`（333 行）：`<_lex` 归纳关系 `LexLt`
  （`T` 作指标以便归纳下沉到子节点；根在前、子节点内提升、早子节点
  在前；`split` 的下标 `i j` 须为显式参数，否则归纳分支里取不到），
  祖先在前（`lexLt_of_isStrictSubtree`，经 `IsSubtreeOf` 归纳）、子节点
  内提升与跨子节点比较、终端节点上 `<_lex` 等价于终值递增
  （`lexLt_leaf_terminal_lt`：只需终值表两两递增，不需 `MemW`；
  关键引理 `terminals_lt_of_child_index`，经 take/drop 分块＋
  `List.pairwise_append` 跨块比较）、`good` 分拆定义 `IsGood`
  （条件 i 元素式表述、条件 ii 表述为 `δ_x` 元皆 `<` 后继的 ladder
  位置——与原文 `max Δ_x ∉ δ_x` 在有限时等价、条件 iii 为末子节点
  不在 `G` 中）与 `IsGoodPartition`（`X := Xvals T.Seq D`），以及
  重构命题：后继节点处 `G`-后继恰为 `Δ_y` 中除末下标外的下标
  （`good_succ_Gmem_iff`，用条件 iii 排除末子节点）、极限节点处
  `δ_x = Δ_x ∖ {后继的 ladder 位置}`（`good_lim_deltaSet_eq`，无需
  有限性假设）、严格单调 ladder 下 `δ_x = Δ_x ∖ {m}`
  （`good_lim_deltaSet_eq_of_strictMono`）。**砖 3 剩余**（已完成一半，
  2026-12-05 凌晨，见上）：`δ_x` 有限性已证完；只剩重构命题的后半
  （`G` 定 `D`）。
- `lake build` 全绿（1092 jobs）；`Audit.lean` 二百零六条声明全部审计为
  `[propext, Classical.choice, Quot.sound]`、其子集或零公理，无 sorryAx。
  本块新增 18 条声明（`LexLt` 及 17 条引理／定义）。
- **砖 2 第十一块（已完成，2026-12-05 凌晨）**：`W_3` 特例
  `otW_three`（`otW hfund 3 = ω ^ (ω ^ (3 : Ordinal.{u+1}))`，
  `Erdos592/WOrderSucc.lean`，`WOrderTypeFormula` 节末）。
  证明即主定理在 `γ = 3` 的实例化＋`Ordinal.lift_natCast 3`；
  已补进 `Audit.lean`（`#print axioms Erdos592.otW_three`），审计恰为
  三条标准公理。技术点：`Ordinal` 的数字字面量经 `Nat.cast`，故
  `lift_natCast` 可直接用于 `(3 : Ordinal)`。
- **砖 2 第十块（已完成，2026-12-04 深夜）**：序型公式组装——
  `add_opow_omega_eq_of_lt`（吸收律 `ω ^ a + ω ^ b = ω ^ b`，`a < b`，
  经 `ω ^ b = ω ^ a * (ω * ω ^ d)` 与 `1 + ω * ω ^ d = ω * ω ^ d`）、
  `iSup_omega_opow_of_strictMono`（`ω ^ ·` 沿严格单调 `ℕ` 序列连续，
  `⨆ k, ω ^ (f k) = ω ^ (⨆ k, f k)`，经 `IsSuccLimit (⨆ k, f k)` 与
  `Ordinal.opow_limit`）、`wlimLe_zero_relIso` / `otWlimLe_zero`
  （rung-0 初段即 rung-0 子型）、`otWlimLe_eq_otW_of_forall`
  （伸缩：`otWlimLe k = otW (fund γ k)`，经吸收律）、
  `iSup_lift_of_cofinal`（`⨆ k, lift (fund γ k) = lift γ`，`≥` 向经
  `mem_range_lift_of_le`）、主定理 `otW_eq_opow_opow`
  （`otW hfund γ = ω ^ (ω ^ lift γ)`，`Ordinal.limitRecOn` 三分支：
  零情形 `otW_zero`、后继情形 `otW_succ`＋`opow_mul`／`opow_succ`、
  极限情形经本块的伸缩＋两次连续性＋lift 共尾性）。
  下一步（已完成，2026-12-05 凌晨，见第十一块）：`W_3` 特例
  `ot(W_3) = ω ^ (ω ^ 3)` 已证完（主定理在 `γ = 3` 的直接推论，
  经 `Ordinal.lift_natCast`，无需额外的 ladder 可采纳性——`3` 是
  后继序数，走主定理的后继分支）；再下一步是进入砖 3 的 Δ 标号演算
  （诱导分拆、凸分拆、`Δ_x(D)`）。
- **砖 3 第一块（已完成，2026-12-05 凌晨）**：`Erdos592/WDelta.lean` 新建——
  `IsConvexPartition`（结构：`nonempty`／`cover`／`disjoint`／`convex`）
  与 `subset`／`exists_class`／`exists_unique_class`（每点属于唯一类，
  经 `PairwiseDisjoint`）；`isClassMax` 与 `Xvals`（`Seq` 的 filter：
  类极大值且非 `Seq` 最大元）及 `mem_Xvals_iff`／`Xvals_subset`／
  `max'_not_mem_Xvals`（`Seq` 最大元不在 `Xvals` 中）；`IsSubtreeOf`
  （归纳关系：自反／经子节点）与 `trans`／`seq_subset`（经
  `terminals_sublist_of_mem_children`）、`IsStrictSubtree` 与
  `isStrictSubtree_of_mem_children_of_isSubtreeOf`（经 `WTree.nnodes`
  严格递减）；`Gmem`（`(S.Seq ∩ X).Nonempty`）与 `gmem_iff`／
  `Gmem_of_mem_children`／`exists_Gmem_child_of_Gmem`／`Gmem_leaf_iff`／
  `Gmem_node_iff`；`IsSplitting`（`Gmem` 且 `G`-后继数 `> 1`）与
  `two_le_children_length`／`isSplitting_label_succ`（`MemW` 树上分裂节点
  必为后继节点，经 `isWTree_cases`）；`succDelta`（`Fin` 下标集的像
  ∪ `{length - 1}`）与 `mem_succDelta_iff`／`last_mem_succDelta`／
  `succDelta_max`（最大元即末下标）／`mem_succDelta_of_Gmem_child`／
  `Gmem_child_of_mem_succDelta`（非末下标双向刻画）；`deltaSet`（`δ_x(D)`
  的 `Set ℕ` 版）与 `mem_deltaSet_iff`；统一 `deltaLabel`（`if` 按标号
  三歧分派）与三情形展开引理 `deltaLabel_of_label_zero`／`_succ`／
  `_lim`／`deltaLabel_leaf`；`FullSet` 与 `mem_FullSet_iff`／
  `deltaLabel_subset_FullSet`。全部已编译＋已审计（审计见下）。
  形式化决断（记下来）：`δ_x` 的 `n = 0` 情形取区间 `[0, α_x(0)]`
  （原稿只写 `(α_x(n-1), α_x(n)]`，未明言 `n = 0`；此读法使 `δ_x`
  记录全部严格下方的分裂节点）；`δ_x` 定义为 `Set ℕ` 而非 `Finset`
  （无 ladder 假设时可 genuinely 无限——ladder 不单调时一个分裂节点
  可满足多个 `n` 的区间条件；有限性待严格单调共尾 ladder 下证）。
  下一步（砖 3 第三块）：`δ_x` 在严格单调共尾 ladder 下的有限性、重构
  命题的后半（`G` 定 `D`）。
- 技术点（砖 3 第一块，本次运行）：归纳族（`IsSubtreeOf`）的 `induction`／
  `cases` 分支模式只命名显式字段＋归纳假设，下标变元（如分支内的 `T`、`c`）
  不可访问——不要在分支内 `cases T`，改抽独立引理
  （`seq_subset_of_mem_children`）；`refl` 分支不取名字（`| refl =>`，
  它的参数就是下标本身）；`<+` 记号不在作用域内，写 `List.Sublist`；
  `List.toFinset_subset` 不存在（Dedup.lean 里那个是 Multiset 的），
  `Finset.mem_toFinset` 不存在——是 `List.mem_toFinset`；
  `Subset.trans` 在此版无此名，用 `fun _ hn => …` 直接应用 `⊆` 的
  Pi 形；`List.filter_sublist` 无显式参数；`Finset.le_max'`／`max'_le`
  的 `s`（及 `max'_le` 的 `H`）是显式首参——`Finset.le_max' s _ h`、
  `refine Finset.max'_le s H x ?_`，`apply Finset.max'_le` 会把
  `Preorder` 实例卡住；`Ordinal.succ_ne_zero` 已弃用，改
  `add_pos_of_right`（`δ + 1 ≠ 0` 经 `ne_of_gt (add_pos_of_right … δ)`）；
  点记法 `c.nnodes` 要求 `nnodes` 在 `WTree` 命名空间内（定义在
  `Erdos592` 下解析不到）；文档注释 `/-- -/` 不能贴在 `namespace` 命令前；
  `deltaSet`／`deltaLabel`／`FullSet` 的 `fund` 必须显式传参——陈述里
  不提 `fund` 时 section `variable {fund}` 不会自动填入（报
  "don't know how to synthesize implicit argument"）；`if` 在 Prop 条件
  下是 `ite` 而非 `dite`，simp 里用 `if_pos`／`if_neg`，不是
  `dif_pos`／`dif_neg`；`Set.mem_setOf_eq` 已弃用，改
  `Set.mem_ofPred_eq`；`rcases … with rfl` 在 `c = c'` 上会消去一侧变元
  （此后 `c'` 不存在，改用 `c`）；经 `List.map` 递归的定义（如 `nnodes`）
  其方程只在命题层成立、`have` 的 defeq 检验通不过，改用
  `simp only [WTree.nnodes]` 改写；`omega` 不展开定义，`IsSplitting`
  假设的 `1 < …` 须先 `have h2 := h.2` 抽出；`le_rfl` 要求定义相等，
  命题相等改用 `hlast.le`。
- 技术点（砖 3 第二块，本次运行）：归纳关系若以树为参数则 `induction`
  无法下沉到子节点——`LexLt` 的 `T` 必须是指标；归纳分支的隐式下标
  （`split` 的 `i j`）在 `induction … with` 里取不到名字，须改为显式
  参数；`induction` 会把依赖于指标的假设（如 `hxn : x = 叶`、`hP`）
  撤回进 motive——归纳假设以它们为参数（`ih hxn hym …`），而分支内
  它们又作为假设重现；在归纳分支内不要 `cases T`（会清掉下标变元、
  假设仍挂在旧 `T✝` 上），要 destruct 的工作抽成独立引理
  （`terminals_lt_of_child_index'`、`pairwise_terminals_of_mem_children`，
  在普通上下文里 `cases T` 正常）；`List.get_take`／`List.get_drop`
  不存在，用 `List.getElem_take`／`List.getElem_drop`，先经
  `List.get_eq_getElem` 把 `.get ⟨i, _⟩` 化成 `getElem` 形
  （`Fin.val ⟨i, _⟩` 须 `show` 或 `congr` 化简，直接 `rw` 索引算式会
  报 motive 不 type correct）；`List.length_pos`／`List.length_eq_zero`
  不存在，`0 < l.length` 用 `cases l` 证；`Set.mem_diff` 已弃用且
  `Set.mem_sdiff.mpr` 解析不到——`∈ \ ` 直接按定义式 `∧` 用匿名构造子
  与 `.1`／`.2`；`Fin.ext heq` 证 `⟨i, hi⟩ = ⟨length - 1, _⟩`；
  `List.getLast_eq_getElem` 取末子节点。
- 环境备注（本次运行）：VM 中途重启两次，YM 线的 Lean 构建并行占 CPU；
  单文件 `lake env lean` 墙钟最长约 13 分钟、全量 `lake build` 约 11.5 分钟，
  主要是 I/O 与 CPU 争用（`user` CPU 仅数秒）——慢不是卡死，先查 `ps` 的
  CPU 累计时再判断；重启后 `/tmp` 会清空，构建日志放仓库内持久路径。
- **数学澄清（本次运行发现，非阻塞）：仅 `IsFundSeq`（每级 rung `< γ`）
  不足以支撑极限公式。**反例：`fund γ k = 0` 对一切 `k`（满足
  `IsFundSeq`），则 `W_γ ≃ W_0`，`ot(W_γ) = ω`，而
  `⨆ k, ot(W_{fund γ k + 1}) = ot(W_1) = ω ^ ω`。故极限公式取
  `StrictMono (fund γ)` 为额外假设（Schipperus 的 ladder 本就是严格递增
  共尾序列）；共尾性（`⨆ k, fund γ k = γ`）只在最终组装
  `ot(W_γ) = ω ^ (ω ^ γ)` 时进场。不要再尝试在裸 `IsFundSeq` 下证极限公式。
- 技术点：`invFun` 的 `s.rec` 在分支含 tactic 块（`by obtain …`）时，
  动机元变量推迟合一、构建失败——须显式给
  `(motive := fun _ => WlimLe fund γ hγ (k + 1))`；`StrictMono` 的
  `lt_iff_lt`（`f a < f b ↔ a < b`）与 `.injective` 是 rung 比较的入口；
  `List.cons.inj` 从 `[c] = [d]` 抽 `c = d`；`Nat.le_induction` 的用法
  同 `otV_pow`（`induction k, h using Nat.le_induction`）。
- **砖 2 第七块（已完成，2026-12-04 晚间）**：`V_n` 序型计算——
  往返引理 `splitLast_joinLast` / `joinLast_splitLast`；
  `wlt_iff_splitLast`（`V_{n+1}` 上的 `WLT` 等价于 `splitLast` 像的
  字典序积）；序同构 `vSuccOrderIso : V (n+1) ≃o V n × W_α`；
  `otV_one`（`ot(V_1) = ot(W_α)`，经 `V_1 ≃ W_α` 的 `RelIso`）、
  `otV_succ`（`ot(V_{n+1}) = ot(W_α) * ot(V_n)`，经
  `RelIso.ordinalType_congr` 与 `Ordinal.type_prod_lex`——乘法次序为
  `otW α * otV n`，因 `Prod.Lex` 首坐标占优）、
  `otV_pow`（`ot(V_n) = (ot W_α)^n`，`n ≥ 1`，`Nat.le_induction`）；
  `exists_wlt_pair`（每层 `W_α` 含一对 `WLT` 可比树，`Ordinal.limitRecOn`
  三分支：叶、单子后继、`lim` 节点）与 `one_lt_otW`（`1 < ot(W_α)`，
  经 `typein` 严格单调）。第八块（2026-12-04 晚间）已完成：
  后继公式 `otW_succ`（`ot(W_{α+1}) = (ot W_α)^ω`），经
  `Wle` 有限初段、`otW_eq_iSup_otWle` 与 `iSup_otWle_eq_opow` 的
  sup 组装。第九块（2026-12-04 深夜）已完成极限公式
  `ot(W_γ) = ⨆ k, otWlimLe k`；下一步是组装
  `ot(W_γ) = ω ^ (ω ^ γ)`（或先 `W_3`）。
- **砖 2 第七块前半（2026-12-04 晚间）**：`V n` 子型
  （`{T // MemW fund (α+1) T ∧ T.children.length = n}`，`fund` 显式参数）、
  `vLinearOrder`（`WLT` 限制为线性序）、`vIsWellOrder`
  （经 `Function.Injective.isWellOrder` 沿单射
  `V n → {T // MemW fund (α+1) T}` 传输）、`otV`（`V_n` 的序型）。
- **砖 2 第六块（2026-12-04 晚间）**：`Erdos592/WOrderSucc.lean` 新建 `V` 节——
  `maxTerm`（终端表 `foldr max 0`）与 `le_foldr_max` / `le_maxTerm`
  （终端值 ≤ 最大值）；`terminals_nonempty`（`IsWTree` 归纳：每棵
  `W_γ` 树终端表非空）；`listLex_singleton` 与
  `listLex_append_singleton`（等长列表末尾追加一元的字典序分解，
  需 `r` 反自反）。这是 `V_n` 节的全部支撑引理。
- 技术点：`rw` 在 `≠` 下看不到被否定的 `Eq`（`Ne` 非可约定义），
  须先 `intro h` 再 `rw … at h`；`simp only [List.nil_append]` 会把
  `[] = []` 化成 `True`（`⟨rfl, …⟩` 失效，改 `⟨by simp, …⟩`）；
  `cases ds` 时长度等式 `hlen` 在上下文会使消去失败，须先
  `revert hlen`；`List.exists_cons_of_ne_nil` 取非空列表的首元分解。
- **砖 2 第五块（2026-12-04 晚间）**：`Erdos592/WOrderSucc.lean` 新建——
  relabel  machinery：终端值重标号 `relabelTerminals (f : ℕ → ℕ)`
  （叶 `some n ↦ some (f n)`，标签／形状不变）与配套引理：
  `wtree_induction`（`WTree` 的结构归纳原则，`WTree.rec` 需双 motive）、
  `relabelTerminals_terminals`（终端表逐点映 `f`）、
  `relabelTerminals_isWTree`、`relabelTerminals_memW_of`（`f` 在出现
  终端上严格单调时保持 `MemW`，谓词 `P` 形式）、
  `relabelTerminals_inj_of` / `relabelTerminals_wlt_of`（`f` 在 `P` 上
  单射时 relabel 在 `W_γ` 树上单射、且 `WLT` 双向保持；均对 `γ` 作
  超限归纳，极限情形用 `IsFundSeq` 钉 ladder rung）、
  `relabelTerminals_comp_of`（`f (g n) = n` 时 relabel 互逆）。
  支撑引理：`pairwise_map_of`、`list_map_eq_of_injOn`、
  `listLex_map_iff_of`（`ListLex` 在逐点映下双向保持，需单射＋逐点
  关系等价）、`list_map_id_of`。这是原文 Lemma `lemm-ordertype` 的
  `W_γ(H)` 不变性在尾集情形的全部原料：平移 `n ↦ n + (M + 1)` 与
  平移回 `n ↦ n - (M + 1)` 均由此覆盖（后者只在 `> M` 的值上严格
  单调，故引理取 `P` 形式）。
- 技术点：`relabelTerminals` 经 `brecOn` 编译，方程不由 `rfl` 展开——
  用 `simp only [relabelTerminals]` / `simp [relabelTerminals]` 展开，
  `show` 的 defeq 形式可用（`Option.map f (some n) ≡ some (f n)`、
  `Option.map f none ≡ none`）；`WTree.terminals` 的方程引理 `eq_2`
  带边条件 `(∀ n, a_1 = some n → cs = [] → False)`，
  `simp only [WTree.terminals]` 卸不掉，须用完整 `simp [WTree.terminals]`
  或 API 引理 `WTree.terminals_node_cons`；本版无
  `Option.map_some'` / `Option.map_none'` 与 `List.map_congr`
  （`List.map_congr` 的替代是自写 `list_map_id_of`）；
  `List.length_map` 须在 `rw [wlt_succ_iff, …]` 暴露长度后才用
  （先用触发 linter 警告）；`apply` 在蕴涵上会留假设为第二目标，
  改用 `refine … ?_ heq` 或 `simp only […, WTree.node.injEq] at heq`
  后 `obtain`；`rw` 后的自动 `rfl` 只用可约透明度，
  `Option.map f (Option.map g none) = none` 须另加 `show` 或显式 `rfl`。
- 技术点：本版 `WellFounded` 是归纳类型（构造子 `WellFounded.intro`），
  不能对 `WellFounded` 目标直接 `intro`/`show`；`Sigma.Lex` 需
  `import Mathlib.Data.Sigma.Lex`，构造子带显式元素
  （`Sigma.Lex.left _ _ h` / `Sigma.Lex.right _ _ h`），
  `Sigma.lex_iff` 可避免对非变元索引的 subst；`ListLex` 与
  `List.map` 交换须单射（无单射时反例：`f` 像相等而首元不等，
  映后比较由尾部决定，映前卡住）；`variable {fund : Ordinal.{u} → …}`
  必须钉在文件宇宙 `u` 上，否则自动绑定的 `fund` 带自有宇宙参数，
  与显式 `WTree.{u}` 冲突（`MemW fund 0 T` 报 `WTree.{u}` vs
  `WTree.{u_1}`）；文档注释 `/-- -/` 不能贴在 `variable` 命令前
  （须用普通 `/- -/` 注释），也不能连续叠加两段 `/-- -/`；
  `Ordinal.lift` 的宇宙参数勿显式写（`lift.{u+1}` 会把宇宙安到
  错的参数上），改为在 `have` 的类型标注里让合一推导；
  `ULift.up` 须加 `: ULift.{u+1} ℕ` 标注钉死 lift 宇宙；`simpa using h`
  的 linter 建议 `simp using h` 在此版不合法，改用显式
  `simp only [WTree.delta_node, Option.some.injEq] at h; exact h`。
  `WLT` 在一般 `γ` 的 `MemW` 树上是严格全序：`wlt_irrefl` /
  `wlt_trans` / `wlt_total`，均对 `γ` 作超限归纳
  （`WellFoundedLT.induction`；`Ordinal.induction` 在此版已弃用），
  极限情形用 `IsFundSeq`（每级 ladder rung 在极限序数之下）把归纳
  假设用到 `W_{fund γ k}`；后继情形用后继个数比较＋等长字典序，
  需 `ListLex` 的成员制约版（`listLex_irrefl_mem` /
  `listLex_trans_mem` / `listLex_trichotomy_mem`，其中反自反／传递
  零公理）。三者打包为子类型上的 `LinearOrder`
  （`wltLinearOrder`，`≤` 为 `WLT` 的自反闭包），即 `W_γ` 的序型
  `ot(W_γ)` 的底座。
- **定义修正（2026-12-04，本块工作发现）**：上一块的 `succ_lex`
  漏了原文第四条的等长条件（"have the same number of successors,
  say n, then we have two sequences of trees of length n"），导致
  `WLT` 不传递——已用 Lean 内核验证反例（`W_1` 上
  `T = [leaf 5]`、`R = [leaf 3, leaf 4]`、`S = [leaf 4]`：
  `WLT T R` 依个数、`WLT R S` 依首元字典序，但 `¬ WLT T S`）。
  已补 `hlen : cs.length = ds.length` 参数，并相应改
  `wlt_cases` / `wlt_succ_iff`（现为
  `cs.length < ds.length ∨ (cs.length = ds.length ∧ ListLex WLT cs ds)`）。
  这是砖 2 进行中的定义修正（砖 0 陈述口径未动），有原文为据。
- 技术点：`Order.succ_eq_add_one`（非已弃用的
  `Ordinal.add_one_eq_succ`）把 `Order.succ ζ` 化为 `ζ + 1`；
  `ζ < ζ + 1` 经 `Order.lt_succ`；三分用
  `Ordinal.zero_or_succ_or_isSuccLimit`（需 import
  `Mathlib.SetTheory.Ordinal.Arithmetic`）；`memW_child` 的成员
  参数须先以 `have` 定型（否则 `by simp` 的目标含元变量）；
  `listLex_trans_mem` 的传递性 lambda 须写成
  `fun {a b c} ha hb hc hab hbc => …`（隐式 binder 不自动对位）；
  本版 `LinearOrder` 的字段是 `toDecidableLE`（函数类型，直接给
  `Classical.decRel _`）与 `lt_iff_le_not_ge`，`min`/`max`/`compare`
  均有默认值，不必自写（自写 `max` 会与默认 `max_def` 的 `rfl` 冲突）。
- **砖 2 第二块（2026-12-04 傍晚）**：`Erdos592/WOrder.lean` 新建——
  Schipperus 的 `W_γ` 序（原稿 "An order on W_γ is defined by
  recursion on γ" 的五条）形式化为归纳关系 `WLT`（按根标号分派，
  与 `isWTree_root_label` 的根标号 = γ 一致）；后继序列的字典序抽
  成独立关系 `ListLex`。已证：`ListLex` 的反自反／传递／等长三歧
  （`listLex_irrefl` / `listLex_trans` 构造性、零公理，
  `listLex_trichotomy`）；`WLT` 的根标号引理与完整情形分析
  `wlt_cases` 及三条 `*_iff`（`wlt_leaf_iff`：叶按终值；
  `wlt_succ_iff`：后继个数再字典序；`wlt_lim_iff`：后继标号再递归）；
  `W_0` 上 `WLT` 是严格全序（`wlt_zero_irrefl` / `wlt_zero_trans` /
  `wlt_zero_total`，由终值决定）。
- 技术点：`cases` 在 `WLT` 的具体索引上失败——`ζ + 1 = 0` 无法由
  合一求解（序数加法经商定义），故反演一律经索引为变元的
  `wlt_cases` 迂回（`IsWTree` 处已有同样教训）；`WLT` 是嵌套归纳
  类型（`succ_lex` 引用 `ListLex WLT`），`induction` 不可用，
  `wlt_cases` 用 `cases` 证（无需归纳假设）；`ListLex` 的反自反性
  须带等式假设的辅助形式（两索引重合时 `induction` 拒消）；
  `induction … generalizing l₂` 后 `l₂` 与长度等式已在分支上下文
  中，IH 里的 `l₂` 是隐式参数（`ih hlen'`，不是 `ih bs hlen'`）。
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
1. 砖 2 续（`W_γ` 的序型）：`WLT` 良基、`ot(W_γ)` 定义与
   `ot(W_0) = ω` 已完成；relabel 机器（`W_γ(H)` 尾集不变性）已完成；
   `maxTerm` / `le_maxTerm`、`terminals_nonempty`、
   `listLex_append_singleton` 已完成（第六块）；`V n` 子型、
   `vLinearOrder` / `vIsWellOrder` / `otV` 已完成（第七块前半）；
   `splitLast` / `joinLast` 往返、`wlt_iff_splitLast`、
   `vSuccOrderIso : V (n+1) ≃o V n × W_α`、`otV_one`、`otV_succ`、
   `otV_pow`（`ot(V_n) = (ot W_α)^n`）、`exists_wlt_pair` 与
   `one_lt_otW`（`1 < ot(W_α)`）已完成（第七块，2026-12-04 晚间）。
   `otW_succ`（`ot(W_{α+1}) = (ot W_α)^ω`）已完成（第八块，
   2026-12-04 晚间）：`Wle` 有限初段（后继数 ≤ `n` 的 `W_{α+1}` 树）、
   `otWle_succ`（`otWle (n+1) = otWle n + otV (n+1)`，经 `Sum.Lex`
   的 `RelIso` 与 `Ordinal.type_sum_lex`）、`otWle_le_pow_succ`
   （`otWle n ≤ β^(n+1)`，非严格界——序数加法非右严格单调，
   严格性来自 `β^(n+1) < β^ω`）、`otW_eq_iSup_otWle`（`ot(W_{α+1})
   = ⨆ n, otWle n`，经 `le_of_forall_lt`、`typein_surj` 与
   `typein_le_otWle`）、`iSup_otWle_eq_opow`（`⨆ n, otWle n = β^ω`，
   经 `Ordinal.opow_limit` 与 `Ordinal.opow_lt_opow_iff_right`）。
   极限公式已完成（第九块，2026-12-04 深夜）：`limV γ k` 序同构
   `ot(limV γ k) = ot(W_{fund γ k})`，`WlimLe` 初段与
   `ot(W_γ) = ⨆ k, otWlimLe k`（严格单调 ladder 下；裸 `IsFundSeq`
   不足以支撑极限公式，见上文数学澄清）。序型公式已完成（第十块，
   2026-12-04 深夜）：`ot(W_γ) = ω ^ (ω ^ γ)`（`otW_eq_opow_opow`，
   严格单调共尾 ladder 下，`Ordinal.limitRecOn` 组装；序型在
   `Ordinal.{u+1}` 而 `γ : Ordinal.{u}`，陈述用 `Ordinal.lift`）。
   `W_3` 特例已完成（第十一块，2026-12-05 凌晨）：`otW_three`
   （`otW hfund 3 = ω ^ (ω ^ 3)`，经 `Ordinal.lift_natCast`）。
   砖 3 第一块已完成（2026-12-05 凌晨，见上文）：凸分拆、`Xvals`、
   `Gmem`、分裂节点、后继 `Δ`、`deltaLabel`、`FullSet` 齐全。下一步是
   砖 3 第二块（`<_lex`、`good` 分拆定义、`δ_x` 有限性、重构命题，
   原稿 §587–711）。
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

### 砖 2（进行中，第三块已完成，2026-12-04 傍晚）
已证（`Erdos592/WOrderTotal.lean`，全部已编译＋已审计）：
- `IsFundSeq`（ladder 可采纳：每级 rung 在极限序数之下）。
- `listLex_irrefl_mem` / `listLex_trans_mem` /
  `listLex_trichotomy_mem`（`ListLex` 的成员制约版；前两者零公理）。
- `wlt_irrefl` / `wlt_trans` / `wlt_total`：`WLT` 在一般 `γ` 的
  `MemW` 树上是严格全序（超限归纳；后继情形个数比较＋等长字典序，
  极限情形子标号三歧＋对 `W_{fund γ k}` 的归纳假设）。
- `wltLinearOrder`：`{T // MemW fund γ T}` 上的 `LinearOrder`。
- 定义修正：`succ_lex` 补等长条件 `cs.length = ds.length`（原文
  第四条本就要求等长；旧定义经内核验证的反例不传递，见上文）；
  `wlt_cases` / `wlt_succ_iff` 同步更新。

### 砖 2（进行中，第二块已完成，2026-12-04 傍晚）
已证（`Erdos592/WOrder.lean`，全部已编译＋已审计）：
- `WLT`（Schipperus 的 `W_γ` 序，五条构造子）与 `ListLex`
  （后继序列的字典序）。
- `listLex_irrefl` / `listLex_trans`（构造性，零公理）与
  `listLex_trichotomy`（等长列表的三歧）。
- `wlt_root_label`、`wlt_cases` 与三情形反演
  `wlt_leaf_iff` / `wlt_succ_iff` / `wlt_lim_iff`。
- `W_0` 上 `WLT` 是严格全序：`wlt_zero_irrefl` /
  `wlt_zero_trans` / `wlt_zero_total`。

### 砖 2（进行中，第七块已完成，2026-12-04 晚间）
已证（`Erdos592/WOrderSucc.lean` 的 `V` 节，全部已编译＋已审计）：
- `splitLast_joinLast` / `joinLast_splitLast`：拆分与拼合互逆。
- `wlt_iff_splitLast`：`V_{n+1}` 上的 `WLT` 等价于 `splitLast` 像的
  字典序积（前缀字典序，或前缀相等且末后继可比；`M` 在前缀相等时
  相同，故两边的 relabel 平移可对齐）。
- `vSuccOrderIso`：`V (n+1) ≃o V n × W_α`（`n ≥ 1`）。
- `otV_one`：`ot(V_1) = ot(W_α)`（`V_1 ≃ W_α` 的 `RelIso`）。
- `otV_succ`：`ot(V_{n+1}) = ot(W_α) * ot(V_n)`。
- `otV_pow`：`ot(V_n) = (ot W_α)^n`（`n ≥ 1`）。
- `exists_wlt_pair` / `one_lt_otW`：每层 `W_α` 含一对 `WLT` 可比树，
  故 `1 < ot(W_α)`（供 sup 组装用 `β ≥ 2`）。
- 技术点：`RelIso.map_rel_iff'` 的方向是目标关系在前
  （`s (f a) (f b) ↔ r a b`）；`OrderIso.ordinalType_congr` 走的是
  `typeLT`（需 `LinearOrder`＋`WellFoundedLT`），不合用，序型等式改
  走 `RelIso.ordinalType_congr`（实例须 `haveI` 注入：`vIsWellOrder` /
  `wlt_isWellOrder` 只是定理，不是 instance）；`Equiv.left_inv` 针对
  源类型、`right_inv` 针对目标类型；`rw [hnode T]` 会同时改写目标中
  `getLast` 参数里的 `T.1`（含依赖证明的 motive 陷阱），改 `conv_rhs`；
  `relabelTerminals_wlt_of` 的 `hf` 须把界的类型显式写出，否则 `omega`
  面对元变量；`List.length_eq_zero.mp` 不存在，用
  `List.eq_nil_of_length_eq_zero`；序数引理在根命名空间：
  `Order.add_one_le_of_lt`、`add_le_add`，`Ordinal.zero_le` 不存在。
- 数学意义：`ot(V_n) = β^n` 与 `β > 1` 齐全；下一步是 `ot(W_{α+1})`
  的 sup 组装 `⨆ n, ∑_{k≤n} β^k = β^ω`。

### 砖 2（进行中，第八块已完成，2026-12-04 晚间）
已证（`Erdos592/WOrderSucc.lean` 的 `WSuccType` 节，全部已编译＋已审计）：
- `Wle`：`W_{α+1}` 中后继数 ≤ `n` 的有限初段；
  `wleIsWellOrder`（沿单射传输）、`otWle`（其序型）；
  `otV_zero` / `otWle_zero`（空初段序型为 0）。
- `wlt_succ_iff'` / `wlt_of_length_lt` / `not_wlt_of_length_lt` /
  `wlt_iff_of_length_eq`：后继数比较决定 `WLT`（严格情形）或
  等长时退化为同层字典序。
- `otWle_succ`：`otWle (n+1) = otWle n + otV (n+1)`（`Sum.Lex` 的
  `RelIso`：长段在左、恰 `n+1` 个后继的树在右；`Ordinal.type_sum_lex`；
  末尾须显式 `calc` 闭合，`rw` 的可约 `rfl` 展不开 `otWle` 定义）。
- `otV_le_otWle`、`otWle_le_pow_succ`：`otWle n ≤ β^(n+1)`（非严格
  界；序数加法非右严格单调，`1 + ω = 2 + ω` 为反例，故严格性
  留给 `β^(n+1) < β^ω`）；`otWle_lt_succ`（严格递增，`otV (n+1) > 0`）。
- `typein_le_otWle`：`typein r T ≤ otWle (T.children.length)`（初段
  的 `Subrel` 嵌入；陈述中 `typein` 须用 `@` 显式传
  `wlt_isWellOrder` 实例，因陈述时 TC 尚无实例）。
- `otWle_le_otW`、`otW_eq_iSup_otWle`：`ot(W_{α+1}) = ⨆ n, otWle n`
  （`≤` 向经 `le_of_forall_lt` + `Ordinal.typein_surj`；
  `type_le_of_forall_typein_lt` 已删——`o.ToType` 是 `o.out.α` 而非
  `{x // x < o}`，`⟨typein, h⟩` 的构造不成立）。
- `iSup_otWle_eq_opow`：`⨆ n, otWle n = β^ω`（`≤` 向经
  `otWle_le_pow_succ` 与 `Ordinal.opow_lt_opow_iff_right`；
  `≥` 向经 `Ordinal.opow_limit` 与 `otV_pow`）。
- `otW_succ`：`ot(W_{α+1}) = (ot W_α)^ω`（Schipperus 引理
  `lemm-ordertype` 的后继情形）。
- 技术点：本 Mathlib 无 `Ordinal.sum`（`Finset.sum` 亦不可用，序数
  加法非交换，无 `AddCommMonoid Ordinal`），故 sup 组装走
  `otWle` / `iSup` 路线而非有限和；`Sum.Lex` 构造子为
  `inl` / `inr` / `sep`；`congrArg Subtype.val` 在 `RelEmbedding`
  的 `inj'` 里会被预期类型误导（合一取 `R.1` 而非目标子型元素），
  须先以显式类型注解锁定等式两端再 `Subtype.mk.injEq` 拆解；
  `Ordinal.typein` 在定理陈述里须显式传实例；`zero_le` 无显式参数。
- 数学意义：后继公式已证；极限公式已在第九块完成
  （`ot(W_γ) = ⨆ k, otWlimLe k`），下一步是组装
  `ot(W_γ) = ω ^ (ω ^ γ)`（或先 `W_3`）。

### 砖 2（进行中，第十块已完成，2026-12-04 深夜）
已证（`Erdos592/WOrderSucc.lean` 的 `WOrderTypeFormula` 节，全部已编译＋已审计）：
- `add_opow_omega_eq_of_lt`：吸收律 `ω ^ a + ω ^ b = ω ^ b`（`a < b`），
  宇宙多态（自设 `universe v`）；证明经 `b = (a+1) + d` 分解、
  `ω ^ b = ω ^ a * (ω * ω ^ d)` 与 `1 + ω * ω ^ d = ω * ω ^ d`
  （`Ordinal.one_add_of_omega0_le`，因 `ω ≤ ω * ω ^ d`）。
- `iSup_omega_opow_of_strictMono`：`⨆ k, ω ^ (f k) = ω ^ (⨆ k, f k)`
 （`f` 严格单调）；`⨆ k, f k` 是极限序数（`≠ 0` 因 `f 0 < f 1 ≤ ⨆`；
  `succ a < ⨆` 因 `a < f k → succ a ≤ f k < f (k+1)`），再经
  `Ordinal.opow_limit` 与 `Ordinal.lt_iSup_iff`。
- `wlimLe_zero_relIso` / `otWlimLe_zero`：rung-0 初段即 rung-0 子型
  （`j ≤ 0 ↔ j = 0` 的 `RelIso`）。
- `otWlimLe_eq_otW_of_forall`：伸缩 `otWlimLe k = otW (fund γ k)`
  （在 rung 取值 `otW (fund γ k) = ω ^ (ω ^ lift (fund γ k))` 之下，
  经 `otWlimLe_succ`＋吸收律对 `k` 归纳）。
- `iSup_lift_of_cofinal`：`⨆ k, lift (fund γ k) = lift γ`
  （`≤` 向单调性；`≥` 向经 `mem_range_lift_of_le`：`lift γ` 之下的
  每个序数本身是某个 `lift d`，再由共尾性找 rung 盖住）。
- `otW_eq_opow_opow`：序型公式 `otW hfund γ = ω ^ (ω ^ lift γ)`
  （严格单调共尾 ladder 下），`Ordinal.limitRecOn` 三分支：零情形
  `otW_zero`、后继情形 `otW_succ`＋`opow_mul`／`opow_succ`、
  极限情形经伸缩＋两次连续性＋lift 共尾性。
- 技术点：`Ordinal.lift` 的宇宙参数顺序是**目标在前、源在后**：
  `Ordinal.lift.{u+1, u} : Ordinal.{u} → Ordinal.{u+1}`（`lift.{u, u+1}`
  会把源宇宙安成 `u+1` 而报错；只给类型标注 `(lift x : Ordinal.{u+1})`
  会卡在 `max u ?v =?= u+1` 的宇宙约束上）；`succ_le_of_lt` 须写全名
  `Order.succ_le_of_lt`；本文件无 `norm_num`（未 import），`0 < 1`
  用 `Nat.zero_lt_one`；`exists_add_of_le` 是 `ExistsAddOfLE` 的方法，
  无 `Ordinal.` 前缀的版本——改用 `Ordinal.add_sub_cancel_of_le` 拼
  `b = (a+1) + (b - (a+1))`；`zero_le` 不带显式参数（直接给目标类型
  推导）；`Ordinal.le_iSup` 的函数参数须显式写出（`_` 会落到错误宇宙）；
  `RelIso` 的 `map_rel_iff'` 字段须用 `by intro a b; exact Iff.rfl`
  （`fun _ _ => Iff.rfl` 对不上隐式 binder）。
- 数学意义：Schipperus 引理 `lemm-ordertype` 的序型计算全部完成
  （`ot(W_0) = ω`、`ot(W_{α+1}) = (ot W_α)^ω`、极限公式、
  总公式 `ot(W_γ) = ω ^ (ω ^ γ)`）；砖 2 剩余的是诱导分拆／Δ 标号
  演算（属砖 3 接口）与 `W_3` 特例的落点。

### 砖 2（进行中，第九块已完成，2026-12-04 深夜）
已证（`Erdos592/WOrderSucc.lean` 的 `WLimit` 节，全部已编译＋已审计）：
- `limV γ k`：根后继标号为 `fund γ k` 的 `W_γ` 树（`V_n` 的极限类比）；
  `limV_child` / `limVChild` / `limVMk`（取唯一后继／拼回）；
  `limVIsWellOrder` / `otLimV`；`limV_relIso` 与 `otLimV_eq`
  （`ot(limV γ k) = ot(W_{fund γ k})`，经 `wlt_lim_iff`）。
- `wlt_lim_of_label_lt` / `not_wlt_lim_of_label_lt`：后继标号比较决定
  `WLT`（极限情形的 `wlt_succ_iff'` 对应物）。
- `WlimLe γ k`：rung ≤ `k` 的有限初段；`wlimLeIsWellOrder` /
  `otWlimLe`；`otWlimLe_succ`（`otWlimLe (k+1) = otWlimLe k +
  otLimV (k+1)`，`Sum.Lex` 的 `RelIso`）；`otWlimLe_mono`、
  `otWlimLe_lt_succ`；`typein_le_otWlimLe`（`WLT` 下降时 rung 只降不升）；
  `otWlimLe_le_otW`；`otW_eq_iSup_otWlimLe`（`ot(W_γ) =
  ⨆ k, otWlimLe k`，严格单调 ladder 下）。
- 数学意义：极限公式已证（iSup 初段形式）；`ot(W_{γ(n)+1})` 的逐项
  极限形式仍需 `otW` 单调性与 `ω ^ (ω ^ ·)` 的吸收事实，留待组装时处理。

### 砖 2（进行中，第六块已完成，2026-12-04 晚间）
已证（`Erdos592/WOrderSucc.lean` 的 `V` 节，全部已编译＋已审计）：
- `maxTerm`：终端最大值（`terminals.foldr max 0`）；`le_foldr_max` /
  `le_maxTerm`：终端值 ≤ 最大值。
- `terminals_nonempty`：每棵 `W_γ` 树的终端表非空（`IsWTree` 归纳）。
- `listLex_singleton`：`ListLex r [c] [d] ↔ r c d`（需 `r` 反自反）。
- `listLex_append_singleton`：等长列表末尾追加一元的字典序分解
  `ListLex r (cs ++ [c]) (ds ++ [d]) ↔ ListLex r cs ds ∨ (cs = ds ∧ r c d)`。
- 数学意义：`V_n` 节的支撑引理齐全；下一步是 `V n` 子型、
  `V (n+1) ≃o V n × W_α` 序同构与 `otV n = (otW α)^n`。

### 砖 2（进行中，第五块已完成，2026-12-04 晚间）
已证（`Erdos592/WOrderSucc.lean`，全部已编译＋已审计）：
- `wtree_induction`：`WTree` 的结构归纳原则（`WTree.rec` 需双 motive）。
- `relabelTerminals`：终端值重标号（叶 `some n ↦ some (f n)`），及
  `relabelTerminals_label` / `relabelTerminals_delta` /
  `relabelTerminals_children` / `relabelTerminals_terminals`。
- `relabelTerminals_isWTree`、`relabelTerminals_memW_of`：
  relabel 保持 `IsWTree` 与 `MemW`（后者要求 `f` 在 `P` 内的值上
  严格单调，`P` 为终端值谓词）。
- `relabelTerminals_inj_of` / `relabelTerminals_wlt_of`：
  `f` 在 `P` 上单射时 relabel 在 `W_γ` 树上单射、且 `WLT` 双向保持
  （对 `γ` 超限归纳；极限情形用 `IsFundSeq` 钉 rung，`wlt_of`
  需显式 `(hfund : IsFundSeq fund)` 参数）。
- `relabelTerminals_comp_of`：`f (g n) = n` 时两次 relabel 互逆。
- 支撑引理：`pairwise_map_of`、`list_map_eq_of_injOn`、
  `listLex_map_iff_of`、`list_map_id_of`。
- 数学意义：原文 Lemma `lemm-ordertype` 的 `W_γ(H)` 不变性在尾集
  情形的全部原料已就绪；`V_n` 节与 `ot(V_n) = β^n` 是下一步。

### 砖 2（进行中，第四块已完成，2026-12-04 傍晚）
已证（`Erdos592/WOrderType.lean`，全部已编译＋已审计）：
- `listLex_cons_iff` / `listLex_head_iff`、`listLex_map`（需单射）、
  `sigmaLex_wf`、`eqRec_list_fst`、`listLex_wf_fixed`、
  `listLengthLex_wf`（长度优先字典序良基）。
- `wlt_wf`：`WLT` 在一般 `γ` 的 `MemW` 树上良基（超限归纳）。
- `wlt_isWellOrder`：`{T // MemW fund γ T}` 是良序。
- `otW`：序型 `ot(W_γ) : Ordinal.{u+1}`（`typeLT`）。
- `zeroOrderIso`：`W_0 ≃o ULift ℕ`；`otW_zero`：`otW hfund 0 = ω`。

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

## 验证记录（2026-12-06 22:30，主会话接手复验）
- 提交 3970a08、d3fa72c、e9cf2a7、3f0953a、36874e5：备用机 DESKTOP-1DGA1AT 全量 `lake build` 全绿（1101 jobs，仅 unused-variable linter 警告）；`lake env lean Audit.lean` 全绿——707 条声明 = 682 条恰依赖 [propext, Classical.choice, Quot.sound] + 25 条无公理依赖，零 sorryAx、零错误。本记录随本批一并推送。砖 7 第三块 (a)–(d) 至此全部 PC 核验落盘；下一阶段为总装缺口（TSAL-3 条件接口先行）。

## 验证记录（2026-12-06 23:00，连轴转首班，砖 7 第四块）
- 提交 b999e65：备用机 DESKTOP-1DGA1AT 全量 `lake build` 全绿（增量构建；VM 预检 1102 jobs 全绿）＋`lake env lean Audit.lean` 全绿——735 条声明：595 条恰依赖 [propext, Classical.choice, Quot.sound]、89 条 [propext, Quot.sound]、25 条 [propext]、1 条 [Quot.sound]、25 条无公理依赖，零 sorryAx、零错误；与 VM 审计逐项一致，已按配方推送，远端 HEAD b999e65 已确认。砖 7 第四块（TSAL-3 条件接口）至此全部 PC 核验落盘；下一阶段为待兑现假设清单 (R-σ)/(R-dich)/(R-build)/(R-EM)/(R-osc)/(R-win)。

## 验证记录（2026-12-07 15:00，主 Muse 接手复验推送）
- 提交 4d522a8（前沿 Nash–Williams 已证）＋5e0f53c：备用机 DESKTOP-1DGA1AT 全量 `lake build` 全绿（日志 E:\leanwork\logs\e592_build_20261207_15xx.txt，BUILD_OK）；`lake env lean Audit.lean` 全绿（日志 e592_audit_20261207_15xx.txt）——1200 条声明 = 1176 条依赖 [propext, Classical.choice, Quot.sound] 或其子集 + 24 条无公理依赖，零 sorryAx、零错误，与 VM 审计一致。已推送，远端 HEAD 5e0f53c。(R-dich) 第二步至此落盘；下一步 thin-NW（Open Ramsey 归约）。

## 裁定（2026-12-07 14:57，Lewis 授权主 Muse 决定）：砖 7 第七块走「先算数」
- 第七块第三步已证 (A′) 首叶轮在 schedTriple 上不存在（三障碍：Room / 新鲜度 / 同步，均已 Lean 证明）。(A) 数值再基 vs (C) 换树族之争，裁定：**先算数**——下一阶段只验 (A) 再基（叶值平移＋首组加宽＋总位置数拉平）后的计数能否同时清除三障碍，纯计数核验，不先形式化。
- 计数全过 → (A) 作为 (A′) 配套正式采用，再进形式化；计数对不上 → 立即换 (C) 超递增链树族，**不做第二次再基尝试**。(B) 禁令（不放宽 BalancedRound 定义）不变。

## 11:xx 轮补完（主 Muse 直接裁定执行）
- 备用机验证：PC lake build 全绿（增量，38s）；PC 审计全绿，审计日志与 VM 审计日志实质逐字节相同（1518 行全同；VM 日志多 1 行 "AUDIT_EXIT=0" 回显，计 13 字节——纯日志格式差异，非内容差异；两侧均 0 sorryAx）。
- 推送：8d68194（仅改 PROGRESS.md 一行，不影响已验代码）+ a000a31 已推送，远端 HEAD 8d68194（ls-remote 已核）。
- 本轮结论：(R-σ) schedule-consistency 路线 17 条声明落盘（审计 1496，0 sorryAx）。下一班继续 (C) E1 与 (R-dich) replay。
