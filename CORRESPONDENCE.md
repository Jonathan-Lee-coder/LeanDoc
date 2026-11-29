# DLMST 预印本 ↔ Lean 定理对照表

**口径**：2026-11-28（第 316 批后），279 模块 / 54183 行 / 2356 条审计（逐文件行数合计；`cat DLMST/*.lean | wc -l` 同为 54183）（`Axioms.lean`，`#print axioms` 全部只含 `propext / Classical.choice / Quot.sound`，0 `sorryAx`）。
**编号**：列出的编号按预印本；若编号有出入，以「论文内容」一列的描述为准。Lean 名可在 `Axioms.lean` 中直接 grep 复核。

**关系标记**：
- 逐字 —— 陈述与论文同义，前提也基本一致；
- 加强 —— 结论更强或前提更弱（都是可机检的真命题）；
- 放弱 —— 结论比论文弱，或多了论文没有的前提；
- 重述 —— 换了等价/接口化说法，便于递归消费；
- 条件化 —— 论文里的概率/估计/存在性陈述被写成「给定这些数据则……」的确定性形式；
- 空洞 —— 陈述为真但前提互不相容（vacuous），不构成对论文的支持；
- 未做 —— 尚未写出。

---

## §1–§2 基础

| 论文内容 | Lean 命题 | 关键前提 | 关系 |
| --- | --- | --- | --- |
| §1 记号：多重图、连通、森林、生成森林、MSF、权重和 | `MsfKernel.lean`：`WGraph`、`Conn`、`IsForest`、`IsSpanningForestOf`、`IsMSFOf`、`wsum` | — | 逐字（自定定义） |
| Fact 2.5：轻边/割性质（最轻出边可入某 MSF） | `LightSpan.lean`：`LightSpan`、`supported_of`、`exists_msf_contains` 系列 | 权重全序 | 逐字 |
| 阈值图与重标号的单调性 | `MsfKernel.lean` 阈值边集单调、权重保序重标号 | — | 加强（任意阈值） |
| 交换论证（割/环性质） | `Exchange.lean`：`conn_insert_sep` 等整条链 | — | 逐字 |
| 森林中路径唯一 | `Tree.lean`：`Path.split` 等显式边序列手术 | — | 加强（显式路径） |
| `U(F)`（不被森林支持的边） | `Exchange.lean` / `LightSpan.lean` | — | 逐字 |
| Borůvka 一轮不成环；单边轮可扩 | `Boruvka.lean`：`boruvka_forest(_in/_at)`、`boruvka_round_at` | 蓝规则（每分量一条最轻出边） | 逐字 |
| 相位减半：`c_k ≤ 2m/2^k` | `BoruvkaHalving.lean` / `InstanceCount.lean`：`compCount_halves`、`c_k` 界 | 每分量有出边（激活） | 逐字（条件化） |
| Lemma 1.2：证书式 `\|F\|+\|U(F)\|+Σ\|Eᵢ\| ≤ εm+C_ε√(mn)` | `Certificate.lean` / `CertificateBuild.lean`：`Certificate`、`linear_of_display` | 显示式 | 逐字（接口化） |

## §3.1–§3.3 工具

| 论文内容 | Lean 命题 | 关键前提 | 关系 |
| --- | --- | --- | --- |
| Lemma 3.2：批量选择的二择一（支持或投影） | `Batch.lean`：`batch_at_vertex`、`exists_cnd`、`supported_of_declared`、**`batch_supported_or_project`** | `BatchSpec` / `SpokeSpec`（其存在性由 `BatchSel.lean` 给出） | 逐字（条件化） |
| Lemma 3.3：测试/比较的正确性 | `Queries.lean`、`ScanOfSlot.lean`、`Portals.lean` | — | 重述 |
| Lemma 3.7：偏好 = 路径上的最重边 | `PrefTrail.lean`：**`prefFind_iff_trail_weight`** | — | 逐字 |
| Lemma 3.9：向量极大与 `log\|A\| ≤ 4√(2n log n)` | `VectorMaxima.lean`：`maxima_vector_determined`、`maxima_vectors_card`、`pref_vectors_le` | — | 逐字 |
| Lemma 3.10：历史条数上界 | `HistoryCount.lean`：`card_histories_le`、`log_card_histories_le` | 轮数据 | 逐字 |
| Lemma 3.10 实例局部版（`m=\|E₀\|`、`n=\|P\|`） | `InstanceHistory.lean`：`degOn`、`sum_degOn_le`、`sum_log_degOn_le`、`card_spokeOKOn_le`、`card_subsetsOn_le_choose`、`card_historiesOn_le`、`log_card_historiesOn_le`、`LegalOn`、`exists_good_scheduleOn`（非空性 `legalOn_canonical`） | `hends`（`E₀` 的端点都在 `P` 内）；`hB : B ⊆ E₀`（下游） | 逐字（把全局口径 `m,n` 换成实例口径，代价是 `hends`） |
| Lemma 3.11：调度（丢失量的和界） | `ScheduleBound.lean`：`exists_schedule_lost_le`、`exists_schedule_lost_paper`；实例形式 `InstanceCount.lean`：`lemma311_on` | — | 逐字 |
| Lemma 3.11 与实例局部 3.10 的合成（即 `EvidenceOn.hlost` 的形状） | `InstanceHistory.lean`：**`exists_schedule_lostOn_paper`**（`∃ρ, ∀H∈Hs, lostOn·log2 ≤ (2√2+4)t²√(\|E₀\|\|P\|) + 2\|E₀\|/t`） | `ht : 2 ≤ t`、`H ∈ LegalOn P E₀ e₀` | 逐字（精确平均，无概率） |
| `EvidenceOn` 的真值构造：`hc`／`agree`／`hlost` 变定理 | `DriverEvidence.lean`：`history_legalOn`、`truthCand`、**`evidenceOn_of_good_schedule`**、`agree_truthOn`、`card_U_le_number_bound_of_truth`、`exists_good_schedule` | **(a) 调用自己的 schedule 恰好是好的**、**(b) Lemma 3.7 逐边 `edge_ok`**、`hB : B ⊆ E₀`、`hP0 : 0 < P.card` | 条件化（只剩这两条前提，见 B6） |
| `DriverCall` 接口非空 | `DriverWitness.lean`：`Gpar`（两点五平行边）、`incident_all`、`preF_par_card_le`、**`callPar`**（`hsupply` 由「森林 ≤1 条 < 5 条关联边」给出）、`callPar_nonempty`、**`callPar_legalOn`**（把 `history_legalOn` 落到真实驱动） | 模型层面的可满足性；不声称算法行为 | 见证（非空洞） |
| 小实例上「好调度」自动成立 | `SmallInstance.lean`：`History.lostOn_le_card`、**`lostOn_log_le_of_bound`**、`callPar2`、`callPar2_hbig`、`callPar2_good`、**`callPar2_evidence`**、**`callPar2_card_U`** | `|E₀|·log2 ≤ (2√2+4)t²√(|E₀||P|)+2|E₀|/t`（小实例自动满足）；`edge_ok` 仍为前提 | 加强（B6 的基例：任意调度都好） |
| Lemma 3.7 的结论（`bad` 形式） | `Lemma37Bad.lean`：**`errOf_truth_iff`**、`evidenceOn_of_good_schedule_badFor`、**`card_U_le_number_bound_of_badFor`** | `∀ e ∈ E₀, ¬supported → badFor e (R.sched e)`（真值估计下 `errOf` 的第二析取消失） | 逐字（与 `errOf` 形式等价，更贴论文） |
| Lemma 3.7 逐边前提：`t=1` 自动成立 | `ProcDriver.lean`：**`History.badFor_one`**（单轮调用每个轮次对每条边都是坏轮）、**`DriverCall.badFor_of_unsupp_one`**、`evidenceOn_of_good_schedule_one`、`callPar_one_hbig`／`callPar_one_good`／**`callPar_evidence_uncond`** | **无**（定义 3.4 的尾条件在 `Fin 1` 上为空量词） | 逐字（定义性坍塌，非算法行为） |
| Lemma 3.7 逐边前提：一般 `t` 从层级链推出 | `ProcDriver.lean`：**`history_spoke_incident`**（链的 `hspoke` 由供给推出）、**`badFor_of_procChains`**、**`evidenceOn_of_procChains`**、**`card_U_le_number_bound_of_procChains`** | 每条边一条 `ProcChain`（`hproj`／`hfroz`／`hret`／`hsub`／`hmsf`／`hlift`／`hσS` 即算法的过程义务）＋好调度前提 | 合成（把 `ProcChain` 的 `errOf` 用真值估计与 `errOf_truth_iff` 化成第一百一十九批的 `hbad`；`hcons`／`hspoke` 已由接口给出） |
| 平行边见证的每条边都被支持 | `WitnessSupported.lean`：**`head_kept`**（第 0 轮扫描 = 实例按权排序全表；Kruskal 保留其首元素，进 `preF (2^2)`）、**`all_supported`**、`badFor_vacuous`、**`callPar2_unsupp_empty`**／**`callPar2_U_eq_empty`**、**`callPar2_evidence_uncond`**、`callPar2_card_U_uncond` | **无** | 加强（该见证上 `edge_ok` 空真、`U=∅`；`EvidenceOn` 无前提居留，数值界平凡） |
| Lemma 3.7 过程侧：驱动形态的层级链 | `ChainDriver.lean`：`ProcChain.unSupp_errOf_on`、**`badFor_of_procChainsOn`**（链只建在 `E₀` 上）、**`history_spoke_frozen`**（块内批次冻结 ⟹ 辐条冻结 ⟹ `hfroz` 由接口推出）、**`ProcChain.ofDriver`**、**`badFor_of_driverChains`**（逐边前提 = 算法义务 `hproj`／`hret`／`hsub`／`hmsf`／`hlift`／`hσS` + 根识别 + `hchild`） | `∀ e ∈ E₀, ¬supported → badFor`（推论）；`hcons`／`hfroz`／`hspoke` 已由驱动接口给出 |
| 层级链的形状：接口只表示无休止投影 | `ChainShape.lean`：**`ProcChain.childF_nonempty`**（无自环 ⟹ 每层孩子森林非空）、**`not_chain_of_empty_child`**／**`not_chain_of_eventually_empty`** | 论文的有限链（`lemma37_error`：`∀ j ≥ d, supp`，只对 `j < d` 要求投影步）与之不同构；链路线是充分证书（B7） |
| 过程侧的单一入口：驱动形态 ⟹ §3.5 界 | `ChainShape.lean`：**`evidenceOn_of_driverChains`**、**`card_U_le_number_bound_of_driverChains`** | `EvidenceOn` 与 `\|U\| ≤ 10t²√(\|E₀\|\|P\|)+4\|E₀\|/t`，前提 = `hBfroz` + 算法义务 `hproj`/`hret`/`hsub`/`hmsf`/`hlift`/`hσS` + 根识别 + `hchild` + 好调度 + `hB` + `0<\|P\|` + `2≤t` |
| 单层步骤接口：过程侧的最小数据 | `OneStep.lean`：**`StepData`**（一层的 slot/森林/子实例/提升路径 + `hcons`/`hproj`/`hfroz`/`hret`/`hsub`/`hmsf`/`hspoke`/`hlift`/`hσS`）、**`StepData.step_error`**／**`StepData.badFor`**（**无**孩子支持前提）、`ProcChain.stepData`、**`badFor_of_stepsOn`**、**`badFor_of_procChains_noChild`**（`hchild` 冗余）、`evidenceOn_of_steps`、**`card_U_le_number_bound_of_steps`** | `∀ e ∈ E₀, ¬supported → badFor`；§3.5 界只剩 `2≤t`、`hB`、`0<\|P\|`、好调度 |
| 投影判据：不支持 ⟹ `project` | `ProjectRule.lean`：**`not_prefFind_of_unsupp`**（辐条关联 + 门户相异 + `w(σu),w(σv) ≤ w(e)` + 不支持 ⟹ 不 `find`）、**`supported_mono`**、**`DriverCall.pref_project_of_unsupp`**、**`StepData.ofDriver`**、**`badFor_of_stepObligations`**、`evidenceOn_of_stepObligations`、**`card_U_le_number_bound_of_stepObligations`** | `hproj` 由状态推出；逐边义务只剩 `hret`/`hsub`/`hmsf`/`hlift`/`hσS` 与 `S`/`es` |
| 辐条属于批次；几何化每边义务 | `SpokeInst.lean`：**`history_spoke_mem_B`**（辐条 ∈ 本轮批次 `B b i`）、**`history_spoke_mem_of_batch`**（`B b i ⊆ S` ⟹ `hσS`）、**`badFor_of_geomObligations`**、**`evidenceOn_of_geomObligations`**、**`card_U_le_number_bound_of_geomObligations`** | `hσS` 由批次包含推出；与第 125 批合起来，逐边只剩算法数据 `hret`/`hsub`/`S`/`es`/`hmsf`/`hlift` 与几何三条 |
| 森林单调；`hret`／`hsub` 消去 | `ForestMono.lean`：**`forestUpTo_mono`**、**`history_forest_mono`**、**`history_forest_sub_F`**、**`nextForest`**、**`hret_nextForest`**、**`nextForest_sub`**、**`badFor_of_geomObligations_next`**、**`evidenceOn_of_geomObligations_next`**、**`card_U_le_number_bound_of_geomObligations_next`** | `hret`／`hsub` 取 `nextForest` 时无需假设；剩余 = `hmsf`／`hlift`（关于 `nextForest`）+ `S`/`es` + 几何三条 |
| 辐条轻量条件来自选择集 | `SpokeLe.lean`：**`history_spoke_weight_le_of_mem`**（保留）；~~`badFor_of_selObligations`~~ 等三条（第 243 批废除） | 轻量前提化为 `e ∈ selAt`（两端）；端到端封装空真，已删除（第 129 批判定、第 243 批执行） |
| 轻辐条与子实例支持互斥（更正） | `LightVacuous.lean`：**`supported_of_light_and_child`**、**`unsupp_false_of_light_and_child`**、**`pE_gt_of_unsupp`** | 第 126／127／128 批的 `hproj` 派生封装在 `¬supported` 分支前提互斥、结论空真，**已废除**（第 243 批）；非空路线 = 第 125 批 `badFor_of_stepObligations` + 第 124 批 `StepData` |
| 子返回对在森林子实例下由已证引理构造（第 244 批） | `StepReturnOfForest.lean`：**`StepData.ofForestReturn`**、`DriverCall.ForestReturn`、`ForestReturn.toStepData`、`badFor_of_forestReturns`、`card_U_le_number_bound_of_forestReturns` | 子实例是森林 + 门户图阈值连通 + 逐 `S` 辐条界 ⟹ `hmsf`／`hlift` 自动（`IsMSFOf.self_of_forest` + `liftsLe_of_childConnW`）；`hproj` 仍是算法义务（B8）；一般子实例的返回存在性由第 245 批给出，接真实子调用仍属 B1。**第 246 批更正**：本行所述驱动层打包（`ForestReturn` 与两条收尾定理）前提集为空，已删除，改为反驳 `history_spoke_adm`／`no_returnSet` |
| `hlift` ⟺ 门户阈值连通；任意子实例下的返回对（第 245 批） | `StepReturnPortal.lean`：**`liftsLe_iff_conn_portal`**、`StepData.portal_conn`、`StepData.ofPortalReturn`、`DriverCall.PortalReturn`、`badFor_of_portalReturns`、`card_U_le_number_bound_of_portalReturns` | 「辐条 ∈ `S`」+ 逐 `S` 辐条界下，提升链存在 ⟺ 门户图 `G[S≤θ]` 连通两门户（正向 `LiftsLe.conn_portal`，反向在门户图 MSF 上 `liftsLe_of_childConnW`）；`hmsf` 取 `G[S]` 的 MSF（`exists_isMSFOf`），不再要求子实例是森林；`hproj`（B8）与真实子调用接线（B1）仍开放。**第 246 批更正**：本行所述 `PortalReturn` 驱动层打包前提为空，已删除 |
| 驱动层返回打包的前提为空（第 246 批，整肃） | `DriverReturnAudit.lean`：**`history_spoke_adm`**、`no_returnSet`、`forestReturn_shape_false`、`spoke_mem_B_not_mem_F` | 辐条必属本轮 `selAt`，而 `selAt` 只含 `adm := (· ∉ F)` 的边，故辐条 ∉ 调用森林 `F`；于是「辐条 ∈ `S`」与「`S ⊆ F`」不可兼得，第 244／245 批的 `ForestReturn`／`PortalReturn` 打包及其 4 条收尾定理前提为空、已删除。正确方向是第 131 批的增广史（返回进入下一轮之后的森林），仍属 B1 |
| 修正后的返回接口：只把返回的 MSF 放进 `F`（第 247 批） | `StepReturnMSF.lean`：**`StepData.ofPortalMSF`**、`DriverCall.PortalStep`、`spoke_not_mem_of_sub`、`badFor_of_portalSteps`、`card_U_le_number_bound_of_portalSteps` | 子实例 `S` 装辐条 + 门户阈值连通（不要求 `S ⊆ F`）；进入森林与后续轮次的是返回的 MSF `F₁`（`F₁ ⊆ F`、`F₁ ⊆` 后续森林）。`F₁` 不含本轮辐条（`history_spoke_adm` 的推论），故打包可满足；`F₁` 进入后续森林仍须 B1 增广史（未写） |
| 增广史：子返回进入后续轮次森林（第 248 批） | `AugHistory.lean`：**`History.aug`**、`aug_consistent`、`aug_forest_le`、`aug_hret`、`aug_pref_own`、`StepData.ofPortalMSFAug`、`PortalStep.toStepDataAug`、`badFor_aug` | 从轮 `r+1` 起把 `F₁` 并入所有森林（辐条不变、动作重算）；`hcons`／`hret` 由增广导出，`hproj` 转到该轮未变的森林；不支持边在增广史里出现坏轮，补上第 130 批反例的另一半。仍无真正递归调用（B1 数据层接线） |
| 增广史的几何卫生（第 249 批） | `AugHygiene.lean`：`History.aug_forest_sub`、`aug_hFsp`、`aug_forest_eq_of_sub`、`aug_forest_isForest`；`DriverCall.history_avoids_F`、`aug_forest_sub_F`、`aug_hFsp`、`PortalStep.aug_hFsp`、`PortalStep.aug_forest_sub_F` | `hFsp` 与「森林 ⊆ 调用森林」在增广下保持（`F₁ ⊆ F`）；`F₁` 已在当轮森林时森林性逐轮保留。并集一般不保森林性，增广史上的 `geomFamily`／`htruth` 整体移植未写 |
| 统一增广史：每轮一份返回（第 250 批） | `AugUniform.lean`：`History.augAll`、`augAll_consistent`、`augAll_ret_mem`、`augAll_hret`、`augAll_forest_sub`、`augAll_hFsp`、`StepData.ofPortalMSFAll` | 第 `i` 轮森林并入更早各轮返回 `Ret r`；`hret` 按构造成立（唯一时序输入 `F₁ ⊆ Ret (e 的轮)`）；卫生条件多返回版。返回只在块内传播，跨块与「子调用对象」未写（B1） |
| 驱动层统一增广史（第 251 批） | `AugDriver.lean`：`DriverCall.augHist`、`augHist_consistent`、`augHist_hFsp`、`augHist_forest_sub_F`、`PortalStep.toStepDataAll`、`PortalStep.badFor_all`、`badFor_of_augSteps` | 同一个统一增广史对所有不支持边 `badFor`（第 248 批逐边增广做不到）；`U`／`lostOn` 链仍在 `R.history` 上，增广史重跑未写（B1） |
| 统一增广史上的 §3.5 计数（第 252 批） | `AugCount.lean`：`aug_truth_misOn`、`card_U_le_number_bound_of_augSteps` | `|U| ≤ 10t²√(mn)+4m/t` 在 `augHist` 上成立；逐边前提 `PortalStep`、`hproj`、`F₁ ⊆ Ret`、`0 < t`、Lemma 3.11 的 `hlost`（未证）。非端到端：`hproj`（B8）、`hlost`、跨块传播仍缺 |
| 跨块统一增广史（第 253 批） | `AugCross.lean`：`roundIdx_lt_of_val_lt`、`History.augCross`、`augCross_consistent`、`augCross_ret_mem`、`augCross_forest_sub`、`augCross_hFsp`、`StepData.ofPortalMSFCross` | 逐轮返回 `Ret : Fin t × Fin t → Finset E` 沿扁平轮序传播；`hret` 由 `roundIdx_lt_of_val_lt` 推出；卫生条件多返回版。无真正子调用（B1），并集不保森林性 |
| 驱动层跨块增广史与计数（第 254 批） | `AugCrossDriver.lean`：`DriverCall.augCrossHist`、`augCrossHist_hFsp`、`augCrossHist_forest_sub_F`、`PortalStep.toStepDataCross`、`PortalStep.badFor_cross`、`badFor_of_crossSteps`、`cross_truth_misOn`、`card_U_le_number_bound_of_crossSteps` | 跨块增广史在驱动层统一端局，并在其上重跑 §3.5 计数；前提同第 252 批加 `hlost`。`hproj`（B8）、`hlost`、真正子调用（B1）仍缺 |
| 增广的保守性（第 255 批） | `AugConservative.lean`：`augAll_empty_forest`、`augAll_empty_pref(_consistent)`、`augCross_empty_forest`、`augCross_empty_pref(_consistent)`、`augAll_forest_eq_of_sub`、`augCross_forest_eq_of_sub` | 空返回表恢复原森林与原动作（配一致性即原 `pref`）；已含返回被吸收。整史等式不做（返回非空时不应相等） |
| 空返回下的谓词保持（第 256 批） | `AugPreserve.lean`：`augAll_badFor_empty`、`augCross_badFor_empty`、`augAll_lostOn_empty`、`augCross_lostOn_empty`、`augHist_empty_lostOn`、`augCrossHist_empty_lostOn` | 空返回增广的 `badFor` 等价、`lostOn` 相等；至此空返回增广在森林/动作/`badFor`/`lostOn` 四层都包含原模型。非空返回的 `lostOn` 变化不做 |
| 增广对返回表的单调性（第 257 批） | `AugMono.lean`：`augAll_forest_mono`、`augCross_forest_mono`、`augAll_forest_empty_le`、`augCross_forest_empty_le`、`augHist_forest_mono`、`augCrossHist_forest_mono` | 返回表增长 ⟹ 增广森林增长；空返回表是最小增广。`pref`／`badFor` 不随返回表单调 |
| 极大返回表（第 258 批） | `AugMaxRet.lean`：`retOf`、`retOf_mem`、`retOf_sub_F`、`augCrossHist_hFsp_retOf`、`augCrossHist_forest_sub_F_retOf`、`toStepDataMax`、`badFor_of_maxSteps`、`card_U_le_number_bound_of_maxSteps` | `hRetF` 由构造消去（每轮返回 = 该轮各边 `F₁` 之并）；`hproj`／`hlost` 仍是前提 |
| `retOf` 的最优性（第 259 批） | `AugMinRet.lean`：`retOf_le`、`augCrossHist_forest_retOf_le`、`retOf_mono` | `retOf` 是满足 `hRetF` 的最小返回表，其增广森林最小；逐边 `F₁` 增长 ⟹ 表增长 |
| 增广的因果性（第 260 批） | `AugCausal.lean`：`augCross_forest/pref_of_empty_before`、`augAll_forest/pref_of_empty_before`、驱动层 `augCrossHist/augHist_pref_of_empty_before`、`pref_project_of_empty_before`／`pref_project_augHist` | 返回只进入未来，不改写过去；`hproj` 只需在原史上证（返回从 `e` 轮之后开始）。返回早于该轮时动作确实改变 |
| `hproj` 转移的弱化（第 270 批） | `AugHproj.lean`：`augCross_pref_of_ret_sub_forest`、`augAll_pref_of_ret_sub_forest`、`pref_project_of_ret_sub_forest`、`pref_project_augHist_ret_sub` | 更早返回 ⊆ `e` 轮原森林即可（弱于「返回全空」） | 已机检；该包含关系对论文调度是否成立未机检（B1） |
| 增广森林一般非森林（第 261 批） | `AugNotForest.lean`：`not_isForest_insert_of_conn`、`Gpar2`、`isForest_single`、`not_isForest_pair`、`aug_not_isForest` | 二点二平行边见证：`{0}`、`{1}` 各自是森林，增广并集 `{0,1}` 不是；逐轮森林性不延伸到增广史，`geomFamily` 路线受此限制 |
| `hlost` 的组合充分条件（第 262 批） | `AugHlost.lean`：`hB_one`、`augCrossHist_hlost_of_card`、`augCrossHist_hlost_one`、`card_U_le_number_bound_of_maxSteps_one` | `|E₀| log 2 ≤ B` ⟹ `hlost`；`t=1` 时自动，计数定理只剩 `hproj`。**不是** Lemma 3.11，只是粗糙充分条件 |
| `hlost` 的规模充分条件（第 263 批） | `AugHlostSmall.lean`：`hB_of_le_four`、`hB_of_card_small`、`augCrossHist_hlost_of_small`、`card_U_le_number_bound_of_maxSteps_small` | `|E₀| ≤ t⁴|P|` ⟹ `hlost`（主项吸收 `m log 2`，无需 `t≥4`）；计数定理只剩 `hproj` 与规模条件。仍是充分条件，**不是** Lemma 3.11 |
| `hlost` 的损失率充分条件（第 264 批） | `AugHlostFew.lean`：`hB_of_lostOn_scaled`、`log_two_le_scale_sqrt`、`hB_of_lostOn_le_sq`、`augCrossHist_hlost_of_lostOn_le`、`card_U_le_number_bound_of_maxSteps_few`、`*_small_or_few` | `lostOn ≤ t²·ℓ` 且 `ℓ log 2 ≤ C√(mn)` ⟹ `hlost`；`|E₀|,|P| ≥ 1` 时 `ℓ=1` 自动；与规模条件任一成立即可。仍是充分条件 |
| 配额 1 搜索输入互不相交（第 265 批） | `SelDisjoint.lean`：`fiber_disjoint`、`sum_fiber_card_eq`、`sum_fiber_card_le_discarded`、`quota1_inputs_le` | 纤维互不相交 ⟹ 和 = 并集基数 ≤ 被弃半区；`|D| ≤ m/2` 时和 ≤ `m/2`，即 `Halving.hsearch` 的形状 |
| 规模条件不可省／Lemma 3.11 是真的（第 266 批） | `HlostSharp.lean`：`hB_fails_of_large`、`hlost_not_from_trivial_card_real`、`hlost_not_from_trivial_card` | `t ≥ 4`、`m ≥ 4096t⁴n` 时最坏损失 `lostOn = m` 使 `hlost` 失败；平凡界推不出 `hlost`，一般参数下 Lemma 3.11 不可省（否证的是不等式，不是损失的可达性） |
| Claim 3.12：查询数 `O(t²√(mn))` | `Sampling.lean`、`QueryCount.lean`：`sampleSets_*`、`card_U_le_number_bound_of_queries`、`card_U_le_display_form_of_queries`；`Driver.lean`：`round_budget_sum` | 逐轮查询数据 | 逐字（计数，不含概率） |

## §3.4–§3.6 轮次、估计、显示式

| 论文内容 | Lean 命题 | 关键前提 | 关系 |
| --- | --- | --- | --- |
| §3.4 轮/坏轮/历史/几何族 | `Rounds.lean`、`History.lean`、`Geometric.lean`、`GeometricHistory.lean`、`HistoryOfRounds.lean`：`geomFamily_log_ceil_le`、`sum_sqrt_card_fibre_le`、`sampleSets_geomFamily_*` | 轮数据 | 重述 |
| Claim 3.5/3.6：采样估计（显示 `herrU`）与 `γ²·40000√(mn)+16m/γ` | `EstimateBound.lean`、`InstanceCount.lean`：`estOfOn`、`geomFamilyOn`、`truth_of_historyOn`、`driverScheme_herrU`、`display_of_driver` | **`hsup`（数据假设）**、全局 `m=\|E\|`/实例 `m=\|E₀\|` 两种口径 | 条件化（概率陈述未形式化） |
| §3.5 轮次求和 / 全局分类 | `RoundScan.lean`、`ProcChain.lean`、`Assembly.lean`：`errors_levels`、`lemma12_bound`、`round_budget_sum_paper` | — | 逐字 |
| §3.6 一次调用的产出 `(F,P′,cls)` 与 `CallOut` | `CallFromRounds.lean`、`Section36.lean`、`Procedure.lean`、`DriverCall.lean`：`CallOut`、`CallOut.ofClass`/`ofForest`、`display_of_callout`、`comparisons_of_levels`、`portals_shrink`、`Step.ofCallOut`；构造侧 `RoundScan.lean`：`isForest_K`、`roundData_F`、`sum_kidE_le_batches`、`ofScan_wf` | `CallOut` 的字段（**`hUkid`：未被宣告的孩子边即不被支持**） | 重述（**与 §4 不同构，见边界 B1**） |
| §3.7 策略与层链 | `Procedure.lean`：`Strategy`、`Level.allChildren`、`Step.ofCalls`、`Level.next`、`Level.chain`、`LevelChain.chain_step`、`display_of_strategy`；`DriverSelect.lean`：`Strategy.Strict`/`Leaf`、`chain_insts_empty_of_le` | 良构策略 | 逐字 |
| 逐实例代价递推 / 条件线性 | `CostLinear.lean`、`LevelSize.lean`：`cost_linear`、`cost_linear_of_nodes`、`htd_all_roots_impossible` | 节点显示式（层边减半已删，见 B2） | 放弱（见边界 B2） |
| §3.6 层模型总工作量线性 | `LevelLinear.lean`：**`level_edges_summable`**、`level_verts_summable`、`level_work_linear`、`chain_work_linear`、**`chain_display_of_calls`**、**`chain_work_linear_of_calls`** | 逐层显示（由 `chain_display_of_calls` 化归为逐实例孩子界）；`ε ≤ 1/4`、`N ≤ 2M` | 逐字（论文的「各层规模之和」口径，不用边减半） |
| §3.6 逐调用计数 ⟹ 层链总工作量线性（层级 `t_d = γ(d+1)³`） | `LevelWork.lean`：**`chain_edges_display`**（§3.5 估计算 `10t_d²√(mn)+4m/t_d` + p.24 输入计数 ⟹ 层边总数 `10t_d²√(m_d n_d)+4m_d/t_d+(2t_d²+t_d+64t_d⁷)n_d`）、**`level_work_poly`**（增长系数 `γ²(d+1)⁶`、`γ⁷(d+1)²¹` 被 `4^{-d}` 顶点衰减吸收 ⟹ `Σ(n_d+m_d) ≤ 4N/3+(4/3)(M+R)`）、**`chain_work_linear_counts`**（策略链上对所有深度一致） | 逐调用的两个数值不等式（`hU`、`hrnd`，即 §3.1–§3.5 的解析输出）；`γ ≥ 16` | 逐字（不要求层统一 `C`，不用 `htd`，不用边减半） |
| §3.6 端到端：同一组前提同时给出显示式与总工作量线性 | `LevelWork.lean`：**`strategy_display_and_work`**（`display_of_strategy_of_nat_counts` + `chain_work_linear_of_counts_bounded`，桥接 `input_poly_of_nat`）；`CostLinear.lean`：`strict_of_shrink`、`cost_linear_of_shrink` | 逐实例（`d ≤ \|E₀\|`）`\|U\| ≤ 10t_d²√(mn)+4m/t_d` 与 `Σ\|kidE\| ≤ \|U\|+2t_d²(n−1)⁺+t_d((n−1)⁺+r_d²n)`（**自然数减法**，退化 `(∅,∅)` 实例上可满足）；`hnm`；常数条件 | 逐字（前提集最小化：无需逐实例非空、无需统一 `C`） |

## §4 收缩递归

| 论文内容 | Lean 命题 | 关键前提 | 关系 |
| --- | --- | --- | --- |
| §4 一步：孩子最优 ⟹ 拼接最优（整图形式） | `Contract.lean`：**`isMSF_union_cGraph`**、`isSpanningForest_cGraph_of_union`、`wsum_splice_le_iff` | `F ⊆ M`，孩子 MSF | 逐字 |
| §4 一步（实例形式，递归真正消费的形状） | `Contract.lean`：**`isMSFOf_union_cGraph`**、`isMSFOf_union_cGraph_child` | `F ⊆ M ⊆ E₀`，孩子 `IsMSFOf` | 逐字 |
| §4 收缩尺寸与孩子规模 | `ContractSize.lean`：`contract_step_sound_and_small''`、`four_mul_repSet_card_le`、`four_mul_child_forest_card_le`、`contract_two_levels''` | 两相位、`hcontract`（由相位自动给出，`hcontract_of_phases`） | 逐字 |
| §4 一步的记录与策略 | `ContractStrategy.lean`：`ContractOut`、`ContractStep`、`ContractWf`、`contractOutOfTower`、`contractStrategyTower` | 同上 | 重述 |
| 塔：任意深度的 MSF 可靠性 | `Tower.lean`：~~`tower_sound`~~、~~`tower_terminates`~~（第 243 批废除）；保留 `tower_sound_bd`、`tower_msf_of_stop` | **激活：每一层、每一相位、每个顶点都有出边**（无界版前提不自洽，`activated_false_of_pos`） | 无界版**已废除**（判决见 B3）；有界停止版可满足 |
| 塔：权重望远镜 / 边数相加 | `Tower.lean`：**`tower_wsum`**、`tower_card`、`tower_wsum_lvl` | 同上 | 空洞（推理本身已机检，前提不自洽） |
| 塔：规模 `4^d·\|lvlVerts d\| ≤ \|P\|`、`4^(d+1)·\|B\| ≤ \|P\|` | `Tower.lean`：**`four_pow_mul_lvlVerts_le`**、`tower_small` | 同上 | 空洞 |
| §4 结论：MSF 且 `3\|F\| ≤ 4\|P\|`（显示式） | `ContractStrategy.lean`：~~`contractDisplay`~~、~~`contractStrategyTower_display`~~（废除）；保留 `tower_work_log` 与 `ContractDisplayStop.contractDisplay_stop` | 激活（同上）+ 工作量前提 | 无界版**已废除**（第 243 批）；停止版可满足 |
| 主定理打包 | `Main.lean`：~~`mst_main`~~、~~`mst_main_weight`~~、~~`mst_main_log`~~、~~`mst_main_root_conn`~~（第 243 批废除）；保留 `mst_main_stop` | `TowerInputs` / 无界 `hact` | **已废除**；判决 `towerInputs_false`、`mst_main_log_hypotheses_false`、`mst_main_root_conn_hypotheses_false` 保留 |
| §4 在**自选停止深度**（第 112 批） | `TowerDepth.lean`：**`four_pow_mul_lvlVerts_le_of_lt`**（`d ≤ D` 上的测度）、**`lvlVerts_card_le_one_of_le_pow`**（`\|P\| ≤ 4^D` ⟹ 底部塌缩，`hstop` 由测度**推出**）、**`mst_stop_depth`**（`D = log₄\|P\|+1`，MSF 且 `\|F\| ≤ \|P\|−1`）、`mst_stop_depth_three_fourths`、`mst_stop_depth_weight`、`mst_stop_depth_package` | 激活只在 `d < D`；无界 `hact` 不再出现 | 加强（把 `D` 与 `hstop` 从假设变成结论；仍假设 `D` 以下激活） |
| §4 塔**无条件正确**（第 113 批） | `TowerUncond.lean`：**`contract_step_sound_nohact`**、**`tower_sound_nohact`**、`tower_msf_at_stop_nohact(_card)`、**`lvlVerts_succ_lt`**（`≥2` 顶点层严格收缩，激活由连通性推出）、`lvlVerts_le_one_or_card_add_le`、`lvlVerts_card_le_one_at_card`、**`mst_main_connected`**（连通 ⟹ MSF 且 `\|F\| ≤ \|P\|−1`）、`mst_main_connected_three_fourths`（`3\|F\| ≤ 4\|P\|`）、`mst_main_connected_weight`、`mst_main_connected_package`、**`activated_iff_two_le_compCountOn`** | 仅 `hPE`、`0 < \|P\|`、`G[E₀]` 在 `P` 上连通；**无任何激活假设** | 加强（B3 的“正确性 + 4/3”半边现在无条件；测度 `\|P\|/4^d` 账仍属第 112 批的有界激活版） |
| **可满足的停机接口**（替代品） | `Tower.lean`：`tower_sound_bd`、`tower_msf_of_stop`、`tower_msf_of_stop_card`；`Main.lean`：**`mst_main_stop`** | 激活只在 `d < D`；`\|lvlVerts D\| ≤ 1` | 放弱（结论 `\|F\| ≤ \|P\|−1`，不再声称 `4/3`） |
| 停机接口的 `4/3`（第一百一十七批） | `StopFourThirds.lean`：**`answer_three_fourths`**、**`mst_main_stop_three_fourths`**、`stop_witness_three_fourths` | 与 `mst_main_stop` 同一组停止前提 | 逐字（`|F| ≤ |P|−1` ⟹ `3|F| ≤ 4|P|`；同一四顶点见证） |
| §3.6 显示 ↔ §4 塔（R1 组装） | `TowerLevels.lean`：`towerLevelChain`/`towerLevelChain_step`、`tower_display_rest`/`tower_display_poly`、`tower_e2e`、`tower_e2e_witness` | 显示只吃计数层链；激活只需 `d < D`（尾部空层） | 已组装（分析接口）；强显示 `ρ<1` 对链式递归被 `hshr_refuted` 否证，线性仍需分支递归（B2/B4） |
| §4 的分支递归（B2：由逐实例显示推线性代价） | `BranchRec.lean`：`kidE_le_of_display`、`kidE_display_of_counts`、`child_shrink_of_counts`、**`cost_linear_of_counts`**、`exists_displayC_phase` | 显示式在每个实例上成立（逐节点计数数据）；`T` 是计数代价 | 条件化（数据前提：逐节点 `hU` 估计、轮次、`n ≤ 2m/2^{2j}`、代价递归 `hrec`） |
| §3.4–§3.5 的概率语言（B4：期望、Markov、尾界、成功概率） | `Prob.lean`：`unifProb`/`unifExpect`、`markov`、`History.unifExpect_two_pow_lost_le`、`History.lost_tail_prob`、`sample_budget_exp`、`bad_prob_le`、`claim312_success_prob`、`claim312_exists_via_prob`；**第一百零九批**：`unifExpect_mono`、`History.genEdge_le_real`、`History.weighted_sum_le_real`、`History.unifExpect_mgf_le`、`History.chernoff_tail`、`History.unifExpect_lost_le`、`History.half_schedules_good`、`History.lost_tail_prob_paper` | 有限均匀分布；事件取 `Finset`；随机性仅用于存在性 | 已机检；算法确定性不变（B4 边界保持） |
| §3.4–§3.5 的多事件形式（B4：并集界、Bonferroni、独立性、Claim 3.12 概率版） | `ProbUnion.lean`：`unifProb_union_le`、`unifProb_biUnion_le`、**`unifProb_all_good_ge`**、**`unifProb_indep`**、`unifProb_prod_two_good`、`claim312_four_fifths`、`unifProb_agreeTuples`、`unifProb_agreeTuples_le`、`bad_prob_le_via_union`、**`bad_prob_le_union`** | 有限均匀分布；乘积空间 `×ˢ`；随机性仅用于存在性 | 已机检；与 `Sampling.bad_prob_le` 的计数链互为印证（B4 边界保持） |
| §3.4–§3.5 Claim 3.12 的定量收尾（第 267 批） | `ProbThird.lean`：`one_sub_pow_le_exp_neg`、`bad_prob_le_exp`、**`bad_prob_le_third`**、`bad_prob_le_third_of_sample` | `k ≥ t·log(3|A|²)` ⟹ `P[Bad] ≤ 1/3`（成功 ≥ 2/3） | 已机检；`|A| = n^{O(t)}` 的计数与 B4 边界不变 |
| §3.4–§3.5 Claim 3.12 的好样本存在性（第 268 批） | `ProbSample.lean`：`bad_prob_le_third_of_ceil`、`good_prob_ge_two_thirds`、`good_prob_ge_two_thirds_of_sample`、**`exists_good_sample`** | 样本量 `⌈t·log(3|A|²)⌉`；好样本概率 ≥ 2/3；存在好样本 | 已机检；候选族计数与 B4 边界不变 |
| §3.4–§3.5 候选族规模与论文样本量（第 269 批） | `ProbCard.lean`：`card_le_pow_card`、`log_card_le`、`log_three_mul_sq_le`、`real_log_three_le_two`、`bad_prob_le_third_of_card_bound`、**`bad_prob_le_third_of_two_log`**、`exists_good_sample_of_two_log` | `|A| ≤ \|β\|^\|α\|`；`k = 2t(log\|A\|+1)` 足够 | 已机检；Lemma 3.10 计数（义务 3）仍未写 |
| Claim 3.12 的论文样本量对应（第 271 批） | `ProbPaperK.lean`：`paperK`、`log_three_mul_sq_le_two_log`、`sample_le_paperK`、`bad_prob_le_third_of_paperK`、`good_prob_ge_two_thirds_of_paperK`、`exists_good_sample_of_paperK`、**`claim312_correspondence`** | 同一 `k = 2t(⌈log\|A\|⌉+1)` 同时给出好样本与 `\|S\| ≤ k` 的分离集 | 已机检；Lemma 3.10（义务 3）不变 |
| 好元组 ⟹ 分离集（第 272 批） | `SampleSep.lean`：`sample_separates`、`image_separates`、**`claim312_via_probability`**、`claim312_good_tuple_separates` | 概率路线与 `claim312` 计数路线在同一 `paperK` 上互为印证 | 已机检；义务 3 不变 |
| Lemma 3.10 的对数界进入概率层（第 273 批） | `ProbHistory.lean`：`paperKOfLog`、`exists_good_sample_of_paperKOfLog`、`claim312_of_paperKOfLog`、`paperK_le_paperKOfLog`、`log_card_image_le_historyLogBound`、**`claim312_histories_prob`** | 概率侧样本量改吃 `log\|A\| ≤ L`（`L = t²(2√(2mn)+4√(m(n−1)))`），`\|S\| ≤ 2t(2L+4)` | 已机检；`Legal` 仍是计数域 |
| 3.10 第三因子逐轮进入概率层（第 274 批） | `ProbRound.lean`：`roundLogBound`、`log_card_geomFamily_le`、`exists_good_sample_of_round`、**`claim312_round`**、`roundK_le_real` | 逐轮 `k = 2t(⌈2L_r+2⌉+1)`（`L_r = 4√(2n·m_r)`），`k ≤ 2t(8√(2n·m_r)+4)`，即论文 `O(t√(mn))` | 已机检；`m_r > 0` 为样本空间非空条件 |
| §3.5 语义步：分离集 + 真值一致 ⟹ 该轮误估 ≤ `mᵢ/t`（第 275 批） | `EstRound.lean`：`sum_roundEdges_card`、`truth_mem_geomFamily`、`wrongCount_le_of_separating`、**`exists_separating_query`** | 一致历史 + 每轮森林 + 森林无边是辐条；`|S| ≤ paperKOfLog t (roundLogBound n m_r)` | 已机检；「算法选到一致估计」属过程侧（B1/B2） |
| 全局估计拼装与误估集分轮分解（第 276 批） | `EstWrong.lean`：`estOf`、`estOf_subtype`、`misSet`、`misCount`、**`misSet_card_eq_misCount`** | 无附加前提（纯组合） | 已机检；`card_bij'` 双向 + 成员依赖 |
| 误估总数逐轮求和 + 查询族存在性（第 277 批） | `EstPerRound.lean`：`misCount_le_of_sep`、**`exists_query_family`** | 逐轮分离集；空轮取 `∅` | 已机检；总误估 ≤ `Σ_r m_r/t` |
| `err2 ≤ m/t`（总边数版，第 278 批） | `EstTotal.lean`：`sum_roundCards_eq`、`misCount_le_total`、`misSet_card_le_total`、**`exists_query_family_total`** | `Σ_r m_r = |E|` | 已机检；`Nat.cast_div_le` + `sum_div` |
| 逐轮查询预算乘积形（第 279 批） | `EstKRound.lean`：**`roundK_le_sqrt_mul`** | `√(2n·m_r) = √2·√n·√m_r` | 已机检 |
| 查询预算求和 `O(t²√(mn))`（第 280 批） | `EstKSum.lean`：**`sum_roundK_le`** | Cauchy–Schwarz；`Σ_r m_r = |E|` | 已机检；`16√2·t²·√n·√m + 8t³` |
| **§3.5 语义侧闭合（第 281 批）** | `EstPlan.lean`：**`section35_plan`**、`section35_est` | 查询族总量 `≤ 16√2·t²·√n·√m + 8t³`；逐轮 `≤ k_r`；一致估计总误估 ≤ `|E|/t` | 已机检；过程侧（B1/B2）不变 |
| §3.5 + §3.6 组装 `10t²√(mn) + 4m/t`（第 282 批） | `EstErr2.lean`：**`error_count_le_of_plan`** | `Legal`、`H ∈ Hs`、`hpos`；`exists_schedule_lost_paper` 的 `ρ` | 已机检；两个错误源均由前批提供 |
| 非空性见证（第 283 批） | `EstWitness.lean`：`misCount_truth`、`misSet_truth`、`section35_witness`、**`error_count_le_of_plan_truth`** | 真值估计（全知） | 已机检；前提可满足、误估 = 0 |
| 查询集搬到边层（第 284 批） | `EstEdges.lean`：`queryEdges`、`queryEdges_card_le`、`queryEdges_subset`、`mem_queryEdges`、**`section35_edges`** | `queryEdges ⊆ rEdges` | 已机检；边层版主定理 |
| `hproj` 的结构化（第 285 批） | `EstHproj.lean`：**`augCross_hproj_of_unsupp`**、`card_U_le_number_bound_of_unsupp_small`、`augCross_hproj_of_steps`、`card_U_le_number_bound_of_steps_small` | 终森林未被支持 + 辐条条件 + 更早返回 ⊆ 该轮原森林 | 已机检；`hproj` 不再裸用 |
| `hlost` 的负载条件（第 286 批） | `AugHlostFiber.lean`：`lostOn_eq_sum_fiber`、**`lostOn_le_rounds_mul_fiber`**、`augCrossHist_hlost_of_fiber`、`card_U_le_number_bound_of_maxSteps_fiber_one` | 每轮纤维 ≤ ℓ 且 `ℓ log 2 ≤ (2√2+4)√(mn)` | 已机检；`hlost` 由调度负载推出 |
| 两条前提合成（第 287 批） | `EstPremises.lean`：**`card_U_le_number_bound_of_unsupp_fiber`**、`_steps_fiber`、`_unsupp_fiber_one` | 结构事实 + 返回包含 + 负载 + `0<t` | 已机检；只剩结构前提 |
| 理想下半区（第 288 批） | `SelSplit.lean`：`lowerHalf`、`card_lowerHalf`、**`lowerHalf_lt`**、`card_sdiff_lowerHalf`、`reps_below_lowerHalf` | `[BFP+72]` 中位分割（理想化，未机检选择过程） | 已机检；`Selection.hlow` 成为定理 |
| 逐层递归（第 289 批） | `SelRecur.lean`：`lvl`、`card_lvl`、`halving_lvl`、`lvl_eq_empty`、`lvl_comparisons`、`lvl_tests`、`search_inputs_le`、**`comparisons_le_four`** | 层序列由 `lowerHalf` 构造 | 已机检；容许奇数 `m` |
| 一步正确性（第 290 批） | `SelStep.lean`：`repsOf`、`rank`、`selAnswer`、**`answer_subset_lowerHalf`**、`answer_card_le`、`answer_eq_repsOf_of_card_le` | 下半区已有 `k` 个代表 | 已机检；答案 ⊆ 下半区、≤ k 个 |
| 递归不变量（第 291 批） | `SelInv.lean`：`IsRep.exists_of_mem`、`mem_repsOf_lowerHalf`、**`selAnswer_lowerHalf_eq_of_subset`**、`quota1_searches_tests`、`quota1_searches_comparisons` | 全部代表已在下半区（`[BFP+72]`） | 已机检；配额 `k` 的递归无损 |
| Lemma 3.3 代价装配（第 292 批） | `SelCost.lean`：**`sel_comparisons_total`**、`sel_tests_total`、`sel_tests_budget`、`lemma33_counted` | 每层成功测试 ≤ k；搜索输入不交且 ⊆ U | 已机检；`4c|U|` 与 `(2/log 2)k(log(|U|+1)+1)` |
| 中位分割过程（第 293 批） | `SelBranch.lean`：`lowerHalf_eq_filter_lt`、`exists_pivot`、`mem_repsOf_residual`、`card_residual_le`、`rank_eq_pass_add`、**`selAnswer_eq_of_pass`**、`selAnswer_of_lt`、`split_dichotomy`、`split_process` | 枢轴为名次 ⌊m/2⌋ 元素（理想化） | 已机检；「每层仍有 k 组通过」成为**导出二分支**，两分支子问题都减半；B1 调用树、B2 中位数查找仍在外 |
| 批处理预算（第 294 批） | `BatchSum.lean`：`sum_log_add_one_le`、`lemma33_batch_budget`、`lemma33_batch_sqrt`、**`batch_tests_le`** | 握手 `Σd=2|B|`；`n ≤ 2|B|` | 已机检；`≤ (6/log 2)·r²·√(2n|B|)`，绝对常数 `6√2/log 2` |
| 批内比较总数（第 295 批） | `BatchComp.lean`：`degIn`、`sum_degIn`、**`batch_comparisons_le`** | 每顶点 `comp ≤ 4c·deg` | 已机检；整批 `≤ 8c|B|` |
| 逐顶点 Lemma 3.3（第 296 批） | `VertexCost.lean`：`batchAt`、`card_batchAt_le`、**`vertex_tests_budget`**、**`vertex_comparisons_budget`** | `U = batchAt v` | 已机检；`(2/log 2)k(log(deg+1)+1)` 与 `4c·deg` |
| top-k 语义（第 297 批） | `SelRank.lean`：**`rank_orderEmbOfFin`**、`rank_inj`、**`answer_card_eq_min`**、**`answer_lt_notin`** | — | 已机检；`|答案| = min k |reps|`，答案是前 k 个最轻代表 |
| 配额 1（第 298 批） | `SelPick.lean`：`exists_rank_zero`、`mem_answer_one_iff`、**`selAnswer_one_eq`**、`lightest_rep_le` | — | 已机检；配额 1 = 最轻代表 |
| 分支规模递降（第 299 批） | `SelResidual.lean`：**`card_repsOf_eq_pass_add`**、`card_lowerHalf_lt`、`half_pos_of_guard`、**`branchB_card_lt`** | 守卫 `|reps L| < k < |reps U|` | 已机检；两分支严格缩小 |
| 单批总账（第 300 批） | `BatchAll.lean`：**`batch_counted`** | 逐顶点账目 + `n ≤ 2|B|` | 已机检；`8c|B|` 与 `(6/log 2)k√(2n|B|)` |
| 抽象选择的总函数（第 301 批） | `SelRec.lean`：**`selRec`**、`repsOf_empty`、**`selRec_eq_selAnswer`**、`selRec_card` | 两分支规模递降（第 299 批） | 已机检；燃料 `≥ |U|` 时语义正确 |
| 分支答案结构（第 302 批） | `SelParts.lean`：**`answer_inter_lowerHalf_of_lt`**、**`answer_card_of_lt`**、`answer_mem_iff_of_pass` | 分支守卫 | 已机检；`答案 ∩ L = reps L`、大小分解 |
| 层序结构（第 303 批） | `SelLevels.lean`：`lvl_mono`、`lvl_card_succ_le`、`lvl_eq_empty_of_pow`、`lvl_nonempty_iff` | — | 已机检；非空 ⟺ `2^n ≤ |U|` |
| 配额补偿（第 304 批） | `SelQuota.lean`：**`min_quota_split`**、**`answer_card_branchB`**、**`min_consistent`**、`min_consistent_pass` | — | 已机检；递归前后基数账一致 |
| §4 输出的可满足包（MSF ∧ 权重 ∧ `\|F\| ≤ \|P\|−1` ∧ 逐层收缩 ∧ 计数工作量） | `LinearTime.lean`：**`tower_stop_display`** | 激活只在 `d < D`；`\|lvlVerts D\| ≤ 1` | 放弱（替代空洞的 `contractDisplay`：结论不再含 `4/3`，改为 `\|P\|−1`）；非空洞见证 `LinearTime.stop_display_witness`、求值 `stop_display_witness_values`（`G4`） |
| 停机接口的非空洞见证 | `StopWitness.lean`：`phaseIn_one/two`、`phaseChain_one/two`、`conn_pair_iff`、`compCount_final`、`stop_hstop`、`stop_hact`、`stop_witness_answer`、`stop_witness_value`、**`stop_witness`** | 具体 4 顶点图 `G4`（权重 1,1,2） | 见证（`mst_main_stop` 在该实例上实例化） |
| §4 与 §3.6 的接口冲突（B1 机检） | `ContractStrategy.lean`：**`CallOut.supported_of_mem_kidE`**、**`CallOut.disjoint_crossE_kidE`**、**`CallOut.not_subset_kidE_of_crossE`**、**`CallOut.not_mem_kidE_of_phase`** | `CallOut.hUkid`；`crossE_subset_unsupp`、`crossE_subset`；相位数据 `M ⊇ F`、`M ⊆ E₀` | 否定（接口不相容；§4 的孩子跨边永不能进 `CallOut`，且相位差集边确实如此） |
| §4 的「线性时间」口径与边数账 | `LinearTime.lean`：**`tower_work_le_bd`**（`3·totalWork ≤ 4\|P\| + 3d\|E₀\|`）、**`counting_log_stop`**（`(4/3)\|P\| + 3D\|E₀\|`，`D = log₄\|P\|+1`）、`mst_main_stop_log`；论文路线 **`counting_linear_of_display`**（§3.6 显示 + 相位减半 ⟹ `W m = O(m)`）；反例 **`hshr_refuted`**／**`hshr_refuted_stop`**（`G8`：8 点 17 边，`2·9 > 17`） | 计数模型（无机器/数据结构/可执行程序）；线性版的 display 与相位减半是论文 Claim 3.6／Borůvka 的数据前提 | 重述 + **否定**（边减半在该递归下不成立；第九十四批已删除全部 `hshr` 条件定理，线性改走论文的 display 路线） |

---

## 边界（对照后仍然没有的东西）

- **B1 §3.6 与 §4 不同构**：`CallOut.hUkid` 要求「未被宣告的孩子边不被支持」，而 §4 的收缩递归中跨边集 `crossE ⊆ unsupp`（`crossE_subset_unsupp`），两者不能同时满足；因此两条线在 Lean 里**各自闭合**（§3.6 的 `display_of_strategy` 吃 `CallOut`；§4 的 `ContractStrategy` 不吃），**没有**一条端到端定理把 §4 的输出喂给 §3.6 的显示层。这在论文里是「§4 调用 §3.6」的一句话，在形式化里是一个真实的接口缺陷。第一百批把该冲突本身机检：`CallOut` 的孩子边必被 `F` 支持（`CallOut.supported_of_mem_kidE`），而 §4 的跨边不被支持且与孩子边集不交（`CallOut.disjoint_crossE_kidE`、`not_subset_kidE_of_crossE`），相位差集边确实落在跨边里（`not_mem_kidE_of_phase`）——冲突非空洞。
- **B2 无成本模型**（第九十五、九十六批补充）：所有「线性/`O(·)`」都落在**计数**（比较数、查询数、边数、顶点数）上；`LinearTime.lean` 把塔的计数口径写死（`levelWork`/`totalWork`/`counting_log_stop`），`LevelLinear.lean` 补上了论文自己的总量口径（`Σ_d(|V_d|+|E_d|)` 线性，逐层显示由 `chain_display_of_calls` 化归为逐实例孩子界），`LevelWork.lean` 再把该孩子界换成论文真正的**逐调用计数**（层级 `t_d = γ(d+1)³`，`chain_edges_display`/`level_work_poly`/`chain_work_linear_counts`），但仍无「一次基本操作 = 单位时间」的代价定义与可执行实现，所以「线性时间」本身未机检。层边减半 `hshr` 不再是假设而是**被推翻**（`hshr_refuted`：`G8` 上 `2·9 > 17`），故塔的计数版最强形式是带 log 的 `counting_log_stop`；层模型的总量线性不依赖边减半，也不依赖层统一常数 `C`，只依赖 §3.6 的逐调用数值不等式。第九十七–九十九批把这组前提进一步收紧并合并：逐调用计数只需断言到深度 `|E₀|`（`forall_chain_of_le_card`），减法取自然数形式（`((n−1:ℕ):ℝ)`，退化 `(∅,∅)` 孩子上可满足），且**显示式与总工作量线性由同一组前提推出**（`strategy_display_and_work`）；`Strategy.Strict` 也由“孩子边和减半”推出（`strict_of_shrink`）。第一百零七批补上此前点名的分支递归缺口：`BranchRec.lean` 把 `LevelWork` 的**根显示式**提升为**逐实例显示式**（`kidE_display_of_counts`，常数 `displayC γ`），经 `children_shrink` 化为 `Σ|Eᵢ| ≤ m/2`，再由 `cost_linear_of_counts` 沿策略自身孩子树强归纳，得到每个实例 `T ≤ 2c|E₀|`——无 `m` 索引最坏情形、无 `hshr`、无 `hrec` 之外的运行假设。
- **B3 4/3 链空洞**：无界激活 `hact` 与测度 `4^d·|lvlVerts d| ≤ |P|` 矛盾——在 `d = log₄|P|+1` 层实例塌缩到 ≤1 个顶点，此时所有边都是自环，而 `phaseChain 0 = ∅` 下 `leaves` 不可满足（`not_activated_of_card_le_one`）。故 `mst_main` / `mst_main_log` / `mst_main_root_conn` 及策略层显示式都是**空洞真**；诚实的最强形式是 `mst_main_stop`（已由 `stop_witness` 证非空洞）。**第 112–113 批把 B3 拆成正反两面**：(一) `TowerDepth.lean` 把停止深度 `D` 写成结论的一部分——有界测度 `4^d·|lvlVerts d| ≤ |P|`（`d ≤ D`）配 `card_le_pow_log` 推出底部塌缩 `|lvlVerts D| ≤ 1`，于是 `mst_stop_depth` 在 `D = log₄|P|+1` 给出 MSF、`|F| ≤ |P|−1` 与 `3|F| ≤ 4|P|`，激活只需在 `D` 以下（`hstop` 不再是假设）；(二) 更正一点：拼接**不需要激活**——`InstanceSafety.phaseChain_safe` 已给「两相位森林含于某实例 MSF」，配 `isMSFOf_union_cGraph_child` 就有无激活的层步。`TowerUncond.lean` 据此证明 `tower_sound_nohact`（除 `hPE` 外无假设），并从层连通性推出停止深度（`lvlVerts_succ_lt`：`≥2` 顶点层的第一相位激活由 `hact_of_connOn_E₀` 从 `compCountOn ∅ = |V_d| ≥ 2` 推出），最终 `mst_main_connected` 在**连通实例**上无条件给出 MSF、`|F| ≤ |P|−1` 与 `3|F| ≤ 4|P|`。激活只在**测度**账里仍必要：`activated_iff_two_le_compCountOn` 机检「连通实例上 激活 ⇔ 分量数 ≥ 2」，所以 `tower_sound` 的双相位停机接口只在**层边界**塌缩时可满足（4 顶点路径最小；奇数星在一个层内塌缩后第二相位无出边）。
- **B4 随机化**（第一百零八–一百一十一批补充）：`Prob.lean` 现在给出有限均匀概率、期望、Markov 不等式、`E[2^{X_H}] ≤ (1+2/t)^m`、尾界 `P[X_H ≥ s] ≤ e^{2m/t}/2^s`、Claim 3.12 的 `P[Bad] ≤ |A|²(1−1/t)^k` 与成功概率 `≥ 1−e^{−2}`，并由正概率重推分离样本的存在性；第一百零九批把固定底数换成任意矩母函数族（`genEdge_le_real`／`weighted_sum_le_real`／`unifExpect_mgf_le`／`chernoff_tail`／`unifExpect_lost_le`／`half_schedules_good`／`lost_tail_prob_paper`，后者即“坏调度至多占 `1/|Hs|`”）；第一百一十–一百一十一批新增 `ProbUnion.lean`，补上论文同时避开多事件所需的并集界、Bonferroni（`unifProb_all_good_ge`）、乘积空间独立性（`unifProb_indep`），并沿“独立采样 + 对坏对取并”重推 Claim 3.12（`unifProb_agreeTuples`／`unifProb_agreeTuples_le`／`bad_prob_le_via_union`／`bad_prob_le_union`），与 `Sampling.bad_prob_le` 的计数链结论一致、路径不同。**第二百六十七批**（`ProbThird.lean`）把 `(1−1/t)^k` 指数化为 `e^{−k/t}`（`one_sub_pow_le_exp_neg`、`bad_prob_le_exp`），并给出样本量 `k ≥ t·log(3|A|²)` 时 `P[Bad] ≤ 1/3`、成功概率 `≥ 2/3`（`bad_prob_le_third`／`bad_prob_le_third_of_sample`）的机检版。**第二百六十八批**（`ProbSample.lean`）把样本量取成 `⌈t·log(3|A|²)⌉`（`bad_prob_le_third_of_ceil`），并给出好样本概率 `≥ 2/3`（`good_prob_ge_two_thirds`／`good_prob_ge_two_thirds_of_sample`）与**好样本存在**（`exists_good_sample`）。**第二百六十九批**（`ProbCard.lean`）在抽象层给出候选族规模 `|A| ≤ |β|^|α|` 及其对数形式 `log(3|A|²) ≤ log 3 + 2|α|log|β|`，并证明论文的样本量 `k ≥ t(2log|A|+2)`（即 `k = 2t(log|A|+1)`）直接给出 `P[Bad] ≤ 1/3` 与好样本存在（`bad_prob_le_third_of_two_log`／`exists_good_sample_of_two_log`）。边界保持：算法本身按论文保持**确定性**（随机性只用于证明存在），仍无 randomized running time，也无测度论概率空间；Claim 3.5/3.6 的 `hsup` 仍是数据假设，Lemma 3.10（义务 4）未动。
- **B5 义务 4**（`CallOut` 构造的完整数值收尾）按约定不在范围。
- **B6 好调度与批次是「联合选择」**（第一百一十五批）：`InstanceHistory.exists_good_scheduleOn` 只证明**存在**某个好调度（对固定的 `LegalOn` 历史族，平均丢失量 `≤ (2√2+4)t²√(|E₀||P|) + 2|E₀|/t`），而驱动里的 `hsupply`（每轮每点有 `F` 外批次边）与 `DriverSelect.ofSchedule` 的供给前提都**耦合于被选中的 `slot`**，即「schedule 与 batch 一起选」这一步——论文只写一句话，仓库尚未把二者作为同一个选择的输出。因此 `evidenceOn_of_good_schedule` 的前提 (a) 是「实际选中的 `ρ` 恰好满足结论」，不是由算法选择推出。另需 `hB : ∀ i j, B i j ⊆ E₀`：`DriverCall.ofSlot` 取 `B := univ`（辐条取全局关联边），只有在 `E₀ = univ` 时满足，故实例局部计数与 `ofSlot` 之间还差「批次取本实例的边」这一条（`ofSchedule` 路线可以承接）。第一百一十六批补充：`DriverWitness.callPar` 证明 `DriverCall` 的五条决策字段（含 `hsupply`）**同时可满足**，`callPar_legalOn` 又把 `history_legalOn` 落到这个真实驱动上——B6 是「选择的正确性」而非「前提互不相容」。

## 第一百一十四批：逐调用数值界由数据推出（`PerCallCount.lean`）

`LevelWork` 把 `hU`（§3.5：`|U| ≤ 10t²√(mn)+4m/t`，`m=|E₀|`）与 `hrnd`（p.24：`Σ|kidE| ≤ |U|+2t²(n−1)+t(n−1+r²n)`，`r=8t³`）当数据前提。本批把两者变成结论：

- `KidBoundCall`：一次调用的归派数据（`inp p ⊆ U(F) ∪ ⋃roundIn ∪ ⋃blkIn`，逐轮 `≤2(n−1)`，逐块 `≤(n−1)+r²n`）；`KidBoundCall.ofForests` 可用论文分解「旧森林+新森林」「旧森林+门边」推出这两个大小（`InputCount` 的两条引理）。
- `KidBoundCall.hrnd`／`hrnd_cast`／`hrnd_level`：ℕ、ℝ、层形（`t=γ(d+1)³`）三版。
- `EvidenceOn.herrU`／`herrU_level`：§3.5 的界在同一次调用上的重述。
- `sum_kidE_driverStrategy`／`U_driverStrategy`（等式搬运，避免在不等式里重写依赖指标）、`hrnd_strategy`／`herrU_strategy`：搬到合成策略 `driverStrategy`。
- `herrU_chain`／`hrnd_chain`、`display_of_driver_derived`／`work_linear_of_driver_derived`／`driver_display_and_work_derived`：沿层链盖章，结论与 `display_of_driver`／`strategy_display_and_work` 相同但不假设两项数值界。
- 非空真与边界：`level_t_of_nat`（`γ=16` 时层 `t` 是自然数）说明逐调用层形前提可满足；链版本仍带逐调用识别 `htd`，全局版本被 `htd_all_roots_impossible` 否证。因此该批闭合的是「数据 ⟹ 逐调用数值界」这一步；程序的归派数据与查询一致性本身仍属待产出项（义务 1 的可执行定义），概率部分仍是已证的采样估计（B4），RAM 模型（B2）与义务 4 不在范围。

## 第一百一十五批：实例局部的 Lemma 3.10/3.11 与 `EvidenceOn` 的真值构造（`InstanceHistory.lean` / `DriverEvidence.lean`）

`DriverCall.EvidenceOn` 的四个字段此前全是前提。本批把其中三个变成定理，并补上此前缺的实例局部计数：

- **实例局部 Lemma 3.10**（`InstanceHistory.lean`，413 行）：`degOn G E₀ v`（`E₀` 内度数）、`sum_degOn_le`（`≤ 2|E₀|`）、`sum_log_degOn_le`（`∑ log(deg+1) ≤ 2√(2|E₀||P|)`，走 `Selection.test_budget`）、`SpokeOKOn`＋`card_spokeOKOn_le`（辐条数 `≤ ∏_{v∈P}(degOn v+1)`；`P` 外的辐条只能是 `e₀`，靠 `hends` 排除）、`card_subsetsOn_le_choose`（E₀-幂集曲棍球棒）、`card_historiesOn_le`／`log_card_historiesOn_le`（`m=|E₀|`、`n=|P|`）。配合 `History.lemma311_on` 得到 **`exists_schedule_lostOn_paper`**——正是 `EvidenceOn.hlost` 的表达式。
- **非空性**：`canonicalHistory`（常值 `e₀`、空森林）+ `legalOn_canonical`，确保 `univ.filter (LegalOn …)` 非空，故 `exists_good_scheduleOn` 不是空洞的「∃ 空集上的调度」。
- **真值证据**（`DriverEvidence.lean`，141 行）：`history_legalOn` 把驱动的 `history` 认成 `LegalOn`（辐条：`selAt_nonempty_of_adm`＋`spokeTable_mem`＋`sel_sub`；森林：`forestUpTo_sub`＋`roundData_F_sub`＋`card_le_card_sub_one_of_isForest_of_ends`）；`truthCand` 是「历史自己的偏好」这一候选；`evidenceOn_of_good_schedule` 组装出 `EvidenceOn`，其中 `hc`（`truth_of_historyOn`）、`agree`（`agree_truthOn`）、`hlost`（好调度假设）分别是定理；`card_U_le_number_bound_of_truth` 给出实例级 `|U| ≤ 10t²√(|E₀||P|) + 4|E₀|/t`。
- **剩余前提**：`evidenceOn_of_good_schedule` 只需要 (a) 调用自己的 `sched` 恰好满足平均界（B6：与 `hsupply` 耦合的联合选择未形式化）与 (b) Lemma 3.7 的逐边 `edge_ok`；另有 `hB : B ⊆ E₀`。`exists_good_schedule` 只把 (a) 降成「∃ 某个好 `ρ`」，并未消除选择问题。

## 第一百一十六批：`DriverCall` 接口的非空性见证（`DriverWitness.lean`）

第一百一十五批的 `LegalOn` 只有 `canonicalHistory` 一个住客；`DriverWitness` 给出一个同时满足 `DriverCall` 全部字段的真实调用：

- 图 `Gpar`：`V = Fin 2`、`E = Fin 5`，五条平行边 `0 → 1`（权重 0..4）；`incident_all` 机检「每条边关联每个顶点」。
- `preF_par_card_le`：`t=1` 的单槽扫描森林是两顶点上的森林，`card_le_card_sub_one_of_isForest_of_ends` 给 `≤ 1` 条。
- **`callPar`**：`P = E₀ = univ`、`Pp = ∅`、`B := univ`、`quota = 1`；`hsupply` 由「`univ ⊄ preF`（`1 < 5`）」给出 —— 每个顶点都有一条 `F` 外批次边。
- `callPar_nonempty`：`Nonempty (DriverCall Gpar univ univ 1)`；`callPar_legalOn`：`history_legalOn` 在该调用上实例化，`LegalOn univ univ 0 callPar.history`。

口径：这是**模型层面**的非空性（接口字段可同时满足、且能喂给 §3.4 的实例局部引理），不声称算法在该图上产生此调用；`edge_ok` 与「自己的 schedule 好」仍是 B6 下的两条前提。

## 第一百一十七批：停机接口的 `4/3`（`StopFourThirds.lean`）

`mst_main_stop` 只给 `|F| ≤ |P| − 1`，而 `mst_main_root_conn` 直接写 `3|F| ≤ 4|P|`；两者之间那条显然的蕴含一直没写。本批补上：

- `answer_three_fourths`：望远镜自己的答案 `answer G P E₀ D ∅` 满足 `3|F| ≤ 4|P|`（`tower_msf_of_stop_card` + `0 < |P|`，`omega`）。
- `mst_main_stop_three_fourths`：与 `mst_main_root_conn` 同形的 `∃ F, IsMSFOf G E₀ F ∧ 3|F| ≤ 4|P|`，前提与 `mst_main_stop` 完全相同。
- `stop_witness_three_fourths`：在 `StopWitness` 的四顶点见证上实例化，故 `4/3` 形式与停机形式同住客、非空洞。

无界激活版仍空洞（B3 不变）；本批只是把「§4 的 `4/3` 预算」在可满足路线上写成逐字命题。

## 第一百一十八批：小实例上「好调度」前提自动成立（`SmallInstance.lean`）

B6 的前提 (a) 在递归基上不需要平均：

- `History.lostOn_le_card`：丢失数是 `E₀` 的子集过滤，故 `≤ |E₀|`。
- `lostOn_log_le_of_bound`：若 `|E₀|·log 2 ≤ B`，则**任意** `ρ` 都有 `lostOn·log 2 ≤ B`（`mul_le_mul_of_nonneg_right` + `Real.log_nonneg`）。
- `callPar2`（`t = 2` 的见证）、`preF_par_card_le_t`（扫描森林 ≤ 1 条，任意 `t`）、`callPar2_hbig`（`5·log2 ≤ 4(2√2+4)√10+5`）、`callPar2_good`（见证自己的调度无条件好）。
- `callPar2_evidence`：`EvidenceOn`，其中 `hc`／`agree`／`hlost` 全部从数据推出；`callPar2_card_U`：同一前提下 `|U| ≤ 40√10+10`。

于是 §3.5 的整条链在一个真实驱动调用上跑通，唯一剩的前提是 Lemma 3.7 的逐边 `edge_ok`；B6 的「联合选择」只在大实例上才是真约束。

## 第一百一十九批：Lemma 3.7 的 `bad` 形式（`Lemma37Bad.lean`）

- `errOf_truth_iff`：`e ∈ E₀` 时，`errOf (estOfOn E₀ R.sched (truthCand R)) e (R.sched e) ↔ badFor e (R.sched e)`（`estOfOn_of_mem` + `truthCand` 的定义）。
- `evidenceOn_of_good_schedule_badFor`：`EvidenceOn` 的 `edge_ok` 换成 `∀ e ∈ E₀, ¬supported → badFor`。
- `card_U_le_number_bound_of_badFor`：逐调用界 `|U| ≤ 10t²√(|E₀||P|) + 4|E₀|/t` 同前提。

于是驱动侧剩余的**过程**前提只剩一句：**不支持的实例边在自己的轮次是坏轮**（Lemma 3.7 逐字），其从层链/扫描记录推出的过程侧工作仍未写。

## 第一百二十批：平行边见证的每条边都被支持（`WitnessSupported.lean`）

第一百一十九批之后，逐边前提在 `DriverWitness` 见证上被证明为空：

- `scan_zero_eq`：`scanOfSlot (t:=2) slotPar2 univ univ 0 = univ.sort (·≤·)`（`slotPar2` 恒为 0，第 0 轮过滤保留全部）。
- `sort_univ_ne_nil`（`Finset.length_sort`：排序长度 = `card = 5`）、`weight_le_of_fin_le`（`Fin` 序 `≤` 即权 `ℝ` 序）、`eq_of_conn_empty`（空集上的 `Conn` 只可能是 `refl`）。
- **`head_kept`**：排序后取首元素 `a`；`pairwise_sort` 给 `a` 比尾表每个元素都轻；`step_accept`（`¬ Conn ∅ 0 1`）把首轮累加器变成 `insert a ∅`，`K_mono` 把 `a` 送进 `K`，`preF_mono` 升到 `2^2`。故返回森林里有一条比所有边都轻的边。
- **`all_supported`**：对任何 `e`，`a ∈ F.filter (· ≤ w e)`，`Conn.step` 给出 `0→1` 连通，即 `supported`（五条边都是同一个 `0→1`）。
- 推论：`callPar2_unsupp_empty`（`unsupp = ∅`）、`callPar2_U_eq_empty`（`U = ∅`）、`badFor_vacuous`（逐边前提空真）、**`callPar2_evidence_uncond`**（`EvidenceOn` **无任何前提**的居留者）、`callPar2_card_U_uncond`。

诚实读法：该见证上数值界**没有内容**（`U` 为空，`|U| ≤ 40√10+10` 由 `0 ≤ …` 平凡成立）。这一批证成的是 `EvidenceOn` 接口（`hc`／`edge_ok`／`hlost` 同时成立）**可居留**——比接口字段可满足（批次 116）更强——而不是一般实例的 Lemma 3.7；一般实例的 `badFor` 过程侧推导仍是未写项（B6 不变）。

## 第一百二十一批：`badFor` 过程侧的 `t=1` 自证与层级链合成（`ProcDriver.lean`）

- **`History.badFor_one`**：`t=1` 时 `badProject` 的「块内更晚轮次全 `find`」与 `badFind` 的「更晚块全 `find`」都量化在空集上，故**每个**轮次对**每条**边都是坏轮；`DriverCall.badFor_of_unsupp_one` 随即给出任意图/实例的单轮调用上 Lemma 3.7 逐边前提的无条件形式（注意：这是定义性坍塌，不含算法内容）。
- **`evidenceOn_of_good_schedule_one`**：`t=1` 的 `EvidenceOn` 只剩好调度（B6）、`hB`、`0<|P|`；数值界仍要 `2 ≤ t`。
- **`history_spoke_incident`**：驱动历史的辐条必关联，由 `hsupply` 经 `historyOfTable_spoke_incident` 推出——`ProcChain.hspoke` 在驱动调用上不是假设。
- **一般 `t`**：`badFor_of_procChains`／`evidenceOn_of_procChains`／`card_U_le_number_bound_of_procChains` 由每条边一条层级链推出 `hbad` 并接上 §3.5 整条链；`hcons`＝`history_consistent`、`hspoke`＝`history_spoke_incident` 已由接口给出，剩余过程义务精确为 `hproj`／`hfroz`／`hret`／`hsub`／`hmsf`／`hlift`／`hσS`。
- 见证：`callPar_one_hbig`（`5·log2 ≤ (2√2+4)√10+10`）、`callPar_one_good`、**`callPar_evidence_uncond`**（`t=1` 见证的无前提 `EvidenceOn`；`lost = 5` 使损失界非平凡，而 `U=∅` 使最终 `|U|` 界平凡）。

## 第一百二十二批：驱动形态的层级链（`ChainDriver.lean`）

第一百二十一批的合成仍以「每条边一条 `ProcChain`」为开销，且 `hfroz` 是链的字段。本批把它压到驱动接口能直接供给的形态：

- **`ProcChain.unSupp_errOf_on`／`DriverCall.badFor_of_procChainsOn`**：链只建在 `E₀` 上（`∀ e ∈ E₀, ProcChain`），与 `hbad` 的量词一致，省掉 `E₀` 外的空链。
- **`DriverCall.history_spoke_frozen`**：块内批次冻结 `∀ b i j, B b i = B b j` 时，`spokeOf` 只依赖 `B b i`／`adm`／`quota`，故同一块各轮辐条逐点相同；于是 `ProcChain.hfroz` 由接口推出，不再是过程假设。
- **`ProcChain.ofDriver`**：把 `hcons`（`history_consistent`）、`hfroz`（上一行）、`hspoke`（`history_spoke_incident`）内联，链的其余字段即算法数据。
- **`DriverCall.badFor_of_driverChains`**：只剩 `hproj`／`hret`／`hsub`／`hmsf`／`hlift`／`hσS`、根识别 `h0e`／`h0F`／`hslot0` 与子层支持 `hchild`。

结构性发现（记账）：`DriverCall.cls` 只记录扫描轮次，不含 project/find 决策；模型里也没有「子调用返回并入森林」的状态。故 `hproj` 与 `hret` **不能**从驱动接口推出，它们是真算法义务，需要把递归与决策写进模型。

## 第一百二十三批：链接口的形状与驱动形态的整链（`ChainShape.lean`）

**新边界 B7（接口与论文证明结构不同构）**：

- **`ProcChain.childF_nonempty`**：`hloop : ∀ f, src f ≠ dst f` 下，任何层的孩子森林 `(lev (j+1)).F` 非空。证明：`hmsf` 给孩子森林「张成 `S j`」；`hσS` 把该层辐条 `σ (src (lev j).e)` 放进 `S j`；张成要求 `∅` 连通辐条两端；`conn_empty_eq` 只允许 `refl`，与无自环矛盾。
- **`not_chain_of_empty_child`／`not_chain_of_eventually_empty`**：孩子森林为空（或从某层起全空）就**没有** `ProcChain`。
- 结论：`ProcChain` 要求每一层都投影并带 MSF 调用与提升路径，故它表示**无休止自持**的链；论文的链在深度 `d` 处停下（`Rounds.lemma37_error` 的 `hfind : ∀ j ≥ d, Lev.supp` 与只对 `j < d` 的投影步）。链路线的定理仍是可靠真命题，但其前提是**充分证书**，不是论文过程的忠实刻画；忠实刻画要把逐调用递归与子调用返回写进模型（与 B1 的模型不相容问题同源）。

**新边界 B8（模型的森林是分段 Kruskal，动作规则与它无联系）**：`RoundScan.preF` 是 `preF (k+1) = K G (sc k) (preF k)`，`ofScan` 取 `Fr r = preF (r+1)`——调用森林是按调度**分段做 Kruskal**（分段而非全局排序，故可不最优，这正是 `lostOn` 的来源）；而历史动作 `pref` 由 `actOf`／`prefFind`（门户判据）另行定义，二者在模型中无联系。所以「`e` 自己那轮的动作是 `project`」（`hproj`）是**真正的算法内容**，不能从森林数据推出；第一百二十九批的互斥性（`LightVacuous.supported_of_light_and_child`）进一步说明轻辐条也替代不了它。过程侧目前的完整前提 = `hproj` + `hmsf`／`hlift`（子调用返回）+ 接口事实，`hσS`（126 批）、`hret`／`hsub`（127 批）已推出。**第一百三十批把这个边界升级为定理**：`NoReturn.callNoRet_unsupported_not_bad` 在 2 顶点见证上给出「一致历史＋未支持＋`hproj` 成立、但 `¬badFor`」，因为纯历史模型从不把子返回并入森林；因此 `StepData` 的 `hret`／`hsub`／`hmsf`／`hlift` 是过程侧不可省的返回数据。

**整链（过程侧的单一入口）**：

- `DriverCall.evidenceOn_of_driverChains`、`DriverCall.card_U_le_number_bound_of_driverChains`：以 `hBfroz` + 算法义务 `hproj`／`hret`／`hsub`／`hmsf`／`hlift`／`hσS` + 根识别 `h0e`／`h0F`／`hslot0` + `hchild` + 好调度 + `hB` + `0<|P|`（数值界另需 `2 ≤ t`）推出 `EvidenceOn` 与 §3.5 的逐调用界。

## 第一百二十四批：单层步骤接口，`hchild` 冗余（`OneStep.lean`）

- **`StepData`**：`ProcChain` 在单层的全部数据——slot `(b, r)`、层森林 `F`、孩子森林 `F₁`、子实例 `S`、提升路径 `es`，以及 `hcons`／`hproj`／`hfroz`／`hret`／`hsub`／`hmsf`／`hspoke`／`hlift`／`hσS`。没有 `ℕ` 索引的对象，B7 的形状问题在驱动路线上消失。
- **`StepData.step_error`**：层森林不支持 `e` ⟹ `error` 在 `(b,r)`。**不需要**「孩子支持」：`lemma37_project_error` 只要 `conn`，而 `claim_3_6` 用 `hmsf`／`hspoke`／`hlift`／`hσS` 无条件给出它——论文的「若子递归支持」正是 `hlift`。
- **`StepData.badFor`**：真值估计下估计分支是 `a ≠ a`，故直接得 `H.badFor e (b, r)`。
- **`ProcChain.stepData`**：链在每层给出 `StepData`（新接口更弱）。
- **`DriverCall.badFor_of_stepsOn`**：每条实例边一层数据 ⟹ 逐边句子；**`badFor_of_procChains_noChild`**：链路线去掉第一百二十二批的 `hchild`（它在 `level_error`／`errorOr_unsupp`／`unSupp_errOf` 里都未被使用）。
- **`evidenceOn_of_steps`／`card_U_le_number_bound_of_steps`**：`EvidenceOn` 与 `|U| ≤ 10t²√(|E₀||P|)+4|E₀|/t`，前提 = 逐边 `StepData` + `2 ≤ t` + `hB` + `0<|P|` + 好调度。

## 第一百二十五批：投影判据（`ProjectRule.lean`）

- **`not_prefFind_of_unsupp`**：若 `σ (src e)`、`σ (dst e)` 都关联、门户相异、且 `w(σu), w(σv) ≤ w(e)`，则不支持 `e` 满足 `¬ prefFind`。逐款排除：前两款被关联性否掉，第三款被门户相异否掉，第四款 `Conn (F≤p(e))` 连同 `p(e) ≤ w(e)`（`pmax = max`）经 `belowLe_mono` + `Conn.mono` 推出 `supported`，矛盾。
- **`supported_mono`**：`F ⊆ F'` 时 `supported F e → supported F' e`。
- **`DriverCall.pref_project_of_unsupp`**：记录 `= actOf`（`history_consistent`）+ 本轮森林 ⊆ 调用森林（`forestUpTo_sub`）+ 上一条 ⟹ 不支持边在 `e` 自己的 slot 取 `project`。这是「`hproj` 不是自由数据」的机检版本。
- **`StepData.ofDriver`**：`hcons`、`hfroz`（块内批次冻结）、`hspoke` 自动填充。
- **`badFor_of_stepObligations`／`evidenceOn_of_stepObligations`／`card_U_le_number_bound_of_stepObligations`**：逐边义务 = 一层数据（`hproj`、`hret`、`hsub`、`S`、`es`、`hmsf`、`hlift`、`hσS`）。

## 第一百二十六批：辐条属于本轮批次，几何化每边义务（`SpokeInst.lean`）

- **`DriverCall.history_spoke_mem_B`**：`R.history.spoke b i v ∈ R.B b i`。表历史的辐条是 `spokeOf`（`spokeTable_mem` ⟹ 属 `selAt`），`BatchSpec.sel_sub` 给 `selAt ⊆ Bv`，`mem_Bv` 给 `Bv ⊆ B`。
- **`DriverCall.history_spoke_mem_of_batch`**：`R.B b i ⊆ S` ⟹ `∀ x, R.history.spoke b i x ∈ S`，即 `hσS` 由「本轮批次是子实例的边」推出（递归输入口径）。
- **`DriverCall.badFor_of_geomObligations`**：`hcons`／`hfroz`／`hspoke` 由接口、`hproj` 由投影判据（第 125 批）、`hσS` 由批次包含，逐边义务只剩 `hret`／`hsub`／`S`／`es`／`hmsf`／`hlift` 与几何三条（门户相异、两辐条不重于 `e`）及 `B b i ⊆ S`。
- **`evidenceOn_of_geomObligations`／`card_U_le_number_bound_of_geomObligations`**：`EvidenceOn` 与 `|U| ≤ 10t²√(|E₀||P|)+4|E₀|/t` 接在上述几何化义务上。

## 第一百二十七批：森林随轮次单调，时序义务消去（`ForestMono.lean`）

- **`CallOut.forestUpTo_mono`**：`roundIdx t r₁ ≤ roundIdx t r₂ ⇒ forestUpTo D r₁ ⊆ forestUpTo D r₂`（前缀并集随轮号放大）。
- **`DriverCall.history_forest_mono`**：`i ≤ j ⇒ R.history.forest b i ⊆ R.history.forest b j`（`roundIdx_le_of_le`）；**`history_forest_sub_F`**：任何前缀森林 ⊆ `R.roundData.F`（`forestUpTo_sub`）。
- **`nextForest R e`**：`e` 的轮次之后下一轮的前缀森林（`e` 在块末轮时取 `R.roundData.F`）；**`hret_nextForest`**（单调性给出 `hret`）、**`nextForest_sub`**（`hsub`）。
- **`badFor_of_geomObligations_next`／`evidenceOn_of_geomObligations_next`／`card_U_le_number_bound_of_geomObligations_next`**：`hret`／`hsub` 不再作为前提；剩 `hmsf`／`hlift`（关于 `nextForest`）、`S`／`es`、`B b i ⊆ S` 与几何三条。
- 口径：驱动模型无子调用返回状态（B1），`nextForest` 是模型内唯一可见的候选；本批消去的是时序义务，不是 MSF 正确性。

## 第一百二十八批：辐条轻量条件的选择集来源（`SpokeLe.lean`）

- **`DriverCall.history_spoke_weight_le_of_mem`**：`e ∈ selAt G (B b i) adm quota v` ⟹ `w(spoke b i v) ≤ w(e)`（`spokeOf_le` 加权序 `OrderedByWeight`）。
- **`badFor_of_selObligations`／`evidenceOn_of_selObligations`／`card_U_le_number_bound_of_selObligations`**：把「辐条不重于 `e`」换成两端的选择集成员条件。
- 口径：`selAt` 是「按另一端分组取最轻、截断 `quota` 个」的最轻集，强于论文的「批内最轻边」；`e ∈ B → 辐条 ≤ e` 需要轮内扫描次序，模型未记录，故停在成员条件。
- **注意**：本批的端到端封装随后被第一百二十九批证明为**空真**（见下），并在第 243 批从语料中**废除**。

## 第一百二十九批：轻辐条与子实例支持互斥，更正第 126／128 批（`LightVacuous.lean`）

- **`DriverCall.supported_of_light_and_child`**：轻辐条（`e` 在两端 `selAt` 中，故 `pE ≤ w(e)`）＋子实例 MSF（`hmsf`）＋提升路径（`hlift`）⟹ `claim_3_6` 的连通在 `max{w(e), pE} = w(e)` 处，经 `nextForest_sub` 搬回调用森林 ⟹ `supported G R.roundData.F e`。
- **`unsupp_false_of_light_and_child`**：轻辐条＋子实例支持＋**不支持**三者不能同真。
- **`pE_gt_of_unsupp`**：在不支持分支里，子实例连通在 `max{w(e),pE}` 处，故只能是 `pE > w(e)`（论文的无效投影分支）。
- **更正**：第 126 批 `badFor_of_geomObligations`、第 127 批 `badFor_of_geomObligations_next`、第 128 批 `badFor_of_selObligations` 都把 `hproj` 由轻辐条推出；在不支持分支里这些前提互斥，结论**空真**，**没有消去 `hproj`**。非空路线是第 125 批的 `badFor_of_stepObligations`（`hproj` 作前提）与第 124 批的 `StepData`。论文里不支持边若子递归支持投影就会在本层被支持，故真正的不支持只出现在无效投影分支，那里 `hlift` 本身失败。

## 第一百三十批：反例——纯历史模型推不出 `badFor`（`NoReturn.lean`）

- **`NoReturn.callNoRet_unsupported_not_bad`**：见证实例 `Gpar`（2 顶点 5 平行边）上取重边先扫的调度 `slotNoRet`（4→0，3→1，0→3，1、2→2），扫描森林 `F = {4}`；批次取 `{0}` ⟹ 两端辐条都是 0（权重 0）、门户相异、`pE = 0`，`prefFind` 处处假 ⟹ 每个轮次动作都是 `project`（**`callNoRet_pref_project`**）；`sched 1 = (1,0)`（**`callNoRet_sched_one`**），下一轮 `(1,1)` 仍 `project`（**`not_bad_of_project_next`**）⟹ `¬badProject`，且 `act(1,0) ≠ find` ⟹ `¬badFind`。而边 1 未被支持（**`callNoRet_not_supported`**：`belowLe F 1 = ∅`，∅ 不连通 0 与 1）。
- 支撑链：**`not_mem_K_of_conn`**（累加器已连通、`e ∉ 累加器` 的并行边必被拒）、**`four_mem_K_of_ne_nil`**／**`four_mem_preF_one`**／**`mem_preF_imp`**／**`preF_sub4`**（`preF` 恒 ⊆ {4}，故 `callNoRet_F_sub`／`callNoRet_forest_sub`）、**`belowLe_empty`**；`callNoRet` 是可构造的 `DriverCall`（`hsupply` 用边 0）。
- **结论**：一致历史 + 未支持 + `hproj`（自己轮为 project）**不给出** `badFor`——纯历史模型的森林没有子调用返回的并入（B1），投影过的边永远在后继轮次里仍是 project。这把 B8 从「无联系」升级为机检定理，并说明 `StepData` 的 `hret`／`hsub`／`hmsf`／`hlift` 是过程侧不可省的返回数据。

## 第一百三十一批：补上子返回即修复（`ReturnFix.lean`）

- **`ReturnFix.prefFind_of_conn`**：`Conn G (belowLe G F (pE G σ e)) (src e) (dst e) ⇒ prefFind G σ F e`（§3.1 的第四析取）。
- **`augHistory`／`augHistory_consistent`**：保留 `NoReturn.callNoRet` 的辐条与全部森林，仅把子返回的边 0 并入轮 `(1,1)` 的森林；一致性按 `augPref := actOf` 的构造自动成立。
- **`belowLe_aug`**：`F ⊆ {4} ⇒ belowLe Gpar (insert 0 F) 0 = {0}`（权重 4 被阈值截掉）；**`conn_zero`**：边 0 连通 0 与 1。
- **`aug_prefFind`／`aug_act_find`**：`pE = 0` 处 `prefFind` 真，轮 `(1,1)` 动作为 `find`；**`aug_act_project`**：轮 `(1,0)` 仍是 `project`；**`aug_badFor`／`aug_verdict`**：同一条未支持边 `1` 在 `(1,0)` 成为坏轮。
- 口径：这是**最小修复演示**——只证「这条返回使该边 `badFor`」，未证一般实例中返回必然存在（`hmsf`／`hlift` 的一般版仍缺）；与第 130 批反例配对，说明子返回是过程侧缺的那条数据且补上足够。

## 第一百三十二批：空真审计（`VacAudit.lean`）

此前作为前提、后来被判为空真的条件族，逐族给出机检 verdict：

- **§4 无界激活族**：`TowerInputs`（`towerInputs_false`）、`mst_main`／`mst_main_weight`（同 `TowerInputs`）、`mst_main_log`（`mst_main_log_hypotheses_false`）、`mst_main_root_conn`（`mst_main_root_conn_hypotheses_false`）——前提与测度矛盾。本批补 `contractDisplay_hypotheses_false`／`contractDisplay_log_hypotheses_false`：这两条显示式的前提同样不可满足。
- **126／127／128 三族封装**：`supported_of_geomObligations`（把 129 批的 `hsel` 换成封装用的 `hwu`／`hwv`）证明「前提 ⇒ 每条实例边被支持」，故 `¬supported` 分支不可达：`geomObligations_all_supported`／`geomObligations_unsupp_false`、`geomObligations_next_all_supported`／`_unsupp_false`、`selObligations_all_supported`／`selObligations_unsupp_false`。这些封装的 `badFor` 结论空真，且 `U = ∅` 时计数界平凡。**第 243 批**：三条封装的 `badFor`／`evidenceOn`／数值界共 9 条已删除，判决定理保留。
- **`hshr`（每层边减半）**：不是空真而是**被否证**——`LinearTime.hshr_refuted`／`hshr_refuted_stop` 在 8 顶点 17 边实例上给出 `2·9 ≤ 17` 的反例。
- **见证实例上的 `edge_ok`**：`WitnessSupported.badFor_vacuous`——该实例所有边被支持，逐边前提空真，`EvidenceOn` 无前提居留。
- **已推出、不再是前提**：`hchild`（124）、`hσS`（126）、`hret`／`hsub`（127）、`hU`／`hrnd`（114）。
- **未决（不记为空真）**：`StepData` 的子返回字段 `hmsf`／`hlift` 在一般分支（`pE > w(e)`）上的可满足性；第 131 批只证「返回连接足够产生 `badFor`」，完整 `StepData` 实例仍缺。**（第 133 批已机检可满足，见下节。）**

## 第一百三十三批：`StepData` 的 `hmsf`／`hlift` 在一般分支可满足（`GeneralBranch.lean`）

- **分支二分（一般定理）**：`StepData.conn`（Claim 3.6）在阈值 `max{w(e), pE}` 上连接 `e` 两端，`hsub` 搬回调用森林 ⟹ `pE ≤ w(e)` 时 **`StepData.supported_of_pE_le`**：`e` 被支持；故不支持边的任何 `StepData` 都有 `w(e) < pE`（**`StepData.pE_gt_of_unsupp`**）——一般分支是唯一非空可能。
- **完整见证**：图 `GW`（顶点 `Fin 4`；`e=0`：0–1 权 1，`l=1`：2–3 权 1，`x=2`、`y=3` 权 5），辐条 `σ=(x,y,l,l)`，`pE=5>1`（`pEW`／`general_branch`）。
- **历史与动作**：`HW` 在 `(0,0)` 的轮首森林只含 `{l}`（`FW 0 0 = {l}`），端口 `2≠3` 且阈值 `pE=5` 下 0、1 仍不连通（`not_conn_singleton`），故 `pref(0,0,0) = project`（`HW_pref_00`）；下一轮森林为 `{1,2,3}`，阈值 5 下 0–2–3–1 连通，动作变 `find`（`HW_find_01`），故 `(0,0)` 是 `project` 型坏轮（`HW_badProject`／`HW_badFor`）。
- **子实例字段**：`S=F₁={1,2,3}`；`isMSFOf_W` 由分量恒等式证：任何生成森林 `T' ⊆ S` 有 `compCount GW T' = 1`，故 `|T'| = 3 = |S|`、`T' = S`，最小性退化成立；`stepW_hlift`：`es=[l]` 在阈值 `w(e)=1` 上经端口 `3→2` 提升（`portal_3`／`portal_2`／`joins`）。
- **`stepW : StepData`**：九字段（`hcons`/`hproj`/`hfroz`/`hret`/`hsub`/`hmsf`/`hspoke`/`hlift`/`hσS`）全部落实；`stepW_not_supported`（经 `belowLe_F1` 阈值森林只剩 `{l}`）给出 `e=0` 不支持，于是 **`stepW_badFor`**：一般分支的 `badFor` 经 `badProject` **非空真**。`stepW_hmsf`／`stepW_hlift` 是字段的可读重述。
- **辅助**：`conn_iff_mem`——每条边两端对顶点集隶属一致 ⟹ 可达保持隶属（比 `InstancePhase.mem_conn_iff` 弱，用于全部非连通性断言）。
- **边界（记账）**：子实例取成子森林本身（`S = F₁`）是退化形态；`S` 严格大于 `F₁` 且批次可实现的版本、以及 `DriverCall` 层实例（B1／B7 接口）仍未构造（**均已由第一百三十四批 `DriverGeneral.lean` 构造，接口错位本身仍在**）；一般实例中子返回的**必然存在**（一般 `hmsf`／`hlift` 的构造）仍属未决。审计 1181 条（新增 15）；95 文件、30257 行。

## 第一百三十四批：`S ⊋ F₁` 的批次可实现 `DriverCall` 见证（`DriverGeneral.lean`）

- **驱动数据**：`callGG : DriverCall GG univ univ 4`——扫描 `scanGG = scanOfSlot 4 slotGG univ univ`（槽位 `(1,2,2,0,3,4,5)`）给出前缀森林 `∅,{3},{0,3},{0,1,3}` 后恒定（`preF_sixteen`），批次恒为 `{4,5,6}`、配额 2 把每顶点选择集钉死到辐条 `σGG=(5,6,4,4)`（`callGG_spoke_eq`）。
- **动作**：轮 2 的轮首森林 `{0,3}`、门户 `2≠3`、`pE=200`、阈值森林 `{0,3}` 不连通 0–1 ⟹ `project`（`callGG_pref_two`／`callGG_badProject`）；轮 ≥3 森林 `{0,1,3}` 上 0–1 连通 ⟹ `find`（`callGG_pref_find`）。
- **不支持**：`roundData.F = preF scanGG 16 = {0,1,3}`、阈值 `w(2)=50` 下只剩 `{0}`（边 1 太重），`conn_iff_mem` 给不连通（`callGG_not_supported`）。
- **子实例**：`S = roundData.F ∪ B(0,2) = {0,1,3,4,5,6}`（`S_eq_F_union_B`），严格大于 `F₁={0,1,3}`（`F1_ssubset_S`）；`isMSFOf_F1`（生成性 + 最小性 `wsum_ge_T' : 201 ≤ wsum T'`）。
- **结论**：九字段 `StepData`（`stepGG`）⟹ `callGG_badFor`：`badFor` 在 `DriverCall` 层、`S ⊋ F₁`、批次可实现三者同时成立时非空真地成立；`callGG_sched_two` 定位坏轮到 `(0,2)`。
- **边界（记账）**：`hret` 是模型侧后续调用森林而非孩子返回（B1）；`S` 的批次部分 `{4,5,6}` 在此见证中未被子实例用到；一般实例中子返回的必然存在（③）仍待做。审计 1206 条（新增 25）；96 文件、31373 行。

## 第一百三十五批：子返回的一般存在性，项目 ③（`GeneralReturn.lean`）

- **`hmsf` 无条件存在**：`exists_isMSFOf (S) : ∃ T, IsMSFOf G S T`——生成森林存在（`exists_spanningForestOf`）+ 有限族上 `wsum` 最小（`Set.exists_min_image`）。`isSpanningForestOf_univ`／`isMSFOf_univ`：`IsMSFOf G univ T ↔ IsMSF T`；`msfOf_exists_univ` 与 `msf_exists` 吻合。
- **`hlift` ⟺ 阈值连通**：`LiftsLe.of_path`（显式走道逐边提升）、`LiftsLe.exists_of_conn`（`Conn G (S.filter (·≤θ)) u v` ⟹ 存在 `es`，`LiftsLe (portal u) es (portal v)`）；反向 `LiftsLe.conn` 经 `LiftsLe.walk` 得 `Conn G (S.filter (·≤θ)) q r`。二者合起来是 Claim 3.6 的精确一般形式。
- **代数**：`LiftsLe.append`、`LiftsLe.mono`（`S ⊆ S'`、`θ ≤ θ'`）。
- **障碍**：`LiftsLe.eq_nil_of_empty`——`S = ∅` 时只有空提升；「子返回」的实质内容就是连通性。
- **非空性**：`return_exists_G`（134 批见证图，阈值 200，边 0 一步）、`msf_exists_G`（`G[{0,1,3,4,5,6}]` 的 MSF 存在）、`no_lift_from_empty`（端口 2 ≠ 端口 0，∅ 上无提升）。
- **边界（记账）**：③ 归结为「连通性由谁保证」——论文 §3.2–§3.3 的递归结构；模型仍未重建子实例（B1／B7），`hret` 仍为模型侧后续森林。审计 1219 条（新增 13）；97 文件、31565 行。

## 第一百三十六批：子实例就是门户图，B7 的图级闭合（`PortalGraph.lean`）

- **门户图**：`portalGraph G σ`——边 `e` 的两端替换为 `portal (G.src e)`、`portal (G.dst e)`，权重不变（论文 §3.1「收缩投影边后的子实例」）；`src_portalGraph`／`dst_portalGraph` 是 `rfl` 字段引理，`joins_portal_of_joins` 把父图 `joins` 搬过去。
- **精确刻画**：`LiftsLe.conn_portal`（提升 ⟹ 门户图阈值连通）与 `LiftsLe.of_portalPath`／`exists_of_portalConn`（阈值连通 ＋ 辐条条件 ⟹ 提升），合起来 `liftsLe_exists_iff_portalConn : (∃ es, LiftsLe G σ S θ u es v) ↔ Conn (portalGraph G σ) (S.filter (·≤θ)) u v`。
- **子实例 MSF**：`childMSF_exists σ S : ∃ T, IsMSFOf (portalGraph G σ) S T`（第 135 批 `exists_isMSFOf` 作用于门户图）。
- **非空性**：`demo_portalConn`（门户 2↔3，边 0 一步）、`demo_iff_G`、`childMSF_exists_G`。
- **边界（记账）**：`StepData.hmsf` 仍是父方口径 `IsMSFOf G S T`，与门户图口径不同；换口径是后续工作。审计 1231 条（新增 12）；98 文件、31762 行。

## 第一百三十七批：B6 联合好调度（`JointChoice.lean`）

- **构造而非假设**：`supplyFor ρ`（每顶点有不入最终森林的实例边，论文 `D` 集）；`driverOfGood`（`slot := schedToSlot ρ`、`B ≡ E₀`、`quota = 1`、`Pp = ∅`）。`sched_driverOfGood`：构造调用的 `sched = ρ`；`slot_driverOfGood`：`slot = schedToSlot ρ`——任何调度都能成为调用的自带调度。
- **数值 ⟹ 好调度**：`goodSchedule_of_bound` 把 `|E₀|log2 ≤ (2√2+4)t²√(|E₀||P|)+2|E₀|/t` 变成 `hgood`（`lostOn_log_le_of_bound`）。
- **§3.5 接入**：`evidenceOn_of_supply`、`card_U_le_number_bound_of_supply`、`card_U_le_number_bound_of_driverOfGood`。B6 之后只剩供给与 Lemma 3.7 逐边结论。
- **见证无前提**：`GG` 的不支持集为单点 `{2}`（`not_supported_two` + `supported_zero/one/three/four/five/six`），边 2 在自带轮次坏（`callGG_badFor`），故 `hedgeGG` 免费、`evidenceGG : EvidenceOn callGG` **无前提**；`card_U_G`／`card_U_G'`（`|U| ≤ 160√28 + 7`）；`supplyFor_G`、`hnum_G`（`7log2 ≤ 99.5`）、`sched_driverGG`／`slot_driverGG`。
- **边界（记账）**：`hedgeGG` 免费依赖见证不支持集为单点；一般实例的 Lemma 3.7 仍是论文过程结论（B1／B7 不变）。本批消除 B6，不消除 Lemma 3.7。审计 1257 条（新增 26）；99 文件、32128 行。

## 第一百三十八批：门户图 MSF 口径的迁移与反例（`PortalMSF.lean`）

第 136 批把子实例重建为门户图 `portalGraph G σ`（两端替换为门户、权重保留），第 137 批消除 B6 之后，收尾记录里的下一个候选是「把 `StepData.hmsf`（父方口径 `IsMSFOf G S T`）换到门户图口径」。本批把「需要附加条件」这一判断机检化，分三层：

1. **一致即迁移（无条件构件）**：`AgreeOn G G' A`（每条 `A` 内边的端点与权重一致）⟹ `conn_congr`、`IsForest.of_agree`／`isForest_congr`、`wsum_congr`、`IsSpanningForestOf.of_agree`／`isSpanningForestOf_congr`、`IsMSFOf.of_agree`／`isMSFOf_congr`；`agreeOn_portal_of_fixed`（`S` 内边两端门户是自身）与 **`msfOf_portal_iff_of_fixed`**：不动点条件下两种口径等价。
2. **门户方 MSF ⇏ 父方 MSF**：`PortalMSFDemo.portal_msf_not_parent`。3 顶点 4 边见证 `GT`（`e0=01(1)`、`e1=12(2)`、`e2=01(3)`、`e3=02(4)`；`σ=(e3,e1,e1)`、门户 `(2,2,1)`）：`{1}` 是门户图 MSF（`p_msf_1`；`p_mem_one_or_three` 的着色 `{2}` 说明门户连通 `2–1` 必含 `e1` 或 `e3`，下界 2），但父图上 `{1}` 连不上 `e0` 两端（`not_conn01_of_single_subset` 的着色 `{1,2}`）。
3. **父方 MSF ⇏ 门户方 MSF**：`PortalMSFDemo.parent_msf_not_portal`。`{0,1}` 是父图 MSF（`msf_GT_01`：生成性 `span_GT_01`；下界 `wsum_ge_three` 分四情形，含 `e0` 时 `wsum{0,1} ≤ wsum T'`，否则含 `e2`（权 3）或 `e3`（权 4），三者皆无则 `T' ⊆ {1}` 与 `e0` 的生成性矛盾），但门户图上 `e0` 是 `2–2` 自环，森林不能含自环（`p_not_forest_01` 经 `IsForest.nloop`），故非 MSF。

最后 `not_fixed_endpoints` 机检该见证上不动点条件确实不成立。**记账**：`StepData.hmsf` 换门户图口径需要「`S` 上端点为不动点」一类一致性假设；一般情形 Lemma 3.7 的过程证明、B1／B7 递归接口不受本批影响，结论仍为「可信，未确认」。

## 第一百三十九批：不动点条件在无自环图上不可满足（`PortalFixed.lean`）

第 138 批的迁移定理（`msfOf_portal_iff_of_fixed`）需要「`S` 内边的两端门户是自身」。本批证明该条件在**无自环图**上只能是 `S = ∅`：

- `portal_self_of_eq`：`portal G σ v = v` ⟹ `σ v` 是 `v` 上的自环（门户 = `other v (σ v)`：`src(σv) = v` 时取 `dst(σv)`、否则取 `src(σv)`，两个分支都逼出自环）；
- `portal_ne_self`：无自环 ⟹ `portal G σ v ≠ v`；
- `fixed_condition_imp_empty` / `not_fixed_of_loopfree`：无自环 ⟹ 不动点条件推出 `S = ∅`，非空 `S` 上条件必假；
- `StepData.not_fixed`：对 `OneStep.StepData` 直接作用（`hσS` 保证 `S` 非空），故门户图口径的 `StepData` 迁移在论文设定里不可用；
- 第 138 批见证的 `not_fixed_endpoints` 由一般阻碍重证（`PortalFixedDemo.not_fixed_endpoints'`），说明不是见证偶然。
- **边界并非全空**：允许自环时条件可满足——`LoopG`（单顶点单自环）上 `loop_hfix` 成立，且 `loop_demo_iff` 在非空 `S = univ` 上真正实例化第 138 批的等价定理。

记账：正确做法仍是保留父方口径的 `StepData.hmsf`，或另找一致条件；Lemma 3.7 与 B1 的开放状态不变。结论仍为「可信，未确认」。

## 第一百四十批：§4 显示的停机形式（`ContractDisplayStop.lean`）

第 132 批已机检 `ContractStrategy.contractDisplay` 的无界激活前提不自洽（`contractDisplay_hypotheses_false`），故该显示式空洞。本批按第 112 批修复终止性的同一思路（只在停机深度**之上**激活）给出一条前提**可满足**的 §4 显示：

- **有界测度**：`four_mul_lvlVerts_succ_le_bd`（`j < D` 时 `4|V_{j+1}| ≤ |V_j|`；证明只用到 `hact j` 本身）、`lvlVerts_card_le_one_of_le_pow_bd`（`|P| ≤ 4^D` ⟹ `|V_D| ≤ 1`，经 `LinearTime.four_pow_mul_lvlVerts_le_bd`）。
- **有界 4/3 输出界**：`three_mul_sum_lvlForest_le_bd`（`LinearTime.three_mul_sum_lvlVerts_le_bd` 加 `lvlForest_card_le_lvlVerts`）、`answer_card_le_third_bd`（`tower_card`）。
- **`contractDisplay_stop`**：`hact : ∀ d < D` 与 `hstop : |V_D| ≤ 1` 下，MSF（`tower_msf_of_stop`）＋权重望远镜（`tower_wsum`）＋`3|answer| ≤ 4|P|`＋**仅在激活层**的四分之一收缩，四件齐全；`contractDisplay_stop_of_pow` 把 `hstop` 换成 `|P| ≤ 4^D`（由有界测度推出）；`contractDisplay_stop_wsum_lvl` 把权重读到层图上；`contractDisplay_stop_work` 是计数模型的成本界 `3·totalWork ≤ 4|P| + 3D|E₀|`（`LinearTime.tower_work_le_bd`）。
- **前提可满足（非空真）**：`DisplayStopDemo` 在单顶点自环图 `LoopG`、`D = 0` 上把整条显示跑通——`loop_hact` 因 `d < 0` 为空、`loop_hstop` 因层 0 即实例而成立，`loop_display` 四合一，`loop_msf`／`loop_bound` 单独取出。与无界版的空真恰成对照。

记账：§4 显示现在有一个前提可满足的版本，但「每层激活可产出」的一般实例前提（各层 `leaves` 由算法数据给出）仍属驱动数据，B1 的 §3.6↔§4 接口与 Lemma 3.7 的过程证明不变。结论仍为「可信，未确认」。

## 第一百四十一批：停机深度以下的激活由连通性推出（`ActivationBd.lean`）

第 140 批的停机显示仍把逐层激活 `hact` 当假设；本批把它换成结构前提——实例连通性，并按 `D` 截断：

- `tower_hact_bd_of_lvl_connOn`：逐层连通 + 逐层非退化计数（`d < D`）⟹ 有界激活（`hact_of_connOn_E₀` 的逐层版）；
- `lvl_connOn_bd_of_root_conn`：根实例连通 ⟹ 每层连通（收缩保连通，`lvl_conn_succ` 的归纳）；
- `tower_hact_bd_of_root_conn`：两者合成，前提只剩 `hPE`／`hconn`／`hc`；
- **`contractDisplay_stop_conn`**：`hPE`、`hP`、`hconn`、`hc`、`hstop` ⟹ 四件套（MSF／权重望远镜／`3|answer| ≤ 4|P|`／逐层四分之一）；`contractDisplay_stop_conn_of_pow` 把 `hstop` 换成 `|P| ≤ 4^D`；`tower_msf_of_stop_conn` 单取 MSF 结论。
- 具体实例：`ActivationBdDemo` 在 `StopWitness.G4`（4 顶点 3 边，`D = 1`）上把第 92 批手工 `stop_hact` 换成推导——`G4_conn_root`、`G4_hc`（`compCountOn_empty` + `G4_compCountOn_pair`）＋ `stop_hstop`，得 `G4_display_conn`（四合一）、`G4_display_conn_msf`（`{0,1,2}` 是 MSF）、`G4_display_conn_bound`（`9 ≤ 16`）、`G4_work`（`3·totalWork ≤ 25`）。

记账：§4 显示的激活前提现在可由「实例连通 + 每相开始时分量 ≥ 2」推出，后者仍需由相位选择过程产出（「相位不把实例连成整体」）；Lemma 3.7 一般情形与 B2 不变。结论仍为「可信，未确认」。

## 第一百四十二批：非退化前提只取自第一相（`MinDepth.lean`）

第 141 批的 `hc` 对两相都要求分量 ≥ 2。本批把它压到**第一相**，并补上分量单调性：

- `compCountOn_le_of_subset`：`F ⊆ F'` ⟹ `compCountOn F' ≤ compCountOn F`（分量映射 + `card_le_card_of_injOn`；单射性用 `compOn_congr` 与 `Conn.mono`）。
- `hc_of_phase1`：`hnext : ∀ d < D, 2 ≤ compCountOn (level d) (phaseChain 1)` ⟹ 两相的 `hc`（`i = 1` 即 `hnext`；`i = 0` 用 `∅ ⊆ phaseChain 1` + 单调性，空森林分量数 = 顶点数）。
- `two_le_lvlVerts_card_of_phase1`：同前提推出激活层顶点数 ≥ 2。
- `contractDisplay_stop_phase1`／`_of_pow`／`tower_msf_of_stop_phase1`：前提 = `hPE`、`hP`、实例连通、`hnext`、`hstop`，结论仍是四件套。
- 实例：`MinDepthDemo` 在 `G4` 上给出 `G4_hnext`、`G4_two_le_card`、`G4_display_phase1`、`G4_display_phase1_msf`。

记账：`hnext`（第一相不把该层连成整体）仍需由相位选择过程产出——它是「相位是 Borůvka」与「实例未退化」的合取，不能由纯计数推出；Lemma 3.7 一般情形与 B2 不变。结论仍为「可信，未确认」。

## 第一百四十三批：停机条件换成无余边层（`NoEdgeStop.lean`）

第 140–142 批的停机显示用 `hstop : |V_D| ≤ 1`，本批给出互补的另一种可机停机条件 `hnoE : lvlE G P E₀ D = ∅`（深度 `D` 的层已无边）：

- `isMSFOf_empty_edges`（**无条件**）：无边实例 `(∅, ∅)` 是 MSF——`S = ∅` 时跨层条件无成员可查，任何 `T' ⊆ ∅` 为空、权重 0（`Finset.subset_empty` 把 `⊆` 翻成 `=`）。
- `tower_msf_of_stop_noE`：`tower_sound_bd` 的底层 MSF 改由 `isMSFOf_empty_edges` 提供，前提里不再有 `hstop`。
- `contractDisplay_stop_noE`：四件套（MSF／权重望远镜／`3|F| ≤ 4|P|`／逐层四分之一）照旧——后三件从未使用停机假设，差别只落在第一件；`contractDisplay_stop_noE_conn` 再把激活换成第 141 批的连通性推导 + 第一相非退化。
- 实例 `NoEdgeStopDemo`：`G4_lvlE_one_nil` 算出 `lvlE univ univ 1 = ∅`（两相森林 `{0,1,2}` 连通全部顶点，任何交叉边都被 `conn_final` 否认；`lvlForest 0 = phaseChain 2` 需先经 `phaseChain_two` 再判空），`G4_display_noE` 以 `hnoE` 而非 `hstop` 给出同一四件套，`G4_display_noE_msf` 读出 `IsMSFOf G4 univ {0,1,2}`。

记账：`hstop` 与 `hnoE` 只是 §4 过程侧的两条互补接口形态；本批证明后者与前者的显示层证明义务一致、且在其上非空洞，并未从算法过程推出任何一个（与 `hnext` 同列剩余义务）。Lemma 3.7 一般情形与 B2 不变。结论仍为「可信，未确认」。

## 第一百四十四批：停机条件取析取（`StopOr.lean`）

`hstop`（`|V_D| ≤ 1`）与 `hnoE`（`lvlE D = ∅`）互不蕴含：单代表点层仍可带自环，而两个孤立顶点的无边实例 `hstop` 假。本批把停机接口写成真正的析取：

- `lvlVerts_zero`／`lvlE_zero`：零层投影即实例（rfl）。
- `tower_msf_of_stop_or`：`hor : |V_D| ≤ 1 ∨ lvlE D = ∅` 按两支分别调用前两批的 `tower_msf_of_stop`／`tower_msf_of_stop_noE`。
- `contractDisplay_stop_or`：同一四件套（望远镜／`4/3`／四分之一未用停机假设）。
- `contractDisplay_stop_or_conn`：激活仍由 `hconn` + 第一相 `hnext` 推出，前提只余 `hPE`／`hP`／`hconn`／`hnext`／`hor`。
- 只属单支的机检见证：`StopOrDemo.Flat2`（`Fin 2` 顶点、`Fin 0` 边、`D = 0`）有 `flat_hnoE` 且 `flat_not_hstop`（`decide`），`flat_display` 只经 `Or.inr` 成立，`flat_msf`／`flat_bound` 读出 `IsMSFOf Flat2 univ ∅` 与 `0 ≤ 8`；`G4_display_or` 只经 `Or.inl stop_hstop` 在 `G4` 深度 1 上给出四件套。

记账：析取只是接口合并，**两支都未**从塔过程推出（`hor` 与 `hnext` 同列剩余义务）；Lemma 3.7 一般情形与 B2 不变。结论仍为「可信，未确认」。

## 第一百四十五批：顶层停机接口取析取、任意底、去掉停机前提（`StopMain.lean`）

- `msf_card_le_sub_one`：任何 `IsMSFOf G E₀ F`（`0 < |P|`）有 `F.card ≤ |P| − 1`（`tower_msf_of_stop_card` 的一般形，只用森林性 + 端点归属）。
- `mst_main_stop_or`／`mst_main_stop_or_three_fourths`：`mst_main_stop`（及 `4/3` 版）把 `hstop` 换成 `hor`。
- `mst_main_stop_noE`／`mst_main_stop_noE_three_fourths`：单走无边支。
- `mst_main_stop_or_conn`：激活由 `hconn` + 第一相 `hnext` 推出。
- `mst_main_stop_bottom`：`tower_sound_bd` 的真实接口——交入深度 `D` 层实例的任一 MSF，无停机前提。
- `mst_main_any`／`mst_main_any_three_fourths`：**去掉停机前提**——底的存在性由 `GeneralReturn.exists_isMSFOf` 产出，于是只余 `hPE`／`hP`／有界激活 `hact` 即得 `∃F, IsMSFOf G E₀ F ∧ |F| ≤ |P| − 1`（及 `3|F| ≤ 4|P|`）。
- 见证：`StopMainDemo.main_flat_sub`／`main_flat_three`／`main_flat_bottom`（无边两点图、第二支、`0 ≤ 8`）、`main_G4_three`（`Or.inl`）、`main_G4_any`（`G4` 上只凭连通性 + 第一相非退化，`3|F| ≤ 16`）。

记账：去掉的只是「停机点已知」这条接口假设；`hact`（逐层激活）恰是 §4 过程最实质的剩余义务（B1 的 §3.6↔§4 缺口），没有被本批减少——`mst_main_any` 是「激活足够 ⟹ 塔正确」，不是「塔不需要激活」。Lemma 3.7 一般情形与 B2 不变。结论仍为「可信，未确认」。

## 第一百四十六批：任意底的完整显示（`DisplayBottom.lean`）

第 145 批只在 MSF／`4/3` 两件上去掉停机；本批把整个四件套搬过去：

- `answer_card_le_third_bd_add`：`3|answer D B| ≤ 4|P| + 3|B|`（`tower_card` 展开，底只加项）。
- `contractDisplay_bottom`：任意底 MSF `hB` 下的四件套——MSF（`tower_sound_bd`）、权重望远镜带 `+ wsum B`、带 `3|B|` 的界、逐层四分之一（未用底）。
- `contractDisplay_bottom_exists`：底由 `exists_isMSFOf` 产出，显示层只余 `hPE`／`hP`／有界 `hact`——**停机前提彻底消失**。
- `contractDisplay_bottom_conn`／`_conn_exists`：激活再由 `hconn` + 第一相 `hnext` 推出。
- `mst_main_conn`／`mst_main_conn_three_fourths`：无停机前提的顶层 `∃F` 接口（`|F| ≤ |P|−1` 与 `3|F| ≤ 4|P|`）。
- 见证：`DisplayBottomDemo.G4_display_bottom`（整条四件套、底产出、停机不用）、`main_G4_noStop`（`3|F| ≤ 16`）、`main_G4_noStop_sub`（`|F| ≤ 3`）。

记账：去掉的是「停机点已知」这一条接口假设；`hact`（逐层激活）与 B1 的 §3.6↔§4 缺口仍是唯一实质过程前提，B2 不变。结论仍为「可信，未确认」。

## 第一百四十七批：跨连的第一相本身就是该层的 MSF（`PhaseOneMsf.lean`）

论文真正的底既不是外部给定、也不是抽象产出，而是「某层第一相已跨连」时的 `phaseChain 1`：

- `compOn_eq_of_spanning`／`compCountOn_eq_one_of_spanning`／`card_eq_card_sub_one_of_spanning`：跨连 `P` 的森林恰有 `|P| − 1` 条边（实例分量恒等式）。
- `phaseChain_one_msf_of_spanning`：`phaseChain G S 1` 是森林、含于某 MSF（`phaseChain_safe`）、边数同为 `|P| − 1`，故相等——**第一相跨连 ⟹ 链即 MSF**。
- `tower_msf_of_phase1_span`：塔的底取 `phaseChain (lvlGraph D) (lvlE D) 1`，MSF 结论不再需要底假设。
- `mst_main_phase1_span`：顶层 `∃F, IsMSFOf G E₀ F ∧ |F| ≤ |P| − 1`。
- 见证：`phaseIn_edge0`／`phaseChain_edge0`（`G4` 的单边第一相 `= {0}`）、`edge0_msf`（两顶点 `{0,1}` 上的非平凡实例）、`G4_hspan_one` + `G4_phase1_tower`／`G4_phase1_main`（层 1 退化跨连，整条跑通）。

记账：`hspan` 是过程结论（第 142 批 `hnext` 的对偶），与 `hact` 同列 B1 的剩余义务；Lemma 3.7 一般情形与 B2 不变。结论仍为「可信，未确认」。

## 第一百四十八批：塔自选停机深度（`PhaseStopFind.lean`）

第 147 批的跨连底仍以 `D` 为输入；本批让塔自己找停机点：

- `spans_iff_compCountOn_eq_one`：跨连 ⟺ 实例分量数 1（逆向由分量像集为单点、且每个顶点在自己的分量里）；`two_le_compCountOn_of_not_spans` 是其补形（即第 142 批 `hnext` 的形式）。
- `mst_main_phase1_find`：只需「存在跨连层」`hspanEx`；取 `D = Nat.find hspanEx`，`Nat.find_min` 给出下方各层不跨连 ⇒ `hnext` ⇒ 激活由连通性推出 ⇒ 第 147 批跨连底，得 `∃F, IsMSFOf ∧ |F| ≤ |P|−1`。
- `contractDisplay_phase1_find`：同一 `D` 下的四件套显示（望远镜以层 `D` 的第一相链收尾，界为 `4|P| + 3|B|`）。
- 见证：`G4_spanEx`／`G4_find`／`G4_display_find`。

记账：去掉的是「停机深度是输入」；`hspanEx`（相位链终将跨连）是过程结论，与 `hact` 同属 B1 缺口（现已缩成一条存在性），Lemma 3.7 与 B2 不变。结论仍为「可信，未确认」。

## 第一百四十九批：相位链终止性 ⟹ 无前提的停机塔（`Termination.lean`）

第 148 批只剩「存在跨连层」`hspanEx`；本批把它证出来：

- 二分法：不跨连层 ⟹ `hnext`（`two_le_compCountOn_of_not_spans`）⟹ 有界激活（连通性 + `hc_of_phase1`）⟹ 逐层四分之一；与 `|P| ≤ 4^D` 一起经 `lvlVerts_card_le_one_of_le_pow_bd` 逼出 `|lvlVerts D| ≤ 1`，此时平凡跨连（`spans_of_card_le_one`）。
- `spans_phaseChain_exists`：连通 + `|P| ≤ 4^D` ⟹ 某层第一相跨连。
- `mst_main_terminate`：取 `D = Nat.log 4 |P| + 1`，**仅凭 `hPE`／`hP`／`hconn`** 得 `∃F, IsMSFOf G E₀ F ∧ |F| ≤ |P|−1`；`contractDisplay_terminate` 同前提给出四件套。
- 见证：`G4_terminate`／`G4_display_terminate`。

记账：停机路线的前提全部清空，结论与第 113 批无条件 `mst_main_connected` 吻合（本批多附四分之一与停机显示）；B1 的 §3.6↔§4 接口、B2（无 RAM 模型）与 Lemma 3.7 一般情形不变。结论仍为「可信，未确认」。

## 第一百五十批：有界停机深度的完整 §4 包（`TerminateCount.lean`）

第 149 批终止但未界定深度、计数界仍带激活；本批在首个跨连层 `D* ≤ log₄|P|+1` 处补齐：

- `spans_phaseChain_exists_le`：若 `≤ D` 各层都不跨连，激活 + 四分之一把 `D` 层压到 `≤ 1` 点而平凡跨连——跨连层必在界内。
- `stopData`：`D* = Nat.find`（有界谓词）给 `D* ≤ stopDepth P`、该层 `phaseChain 1` 为底的 MSF、计数界 `3·work ≤ 4|P| + 3·D*·|E₀|`，前提仅 `hPE`／`hP`／连通性。
- `termination_package`：同一 `D*` 的六件套（有界深度、MSF、望远镜、`4|P|+3|B|` 界、四分之一、计数）。
- 见证：`G4_stopData`。

记账：§4 陈述层的过程前提清空；计数仍在既有 `totalWork` 模型（B2 不变），B1 与 Lemma 3.7 一般情形不变。结论仍为「可信，未确认」。

## 第一百五十一批：答案是生成树（`SpanningTree.lean`）

第 149–150 批只保证「MSF 且 `|F| ≤ |P|−1`」；本批把边数钉到恰好 `|P| − 1`：

- `conn_of_spanningForest`：生成森林上的连通性迁移（非自环边用 `IsSpanningForestOf` 生成性，自环用 `refl`，对 `Conn` 归纳）。
- `card_eq_card_sub_one_of_isMSFOf_conn`：连通实例上任何 `IsMSFOf` 的边数恰为 `|P| − 1`（第 147 批计数恒等式）——**MSF = 生成树**。
- `mst_terminate_tree`／`mst_terminate_three`：`∃F, IsMSFOf ∧ |F| = |P|−1`、`3|F| ≤ 4|P|`（即时不等式）；`stopData_card` 同在首个跨连层。
- 见证：`G4_tree`（3 条边）、`G4_three`（`9 ≤ 16`）。

记账：§4 内部；B1、B2、Lemma 3.7 一般情形不变。结论仍为「可信，未确认」。

## 第一百五十二批：算法的闭式封装（`Algorithm.lean`）

把第 149–151 批收成一个对象：

- `stopEx`（定理形式的单一存在命题，使 `Nat.find`／`Nat.find_spec` 看到同一证明）、`stopIndex`（首个跨连层）、`answerMST`（该层第一相链为底的塔答案）。
- 规格：`answerMST_isMSFOf`／`answerMST_card`（恰 `|P|−1` 条边）／`answerMST_three`（`3|F| ≤ 4|P|`），前提只有 `hPE`／`hP`／连通性。
- 见证：`G4_answer_msf`、`G4_answer_card`（求值 = 3）、`G4_answer_three`。

记账：§4 头条的单条封装；B1、B2、Lemma 3.7 一般情形不变。结论仍为「可信，未确认」。

## 第一百五十三批：子返回是「门户连通」也能推坏轮（PortalChild）

第 124 批的 `StepData` 走父方口径的子 MSF；第 138 批已机检父方/门户方 MSF 互不可推。本批把 `hmsf`／`hlift` 换成论文里子调用真正返回的东西——**连接**：

- `conn_of_portalConn`：门户图走道逐边换回父图「辐条–边–辐条」，条件只落在走道内各边的两端辐条（∈ `F₁`、权 ≤ `θ`）。
- `conn_of_childReturn`：`C ⊆ F₁` + `C` 在门户图上于阈值 `w(e)` 上连 `π(src e)`／`π(dst e)` + `C` 内各边与 `e` 两端辐条 ∈ `F₁` 且 ≤ `max (w e) (pE e)` ⟹ `claim_3_6` 同形结论。
- `StepDataP`：字段替换后的单层接口，`conn`／`step_error`／`badFor` 三条与 `StepData` 平行；`DriverCall.badFor_of_stepsOnP`／`evidenceOn_of_stepsP`／`card_U_le_number_bound_of_stepsP` 与第 124 批一一对应。
- 见证 `PortalChildDemo.GC`：`e = 2`（权 5）被跟踪且 `2 ∉ C`，子返回 `e3`（权 2，与 `e` 平行）一步连通 `π(1) = 0` 与 `π(2) = 3`，`F₁ = {0,1,3}` 上 1–2 连通。

口径：这是**另一种充分接口**（辐条归属非论文口径），不是一般实例 `StepData` 存在性的证明；B1/B7、B2、义务 4 不变。

## 第一百五十四批：算法对象的量化规格（AlgorithmWork）

- `stopIndex_hnext`／`stopIndex_hact`：`Nat.find` 最小性 ⟹ 停机前每层第一相不跨连 ⟹ 激活（无自由深度参数）。
- `stopIndex_work`／`stopIndex_work_stopDepth`：`3·totalWork(stopIndex) ≤ 4|P| + 3·stopIndex·|E₀|`，再置换成 `log₄|P|+1`。
- `stopIndex_count`／`stopIndex_pow_le`／`stopIndex_le_log`：`4^stopIndex·|V_stop| ≤ |P|`，`4^stopIndex ≤ |P|`，`stopIndex ≤ log₄|P|`。
- `answerMST_spec_work`：MSF＋树＋深度上界＋`4^深度 ≤ |P|`＋工作量界五条合一；`G4_work`、`G4_pow` 求值。

口径：`totalWork` 是触碰计数模型（B2 不变）；B1、一般 Lemma 3.7、义务 4 不变。

**第一百五十五批（§4 的答案作为 §3.6 的一个调用，`RootCall.lean`，209 行）**。B1 的机检障碍（第 138／141 批）在内层：`crossE_subset_unsupp` 与 `CallOut.hUkid` 对撞。本批把根这一侧闭合。`IsMSFOf.supported_of_mem`：Fact 2.5 取 `S = E₀`，每条实例边以自身为见证，故 MSF 支持整个实例（不需要 `G` 连通）；`IsMSFOf.unsupp_inter_eq_empty`：`unsupp G F ∩ E₀ = ∅`。于是 `RootCall.ofAnswer` 用 `answerMST` 填出一个 `CallOut G Empty`：`F` = 答案、`U = ∅`、`drop = E₀ \ F`、零子调用，全部字段是定理；`ofAnswer_U`／`ofAnswer_kidE_sum`／`ofAnswer_partition`（`|F| + |E₀\F| = |E₀|`）随附。`two_mul_cardE_ge_cardP`：由 `|F| = |P|−1 ⊆ E₀` 推出 `|P| ≤ 2|E₀|`（连通、`|P| ≥ 2`）。`ofAnswer_display`／`ofAnswer_display'` 把引理 1.2 用在根上：误差项恒 0，结论 `|F| ≤ ε|E₀| + (√2+γ²·40000)√(|E₀||P|)`；`G4_U`、`G4_display`（`|F| ≤ 12 + (√2+640000)√12`，`γ = ε = 4`）是在 `G4` 上的求值见证。**诚实口径**：这是「§3.6 记录与 §4 输出的根相容」，不是 B1 闭合——显示式只计 `F`／`U`／子输入，把受支持边全丢进 `drop` 且不留子调用的调用自动满足它；显示式的实质内容（沿未支持边递归）恰好对应 §4 放跨边的子层，接口分歧仍在那里。B2、一般 Lemma 3.7、义务 4 不变。

**第一百五十六批（`G4` 的停机深度恰为 1，`DepthOne.lean`，102 行）**。`stopIndex` 的 `Nat.find` 实例跨文件不是 definitional 相等，故先在 `Algorithm.lean` 内补 `stopIndex_le_of_spans`（由 `Nat.find_min'`）与 `stopIndex_eq_iff`（由 `Nat.find_eq_iff`，含深度预算），全部在 `G4` 上求值：第 0 层不跨连（`G4_hnext` 的两分量 + `spans_iff_compCountOn_eq_one` 反面，`G4_not_span_zero`），第 1 层跨连（`G4_hspan_one`），故 `G4_stopIndex : stopIndex G4 univ univ … = 1`（`G4_stopIndex_ne_zero`）。配套 `G4_lvlVerts_one_card`（收缩实例恰 1 顶点）、`G4_answer_univ`（答案 = 全边集）、`G4_answer_at_one`（`answerMST` 即第 1 层塔）。**诚实口径**：见证求值而非一般下界；第一相即跨连的图上 `stopIndex` 可为 0。B1／B2／Lemma 3.7 一般情形不变。

**第一百五十七批（Theorem 1.1 的规格层陈述，`Theorem11.lean`，148 行）**。取整张图为实例（`P = E₀ = univ`），前提只剩 `[Nonempty V]` 与连通性：`mst_theorem_1_1` 七合一——`IsMSFOf G univ F`、`|F| = Fintype.card V − 1`、`3|F| ≤ 4|V|`、`∀ K, IsMSF G K → wsum F = wsum K`、`stopIndex ≤ log₄|V|+1`、`4^stopIndex ≤ |V|`、`3·totalWork ≤ 4|V|+3(log₄|V|+1)|E|`。桥：`isSpanningForest_univ_iff`、`univ_hPE`／`univ_hP`、`IsMSFOf.isMSF_of_univ`、`answerMST_wsum_eq`（`IsMSF.msfof_univ` 双向夹逼）、`exists_kruskal_msf`。见证：`G4_answer_isMSF`、`G4_wsum_eq_kruskal`。**诚实口径**：`totalWork` 为触碰计数模型（B2），`answerMST` 是 `Classical.choice`／`Nat.find` 构造的规格而非可执行程序；B1 与一般 Lemma 3.7 不变。

**第一百五十八批（步数据由子连通性构造，`StepsConn.lean`，187 行）**。`StepData` 的 `es`／`hlift` 换成门户连通：`StepData.ofPortalConn`（由 `hsp`＋`hconn` 经 `LiftsLe.exists_of_portalConn` 选取 `es`，其余字段照旧）与反向 `StepData.portalConn`（`hlift.conn_portal`）使两种前提语言互推；驱动层 `stepOfPortalConn` 复用接口事实，随之 `badFor_of_portalObligations`／`evidenceOn_of_portalObligations`／`card_U_le_number_bound_of_portalObligations` 三条照搬第 125 批。**诚实口径**：`hmsf` 仍是父方义务（第 138 批不可互推），`hsp` 是选择几何前提；B1/B2 与一般 Lemma 3.7 不变。

**第一百五十九批（子几何压缩为单一阈值条件，`StepsConnW.lean`，146 行）**。`hsp` 的集合归属两半由 `hσS` 自动给出，只余阈值 `hσw : ∀ x, w(spoke x) ≤ w e`；`StepData.ofPortalConnW` 由此派生 `hsp` 并复用第 158 批构造，驱动层与三条包装同形照搬。**诚实口径**：仅改写几何前提（`4·|S|` 合取 → 一条顶点条件），父方 `hmsf` 与子连通不变；B1/B2 与一般 Lemma 3.7 不变。

**第一百六十批（Theorem 1.1 在 `G4` 上求值，`Theorem11G4.lean`，81 行）**。七合一包装在三条边见证上逐条投影：`G4_msf`、`G4_card_eq`／`G4_card_three`（=3）、`G4_three`（9 ≤ 16）、`G4_stopIndex_le`／`G4_stopIndex_le_two`（≤2）、`G4_pow_le`（`4^stopIndex ≤ 4`）、`G4_work_bound`（≤ 34）。**诚实口径**：见证求值而非一般收紧；`totalWork` 仍是触碰计数（B2），B1 与一般 Lemma 3.7 不变。

**第一百六十一批（任意两个 MSF 等权，`MsfUnique.lean`，73 行）**。补上 §2 未记录的经典事实：`IsMSF.wsum_eq`／`IsMSFOf.wsum_eq`（最小性夹逼）、`IsMSFOf.wsum_eq_msf`（相对＝绝对）、`msf_wsum_unique`（MST 权重良定义）、`IsMSF.le_wsum`；见证 `G4_two_msfs_eq`、`G4_answer_wsum_unique`（`answerMST` 与任意两个 MSF 同权）。**诚实口径**：§2 内部事实，无新前提；B1/B2/一般 Lemma 3.7 不变。

**第一百六十二批（Theorem 1.1 的 §2 绝对形式，`Theorem11Abs.lean`，79 行）**。headline 从相对 `IsMSFOf G univ` 落到 §2 的绝对 `IsMSF`：`answerMST_isMSF`（`isMSF_of_univ`）、`answerMST_isSpanningForest`、`answerMST_le_wsum`（达到最小）、`answerMST_eq_kruskal`（与 Kruskal 同权）、`answerMST_card_abs`；见证 `G4_answer_isMSF_abs`、`G4_answer_le_every`。**诚实口径**：术语桥，无新数学；B2/B1/一般 Lemma 3.7 不变。

**第一百六十三批（§3.2 门户选择接到真实批量对象，`PortalProv.lean`，62 行）**。`Portals.portal_bound` 是纯计数定理（任意集合族），`Batch.lean` 已机检 §3.2 的批量对象（`BatchSpec`、`Sv`、`card_Sv`：`|Sv| = |sel v|`），但两处此前互不相接。本批实例化：`sv_card_ge`（满配额顶点 `r² ≤ |Sv|`）、`sv_portal_bound`（在满配额族上得覆盖每个 `Sv` 的门户集，`r·|P| ≤ 2|V|`）、`exists_cnd_of_portals`（与 `exists_cnd` 组装，每个满配额顶点有一条选中边到门户，即 `SpokeSpec` 候选辐条的存在性）；唯一新数值前提为论文的 `k = r²`。**诚实口径**：`portal_bound` 的存在性覆盖比论文逐族选择更强；`SpokeSpec` 其余两条（取轻得新辐条、`incident`）仍在 `Batch.lean` 接口；B1/B2 与一般 Lemma 3.7 不变。

**第一百六十四批（§3.2 辐条与 Lemma 3.2 的批量级组装，`SpokeProv.lean`，98 行）**。`batch_supported_or_project`（Lemma 3.2 的逐边形式）把 `SpokeSpec` 当输入；本批把后者**构造**出来：`cndOf`（由门户覆盖在满配额顶点选候选辐条）、三条逐点事实 `cndOf_mem`／`cndOf_other_mem`／`cndOf_incident`、`spokeSpecOfCover`（取 `σ := cnd`，权重约束取等）、`exists_spokeSpec_of_portals`（门户集与辐条一并产出）、`lemma_3_2_counts`（`|D| ≤ kn`、`r·|P′| ≤ 2n` 与 `SpokeSpec` 三者同时成立）、`exists_spoke_dichotomy`（逐边二分不再假设 `SpokeSpec`）。**诚实口径**：`σ := cnd` 是最弱数据（不取旧辐条），论文的新旧取轻只会使 `p(e)` 更小（对结论有利）；`hw : OrderedByWeight` 仍是前提；B1/B2 与一般 Lemma 3.7 不变。

**第一百六十五批（真实选择上的门户界与 §3.6 层顶点衰减，`PortalSel.lean`，75 行）**。`batchSpec_selAt`（`selAt` 无条件满足 `BatchSpec`）使门户界可以彻底去前提并接上 §3.6：`declared_card_selAt`（`|D| ≤ kn`）、`level_child_bound_selAt`（`r = 8t³`、`k = r²` 时存在覆盖满配额 `Sv` 的门户集且 `8t³·|P| ≤ 2|V|`）、`child_vertices_le`（预算 ⟹ `t²·t·|P| ≤ |V|/4`，实数形式）、`level_decay_selAt`、`demo_G4_level`（`G4`、`t = 1`：`k = 64`、`|P| ≤ 1`）。**诚实口径**：子实例组成与逐调用记账仍按既有接口给定；`t`、`k` 数值由调用者按论文代入；B1/B2 与一般 Lemma 3.7 不变。

**第一百六十六批（Lemma 3.2 的前提可满足与权重优先边序，`WeightOrder.lean`，108 行）**。第 163–165 批之后，Lemma 3.2 链唯一的非算法前提是 `hw : OrderedByWeight G`（环境边序与权重相容）。本批沿字典序键 `wkey G e = (w(e), equivFin e)` 用 `LinearOrder.lift'` 构造 `weightOrder G`，并机检：`weightOrder_le_iff`（该序的 `≤` 即键字典序）、`wkey_le_iff`（字典序展开）、`weightOrder_weight_le`（字典序 `≤` ⟹ `w(a) ≤ w(b)`）、`weightOrder_orderedByWeight`（**该序下 `OrderedByWeight` 成立**）、`exists_orderedByWeight`（任意带权图前提可满足）、`orderedByWeight_of_order_eq`（边序取 `weightOrder G` 时前提变定理）、`weightOrder_wOrd_iff`（该序下 `wOrd ↔ ≤`，故 `IsRep`「取最小」＝论文「按权重取最轻、同权按固定序」）、`G4_orderedByWeight`（运行例 `G4` 在环境序下已满足）。**诚实口径**：这是前提的**可满足性与边序的可构造性**，不是把 `hw` 从既有定理语句中删除——环境 `LinearOrder E` 由建模者实例化 `WGraph` 时选定，选 `weightOrder G` 是建模约定；B1/B2 与一般 Lemma 3.7 不变。

**第一百六十七批（Lemma 3.2 落到真实选择 `selAt` 上，`Lemma32Sel.lean`，83 行）**。`batchSpec_selAt` 使 Lemma 3.2 整条链去 `BatchSpec`：`lemma_3_2_counts_selAt`（`SpokeSpec`＋`|D| ≤ kn`＋`r·|P| ≤ 2n` 同时、无 `sel` 规格）、`exists_spoke_dichotomy_selAt`（逐边二择一，门户集由覆盖构造，前提只剩 `hw`／`hDec`／`hT₁`／`e ∈ B`／`adm e`／`k = r²`）、`lemma_3_2_selAt`（`D := Dcl sel` 吸收进 `hT₁`，去掉 `hDec`），以及 `demo_G4_lemma32`（`G4` 上 `B = univ`、`k = r = 1`、`F = ∅`、`F₁ = {0,1,2}`，`hw` 来自第 166 批 `G4_orderedByWeight`、`hT₁` 来自 `MinDepthDemo.G4_display_phase1_msf`）。**诚实口径**：`hw` 仍为语句前提，`σ` 仍是本层候选最弱更新；B1/B2 与一般 Lemma 3.7 不变。

**第一百六十八批（§3.2 辐条更新：新旧取轻只改善投影界，`SpokeUpd.lean`，111 行）**。`spokeUpd`（新旧取轻）＋`spokeUpd_weight_le_cnd`／`spokeUpd_incident`／`pmax_spokeUpd_le`（`p(e)` 单调不增），`exists_spoke_dichotomy_upd`：旧辐条在每个顶点都是真辐条时，Lemma 3.2 第二支用更新后的辐条仍成立；`exists_spoke_dichotomy_upd_selAt`（真实选择）与 `demo_G4_spokeUpd`。**诚实口径**：`hσold` 比论文的局部有辐条更强；更新只改善第二支；B1/B2 与一般 Lemma 3.7 不变。

**第一百六十九批（Lemma 3.3 搜索所依赖的选择序列结构，`SelProp.lean`，107 行）**。`sortReps_sorted`（代表序列按破 tie 序升序）／`sortReps_toFinset`（序列底集 = `repsAt`）／`selAt_mono`（`k ≤ k′ ⟹ selAt k ⊆ selAt k′`，`List.take_take` + `List.take_subset`）／`selAt_sub_repsAt`／`selAt_sub_Bv`／`selAt_eq_repsAt_of_card_le`（`|repsAt| ≤ k` 时全取）／`card_selAt`（精确大小 `min k |repsAt|`）与 `demo_G4_selAt_zero`。**诚实口径**：只补序列结构；`|repsAt|` 的基数仍是 `card_Sv` 口径，「搜索在比较预算内找到代表」属 `Halving` 计数与 B2，不在本批。

**第一百七十批（Lemma 3.3 二分搜索的主轴：第 k 轻代表，`SelPivot.lean`，138 行）**。`pivot`（`k < |repsAt|` 时排序表第 `k` 项）＋`length_sortReps`／`mem_selAt_iff_idxOf_lt`（被选 ⟺ 下标 `< k`）／`pivot_mem`／`pivot_not_mem_selAt`／`selAt_lt_pivot`（被选 ⟹ 严格轻于主轴）／`pivot_le_of_not_mem`（落选 ⟹ 不轻于主轴）／`mem_selAt_iff_lt_pivot`（二分比较步）／`card_lt_pivot`（主轴秩恰为 `k`）。**诚实口径**：判定口径；比较次数仍属 `Halving` 与 B2。

**第一百七十一批（Claim 3.12 与 Lemma 3.10 的合流：抽样集大小的具体界，`SamplingCount.lean`，98 行）**。`claim312_of_log_le`（`log |A| ≤ L ⟹ |S| ≤ 2t(⌈L⌉+1)`）／`historyLogBound`（`t²(2√(2mn)+4√(m(n−1)))`，非负）／`prefVec`／`claim312_histories`（合法历史族：`|S| ≤ 2t(⌈L⌉+1)`，差异坐标 `≤ |α|/t`）／`claim312_histories_real`（`|S| ≤ 2t(L+2)`，即 `O(t³√(mn))`）。**诚实口径**：`Legal` 是 Lemma 3.10 的计数域；调度产生的历史落在该域内仍归 §3.4 过程侧；B2 不变。

**第一百七十二批（驱动历史在计数域内：`LegalOn ⇒ Legal` 与抽样界家族，`DriverLegal.lean`，79 行）**。`legalOn_legal`（`SpokeOKOn` 拆出关联辐条；森林界 `|P|−1 ≤ |V|−1`）／`driver_legal`（批次 ⊆ `E₀` 的 `DriverCall` 的历史是 `Legal`，接第 115 批 `history_legalOn`）／`claim312_driverHistories`／`claim312_driverFamily`（由驱动诱导的历史族满足第 171 批抽样界）。**诚实口径**：历史在计数域内已成定理；「每条这样的历史由实际调度产生」仍归 §3.4 过程侧；B1/B2 不变。

**第一百七十三批（辐条沿候选表的折叠：不增性与稳定，`SpokeFold.lean`，136 行）**。`foldSpoke`（按候选表列表逐轮执行 `spokeUpd`）＋结构方程 `foldSpoke_cons`／`foldSpoke_nil`／`foldSpoke_single`（单轮即 `spokeUpd`）／`foldSpoke_append`／`foldSpoke_incident`（初始辐条与每个候选都关联 ⟹ 折叠后逐点仍关联）／`foldSpoke_weight_le`（折叠后不重于初始辐条）／`foldSpoke_weight_le_cand`（不重于表中**任一**候选）／`foldSpoke_weight_eq_of_all_ge`（每个候选都不轻于当前辐条 ⟹ 折叠不改变辐条权重，即「块内冻结」的权重层面）与 `G4` 两轮运行例。**诚实口径**：纯记账层、不引入新假设；论文「哪一轮更新哪个辐条、何时解冻」的组合规则属于 §3.4 过程侧（`ProcChain`/一般 Lemma 3.7），仍未写；B1/B2 不变。

**第一百七十四批（冻结批次下的折叠幂等，`SpokeIdem.lean`，79 行）**。`spokeUpd_idem`（同一候选表更新两次 = 一次）／`foldSpoke_eq_of_forall_eq`（表中候选全等于 `c₀` 且非空 ⟹ 折叠整表 = 折一次）／`foldSpoke_replicate`／`foldSpoke_ofFn_of_const`（常值下标族，`n>0`）／`G4` 三轮运行例——第 122 批 `history_spoke_frozen` 在折叠层的对应物。**诚实口径**：冻结块在折叠视角下只是一次更新；不声称 `historyOfTable` 的逐轮辐条等于折叠值；§3.4 组合规则仍属过程侧；B1/B2 不变。

**第一百七十五批（真实驱动的块内折叠：冻结批次只更新一次，`DriverFold.lean`，87 行）**。`history_spoke_spokeOf`／`history_spoke_eq_table`（历史辐条 = 该轮 `spokeTable` 行）／`history_spoke_eq_of_batch_eq`／`foldSpoke_cand_block_of_frozen`（块内批次冻结 ⟹ 候选表沿块折叠 = 单次）／`foldSpoke_history_block_of_frozen`／`callPar2_fold_block`（`t=2` 见证）。把 173/174 的折叠与 122 的 `history_spoke_frozen` 合到真实 `DriverCall` 上。**诚实口径**：`historyOfTable` 的逐轮辐条仍逐轮独立读批次；§3.4 算法过程未写；B1/B2 不变。

**第一百七十六批（Kruskal 前缀是所扫边集的生成森林，`KruskalSpan.lean`，87 行）**。`K_sub_toFinset`（累加器只含扫描边）／`K_conn_of_mem`（扫描边两端都被累加器连通）／`isForest_K_empty`／**`isSpanningForestOf_K`**（`IsSpanningForestOf G l.toFinset (K G l ∅)`）／`preF_eq_K_flat`（`preF sc k` = 前 k 轮扫描拼接列表上的累加器）／`scannedUpTo`／**`isSpanningForestOf_preF`**／`G4` 运行例。这是 `StepData.hmsf`（`IsMSFOf`）的生成森林一半。**诚实口径**：`IsMSFOf` 的最小性（全局交换论证）未在本批，`StepData.hmsf` 仍只余权重最小性；B1/B2 不变。

**第一百七十七批（相对 Kruskal：排序扫描的输出是所扫边集的 MSF，`KruskalMsfOf.lean`，146 行）**。`kruskal_stepOf`（相对贪心步，`IsMSFOf.exchange` + `crossing`／`sep_of_mem_trail`，把「全部边」换成 `S`）／`kruskal_invOf`（相对循环不变量）／**`isMSFOf_K`**（`Sorted G l ⟹ IsMSFOf G l.toFinset (K G l ∅)`）／**`exists_isMSFOf_K`**（每个图的全边集都有排序扫描下的 Kruskal MSF，即 `StepData.hmsf` 在 `S = univ` 的形状可满足）／`demo_G4_isMSFOf_K`。**诚实口径**：`hmsf` 形状可满足，但驱动数据里 `F₁`／`S`／`hlift` 的**联合**产出仍是未形式化的算法过程；B1/B2 不变。

**第一百七十八批（逐轮扫描的拼接：权重分带 ⟹ 整段有序 ⟹ 所扫边集的 MSF，`KruskalBanded.lean`，136 行）**。`Sorted.nil`／`Sorted.head_le`／`Sorted.tail`／**`Sorted.append`**（有序 + 跨界逐对不增 ⟹ 拼接有序）／**`Sorted.flatMap_range`**（各轮有序 + 轮间分带）／**`isMSFOf_preF_sorted`**（`preF sc k` 是 `scannedUpTo sc k` 的 MSF，经 176 的 `preF_eq_K_flat` + 177 的 `isMSFOf_K`）／`isMSFOf_preF_single`／`G4` 运行例。**诚实口径**：分带性仍是假设字段；驱动 `F₁`／`S`／`hlift` 联合产出未写；B1/B2 不变。

**第一百七十九批（阈值分带：轮间的权重次序由窗口给出，`KruskalThreshold.lean`，99 行）**。`hband_of_threshold`（`θ` 单增 + 每轮边落 `[θ i, θ (i+1)]` ⟹ 分带）／**`isMSFOf_preF_threshold`**（各轮有序 + 阈值窗口 ⟹ `preF sc k` 是所扫边集 MSF）／`G4` 运行例（`θ i = 2i`，单轮 `[0,1,2]`）。**诚实口径**：`hlo`/`hhi` 仍是逐轮的窗口归属数据；`scanOfSlot` 未逐条连上；B1/B2 不变。

**第一百八十批（Algorithm 1 的轮更新 = 跨带续扫，`KruskalRound.lean`，76 行）**。`roundUpdate_eq`（`preF sc (k+1) = K G (sc k) (preF sc k)`）／`roundUpdate_mono`／`roundUpdate_forest`／**`roundUpdate_MSFOf`**（分带下更新后的森林是前 k+1 轮所扫边集的 MSF）／`roundUpdate_threshold`（阈值版）／`demo_G4_round`。把 `F ← MSF(G[F ∪ D])` 实现为从旧森林续扫本轮批次。**诚实口径**：扫描层实现；驱动选 `D`、门户、子返回的联合产出未写；B1/B2 不变。
**第一百八十一批（Kruskal 输出权重与排序取舍无关，`KruskalUnique.lean`，71 行）**。`IsMSFOf.wsum_le`（MSF 不重于任何生成森林）／`IsMSFOf.wsum_antisymm`（同一 `S` 的两个 MSF 同权；`MsfUnique.lean` 第 161 批已有同结论 `IsMSFOf.wsum_eq`，本批改名以免 umbrella 重声明）／**`K_wsum_eq_of_sorted`**（同一边集的两张排序列表，Kruskal 输出同权）＋`sorted_G4_102`、`demo_G4_listing_indep`。**诚实口径**：只陈述输出**权重**与并列取舍无关（输出集合可不同）；驱动联合产出与一般 Lemma 3.7 未写；B1/B2 不变。
**第一百八十二批（森林为所扫边集作保，`KruskalCertify.lean`，95 行）**。§3.3 证书：`K_supported_of_mem`（排序扫描的 `K G l ∅` 支持 `l` 的每条边）、`preF_supported_of_scanned`／`preF_supported_of_threshold`／`batch_supported_of_round`（分带／阈值／轮更新版）、`unsupp_inter_scanned_empty`／`unsupp_inter_round_empty`（`U(F) ∩ 已扫 = ∅`）＋`G4` 运行例。**诚实口径**：扫描层形态；B1/B2 不变。
**第一百八十三批（未支持边只在未扫处，`KruskalUnsupp.lean`，74 行）**。`preF_supported_mono`／`preF_supported_of_scanned_le`（支持跨轮保持）／**`unsupp_subset_compl`**（`U(preF sc k) ⊆ univ \ scannedUpTo sc k`）／`card_unsupp_le`（`|U| ≤ |E| − |已扫|`）／`unsupp_eq_empty_of_scanned_univ`（扫完 `U = ∅`）＋`demo_G4_unsupp_empty`。**诚实口径**：扫描层 `U`；驱动 `U` 的子调用部分未写（B1/B7）；B1/B2 不变。
**第一百八十四批（轮更新只动 `F ∪ D` 的边，`KruskalRoundSup.lean`，98 行）**。`K_sub_union`（从 `F` 起扫 `es` 只在 `F ∪ es` 里）／`preF_subset_scanned`／`scannedUpTo_mono`／**`roundUpdate_subset`**（`preF sc (k+1) ⊆ preF sc k ∪ (sc k).toFinset`）／`batch_subset_scanned_succ`／**`roundUpdate_spanning`**（更新结果是 `G[F ∪ D]` 的生成森林）＋`demo_G4_round_spanning`。**诚实口径**：`G[F ∪ D]` 的最优性半未写（需阈值轻边分量一致）；B1/B2 不变。
**第一百八十五批（Kruskal 森林自带全图证书，`KruskalRoot.lean`，64 行）**。`unsupp_eq_empty_iff`／`K_unsupp_empty`／**`kruskal_self_certifying`**／**`exists_msf_unsupp_empty`**＋`demo_G4_root_certificate`：根调用 `U = ∅` 由 Kruskal 输出无条件给出，不再需要驱动记录假设。**诚实口径**：根层证书；子调用 `U` 的合并与计数（B1/B7）不变；B2 不变。
**第一百八十六批（Kruskal 扫描幂等，`KruskalIdem.lean`，66 行）**。`K_idem`／`K_idem_empty`／`preF_rescan`／`roundUpdate_idem`＋`demo_G4_idem`：扫过的列表再扫一遍不变（每条边或在森林里、或已被它连通）。**诚实口径**：扫描层；B1/B7/B2 不变。
**第一百八十七批（吸收已支持的边，`KruskalAbsorb.lean`，80 行）**。`K_absorb`／`K_absorb_of_mem_or_conn`／`K_absorb_subset`／`preF_absorb_of_subset`／`batch_absorb`＋`demo_G4_absorb`：已支持边（在森林里或已被森林连通）再扫不改森林，即 §3.1 `drop` 的扫描层依据。**诚实口径**：驱动删边时机（B1/B7）未写；B2 不变。
**第一百八十八批（轻边分量一致，`KruskalBelow.lean`，68 行）**。`IsMSFOf.below_span_iff`（Fact 2.5 的等价形态）、`IsMSFOf.supported_iff`、`preF_supported_iff`（`F` 与已扫集支持同集合）＋`demo_G4_supported_iff`。**诚实口径**：分量/支持等价而非权重等价；`G[F∪D]` 与 `G[S∪D]` 的 MSF 同权未写；B1/B2 不变。

**第一百八十九批（`MSF(G[F ∪ D])` 的最优性，`KruskalUnion.lean`，98 行）**。`conn_of_conn_of_mem`（`M` 连通 `P` 的每条边，则 `P` 内连通可提升到 `M`）／**`IsMSFOf.of_union`**（`F` 是 `G[S]` 的 MSF、`M` 是 `G[S ∪ D]` 的 MSF、`M ⊆ F ∪ D` 且 `M` 连通 `F ∪ D` 的每条边 ⟹ `M` 是 `G[F ∪ D]` 的 MSF；比较用「`G[F ∪ D]` 的任一生成森林也是 `G[S ∪ D]` 的生成森林」）／`scannedUpTo_succ`／**`roundUpdate_paper`**（逐轮扫描下 `preF sc (k+1)` 是 `G[preF sc k ∪ (sc k).toFinset]` 的 MSF）＋`demo_G4_round_paper`。补上第 184 批留下的一半：轮更新的**最小性**。**诚实口径**：`D` 取本轮批次而非子调用代表边（B1/B7 子接口未接）；`G[F ∪ D]` 与 `G[S ∪ D]` 的 MSF 同权未写（约 40–80 行）；B2 不变。

**第一百九十批（扫描过程的端到端装配，`KruskalProcess.lean`，80 行）**。`scannedUpTo_zero`／**`scan_msf_of_scanned_univ`**／**`scan_unsupp_empty_of_scanned_univ`**／**`scan_process`**（终点全图 MSF + 终点 `U = ∅` + 逐轮 `MSF(G[F ∪ D])` 三合一）＋`scannedUpTo_scG4T_one`、`demo_G4_process`。第 176–189 批的零件至此串成一条扫描过程。**诚实口径**：轮次表与分带性是数据前提，驱动的轮次产出（B1/B7）未写；B2 不变。

**第一百九十一批（`MSF(G[F ∪ D])` 与 `MSF(G[S ∪ D])` 同权，`KruskalWeight.lean`，88 行）**。`roundUpdate_msf_weight_eq`／`roundUpdate_msf_weight_le`／**`msf_weight_eq_of_union`**／**`terminal_msf_weight_eq`**＋`demo_G4_weight_eq`、`demo_G4_terminal_weight`。第 184 批记下的同权缺口成为定理（权重层面；集合可不同）。**诚实口径**：`hround`／`hband` 仍是数据前提，驱动轮次（B1/B7）未写；B2 不变。

**第一百九十二批（§4 的答案与 §3 的扫描／Kruskal 同权，`AnswerScan.lean`，82 行）**。`answerMST_wsum_eq_rel`（相对口径：一般实例上答案 = `E₀` 的任一 MSF 权重）／**`answerMST_wsum_eq_scan`**／**`answerMST_wsum_eq_kruskal`**／**`scan_wsum_eq_kruskal`**＋`demo_G4_answer_scan`。第 11 批的 `answerMST_wsum_eq` 只对 `P = E₀ = univ` 与绝对 `IsMSF` 陈述，本批将其接到 §3 扫描终点上。**诚实口径**：权重层面的统一；两半的过程仍不同（B1 未接）；B2 不变。

**第一百九十三批（驱动的轮次接上扫描过程，`ScanBridge.lean`，130 行）**。`sorted_of_pairwise_le`／**`scanOfSlot_sorted`**／**`hband_of_slot_mono`**／**`scannedUpTo_scanOfSlot`**／**`scanOfSlot_process`**＋`G4_hord`、`demo_G4_slot_process`。驱动侧的真实轮次表 `scanOfSlot`（第 60 批前后）至此直接实例化第 190 批的 `scan_process`：每轮有序由 `Finset.pairwise_sort` + 环境序保权给出，轮间分带由槽号随权重单调给出，`t²` 轮扫完覆盖实例（`scanOfSlot_sub`／`_cover`）。**诚实口径**：闸门是驱动的槽选择（`hmono`／`hord` 前提）与 §3.6 子接口（B1/B7）；B2 不变。

**第一百九十四批（调度存在性：按权排名作槽，`RankSlot.lean`，79 行）**。`rankSlot`（严格轻边数作槽号）／**`rankSlot_mono`**／**`exists_slot_mono`**／**`exists_scanOfSlot_process`**＋`demo_G4_exists_schedule`。第 193 批的槽单调前提从此是一条定理：只要 `t² > |E|`，按权排名就是合法调度，扫描过程三项随即可达。**诚实口径**：一个具体调度而非论文的挑槽规则；`hord` 仍是建模前提；B1/B7/B2 不变。

**第一百九十五批（环境序前提 `hord` 的消除——规范权序，`CanonOrder.lean`，141 行）**。`scanCanon`／`preFCanon`／`answerCanon`／`rankSlotCanon`（把 `weightOrder G` 钉进定义，语句因此无实例依赖；`local instance` 路线因 `G` 不可由 `LinearOrder E` 合成而失败）／**`canon_hord`**（`weightOrder_weight_le`）／**`canon_scanCanon_sorted`**／**`canon_rank_process`**（排名槽扫描过程三项）／**`canon_answer_eq_scan`**（§4 答案 = 单调槽扫描终点权重）／**`exists_answer_eq_scan`**（一份调度兼作 §3 扫描与 §4 答案的桥）＋`demo_G4_answer_eq_scan`。第 193／194 批的 `hord` 是「建模者选序」这一约定（第 166 批），本批把它在规范权序下变成定理：环境序不必再假设，只需固定为算法本来就用的一条序。**诚实口径**：`t² > |E|` 与 `hPE`／`hP`／`hconn` 仍在；`answerMST` 在规范权序下求值（`answerCanon`），不是「答案与序无关」；B1/B7/B2 不变。

**第一百九十六批（论文形状的阈值窗口槽，`WindowSlot.lean`，123 行）**。第 194 批用排名槽，代价是 `t² > |E|`；论文的槽是阈值窗口。`windowSlot`（`Nat.find`：首个 `w(e) < hi k` 的窗口，覆盖条件 `∀ e, ∃ k < t², w e < hi k` 保证落界内）／`windowSlot_lt`（`w e < hi (slot e)`）／**`windowSlot_le_of_lt`**（入窗判据 `slot e ≤ k`）／**`windowSlot_mono`**（随权重单调，且**不要求** `hi` 单调）／**`window_process`**（任意覆盖窗口序列 ⟹ 规范权序下扫描过程三项）／**`exists_window_process`**（`hi ≡ Σ|w| + 1` 为覆盖窗口，只需 `t ≥ 1`，**去掉了 `t² > |E|`**）＋`demo_G4_window_process`（`hi ≡ 3` 覆盖权重 1,1,2）。**诚实口径**：窗口序列是数据；论文 θ/2 的几何窗口、窗口数与驱动轮次数的对齐未写；`hord` 已由第 195 批在规范权序下消去；B1/B7/B2、一般 Lemma 3.7 不变。

**第一百九十七批（窗口扫描的输出形状，`ScanTree.lean`，68 行）**。把第 196 批的窗口调度与第 151 批的「连通实例上 MSF 即生成树」接上：**`window_scan_full`** —— 存在窗口槽使终点森林同时满足全图 MSF、恰 `|P| − 1` 条边、`U = ∅`、与 §4 的 `answerCanon` 同权（`card` 由 `card_eq_card_sub_one_of_isMSFOf_conn`，同权由 `canon_answer_eq_scan` + `windowSlot_mono`）；`demo_G4_window_tree`（`G4` 上 3 条边）。**诚实口径**：§3 扫描侧的输出形状，不是「算法整体已读出生成树」；§3.6 子接口（B1/B7）、B2、一般 Lemma 3.7 不变。

**第一百九十八批（扫描每条边恰好一次，`ScanOnce.lean`，97 行）**。`list_toFinset_flatMap`（`(l.flatMap f).toFinset = l.toFinset.biUnion …`，`List` 层无现成引理，自证）／`scanOfSlot_toFinset_eq`（`k < t²` 时第 `k` 轮边集 = `E₀.filter ((slot e).val = k)`）／**`scanOfSlot_toFinset_disjoint`**（不同轮次不相交）／**`scan_reads_total`**（`(range t²).flatMap …` 的长度和 = `|E₀|`，经 `List.sum_toFinset` + 纤维和）／**`scannedUpTo_card_scanOfSlot`**（`#scannedUpTo = |E₀|`，经 `Finset.card_biUnion` + 纤维和）／`demo_G4_scan_reads`。**诚实口径**：图口径的读取计数，不是时间复杂度定理（B2）；B1/B7、一般 Lemma 3.7 不变。

**第一百九十九批（论文的 θ·2ᵏ 几何窗口，`GeomWindow.lean`，100 行）**。第 196 批的窗口上界是任意数据，论文里它是几何序列 `θ, 2θ, 4θ, …`。本批机检该特例：`geomHi`（`θ * 2^k`）／**`geomHi_mono`**（`θ ≥ 0` 时 `k ≤ m ⟹ θ·2^k ≤ θ·2^m`，经 `pow_le_pow_right₀`）／**`geomHi_cov`**（`∀ e, w e < θ·2^(t²−1)` 且 `t ≥ 1` ⟹ 每条边落入某个 `< t²` 的窗口）／**`scan_full_of_window`**（第 197 批四件套的通用窗口版：任意窗口序列 + 覆盖）／**`geom_window_full`**（几何窗口 + 权重上界 ⟹ MSF／恰 `|P|−1` 边／`U = ∅`／答案同权）／`demo_G4_geom_window`。**诚实口径**：论文 θ 的来源（密度论证）与轮次对齐未形式化，`hmax` 是数据前提；B1/B7、B2、一般 Lemma 3.7 不变。

**第二百批（`hmsf` 的用点隔离与门户侧重述，`PortalClaim.lean`，120 行）**。把「`StepData.hmsf` 在 Claim 3.6 里被用了哪条性质」机检清楚：定义 `SpansBelow G S T`（`∀ θ, Conn G (belowLe S θ) u v → Conn G (belowLe T θ) u v`），`IsMSFOf.spansBelow` 把父方 MSF 打包成它，`conn_of_lift_spans`／**`claim_3_6_spans`** 表明 3.6 的证明**只需** `SpansBelow`（森林性、包含、最小性都没用到）；**`claim_3_6_of_portalConn`** 给出门户侧前提版：`hlift` 换成 `Conn (portalGraph G σ) (S.filter (· ≤ w e)) π(src e) π(dst e)` 加辐条权界，经第 136 批 `LiftsLe.exists_of_portalConn` 拿回提升路径再走 3.6。见证 `GeneralWitness.stepW` 上两条演示（`demo_portal_premise`、`demo_claim_spans`）非空洞。**诚实口径**：`SpansBelow` 是父图性质，门户图 MSF 不能直接替换它（收缩可造父图环；第 138 批 `PortalMSF` 已机检两方向反例 `portal_msf_not_parent`／`parent_msf_not_portal`）；`hmsf` 保留父方口径正确。B1 其余、B2、一般 Lemma 3.7 不变。

**第二百零一批（`SpansBelow` 的传递与弱前提版，`SpanTransport.lean`，92 行）**。补第 200 批谓词的代数：`SpansBelow.refl`／`SpansBelow.trans`／**`spansBelow_iff_of_subset`**（`T ⊆ S` 时`SpansBelow G S T ↔ ∀ θ u v, Conn (belowLe S θ) u v ↔ Conn (belowLe T θ) u v`，反向由 `belowLe_conn_mono`）；驱动级结论的前提弱化：**`supported_of_pE_le_spans`**（轻投影 ⟹ 支持，`hmsf` 只经 `SpansBelow`）与**`pE_gt_of_unsupp_spans`**（不支持 ⟹ `w(e) < p(e)`，第 133 批同名结论的弱前提版）；见证 `demo_pE_gt`（`stepW`：`w(0)=1 < pE=5`）。**更正**：第 200 批边界注「反例未机检」有误——第 138 批 `PortalMSF` 已机检两方向反例；已在三处记录订正。B1 其余、B2、一般 Lemma 3.7 不变。

**第二百零二批（返回路径取自子森林，`ChildReturn.lean`，130 行）**。论文的子调用返回的是子实例 MSF，父方从中读回走道；`StepData.hlift` 却允许任意 `S` 内边。本批钉住来源：**`liftsLe_of_childMSF`**——`hT : IsMSFOf (portalGraph G σ) S T` + 门户图阈值连通 ⟹ `∃ es, (∀ f ∈ es, f ∈ T) ∧ LiftsLe G σ S (max θ B) u es v`（`below_span` 在门户图上取路径、`LiftsLe.of_portalPath` 升高阈值；辐条界 `B`）；**`conn_of_walk_portals`**（门户间行走 + 辐条界 ⟹ 父图 `belowLe F₁ θ` 连通）；**`claim_3_6_childMSF`**（子方 MSF 版 Claim 3.6，结论阈值 `max{w(e), B}`，不需要 `hlift`）。见证 `demo_lift_from_child`／`demo_claim_childMSF`（`GW`，`B = 5`）。**诚实口径**：口径不可互换（138 批反例）；「子调用返回该 `T`」仍是递归内容（未写）；B1 其余、B2、一般 Lemma 3.7 不变。

**第二百零三批（窗口计数：鸽笼两段，`WindowCount.lean`，118 行）**。论文的每轮只扫窗口内（槽位相等）的边，且需要某窗口里边够多。本批机检该计数事实：**`exists_dense_fiber`**——`f : E → ℕ` 在 `s` 上取值 `< N`（`N > 0`）⟹ `∃ k < N, s.card ≤ N * #{e ∈ s | f e = k}`；证明用矛盾：纤维基数之和 = `s.card`（`card_eq_sum_card_fiberwise`），逐纤维小则 `sum_lt_sum` 给 `Σ N·纤维 < Σ s.card = N·s.card`，与 `hmul` 冲突；**`exists_dense_window`**——`t ≥ 1` ⟹ `∃ k < t²` 使该轮扫描边数 ≥ `|E|/t²`（`|E| ≤ t² × 扫描数`）：把 `exists_dense_fiber` 套到槽号上，`scanOfSlot` 的 toFinset 即槽号纤维（`scanOfSlot_toFinset_eq`），其基数等于长度（排序无重，`List.toFinset_card_of_nodup`）；`demo_G4_dense`（`rankSlotCanon`，两轮）／`demo_G4_dense_concrete`（全部边入 0 号窗，`3 ≤ 4 × 3`）。**诚实口径**：这是计数，不是密度论证本身；θ 的来源（密度）与轮次对齐仍是数据。B1 其余、B2、一般 Lemma 3.7 不变。

**第二百零四批（稠密窗口的两个成品形状，`WindowMax.lean`，93 行）**。**`exists_dense_windowSlot`**：把第 203 批的稠密轮次计数套到第 196 批的论文形状阈值窗口槽 `windowSlot`（以覆盖条件 `hcov : ∀ e, ∃ k < t², w e < hi k` 为输入）上，得 `t ≥ 1 ⟹ ∃ k < t², |E| ≤ t² × (第 k 轮扫描数)`——扫描过程用的窗口本身即够满（`exists_dense_window` 一行实例化）；**`card_le_sq_mul_sup`**：`|E| ≤ t² × max_k m_k`（`Finset.le_sup` 对稠密轮取 max），即「某轮最忙 `m_i ≥ m/t²`」；`hcovG4`（`geomHi_cov` 在 `G4`、θ = 1：`2^3 = 8 > max w = 2`）／`demo_G4_denseSlot`／`demo_G4_sup`。**诚实口径**：计数形状；θ 的密度来源与轮次对齐仍是数据。B1 其余、B2、一般 Lemma 3.7 不变。

**第二百零五批（子证书闭合父边 / 不支持推回子实例，`ChildTrigger.lean`，96 行）**。**`supported_of_childConn`**：`hspan : SpansBelow G S F₁` + `hT : IsMSFOf (portalGraph G σ) S T` + 门户图在阈值 `w(e)` 上连通 + `hsp`／`hσS` + 全局辐条界 `hσB : ∀ x, w(σ x) ≤ w(e)` ⟹ `supported G F₁ e`（`claim_3_6_childMSF` 给 `max{w(e), w(e)}` 上的连接，`max_self` 收口）；**`not_childConn_of_unsupp`**：逆否——**父边不支持 ⟹ 子实例在阈值 `w(e)` 上不连通其两个门户**，这是递归触发条件；**`pE_gt_of_unsupp_of_childConn`**：换成 `claim_3_6_of_portalConn` 的前提（`hT : IsMSFOf G S F₁`、逐 `S` 辐条界 `hspokeW`），不支持 + 门户连通 ⟹ `w(e) < p(e)`；**`not_childConn_of_unsupp_pE`**：再取逆否——投影有效（`p(e) ≤ w(e)`）+ 不支持 ⟹ 子实例不连通。**诚实口径**：接口定理；「子证书在阈值上不连通」在真实递归里仍待子调用实际返回证明。本批无论证演示（辐条界前提在现有见证上不满足），已如实记录。B1 其余、B2、一般 Lemma 3.7 不变。

**第二百零六批（递归触发的机检见证，`ChildTriggerDemo.lean`，109 行）**。**`conn_eq_of_loop_only`**：`(∀ e ∈ F, src e = dst e) → Conn G F u v → u = v`（对 `Conn` 归纳：`step` 用自环等式、`symm`／`trans` 用传递）；见证图 `GLoop`：`V = Fin 2`、`E = Fin 3`，边 0、1 为自环（权重 0），边 2 为 `(0,1)`（权重 1），辐条 `σL 0 = 0`、`σL 1 = 1`；`demo_unsupp`：`belowLe {0,1} 1` 只含两条自环，故 `¬ supported GLoop {0,1} 2`；`demo_portal_ne`：门户 `0 ≠ 1`；**`demo_trigger`**：`∃ T, IsMSFOf (portalGraph GLoop σL) {0,1} T ∧ ¬supported … ∧ ¬Conn (portalGraph …) (filter ≤ 1) πu πv`——由 `not_childConn_of_unsupp` 产出，第 205 批接口在此非空洞。**诚实口径**：小见证只展示接口可实现与结论为真；一般实例的「子证书不连通」仍待子调用实际证明。B1 其余、B2、一般 Lemma 3.7 不变。

**第二百零七批（从子证书构造提升链，`ChildConnW.lean`，120 行；`ChildConnWDemo.lean`，151 行）**。第 205 批接口的两个代价（全局辐条界、提升链只存在不落点）本批消去：**`liftsLe_of_childConnW`**——子方 MSF `T` + 门户图在阈值 `θ` 上连通 + 逐 `S` 辐条界 ⟹ `∃ es, (∀ f ∈ es, f ∈ T) ∧ LiftsLe G σ S θ …`；取 `θ = w(e)` 时 `es` 即 `StepData.hlift` 的列表，链边落在子 MSF 内（对 `path_of_conn (IsMSFOf.below_span hT hconn)` 的走道用 `LiftsLe.of_portalPath`，成员关系 `hTS` 逐边搬运）；**`claim_3_6_childConnW`**——Claim 3.6 的 `SpansBelow` 版（`conn_of_lift_spans` + 上一条）；**`supported_of_childConnW`**——`p(e) ≤ w(e)` + 子证书 ⟹ `supported`（`max_eq_left`）；**`not_childConn_of_unsuppW`**——逆否。见证 `ChildConnWDemo`：正例 `GPath`（路径 `0–1–2–3`，父森林 `{0,1,2}`，目标边 3 = `(0,3)`）：`hconnP`（子边 0 在门户图上连通 `π(0)=1` 与 `π(3)=2`）、`hspokeWP`（逐 `S` 辐条权 `≤ 2`）、`hpP`（`p(3)=2≤2`）、`demo_supported_W`、`demo_liftW`；反例复用 `Gloop`：`hspokeW_loop`／`hpP_loop`、`demo_triggerW`。**诚实口径**：子实例连通性仍是前提；真实递归的「子调用返回」与 `StepData` 其余字段联合产出未写。B1 其余、B2、一般 Lemma 3.7 不变。

**第二百零八批（真组装：`StepData` 的 `es`／`hlift` 由子证书产出，`StepChild.lean`，161 行）**。**`StepData.ofChildConn`**：`StepData` 的 `hcons`／`hproj`／`hfroz`／`hret`／`hsub`／`S`／`hmsf`／`hspoke`／`hσS` 照给，`es`／`hlift` 由子证书（`hT : IsMSFOf (portalGraph G σ) S T`、`hconn`、`hspokeW`）经 `liftsLe_of_childConnW` + `Classical.choose` 产出（结构在 `Type`，`Exists` 不能 `obtain`）；**`StepData.ofChildConnNoMSF`**：去掉 `hT`，走 `LiftsLe.exists_of_portalConn`；**`ChildCerts`**（逐边：父方历史字段 + `S`／`hmsf`／`hspoke`／`hσS` + 子方 `T`／`hT`／`hconn`／`hspokeW`）与 `ChildCerts.toStep`；`DriverCall` 三条：`badFor_of_childCerts`、`evidenceOn_of_childCerts`、`card_U_le_number_bound_of_childCerts`（经 `_of_steps` 组合）。**诚实口径**：`hconn` 是递归输出，仍为模型内前提；完整 `ChildCerts` 实例未构造（无见证）。B1 其余、B2、一般 Lemma 3.7、义务 4 不变。

## 第二百零九批：孩子证书 + 几何三条（`ChildObligations`）

`StepData.ofChildObligations`：驱动接口层面组装 `StepData`——`hcons`/`hfroz`/`hspoke` 由接口导出，`es`/`hlift` 经 `liftsLe_of_childConnW` + `Classical.choose` 从孩子证书取出（`es ⊆ T`）。

`badFor_of_childObligations`：逐边中间接口（`hproj`/`hret`/`hsub`/`hσS` 照给）。

`badFor_of_childObligations_geom`：父方全部导出——`hproj := R.pref_project_of_unsupp`，`hret := R.hret_nextForest`，`hsub := R.nextForest_sub`，`hσS := R.history_spoke_mem_B` + `hBS`，取 `F₁ = nextForest R e`；每边只余 `hBfroz`、`hne`/`hwu`/`hwv`、`hBS`、`hmsf`、孩子证书 `T`/`hT`/`hconn`/`hspokeW`。

`evidenceOn_of_childObligations_geom` / `card_U_le_number_bound_of_childObligations_geom`：§3.5 的 `EvidenceOn` 与`|U| ≤ 10t²√(|E₀||P|) + 4|E₀|/t` 落在同一组前提上。审计 5 条，仅 `propext`/`Classical.choice`/`Quot.sound`。

边界：`hconn` 与 `hmsf` 仍是前提（无「子调用返回」的产出过程，B1 其余）；`hspokeW` 的几何来源未接；B2、一般 Lemma 3.7、义务 4 不变。

## 第二百一十批：审计第 209 批 `_geom` 前提组（`ChildAudit`，更正）

`supported_of_childCert`：`hsub` + `hmsf` + 孩子证书 + `hwu`/`hwv` ⟹ `supported G F e`（`hwu ∧ hwv ⟹ p(e) ≤ w(e)`；`SpansBelow` 由 `IsMSFOf.below_span` 逐点拼；`F₁ → F` 由 `Conn.mono`）。

`childObligations_geom_supported` / `childObligations_geom_all_supported` / `childObligations_geom_U_eq_empty`：驱动级逐边版、全边版与 `U = ∅`。

结论：第 209 批 `badFor_of_childObligations_geom` 的 `¬supported` 前提在自身前提组下不可满足（与第 126–128 批同类，第 129/132 批已识别）；非空路线是 `badFor_of_childObligations`（`hproj` 为算法义务）。审计 4 条，仅三条标准公理。

## 第二百一十一批：非空路线的端到端封装（`ChildRoute`）

`badFor_of_childObligations_next`：`F₁ := nextForest R e`，`hret`/`hsub` 由 `hret_nextForest`/`nextForest_sub`，`hσS` 由 `history_spoke_mem_B` + `hBS`，`es`/`hlift` 由孩子证书经 `liftsLe_of_childConnW`；`hproj` 照给。与第 209 批 `_geom` 版相比去掉 `hne`/`hwu`/`hwv`（第 210 批审计的空真来源），故 `¬supported` 分支可达。

`evidenceOn_of_childObligations_next` / `card_U_le_number_bound_of_childObligations_next`：`EvidenceOn` 与`|U| ≤ 10t²√(|E₀||P|) + 4|E₀|/t` 落在同一组前提上。审计 3 条，仅三条标准公理。

边界：`hproj` 是算法义务（第 129 批）；`hconn`/`hmsf` 仍是前提（B1 其余）；B2、一般 Lemma 3.7、义务 4 不变。

**第二百一十二批（`ChildConnT` + `ChildConnTDemo`）**：把孩子证书的辐条界从全 `S` 收紧到子方 MSF `T`——`LiftsLe.of_portalPathOn` 把 `of_portalPath` 的全 `S` 辐条前提改成逐路径边；`liftsLe_of_childConnT` 证明路径经 `IsMSFOf.below_span` 落在 `T.filter (≤θ)` 内（故 `hspT` 只压在 `T` 上即够），产出 `∃ es ⊆ T` 的提升链；`StepData.ofChildConnT` 在结构层落地（第 208 批 `ofChildConn` 的辐条界 `∀ f ∈ S` → `∀ f ∈ T`）。见证 `ChildConnTDemo` 在 `GeneralWitness` 一般分支（`p(e) = 5 > 1 = w(e)`）上逐条兑现：`hT_W`（`T = {l}` 是门户图 MSF，分量计数 `3 ≤ compCount`）、`hconn_W`（阈值 `1` 上端口 `2–3` 经 `l` 连通）、`hspT_W`，而 `hspokeW_fails_W` 机检全 `S` 界在此为假——即放宽确有必要；`stepWT_badFor` 说明组装的 `StepData` 仍非空真地推出 `badFor`。边界不变：`hconn`/`hmsf` 仍是前提，子调用返回的产出未建模（B1 其余）；B2、一般 Lemma 3.7、义务 4 不变。

**第二百一十三批（`ChildRouteT`）**：把第 212 批收紧的孩子证书接到驱动层。`StepData.ofChildObligationsT` 经 `liftsLe_of_childConnT` 取出 `es`/`hlift`（辐条界 `hspT` 只压在 `T` 的边上，`S` 归属由 `hσS` 供给）；`badFor_of_childObligationsT_next` 把 `hret`/`hsub` 由 `nextForest`、`hσS` 由批次归属导出，只余 `hproj`（算法义务）、`hBfroz`/`hBS`/`hmsf`（关于 `nextForest`）与孩子证书 `T`/`hT`/`hconn`/`hspT`——与第 211 批结论相同、前提更弱；`evidenceOn_of_childObligationsT_next` 与 `card_U_le_number_bound_of_childObligationsT_next` 配套。`hspT_of_hspokeW` 表明第 211 批是 `T = S` 的特例；第 212 批 `ChildConnTDemo`（`hspokeW_fails_W`）证明逐 `T` 界在一般分支上确可满足而全 `S` 界不可满足。边界不变：`hconn`/`hmsf` 仍是前提，子调用返回的产出未建模（B1 其余）；B2、一般 Lemma 3.7、义务 4 不变。

**第二百一十四批（`DriverGeneralT`）**：在第 134 批真实驱动 `callGG`（4 顶点 7 边，批次恒 `{4,5,6}`、配额 2、辐条 `σGG`）上把第 213 批 `StepData.ofChildObligationsT` 的每项前提兑现为证明。子实例 `S = {0,1,3,4,5,6}`、孩子森林 `F₁ = {0,1,3}`（`isMSFOf_F1`）；门户图上 `T = {0}` 是 `S` 的 MSF（`hT0GG`：森林 `3 ≠ 2`、张成「非自环边全连 `2–3`」、最小性「任何生成森林含非自环边、边权 `≥ 1`」）；阈值 `w(2) = 50` 上端口 `2–3` 经边 `0` 连通（`hconnGG`）；逐 `T` 辐条界 `hspT0GG`（`σGG 2 = σGG 3 = 4`，`10 ≤ 50`）与归属 `hσS0`。对照项 `hspokeS_fails_GG` 机检全 `S` 辐条界在此驱动上为假（`f = 5` 的端点 `0` 的辐条是 `5`，`200 > 50`）——第 212/213 批的收紧在此真实驱动上确有必要。`stepGGT` 由 `ofChildObligationsT` 组装（`es`/`hlift` 由 `liftsLe_of_childConnT` 从 `T` 的证书导出，`stepGGT_es_sub` 机检 `es ⊆ {0}`），`stepGGT_badFor` 在未支持边 `2` 上非空真。边界：`hconn`/`hmsf` 在此见证上是证明而非前提，但一般实例上「子调用返回」的产出仍未建模（B1 其余）；B2、一般 Lemma 3.7、义务 4 不变。

**第二百一十五批（`DriverReturn`）**：刻画第 214 批在 `callGG` 上选择出的返回链的形状。端口 `q = 2`、`r = 3`（`portalGG_src2` / `portalGG_dst2`）；空链的提升必是原地（`liftsLe_eq_of_nil`），端口不同迫使链非空（`stepGGT_es_ne_nil`）；与 `stepGGT_es_sub` 合并得每条边都是 `0`（`stepGGT_es_shape`）——返回的连接就是孩子实例的最轻门户边。另给不依赖经典选择的明式证书 `liftsLeGG_explicit : LiftsLe ... q [0] r`：孩子边 `0`（端点 `(3,2)`、权 `1`）以 `a = 3, b = 2` 提升，`hS`（`0`、`σGG 3 = σGG 2 = 4` ∈ S）与 `hw`（`1, 10 ≤ 50`）逐条成立。边界：单个见证上的形状事实，不是「返回连接必存在」的一般定理（B1 其余）；B2、一般 Lemma 3.7、义务 4 不变。

**第二百一十六批（`DriverConn`）**：把 `LiftsLe.conn`（第 135 批）作用到第 215 批的两条返回链上，核对证书语义。`S_filter_GG`：孩子实例阈值 `w(2) = 50` 上的边集是 `{0, 4}`；`liftsLeGG_conn`：明式链 `[0]` 给出父图 `GG` 在阈值边集上端口 `2–3` 的连通；`stepGGT_lift_conn`：第 214 批选择出的 `stepGGT.hlift` 给出同一命题；`liftsLeGG_conn'`：在 `{0,4}` 上的连通。辐条关联取自 `history_spoke_incident`。边界：单见证上的语义核对，不是「返回连接必存在」的一般定理（B1 其余）；B2、一般 Lemma 3.7、义务 4 不变。

**第二百一十七批（`DriverPortal`）**：在 `callGG`（`e = 2`，`w = 50`，`pE = 200`）上核对第 153 批的门户侧接口。`connReturnGG` 把 `conn_of_childReturn` 以 `C = {0}`、`F₁ = S` 求值，得 `S≤200` 上 `e` 两端 `0–1` 的连通（`connReturnGG_200`）；`no_StepDataP_GG` 机检同一位置门户口径 `StepDataP` **不可存在**：`heσ` 要求辐条 `5`、`6` 落在 `F₁`，而 `hsub` 把 `F₁` 限制在 `{0,1,3}` 内；对照 `stepGGT_parent_exists`（父方口径第 214 批有实例）——两种接口在同一驱动上真值分离，与第 138 批「父/门户 MSF 互不可推」同向。边界：`no_StepDataP_GG` 是该见证该位置的否定结果（不是一般不可满足）；B1／B7、B2、一般 Lemma 3.7、义务 4 不变。

**第二百一十八批（`DriverSatisfy`）**：补上 `StepDataP` 的首个**居留者**，为第 217 批的否定结果给出正面对照。在见证图 `GC` 上定义单轮历史 `HC`（辐条 `σC`、森林 `∅`、动作全 `project`）；`HC_consistent` 由 `not_prefFindC_all`（空森林上每边 `prefFind` 为假：辐条关联成立、门户相异、`∅` 无连通，空阈值边集用 `belowLe_GC_empty`）经 `actOf_project` 得到；`demoP : StepDataP GC HC 2 {0,1,3} {0,1,3} 0 0` 以 `C = {3}` 组装，`hCσ`／`heσ`／`hconn` 复用第 153 批计算，`demoP_conn` 给出接口推出的父方连通（与 `demo_childReturn` 同命题）；`demoP_supported` 证明该见证上 `e = 2` 已被支持（`F₁≤5` 内 `1 —e3→ 2`），故 `badFor` 触发条件在此不成立。边界：一般实例的居留性仍未证（B1／B7）；B2、一般 Lemma 3.7、义务 4 不变。

**第二百一十九批（`DriverPortalAll`）**：把第 217 批的否定推广到整个驱动。`σGG_not_mem_F` 机检辐条值全在 `{4,5,6}`、与 `roundData.F = {0,1,3}` 不交；`no_StepDataP_all` 对任意被跟踪边 `e`、任意 `F₁`、任意轮 `(b, r)` 给出 `StepDataP → False`（`heσ` 把 `σ(src e)` 放进 `F₁`，`hsub` 把 `F₁` 压回 `{0,1,3}`）。对照第 214 批 `stepGGT` 与第 218 批 `demoP`：空性专属于该驱动的轮末森林与冻结辐条，不是接口的一般不可满足。边界：B1／B7、B2、一般 Lemma 3.7、义务 4 不变。

**第二百二十批（`StepPVacuous`）**：给出门户接口的空真边界。`StepDataP.supported`：投影有效（`pE ≤ w(e)`）时，`D.conn` 的阈值 `max (w e) (pE)` 塌到 `w(e)`，经 `hsub` 抬到父森林即得 `supported G F e`；`DriverCall.supported_of_stepsP`：驱动层逐边版，`¬supported` 分支在此前提组下不可达。`pE_GC_two`（`pE GC σC 2 = 1 ≤ 5`）与 `demoP_supported_by_interface` 把第 218 批 `demoP` 走一遍接口，与直接走道证明吻合。与第 129 批同一现象：真实触发只可能在 `pE > w(e)`。边界：B1／B7、B2、一般 Lemma 3.7、义务 4 不变。

**第二百二十一批（`StepPSharp`）**：把第 220 批的临界推到底。`StepDataP.pE_lt_weight`：`StepDataP` + 子森林落在槽位森林内 ⟹ `pE < w(e)`（若 `w ≤ pE`，`D.conn` 阈值塌到 `pE`，经 `hFs` 得 `prefFind` 第四条析取，与 `D.hpref` 矛盾——连 `pE = w(e)` 都不可能）；`DriverCall.pE_lt_of_stepsP` 为驱动层逐边版；`demoP_pE_lt` 校验 `demoP` 满足必要条件（`1 < 5`）。边界：`F₁ ⊆ H.forest b r` 是显式假设（模型未强制）；B1／B7、B2、一般 Lemma 3.7、义务 4 不变。

**第二百二十二批**（`StepPWitness`）：把 `StepDataP` 的非空真推到投影无效一侧——`GQ` 上 `pE GQ σQ 0 = 10 > w(e0) = 5`，双轮历史 `QH`（槽位 `(0,0)` 空森林、其余 `{1,2,3}`）给出 `demoQ : StepDataP`；`belowLe GQ {1,2,3} 5 = {3}`（只含子返回轻边 `e3`）跨越端点不变割 `{0,2,3} | {1}`，故 `demoQ_unsupp` 与 `demoQ_badFor`（经接口触发历史级 `badFor`）均为真——第 219 批的 `no_StepDataP_all`（负）、第 218 批的 `demoP`（有效投影侧正）与本批 `demoQ`（无效投影侧正）合起来覆盖 `StepDataP` 的完整边界；一般引理 `belowLe_empty_gen`、`conn_of_endpoints_mem` 同批入库。

**第二百二十三批**（`StepPCompose`）：门户接口的合成法则——`StepDataP.pE_gt_of_unsupp`（`¬supported` ⟹ `pE > w`，第 220 批的逆否）与 `StepDataP.unsupp_false_of_hFs`（再加 `F₁ ⊆ H.forest b r` ⟹ False：第 221 批 `pE < w` 与 `pE > w` 对撞，`badFor` 分支被 `hFs` 排除），驱动层 `DriverCall.pE_gt_of_stepsP`／`DriverCall.unsupp_false_of_stepsP_hFs` 逐边版；第 222 批 `demoQ` 经接口复证 `5 < 10`（`demoQ_pE_gt_by_interface`）且恰在 `hFs` 失效侧（`demoQ_not_hFs`）。`StepDataP` 图景至此闭合：有效投影 ⟹ 支持；`hFs` 下不支持 ⟹ 矛盾；无 `hFs` 时不支持可实现。

**第二百二十四批**（`StepPSynthesis`）：门户接口的最终合成——`StepDataP.supported_of_hFs`（`hFs` ⟹ `supported`：第 221 批 `pE < w` 接第 220 批）及其驱动层逐边版；`StepPBoundary` 打包边界见证（`exists_supported`／`exists_unsupp`／`exists_badFor`／`boundary_sharp`：`StepDataP` 的支持与不支持两侧同时可居留，`badFor` 可经接口触发）。第 218–224 批的 `StepDataP` 系列至此闭合，一般实例存在性（B1／B7）仍是显式假设。

**第二百二十五批**（`StepPNecessity`）：`hFs` 充分但不必要——`GC` 上 `demoP` 的槽位 `(0,0)` 森林为空（`HC_not_hFs`）而边仍被支持（`demoP_supported_no_hFs`），打包为 `exists_supported_no_hFs`；`hFs_independent` 机检支持／不支持两侧见证的 `hFs` 都失效，支持状态与 `hFs` 相互独立。`hFs` 的角色最终澄清为「把接口压回有效投影侧」的附加假设；剩余开放问题收紧为「存在满足 `hFs` 的 `StepDataP` 见证」（对应论文递归的子返回合入时刻，B1／B7）。

**第二百二十六批**（`ConnThreshold`）：把 218–225 批反复手写的阈值重写收成具名工具——森林单调 `conn_belowLe_subset`、插入公式 `belowLe_insert` 及 `conn_belowLe_insert`／`conn_belowLe_insert_ends`、低阈值连通 ⟹ 支持 `supported_of_conn_belowLe`、空森林只连自反 `conn_belowLe_empty_iff`（阈值单调复用 `conn_belowLe_mono`）。为 B1 的返回边集连通组装备好图论基础。

**第 227 批（StepPHFs）**：新增根级判据 `conn_iff_mem_of_step_closed`（沿路上每边两端同进同出某点集则连通性保持），并在 4 点图 GZ 上构造 `demoZ : StepDataP (G := GZ) HZ 0 FZ FZ 0 0`，满足 `hFs`（`FZ ⊆ HZ.forest 0 0`）且其边被支持（`demoZ_supported`），`exists_hFs` 因此肯定回答第 225 批的开放问题：`hFs` 不必与"边被支持"冲突。

**第 228 批（CutCharacterization）**：支持性的割刻画成立——`supported_iff_no_cut`（被支持 ⇔ 无阈值割证书），逆向由可达集构造（`exists_cut_of_not_supported`）；两个见证互证：`demoZ_no_cut`（无割、被支持）与 `demoQ_cut_explicit`（`S = {0,2,3}` 的割，反推 `demoQ_unsupp_by_cut`）。

**第 229 批（SupportCalc）**：支持性演算——森林单调（`supported_mono_forest`）、平行边迁移（`supported_of_parallel`）、空森林判据（`supported_empty_iff`）、不支持的割刻画（`not_supported_iff_exists_cut`）；接口侧 `StepDataP.hconn_mono`（返回连通弱化）与 `StepDataP.no_cut_of_hFs`（`hFs` 下无割证书）。

**第 230 批（StepPCSharp）**：`hFs` 在 GZ 见证上把返回集钉死——`demoZ_C_forced`（任何满足 `hFs` 的 `StepDataP` 都有 `C = {e0}`）与 `no_alt_C`（无 `C = {e1}` 的替代见证）；如实报告该见证上 `C` 无自由度。

**第 231 批（StepPFlex）**：230 批的钉死是 GZ 的权重巧合——`GY`（`e3` 权 3）上同一历史、同一被跟踪边的 `C = {e0}/{e1}/{e2}` 三个 `StepDataP` 都满足 `hFs`（`three_C`、`exists_hFs_C_ne_self`、`weight_tuning_opens_C`）。

**第232批（StepPAnyC，157 行）**：GY 上返回集的完全刻画。`Y_hCσ_any`（任意边两个 spoke 端点 ∈ FY 且权 ≤ max）、`Y_hconn_any`（任意非空 C 的门户连通，C 中任取一元素一步到位）、`demoYC`（任意非空 C 的显式 StepDataP）、`Y_C_ne_empty`（任何 StepDataP 的 C 非空，否则 π(0)=π(1) 与 2≠3 矛盾）、`Y_C_characterization`（C 非空 ⟺ 存在返回 C 的 StepDataP）、`fifteen_C`（可实现 C 恰 2⁴−1=15 个）、`demoYC_singletons`（单点情形与 231 批一致）全部经 `#print axioms` 审计，仅 propext/Classical.choice/Quot.sound。与 230 批 GZ 的单一 `{e0}` 对照：钉死源自 e3 权值，非结构约束。

**第233批（StepPReturn，327 行）**：返回集接口的两条一般规则。`StepDataP.mono_C`（`F₁` 内单调扩张，`conn_belowLe_subset` 抬升连通）、`IsMSFOf.self_of_forest`（森林是其自身的 MSF，`IsForest.bridge` 反证）、`StepDataP.ofMSF`（返回子实例 `S` 的 MSF ⟹ 门户连通，用 `IsMSFOf.below_span`）。GY 应用：`msf_pair_single`（`{1}` 是严格子实例 `{1,2}` 的 MSF；同权 1、`T′` 非空故权 ≥ 1）、`exists_strict_child`（`T ⊊ S` 见证）、`demoY1_MSF_C`（MSF 路线重推 231 批见证）、`demoYC_mono_12`（`mono_C` 复现 232 批 `{1,2}`）。全部经 `#print axioms` 审计，仅 propext/Classical.choice/Quot.sound。

**第234批（StepPCatalog，135 行）**：统一谓词 `Feasible`（`∃ D : StepDataP …, D.C = C`）。`feasible_of_step`、`feasible_mono`（`mono_C` 谓词形式）；清单：`feasible_GY`（⟺ 非空，232 批）、`feasible_GZ`（⟺ `{e0}`，230 批 + 227 批）、`feasible_GY_card = 15`、`feasible_GZ_card = 1`、`catalog_summary`、`feasible_GY_mono`（231 批 `{e1}` → `{e1,e2}`）。全部经 `#print axioms` 审计，仅 propext/Classical.choice/Quot.sound。

**第235批（StepPPin，160 行）**：钉死的一般判据 `StepDataP.C_eq_singleton_of_unique`（`StepSpokeOK` 可行集唯一 + 门户相异 ⟹ `C = {f₀}`），辅以 `portals_eq_of_C_eq_empty`、`C_nonempty_of_portals_ne`。GZ 侧 `GZ_spoke_unique` + `demoZ_C_eq_of_spoke_unique`（重证 230 批），GY 侧 `GY_spoke_not_unique`（`e1`、`e2` 同时合格）+ `Y_C_ne_empty_via_pin` + `pin_sharp`。全部经 `#print axioms` 审计，仅 propext/Classical.choice/Quot.sound。

**第236批（StepPMSFSharp，83 行）**：`ofMSF` 的边界——MSF 路线充分非必要。`msf_route_forest`（`IsMSFOf` 前提含森林）、`pair_not_forest`（GY 上 `{e1,e2}` 是平行门户像，违反 `IsForest.bridge`）、`no_msf_of_pair`、`pair_feasible`（接口可实现）、`msf_route_sharp`（并存）。全部经 `#print axioms` 审计，仅 propext/Classical.choice/Quot.sound。

## 一句话结论

**§2/§3 的图论地基与计数骨架逐字或加强地机检通过；§3.6–§3.7 的显示层在 `CallOut` 假设下闭合，层模型「各层规模之和」的线性已机检到论文自己的逐调用计数（`LevelLinear.lean` + `LevelWork.lean`，无统一常数、无边减半、无 `htd`）；第一百一十四批进一步把该层的两项逐调用数值界（§3.5 估计、p.24 输入计数）从驱动数据推出（`PerCallCount.lean`：逐调用版非空真，链级版带 `htd` 识别）；第一百一十五批把 §3.4 的 Lemma 3.10/3.11 搬到**实例口径**（`InstanceHistory.lean`，`m=|E₀|`、`n=|P|`，合成 `exists_schedule_lostOn_paper`）并把 `EvidenceOn` 的 `hc`／`agree`／`hlost` 变成定理（`DriverEvidence.lean`），只剩「调用自己的调度是好的」（B6：与供给耦合的联合选择）与 Lemma 3.7 的逐边 `edge_ok` 两条前提（第一百一十六批又证明该接口连同 `hsupply` 在具体图上可满足，`DriverWitness.callPar`；第一百一十七批把停机接口的 `4/3` 显示补成机检命题 `StopFourThirds.mst_main_stop_three_fourths`；第一百一十八批又证明「好调度」前提在小实例上自动成立，并在 `t=2` 的真实驱动上把 §3.5 整条链跑到「只剩 `edge_ok`」；第一百一十九批再把 `edge_ok` 化成 Lemma 3.7 的 `bad` 形式 `errOf_truth_iff`／`card_U_le_number_bound_of_badFor`；第一百二十批证明平行边见证的每条边都被支持，从而 `EvidenceOn` 在该调用上**无前提居留**、`U=∅`，数值界平凡；第一百二十一批证明 `t=1` 时逐边前提按定义自明（`History.badFor_one`），并把一般 `t` 的 `hbad` 合成到每条边一条 `ProcChain`，其中 `hcons`/`hspoke` 已由驱动接口给出；第一百二十二批再把链收紧到实例边、由批次冻结推出 `hfroz`，逐边前提只剩算法义务 `hproj`/`hret`/`hsub`/`hmsf`/`hlift`/`hσS`、根识别与 `hchild`；第一百二十三批证明该链接口要求每层孩子森林非空、因而只表示无休止投影的链，与论文的有限链不同构（B7），并把整条驱动形态接成 §3.5 界的单一入口；第一百二十四批改为一层数据的 `StepData`（驱动路线不再需要链），并证明「孩子支持」前提 `hchild` 是冗余的（它已被 `hlift` 编码），过程侧只剩逐边一层的算法数据；第一百二十五批把其中唯一「由状态决定」的 `hproj` 也推出（投影判据：辐条关联 + 门户相异 + 辐条不重于边 + 不支持 ⟹ `project`）；第一百二十六批再把 `hσS` 推出（辐条取自本轮批次，批次 ⊆ 子实例即可），逐边义务只剩算法数据 `hret`/`hsub`/`S`/`es`/子实例 `hmsf`/`hlift` 与几何三条；第一百二十七批证明 `hret`／`hsub` 对前缀森林自动成立（`nextForest`，`forestUpTo_mono`），逐边义务只剩关于该具体森林的 `hmsf`／`hlift` 与 `S`／`es`；第一百二十八批把「辐条不重于 `e`」化为选择集成员（`history_spoke_weight_le_of_mem`），第一百二十九批再**更正**：轻辐条＋子实例支持＋不支持三者互斥（`supported_of_light_and_child`），故第 126–128 批把 `hproj` 由轻辐条推出的封装在 `¬supported` 分支**空真**，`hproj` 仍是算法义务前提——非空路线是第 125 批 `badFor_of_stepObligations` 与第 124 批 `StepData`；第一百三十批把 B8 变成反例定理：`NoReturn.callNoRet_unsupported_not_bad` 说明一致历史＋未支持＋`hproj` 仍不 `badFor`，因为模型没有子返回的并入，`StepData` 的返回字段不可省；第一百三十一批再给出配对的最小修复 `ReturnFix.aug_verdict`：只把子返回的连接并入后一轮森林，同一条边就成为 `badFor`；第一百三十二批把此前作为前提的空真条件逐族机检（`VacAudit`）；第一百三十三批机检 `StepData` 的 `hmsf`／`hlift` 在一般分支可满足，并给出 `badFor` 非空真的完整见证（`GeneralBranch`）；第一百三十六批把子实例重建为门户图（`portalGraph`，提升 ⟺ 门户图阈值连通，B7 的图级闭合）；第一百三十七批消除 B6（好调度与供给的联合选择）——围绕好调度构造调用，并在批次见证上调用的 `EvidenceOn` 无前提成立、§3.5 计数完整落地（`JointChoice`）；第一百三十八批机检门户图口径与父图口径 MSF 的**不可互推**（两个方向的反例）并给出不动点条件下的充分迁移定理（`PortalMSF`）；第一百三十九批再证明该不动点条件在无自环图上**只能以 `S = ∅` 成立**（`PortalFixed`），并给出允许自环时的可满足性见证；第一百四十批把 §4 显示改成前提可满足的**停机形式**（`ContractDisplayStop`：有界激活 + `hstop`，MSF／权重望远镜／4/3 界／逐层四分之一四件齐全，`DisplayStopDemo` 在单顶点实例上非空真；第一百四十一批再把停机显示的逐层激活由**实例连通性**推出（`ActivationBd`：`contractDisplay_stop_conn` 只余 `hconn`／`hc`／`hstop`，并在 `StopWitness.G4` 上以推导替代手工 `stop_hact`；第一百四十二批再把双相非退化前提压到**第一相**（`MinDepth`：`compCountOn_le_of_subset` 分量单调性 + `hc_of_phase1`）；第一百四十三批把停机条件换成**无余边层**（`NoEdgeStop`：无边实例的空集无条件即 MSF，`hstop` 由 `hnoE` 替换，四件套照旧，`G4` 上两相森林已连通故 `lvlE 1 = ∅`）；第一百四十四批再把两条停机接口并为**析取**（`StopOr`：`|V_D| ≤ 1 ∨ lvlE D = ∅`，两支各有只属自己的见证——无边两点图只走第二支、`G4` 只走第一支））））；第一百四十五批再把顶层接口推到**无停机前提**（`StopMain`：`mst_main_any` 只余有界激活 `hact`，底由 `exists_isMSFOf` 产出，`mst_main_stop_bottom` 参数化任意底）；第一百四十六批再把**整个四件套显示**搬到任意底／产出底的形式（`DisplayBottom`：`contractDisplay_bottom`／`_exists`／`_conn`，停机前提彻底消失，只余 `hPE`／`hP`／有界激活或连通性+第一相非退化）；第一百四十七批把论文真正的底补上——第一相跨连时的 `phaseChain 1` 本身即该层 MSF（`PhaseOneMsf`：跨连森林必有 `|P|−1` 条边，链与安全引理给出的 MSF 边数相等故相等；`tower_msf_of_phase1_span`／`mst_main_phase1_span` 以该链为底，`hspan` 与 `hnext` 互为对偶、同列过程义务）；第一百四十八批再让塔**自选停机深度**（`PhaseStopFind`：跨连 ⟺ 分量数 1 及其补形，`D = Nat.find` 取首个跨连层、下方各层由 `Nat.find_min` 得 `hnext` 从而激活可推，`mst_main_phase1_find` 与四件套 `contractDisplay_phase1_find` 只余「存在跨连层」一条过程前提）；第一百四十九批再把该前提**证出**（`Termination`：不跨连 ⟹ `hnext` ⟹ 激活可推 ⟹ 四分之一 + `|P| ≤ 4^D` ⟹ `|lvlVerts D| ≤ 1` ⟹ 平凡跨连，故 `spans_phaseChain_exists`；取 `D = Nat.log 4 |P| + 1` 得 `mst_main_terminate`／`contractDisplay_terminate`，仅余 `hPE`／`hP`／连通性，与第 113 批无条件结论吻合）；第一百五十批再把停机深度**界定**在 `log₄|P|+1` 内并把计数界一并去前提（`TerminateCount`：`spans_phaseChain_exists_le`、`stopData`（MSF + `3·work ≤ 4|P|+3D|E₀|`）、`termination_package` 六件套），§4 陈述层不再有任何过程前提（计数仍为 `totalWork` 模型，B2 不变）；第一百五十一批进一步把答案的边数钉成**恰好** `|P|−1`（`SpanningTree`：`conn_of_spanningForest` 迁移连通性，`card_eq_card_sub_one_of_isMSFOf_conn` 表明连通实例上 MSF 即生成树，`4/3` 成为即时不等式）；第一百五十二批把这三条收成算法对象（`Algorithm`：`stopIndex`／`answerMST`，规格 `IsMSFOf`＋恰 `|P|−1` 边＋`4/3`，前提仅连通性，`G4` 上求值 3 条边）；第一百五十三批把 `StepData` 的子 MSF 换成「子返回的门户连通＋辐条归属」（`PortalChild`：`conn_of_childReturn`／`StepDataP`／`DriverCall` 三条包装，`GC` 上见证），作为另一种充分接口，B1/B7 的父方口径仍未闭合；第一百五十四批把算法对象的规格补上工作量（`3·totalWork ≤ 4|P| + 3(log₄|P|+1)|E₀|`，`AlgorithmWork`）与对数深度（`4^stopIndex ≤ |P|`），但 `totalWork` 仍是触碰计数模型（B2）；第一百五十五批把 §4 的答案机检成一个真正的 §3.6 根调用（`RootCall`：MSF 支持整个实例，`U = ∅`、`drop = E₀\F`、零子调用，`CallOut` 全部字段成定理，引理 1.2 在误差 0 处成立），但该记录只用 `drop` 吸收受支持边——B1 的分歧仍限定在子层；第一百五十六批再在 `G4` 上把停机深度钉成**恰好 1**（`DepthOne`：第 0 层不跨连、第 1 层跨连，`Algorithm` 补 `stopIndex_eq_iff`／`stopIndex_le_of_spans`，答案即第 1 层塔、收缩实例恰 1 顶点），说明递归在见证上真的走了一层收缩；第一百五十七批把 §4 的核心陈述一次性地写成 `P = E₀ = univ` 上的七合一定理（`mst_theorem_1_1`，前提仅 `[Nonempty V]` 与连通性，并含「与每个 MSF 同权」故答案即经典 MST 权重；`answerMST_wsum_eq`／`exists_kruskal_msf` 为桥），「线性时间」仍严格指 `totalWork` 触碰计数（B2）；第一百五十八批把逐边过程义务里的「子返回提升」降为「子实例在阈值上连通两门户」（`StepsConn`：`ofPortalConn`／`portalConn` 互推 + 三条驱动级包装），与论文「子调用返回连接」表述一致，父方 `hmsf` 与几何 `hsp` 仍是前提；第一百五十九批再把该几何前提压缩成单一阈值条件 `hσw`（`StepsConnW`：集合归属两半由 `hσS` 自动给出）；第一百六十批再把该七合一包装在 `G4` 上逐条求值（`Theorem11G4`：3 条边、`stopIndex ≤ 2`、`4^stopIndex ≤ 4`、`3·totalWork ≤ 34`）；第一百六十一批补上「任意两个 MSF 等权」（`MsfUnique`：相对/绝对一致，MST 权重良定义，`answerMST` 与任意 MSF 同权）；第一百六十二批再把 headline 落到 §2 的绝对谓词（`Theorem11Abs`：`answerMST_isMSF`／`isSpanningForest`／`le_wsum`／`eq_kruskal`／`card_abs`）；第一百六十三批把 §3.2 的门户计数接到真实批量对象上（`PortalProv`：满配额 `Sv` 满足 `portal_bound` 的规模前提，覆盖与 `r·|P| ≤ 2n` 成立，并经 `exists_cnd` 得候选辐条）；第一百六十四批再把 `SpokeSpec` 从覆盖构造出来（`SpokeProv`：Lemma 3.2 的两条计数、辐条规格与逐边二分同时成立，后者不再把 `SpokeSpec` 当输入）；第一百六十五批把门户界落到真实选择 `selAt` 上并接上 §3.6 的层顶点衰减（`PortalSel`：`|D| ≤ kn`、`8t³·|P| ≤ 2n`、`t²·t·|P| ≤ n/4`，均无条件，`G4`、`t=1` 见证）；第一百六十六批证明 Lemma 3.2 的最后一条非算法前提**可满足**：沿 `wkey = (权重, 下标)` 字典序构造 `weightOrder`，在该序下 `OrderedByWeight` 成立、`wOrd` 与环境序重合，任意带权图都有这样的边序（`WeightOrder.lean`；环境序仍由建模者选定，未删 `hw`）；第一百六十七批把 Lemma 3.2 整体落到真实选择 `selAt` 上（`Lemma32Sel`：计数、逐边二择一一并去 `BatchSpec`，`D := Dcl sel` 吸收 `hDec`，`G4` 实例化见证）；第一百六十八批机检 §3.2 的辐条更新（`SpokeUpd`：新旧取轻、`p(e)` 单调不增、二择一第二支随更新仍成立）；第一百六十九批补上 Lemma 3.3 搜索所依赖的选择序列结构（`SelProp`：排序、截断单调、代表数不足时全取、精确大小 `min k |repsAt|`）；第一百七十批把二分的比较主轴机检出来（`SelPivot`：第 k 轻代表、被选 ⟺ 轻于主轴、主轴秩恰为 k）；第一百七十一批把 Claim 3.12 与 Lemma 3.10 合流，得到抽样集大小的显式界（`SamplingCount`：合法历史族上 `|S| ≤ 2t(L+2)`，`L = t²(2√(2mn)+4√(m(n−1)))`）；第一百七十二批把「驱动历史在计数域内」补成定理（`DriverLegal`：`LegalOn ⇒ Legal`，驱动调用的历史族满足该抽样界）；第一百七十三批把 §3.2 的辐条更新迭代成沿候选表的折叠（`SpokeFold`：关联保持、不重于初始辐条与任一候选、全候选不轻时权重冻结）；第一百七十四批补上冻结批次的折叠幂等（`SpokeIdem`：同表更新两次 = 一次，常值表/常值下标族的整表折叠 = 单次更新）；第一百七十五批再把折叠接到真实驱动上（`DriverFold`：块内批次冻结 ⟹ 该块候选表/历史辐条的折叠 = 单次更新，`t=2` 见证运行）；第一百七十六批机检 Kruskal 前缀的生成森林三件（`KruskalSpan`：`isSpanningForestOf_K`／`isSpanningForestOf_preF`，`StepData.hmsf` 只剩权重最小性）；第一百七十七批把最小性补上（`KruskalMsfOf`：相对 Kruskal 不变量与 `isMSFOf_K`，排序扫描的输出即所扫边集——含全边集——的 MSF，`StepData.hmsf` 的谓词形状现在可计算地成立，未写的只是驱动里 `F₁`／`S`／`hlift` 的联合产出）；第一百七十八批把逐轮扫描拼起来（`KruskalBanded`：`Sorted.append` + `flatMap_range`，分带假设下 `preF sc k` 即前 k 轮所扫边集的 MSF）；第一百七十九批再把分带换成论文的阈值窗口（`KruskalThreshold`：`hband_of_threshold`，`isMSFOf_preF_threshold`）；第一百八十批把 Algorithm 1 的轮更新落成跨带续扫（`KruskalRound`：`roundUpdate_MSFOf`／`roundUpdate_threshold`，`F ← MSF(G[F ∪ D])` 以「从 F 起续扫 D」实现）；第一百八十一批证明 Kruskal 输出权重与排序取舍无关（`KruskalUnique`：`K_wsum_eq_of_sorted`，同一边集的两张排序列表输出同权）；第一百八十二批把 §3.3 的证书接上扫描（`KruskalCertify`：`K_supported_of_mem`／`preF_supported_of_scanned`／`batch_supported_of_round`，已扫边不被 `U` 记）；第一百八十三批取补为记账（`KruskalUnsupp`：`unsupp_subset_compl`、`card_unsupp_le`，扫完全部边 `U = ∅`）；第一百八十四批补上轮更新的支撑集事实（`KruskalRoundSup`：`roundUpdate_subset`、`roundUpdate_spanning`，新森林只动 `F ∪ D` 且是 `G[F ∪ D]` 的生成森林）；第一百八十五批证明 Kruskal 输出在全图上 `U = ∅`（`KruskalRoot`：`kruskal_self_certifying`、`exists_msf_unsupp_empty`），根调用证书不再需要假设；第一百八十六批证明扫描幂等（`KruskalIdem`：`K_idem`、`preF_rescan`、`roundUpdate_idem`）；第一百八十七批证明已支持边吸收（`KruskalAbsorb`：`K_absorb`、`preF_absorb_of_subset`）；第一百八十八批把 Fact 2.5 补成等价（`KruskalBelow`：`IsMSFOf.below_span_iff`、`preF_supported_iff`）；第一百八十九批再补上轮更新的最小性（`KruskalUnion`：`IsMSFOf.of_union`、`roundUpdate_paper`，`F ← MSF(G[F ∪ D])` 在批次读法下结构与最优性齐备）；第一百九十批把逐轮更新串成端到端扫描过程（`KruskalProcess`：`scan_process`，扫完 ⟹ 全图 MSF 且 `U = ∅`，逐轮即 `F ← MSF(G[F ∪ D])`）；第一百九十一批把 `MSF(G[F ∪ D])` 与 `MSF(G[S ∪ D])` 的同权补成定理（`KruskalWeight`：`msf_weight_eq_of_union`、`terminal_msf_weight_eq`）；第一百九十二批把 §4 的 `answerMST` 与 §3 扫描终点、Kruskal 输出接成同权（`AnswerScan`：相对口径 `answerMST_wsum_eq_rel`、`answerMST_wsum_eq_scan`、`scan_wsum_eq_kruskal`）；第一百九十三批把驱动侧的真实轮次 `scanOfSlot` 接到扫描过程上（`ScanBridge`：`scanOfSlot_process`，`hround`/`hband`/覆盖三项全由调度槽结构给出）；第一百九十四批再构造出单调调度使该过程可达（`RankSlot`：按严格轻边数排名作槽，`exists_scanOfSlot_process`）；第一百九十五批再把「环境序与权重相容」这一建模前提在规范权序下消成定理（`CanonOrder`：`canon_hord`，`exists_answer_eq_scan` 以一份调度同时给出扫描过程三项与 §4 答案同权）；第一百九十六批再把挑槽规则换成论文形状的阈值窗口（`WindowSlot`：`windowSlot_mono` 无需窗口单调，`exists_window_process` 只需 `t ≥ 1`、不再要求 `t² > |E|`）；第一百九十七批再把窗口扫描的输出形状接上生成树（`ScanTree`：连通实例上终点森林恰 `|P|−1` 条边、`U = ∅` 且与 §4 答案同权，`window_scan_full` 一次四件）；第一百九十八批再把「本实例的边各读一遍」机检成集合论命题（`ScanOnce`：`scan_reads_total` 长度和 = `|E₀|`，`scannedUpTo_card_scanOfSlot` 不同边数 = `|E₀|`）；第一百九十九批再把窗口上界写成论文的几何序列（`GeomWindow`：`geomHi_mono`、`geomHi_cov`，几何窗口 + 权重上界下四件套全给，`geom_window_full`）；第二百批把 `StepData.hmsf` 的用点缩到 `SpansBelow`（`PortalClaim`：`claim_3_6_spans`，并给出门户图阈值连通前提版 `claim_3_6_of_portalConn`，在 `stepW` 见证上非空洞）；第二百零一批补 `SpansBelow` 的传递与子集等价（`SpanTransport`：`spansBelow_iff_of_subset`），并把「不支持 ⟹ `w(e) < p(e)`」弱化到 `SpansBelow` 前提（`pE_gt_of_unsupp_spans`，在 `stepW` 上非空洞）；第二百零二批把子返回路径钉到子森林内部（`ChildReturn`：`liftsLe_of_childMSF` 给出 `es ⊆ T` 的提升，`claim_3_6_childMSF` 由子方 MSF 直接给出 Claim 3.6，`GW` 上非空洞）；第二百零三批把「某个窗口扫到 ≥ `|E|/t²` 条边」的鸽笼计数机检成定理（`WindowCount`：`exists_dense_fiber`／`exists_dense_window`，`G4` 上两轮示例）；第二百零四批把该计数换成论文形状的阈值窗口槽与最大值形式（`WindowMax`：`exists_dense_windowSlot`、`card_le_sq_mul_sup`，即某轮最忙 `m_i ≥ m/t²`）；第二百零五批把子证书接成递归触发器（`ChildTrigger`：`supported_of_childConn` 由门户连通闭合父边，`not_childConn_of_unsupp` 给出「不支持 ⟹ 子实例不连通」，`pE_gt_of_unsupp_of_childConn` 给投影无效分支）；第二百零六批补上该触发器的机检见证（`ChildTriggerDemo`：自环集不连通不同顶点，`GLoop` 上「不支持 ∧ 子实例不连通」同真，`demo_trigger`）；第二百零七批把提升链从子证书构造出来（`ChildConnW`：`liftsLe_of_childConnW` 给出 `∃ es ⊆ T` 的 `LiftsLe` 链——取 `θ = w(e)` 即 `StepData.hlift` 的候选数据，`claim_3_6_childConnW` 为 Claim 3.6 的 `SpansBelow` 版，`supported_of_childConnW`／`not_childConn_of_unsuppW` 把第 205 批的全局辐条界放宽为逐 `S` 界；正反见证 `ChildConnWDemo`）；第二百零八批把第 207 批的链装进结构（`StepChild`：`StepData.ofChildConn`／`ofChildConnNoMSF` 用子方 MSF + 门户连通 + 逐 `S` 辐条界产出 `es`／`hlift`，`ChildCerts` 打包逐边孩子证书，`card_U_le_number_bound_of_childCerts` 让 §3.5 界只吃孩子证书）；第二百零九批把组装收口（`ChildObligations`：`badFor_of_childObligations_geom` 让每边只余几何三条 + `hBS` + `hmsf`（关于 `nextForest`）+ 孩子证书，`EvidenceOn` 与数值界随之落地；`hconn`/`hmsf` 仍是前提）；第二百一十批审计第 209 批的 `_geom` 前提组（`ChildAudit`：前提推出每边 `supported`、`U = ∅`，故 `_geom` 端到端封装在自身 `¬supported` 分支空真；非空路线是 `badFor_of_childObligations`，`hproj` 仍为算法义务）；第二百一十一批补齐非空路线（`ChildRoute`：`badFor_of_childObligations_next` 让 `hret`/`hsub`/`hσS`/`es`/`hlift` 全导出、`hproj` 照给，`EvidenceOn` 与数值界配套；`hconn`/`hmsf` 仍是前提）；第二百一十二批把孩子证书的辐条界从全 `S` 收紧到子方 MSF 边（`ChildConnT`：`liftsLe_of_childConnT`／`StepData.ofChildConnT`；`ChildConnTDemo` 在一般分支见证上非空真：`hspokeW_fails_W` 证全 `S` 界为假、`stepWT_badFor` 证组装仍给 `badFor`）；第二百一十三批把该削弱接到驱动层（`ChildRouteT`：`badFor_of_childObligationsT_next` 与第 211 批结论相同、孩子证书只压在 `T` 上，`hspT_of_hspokeW` 说明 211 是 `T = S` 特例）；第二百一十四批在真实驱动 `callGG` 上把第 213 批逐 `T` 接口的每项前提兑现为证明（`hT0GG`／`hconnGG`／`hspT0GG`／`hσS0`），`hspokeS_fails_GG` 证全 `S` 界在该驱动上为假、`stepGGT_badFor` 非空真，一般实例的「子调用返回」仍未建模（B1 其余）；第二百一十五批刻画该返回链的形状：端口 `2 ≠ 3` ⇒ 链非空、边全为 `0`（`stepGGT_es_shape`），并明式构造 `LiftsLe ... [0]`（`liftsLeGG_explicit`）；第二百一十六批把 `LiftsLe.conn` 作用到两条返回链上（阈值边集 `{0,4}`，`liftsLeGG_conn`／`stepGGT_lift_conn` 给出同一走道）；第二百一十七批在 `callGG` 上求值门户侧主引理（`connReturnGG`），并机检同一位置 `StepDataP` 不可存在（`no_StepDataP_GG`）、与父方 `StepData` 实例真值分离；第二百一十八批把 `StepDataP` 从「在某驱动上不真」推进到「可居留」（`demoP`：见证图 `GC` 上单轮历史 `HC`，`C={3}`；同处 `e=2` 已支持、`badFor` 触发不成立）；第二百一十九批把 `StepDataP` 在 `callGG` 上的不真推广为全称空性（`no_StepDataP_all`：任意边／轮／`F₁`），与第 218 批 `demoP` 的可居留性和第 214 批父方 `stepGGT` 形成三向对照；第二百二十批给出门户接口的空真边界（`StepDataP.supported`：`pE ≤ w(e)` ⟹ `supported`，`DriverCall.supported_of_stepsP` 的 `¬supported` 分支不可达；`GC` 上 `demoP` 经接口复证 `supported`）；第二百二十一批证明门户接口的尖锐临界（`StepDataP` + 子森林在槽位森林内 ⟹ `pE < w(e)`，`pE = w(e)` 也不可能；`DriverCall.pE_lt_of_stepsP` 驱动层逐边版）；第二百二十二批给出投影无效一侧的非空真见证（`demoQ`：`pE > w(e)` 时 `StepDataP` 可居留而 `e` 不被支持，`demoQ_badFor` 经接口触发 `badFor`）；第二百二十三批把门户接口的两种失效形态合成一般定理（`¬supported` ⟹ `pE > w`；加子森林包含即矛盾），并在 `demoQ` 上复证；第二百二十四批把接口收拢为合成（`hFs` ⟹ 支持）并打包两侧边界见证；第二百二十五批证明 `hFs` 充分但不必要（两侧见证都违反 `hFs`，`hFs_independent`）；第二百二十六批把 `belowLe` 阈值连通的重写收成具名工具（森林单调、插入公式、低阈值支持）；第232批在 GY 上完成返回集完全刻画（`Y_C_characterization`：C 非空 ⟺ 存在 StepDataP；`fifteen_C` 机检 15 个非空子集全部可实现），说明 230 批的钉死是权值巧合；第233批给出返回集两条一般规则（`mono_C` 单调扩张、`ofMSF` 由子实例 MSF 产出门户连通，附 GY 严格子实例 `T ⊊ S` 见证）；第234批用 `Feasible` 收口：同一接口下 GZ 恰 1 种、GY 恰 15 种可实现返回集（机检计数）；第235批提炼出钉死的一般判据（辐条可行集唯一 ⟹ 返回集 = `{f₀}`），GZ 适用、GY 不适用（`pin_sharp`）；第236批机检 MSF 路线严格弱于接口（GY 上 `{e1,e2}` 可实现但无 MSF 见证，`msf_route_sharp`）；第237批把钉死追到 `hret` 上：`t=2, r=0` 时返回森林被迫落在后续槽位森林内（`Z_hFs_at_first_slot`），首槽无需 `hFs` 即 `C = {e0}`（`Z_pinned_at_first_slot`）；末槽 `hret` 空真，GZ 上与 GY 一样放开到 15 种（`Z_C_characterization`／`Z_card_15`），`Z_contrast` 两槽对照——差别不在门户图而在此前提；第238批把两侧机制写成一般形式：末槽构造器 `StepDataP.ofLastSlot`（`t=n+1` 时 `hret` 空真）与首槽必然包含 `StepDataP.subset_next_of_first`（`t=n+2` 时 `F₁ ⊆ H.forest b 1`），237 批的 `demoZC` 与 `Z_hFs_at_first_slot` 分别是其特例（`demoZC_via_last`／`Z_hFs_via_general`）；第239批显示这整条返回集自由度对判决无影响：两图都有 `pE = 1 ≤ 5 = w(e0)`，故任意槽位、任意森林的 `StepDataP` 都推出 `supported`（`Y_supported_of_step`／`Z_supported_of_step`），`¬supported` 与接口不可共存（`Y_no_unsupp`／`Z_no_unsupp`，`witness_verdict_invariant`），非空一侧仍由第 222 批 `demoQ` 见证；第240批把 §3.3 的块内单调性抽成常备工具（`prefFind_mono`、`prefFind_mono_of_le`／`actOf_find_of_le`、`monoRow_pref`，并在 `HZ` 上求值），与 `Rounds.lean` 的 `monoRow_of_connImproves` 互补第241批把 Fact 2.2／2.3 逐字化（严格权重：`mem_of_cut_least`／`not_mem_of_cycle_heaviest`；并列时 `exists_msf_mem_of_cut_least` 退为「某个 MSF」），Fact 2.4 的上行早已在 `Contract.lean` 机检、下行投影当日仍缺（第242批以 `isMSFOf_cGraph_of_union` 补上）；；§4 的单步收缩与交换论证逐字通过（第 231 批另补：第 231 批（GY）证明返回集 `C` 有真实自由度。）（第 230 批另补：第 230 批给出 GZ 上 `C` 被钉死的锐性（`demoZ_C_forced`）。）（第 229 批另补：第 229 批把 228 批刻画做成演算规则并接回门户接口。）（第 228 批另补：第 228 批的 `supported_iff_no_cut` 把 227 批的单向判据补成完整刻画。）（第 227 批另补：本批的 `exists_hFs` 表明 `hFs` 与"边被支持"可同时成立。）；§4 的 4/3 塔的无界激活版前提不自洽（空洞，第 243 批已废除），但第 112–113 批给出两条可满足的正面定理：自选停止深度版（有界激活、`hstop` 由测度推出）与**无条件版**（以连通性取代激活，MSF + `|F| ≤ |P|−1` + `3|F| ≤ 4|P|` 全无条件）；基于测度的 `|P|/4^d` 账仍属有界激活版。** 因此可以说的仍是「可信，未确认」，不能说「论文经过形式化验证」。

## 第二百四十三批：整肃——废除以不成立命题为前提的定理

依「凡含不成立命题为前提者一律废除」的判决，不是加注而是**删除**（净 −817 行；备份 `/tmp/dlmst_abolish_bak/`）：

- **§4 无界激活族**（前提含 `hPE + 0<|P| + 无界 hact`，被 `activated_false_of_pos` 证伪）：`tower_sound`、`tower_small`、`tower_sound_conn`、`tower_sound_connOn`、`tower_small_conn`、`tower_terminates(_card)`、`tower_sound_child`、`tower_terminates_child`、`lvlVerts_card_le_one`（`Tower.lean`）；`contractDisplay(_log)`、`contractStrategyTower(_wf/_answer/_display)`、`contractOutOfTower(_answer/_splice/_rec)`、`ContractTree`、`treeOfBd(_fst/_answer/_splice/_wsum/_sound/_card_le)`、`treeOfLog(_sound/_card_le)`、`crossChild(_image/_card)`、`isMSFOf_crossChild`、`childAnswer_subset`、`contractOutOfTower_smallE`、`answer_card_le_sub_one`、`tower_terminates_log(_card/_root_conn)`、`tower_terminates_log_card_sub_one`（`ContractStrategy.lean`）；`mst_main`、`mst_main_weight`、`mst_main_log`、`mst_main_root_conn`（`Main.lean`）。
- **§3.6 空真封装**（几何/成员前提 ⟹ 全 `supported`，逐边 `¬supported` 不可达）：`badFor_of_geomObligations`、`evidenceOn_of_geomObligations`、`card_U_le_number_bound_of_geomObligations`（`SpokeInst.lean`）；`…_next` 三条（`ForestMono.lean`）；`…_selObligations` 三条（`SpokeLe.lean`）。
- **保留**：全部判决/反驳定理；可满足路线 `mst_main_stop`、`tower_sound_bd`、`tower_msf_of_stop(_card)`、`contractDisplay_stop*`、`DisplayBottom*`、`StopMain*`、`TowerUncond*`；计数引理（`three_mul_sum_lvlVerts_le`、`answer_card_le_third`、`tower_work_le`、`childAnswer_card_le_third` 等）；辐条/森林工具（`history_spoke_mem_B`、`history_spoke_weight_le_of_mem`、`nextForest`、`hret_nextForest`、`forestUpTo_mono` 等）。
- **机械调整**：`lvlVerts_card_le_one` 的证明内联进 `activated_false_of_pos`；`four_pow_mul_lvlVerts_le` 删除本就未用的 `0<|P|` 参数，前提 `hPE + hact` 可满足，同时服务于反驳与停止路线。
- **审计**：`Axioms.lean` 删除 55 条失效条目，全量重审 1965 条：1958 条依赖 `propext+Classical.choice+Quot.sound`、1 条 `propext+Quot.sound`、2 条仅 `propext`；0 `sorryAx`。umbrella 与 206 个模块逐文件 `lake env lean` 全通过。

## 第二百四十四批：森林子实例下 `StepData` 的返回对（`StepReturnOfForest.lean`）

- `StepData.ofForestReturn`：槽位/历史事实（`hcons`／`hproj`／`hfroz`／`hret`／`hsub`）+ 辐条关联与落点（`hspoke`／`hσS`）+ 几何三条（`IsForest G S`、门户图 `G[S≤w(e)]` 连通 `e` 的两个门户、`S` 内每条边两端辐条不重于 `w(e)`）⟹ 完整 `StepData`，其中 `hmsf := IsMSFOf.self_of_forest`，`es`／`hlift` 由 `liftsLe_of_childConnW` + `exists_isMSFOf` 构造。
- ~~`DriverCall.ForestReturn`、`ForestReturn.toStepData`、`badFor_of_forestReturns`、`card_U_le_number_bound_of_forestReturns`~~：**第 246 批删除**——该打包要求「辐条 ∈ `S`」且「`S ⊆ F`」，而辐条按 `adm = (· ∉ F)` 选择必逃逸 `F`，前提集为空；反驳见 `DriverReturnAudit.history_spoke_adm`／`no_returnSet`。
- 口径：`hproj`（本层动作 `project`）仍是算法义务（B8 的机制反例），`hcons`/`hfroz`/`hret`/`hsub` 是历史/时序事实；森林性与门户连通在真实递归中须由子调用保证，本批只对齐接口。一般（非森林）子实例的返回存在性、B1 端到端组装仍开放。

## 第二百四十五批：`hlift` ⟺ 门户阈值连通；任意子实例下的返回对（`StepReturnPortal.lean`）

- `liftsLe_iff_conn_portal`：`hσS`（辐条 ∈ `S`）+ 逐 `S` 辐条界（`θ`）下，`(∃ es, LiftsLe G σ S θ u es v) ↔ Conn (portalGraph G σ) (S.filter (· ≤ θ)) u v`。正向 `LiftsLe.conn_portal`；反向在门户图 `S` 的 MSF（`exists_isMSFOf`）上用 `liftsLe_of_childConnW`。
- `StepData.portal_conn`：任何 `StepData`（加逐 `S` 辐条界）迫使门户图在 `w(e)` 上连通——`hlift` 无额外几何内容。
- `StepData.ofPortalReturn`：任意子实例 `S`（不要求森林）；`F₁` 取 `G[S]` 的某个 MSF，`F₁ ⊆ S` 传递 `hret`／`hsub`；`es`／`hlift` 由门户阈值连通经 `liftsLe_of_childConnW` + `Classical.choose` 构造；返回 `Σ F₁, StepData …`。
- ~~`DriverCall.PortalReturn` / `PortalReturn.toData` / `badFor_of_portalReturns` / `card_U_le_number_bound_of_portalReturns`~~：**第 246 批删除**，原因同第 244 批（驱动层打包前提为空）。
- 口径：`hproj`（B8）、`hcons`/`hfroz`/`hret`/`hsub`（历史/时序事实）不变；门户阈值连通在真实递归里须由子调用产出（B1 接线）仍开放。第 244 批 `ForestReturn` 为 `F₁ = S` 的特例，保留。
- 审计：1970→1977（1977 条：1970 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`）；208 模块 / 45891 行，umbrella 与逐文件 `lake env lean` 全通过。

## 第二百四十六批：驱动层返回打包的前提为空（`DriverReturnAudit.lean`）

- `history_spoke_adm`：`R.history.spoke b i v ∉ R.roundData.F`。证明：辐条是 `selAt` 的最小元（`spokeTable_mem`），`selAt` 的成员都是 `adm` 边（`BatchSpec.rep` 给出 `IsRep`，其第二项是 `adm`），而本模型的 `adm` 是 `e ∉ roundData.F`。
- `no_returnSet`：给定 `v : V`、`e : E`、`S`，`spoke (sched e).1 (sched e).2 v ∈ S` 与 `S ⊆ R.roundData.F` 推出 `False`。
- `forestReturn_shape_false`：第 244／245 批 `ForestReturn`／`PortalReturn` 打包的形状 `∃ S, (∀ x, spoke … x ∈ S) ∧ S ⊆ F` 不存在实例。
- `spoke_mem_B_not_mem_F`：辐条既属于本轮批次又不在调用森林内。
- **整肃动作**：删除 `DriverCall.ForestReturn`、`ForestReturn.toStepData`、`badFor_of_forestReturns`、`card_U_le_number_bound_of_forestReturns`（第 244 批）与 `DriverCall.PortalReturn`、`PortalReturn.toData`、`badFor_of_portalReturns`、`card_U_le_number_bound_of_portalReturns`（第 245 批），`Axioms.lean` 相应删 8 条、增 4 条。第 244／245 批的 `StepData` 层构造前提可满足，保留。
- 口径：与第 131 批一致，返回要进入的是**下一轮之后**的增广森林（`ReturnFix.aug_badFor`），而不是本调用的 `F`；驱动层这条接线仍属 B1。
- 审计：1973 条（1966 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`）；209 模块 / 45870 行，umbrella 与逐文件 `lake env lean` 全通过。

## 第二百四十七批：修正后的返回接口，只把返回的 MSF 放进 `F`（`StepReturnMSF.lean`）

- `StepData.ofPortalMSF`：`hmsf : IsMSFOf G S F₁` 直接给出；`hret`／`hsub` 陈述在 `F₁` 上（`F₁ ⊆` 后续森林、`F₁ ⊆ F`），不再要求 `S ⊆ F`；`es`／`hlift` 由门户阈值连通 + 逐 `S` 辐条界经 `liftsLe_of_childConnW` 构造。这是对第 244／245 批构造器在前提形式上的修正，三者都不互相取代。
- `DriverCall.PortalStep`：每边打包（`S`／`F₁`／`proj`／`froz`／`ret`／`sub`／`σS`／`msf`／`conn`／`spokeW`）；`toStepData` 用驱动层导出 `hcons`／`hspoke`。
- `spoke_not_mem_of_sub`：`F₁ ⊆ R.roundData.F → R.history.spoke b i v ∉ F₁`——修正打包与第 246 批的反驳相容（辐条逃逸 `F`，而 `F₁ ⊆ F`）。
- `badFor_of_portalSteps`、`card_U_le_number_bound_of_portalSteps`：每边句子与 §3.5 逐调用界 `10t²√(mn)+4m/t`。
- 口径：`F₁` 进入「后续森林」在纯表历史里仍不成立（第 130／131 批），增广史（B1）未写；`hproj`（B8）、B2、一般 Lemma 3.7 不变。
- 审计：1973→1979（6 条新条目），1979 条中 1972 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；210 模块 / 46012 行，umbrella 与逐文件 `lake env lean` 全通过。

## 第二百四十八批：增广史，子返回进入后续轮次森林（`AugHistory.lean`）

- `History.aug H r F₁`：轮次 `r` 之后的每块森林都并入 `F₁`；`spoke` 不变；`pref` 按增广状态用 `actOf` 重算。
- `aug_consistent`（定义即得）、`aug_forest_le`（旧森林被包含）、`aug_hret`（`r.val+1 ≤ i.val` 时 `F₁ ⊆` 增广森林）、`aug_pref_own`（`r` 轮森林未变 ⇒ 动作与原史相同）、`aug_spoke`（辐条不动）。
- `StepData.ofPortalMSFAug`：在增广史中产出 `StepData`；`hcons := aug_consistent`，`hret := aug_hret`，`hproj` 经 `aug_pref_own` 由原史转来，`hsub`／`hmsf`／`hσS`／门户连通／辐条界照给。
- `PortalStep.toStepDataAug`、`badFor_aug`：第 247 批每边打包在增广史上给出坏轮——与第 130 批（无返回则不坏）配对，说明返回确实参与坏轮的产生。
- 口径：数据层的接线；模型仍无实际递归调用（B1）；`hproj`（B8）、B2、一般 Lemma 3.7 不变。
- 审计：1979→1987（8 条），1987 条中 1980 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；211 模块 / 46141 行，umbrella 与逐文件通过。

## 第二百四十九批：增广史的几何卫生（`AugHygiene.lean`）

- `History.aug_forest_sub`：原每轮森林 ⊆ `F`、`F₁ ⊆ F` ⟹ 增广森林 ⊆ `F`。
- `History.aug_hFsp`：原史森林内无辐条、`F` 内无辐条 ⟹ 增广史满足 `hFsp`；辐条不变，新并入的只有 `F₁`。
- `History.aug_forest_eq_of_sub`／`aug_forest_isForest`：`F₁` 已在该轮森林内时并集无变化，`IsForest` 逐轮保留。
- 驱动层：`history_avoids_F`（`g ∈ roundData.F` ⟹ 不是任何一轮的辐条，由 `history_spoke_adm`）；`aug_forest_sub_F`／`aug_hFsp`；`PortalStep.aug_hFsp`／`aug_forest_sub_F`（第 247 批 `F₁ ⊆ F` 使每边增广史自动合法）。
- 口径：并集一般**不**保森林性（`F₁` 可与原森林成环），故只给「`F₁ ⊆` 当轮森林」的保留；增广史上的 `geomFamily`／`truth_of_history` 仍需要逐轮森林条件，整体移植未写；B1（真正递归）不变。
- 审计：1987→1996（9 条），1996 条中 1989 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；212 模块 / 46272 行，umbrella 与逐文件通过。

## 第二百五十批：统一增广史，每轮一份子返回（`AugUniform.lean`）

- `History.augAll H Ret`：第 `i` 轮森林 = 原森林 ∪ `⋃_{r < i} Ret r`；辐条不变、动作重算；`augAll_consistent` 按定义。
- `augAll_ret_mem`：`r < i` ⟹ `Ret r ⊆` 第 `i` 轮森林；`augAll_hret`：`hret` 的形状按构造成立。
- `augAll_forest_sub`／`augAll_hFsp`：原森林与每份返回都 ⊆ `F`、且 `F` 内无辐条 ⟹ 增广森林不越界并保持 `hFsp`。
- `StepData.ofPortalMSFAll`：在增广史里产出 `StepData`，唯一时序输入 `F₁ ⊆ Ret (e 的轮)`。
- 口径：返回仅块内向后传播；并集不保森林性；`hproj`（B8）仍是对增广史的算法义务；无真正子调用对象（B1）。
- 审计：1996→2003（7 条），2003 条中 1996 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；213 模块 / 46407 行。

## 第二百五十一批：驱动层统一增广史（`AugDriver.lean`）

- `DriverCall.augHist R Ret`：调用的统一增广史；`augHist_consistent` 按定义；`augHist_spoke` 逐点等于原辐条。
- `augHist_hFsp`／`augHist_forest_sub_F`：每份返回 ⊆ `roundData.F` ⟹ 增广史 `hFsp` 且森林不越界。
- `PortalStep.toStepDataAll`：每边打包 → 统一增广史里的 `StepData`（`hret` 由 `augAll_hret`，唯一时序输入 `F₁ ⊆ Ret (e 的轮)`）。
- `PortalStep.badFor_all`／`badFor_of_augSteps`：同一增广史对所有不支持边坏轮（逐边端局共享一个历史）。
- 口径：`badFor` 落在 `augHist`，§3.5 的 `U`／`lostOn`／`Evidence` 仍按 `R.history`；增广史上重跑整条链未写；返回仅块内；B1 未闭合。
- 审计：2003→2010（7 条），2010 条中 2003 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；214 模块 / 46511 行。

## 第二百五十二批：统一增广史上的 §3.5 计数（`AugCount.lean`）

- `aug_truth_misOn`：`est e := (augHist Ret).pref e (sched e)` 时误估过滤集为空。
- `card_U_le_number_bound_of_augSteps`：`CallOut.RoundData.card_U_le_number_bound_of_all_misOn` 以 `H := R.augHist Ret`、`est := 增广史真值`、`m := |E₀|`、`n := |P|` 实例化；逐边误差由第 251 批 `badFor_of_augSteps`（真值估计下 `errOf` 只剩 `badFor` 一支）。
- 口径：`U` 与历史无关；`hproj` 是对增广史的算法义务（B8）；`hlost` 是 Lemma 3.11 在增广史上的解析界，本库未证；返回仅块内；并集不保森林性，`geomFamily`／采样协议未在增广史上重述。
- 审计：2010→2012（2 条），2012 条中 2005 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；215 模块 / 46585 行。

## 第二百五十三批：跨块统一增广史（`AugCross.lean`）

- `roundIdx_lt_of_val_lt`：同块内 `i.val < j.val` ⟹ `roundIdx t (b,i) < roundIdx t (b,j)`。
- `History.augCross H Ret`：第 `(b,i)` 轮森林 = 原森林 ∪ `⋃_{roundIdx r < roundIdx (b,i)} Ret r`；辐条不变、动作重算；`augCross_consistent` rfl。
- `augCross_ret_mem`（`roundIdx r < roundIdx (b,i)` ⟹ `Ret r ⊆` 该轮森林），`augCross_forest_sub`、`augCross_hFsp`、`augCross_spoke` rfl。
- `StepData.ofPortalMSFCross`：跨块增广史里的 `StepData`，唯一时序输入 `F₁ ⊆ Ret (b,r)`，`hret` 由 `roundIdx_lt_of_val_lt (by omega)`。
- 口径：无真正子调用（B1）；并集不保森林性；`hproj`（B8）为算法义务；第 252 批的计数步可照搬（未重复）。
- 审计：2012→2019（7 条），2019 条中 2012 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；216 模块 / 46720 行。

## 第二百五十四批：驱动层跨块增广史及其计数（`AugCrossDriver.lean`）

- `DriverCall.augCrossHist R Ret`；`augCrossHist_consistent`、`augCrossHist_hFsp`／`augCrossHist_forest_sub_F`（每份返回 ⊆ `roundData.F`）。
- `PortalStep.toStepDataCross`、`PortalStep.badFor_cross`、`badFor_of_crossSteps`（同一跨块增广史对所有不支持边 `badFor`）。
- `cross_truth_misOn`、`card_U_le_number_bound_of_crossSteps`：`all_misOn` 以 `H := augCrossHist Ret`、真值估计实例化，得到 `|U| ≤ 10t²√(mn)+4m/t`。
- 口径：`hproj` 为对增广史的算法义务（B8）；`hlost` 为 Lemma 3.11 在增广史上的解析界、未证；无真正子调用（B1）；并集不保森林性，`geomFamily`／采样协议未重述。
- 审计：2019→2028（9 条），2028 条中 2021 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；217 模块 / 46849 行。

## 第二百五十五批：增广的保守性（`AugConservative.lean`）

- `augAll_empty_forest`／`augAll_empty_pref`、`augCross_empty_forest`／`augCross_empty_pref`：空返回表不改变森林，动作即原状态 `actOf`。
- `augAll_empty_pref_consistent`／`augCross_empty_pref_consistent`：配 `H.Consistent` 时等于原史 `pref`。
- `augAll_forest_eq_of_sub`／`augCross_forest_eq_of_sub`：更早返回已在该轮森林内 ⟹ 并集被吸收。
- 口径：只给逐轮森林／`pref` 的等式；整史等式不做；B1 不变。
- 审计：2028→2036（8 条），2036 条中 2029 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；218 模块 / 46936 行。

## 第二百五十六批：空返回下的谓词保持（`AugPreserve.lean`）

- `augAll_badFor_empty`／`augCross_badFor_empty`：空返回增广史的 `badFor` 与原史逐对等价。
- `augAll_lostOn_empty`／`augCross_lostOn_empty`：坏轮边数相等（`Finset.filter_congr`）。
- 驱动层：`augHist_empty_lostOn`／`augCrossHist_empty_lostOn`，条件仅 `R.history.Consistent`。
- 口径：仅空返回表；非空返回的 `lostOn` 变化（`hlost`）未写；B1 不变。
- 审计：2036→2042（6 条），2042 条中 2035 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；219 模块 / 47024 行。

## 第二百五十七批：增广对返回表的单调性（`AugMono.lean`）

- `augAll_forest_mono`／`augCross_forest_mono`：逐轮返回包含 ⟹ 增广森林逐轮包含。
- `augAll_forest_empty_le`／`augCross_forest_empty_le`：空返回表给出最小增广。
- 驱动层：`augHist_forest_mono`／`augCrossHist_forest_mono`。
- 口径：只覆盖森林层；`pref` 由 `actOf` 重算，`badFor` 不单调；B1 不变。
- 审计：2042→2048（6 条），2048 条中 2041 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；220 模块 / 47110 行。

## 第二百五十八批：极大返回表（`AugMaxRet.lean`）

- `retOf R D`：轮次 `q` 的返回 = 所有调度在 `q` 的边的 `F₁` 之并；`retOf_mem` 即 `hRetF`，`retOf_sub_F` 由 `D.sub`。
- `augCrossHist_hFsp_retOf`／`augCrossHist_forest_sub_F_retOf`：极大增广史的卫生与不越界，无额外假设。
- `toStepDataMax`／`badFor_of_maxSteps`／`card_U_le_number_bound_of_maxSteps`：第 254 批三条主定理去掉 `hRetF` 的版本。
- 口径：只消时序前提；`hproj`（B8）与 `hlost`（Lemma 3.11）仍为前提；B1 不变。
- 审计：2048→2055（7 条），2055 条中 2048 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；221 模块 / 47214 行。

## 第二百五十九批：`retOf` 的最优性（`AugMinRet.lean`）

- `retOf_le`：任何满足 `∀ e, F₁ ⊆ Ret (sched e)` 的 `Ret` 都包含 `retOf R D`。
- `augCrossHist_forest_retOf_le`：`retOf` 的增广森林最小（套用第 257 批单调性）。
- `retOf_mono`：逐边 `F₁` 增长 ⟹ 返回表增长。
- 口径：最小性限于「包含所有 `F₁`」的约束族；`pref`／`badFor` 不单调；B1 不变。
- 审计：2055→2058（3 条），2058 条中 2051 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；222 模块 / 47274 行。

## 第二百六十批：增广的因果性（`AugCausal.lean`）

- `augCross_forest_of_empty_before`／`augCross_pref_of_empty_before`：早于 `(b,i)` 的返回全空 ⟹ 该轮森林／动作不变（`pref` 需 `H.Consistent`）。
- `augAll_forest_of_empty_before`／`augAll_pref_of_empty_before`：块内版（`r < i`）。
- 驱动层：`augCrossHist_pref_of_empty_before`／`augHist_pref_of_empty_before`；推论 `pref_project_of_empty_before`／`pref_project_augHist`（`hproj` 只需在原史上证）。
- 口径：只到「该轮之前为空」；返回早于该轮确实改变动作；B1 不变。
- 审计：2058→2066（8 条），2066 条中 2059 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；223 模块 / 47412 行。

## 第二百六十一批：增广森林一般非森林（`AugNotForest.lean`）

- `not_isForest_insert_of_conn`：`e ∉ F` 且 `Conn G F (src e) (dst e)` ⟹ `insert e F` 非森林。
- `Gpar2`（二点二平行边）、`isForest_single`、`not_isForest_pair`。
- `aug_not_isForest`：`t=2`、轮次 0、返回 `{1}`，轮森林 `{0}` 与返回各是森林，增广并集 `{0,1}` 不是。
- 口径：`geomFamily`／`truth_of_history` 不能原样搬到增广史；计数路线不经此层；B1 不变。
- 审计：2066→2071（5 条），2071 条中 2064 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；224 模块 / 47497 行。

## 第二百六十二批：`hlost` 的组合充分条件（`AugHlost.lean`）

- `hB_one`：`m log 2 ≤ (2√2+4)·1²·√(mn) + 2m`（`log 2 < 0.9`，`sqrt` 项非负）。
- `augCrossHist_hlost_of_card`：任何增广史的 `hlost` 由 `|E₀| log 2 ≤ B` 蕴含（`lostOn_log_le_of_bound`）。
- `augCrossHist_hlost_one`：`t = 1` 时自动；`card_U_le_number_bound_of_maxSteps_one`：计数只剩 `hproj`。
- 口径：粗糙充分条件，**不是** Lemma 3.11；一般 `t` 下强于论文界；B1 不变。
- 审计：2071→2075（4 条），2075 条中 2068 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；225 模块 / 47578 行。

## 第二百六十三批：`hlost` 的规模充分条件（`AugHlostSmall.lean`）

- 新结果：`hB_of_le_four`（`m ≤ t⁴n`、`m ≥ 0` ⟹ `m log 2 ≤ (2√2+4)t²√(mn) + 2m/t`）。关键观察：`√m ≤ t²√n`，故 `m = √m·√m ≤ t²√(mn) ≤ (2√2+4)t²√(mn)`，`2m/t` 无需起作用，也就无需 `t ≥ 4`；`hB_of_card_small` 为基数版。
- 新结果：`DriverCall.augCrossHist_hlost_of_small`：任意返回表下 `hlost` 由 `|E₀| ≤ t⁴·|P|` 蕴含（配合第 262 批 `augCrossHist_hlost_of_card` 与 `lostOn ≤ |E₀|`）；`DriverCall.card_U_le_number_bound_of_maxSteps_small`：计数定理只剩 `hproj` 与规模条件。
- 边界：仍用平凡界 `lostOn ≤ |E₀|`，**不是** Lemma 3.11；`|E₀| ≤ t⁴·|P|` 在论文参数区是否成立未机检；B1 不变。
- 记账：审计 2075→2079（4 条），2079 条中 2072 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；226 模块 / 47681 行。

## 第二百六十四批：`hlost` 的损失率充分条件（`AugHlostFew.lean`）

- 新结果：`hB_of_lostOn_scaled`（`L ≤ t²ℓ`、`ℓ log 2 ≤ (2√2+4)√(mn)`、`m ≥ 0` ⟹ 数值前提）；`log_two_le_scale_sqrt`（`|E₀|,|P| ≥ 1` ⟹ `log 2 ≤ C√(mn)`）；`hB_of_lostOn_le_sq`（`ℓ = 1` 自动）。
- 新结果：`DriverCall.augCrossHist_hlost_of_lostOn_le`（`lostOn ≤ t²` 时任意返回表满足 `hlost`）；`card_U_le_number_bound_of_maxSteps_few`（只剩 `hproj` 与损失率）；`augCrossHist_hlost_small_or_few`／`card_U_le_number_bound_of_maxSteps_small_or_few`（第 263 批规模条件或本批损失率，任一成立）。
- 边界：充分条件族，论文的 `lostOn` 统计界（Lemma 3.11）未证；`lostOn ≤ t²` 对论文调度未机检；两条件互不包含；B1 不变。
- 记账：审计 2079→2086（7 条），2086 条中 2078 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；227 模块 / 47813 行。

## 第二百六十五批：配额 1 搜索输入互不相交（`SelDisjoint.lean`）

- 新结果：`fiber_disjoint`；`sum_fiber_card_eq`（`Finset.card_biUnion`，纤维两两不交）；`sum_fiber_card_le_discarded`（纤维族 ⊆ `D` ⟹ 和 ≤ `|D|`）；`quota1_inputs_le`（`|D| ≤ m/2` ⟹ 和 ≤ `m/2`）。
- 意义：这正是 `Halving.lemma33_comparisons` 的 `hsearch` 前提的几何来源；`Selection.lean` 头部「互不相交未形式化」已更新指到本模块。
- 边界：`|D| ≤ m/2` 是 `[BFP+72]` 中位选择事实（前提，未证）；每层 `O(m)` 与减半过程仍未形式化；纤维与真实子调用对应属装配（B1）；B2 不变。
- 记账：审计 2086→2090（4 条），2090 条中 2082 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；228 模块 / 47871 行。

## 第二百六十六批：规模条件不可省（`HlostSharp.lean`）

- 新结果：`hB_fails_of_large`（`m > 0`、`t ≥ 4`、`4096t⁴n ≤ m` ⟹ `(2√2+4)t²√(mn) + 2m/t < m log 2`）；证明用 `Real.sqrt_le_iff`、`field_simp`、`2m/t ≤ m/2`、`(2√2+4)/64 + 1/2 < log 2`（`Real.sqrt_two_lt_three_halves`、`Real.log_two_gt_d9`）。
- 新结果：`hlost_not_from_trivial_card_real`（全称形式被 `(1048576, 1, 4)` 否证）；`hlost_not_from_trivial_card`（基数版）。
- 意义（边界收紧）：仅凭 `lostOn ≤ |E₀|` 推不出 `hlost`；第 263／264 批的规模／损失率条件确实是实质性的，Lemma 3.11 在一般参数下不可省。
- 边界：否证的是数值不等式，不是「存在损失恰为 `|E₀|` 的历史」；B1／B2 不变。
- 记账：审计 2090→2093（3 条），2093 条中 2085 条三条标准公理、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；229 模块 / 47971 行。

## 第二百六十七批：Claim 3.12 的定量收尾（`ProbThird.lean`）

- 新结果：`one_sub_pow_le_exp_neg`（`0 ≤ x ≤ 1` ⟹ `(1−x)^k ≤ e^{−kx}`；`x=1` 时 `k=0` 为 `1≤1`、`k>0` 为 `0≤e^{−kx}`，`x<1` 用 `Real.log_le_sub_one_of_pos`、`Real.log_pow`、`Real.exp_log`、`Real.exp_le_exp.mpr`）。
- 新结果：`bad_prob_le_exp`（`t ≥ 2` 时 `P[Bad] ≤ |A|²·e^{−k/t}`，接 `bad_prob_le_union` 与 `k·(1/t) = k/t`）；`bad_prob_le_third`（`3|A|² ≤ e^{k/t}` ⟹ `P[Bad] ≤ 1/3`；`A` 空时右端 0）；`bad_prob_le_third_of_sample`（`A` 非空、`k ≥ t·log(3|A|²)` ⟹ `P[Bad] ≤ 1/3`，经 `Real.log ≤ k/t`、`Real.exp_log`、`exp` 单调）。
- 意义：论文「取 `k = O(t log n)` 个样本，至少 2/3 概率全部好」的条件化版本在样本量以 `t·log(3|A|²)` 表示时已完全机检；先前 `ProbUnion` 停在 `(1−1/t)^k`，无法回答「`k` 取多大」。
- 边界：`|A| ≤ n^{O(t)}`（候选族规模）这一步仍是别的模块的计数，本批不涉及；随机性仍只用于存在性，算法确定性（B4）；B1／B2 不变。
- 记账：审计 2093→2097（4 条），2097 条中 2094 条三条标准公理（其中 5 条因长名字在 `#print axioms` 输出中被换行）、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；230 模块 / 48098 行。

## 第二百六十八批：好样本存在性（`ProbSample.lean`）

- 新结果：`bad_prob_le_third_of_ceil`（`k = ⌈t·log(3|A|²)⌉`，`Nat.le_ceil` 自动满足样本前提）；`good_prob_ge_two_thirds`（`3|A|² ≤ e^{k/t}` ⟹ `P[好样本] ≥ 2/3`；`good = univ \ bad` 经 `Finset.card_sdiff`／`inter_univ`、`Nat.cast_sub` 得 `unifProb good = 1 − unifProb bad`）；`good_prob_ge_two_thirds_of_sample`；`exists_good_sample`（`∃ s : Fin k → α, ¬ Bad A q k s`，由 `2/3 > 0` 与 `exists_of_unifProb_pos`）。
- 陷阱：`unifProb_compl` 需 `bad ∪ good = univ`，而 `Fin k → α` 上有两个 `DecidableEq` 实例（`Fintype.decidablePiFintype` 与 `propDecidable`），`∪` 的 `.instMax` 不匹配；改走 `univ \ bad` 的基数差，完全避开并集。
- 意义：Claim 3.12「取 `O(t log n)` 个样本，至少 2/3 概率全部好」在样本量写成 `t·log(3|A|²)` 上整时，概率界、补集概率、存在性三层都已机检。
- 边界：`|A| ≤ n^{O(t)}` 的计数、好样本到好调度的转化仍未写；随机性仅用于存在性，算法确定性（B4）；B1／B2 不变。
- 记账：审计 2097→2101（4 条），2101 条中 2098 条三条标准公理（其中 5 条因长名字被换行）、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；231 模块 / 48187 行。

## 第二百六十九批：候选族规模与论文样本量（`ProbCard.lean`）

- 新结果：`card_le_pow_card`（`|A| ≤ |β|^|α|`，`Finset.card_le_univ` + `Fintype.card_fun`）；`log_card_le`（`|β| ≥ 1` ⟹ `log|A| ≤ |α|log|β|`；空 `A` 时 `Real.log_zero`，非空时 `Real.log_le_log` + `Real.log_pow`）；`log_three_mul_sq_le`（`log(3|A|²) ≤ log 3 + 2|α|log|β|`，`Real.log_mul`／`Real.log_pow`）；`real_log_three_le_two`（`log 3 ≤ log 4 = 2log 2 < 2`，`Real.log_two_lt_d9`）。
- 新结果：`bad_prob_le_third_of_card_bound`（只假设 `k ≥ t(log 3 + 2|α|log|β|)`）；**`bad_prob_le_third_of_two_log`**（`k ≥ t(2log|A|+2)` ⟹ `P[Bad] ≤ 1/3`，即论文 `k = 2t(log|A|+1)`，常数 3 已消去）；`exists_good_sample_of_two_log`。
- 意义：采样侧前提现在只剩显式数值；`|A|` 只需非空，不再要求它的规模估计。
- 边界：Lemma 3.10（`log|A| = O(t²√(mn))`，中间是 Lemma 3.9 的 Fredman 界 `C(n+m-1,m)`，义务 3）仍未写；`|α|`／`|β|` 与 `(m,n,t)` 的对应未写；B4 确定性、B1／B2 不变。
- 记账：审计 2101→2108（7 条），2108 条中 2105 条三条标准公理（其中 5 条因长名字被换行）、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；232 模块 / 48339 行。

## 第二百七十批：`hproj` 转移的弱化（`AugHproj.lean`）

- 新结果：`augCross_pref_of_ret_sub_forest`（`∀ q < (b,i), Ret q ⊆ H.forest b i` ⟹ 增广该轮动作不变；`Finset.biUnion_subset` + `Finset.union_eq_left` + `H.Consistent`）；`augAll_pref_of_ret_sub_forest`（块内 `r < i`）。
- 新结果：驱动层 `pref_project_of_ret_sub_forest`／`pref_project_augHist_ret_sub`——`hproj` 只需在原史上证明，条件弱于第 260 批的「更早返回全空」。
- 陷阱：`DriverCall.augCrossHist`／`augHist` 是 `R.history.augCross／augAll` 的 `def`，但 `rw` 不按定义展开（pattern 不匹配）；用 `(History.lemma …).trans hproj` 靠定义相等直接收口。
- 边界：「更早返回 ⊆ `e` 轮原森林」对论文调度是否成立未机检（子调用 MSF 与 `e` 轮森林的关系属装配 B1）；B8 其余内容不变。
- 记账：审计 2108→2112（4 条），2112 条中 2109 条三条标准公理（其中 5 条换行）、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；233 模块 / 48421 行。

## 第二百七十一批：论文样本量的对应（`ProbPaperK.lean`）

- 新结果：`paperK t N = 2t(⌈log N⌉+1)`；`log_three_mul_sq_le_two_log`（`A` 非空 ⟹ `log(3|A|²) ≤ 2log|A|+2`）；`sample_le_paperK`（`t(2log|A|+2) ≤ paperK t |A|`）。
- 新结果：`bad_prob_le_third_of_paperK`、`good_prob_ge_two_thirds_of_paperK`、`exists_good_sample_of_paperK`——第 267–269 批的概率结论全部实例化到论文的 `k`。
- **`claim312_correspondence`**：同一个 `paperK t |A|` 同时给出好样本与分离集 `S`（`|S| ≤ paperK`）——Claim 3.12 的两半对齐。`Sampling.lean` 头部注记已更新指向本批。
- 陷阱：`paperK` 含 `Real.log`，需 `noncomputable def`（否则 `dependsOnNoncomputable` 编译错误）；`sample_le_paperK` 的 `{t}` 隐式，调用要显式 `(t := t)`。
- 边界：Lemma 3.10（义务 3）与 `|α|,|β| ↔ (m,n,t)` 仍未写；「同一个 `k` 够用」已证，但 `k = O(t√(mn))` 未证。
- 记账：审计 2112→2118（6 条），2118 条中 2115 条三条标准公理（其中 5 条换行）、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；234 模块 / 48529 行（含 `Sampling.lean` 头部 +6 行重建）。

## 第二百七十二批：好元组的像集是分离集（`SampleSep.lean`）

- 新结果：`sample_separates`（`¬ Bad A q k s` ⟹ 在 `s` 各坐标一致的一对，差异 ≤ `q`，`Nat.lt_of_not_le` 反证）；`image_separates`（`S := image s univ`，`|S| ≤ k` 由 `Finset.card_image_le`，分离由 `sample_separates` 经 `mem_image`）。
- 新结果：**`claim312_via_probability`**（概率路线重推 `claim312` 的分离集结论，同一 `paperK`）；`claim312_good_tuple_separates`（同一个 `s` 既避开坏事件又是分离集）。
- 意义：`claim312` 的计数路线与本概率路线在同一 `k` 上互为印证（类似 `bad_prob_le_union` 与 `Sampling.bad_prob_le` 的关系）。
- 边界：`paperK` 是否为 `O(t√(mn))` 仍取决于 Lemma 3.10（义务 3，未写）；本批只增加独立路径。
- 记账：审计 2118→2122（4 条），2122 条中 2119 条三条标准公理（其中 5 条换行）、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；235 模块 / 48599 行。

## 第二百七十三批：Lemma 3.10 的对数界进入概率层（`ProbHistory.lean`）

- 新结果：`log_three_mul_sq_le_two_log_of_log_le`（`log|A| ≤ L` ⟹ `log(3|A|²) ≤ 2L+2`）；`paperKOfLog t L := 2t(⌈2L+2⌉+1)`；`sample_le_paperKOfLog`；`paperK_le_paperKOfLog`（第 271 批的 `paperK t |A|` 被覆盖）。
- 新结果：`bad_prob_le_third_of_log_bound`／`good_prob_ge_two_thirds_of_log_bound`／`exists_good_sample_of_log_bound`（任意 `k ≥ t(2L+2)`）；在 `paperKOfLog` 处的 `bad_prob_le_third_of_paperKOfLog`／`exists_good_sample_of_paperKOfLog`；`claim312_of_paperKOfLog`（同一 `k` 给好样本与分离集）。
- 新结果（历史层）：`log_card_image_le_historyLogBound`（用 `HistoryCount.log_card_histories_le`，`A = Hs.image prefVec`）；`exists_good_sample_of_histories`；`claim312_histories_prob`；`claim312_histories_prob_real`（`|S| ≤ 2t(2L+4)`，`paperKOfLog_le_real`）。
- 更正（记账）：`History.lean`／`Prob.lean`／`ProbCard.lean`／`ProbPaperK.lean`／`Sampling.lean` 的「Lemma 3.10 未写／义务 3」为过期口径；计数本体在 `HistoryCount.lean`，第 171–172 批已与 Claim 3.12 合流，本批又接入概率层。五处抬头已改。
- 边界：`Legal` 仍是 Lemma 3.10 的计数域；「实际调度历史落在该域内」属 §3.4 过程侧（B1/B2 不变）。
- 记账：审计 2122→2132（10 条），2132 条中 2124 条三条标准公理（其中 5 条换行）、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；236 模块 / 48871 行。

## 第二百七十四批：论文逐轮 `O(t√(mn))` 的样本量（`ProbRound.lean`）

- 新结果：`roundLogBound n m := 4√(2nm)`（非负）；`log_card_geomFamily_le`（`log|A_r| ≤ roundLogBound n m_r`，直接来自 `GeometricHistory.log_geomFamily_le`）。
- 新结果：`exists_good_sample_of_round`（`A = geomFamily H slot eN r`、`α = {e // slot e = r}`、`m_r > 0`、`k = paperKOfLog t (roundLogBound n m_r)` 处有好样本）；`claim312_round`（同一 `k` 给好样本与分离集）；`roundK_le_real`（`k ≤ 2t(8√(2n·m_r)+4)`，即论文的 `O(t√(mn))`，常数显式）。
- 意义：3.10 的两个口径都进入概率层——整体历史计数（第 273 批，`O(t³√(mn))`）与逐轮第三因子（本批，`O(t√(mn))`）。
- 边界：`geomFamily` 成员资格由一致历史 + 每轮森林 + 「森林无边是辐条」给出（`geomFamily_nonempty`）；`m_r > 0` 是样本空间非空条件；历史由实际调度产生仍属 §3.4 过程侧（B1/B2 不变）。
- 记账：审计 2132→2137（5 条），2137 条中 2129 条三条标准公理（其中 5 条换行）、1 条 `propext+Quot.sound`、2 条仅 `propext`，0 `sorryAx`；237 模块 / 48982 行。


## 第二百七十五批：§3.5 的语义步（`EstRound.lean`）

- 新结果：`sum_roundEdges_card`（槽 `slot : E → Fin t × Fin t` 的纤维基数之和 `= |E|`）；`truth_mem_geomFamily`（一致历史的真值向量属于该轮几何族）；`wrongCount_le_of_separating`（族内估计与真值在 `S` 上一致 ⟹ 该轮误估 ≤ `m_r/t`）；`exists_separating_query`（存在 `|S| ≤ paperKOfLog t (roundLogBound n m_r)` 且上述性质成立）。
- 意义：把 Claim 3.12 的「族内一对」换成 §3.5 真正要用的「估计 vs 真值」。
- 边界：「算法只查 `S` 并选出一致估计」仍是过程侧（B1/B2）。
- 记账：审计 2137→2141（4 条），238 模块 / 49068 行。

## 第二百七十六批：全局估计拼装与误估集分解（`EstWrong.lean`）

- 新结果：`estOf`（逐轮估计拼成全局估计）、`estOf_subtype`（纤维上限制就是 `c r`）、`misSet`／`misCount`、**`misSet_card_eq_misCount`**（`|misSet| = Σ_r` 逐轮误估数；`card_eq_sum_card_fiberwise` + `card_bij'`）。
- 陷阱：本版 `Finset.card_bij` 是注入 + 满射，需用双向成员依赖的 `card_bij'`；`refine` 目标无 `hi/hj` 标签，改 bullets。
- 记账：审计 2141→2145（+`estOf` 一条不依赖公理），239 模块 / 49158 行。

## 第二百七十七批：逐轮求和与查询族（`EstPerRound.lean`）

- 新结果：`misCount_le_of_sep`（逐轮分离 ⟹ `misCount ≤ Σ_r m_r/t`）、**`exists_query_family`**（整族查询集；空轮取 `∅`）。
- 陷阱：空轮要先 `rw [hm0]` 改写目标分子再 `Nat.zero_div`。
- 记账：审计 2145→2147（2 条），240 模块 / 49257 行。

## 第二百七十八批：`err2 ≤ m/t`（`EstTotal.lean`）

- 新结果：`sum_roundCards_eq`（`Σ_r m_r = |E|` 实数版）、`misCount_le_total`、`misSet_card_le_total`、**`exists_query_family_total`**。
- 陷阱：`Finset.sum_div` 方向——目标写成 `Σ f/t = (Σ f)/t` 后 `rw [Finset.sum_div]` 闭合。
- 记账：审计 2147→2151（4 条），241 模块 / 49342 行。

## 第二百七十九批：逐轮预算乘积形（`EstKRound.lean`）

- 新结果：`roundK_le_sqrt_mul`（`k_r ≤ 16√2·t·√n·√m_r + 8t`）。
- 陷阱：两次 `Real.sqrt_mul` 后目标已闭合，多余的 `ring` 报 "No goals"。
- 记账：审计 2151→2152（1 条），242 模块 / 49375 行。

## 第二百八十批：预算求和（`EstKSum.lean`）

- 新结果：**`sum_roundK_le`**（`Σ_r k_r ≤ 16√2·t²·√n·√m + 8t³`，Cauchy–Schwarz；`√(t²)=t` 用 `Real.sqrt_mul_self`）。
- 记账：审计 2152→2153（1 条），243 模块 / 49467 行。

## 第二百八十一批：§3.5 语义侧闭合（`EstPlan.lean`）

- 新结果：**`section35_plan`**（查询族总量 `≤ 16√2·t²·√n·√m + 8t³`、逐轮 `≤ k_r`、任何一致估计总误估 ≤ `|E|/t`）、`section35_est`（集合版 `|misSet| ≤ |E|/t`）。
- 边界：过程侧 B1/B2 不变（算法如何选到一致估计未机检）。
- 记账：审计 2153→2155（2 条），244 模块 / 49555 行。

## 第二百八十二批：接 §3.6 错误计数（`EstErr2.lean`）

- 新结果：**`error_count_le_of_plan`**（查询计划 + `exists_schedule_lost_paper` 的 `ρ` ⟹ `U ≤ 10t²√(|E|·|V|) + 4|E|/t`）。
- 边界：`Legal`、`H ∈ Hs`、`hpos` 为过程侧前提。
- 记账：审计 2155→2156（1 条），245 模块 / 49626 行。

## 第二百八十三批：非空性见证（`EstWitness.lean`）

- 新结果：`misCount_truth`、`misSet_truth`、`section35_witness`、**`error_count_le_of_plan_truth`**。
- 陷阱：第 282 批结论 `(c) (U)` 两个显式参数；末步先实数化 `misCount_truth` 再 `linarith`。
- 记账：审计 2156→2160（4 条），246 模块 / 49703 行。

## 第二百八十四批：查询集搬到边层（`EstEdges.lean`）

- 新结果：`queryEdges`、`queryEdges_card_le`、`queryEdges_subset`、`mem_queryEdges`、**`section35_edges`**（边层版主定理）。
- 陷阱：`subst` 消去 `x.1 = e` 后子类型成员靠 eta；`∃ T : Fin t × Fin t → Finset E` 以免未用变量告警。
- 记账：审计 2160→2165（5 条），247 模块 / 49795 行。全库 2165 条审计中 2157 条三条标准公理（其中 5 条换行）、1 条 `propext+Quot.sound`、2 条仅 `propext`，另有 `estOf` 不依赖任何公理；0 `sorryAx`。



## 第二百八十五批：`hproj` 的结构化（`EstHproj.lean`）

- 新结果：`pref_project_augCross_of_unsupp`、**`augCross_hproj_of_unsupp`**、`card_U_le_number_bound_of_unsupp_small`、`augCross_hproj_of_steps`、`card_U_le_number_bound_of_steps_small`。
- 边界：结构条件（终森林未被支持、辐条入射/portal 分离/不比 `e` 重）与「更早返回 ⊆ 该轮原森林」对论文调度是否成立未机检（B1 装配）。
- 记账：审计 2165→2170（5 条），248 模块 / 49909 行。

## 第二百八十六批：`hlost` 的负载条件（`AugHlostFiber.lean`）

- 新结果：`lostOn_eq_sum_fiber`（精确分解）、`lostOn_le_fiber_sum`、`lostOn_le_rounds_mul_fiber(_real)`、`augCrossHist_hlost_of_fiber`、`card_U_le_number_bound_of_maxSteps_fiber`／`_fiber_one`。
- 陷阱：`he.1`／`he.2.1`（平铺合取）；`hB_of_lostOn_scaled` 的模块归属。
- 记账：审计 2170→2177（7 条），249 模块 / 50038 行。

## 第二百八十七批：两条前提合成（`EstPremises.lean`）

- 新结果：**`card_U_le_number_bound_of_unsupp_fiber`**、`card_U_le_number_bound_of_steps_fiber`、`card_U_le_number_bound_of_unsupp_fiber_one`。
- 记账：审计 2177→2180（3 条），250 模块 / 50132 行。

## 第二百八十八批：理想下半区（`SelSplit.lean`）

- 新结果：`lowerHalf`、`card_fin_filter_lt`、`card_lowerHalf`、`mem_lowerHalf`、**`lowerHalf_lt`**、`card_sdiff_lowerHalf`、`lowerHalf_rep_of_lower`、`reps_below_lowerHalf`。
- 陷阱：`fun (i : Fin c) => …` 注解；`Finset.image` + `RelEmbedding.injective`；`card_sdiff_of_subset`。
- 记账：审计 2180→2187（7 条），251 模块 / 50248 行。

## 第二百八十九批：逐层递归（`SelRecur.lean`）

- 新结果：`lvl`、`card_lvl`、`halving_lvl`、`lvl_eq_empty`、`lvl_comparisons`、`lvl_tests`、`search_inputs_le`、**`comparisons_le_four`**、`sel_cost`。
- 陷阱：代数键 `3cm + c·(2A)`。
- 记账：审计 2187→2195（8 条），252 模块 / 50390 行。

## 第二百九十批：一步正确性（`SelStep.lean`）

- 新结果：`repsOf`、`rank`、`rank_lt`、`selAnswer`、`mem_answer`、**`answer_subset_lowerHalf`**、`answer_card_le`、`answer_eq_repsOf_of_card_le`。
- 陷阱：与 `Tower.answer` 重名 → `selAnswer`；`change` 到 `Finset.range` 成员。
- 记账：审计 2195→2201（6 条），253 模块 / 50527 行。

## 第二百九十一批：递归不变量（`SelInv.lean`）

- 新结果：`IsRep.exists_of_mem`、`mem_repsOf_lowerHalf`、`repsOf_lowerHalf_eq_of_subset`、`card_repsOf_lowerHalf_of_subset`、**`selAnswer_lowerHalf_eq_of_subset`**、`quota1_searches_tests`、`quota1_searches_comparisons`。
- 陷阱：`exists_of_mem` 的 `U` 显式传 `U`（不是 `lowerHalf U`）。
- 记账：审计 2201→2208（7 条），254 模块 / 50651 行。

## 第二百九十二批：Lemma 3.3 代价装配（`SelCost.lean`）

- 新结果：**`sel_comparisons_total`**（`4c|U|`）、`sel_tests_total`（`2k(⌊log₂|U|⌋+1)`）、`sel_tests_budget`（实常数）、`lemma33_counted`。
- 边界：`tst` 抽象每层成功测试；中位选择与调用树结构属 B1。
- 记账：审计 2208→2212（4 条），255 模块 / 50738 行。结论仍为：**可信，未确认**。

## 第二百九十三批：中位分割过程（`SelBranch.lean`）

- 新结果：`lowerHalf_eq_filter_lt`、`exists_pivot`、`passedGroups`／`mem_passedGroups`、`residual`／`mem_residual`、`mem_repsOf_residual`、`card_residual_le`、`rank_eq_pass_add`、**`selAnswer_eq_of_pass`**、`selAnswer_of_lt`、`split_dichotomy`、`split_process`。
- 意义：诚实边界第 1 条——“每层仍有 k 个组通过”不再作前提，答案的两分支（≥ k 通过 / < k 通过）由 `selAnswer` 自身决定，且两分支的最深子问题规模都 ≤ 一半。
- 边界：枢轴取“名次 ⌊m/2⌋ 的元素”是理想化，`[BFP+72]` 的线性比较中位查找代价未计（B2）；调用树装配（B1）。
- 陷阱：`Finset.image_orderEmbOfFin_univ` 的 `DecidableEq` 实例不匹配 → 改用 `range_orderEmbOfFin` + `Set.mem_range`；`card_sdiff_lowerHalf` 实例不一致 → 内联 `card_sdiff_of_subset`；`le_or_lt` 不可用 → `by_cases` + `Nat.lt_of_not_le`；`Finset.card_union_of_disjoint` 前先 `mono_right (filter_subset _ _)`。
- 记账：审计 2212→2223（11 条），256 模块 / 51024 行。

## 第二百九十四批：批处理预算（`BatchSum.lean`）

- 新结果：`sum_log_add_one_le`、`lemma33_batch_budget`、`lemma33_batch_sqrt`、**`batch_tests_le`**。
- 意义：Lemma 3.3 的逐顶点实常数成本与 §3.2 的 Cauchy–Schwarz 对接——`k=r²`、`Σd=2|B|`、`n ≤ 2|B|` 时总测试 `≤ (6/log 2)·r²·√(2n|B|)`（论文 `O(r²√(n|B|))`）。
- 边界：只加计数（B2 无时间模型）；批内度 ↔ 逐顶点成本参数属 B1 装配。
- 陷阱：`add_le_add_right` 在 ℝ 上给出 `c + a ≤ c + b` 的顺序 → 用 `add_le_add hlog le_rfl`。
- 记账：审计 2223→2227（4 条），257 模块 / 51115 行。结论仍为：**可信，未确认**。

## 第二百九十五批：批内比较总数（`BatchComp.lean`）

- 新结果：`degIn`、`sum_degIn`、**`batch_comparisons_le`**。
- 记账：审计 2227→2229（2 条），258 模块 / 51162 行。

## 第二百九十六批：逐顶点 Lemma 3.3（`VertexCost.lean`）

- 新结果：`batchAt`、`batchAt_subset`、`card_batchAt_le`、**`vertex_tests_budget`**、**`vertex_comparisons_budget`**。
- 记账：审计 2229→2233（4 条），259 模块 / 51239 行。

## 第二百九十七批：top-k 语义（`SelRank.lean`）

- 新结果：**`rank_orderEmbOfFin`**、`rank_inj`、`answer_subset_reps`、**`answer_card_eq_min`**、**`answer_lt_notin`**。
- 陷阱：`rw [← hj]` 作用在错误假设上（应先改写 `hflt`）；直接用 `orderEmbOfFin_mem` 而非 `Set.range` 成员；`rank_lt` 吃 `IsRep` 而非成员。
- 记账：审计 2233→2238（5 条），260 模块 / 51381 行。

## 第二百九十八批：配额 1 = 最轻代表（`SelPick.lean`）

- 新结果：`exists_rank_zero`、`mem_answer_one_iff`、**`selAnswer_one_eq`**、`lightest_rep_le`。
- 陷阱：`rw` 化到 `↑⟨0,_⟩ = 0` 后已自动闭合，勿再写 `rfl`；`omega` 不认 `Fin` 值转换，用 `absurd`＋`Nat.not_lt_zero`。
- 记账：审计 2238→2242（4 条），261 模块 / 51455 行。

## 第二百九十九批：分支规模递降（`SelResidual.lean`）

- 新结果：`card_repsOf_le`、**`card_repsOf_eq_pass_add`**、`card_lowerHalf_lt`、`half_pos_of_guard`、`residual_card_lt_of_half`、**`branchB_card_lt`**。
- 陷阱：并集成员要先 `rw [Finset.mem_union]`，反向用 `Finset.mem_union.mpr`。
- 记账：审计 2242→2248（6 条），262 模块 / 51550 行。

## 第三百批：单批总账（`BatchAll.lean`）

- 新结果：**`batch_counted`**（比较 ＋ 测试合取）。
- 陷阱：`c ≥ 0` 在合取里不被引用，删除以免未用变量告警。
- 记账：审计 2248→2249（1 条），263 模块 / 51596 行。

## 第三百零一批：抽象选择的总函数（`SelRec.lean`）

- 新结果：**`selRec`**、`repsOf_empty`、**`selRec_eq_selAnswer`**、`selRec_card`。
- 意义：第 293 批的二分支变成**真正递归的函数**，燃料 `≥ |U|` 时与 `selAnswer` 相等——抽象选择过程的总性与语义正确性。
- 边界：`noncomputable`（经典选择），无中位查找/数据结构的代价核算（B1/B2）。
- 陷阱：`dif_pos`／`dif_neg` 已弃用 → `dite_eq_left`／`dite_eq_right`；`if _h :` 消未用告警。
- 记账：审计 2249→2252（3 条），264 模块 / 51690 行。

## 第三百零二批：分支答案结构（`SelParts.lean`）

- 新结果：`disjoint_repsOf_lowerHalf_residual`、`answer_residual_subset_sdiff`、`answer_mem_of_lt`、**`answer_inter_lowerHalf_of_lt`**、**`answer_card_of_lt`**、`answer_mem_iff_of_pass`、`answer_card_eq_of_pass`。
- 记账：审计 2252→2259（7 条），265 模块 / 51786 行。

## 第三百零三批：层序结构（`SelLevels.lean`）

- 新结果：`lvl_subset_U`、`lvl_mono`、`lvl_card_le`、`lvl_card_succ_le`、`lvl_eq_empty_of_pow`、`lvl_nonempty_iff`。
- 陷阱：`Nat.le_induction` 参数顺序不合用 → `Nat.exists_eq_add_of_le` + 对差归纳；`Nat.pos_pow_of_pos` 不存在 → `pow_pos`。
- 记账：审计 2259→2265（6 条），266 模块 / 51854 行。

## 第三百零四批：配额补偿（`SelQuota.lean`）

- 新结果：`selAnswer_zero`、`selAnswer_mono`、**`min_quota_split`**、**`answer_card_branchB`**、**`min_consistent`**、`min_consistent_pass`。
- 意义：分支 B 的基数账 `|reps L| + min (k−|reps L|) |reps residual|` 与整体 `min k |reps U|` 一致——递归在基数上不丢东西。
- 陷阱：`Finset.eq_empty_iff_forall_not_mem` 无 `.mpr` 字段 → 改用 `answer_card_eq_min` + `Finset.card_eq_zero`。
- 记账：审计 2265→2271（6 条），267 模块 / 51936 行。结论仍为：**可信，未确认**。

## 第三百零五批：选择对象合一（`SelBridge.lean`，T1）

- 新结果：`repsAt_eq_repsOf`、**`selAt_eq_selAnswer`**（`selAt = selAnswer`）、`mem_selAt_iff`、**`selAt_eq_selRec`**（燃料 `|Bv|` 时与 `selRec` 相等）、`card_Bv_le_degIn`、`sum_card_Bv_le`（`Σ_v |Bv| ≤ 2|B|`）。
- 意义：第 292–304 批的抽象选择账目与 §3.2 的逐顶点具体选择（排序取前 `k`）在语义上打通；`selRec` 是被计数的那种过程。
- 边界：`sortReps` 的排序本身未计入比较数（`selAt` 的排序是非计算演示），B2 不变。
- 记账：审计 2271→2277（6 条），268 模块 / 52121 行。

## 第三百零六批：驱动器数据由调度产出（`BatchProc.lean`，T2）

- 新结果：`cbatch`／`Bcanon`、`scanOfSlot_eq_sort_cbatch`、`cbatch_cover`、`batchAt_eq_Bv`、**`supply_of_card_gt`**（`|Bv| > |P|−1` ⟹ 本轮供给存在）、`DriverCall.ofCbatch`／`ofCbatchOfSize` 及其 `_hB`／`_sc`。
- 意义：`DriverCall` 的批次不再是自由数据——由 `slot` 唯一确定；供给前提有可机检的充分条件。
- 边界：调度与供给的**联合**选择仍未闭合（B6）：`slot` 需同时让每轮每顶点有非森林入射边。
- 记账：审计 2277→2286（9 条），269 模块 / 52308 行。

## 第三百零七批：调用树骨架（`CallTree.lean`，T3）

- 新结果：`CallTree`（节点＝调用＋孩子返回 `F₁`＋逐边孩子证书＋孩子列表）、**`WF.height_le`**（孩子严格变小 ⟹ 树高 `≤ |E₀|+1`）、`map_totalCost_sum_le`、**`Half.total_le`**（每调用 `≤ c|E₀|`、孩子规模总和 `≤ |E₀|/2` ⟹ 树总代价 `≤ 2c|E₀|`）、`node_badFor`、**`allBadFor`**。
- 意义：§4 的分支递推在树对象上直接做掉；证书树每层坏轮无需外加假设。
- 边界：孩子证书的 `hmsf/hT/hconn/hspokeW` 仍由节点携带，**不是**从孩子运行结果推出（B1 其余，约 300–500 行）；`Half` 的数值来源是 §3.6（策略层已证）。
- 陷阱：`CallTree` 上的递归谓词（孩子列表元素非结构子项）经良基递归编译，`rfl` 不再展开——证明里用 `rw [WF]`／`rw [Half]`／`rw [totalCost]` 的等式引理。
- 记账：审计 2286→2291（5 条），270 模块 / 52457 行。

## 第三百零八批：逐调用账目接线（`KidData.lean`，T4）

- 新结果：**`inp_sub_cbatch`**（驱动的孩子输入 `inp r 0 ⊆ cbatch r`）、`kidBoundOfInp`（`roundIn := inp · 0`、`blkIn := ∅`）、`kidBoundOfBatches`（批次规模界 ⟹ `KidBoundCall`）、`display_of_driver_batches`／`work_linear_of_driver_batches`。
- 意义：p.24 输入计数的数据对象由真实批次产出；§3.6 的显示与工作量层直接消费 `|cbatch| ≤ 2(n−1)`。
- 边界：`|cbatch| ≤ 2(n−1)` 是论文的算法事实，本模型的逐顶点选择只给出 `O(n·quota)` 级界（B1 其余，约 200–400 行）；`hproj`（B8）不变。
- 记账：审计 2291→2296（5 条），271 模块 / 52610 行。

## 第三百零九批：§4→§3.6 显示接口（`ContractDisplayR2.lean`，T5／R2）

- 新结果：**`contract_answer_display`**（`|answer| ≤ (1/8)|E₀| + 2√(|E₀||P|)`）、`contract_display_shape`（任意 `C ≥ 2`）、`contract_display_r2_constants`、**`contract_display_r2`**（形状＋常数）。
- 意义：§4 的答案满足 §3.6 三桶显示的**形状与常数**（`ε = 1/8`、`C = 2`、4 相位 `≤ 3/8`），且完全活在 `ContractOut` 上，不触碰 `hUkid`。
- 边界：**孩子输入方向仍是无解冲突**（`CallOut.not_subset_kidE_of_crossE` 等），R2 只是绕开而非解决；`hact` 仍为有界激活，B1/B2 不变。
- 记账：审计 2296→2300（4 条），272 模块 / 52717 行。结论仍为：**可信，未确认**。

## 第三百一十批：覆盖式调用记录（`LooseCall.lean`，328 行）

- 新结果：**`LooseCall`**（`CallOut` 去掉 `hUkid`；孩子输入允许与 `U(F) = unsupp ∩ E₀` 重叠）、`cover_eq`、`biUnion_kidE_card`、**`partition_double`**（`|F|+|U|+|drop|+Σ|kid| = |E₀| + |U ∩ ⋃kid|`）、`partition_of_overlap_eq_empty`、`lhs_le_add_overlap`、**`sum_kidE_le_U`**、**`lhs_le_two_U`**（`kid ⊆ U` ⟹ 左边 `≤ |F| + 2|U|`）、`crossE_subset_U`、`reindex`；`CallOut.toLoose`、`CallOut.toLoose_overlap_eq_empty`、`CallOut.toLoose_partition`。
- 意义：把第 309 批记为「无解冲突」的东西定位到**接口约定**：论文 §1.6 的显示行是允许重计的计数上界（`2W`：`|U(F)| ≤ W` 与「被拒绝标签首次无效投影新插入一次」各一次），唯一排他性是「each entering label goes to at most one child」；`hUkid`（孩子 ∩ `U(F)` = ∅）是划分化时引入的强化，故与 §4 的 `crossE ⊆ U` 必然冲突。宽松接口下 `partition_double` 把重计精确量化成 `|U ∩ ⋃kid|`，严格记录是零重叠特例（`toLoose_partition` 退化回 `partition_eq`）。
- 边界：本批只到接口层。「驱动 → `LooseCall`」（派发边入孩子，§3.6 递归不再是空转）与「§4 → `LooseCall`」（`kidE` 取跨边的一份划分）是后续批次；`Σ|kid| ≤ |U|` 接回 §3.6 显示数值输入亦未做。B1 其余、B2 不变；**未废除任何已验证命题**——`hUkid` 是严格构造的真实性质，`ContractStrategy` 的 no-go 定理继续为真（它们只说明严格记录不能是 §4 的父调用）。
- 记账：审计 2300→2310（10 条），272→273 模块、52717→53045 行。结论仍为：**可信，未确认**。

## 第三百一十一批：驱动 → 覆盖式调用（LooseRounds.lean，174 行）

**新结果**
- `CallOut.RoundData.toLoose`：把一次驱动的轮数据转成论文口径的 `LooseCall`。孩子 `kidE p = (inp p − F) ∩ E₀`（派发而未保留者——「旧森林＋新标签」），`kidV p = P′`（共享门户集副本），`drop = E₀ \ (F ∪ unsupp ∪ ⋃kid)`（被 `F` 支持而丢弃者）。14 个字段逐一验证：`hFsub/hforest/hFcard` 取自 `RoundData`，`hkidEdisj` 取 `hdisj`（`Set.PairwiseDisjoint` 逐点展开），`hdrop_supp`／`hcover` 对四路覆盖逐支处理，`hshrink` 由 `hbudget`（`Σ const = |Fin(t²)×ι|·|P′|`）。
- `toLoose_U`／`toLoose_F`（`rfl`，保留集与森林不变）；`kidOf_subset_inp`／`kidOf_sdiff`（孩子 ⊆ 该轮派发输入、且相对 `F` 是新增）。
- `sum_kidE_le_sum_inp`、`toLoose_lhs_le_inp`：显示左边 `|F|+|U|+Σ|kid| ≤ |F|+|U|+Σ|inp|`——把 `Σ|kid|` 的计数交给 B1(ii) 的每轮输入界（`KidBoundCall.hround`）。
- `DriverCall.toLoose`（`ι = Fin 1`）、`toLoose_U`、`toLoose_kidE_sub_cbatch`：驱动实例化，孩子输入落在该轮批次 `cbatch` 里（经 `KidData.inp_sub_cbatch`）。

**意义**：第 310 批的宽松接口在驱动侧有了非空转的实例——孩子的递归输入不是空转（等于派发未保留边），且 `Σ|kid|` 直接受每轮批次计数约束。§3.6 的显示层因此可沿 `U` 的 `2W` 形状组装（第 313 批）。

**边界**：`|cbatch| ≤ 2(n−1)` 是 §3.2 选择层的产物（`KidBoundCall.ofForests`＋`InputCount.card_roundIn_le`），不是 `RoundData` 的字段；本批不把它塞进字段，第 314 批机检「`RoundData` 本身不界 `inp`」的缺口。B1(i) 子调用对象、B2（RAM 模型）均不变。

**记账**：审计 2310→2320（10 条），273→274 模块、53045→53219 行。结论仍为：**可信，未确认**。

## 第三百一十二批：§4 → 覆盖式调用（LooseContract.lean，152 行）

**新结果**
- `ContractOut.toLoose`：§4 节点 → `LooseCall G Unit`。森林 `F 2`（`isForest_fTwo` 取 `isForest_phaseChain`；`fTwo_subset` 由 `hstep`+`phaseIn_subset`；`card_fTwo_le` 取 `card_le_card_of_isForest_of_ends` + `hPE`），孩子 = 全部跨边 `crossE G (F 2) E₀`，`kidV = repSet`（`hshrink` 取 `smallV`），`drop` = 被 `F 2` 支持、又不在 `F 2`∪跨边里的实例边；`hcover` 对「`F 2`／跨边／被支持／未被支持」四路分类逐支验证。
- `toLoose_F`／`toLoose_U`（`rfl`）；**`kid_subset_U`**（跨边 ⊆ `unsupp ∩ E₀`）；**`lhs_le_two_U`**（`|F 2|+|U|+|crossE| ≤ |F 2|+2|U|`，论文 `2W` 在 §4 节点上）；`card_F_add_cross_le`（`|F 2|+|crossE| ≤ |E₀|`）；`answer_card_le_lhs`（`B ⊆ crossE` ⟹ `|answer| ≤ |F 2|+|crossE|`）。

**意义**：第 310 批冲突的两侧都有了非空转实例：驱动侧（311）孩子 = 派发未保留者，§4 侧（312）孩子 = 全跨边且 ⊆ `U`。`2W` 路线在 §4 可用、在驱动不可用——由 314 的实例机检。

**边界**：跨边以整体作孩子输入（§4 子调用在全跨边实例上求 MSF），正是论文口径；B1(i) 子调用对象、B2 不变。

**记账**：审计 2320→2330，274→275 模块、53219→53371 行。

## 第三百一十三批：LooseCall 的 §3.6 显示与 §4 数值接线（LooseDisplay.lean，177 行）

**新结果**
- **`LooseCall.lhs_le_display`**：`hkidU`（孩子 ⊆ `U`）、`hnm`（`|P| ≤ 2|E₀|`）、`hU`（`|U| ≤ 10t²√(|E₀||P|)+4|E₀|/t`）⟹ `|F|+|U|+Σ|kid| ≤ (8/t)|E₀| + (√2+20t²)√(|E₀||P|)`。`|F| ≤ |P|`（`hFcard`）与 `|P|/√2 ≤ √(|E₀||P|)`（由 `hnm` 平方开根）合成 `|F| ≤ √2√(|E₀||P|)`。
- `LooseCall.lhs_le_display_of_eps`：任意 `ε ≥ 8/t`、`C ≥ √2+20t²` 的形状版本。
- **`ContractOut.lhs_le_display`**、**`ContractOut.answer_le_display`**：§4 的应答 `answer` 满足 §3.6 显示形状（`ε = 8/t`，`C = √2+20t²`）。

**意义**：「4 ↔ 3.6」的数值一侧闭合——§4 的孩子（跨边）与 `U` 的重叠由 `2W` 吸收（`lhs_le_two_U`），`|U|` 由 §3.3 保留集计数供数，`answer` 的规模进入显示。

**边界**：单节点（一次调用）显示；链式组装为已机检的 `display_of_strategy_of_nat_counts`（`t_d = γ(d+1)³`）。`|U|` 上界作为前提（§3.3 的 `lost`→`card_U_le_lost` 等是历史侧接口）。驱动侧不走 `2W`（孩子含被支持边），走 311 的 `toLoose_lhs_le_inp`→B1(ii)，两条路线在 `hrounds` 前提合流。

**记账**：审计 2330→2334，275→276 模块、53371→53548 行。

## 第三百一十四批：B1(ii) 缺口的机检反驳（InpGap.lean，155 行）

**新结果**
- `Gpar5`（3 顶点、5 条平行边、权重 0）、`Gpar5_forest_single`、`Gpar5_supported`（单边 `{0}` 支持全部边）。
- **`RD5`**：合法 `RoundData`——`F = {0}`、唯一孩子拿走全部 5 条边、`P′ = ∅`（预算 `0 ≤ 3`）；`RD5_F`、`RD5_U_empty`、`RD5_kidE_card`（每个孩子输入 4 条）。
- **`roundData_inp_unbounded`**：`2(|P|−1) = 4 < Σ|inp| = 5`——**`RoundData` 的字段不能推出每轮输入界**。
- **`RD5_lhs_not_two_U`**：同实例 `|F|=1`、`|U|=0`、`Σ|kid|=4`，`|F|+|U|+Σ|kid| ≤ |F|+2|U|` 为假——`2W` 前提在驱动侧可满足性上失败。

**意义**：B1(ii) 的每轮界必须来自 §3.2 调度语义（`KidBoundCall.ofForests` 的 `hround`/`hblk` 分解 + `InputCount.card_roundIn_le`/`card_blkIn_le`），正向链路 `KidBoundCall.hrnd`→`display_of_strategy_of_nat_counts` 已机检；本批把「不能从 `RoundData` 单字段白拿」变成机检结论。同时机检了驱动/§4 两条路线的分界（314 的反例即分界实例）。

**边界**：只做缺口的反驳与分界实例；不声称驱动侧可从 `RoundData` 推出输入界；B1(i)、B2 不变。

**记账**：审计 2334→2342，276→277 模块、53548→53703 行。

## 第三百一十五批：B1(i) 子调用契约对象（ChildCallObj.lean，约 200 行）

**新结果**
- **`KidAnswer`**：子调用返回什么——实例 `S`、森林 `F₁`、`IsMSFOf G S F₁` 见证、`σS`（辐条 ∈ `S`）、门户阈值连通 `conn`、逐 `S` 辐条界 `spokeW`。
- **`ChildCerts.ofKidAnswers`**：历史事实（`hcons`）+ 每边合同 ⟹ `ChildCerts`；门户 MSF `T`／`hT` 由 `exists_isMSFOf` **选出**，不是假设——`ChildCerts` 的数据被真正削减。
- `DriverCall.childCertsOfAnswers`（`hcons` 取 `history_consistent`，`hspoke` 取 `history_spoke_incident`）、`badFor_of_kidAnswers`。
- `CallTree.nodeOfAnswers`／**`nodeOfAnswers_allBadFor`**：调用树节点由合同直接组装并满足本级 `AllBadFor`。
- **`return_not_determined_by_instance`**：`Gpath3`（3 顶点 2 边路径）上实例 `{0}`：`{0}` 是 MSF、`∅` 不是——子调用的返回不是实例的函数，`msf` 是真正的返回证书。

**意义**：B1(i) 的对象层到位——父方消费的是「返回证书」而非「实例的函数」；第 316 批把这条链接到 §3.5 计数与 §3.6 显示。

**边界**：产出这些合同需要子调用的递归运行（`hproj` 属 B8 投影接口，增广历史约 300–500 行未写）；本批只做对象与装配。

**记账**：审计 2342→2349，277→278 模块、53703→53903 行。结论仍为：**可信，未确认**。

## 第三百一十六批：B1(i) 的消费侧——合同 ⟹ §3.5 计数 ⟹ §3.6 显示（KidAnswerCount.lean，280 行）

**新结果**
- **`card_U_le_lostOn_of_kidAnswers`**：`RoundData.card_U_le_pred` + `badFor_of_kidAnswers` ⟹ `|U(F)| ≤ lostOn`（§3.3↔§3.5 接缝，`EvidenceOn` 之外的路）。
- `evidenceOn_of_kidAnswers`（`evidenceOn_of_childCerts` 直连）、**`card_U_le_number_bound_of_kidAnswers`**：逐调用 §3.5 计数 `|U(F)| ≤ 10t²√(|E₀||P|) + 4|E₀|/t`，**不需要** `EvOn`／`agree`。
- `herrU_strategy_of_kidAnswers`／`herrU_chain_of_kidAnswers`：策略层与层级链（`t_d = γ(d+1)³`）的保留集计数。
- **`display_of_driver_of_kidAnswers`**／**`work_linear_of_driver_of_kidAnswers`**：§3.6 显示与线性工作量，前提只剩 p. 24 输入计数 `KB` 与逐调用层级识别 `htd`——采样证据被孩子合同取代。

**意义**：`display_of_driver_derived` 的 `EvOn`＋`agree` 两条前提在 B1(i) 路线下消失；孩子合同直接成为 §3.5 的估计表来源。

**边界**：合同的产出（子调用递归运行）仍未写；`hgood`、`KB`、`htd` 仍是前提（各有已机检的产出路线）。

**记账**：审计 2349→2356，278→279 模块、53903→54183 行。结论仍为：**可信，未确认**。

## 第三百一十七批：B2 第一块——连通判定可计算、Kruskal 核心可执行（ConnDecide.lean，311 行）

**新结果**：`grow`／`reachN`／`reachC` 可计算闭包；`reachC_fixpoint`（不变即永不变 ⟹ `|V|` 轮必达不动点）、`reachC_iff`（闭包成员 ⟺ `Conn`）、`instDecidableConn`（`Decidable (Conn G F u v)` 的判定码是计算）；`stepK`／`KK`（成员测试取代 `if ¬ Conn`）与 `stepK_eq`／`KK_eq_K`（等于 `step`／`K`）、`isMSFOf_KK`／`exists_isMSFOf_KK`（可执行排序扫描输出是 MSF）；7 条 `decide` 内核见证（`Gpc` 三点路径）。

**复核**：`K`／`step` 的语义未变；新实例不与既有 `Classical.propDecidable` 冲突（更具体的头部优先，旧文件已编译不受影响）。

**边界**：`selAt`／调度／驱动仍 `noncomputable`；无 RAM 代价模型，故「线性时间已机检」仍不成立（B2 其余）；`hproj`、B1 其余、义务 4 不变。

**记账**：审计 2356→2363，279→280 模块、54183→54494 行。结论仍为：**可信，未确认**。

## 第三百一十八批：B2 第二块——单位代价模型与带计数的可执行 Kruskal（CostModel.lean，203 行）

**新结果**：`Op`／`Op.cost`／`cost`；`reachCW_fst`／`reachCW_work`（每轮 `|F|` 次测试，共 `|V|·|F|`）；`stepKW_work`（`|V|·|F|+1`）；`KKW_fst`（与 `KK` 同值）、`KKW_isMSFOf`；**`KKW_bound`／`KKW_bound_univ`**（`≤ |l|·(|V|·|E|+1)`）；`cost_trace_KKW`；`decide` 见证 4 条。

**复核**：`KKW` 的计数与第 317 批的闭包实现逐步对应（`stepKW` 调 `reachCW` 后加一次成员测试）。

**边界**：本批给出的是**二次**上界（每轮全扫 `F`）；论文的线性时间经 Pettie–Ramachandran [PR02] 归约（外部引用、未机检），**不要求我们实现任何连通结构**；若要让本层可执行 Kruskal 近线性，需要均摊近常数的连通结构（并查集——自建实现层），其代价分析未写（约 600–900 行，仍带 log 因子）。论文无 RAM 模型，「论文的线性时间已被机检」仍不可达；`hproj`、B1 其余、义务 4 不变。

**记账**：审计 2363→2372，280→281 模块、54494→54697 行。结论仍为：**可信，未确认**。

## 第三百一十九批：B1(i) 合同的非空性（KidAnswerWitness.lean，144 行）

**新结果**：
- **`KidAnswer.ofForest`**（叶子构造）：森林子实例返回 `F₁ = S`（`IsMSFOf.self_of_forest`），
  只需门户阈值连通（`Conn (portalGraph G σ) …`）与逐 `S` 辐条界两条前提；`hσ` 把历史辐条
  改写为 `σ`。递归产出的基例。
- **具体见证** `GparW`（`Fin 2 → Fin 2`，两条平行边 `0—1`，权 `0`、`1`）：`σW ≡ 0`、
  `e = 1`、`S = F₁ = {0}`、单轮历史 `HW`（辐条常 `0`、森林空、动作 `project`）。
  机检 `portal_W_0 : portal GparW σW 0 = 1`、`portal_W_1 : portal GparW σW 0 = 0`、
  `GparW_forest_single`、`conn_demo_W`（门户图边上 `1—0` 一步）、`spokeW_demo_W`，
  从而 **`kidAnswer_demo : KidAnswer GparW HW 1 (0,0)`**；投影 `kidAnswer_demo_S`、
  `kidAnswer_demo_F`、`kidAnswer_demo_msf` 均 `rfl`。
- **非平凡性** `demo_portal_ne_W`：两个门户不同（`1 ≠ 0`），故 `conn_demo_W` 不是 `refl`。

**复核**：`Axioms.lean` 追加 10 条，AX=0；新条目只依赖 `propext / Classical.choice /
Quot.sound`；全库 0 `sorryAx`。文件与伞模块逐文件 `lake env lean` 通过。

**边界**：合同**可满足**已机检（此前无见证，风险是空真）；但**一般产出**——每个子实例递归
运行、返回 `IsMSFOf G S F₁` 并满足门户连通——仍需真正的过程对象（约 300–500 行未写）；
`hproj` 属 B8 增广历史问题。义务 4 不在范围。名字冲突修正：`AugNotForest.Gpar2`（全 0 权）
已存在，本批图示改名 `GparW`。

**记账**：审计 2372→2382，281→282 模块、54697→54844 行。结论仍为：**可信，未确认**。

## 第三百二十批：B2 第三块——并查集核心（UnionFindCore.lean，168 行）

**新结果**：
- `UF V`（`par : V → V`、`rk : V → ℕ`、`step_le : ∀ x, par x = x ∨ rk (par x) < rk x`）；`anc`（第 `n` 代祖先）。
- **`anc_rank_lt`**：若前 `n` 步都没有不动点，则 `rk (anc n x) + n ≤ rk x`——秩沿父链严格降，故迭代至多 `rk x` 步必须停。
- **`anc_succ'`**：`anc (k+1) x = anc k (par x)`（父结点并入代数）。
- 带燃料查找 `findNat`／`find`（燃料 `rk x + 1`）：`findNat_of_root`（根立即返回）、**`findNat_fix`**（若前 `n` 步内存在不动点，则返回值是不动点——对 `n` 归纳、`x` 泛化）、**`exists_fix_anc`**（`rk x + 1` 步内必有不动点，否则与 `anc_rank_lt` 矛盾）。
- **`find_fix`**（`find` 返回根）、`find_of_root`、**`find_idem`**。
- 三点链实例 `U3`（`0 → 1 → 2`，秩 `2,1,0`）：`U3_find_zero : find 0 = 2`、`U3_find_two`、`U3_idem`，均内核 `decide`。

**复核**：`Axioms.lean` 追加 12 条，AX=0；仅三条标准公理，0 `sorryAx`；文件与伞模块逐文件 `lake env lean` 通过，**无警告**（`if_neg`／`push_neg` 改用 `ite_eq_right`／`push Not`）。

**边界**：仅有**单次查找**的终止与正确性。`union`（按秩合并、根重定向后重建 `step_le`）、路径压缩与逆 Ackermann 分摊分析、「`find u = find v` ⟺ 已取边集上 `Conn`」的 Kruskal 接口仍未写（约 300–500 行）；`selAt`／调度仍 `noncomputable`；义务 4 不在范围。

**记账**：审计 2382→2394，282→283 模块、54844→55012 行。结论仍为：**可信，未确认**。

## 第三百二十一批：B2 第四块——无环不变量与 `|V|` 步查找（UFAcyclic.lean，154 行）

**新结果**：
- `Acyclic U := ∀ x k, 0 < k → anc k x = x → par x = x`（沿父链回来只能是根）；`anc_add`：`anc (i+k) x = anc k (anc i x)`。
- **`anc_ne_of_no_fix`**：前 `n` 步无不动点 ⟹ `anc i x ≠ anc j x`（`i<j≤n`）——相等即正长度回路，而无环性说回路只能是根。
- **`exists_fix_anc_card`**：无环 ⟹ `|V|` 步内必有不动点（鸽笼：`Fin (|V|+1) → V` 的祖先映射单射并与 `Fintype.card_le_of_injective` 矛盾）。
- `findC`（燃料 `|V|`）、**`findC_fix`**、`findC_of_root`、**`findC_idem`**。
- `U3`（`0 → 1 → 2`）的无环性：`U3_par0/1/2`、`U3_anc_of_zero/one/two`、`U3_anc_ne_zero/one`、**`U3_acyclic`**；`U3_findC_zero`／`U3_findC_idem` 内核 `decide`。

**复核**：`Axioms.lean` 追加 12 条（其中 `Acyclic` 是定义，审计输出「does not depend on any axioms」），AX=0；0 `sorryAx`；文件与伞模块逐文件通过，**无警告**。

**边界**：`union` 保持无环（合并两个不同根；`find u = find v` 的判定正是为此）与路径压缩/逆 Ackermann 分摊分析仍未写；「`find u = find v` ⟺ 已取边集上 `Conn`」的 Kruskal 接口未写（合计约 300–500 行）。`selAt`／调度仍 `noncomputable`；义务 4 不在范围。

**记账**：审计 2394→2405，283→284 模块、55012→55166 行。结论仍为：**可信，未确认**。

## 第三百二十二批：B2 第五块——查找的计数版（FindCost.lean，84 行）

**新结果**：
- `findNatW`：带计数的可执行查找（每进入一次调用记一次根测试）。
- **`findNatW_fst`**：与 `findNat` 同值；**`findNatW_work`**：测试次数 ≤ 燃料。
- `findCW`（燃料 `|V|`）：**`findCW_fst`**（与 `findC` 同值）、**`findCW_work : ≤ |V|`**、`findCW_fix`（无环时返回根）。
- `U3_findCW_zero : findCW 0 = (2, 3)`（内核 `decide`）、`U3_findCW_work`。

**复核**：`Axioms.lean` 追加 7 条，AX=0；仅三条标准公理，0 `sorryAx`；文件与伞模块逐文件通过，无警告。

**边界**：单次查找的代价上界 `|V|` 已机检；无压缩时最坏线性，Kruskal 的线性时间仍需路径压缩与逆 Ackermann 分摊（约 600–900 行）；`union` 接口、「`find u = find v` ⟺ `Conn`」未写。义务 4 不在范围。

**记账**：审计 2405→2412，284→285 模块、55166→55250 行。结论仍为：**可信，未确认**。

## 第三百二十三批：B2 第六块——并操作保持无环（UFUnion.lean，185 行）

**新结果**：`orbit`（父函数迭代，`orbit_add`）；`OrbitAcyclic` 与 `UF.acyclic_iff`；`UF.link`（`b↦a`）；`orbit_link_of_avoid`／`orbit_link_a`／`orbit_link_b`；**`UF.link_orbitAcyclic`**（两相异根相连保无环；分「不碰 b」与「首次命中 b 于最小 j」两支）；`UF.link_acyclic`；`Uz` 平坦结构见证与 `decide` 轨道值。

**复核**：追加 13 条审计（`Uz` 为定义，输出「does not depend」），AX=0，0 `sorryAx`，文件与伞模块通过、无警告。

**边界**：`link` 只是父函数的无环性，尚未包装成 `UF`；路径压缩/逆 Ackermann、Kruskal 接口未写。义务 4 不在范围。

**记账**：审计 2412→2424，285→286 模块、55250→55435 行。结论仍为：**可信，未确认**。

## 第三百二十四批：B2 第七块——可执行的并查集折叠（KruskalUF.lean，220 行）

**新结果**：原始版 `linkp` 及其全部轨道/无环引理；`findOf p x = orbit p |V| x`；`orbit_exists_fix`（鸽笼）、`findOf_fix`（不动点吸收）；**`kpar G l p`**（Kruskal 折叠：根同丢边、否则连根，纯函数）；**`kpar_orbitAcyclic`**；见证 `Gp2`（两条平行边：第一条连根、第二条识别为环、折叠后无环），均内核可算。

**复核**：追加 11 条审计，AX=0，0 `sorryAx`，无警告。

**边界**：`kpar` 与 `Conn` 的语义等价（接受 ⟺ 不成环、接受边集 ↔ `Finset E`）未写；路径压缩/逆 Ackermann 未写；`selAt`／调度仍 `noncomputable`。义务 4 不在范围。

**记账**：审计 2424→2435，286→287 模块、55435→55655 行。结论仍为：**可信，未确认**。

## 第三百二十五批（KruskalConn，333 行）

**新结果**：并查集折叠与 `Conn` 的语义对接。

- 根唯一性：`orbit_stab`（不动点后轨道冻结）、`orbit_of_fix`、`findOf_of_fix`、`findOf_par`（父步不改根）、`findOf_orbit`（沿轨道移动不改根）、`findOf_eq_of_reach_fix`（能走到的不动点就是根）、`findOf_eq_iff_meet`（根相同 ⟺ 两条轨道相遇）。
- `findOf_linkp`：连根 `b ↦ a` 后 `findOf' x = if findOf x = b then a else findOf x`。证明用「首次命中 `b` 于最小 `j ≤ |V|`」；关键分支 `j = |V|` 由 `findOf'` 的不动点性导出 `a = b` 矛盾，故 `j < |V|`，此后恒为 `a`。
- `kfold G l p F`：同时携带父函数与接受边集（`Finset E`）的折叠（纯函数，`DecidableEq E`）。
- `kfold_step_inv`：一步的不变式保持。方向 `Conn ⟹ 根同` 对 `Conn` 归纳（新边两端都算到 `a`；旧边上用原不变式）；方向 `根同 ⟹ Conn` 沿 `p'` 轨道逐步走，每步的父子关系要么是 `p` 步（原不变式 + `Conn.mono`），要么是 `b ↦ a`（由 `dst ~ b`、`src ~ a` 与边 `e` 三段拼接）。
- `kfold_conn`／`kruskal_conn`：**从 `id, ∅` 出发折叠后 `Conn G F u v ↔ findOf p u = findOf p v`**，即「`find u = find v` ⟺ 连通」。
- `kfold_forest`／`kruskal_forest`：接受边集是森林。接受时 `hsame : findOf src ≠ findOf dst` 直接给出 `IsForest.add` 所需的两条前提（`src ≠ dst` 与 `¬ Conn`）。
- `kfold_accept_iff`：任意中间状态，「根同」⟺ 该边两端在已接受边集中已连通（**丢弃 ⟺ 成环**）。
- 见证：`kruskal_Gp2_conn`（首边接受后 `0`、`1` 连通）、`kruskal_Gp2_parallel`（第二条平行边判为环），均 `decide` 内核通过。

**复核**：追加 20 条审计，AX=0，0 `sorryAx`。

**边界**：Kruskal 的最优性（按权排序后选边 ⟹ `IsMSFOf`）需要交换论证，未写；路径压缩与逆 Ackermann 分摊未写；`selAt`／调度／驱动仍 `noncomputable`。义务 4 不在范围。

**记账**：审计 2435→2455，287→288 模块、55655→55988 行。结论仍为：**可信，未确认**。

## 第三百二十六批（UFCompress，143 行）

**新结果**：路径压缩的语义。

- `compress p x := fun y => if y = x then findOf p x else p y`，定义上即 `linkp p (findOf p x) x`。
- `compress_eq_self`：`findOf p x = x` 时压缩是恒等（需无环性才得 `p x = x`）。
- `compress_orbitAcyclic`：压缩保无环。顺带发现 `linkp_orbitAcyclic` 的 `hb : p b = b` 假设从未被使用（`orbit_linkp_b` 也不需要它），已删除，使引理更强；`kpar_orbitAcyclic` 与第 325 批的调用相应简化。
- `compress_findOf`：**压缩不改任何节点的根**。分两种：`y` 的 `p`-轨道在前 `|V|` 步内碰到 `x`（首次命中 `j`；若 `j = |V|` 则 `findOf'` 的不动点性是 `a = x`，与 `x` 非根矛盾；故 `j < |V|`，此后恒在 `a = findOf p x`；并用 `orbit_add` + `findOf_par` 证明 `findOf p y = a`），或碰不到（`linkp` 逐点等于 `p`，`orbit_linkp_of_avoid` 给出轨道不变）。
- `compress_one_step`：压缩后 `x` 一步到根（`orbit (compress p x) 1 x = findOf p x`）。
- 见证：`Fin 3` 上 `P3 := linkp (linkp id 1 2) 0 1`（即 `2 ↦ 1 ↦ 0`），`P3_find2`、`P3_step_before`（`2 ↦ 1`）、`P3_step_after`（压缩后 `2 ↦ 0`）均 `decide` 内核通过；`P3_compress_acyclic` 经一般引理。

**复核**：追加 15 条审计，AX=0，0 `sorryAx`。

**边界**：逆 Ackermann 分摊（秩+势函数）未写；本库 `UF` 的秩条件只是 `step_le` 的弱形式，均摊上界无法在此口径下陈述。义务 4 不在范围。

**记账**：审计 2455→2470，288→289 模块、55988→56131 行。结论仍为：**可信，未确认**。

## 第三百二十七批（KruskalSpanExec，97 行）

**新结果**：可执行折叠 `kfold`/`kruskal` 的生成性（对第一百七十六批 `K` 累加器口径的复证）。

- `kfold_subset`：`F ⊆ (kfold G l p F).2`（只增不减）。
- `kfold_spanning`：对每条 `e ∈ l` 且非自环，终集连通 `src e`、`dst e`。接受时取 `Conn.step` + 单调性；丢弃时 `hsame` 经不变式变成 `Conn F`；递归带子由归纳假设直接承袭（目标是同一折叠结果，无需再单调）。
- `kruskal_spanning` / `IsSpanningForestOn` / `kruskal_spanning_forest`：`kruskal G l` 是边表 `l` 的生成森林（森林 ∧ 连起表内全部非自环边）。
- 见证：`kruskal_Gp2_card`（`(kruskal Gp2 [0,1]).2.card = 1`）、`kruskal_Gp2_span1`（被丢弃的平行边两端仍连通），`decide` 内核通过。

**复核**：追加 7 条审计，AX=0，0 `sorryAx`。

**边界**：生成性是「对边表」而非「对 `G` 全部边」（需边表 = `Finset.univ`）；`IsMSFOf` 的权重最小性（交换论证）仍未写；路径压缩的均摊分析未写。义务 4 不在范围。

**记账**：审计 2470→2477，289→290 模块、56131→56228 行。结论仍为：**可信，未确认**。

## 第三百二十八批（KruskalMSF，80 行）

**新结果**：可执行折叠的输出即 `K` 累加器——B2 的权重最小性由此接通。

- `kfold_eq_K`：在不变式状态（`OrbitAcyclic p`；「`findOf p u = findOf p v` ⟺ `Conn G F u v`」）上，`(kfold G l p F).2 = K G l F`。逐边归纳：拒绝分支用 `ite_eq_left` 与 `step_reject`；接受分支用 `ite_eq_right`、`step_accept` 与 `kfold_step_inv` 更新不变式。
- `kruskal_eq_K`：`(kruskal G l).2 = K G l ∅`（`id`／空集，`conn_empty_eq` + `findOf_id`）。
- `kruskal_isMSF`：`Sorted G l` 且 `l` 覆盖全部边 ⟹ `IsMSF G (kruskal G l).2`——重写为 `K` 后直接调用既有 `Greedy.kruskal_correct`，交换论证不重写。
- 见证：`kruskal_Gp2_eq_K`、`kruskal_Gp2_isMSF`（两平行边，排序与全表前提显式给出）。

**复核**：追加 5 条审计，AX=0，0 `sorryAx`。

**边界**：只覆盖「单次静态有序扫描」一句；`Sorted` 对并列权重不作要求。驱动循环（轮／批／门户接线，B1/B6/B8）、路径压缩均摊、`selAt` 可执行化（`ℝ` 权重需判定参数）不在本批；无 RAM 模型，「线性时间」不可达。义务 4 不在范围。

**记账**：审计 2477→2482，290→291 模块、56228→56308 行。结论仍为：**可信，未确认**。

## 第三百二十九批（StepDataKid，106 行）

**新结果**：`KidAnswer` ⟷ `StepData` 双向对接，父步消费子方实际返回的 `F₁`。

- `StepData.ofKidAnswer`：以 `KidAnswer G H e (b,r)` 为数据组装 `StepData`——`S := K.S`、`F₁ := K.F₁`、`hmsf := K.msf`、`hσS := K.σS`；`es` 与 `hlift` 由 `K.conn`、`K.spokeW` 经 `liftsLe_of_childConnW` 构造（门户图 `S` 的 MSF 由 `exists_isMSFOf` 导出，仍非数据）。与第 245 批 `ofPortalReturn` 的区别：不再重新挑选森林，`hret`／`hsub` 针对子方返回的边集。
- `KidAnswer.ofStepData`：反向提取——`conn := D.portal_conn hspokeW`（门户阈值连通从 `hlift` 读出）。
- `ofStepData_ofKidAnswer_S`／`_msf`：往返保持 `F₁`、`msf`（`es` 是重新选择的见证，不在合同内）。

**复核**：追加 4 条审计，AX=0，0 `sorryAx`。

**边界**：仅接口对接；子合同产出（递归运行返回合同）仍属 B1(i) 缺口，`hproj` 仍属 B8，`hcons`／`hfroz`／`hret`／`hsub` 是历史/时序事实。义务 4 不在范围。

**记账**：审计 2482→2486，291→292 模块、56308→56414 行。结论仍为：**可信，未确认**。

## 第三百三十批（SubgraphMSF，195 行）

**新结果**：子实例即子图，`MSF(G[S])` 由同一可执行 Kruskal 跑出。

- 子图构造：`SubE S := {e // e ∈ S}`，`subgraph G S`（端点/权重沿 `Subtype.val`）。
- 对应引理：`conn_subgraph`（连通双向）、`isForest_image`（正：子图森林的像森林）、`isForest_of_image`（反：按最大元归纳，像中最大边是桥）、`wsum_image`（权和一致）。
- `isSpanningForestOf_image_iff`：`IsSpanningForest (subgraph) T ↔ IsSpanningForestOf G S (T.image)`。
- `isMSFOf_image_iff`：`IsMSF (subgraph) T ↔ IsMSFOf G S (T.image)`；最小性的提升用 `T'.attach`（`Finset.attach_image_val`）。
- `isMSFOf_kruskal_image`：子实例完整有序边表上跑第 328 批 `kruskal`，输出即 `G[S]` 的 MSF。
- `exists_isMSFOf_exec`：存在性由运行算法重新证出（与 `exists_msfof` 的极大像论证互检）；`kruskal_demo_Gp2` 显式边表运行例。

**复核**：追加 9 条审计，AX=0，0 `sorryAx`。

**边界**：`KidAnswer` 的其余三项（`σS` 辐条落点、`conn` 门户阈值连通、`spokeW` 权界）仍属父方派发/几何事实与子方递归过程，尚未由运行产出；`hproj` 仍属 B8。义务 4 不在范围。

**记账**：审计 2486→2495，292→293 模块、56414→56609 行。结论仍为：**可信，未确认**。

## 第三百三十一批（KruskalSubgraphBridge，136 行）

**新结果**：子图 Kruskal 与 `K` 累加器逐轮对账；`KidAnswer.msf` 由代码产出。

- `image_K_subgraph`：`(K (subgraph G S) l F).image val = K G (l.map val) (F.image val)`；接受/拒绝由 `conn_subgraph` 同步（接受分支用 `← Finset.image_insert`）。
- `kruskal_image_eq_K`：`(kruskal (subgraph G S) l).2.image val = K G (l.map val) ∅`（经第 328 批 `kruskal_eq_K`）。
- `Sorted.map_image_val`：排序性沿 `Subtype.val` 映射转移（`Sorted.cons` + 后缀 `Sorted.tail`，后者复用 `KruskalBanded` 的既有版本）。
- `isMSFOf_kruskal_image'`／`isMSFOf_kruskal_cover`：与第 177 批 `isMSFOf_K` 的耦合检查——两条独立路线得出同一 MSF 结论（`[Nonempty E]` 为 `isMSFOf_K` 的既有实例参数）。
- `KidAnswer.ofKruskal`：`msf := isMSFOf_kruskal_image`、`F₁ := kruskal` 输出；`ofKruskal_F₁` 给出 `F₁ = K G (l.map val) ∅`。

**复核**：追加 7 条审计，AX=0，0 `sorryAx`。

**边界**：`σS`／`conn`／`spokeW` 的产生（子递归过程与派发几何）仍未形式化，`hproj` 仍属 B8。义务 4 不在范围。

**记账**：审计 2495→2502，293→294 模块、56609→56745 行。结论仍为：**可信，未确认**。

## 第三百三十二批（ProjectReduce，103 行）

**新结果**：`hproj` 在门户阈值分支（`pE ≤ w(e)`）上由历史事实推出，不再是算法义务。

- `History.pref_project_iff`：一致史 ⟹（记 `project` ⟺ `¬ prefFind`），经 `actOf_find`／`actOf_project`。
- `History.prefFind_def'`：`prefFind` 四项（缺辐条／缺辐条／门户相同／低于 `pE` 已连通）。
- `History.pref_project_of_unsupp_le`：辐条关联 + `hsep`（两端门户不同）+ 该轮森林 ⊆ `F` + `pE ≤ w(e)` + `¬ supported G F e` ⟹ `pref = project`；第四项用 `belowLe` 的阈值单调性（`f ∈ forest ⊆ F` 且 `w f ≤ pE ≤ w e`）。
- `DriverCall.pref_project_of_unsupp_le`：`history_consistent`／`history_spoke_incident`／`history_forest_sub_F` 全部导出，只余 `hsep`、`hp`、`¬supported`（`[Nonempty E]` 为 `DriverCall` 既有实例参数）。

**复核**：追加 4 条审计，AX=0，0 `sorryAx`。

**边界**：`hsep` 是派发侧拓扑事实，本批不产出；一般分支 `pE > w(e)` 的 `hproj` 仍按义务记账（该分支由 `pE_gt_of_unsupp` 表明是 `StepData` 唯一可能的落点）。义务 4 不在范围。

**记账**：审计 2502→2506，294→295 模块、56745→56848 行。结论仍为：**可信，未确认**。

## 第三百三十三批（DriverKruskal，112 行）

- `DLMST.DriverCall.kidKruskal` — 逐边 `KidAnswer`，由子图可执行 Kruskal 产出。
- `DLMST.DriverCall.kidKruskal_F₁` — 返回森林 = `K G ((l e).map val) ∅`（复述第 331 批 `ofKruskal_F₁`）。
- `DLMST.DriverCall.childCertsOfKruskal` — `ChildCerts` 装配：`hcons`／`hspoke`／`hproj`／`hfroz` 全由驱动结构与第 332 批归约导出，`msf` 为代码产物。
- 输入（未解决）：`σS`／`conn`／`spokeW`、`hsep`、`hp`、`¬supported`、`hret`／`hsub`、`hBfroz`；一般分支 `hproj` 仍是 B8。
- 审计：2506→2509；模块 295→296；行数 56848→56960；`Axioms.lean` 退出码 0，0 sorryAx。

## 第三百三十四批（SepReduce，162 行）

- `History.prefFind_of_portal_eq`／`pref_find_of_portal_eq`／`portal_ne_of_project`／`project_iff_portal_ne`／`not_badProject_of_portal_eq` — 一致史里门户相撞与动作的精确关系；门户阈值分支 `project` ⟺ 门户相异（第 332 批归约是紧的）。
- `DriverCall.pref_find_of_portal_eq`／`portal_ne_of_hproj`／`project_iff_sep`／`badFor_imp_badFind_of_portal_eq` — 驱动层版本；门户相撞时坏轮只剩 `badFind`。
- `DriverCall.childCertsOfKruskal_of_hproj` — 第 333 批装配的 `hproj` 形状（`hsep` 由 `portal_ne_of_hproj` 导出），两形状可互换。
- 输入（未解决）：`hsep`／`hproj` 本身（等价义务：辐条门户不相撞）、一般分支 `hproj`、`σS`／`conn`／`spokeW`、`hret`／`hsub`、`hBfroz`。
- 审计：2509→2519；模块 296→297；行数 56960→57122；`Axioms.lean` 退出码 0，0 sorryAx。

## 第三百三十五批（DriverCanon，110 行）

- `Bcanon_one` — `t = 1` 的规范批次是整个实例。
- `exists_driverCall_one` — 单轮驱动器存在性：逐顶点入射数 `> |P| − 1` ⟹ `hsupply` 是定理。
- `Gpar4`／`Bv_Gpar4`／`RC` — 两点四平行边见证，`ofCbatchOfSize` 路线首次实例化（`hbig` 可判定并机检）。
- `RC_B`／`RC_supply`／`RC_history_consistent`／`RC_roundData_F_sub` — 装配链可用、供给非空真。
- 输入（未解决）：`hbig` 的一般调度存在性（B6）、`σS`／`conn`／`spokeW`、一般分支 `hproj`、`hret`／`hsub`、`hBfroz`。
- 审计：2519→2528；模块 297→298；行数 57122→57232；`Axioms.lean` 退出码 0，0 sorryAx。

## 第三百三十六批（ProjectNormal，121 行）

- `History.pref_project_iff_conn` — 三句式范式：`project` ⟺ 门户相异 ∧ 本轮开始时 `pE` 上不连通（全分支统一，无阈值前提）。
- `History.pref_find_of_conn`／`not_badProject_of_conn`；驱动层 `pref_project_iff_conn`／`pref_find_of_conn`／`not_badProject_of_conn`／`badFor_imp_badFind_of_conn`。
- 关系：第 332 批是可判定充分条件，第 334 批是门户项投影；一般分支 B8 现被写成单一算法义务「派发轮在返回之前」。
- 输入（未解决）：上述义务本身（增广史/调度不变式）、`σS`／`conn`／`spokeW`、`hret`／`hsub`、`hBfroz`。
- 审计：2528→2535；模块 298→299；行数 57232→57353；`Axioms.lean` 退出码 0，0 sorryAx。

## 第三百三十七批（ChildListing，122 行）

- `listingOf`／`listingOf_sorted`／`listingOf_mem` — 子实例完整有序边表由 `exists_listing` 选取，不再是输入。
- `kidForest`／`kidForest_eq_K` — 子方返回森林 = `S` 上可执行 kruskal 的像 = `K G (l.map val) ∅`。
- `DriverCall.kidKruskalOf`／`kidKruskalOf_F₁` — 逐边 KidAnswer：`σS` 由 `history_spoke_mem_B` + `hBS` 导出。
- `DriverCall.childCertsOfKruskalOf` — 最终装配形状：只剩 `hBS`／`hconn`／`hspokeW`／`hproj`／`hBfroz`／`hret`／`hsub`。
- 输入（未解决）：`hconn`／`hspokeW`（子实例构造几何）、`hproj`（三句式可换）、`hBfroz`、`hret`／`hsub`。
- 审计：2535→2543；模块 299→300；行数 57353→57475；`Axioms.lean` 退出码 0，0 sorryAx。

## 第三百三十八批（ExecSel，138 行）

- `instDecidableIncident` — `incident` 后置 `def` 不展开，显式注册 `DecidableEq V` 计算的判定实例；`BvD` 因此是可执行 `def`（`Bv` 仍 `noncomputable`）。
- `instDecidableIsRep`／`repsAtD`／`sortRepsD`／`selAtD` — 在 `[DecidablePred adm]` 下的可计算版本。
- `Finset.filter_inst_congr`、`BvD_eq_Bv`、`repsAtD_eq_repsAt`、`sortRepsD_eq_sortReps`、`selAtD_eq_selAt` — 实例无关桥接；第 290–305 批的语义与计数适用于可执行版。
- `admF`／`instDecidablePredAdmF`／`DriverCall.selAtD_B` — 驱动的 `adm := (· ∉ F)` 天然可判定。
- 见证：`repsAtD_Gpar4_mem0`、`repsAtD_Gpar4_not_mem1` 由 `decide` 内核求值。
- 边界（诚实）：`Finset.sort` 内核不可归约，`selAtD` 整集等式不能 `decide`；`spokeOf` 空选择默认 `Classical.arbitrary`，`spokeTable` 仍不可执行（须由 `hsupply` 排除空选择＋显式默认元素）；排序比较数未计账。
- 审计：2543→2552；模块 300→301；行数 57475→57613；`Axioms.lean` 退出码 0，0 sorryAx。

## 第三百三十九批（KidLifts，153 行）

- `kidForest_isMSFOf` — 子方返回森林本身就是 `G[S e]` 的 MSF（`isMSFOf_kruskal_image`）。
- `KidAnswer.exists_liftsLe` — 合同 `conn` ⟹ `LiftsLe`（`liftsLe_iff_conn_portal` 反向）。
- `KidAnswer.ofLifts` — `LiftsLe`＋`σS`＋`spokeW` ⟹ 合同（`conn` 正向装配）。
- `KidAnswer.conn_mono` — 门户阈值连通对更高阈值单调。
- `DriverCall.kidKruskalOfLifts`／`kidKruskalOfLifts_F₁`／`childCertsOfKruskalOfLifts` — 最终装配的链式形状（`hconn` → `hlift`）。
- `DriverCall.kidKruskalOf_exists_liftsLe` — 第 337 批装配的每个合同都产出 `hlift`（接口互换）。
- 边界（诚实）：接口对齐不产出几何；`hlift`／`hspokeW`、`hproj`、`hBfroz`、`hret`／`hsub`、B6 一般调度、排序代价、均摊、义务 4 不变。
- 审计：2552→2560；模块 301→302；行数 57613→57766；`Axioms.lean` 退出码 0，0 sorryAx。

## 第三百四十批（DriverClosing，115 行）

- `DriverCall.badFor_of_kruskalOfLifts` — 七项输入经 `childCertsOfKruskalOfLifts` 直接得到逐边坏轮。
- `DriverCall.evidenceOn_of_kruskalOfLifts` — 加 `hB`／`hP0`／对数-丢边界得 `EvidenceOn`。
- `DriverCall.card_U_le_number_bound_of_kruskalOfLifts` — 加 `t ≥ 2` 得 §3.5 计数界。
- 边界（诚实）：复合不新增几何；B6 一般调度、`spokeTable` 全可执行、排序代价、均摊、义务 4 不变。
- 审计：2560→2563；模块 302→303；行数 57766→57881；`Axioms.lean` 退出码 0，0 sorryAx。

## 第三百四十一批（ExecSpoke，127 行）

- `spokeOfD` — 可执行辐条：`selAtD` 的最小元，空选择取显式默认边 `dflt`（普通 `def`）。
- `spokeOfD_eq_spokeOf` — 选择非空 ⟹ 与声明版相等（`dite_eq_left` + 双边 `min'_le` 转移，绕开依赖改写）。
- `spokeOfD_mem`／`spokeOfD_le`／`spokeOfD_incident`／`spokeOfD_weight_le` — 四条性质经桥接转移。
- `spokeTableD`／`spokeTableD_eq_spokeTable`／`spokeTableD_mem` — 显式默认族的可执行表；供给下与声明表逐点相等。
- `DriverCall.history_spoke_eq_spokeOfD`／`history_spokeTable_eq_spokeTableD` — 历史辐条向量 = 可执行表的一行（`show` 展开 + 桥接）。
- 边界（诚实）：去掉 `Classical.arbitrary` 默认值，但等式仍需「选择非空」供给假设；`Finset.sort` 内核不可归约（可编译、不可 `decide`）；排序代价、§3.4 更新记账、`hconn`／`hlift`／`hspokeW`、B6、均摊、义务 4 不变。
- 审计：2563→2574；模块 303→304；行数 57881→58008；`Axioms.lean` 退出码 0，0 sorryAx。

## 第三百四十二批（PortalCoincide，103 行）

- `exists_liftsLe_of_portal_eq` — 门户重合 ⟹ 提升链取空链（`rw [hpe]` + `LiftsLe.nil`）。
- `KidAnswer.ofPortalEq`／`DriverCall.kidKruskalOfPortalEq` — 门户重合分支的合同装配：`hBS`＋`hspokeW`＋门户重合，`hconn`／`hlift` 全免。
- `DriverCall.not_project_of_portal_eq` — 三句式范式的锋利形式（门户重合 ⟹ 不记 `project`）；SepReduce 批已有 action/bad-round 形态，不重复。
- 范围说明：`conn_of_door_mem`／`kidKruskalOf_doorMem` — 子实例含门边 ⟹ `hconn` 单边成立；非论文构造，只作边界刻画。
- 边界（诚实）：论文分支是门户相异（门边收缩），其 `hlift` 连通性是真几何；`hspokeW`、`hproj`、`hBfroz`、`hret`／`hsub`、B6、排序代价、均摊、义务 4 不变。
- 审计：2574→2580；模块 304→305；行数 58008→58111；`Axioms.lean` 退出码 0，0 sorryAx。

## 第三百四十三批（DriverSupply，106 行）

- `Path.exists_incident_head` — 路径首边在起点入射（空路径除外）。
- `mem_preF_of_unique_incident` — 唯一入射非自环边必在前缀森林（生成森林要么加入它，要么连通路径第一步就得用它）。
- `DriverCall.false_of_unique_incident` — 实例含叶子边（`g ∈ E₀`、唯一入射、非自环）⟹ `DriverCall` 为空（`Fin t` 非空时）。
- `Gtree2`／`no_driverCall_Gtree2` — 两顶点一边的树上不存在 `t = 1` 驱动。
- 边界（诚实）：这是反驳记录——`hsupply`（总辐条供给）是结构强加的建模假设，非论文要求；论文的「辐条缺失」是一等情形（`prefFind` 已区分）。忠实重建（去总供给、`hFsp` 条件式）尚未写，约 300 行；`hproj`、`hret`／`hsub`、排序代价、均摊、义务 4 不变。
- 审计：2580→2585；模块 305→306；行数 58111→58217；`Axioms.lean` 退出码 0，0 sorryAx。

## 第三百四十四批（SpokeFsp，110 行）

- `spokeTable_notMem_of_nonempty` — 选择非空 ⟹ 表项（最轻可采纳代表）不在 `F`（`selAt_adm` 的直接转移）。
- `DriverCall.history_hFsp_of_spokeNotMem` — 逐轮辐条 ∉ `R.roundData.F` ⟹ `hFsp`；用通用解耦 `hFsp_of_spokes_notMem` 与 `forestUpTo_sub`（森林前缀 ⊆ 调用森林）。
- `DriverCall.history_hFsp_of_selNonempty` — 第 341 批可执行化假设（逐顶点选择非空）直接给出 `hFsp`，经 `history.spoke = spokeTable` 的 rfl 层。
- 意义：`hFsp` 的忠实接口是「辐条 ∉ 调用森林」（论文 `⊥ ∉ F` 的编码），不需要第 343 批被反驳的总供给；总供给的剩余必需用途只剩 §3.5 计数的可采纳前提 `hadm`。
- 边界（诚实）：解耦的是 `hFsp` 的来源，不产出几何；忠实重建（删 `hsupply`、`hadm` 条件化）仍未写；`hconn`／`hlift`／`hspokeW`、`hproj`、`hret`／`hsub`、`hBfroz`、B6、排序代价、均摊、义务 4 不变。
- 审计：2585→2588；模块 306→307；行数 58217→58286；`Axioms.lean` 退出码 0，0 sorryAx。

## 第三百四十五批（DriverLite，286 行）

- `DriverLite` — 去掉 `hsupply` 的驱动结构（slot／Pp／budget／hends／B／quota）。
- 不依赖供给的导出逐字重建：`sc`／`sc_cover`／`cls`／`cls_total`／`roundData`／`roundData_F`／`roundData_F_sub`／`sched`／`history`／`history_consistent`／`history_isForest`／`eN`／`Evidence`。
- `hFsp` 条件式：`history_hFsp_of_spokeNotMem`（辐条 ∉ F ⟹ `hFsp`）、`history_hFsp_of_selNonempty`（逐顶点选择非空 ⟹ `hFsp`）。
- §3.5：`hadm_of_selNonempty`、`Evidence.card_U_le_number_bound`（显式 `hadm`）、`Evidence.card_U_le_number_bound_of_selNonempty`。
- 兼容性：`DriverCall.toLite`、`toLite_roundData`／`toLite_history`（`rfl`）。
- 非空性：`K_eq_of_loop`、`preF_eq_empty_of_loop`、`Gloop`／`exLite`、`exLite_F_empty`、`exLite_hFsp`（自环图上 F=∅，选择非空，hFsp 成立）——与 343 的 `no_driverCall_Gtree2` 相映。
- 边界（诚实）：未把 `σ : V → Option E`（⊥ 一等化）；几何产出、`hproj` 一般分支、`hBfroz`／`hret`／`hsub`、B6、排序代价、均摊、义务 4 不变。
- 审计：2588→2601；模块 307→308；行数 58286→58572；`Axioms.lean` 退出码 0，0 sorryAx。

## 第三百四十六批（SpokeOpt，130 行）

- `prefFindOpt` — 论文偏好规则的 `Option` 直译（`none` = 无辐条；否则同 portal 或 `F≤max` 连通）。
- `prefFind_iff_opt` — 合格哑元族（缺处非入射、现处入射）⟹ 与 `prefFind` 等价。
- `actOfOpt`／`actOf_iff_opt`／`actOf_dummy_indep` — 动作层等价与哑元无关性。
- `prefFind_some_iff`／`actOf_some_iff` — 全入射时 `some` 编码与 `prefFind` 逐字一致。
- 边界（诚实）：仅动作层；`pE` 在缺辐条时依赖哑元（使用处均带 `hspoke`）；`HistoryOpt` 未建。
- 审计：2601→2608；模块 308→309；行数 58572→58702；AX=0，0 sorryAx。

## 第三百四十七批（DriverTiming，133 行）

- lite 时序：`history_forest_mono`、`history_forest_sub_F`、`nextForest`、`nextForest_sub`、`hret_nextForest`（`hret`/`hsub` 无前提）。
- `history_spoke_frozen`（批次冻结 ⟹ 辐条冻结）、`monoRow_of_frozen_row`／`monoRow_of_frozen`（`PPPPFFF`）、`good_project_succ_frozen`。
- `withBatches`／`withBatches_B`／`withBatches_slot`／`withBatches_monoRow` — `hBfroz` 由构造给出（批次块级化）。
- 边界（诚实）：不产出几何；`hproj` 一般分支、B6、排序代价、均摊、义务 4 不变。
- 审计：2608→2619；模块 309→310；行数 58702→58835；AX=0，0 sorryAx。

## 第三百四十八批（DriverLiteDerived，400 行）

- lite 实例局部 §3.5：`EvidenceOn`、`EvidenceOn.card_U_le_number_bound`（`hadm` 显式）、`_of_selNonempty`（选择非空 ⟹ 无供给）。
- p. 24 输入数据：`KidBound`、`KidBound.hrnd`／`hrnd_cast`／`hrnd_level`（`RoundData.sum_kidE_le_display_form`）。
- 合成 lite 策略：`driverRoundDataL`、`driverStrategyL`、`driverStrategyL_wf`、`_call`、`_F`、`_U`、`sum_kidE_driverStrategyL`。
- 逐调用数字：`hrnd_strategyL`／`hrnd_strategyL_cast`／`herrU_strategyL`；链上：`herrU_chainL`／`hrnd_chainL`。
- 压轴：`display_of_driver_lite`、`work_linear_of_driver_lite`、`driver_display_and_work_lite`——§3.6 在无 `hsupply` 驱动上闭合。
- 边界（诚实）：剩余前提 `hne`／`EvOn`／`agree`／`htd`；不产出几何，`hproj` 一般分支、B6、排序代价、均摊、Lemma 3.7 过程侧不变。
- 审计：2619→2636；模块 310→311；行数 58835→59235；AX=0，0 sorryAx。

## 第三百四十九批（SpokeMono，215 行）

- 最小代表层升格：`minRep_mem_selAt`（最小代表 ∈ 前 `k` 个）、`spokeOf_eq_min'`（辐条 = 代表集最小）、`spokeOf_rep`、`spokeOf_le_of_rep`。
- **辐条 ≤ 每条可采纳批次边**：`spokeOf_le_of_adm_edge`（经 `exists_rep` 的组代表与最小性；修正了「只在 `selAt` 内可比」的旧认识）。
- 更新事实：`spokeOf_le_of_adm`、`spokeOf_weight_le_of_subset`（森林增长 ⟹ 辐条只变重）、`spokeOf_eq_of_adm_mem`（旧辐条仍可采纳 ⟹ 不动）；表形式 `spokeTable_weight_le_of_subset`／`spokeTable_eq_of_adm_mem`。
- 轮内：`spokeOf_weight_le_preF`、`spokeOf_preF_eq_of_mem`（`preF_mono`）。
- 边界（诚实）：序层已闭；数据结构/比较预算（B2 排序代价）与「哪轮更新哪辐条」（§3.6 调度）不做。
- 审计：2636→2650；模块 311→312；行数 59235→59450；AX=0，0 sorryAx。

## 第三百五十批（SpokeHistory，125 行）
- `history_spoke_eq_table`（rfl）：历史辐条 = 对最终森林 `roundData.F` 的表值。
- `spokeAtStart`（def）：轮首森林 `forestUpTo R.roundData (b,i)` 下的辐条。
- `spokeAtStart_weight_le_table`：轮首 ≤ 表值（森林更小 ⟹ 可采纳边更多 ⟹ 辐条更轻，`spokeOf_weight_le_of_subset` + `forestUpTo_sub`）。
- `spokeAtStart_eq_table_of_notMem`：轮首辐条未被插入 ⟹ 两值相等（两次 `spokeOf_le_of_adm_edge` 夹逼）。
- `spokeAtStart_weight_le_of_batch_eq`／`spokeAtStart_eq_of_batch_eq`：批次冻结时跨轮只变重／存活则不动（`forestUpTo_mono`）。
- 边界（诚实）：模型—论文缺口已量化，但数据结构代价（B2）与 §3.6 调度仍未做。
- 审计：2650→2656；模块 312→313；行数 59450→59575；AX=0，0 sorryAx。

## 第三百五十一批（DriverPrefFidelity，106 行）
- `prefStart`（def）：论文口径的第 `(b,i)` 轮动作（轮首辐条 + 轮首森林）。
- `pref_eq_actOf_start`／`pref_eq_prefStart`：轮首辐条未被插入 ⟹ 历史动作 = 论文轮首规则。
- `badFor_iff_prefStart`／`goodFor_iff_prefStart`：好坏轮判定搬运。
- `history_spoke_eq_of_batch_eq`／`exists_frozen_spoke`：块内批次不变 ⟹ 辐条冻结（参照轮号取 `b` 自身）。
- `monoRow_history`：每块批次不变 ⟹ 驱动历史的动作行为 `PPPPFFF`（`monoRow_of_grow`）。
- 边界（诚实）：B2 代价、§3.6 调度选择、几何产出、`hproj` 一般分支、`HistoryOpt`、均摊、Lemma 3.7 过程侧不变。
- 审计：2656→2664；模块 313→314；行数 59575→59681；AX=0，0 sorryAx。

## 第三百五十二批（HistoryOpt，147 行）
- `HistoryOpt`（`Option` 辐条历史）、`Consistent`（用 `actOfOpt`）、`hFsp`、`IsSpokeOpt`。
- `encode`／`encode_consistent`（`some` 入射、`none` 处默认边非入射）、`encode_hFsp`（额外条件即 `⊥ ∉ F` 的转写：缺处默认边不进森林）。
- `ofHistory`／`ofHistory_encode`（rfl）／`ofHistory_consistent`／`ofHistory_hFsp`／`isSpokeOpt_some_iff`。
- 非空：`exOpt`（`Gloop`，处处 `none`）一致且 `hFsp`（`exOpt_consistent_and_hFsp`）。
- 边界（诚实）：驱动下游仍用全 `E` 值史；缺辐条时 `pE` 的哑元依赖未消；其余缺口不变。
- 审计：2664→2675（12 条新增 #print，其中 `IsSpokeOpt` 无公理依赖）；模块 314→315；行数 59681→59828；AX=0，0 sorryAx。

## 第三百五十三批（SpokeMinCost，118 行）
- `minAcc`／`minAcc_snd`（计数 = 长度）／`minAcc_fst_of_le_all`／`minAcc_ex`（Fin 5 内核见证）。
- `minFset`／`minFset_snd = s.card`／`minFset_fst = s.min'`。
- `spokeOf_eq_minFset`：辐条 = `minFset (repsAt …)`，可执行与声明式一致。
- `roundSelCost`／`roundSelCost_eq`（= Σ_v |repsAt v|）／`card_repsAt_le_Bv`／`roundSelCost_le`（≤ 2|B|）。
- 边界（诚实）：枚举、扫描顺序、连通均摊未记；真排序的账单仍未提供。
- 审计：2675→2687；模块 315→316；行数 59828→59946；AX=0，0 sorryAx。

## 第三百五十四批（SortCost，182 行）
- `SortedL`／`sorted_of_sortedL`（转 `Greedy.Sorted`）；`leBW_true`／`leBW_false`。
- `insW`／`insW_pos`／`insW_neg`／`insW_snd_le`／`insW_fst_perm`／`insW_fst_sorted`。
- `isortW`／`isortW_sorted`／`isortW_perm`／`isortW_snd_two_mul_le`（`2·cost ≤ n(n+1)`）／`sorted_of_isortW`。
- 边界（诚实）：二次排序；归并 `n log n` 与驱动替换未做；`ℝ` 比较为非计算的单位代价测试。
- 审计：2687→2702；模块 316→317；行数 59946→60128；AX=0，0 sorryAx。

## 第三百五十五批（ScanSortCost，179 行）
- `scanWFin`／`scanWCostFin`／`scanWN`；`listLen_val`。
- `scanWFin_mem_iff`／`scanWFin_toFinset`（与 `scanOfSlot` 槽过滤同集）／`scanWFin_sub`／`scanWFin_cover`。
- `scanWFin_length`／`scanWFin_sorted`（`Greedy.Sorted`）／`scanWCostFin_two_mul_le`。
- `sum_round_card`（各轮条数之和 `= |E₀|`）／`scanWTot`／`scanWTot_two_mul_le`（`2·总比较 ≤ m(m+1)`）／`scanWTot_demo`。
- 边界（诚实）：二次账单；`DriverLite.sc` 全面替换与 §3.3–§3.6 重证、归并排序未做。
- 审计：2702→2717；模块 317→318；行数 60128→60269；AX=0，0 sorryAx。

## 第三百五十六批（MergeSortCost，264 行）
- `mergeW`／`mergeW_pos`／`mergeW_neg`／`mergeW_perm`／`mergeW_snd_le`／`mergeW_sorted`。
- `msortW`（`take`／`drop` 对半分，`termination_by l.length`）；`sortedL_of_length_le_one`／`take_drop_append`／`length_take_half`／`length_drop_half`。
- `msortW_sorted`／`msortW_perm`／`msortW_snd_le_pow`（`|l| ≤ 2^d ⟹ cost ≤ d·|l|`）。
- 边界（诚实）：比较计数模型；驱动扫描替换未做；`ℝ` 比较非计算。
- 审计：2717→2731；模块 318→319；行数 60269→60533；AX=0，0 sorryAx。

## 第三百五十七批（ScanMergeCost，114 行）
- `msortW_length`；`scanMFin`／`scanMCostFin`。
- `scanMFin_mem_iff`／`scanMFin_toFinset`／`scanMFin_sub`／`scanMFin_cover`／`scanMFin_sorted`。
- `scanMCostFin_le`（`n_k ≤ 2^d ⟹ cost_k ≤ d·n_k`）／`scanMTot`／`scanMTot_le`（`|E₀| ≤ 2^d ⟹ 总比较 ≤ d·|E₀|`）／`scanMTot_demo`。
- 边界（诚实）：单位代价模型；驱动扫描替换未做；`Nat.log2` 未显式化。
- 审计：2731→2743；模块 319→320；行数 60533→60647；AX=0，0 sorryAx。

## 第三百五十八批（LogCost，55 行）
- `le_two_pow_log2_succ`／`msortW_snd_log2`／`scanMTot_le_log2`／`scanMTot_le_log2_real`／`scanMTot_log2_demo`。
- 边界（诚实）：单位代价比较模型；`log2 + 1` 不收紧；驱动层换用未做。
- 审计：2743→2748；模块 320→321；行数 60647→60702；AX=0，0 sorryAx。

## 第三百五十九批（SortedEquiv，57 行）
- `sortedL_of_sorted`（`Sorted G l → SortedL l`）／`sorted_iff_sortedL`（与第 354 批 `sorted_of_sortedL` 合成等价）。
- `eq_of_sortedL_perm`：权重互异（`hinj`）+ 互为排列 + 两边按权有序 ⟹ 两表相等（`List.Perm.eq_of_pairwise` + `le_antisymm`）。
- `eq_of_sortedL_perm_singleton`。
- 边界（诚实）：权重互异是假设；驱动层替换未做。
- 审计：2748→2752；模块 321→322；行数 60702→60759；AX=0，0 sorryAx。

## 第三百六十批（ScanMergeEquiv，147 行）
- `filter_slot_fin_eq`（`Fin` 版与 `ℕ` 版槽纤维同集）；`scanOfSlot_perm_fiber`（`Finset.sort_eq` + `Multiset.coe_eq_coe`）。
- `scanMFin_perm_fiber`／`scanMFin_sortedL`；**`scanMFin_eq_scanOfSlot`**（`hord` + `hinj` ⟹ 逐轮相等，消费第 359 批唯一性）。
- `scanMFinN`（`Fin` 轮号铺到 `ℕ`）+ `scanMFinN_eq_scanOfSlot`；`scannedUpTo_congr`／`preF_congr`；`scannedUpTo_scanMFinN`／`preF_scanMFinN`。
- **`scanMFinN_process`**：第 193 批三项结论整份搬到可执行扫描（`E₀ = univ` 时终点全图 MSF、`U = ∅`、每轮 `F ← MSF(G[F ∪ D])`）。
- 边界（诚实）：比较计数非 RAM 计时；`hinj`（权重互异）与 `hmono`（槽号随权重单调）是驱动前提；§3.6 子调用（B1/B7）不变。
- 审计：2752→2763；模块 322→323；行数 60759→60906；AX=0，0 sorryAx。

## 第三百六十一批（DriverScanM，115 行）
- `DriverLite.scM`（= `scanMFinN R.slot E₀`）；`scM_eq_sc`（`hord` + `hinj` ⟹ 逐轮相等）。
- 接口转移：`scM_sub`／`scM_cover`／`scM_sorted`（纯归并，不依赖 `hord`）／`preF_scM_eq`／`scannedUpTo_scM_eq`。
- `clsM`／`clsM_total`（`E₀` 上批次分类仍是全函数）。
- 边界（诚实）：接口等价而非下游逐字搬迁（下游陈述仍出现 `R.sc`）；比较计数；`hord`/`hinj` 是前提。
- 审计：2763→2770；模块 323→324；行数 60906→61021；AX=0，0 sorryAx。

## 第三百六十二批（UnionBySize，134 行）
- 合并树模型 `UBS.T`：`sz`／`memT`／`dep`（父指针跳数）／`Bal`（按大小合并不变量）。
- `sz_pos`／`log2_mono`；**`dep_le_log2 : Bal t ⟹ dep t v ≤ log₂(sz t)`**。
- `merge`／`sz_merge`／**`bal_merge`**（不变量闭性）；`demoTree`：`demo_bal`／`demo_dep = 2`／`demo_dep_le`。
- 边界（诚实）：合并树模型账，`dep`↔`UF.find` 的对应未逐次证明；无路径压缩（log 而非逆 Ackermann）；B2 无 RAM 计时。
- 审计：2770→2778；模块 324→325；行数 61021→61155；AX=0，0 sorryAx。

## 第三百六十三批（DriverCanonT，90 行）
- **`exists_driverCall_of_hbig`**：任意 `t`，逐轮逐顶点计数 `hbig` 经 `ofCbatchOfSize` 作定理导出供给。
- `t = 2` 实例：`Gpar8`（两点八平行边）、`slot8`（`e % 4`）、`Gpar8_fiber`（每批 2 条，`decide`）、`Gpar8_cbatch`／`Gpar8_Bv`、`hbig_Gpar8`、`exists_driverCall_two_Gpar8`。
- 边界（诚实）：`hbig` 仍是 B6 联合选择内容；一般调度的存在性（§3.4 采样）未证。
- 审计：2778→2784；模块 325→326；行数 61155→61245；AX=0，0 sorryAx。

## 第三百六十四批（WeightSort，116 行）
- `wTrans`／`wAnti`（反对称性来自 `hinj`）／`wTotal`：权序的三个具名类实例（`theorem`，供 `Finset.sort`）。
- **`wsort`**：`Finset.sort` 在权序下的规范输出；`wsort_pairwise`／`wsort_perm`。
- **`msortW_eq_wsort`**：`Nodup` 表上 `msortW l = wsort (l.toFinset)`（`eq_of_sortedL_perm` + `Finset.toList_toFinset` 经 `congrArg`）。
- **`scanMFin_eq_wsort`**：`scanMFin slot E₀ k = wsort (E₀.filter (slot = k))`。
- **`scanOfSlot_eq_wsort`**：`hord` + `hinj` 下 `scanOfSlot` 每轮 = 同一权序规范排序（`filter_slot_fin_eq` 桥接显式 `Fin` 见证）。
- 边界（诚实）：`hinj` 是前提（并列时唯一性不成立，仅有排列）；B2 无 RAM 模型；义务 4 不变。
- 审计：2784→2789；模块 326→327；行数 61245→61361；AX=0，0 sorryAx。
## 第三百六十五批（FindTree，155 行）
- `rootT`／`rootT_mem`：合并树的根与成员性。
- **`path`／`path_spec`**：显式父链；成员时 `|path| = dep + 1` 且末元素是根，非成员时为空（归纳）。
- `findT := (path t v).getLast?`；`findT_eq_rootT`／`findT_eq_none`。
- **`findT_steps`**：查找跳数 `= dep t v`（`dep` 记账 = find 步数）；`findT_steps_le_log2`（`≤ log₂(sz t)`）。
- 实例：`demo_rootT = 3`、`demo_path = [0, 1, 3]`、`demo_find = some 3`、`demo_steps = 2`、`demo_find_le`。
- 边界（诚实）：合并树模型（非任意 UF 状态）；无路径压缩；无 RAM 计时；义务 4 不变。
- 审计：2789→2800；模块 327→328；行数 61361→61516；AX=0，0 sorryAx。
## 第三百六十六批（PathCompress，401 行）
- `anc_of_fix`／`fix_unique`：从不动点出发祖代恒为自身；两个不动点祖先同一则相等（`anc_add` + `Nat.le_total`）。
- `findNat_eq_anc_first`：`findNat` 停于**首个**不动点（附带 `k = 0 → n = 0 ∨ par y = y` 的边界形态）。
- `findNat_eq_of_anc_fix`：从任一不动点祖先出发 `findNat` 不变。
- `anc_ne_of_no_fix_rank`：无不动点的前 `n` 步祖代两两互异（秩严格下降论证，不依赖无环）。
- **`compress U x`**：单点路径压缩（`x` 的父指针改指 `findC x`；`step_le` 由 `findNat_eq_anc_first` + 秩下降重证）；`compress_par_self`／`compress_par_of_ne`。
- **`compress_findC_eq`**：无环时压缩**不改变**所有 `findC`（`Nat.find` 最小首次触 `x` + 秩型互异避开循环 + `fix_unique`；分支覆盖触/不触）。
- **`compress_acyclic`**：无环保持。
- **`compress_find_work`**：压缩后再查 `x` `≤ 2` 次测试。
- 实例：`U3_compress_par0 = 2`、`U3_compress_find0 = 2`、`U3_compress_find1`（他点不变）、`U3_compress_work = 2`（原 3）、`U3_compress_acyclic`。
- 边界（诚实）：**单点**压缩（非整条路径压缩）；无逆 Ackermann 分摊（只是每次该点 2 次）；`compress` 非计算；无 RAM 计时；义务 4 不变。
- 审计：2800→2816；模块 328→329；行数 61516→61917；AX=0，0 sorryAx。
## 第三百六十七批（PathCompressFull，239 行）
- `compress_of_root`／`compress_par_eq_findC`：根处压缩恒等；压缩后 `x` 的父指针 = 自己的 `findC`。
- `foldC`（按表逐个压缩）；`foldC_findC`／`foldC_acyclic`（折叠保持全图查询与无环）。
- `foldC_par_fixed`／**`foldC_par_mem`**：表里任一点经折叠后父指针 = 它原来的根。
- **`findC_anc`**：同链任一点 `findC` 相同（`findNat_eq_anc_first` + `fix_unique`）。
- **`compressPath`**：压缩 `x` 的整条祖先链（`range (|V|+1)` 上的 `anc` 表）：`compressPath_findC`／`compressPath_acyclic`／`compressPath_par`（任一点直指根）／`compressPath_root`。
- `findNatW_two`：父指针已到根时恰 `(根, 2)`；**`compressPath_find_work`**：链上每点（`i ≤ |V|`）≤ 2 次测试。
- 实例：`U3_path_par0`／`U3_path_par1`（都 = 2）、`U3_path_work0 = 2`、`U3_path_work1 = 2`、`U3_path_work2 = 1`、`U3_path_work_le`、`U3_path_acyclic`。
- 边界（诚实）：整链压缩已做；**逆 Ackermann/近线性分摊未写**（一次性上界，非序列总代价）；无 RAM 计时；义务 4 不变。
- 审计：2816→2837；模块 329→330；行数 61917→62156；AX=0，0 sorryAx。
## 第三百六十八批（FindExact，184 行）
- `min_add_one`／`one_add_min_succ`：`Nat.min` 的平移恒等式。
- **`findNatW_eq`**：首个不动点在第 `d` 步 ⟹ `findNatW n x = (anc (min n d) x, min n (d+1))`（对任意燃料的封闭式；对 `d` 归纳、对 `par x` 递归）。
- `findNatW_exact`：燃料 `d+1` 恰为 `(anc d x, d+1)`。
- **`findCW_work_eq`**（`d+1 ≤ |V|` ⟹ = `d+1`）；**`findCW_work_eq_card`**（`d = |V|` ⟹ = `d`，少一次根测试的模型边界）。
- `findCW_work_le_two`：`par v = r`、`par r = r` ⟹ 任意 `findCW v` ≤ 2 次。
- **持久性**：`compressPath_par_stable`／`compressPath_root_stable`／`compressPath_stable_work`（整链压缩后任意进一步压缩都不抬高链上代价，仍 ≤ 2）。
- 实例：`U3_no_fix_below_two`／`U3_fix_two`、`U3_findCW_work_eq = 3`、`U3_findCW_value = (anc 2 0, 3)`、`U3_stable_work`。
- 边界（诚实）：精确性只到**单次**查找；**序列总代价（逆 Ackermann 分摊）未写**；无 RAM 计时；义务 4 不变。
- 审计：2837→2852；模块 330→331；行数 62156→62340；AX=0，0 sorryAx。
## 第三百六十九批（TreeUF，364 行）
- `disj t`：合并树叶子集互斥；`parOf t`：左子树根挂到右根之下。
- 展开引理 `parOf_node_pos/neg`、`dep_node_pos/neg`；成员分解 `memT_false_left/right`、`memT_right`、`not_mem_right`。
- `parOf_memT`（成员保持）、`parOf_notmem`（非成员不动）、`parOf_rootT`、`dep_rootT`、`dep_eq_zero`（深度 0 即根）、**`dep_parOf`**（非根父深度恰少 1）。
- **`UFofTree t hdis : UF V`**（`par := parOf t`、`rk := dep t`）；`anc_dep`（`dep (anc k v) = dep v − k`）、`anc_root`（燃料够落根）、**`UFofTree_acyclic`**。
- 边界（诚实）：只证树 → UF 方向；反方向不真（UF 允许任意秩函数）；分摊不变；义务 4 不变。
- 审计：2852→2866（19 条中 5 条展开引理无公理依赖，实计「depends on axioms」行）；模块 331→332；行数 62340→62704；AX=0，0 sorryAx。
## 第三百七十批（TreeFindBridge，165 行）
- `anc_memT`：祖先链不出成员集。
- **`no_fix_below`**（`dep v` 前无不动点）、**`fix_at_dep`**（第 `dep v` 代是根）、**`dep_lt_card`**（`dep v + 1 ≤ |V|`）。
- **`findCW_work_eq_dep`**：UF 侧测试数恰为 `dep t v + 1`；`findCW_fst_root`（查到根）、`findNat_root`（燃料够落根）。
- **`findCW_work_le_log2`**：`≤ log₂(sz t) + 1`，与树模型 `findT_steps_le_log2` 同界——两套账接通。
- 实例：`demo_disj`、`demo_uf_work = 3`、`demo_uf_find`（值 = 根）、`demo_uf_log`（`3 ≤ log₂ 4 + 1`）、`demo_uf_acyclic`、`demo_uf_findNat`。
- 边界（诚实）：单次查询的代价桥；逆 Ackermann 分摊仍未写；`dep ↔ find` 只对树模型产生的状态成立；义务 4 不变。
- 审计：2866→2880（14 条）；模块 332→333；行数 62704→62869；AX=0，0 sorryAx。
## 第三百七十一批（FindSeq，128 行）
- `foldFindCost U l`：列表顺序查询的总测试数；`foldFindCost_nil/cons`。
- `foldFindCost_const`：逐点 ≤ c ⟹ 总 ≤ |l|·c（对 l 归纳；乘法用 `Nat.succ_mul` 展开后 omega）。
- `foldFindCost_card`：任意 UF 状态 ≤ |l|·|V|。
- **`foldFindCost_chain`**：整链压缩后链上点列表总代价 ≤ 2|l|（`compressPath_par`／`compressPath_root` + `findCW_work_le_two`；`List.mem_map` 取 anc 下标）。
- **`UFTree_seq_le`**：树产生状态上成员列表 ≤ |l|·(log₂ sz + 1)（第 370 批 `findCW_work_le_log2` 求和）；实例 `demo_seq`／`demo_seq_four`。
- `U3` 实例：`U3_seq_cost = 6`（压缩前）、`U3_seq_cost_compressed = 5`（整链压缩后）、`U3_seq_cost_le ≤ 2·3`、`U3_seq_chain_two ≤ 2·2`、`U3_seq_card ≤ 3·3`。
- 边界（诚实）：列表求和，非重复查询的势能分摊（逆 Ackermann／近线性仍未写）；无 RAM 计时；义务 4 不变。
- 审计：2880→2894；模块 333→334；行数 62869→62997；AX=0，0 sorryAx。

## 第三百七十二批（Amortized，265 行，审计 2894→2909）

- 文件 `DLMST/Amortized.lean`，导入 `DLMST.FindSeq`；模块 334→335，全库 62997→63262 行。
- `UF.min_le_min_same_left`、`UF.findCW_work_of_root`（根查询恰 1 次）。
- **`UF.compress_work_le`**：压缩不抬高任何点查找代价（命中/不命中分情形 + `findNatW_eq` 封闭式 + 影子引理）。
- `UF.totalWork`（Φ = Σ findCW 工作）；**`UF.findCW_work_add_totalWork_compress`**：`work(x)+Φ(compress x) ≤ Φ+2`。
- `UF.costFold`（逐步压缩的真实序列代价）；**`UF.costFold_le`**：`costFold l ≤ 2|l| + Φ`。
- **`UBS.T.totalWork_UFofTree_le`**：树产生状态 `Φ ≤ |V|(log₂ sz+1)`；**`UBS.T.costFold_UFofTree_le`** 合成界。
- 实例：`U3_totalWork=6`、`U3_costFold=7`、`U3_costFold_le`；`demo_totalWork=8`、`demo_costFold=9`、`demo_costFold_le`。
- 审计新增 15 条（2909 条全依赖仅 propext/choice/quot.sound，0 sorryAx）；umbrella 重建通过，`Axioms.lean` EXIT 0。
- 边界（诚实）：混合 union+find 逆 Ackermann α 阶仍未写；无 RAM 计时；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百七十三批（GeneralDepth，157 行，审计 2909→2923）

- 文件 `DLMST/GeneralDepth.lean`，导入 `DLMST.TreeFindBridge`；模块 335→336，全库 63262→63419 行。
- `UF.fixIndex`（`Nat.find` 首不动点）+ `fixIndex_spec`／`fixIndex_le_card`／`fixIndex_min`。
- **`UF.fixIndex_work_eq`**：任意无环状态 `(findCW x).2 = min |V| (fixIndex+1)`；`fixIndex_work_eq_succ`。
- **`UF.fixIndex_anc_findC`**：`findC x = anc fixIndex x`；`fixIndex_of_root`。
- **`UBS.T.fixIndex_UFofTree_eq_dep`**：树产生状态 `fixIndex = dep`（与第 370 批对接）；`demo_fixIndex`／`demo_fixIndex_work`。
- 实例：`U3_fixIndex = 2`、`U3_fixIndex_work`、`U3_fixIndex_findC`（U3 为手工非树状态）。
- 审计新增 14 条（2923 条，0 sorryAx）；umbrella 重建通过，`Axioms.lean` EXIT 0。
- 边界（诚实）：逆 Ackermann 混合序列分摊仍未写；无 RAM 计时；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百七十四批（AmortizedPath，160 行，审计 2923→2936）

- 文件 `DLMST/AmortizedPath.lean`，导入 `DLMST.Amortized`；模块 336→337，全库 63419→63579 行。
- `UF.compress_totalWork_le`／**`UF.foldC_totalWork_le`**／**`UF.foldC_work_le`**／`UF.compressPath_work_le`。
- **`UF.compressPath_totalWork_le`**（`range_succ_eq_map` 使 `compressPath` 以 `x` 开头）。
- **`UF.findCW_work_add_totalWork_compressPath`**：单步整链势能不等式 `≤ Φ+2`。
- `UF.costFoldPath`（每步整链压缩的真实序列代价）；**`UF.costFoldPath_le`**：`≤ 2|l|+Φ`。
- **`UBS.T.costFoldPath_UFofTree_le`**：树状态合成界。
- 实例：`UF.U3_costFoldPath = 7`、`UF.U3_costFoldPath_le`；`UBS.T.demo_costFoldPath = 9`、`UBS.T.demo_costFoldPath_le`。
- 审计新增 13 条（2936 条，0 sorryAx）；umbrella 重建通过，`Axioms.lean` EXIT 0。
- 边界（诚实）：混合 union+find 逆 Ackermann 仍未写；无 RAM 计时；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百七十五批（FindSharp，128 行，审计 2936→2946）

- 文件 `DLMST/FindSharp.lean`，导入 `DLMST.GeneralDepth`；模块 337→338，全库 63579→63707 行。
- **`UF.fixIndex_lt_card`**（环论证 + Fin 单射）；**`UF.fixIndex_work_eq_exact`**（无边界例外：`= fixIndex+1`）。
- `UF.fixIndex_eq_zero_iff`（下标 0 ⟺ 根）。
- **`UF.compress_fixIndex_le_one`**／**`UF.compressPath_fixIndex_le_one`**（压缩后下标 ≤ 1）。
- 实例：`UF.U3_fixIndex_lt`、`UF.U3_work_exact`、`UF.U3_root_fixIndex`、`UF.U3_compressed_fix_zero`、`UF.U3_compressed_fix_two`。
- 审计新增 10 条（2946 条，0 sorryAx）；umbrella 重建通过，`Axioms.lean` EXIT 0。
- 边界（诚实）：逆 Ackermann 混合序列分摊仍未写；无 RAM 计时；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百七十六批（RamModel，167 行，审计 2946→2960）

- 文件 `DLMST/RamModel.lean`，导入 `DLMST.AmortizedPath`；模块 338→339，全库 63707→63874 行。
- `UF.findRam`（每结点 3 单位的单位代价运行器）。
- `UF.findRam_fst`（根一致）；**`UF.findRam_snd_eq`**（`(findRam n x).2 = 3·(findNatW n x).2`）。
- `UF.findCWOps`／**`UF.findCWOps_eq`**（`= 3·work`）。
- `UF.costFoldRam`（序贯 RAM 总账）；**`UF.costFoldRam_eq`**（`= 3·costFoldPath`）。
- **`UF.costFoldRam_le`**（`≤ 3·(2|l|+Φ)`）；**`UBS.T.costFoldRam_UFofTree_le`**。
- 实例：`UF.U3_ram = 9`、`UF.U3_ram_fst = 2`、`UF.U3_costFoldRam = 21`、`UF.U3_costFoldRam_le`；`UBS.T.demo_costFoldRam = 27`、`UBS.T.demo_costFoldRam_le`。
- 审计新增 15 条（2960 条，0 sorryAx）；umbrella 重建通过，`Axioms.lean` EXIT 0。
- 边界（诚实）：3 单位/测试是显式模型假设，非机器指令账；逆 Ackermann 混合序列分摊仍未写；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百七十七批（LogStar，115 行，审计行 2960→2974，依赖计数 2960→2965）

- 文件 `DLMST/LogStar.lean`，导入 `DLMST.RamModel`；模块 339→340，全库 63874→63989 行。
- `DLMST.lgStarAux`（燃料版迭代对数，结构递归可计算）；`lgStarAux_zero`。
- **`lgStarAux_fuel`**（`n ≤ k ≤ k'` 时结果与燃料无关）；`lgStar`；**`lgStar_eq`**（递归式）。
- `lgStarAux_le_fuel`；**`lgStar_le_self`**。
- 数值：`lgStar_zero`（rfl）、`lgStar_one`、`lgStar_two`、`lgStar_three`、`lgStar_four`、`lgStar_sixteen`、`lgStar_65536`（decide）。
- 审计新增 14 行（5 条依赖公理、2 个 def、7 个决定数值）；`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：工具层，非 α 分摊本身；Tarjan 层论证仍未写；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百七十八批（LogStarTower，127 行，依赖计数 2965→2973）

- 文件 `DLMST/LogStarTower.lean`，导入 `DLMST.LogStar`；模块 340→341，全库 63989→64116 行。
- **`lgStarAux_mono`**（燃料版单调：`a ≤ b`、燃料够 ⟹ `lgStarAux k a ≤ lgStarAux k b`；`log₂` 单调那步用 `Nat.log2_self_le` + `Nat.le_log2`）。
- **`lgStar_mono`**（`a ≤ b` ⟹ `log* a ≤ log* b`；两层燃料经 `lgStarAux_fuel` 归到同一燃料）。
- **`lgStar_two_pow`**（`n ≥ 1` ⟹ `log* (2^n) = log* n + 1`，用 `Nat.log2_two_pow`）。
- **`lgStar_le_succ_of_le_pow`**（`a ≤ 2^n` ⟹ `log* a ≤ log* n + 1`）；塔式取值 `lgStar_2_pow_65536 = 5`、`lgStar_2_pow_2_pow_65536 = 6`。
- **`UBS.T.findCW_work_le_of_sz_le_pow`**（`sz t ≤ 2^n` ⟹ 成员查询 `≤ n+1` 次测试；`log₂ sz ≤ n` 由 `Nat.log2_lt` + `Nat.pow_lt_pow_right`）；实例 `UBS.T.demo_work_le_three`。
- 审计新增 8 行、8 条均只依赖标准三公理（`Axioms.lean` 现 2992 条 `#print`、2973 条依赖）；umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：工具层与树侧应用，**不是**逆 Ackermann α 分摊本体；`log*` 与「合并+查找混合序列、Tarjan 层势函数」的衔接（约 600–900 行）仍未写；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百七十九批（TowerThreshold，118 行，依赖计数 2973→2989）

- 文件 `DLMST/TowerThreshold.lean`，导入 `DLMST.LogStarTower`；模块 341→342，全库 64116→64234 行。
- `DLMST.tpow`（塔，结构递归可计算）；**`tpow_pos`**；**`lgStar_tpow`**（`log* (tpow k) = k`）。
- `lgStar_le_of_le_tpow`；`le_lgStar_of_tpow_le`；**`tpow_le_of_lgStar_le`**（对 `k` 归纳，`Nat.le_log2` + `Nat.log2_self_le` + `Nat.pow_le_pow_right`）；**`lgStar_ge_iff`**。
- 塔值与交叉核对：`tpow_zero..tpow_five`、`lgStar_65536_again = 4`、`lgStar_2_pow_65536_again = 5`、`tpow_le_65536`。
- 审计新增 16 行（`Axioms.lean` 现 3008 条 `#print`、2989 条依赖）；`tpow`／塔值／`tpow_le_65536` 只依赖 `propext`。umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：层骨架，非 α 分摊本体；混合序列 Tarjan 势论证仍未写；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百八十批（UnionPlan，116 行，依赖计数 2989→3001）

- 文件 `DLMST/UnionPlan.lean`，导入 `DLMST.FindTree`；模块 342→343，全库 64234→64350 行。
- `DLMST.UPlan`（合并计划）；`UPlan.tree`／`leaves`／`size`。
- **`tree_bal`**（`bal_merge` 归纳）；`sz_tree`；`size_eq_length`；`size_pos`。
- **`tree_dep_le_log2`**；**`tree_find_steps_le_log2`**（`findT_steps_le_log2` + `sz_tree`）。
- 实例：`p4`、`p4_leaves`、`p4_size = 4`、`p4_dep_le`、`p4_find_steps`、`p4_path = [0,1,3]`。
- 审计新增 16 行（`Axioms.lean` 现 3024 条 `#print`、3001 条依赖；4 个 def 无公理，`size_eq_length`／`p4*` 仅 `propext`）。umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：树侧闭包；`UF` 侧需 `disj (tree p)`，`memT`⇄`List.Mem` 桥未写；α 分摊本体仍未写；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百八十一批（DisjPlan，116 行，依赖计数 3001→3008）

- 文件 `DLMST/DisjPlan.lean`，导入 `DLMST.UnionPlan` + `DLMST.TreeFindBridge`；模块 343→344，全库 64350→64466 行。
- **`UPlan.memT_or`**；**`UPlan.memT_tree_iff`**；**`UPlan.disj_tree_of_nodup`**。
- **`UPlan.tree_findCW_le_log2`**（`Nodup` 计划的 `UF` 实例上 `≤ log₂ (size p)+1`）。
- 实例：`p4_nodup`、`p4_disj`、`p4_findCW_le`。
- 审计新增 7 行（`Axioms.lean` 现 3031 条 `#print`、3008 条依赖）；umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：静态并序列闭包；交错并-查的逆 Ackermann α 动态分摊仍未写；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百八十二批（SizeDouble，82 行，依赖计数 3008→3012）

- 文件 `DLMST/SizeDouble.lean`，导入 `DLMST.DisjPlan`；模块 344→345，全库 64466→64548 行。
- **`UBS.T.two_pow_dep_le`**（`2 ^ dep ≤ sz`；`Nat.pow_succ` + `Nat.mul_le_mul_right` + `Bal` 的 `sz l ≤ sz r`）。
- `UBS.T.dep_le_log2_again`（`Nat.le_log2` 重推对数界）。
- `UPlan.two_pow_dep_le_size`；实例 `UPlan.p4_two_pow`。
- 审计新增 4 行（`Axioms.lean` 现 3035 条 `#print`、3012 条依赖）；umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：规模侧不等式，非 α 分摊本体；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百八十三批（PlanSeq，51 行，依赖计数 3012→3015）

- 文件 `DLMST/PlanSeq.lean`，导入 `DLMST.FindSeq` + `DLMST.DisjPlan`；模块 345→346，全库 64548→64599 行。
- **`UPlan.foldFindCost_le`**；实例 `p4_seq_le`、`p4_seq_four`。
- 审计新增 3 行（`Axioms.lean` 现 3038 条 `#print`、3015 条依赖）；umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：静态序列总账，非 α 分摊本体；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百八十四批（SessionCore，459 行，依赖计数 3015→3036）

- 文件 `DLMST/SessionCore.lean`，导入 `DLMST.UFUnion`；模块 346→347，全库 64599→65058 行。整体包在 `DLMST.Session` 命名空间（避开 `KruskalConn`／`KruskalUF`／`TreeFindBridge`／`UFUnion` 的 5 处同名）。
- 动机：`UF.step_le` 不被按秩/按大小合并保持，会话模型改在裸父函数 `V → V` + `OrbitAcyclic` 上。
- `orbit_of_fix`、`orbit_ne_of_no_fix`、`exists_fix_orbit`、`dep`/`dep_le`/`dep_fix`/`dep_min`、`rootO`/`rootO_fix`/`orbit_eq_rootO`、`fix_unique_orbit`、`dep_eq_zero_of_fix`、`rootO_of_fix`、`dep_lt_card`、`lt_dep_of_nonfix`。
- `linkP`/`linkP_of_ne`/`linkP_b`、`orbit_link_shadow`/`orbit_link_a`/`orbit_link_b`、**`linkAcyclic`（去掉「被挂点是根」）**；`compressP`、`compressP_eq_of_root`、`compressP_acyclic`、`rootO_compressP_eq`、`dep_compressP_le`、`dep_compressP_self_le_one`。
- 审计新增 24 行（`Axioms.lean` 现 3060 条 `#print`、3036 条依赖，3 条不依赖公理）；umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：会话模型地基；势能不等式、`Wf` 保持、会话总代价、Tarjan 层函数定额均未写；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百八十五批（SizeWf，224 行，依赖计数 3036→3048）

- 文件 `DLMST/SizeWf.lean`，导入 `DLMST.SessionCore`；模块 347→348，全库 65058→65282 行。
- `SizeInv`（`pos`／`card_le`／`doub`）；`two_pow_le_orbit`；`two_pow_dep_le`；`dep_le_log2`；`sizeLink`／`sizeLink_a`／`sizeLink_of_ne`；`sizeLink_linkP_sizeInv`；实例 `wP1`／`wS1_inv`／`wP2`／`wS2_inv`／`w2_dep_le_log2`／`w2_two_pow`。
- 审计新增 12 行（`Axioms.lean` 现 3072 条 `#print`、3048 条依赖）；umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：压缩破坏 `doub`，`SizeInv` 不是跨会话恒等式；α 分摊未写；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百八十六批（SessionRun，197 行，依赖计数 3048→3055）

- 文件 `DLMST/SessionRun.lean`，导入 `DLMST.SizeWf`；模块 348→349，全库 65282→65479 行。
- `dep_le_of_root`；`PS`／`PS.find`／`PS.phi`；`PS.find_pot`；`runFinds_cost`（列表归纳＝会话级逐步归纳）；`dep_linkP_le`；`pot_linkP_le`；`PS.link`／`PS.link_phi_le`；`runPhase`／`runPhase_cost`。
- 审计新增 7 行（`Axioms.lean` 现 3079 条 `#print`、3055 条依赖）；umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：合并增量只到 `|V|` 粗界；`O(m log n)` 的精细记账与 `O(m α)` 层势核算未写；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百八十七批（LevelFn，153 行，依赖计数 3055→3069）

- 文件 `DLMST/LevelFn.lean`，导入 `DLMST.SessionRun` + `DLMST.TowerThreshold`；模块 349→350，全库 65479→65632 行。
- `tpow_mono`；`lt_tpow`；`lev`（`Nat.findGreatest`）；`lev_spec`／`lev_lt`（夹逼）；`lev_le`；`lev_eq_of`；`lev_mono`；`lev_le_lgStar`；层值 `lev_one`／`lev_two`／`lev_three`／`lev_four`／`lev_sixteen`／`lev_65536`／`lev_card_bound`。
- 审计新增 14 行（`Axioms.lean` 现 3093 条 `#print`、3069 条依赖）；umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：层函数本身，非 Tarjan α 分摊；按层记账的合并核算未写；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百八十八批（UnionJump，219 行，依赖计数 3069→3082）

- 文件 `DLMST/UnionJump.lean`，导入 `DLMST.UnionPlan`；模块 350→351，全库 65632→65851 行。
- 对应论文 §4／B2「按大小合并的合并总代价」：每次合并只抬高被挂（较小）一侧，故总跳数 = 各次合并的 `min(sz l)(sz r)` 之和。
- `leavesT`／`sz_eq_length_leavesT`／`memT_leavesT_iff`；`jsum`；`jsum_merge`；`jsum_le`（`Bal t ⟹ jsum t ≤ sz t · log₂ (sz t)`）；`sum_dep_eq_jsum`（`Nodup` 时）；计划层 `UPlan.jsum`／`jsum_le`／`jsum_join`／`leavesT_tree`（`Perm`）／`jsum_eq_sum_dep`／`p4_jsum`。
- 审计新增 16 行（`Axioms.lean` 现 3165 条 `#print`、3130 条依赖）；umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：**边界 (i) 在合并树／计划模型上关闭**（总增量 ≤ n·log n ＋ 跳数=叶子深度和）；「合并树 ↔ 会话父森林」轨迹翻译未写；α 未动；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百八十九批（SessionMerge，147 行，依赖计数 3082→3088）

- 文件 `DLMST/SessionMerge.lean`，导入 `DLMST.SessionRun`；模块 351→352，全库 65851→65998 行。
- 会话层单次合并的**精确**势增量：`dep_linkP_eq_of_root`（`dep' v = dep v + if rootO v = b then 1 else 0`）；`pot_linkP_eq_of_root`（`Φ' = Φ + #{v : rootO v = b}`）；`PS.link_phi_eq_of_root`；`SessionMergeDemo`（`Fin 2` 数值实例）。
- 审计新增 7 行（3130 条依赖中 +6；`idAcyclic` 无公理）；umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：单步精确增量；把第 388 批的 `jsum` 落到真实运行上的轨迹层未写；α 未动；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百九十批（SizeLev，216 行，依赖计数 3088→3107）

- 文件 `DLMST/SizeLev.lean`，导入 `DLMST.SessionMerge` + `DLMST.LevelFn`；模块 352→353，全库 65998→66214 行。
- α 分析的层 + 规模前半：`sz_orbit_step`／`sz_orbit_le_root`／`two_mul_sz_le_rootO`（冻结规模翻倍式）／`sz_le_card`／`lev_le_lgStar_card`／`lev_mono_parent`；**`SizeInv_compressP`**（单点压缩保持翻倍不变量）；`PSS` 状态与 `PSS.find`／`dep_le_log2`／`lev_le`／`find_cost_le`（单次查找 ≤ log₂|V|+1）／`link`／`link_lev_le`；`SizeLevDemo`。
- 审计新增 22 行（依赖计数 +19 到 3107）；umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：层与规模不变量已与会话状态接通（压缩不毁不变量是关键一步），Tarjan 的 index 记账与逐层求和（O(m α)）仍未写；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百九十一批（Ackermann，256 行，依赖计数 3107→3130）

- 文件 `DLMST/Ackermann.lean`，导入 `DLMST.SizeLev`；模块 353→354，全库 66214→66470 行。
- α 的函数层：`ack`（行层级）与单调性全套（`ack_self_le`／`ack_succ_ge`／`ack_mono_row`／`ack_mono_arg`／`ack_ge_succ`）；`ack_one_eq`（`ack 1 m = 2^(m+1)·m`）／`ack_one_ge_pow`／`ack_two_one = 128`／`ack_three_one_ge`（`2^128 ≤ ack 3 1`）；`alphaN`（逆 Ackermann）与 `alphaN_spec`／`alphaN_min`／`alphaN_lt_iff`／`alphaN_mono`；`log2_le_log2`；`tpow_le_ack`；**`alphaN_le_lgStar`**（α ≤ log* + 2）；实例 `alphaN_four = 0`／`alphaN_32 = 2`／`alphaN_two_pow_65536 = 3`。
- 审计新增 27 行（依赖计数 +23 到 3130；`ack`／`ack_zero`／`ack_succ`／`ack_two_one` 无公理）；umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。
- 边界（诚实）：函数层齐全，**α 记账本体（Tarjan index + 逐层求和 → O(m α)）仍未写**，估计 600–900 行；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百九十二批（UnionTraj，647 行，依赖计数 3130→3158）

- 文件 `DLMST/UnionTraj.lean`，导入 `DLMST.UnionJump`、`DLMST.SessionRun`、`DLMST.DisjPlan`；模块 354→355，全库 66470→67117 行。
- **边界 (i) 的运行轨迹桥（静态侧）**：在 TreeUF 的 `parOf` 上补互异版结构引理——`parOf_node_of_mem_left`／`parOf_node_of_not_mem_left`、`parOf_fix_iff`（`parOf t v = v ↔ v = rootT t`）、`orbit_mem`、**`orbit_dep_eq_and_ne`**（首次不动点 = `dep t v` 步，之前的轨道不达根）、**`parOf_acyclic`**、`dep_lt_sz`／`dep_lt_card_nodup`；会话接驳 **`dep_parOf_eq`**（`Session.dep (parOf t) v = dep t v`）、**`pot_parOf_eq`**（`Φ(parOf t) = jsum t`）、`pot_parOf_le`；计划层 `leavesT_tree_perm`／`leavesT_tree_nodup`／**`pot_tree_le`**（`≤ size p · log₂ (size p)`）与实例 `p4_pot_eq = 4`。
- **动态侧**：`UPlan.runPlan`（按计划顺序执行 `Session.linkP`，按大小选挂接方向）、`UBS.T.memT_merge`、**`runPlan_agree`**（叶上恒等 ⟹ `runPlan f p` 叶上与 `parOf (tree p)` 一致、叶外仍为 `f`）、**`runPlan_id_eq`**（`runPlan id p = parOf (tree p)`）——「按计划跑并」= 计划树的父森林。
- 审计新增 28 行（依赖计数 +28 到 3158；全部只依赖三条标准公理）；umbrella 重建通过，`Axioms.lean` EXIT 0，0 sorryAx。复用 `DLMST.DisjPlan` 的 `memT_tree_iff`／`disj_tree_of_nodup` 与 `DLMST.TreeUF` 的 `parOf`（无重复定义）。
- 边界（诚实）：(i) 双层闭合（静态势能 + 可执行轨迹）；剩余唯一大项是 (ii) 的逆 Ackermann α 记账（index 层 + 逐层求和，估计 600–900 行）；义务 4 不做。结论仍为：**可信，未确认**。

## 第三百九十三批（TarjanIdx，230 行，依赖计数 3158→3180）

边界 (ii)（逆 Ackermann α 记账）的第一层：Tarjan 索引。

- **定义**：`Session.idx sz p v = if p v = v then 0 else Nat.findGreatest (fun k => ack k (sz v) ≤ sz (p v)) (lev sz v)`——根取 0；非根取父规模能承受的最大 Ackermann 层，受层 `lev` 封顶。
- **静态引理**：`idx_root`／`idx_nonroot`（定义的两支展开）、`idx_le_lev`（索引 ≤ 层）、**`idx_spec`**（非根 `ack (idx) (sz v) ≤ sz (p v)`；`k = 0` 的见证由 `SizeInv.doub` 给出）、**`not_ack_succ_of_idx_lt_lev`**（索引 < 层 ⟹ `sz (p v) < ack (idx+1) (sz v)`；`Nat.findGreatest_is_greatest`）、`idx_congr`（只依赖 `p v` 一格）、`idx_eq_zero_of_parent_root`（父规模不超自身（如新父为根）⟹ 索引 0，用 `Nat.findGreatest_eq_iff` + `ack_mono_row` + `ack_zero` 排除所有 `k ≥ 1`）、`idx_mono_of_parent_le`（父规模变大 ⟹ 索引不减）。
- **会话状态层**：`PSS.idx`／`PSS.idxPot = Σ_v idx v`；`PSS.idx_le_lev`、`PSS.idx_le_lgStar`（索引 ≤ `log* |V|`）、`PSS.idx_spec`、`PSS.idx_lt_lev_bound`、**`PSS.idxPot_le`**（`Σ idx ≤ |V| · log* |V|`）。
- **单点压缩动力学**（会话模型只有单点 `compressP`）：`PSS.idx_find_self`（被压缩点 `x` 的新父是 `rootO p ac x`，且 `sz (p x) ≤ sz (rootO …)` 由 `sz_orbit_le_root` 在 `k = 1` 处给出，再用 `idx_mono_of_parent_le`）、`PSS.idx_find_other`（`y ≠ x` 时父指针不动 ⟹ 索引不变，`idx_congr` + `linkP_of_ne`）、**`PSS.idxPot_find_ge`**（一次查找后索引势不减，`Finset.sum_le_sum` + 逐点分情况）。
- **非空实例**：`flatPSS`（`Fin 2` 平坦状态）上 `flat_idx_zero`、`flat_idxPot = 0`、`flat_idxPot_le`。
- **审计**：新增 22 行，依赖计数 3158→3180，全部只依赖 `propext / Classical.choice / Quot.sound`；umbrella 重建 EXIT 0，`Axioms.lean` EXIT 0，0 sorryAx。
- **边界（诚实）**：这是 α 记账的静态 + 单点压缩层。并查集语义的**全集链压缩**（自建实现层；论文无并查集）在会话模型尚未定义（UF 层已有 `compressPath`，会话层只有单点 `compressP`）；HU/Tarjan 的「同层扫描 ⟹ 索引严格上升」引理与运行级 telescoping（得 `O(m α)`／`O((m+n) log* n)`）仍未写。义务 4 不做。结论不变：**可信，未确认**。

## 第三百九十四批（ChainCompress，287 行，依赖计数 3180→3202）

会话层的**全集链压缩**（并查集语义——自建实现层；论文无并查集）。

- `chainSet p ac x = (range (dep p ac x)).image (orbit p ac x)`——父链非根点集（根不在内）。
- **`compressChain p ac x`**：链上点全挂 `rootO p ac x`，链外不动；`compressChain_of_mem`／`compressChain_of_not_mem`／`compressChain_root`。
- 结构引理：`mem_chainSet`、**`rootO_not_mem_chainSet`**（根 ∉ 链；若 `orbit k x = rootO x`（`k < dep`）则 `orbit (dep-k)` 回到 `orbit k x`，无环性给出其为不动点，与 `dep_min` 矛盾）、`self_mem_chainSet_iff`（`x ∈ chainSet ↔ p x ≠ x`）、`orbit_mem_chainSet`、**`rootO_orbit`**（`rootO p ac (orbit p k x) = rootO p ac x`，`fix_unique_orbit`）。
- 轨道刻画：`orbit_compressChain_below`（首次入链前 `orbit (compressChain) t z = orbit p t z`）、`orbit_compressChain_mem`（入链后 `0 < t` 即停在 `rootO`）。
- **`compressChain_acyclic`**：链上情形由 `orbit_compressChain_mem` 得 `z = rootO` 与根 ∉ 链矛盾；链外情形用 `Nat.find` 取首次入链 `m`（显式 `let P` + `Nat.find_spec`），分 `k ≤ m`（`orbit_compressChain_below` 归约到原无环性）与 `m < k`（`orbit_add` + `orbit_compressChain_mem` 得 `z = rootO`，根不动）。
- **`SizeInv_compressChain`**：链上点 `hne2 : p z ≠ z`（否则 `rootO = z` 与根 ∉ 链矛盾）后由 `two_mul_sz_le_rootO` + `rootO_orbit`；链外由原不变量；`card_le` 的链上情形被根 ∉ 链排空。
- `PSS.compress`（全集链查找后的状态）与 `PSS.compress_p_mem`／`PSS.compress_p_not_mem`。
- **索引动力学**：`PSS.idx_compress_mem`（`idx_mono_of_parent_le`；链上点的父规模经 `orbit_succ` + `sz_orbit_le_root` 增到根）、`PSS.idx_compress_not_mem`（`idx_congr`）、**`PSS.idxPot_compress_ge`**（`Finset.sum_le_sum`）。
- 实例：`flat_chainSet_empty`、`flat_compress_p`。
- **审计**：新增 22 行，依赖计数 3180→3202，全部只依赖 `propext / Classical.choice / Quot.sound`；umbrella 重建 EXIT 0，`Axioms.lean` EXIT 0，0 sorryAx。
- **边界（诚实）**：α 记账的组合引擎仍缺——「秩 ≥ r 的结点数 ≤ n/2^r」（冻结分量的层叠性，约 150–250 行）与级数递推 `T(m,r) ≤ T(m,log r) + O(m)` 迭代到 `O(m log* n)`／`O((m+n) log* n)` 未写。义务 4 不做。结论不变：**可信，未确认**。

## 第三百九十五批（TarjanRec，125 行，依赖计数 3202→3210）

**α 记账的递推骨架（纯算术）**——阈值递推 `T(m,r) ≤ T(m,log₂r) + O(m)` 迭代到 `O(m log* r)`。

- `log2_lt_self`（`2 ≤ n ⟹ log₂n < n`）：用 `Nat.pow_log_le_self`（`2^log₂n ≤ n`）与 `n < 2^n` 排掉等号。
- `log2_pos_of_two_le`（`2 ≤ n ⟹ 1 ≤ log₂n`）：`Nat.log2_eq_iff` 的三段刻画，若 `log₂n = 0` 则 `n < 2`。
- **`lgStar_log2`**：`2 ≤ n ⟹ log* n = log* (log₂ n) + 1`，`lgStar_eq` 展开后 `ite_eq_right` 取 else 支。
- `log2_pow_window`：`r ≤ 2^(log₂r+1)`，`Nat.lt_pow_succ_log_self (b := 2)` + `Nat.log2_eq_log_two`。
- **`window_mul_le`**：`(m / 2^(log₂ r)) * r ≤ 2m`。这是「秩 ≥ s 的结点数 ≤ m/2^s，每个结点至多 r 次毕业」的记账窗口（`s = log₂ r`）。
- **`master`**：`(hrec : ∀ m r, 2 ≤ r → cost m r ≤ cost m (log₂ r) + add m)` ⟹ `∀ m r, 1 ≤ r → cost m r ≤ cost m 1 + add m * log* r`。对 `r` 强归纳：`r = 1` 平凡；`r ≥ 2` 用 `lgStar_log2` 折一层。
- 非空实例 `demoCost m r = 2m·log* r` 满足递推（`demo_hrec`，等式型），`demo_master` 给出定额。

审计 8 行，全部只依赖三条标准公理。

**边界（诚实）**：秩计数引理 `#{v : 2^r ≤ sz v} ≤ |V|/2^r` 在裸 `SizeInv` 下**不成立**——反例 `V = 4`，两个根各 `sz = 4`：`card_le` 对根恒成立（`p v = v` 时结论是 `sz v ≤ |V|`），`doub` 只约束非根，故两个根可以都是满规模。需要补「根规模求和 = `|V|`」不变量（或冻结分量的层叠性），约 150–250 行，未写。`T(m,r)` 分步核算（第 393/394 批索引动力学 ⟹ `hrec`）未写；义务 4 不变。

## 第三百九十六批（RankCount，296 行，依赖计数 3210→3228）

**秩计数引理——边界 (ii) 组合引擎第一块**：`#{v : log₂ (sz v) = r} ≤ |V| / 2^r`。

- `desc p v := {w : ∃ k, orbit p k w = v}`（classical filter，非计算）、`mem_desc`；**`MassInv p sz := ∀ v, sz v = (desc p v).card`**（子树语义，显式假设）。
- `orbit_add_reach`：`k₁ ≤ k₂ ⟹ orbit (k₂-k₁) (orbit k₁ w) = orbit k₂ w`（`orbit_add` + `Nat.add_sub_of_le`，注意 RHS 形）。
- **`desc_common_reachable`**：共同后代 ⟹ 祖先关系（正步数）；`k₂-k₁ = 0` 支由相异假设排除。
- `sz_orbit_step_le`（每步倍增或不动）、`sz_orbit_mono`（轨道单调）。
- **`two_pow_mul_le_orbit`**：`2^k · sz v ≤ sz (orbit k v)`（`k ≤ dep`），归纳用 `dep_min` 的非不动性。
- **`two_mul_sz_of_reach`**：分 `j > dep`（`orbit_eq_rootO` + `two_mul_sz_le_rootO`；根支需 `orbit_of_fix`）与 `j ≤ dep`（乘法版 + `2 ≤ 2^(j'+1)`）两支。
- **`log2_sz_lt_of_reach`**：`Nat.log2_two_mul`（需 `sz v ≠ 0`，来自 `SizeInv.pos`）+ `log2_le_log2`（Ackermann.lean:180）。
- **`desc_disjoint_of_log2_eq`**：同秩 + 相异 ⟹ 不相交；两个方向分别用 `hne.symm` / `hne`（源的取向易错）。
- `rankClass`；**`class_sum_le`**：`Set.PairwiseDisjoint` + `Finset.card_biUnion` + `card_le_univ` + `MassInv` 改写；**`class_card_mul_le`**：`sum_const` + `smul_eq_mul` + `Nat.log2_eq_iff` 下界 `2^r ≤ sz v`；**`class_card_le`**：`Nat.le_div_iff_mul_le`。
- 实例：`orbit_const`（`cases k` 两步）、`OrbitAcyclic_const`、`demoP`/`demoSz`、`orbit_demoP`、`demo_mass`（`desc 2 = univ` 用统一见证 `k = 1`；`desc v = {v}` 用 `eq_singleton_iff_unique_mem`）、`demo_size`、`demo_class_zero`。

审计 18 行，全部只依赖三条标准公理。

**边界（诚实）**：`MassInv` 未从运行级构造导出；塔级 `lev` 不可用于计数（父层可等于子层）；`T(m,r)` 记账实例化未写；义务 4 不变。

## 第三百九十七批（MassRoots，133 行，依赖计数 3228→3237）

**`MassInv` 的静态后果：根的后代划分全集、根规模总和 = |V|**（裸 `SizeInv` 缺的计数面）。

- `roots p := univ.filter (fun v => p v = v)`（可计算）。
- `rootO_mem_roots`（`rootO_fix`）、`desc_rootO_self`（`orbit_eq_rootO` 于 `k = dep`）。
- **`desc_disjoint_roots`**：`hu : p u = u`、`hv : p v = v`、`u ≠ v` ⟹ 后代不交；共同的 `w` 给出祖先关系，再被 `orbit_of_fix` 压成 `u = v`。**不需要 `OrbitAcyclic`**（删去后无警告）。
- **`roots_biUnion_univ`**：`(roots p).biUnion (desc p) = univ`（每个 `w` 用 `rootO w` 见证）。
- **`roots_sum_eq`**：`Σ_{v∈roots} sz v = |V|`（`PairwiseDisjoint` + `card_biUnion` + `MassInv` 改写 + `card_univ`）。
- `mass_sz_le_card`：`sz v ≤ |V|`（`desc` 的 `card_le_univ`，不用 `SizeInv`）。
- **`not_two_full_roots`**：两个相异根且都 `≥ |V|` ⟹ `False`。子集 `{u,v} ⊆ roots` 的 `sum_pair` 下界 + `roots_sum_eq` + `Fintype.card_pos_iff`（空集时不存在 `u`）；`omega` 收尾。
- `class_card_eq_zero_of_lt`：`|V| < 2^r` ⟹ `(rankClass sz r).card = 0`（`Nat.le_mul_of_pos_left` + `class_card_mul_le`）。
- 实例 `demo_roots_sum`。

审计 9 行，全部只依赖三条标准公理。

**边界（诚实）**：`MassInv` 未从运行级导出；`T(m,r)` 记账实例化未写；义务 4 不变。


## 第三百九十八批（MassDyn，373 行，依赖计数 3237→3260）

`MassInv` 在**并**下的保持与在**压缩**下的机检反例，坐标仍是会话模型（`DLMST.Session`）。核心事实：`linkP p a b` 是 `b ↦ a`（新根 `a` 吸收旧根 `b` 的子树）。

**并的动力学**

- `desc_linkP_of_ne`：`p a = a`、`p b = b`、`a ≠ b`、`z ≠ a` ⟹ `desc (linkP p a b) z = desc p z`。证明按「旧轨道是否在 `k` 前首达 `b`」分支：首达位置 `j` 取 `Nat.find`（`Nat.find_spec` 给 `j ≤ k` 与命中，`Nat.find_min` 给极小性）；`j < k` 时新轨道在 `j + 1` 处落到 `a`（`orbit_link_shadow` + `linkP_b` + `orbit_link_a`）与 `z ≠ a` 矛盾；`j = k` 时 `z = b`，旧轨道在 `k` 处即到达；无命中时影子 `orbit_link_shadow` 直接搬。
- `desc_linkP_a`：`desc (linkP p a b) a = desc p a ∪ desc p b`。正向：新轨道到 `a` 时若旧轨道碰过 `b` 则旧轨道到达 `b`，否则影子给出旧轨道到达 `a`；反向两个方向分别处理（旧到 `a` 且碰过 `b` 时首达必严格早于 `k`——`a = b` 矛盾排除 `j = k`——此后新轨道停在 `a`；旧到 `b` 时首达后一步即 `a`）。
- **`MassInv_linkP`**：`MassInv p sz`、`a`/`b` 为相异根 ⟹ `MassInv (linkP p a b) (sizeLink sz a b)`。`z = a` 处用 `desc_linkP_a` + `Finset.card_union_of_disjoint` + `desc_disjoint_roots`（第 397 批）+ `hmass`；其余用 `desc_linkP_of_ne` + `sizeLink_of_ne`。

**压缩反例（机检）**

- `chainP : Fin 3 → Fin 3`（`0 ↦ 1 ↦ 2 ↦ 2`）；`chain_orbit0`/`chain_orbit1`/`chain_orbit2`（轨道公式，归纳步用影子与常量段）；`chain_acyclic`（`fin3_three` 三分法 + 轨道公式）；`chain_roots = {2}`、`chain_rootO = 2`（`rootO_mem_roots` + `roots` 过滤）；`chain_dep_ge_two`（`dep_fix` 与 `0`/`1` 非不动点）；`chain_mem0`/`chain_mem1`（`chainSet` 成员）；`chain_compress`（`compressChain chainP chain_acyclic 0 = fun _ => 2`，三支分别用 `compressChain_of_mem`/`of_not_mem` 与 `rootO_not_mem_chainSet`）。
- `desc_one`（旧 `desc 1 = {0,1}`）与 `desc_new_one`（新 `desc 1 = {1}`，压缩后函数为常量 `2`，用 `orbit_const`）；`chainSz := fun v => (desc chainP v).card`（`chain_mass` 按 `rfl`）；**`mass_compress_fails`**：`¬ MassInv (compressChain chainP chain_acyclic 0) chainSz`（`sz 1 = 2 ≠ 1`）。

审计 23 行，全部只依赖三条标准公理（`chainP`/`chainSz` 为 def；`chainSz` 非可算）。

**边界（诚实）**：`MassInv` 仍是显式语义假设；本批结论是架构性的——秩计数（第 396/397 批）只能在**冻结的合并森林**上用，压缩破坏子树语义；双层模型 `Shortcut f p`（`p v` 是 `f v` 的 `f`-祖先）与 `idx/lev` 传输未写；`T(m,r)` 记账实例化未写；义务 4 不变。

## 第三百九十九批（Shortcut，172 行，依赖计数 3260→3272）

双层模型的**结构层**：冻结森林 `f`（秩计数侧，第 396/397 批）+ 快捷指针 `p`（压缩侧，第 394 批 `compressChain` 的动力学侧）。

- **`Shortcut f p := ∀ v, ∃ k, 1 ≤ k ∧ orbit f k v = p v`**（`p` 每一步是 `f` 的 `≥1` 步）。
- `orbit_shortcut`：`∀ t, ∃ k ≥ t, orbit f k v = orbit p t v`（归纳：复合两步，`orbit_add` 折叠 `f` 步）。
- `Shortcut.trans`（复合：`f → p → q` 仍快捷，用 `orbit_shortcut` 把 `p`-步换成 `f`-步）、`Shortcut.of_eq`（`p = f`）。
- `Shortcut.acyclic`：`hs : Shortcut f p`、`hf : OrbitAcyclic f` ⟹ `OrbitAcyclic p`（`p`-周期 `orbit p t x = x`（`t ≥ 1`）⟹ `orbit f k x = x`（`k ≥ t`）⟹ `f x = x`；再由 `orbit_of_fix` 与 `hs x` 得 `p x = x`）。
- `Shortcut.rootO_eq`：`rootO p hp x = rootO f hf x`（`orbit_shortcut` 得 `w = orbit f k x = orbit p (dep p) x`，`p w = w`；`hs w` 给 `f`-周期 ⟹ `f w = w`（无环性）；`dep_min` 排除 `k < dep f`，`orbit_eq_rootO` 收口）。
- `sz_orbit_mono_from`：`k ≤ j ⟹ sz (orbit p k v) ≤ sz (orbit p j v)`（`Nat.add_sub` 拆分 + `sz_orbit_step_le` 逐步）。
- `Shortcut.sz_mono`：`sz v ≤ sz (p v)`（`hs v` 取 `k ≥ 1`，`sz_orbit_mono`）。
- **`sizeInv_of_shortcut`**：`SizeInv f sz` ⟹ `SizeInv p sz`。`card_le` 支 `sz_le_card hwf hf`；`doub` 支：`p v ≠ v ⟹ f v ≠ v`（否则 `hs` 与 `orbit_of_fix` 使 `p v = v`），`hwf.doub` + `orbit_one` 双向改写 + `sz_orbit_mono_from` + `omega`。**命名陷阱**：不能叫 `Shortcut.SizeInv`——该前缀会影响后续 `Shortcut.*` 声明中对 `SizeInv` 的名字解析（实测报 "expected Shortcut"）。
- `Shortcut.lev_le`：`lev_mono (Shortcut.sz_mono hs hwf v) (hwf.pos v)`。
- **`compressChain_shortcut`**：`compressChain f ac x` 满足 `Shortcut f`。链上：`k = dep f ac x ≥ 1`（`dep ≠ 0` 由 `mem_chainSet` 的 `k < dep` 直接得到），`orbit f (dep) v`：`v = orbit f k x`，`orbit_add` 反向折叠为 `orbit f (k + dep) x`，`orbit_eq_rootO`（`dep ≤ k + dep`）给 `rootO`，与 `compressChain_of_mem` 的取值一致；链外 `k = 1`、`compressChain_of_not_mem`。
- 实例 `chain_shortcut` 与对照 `chain_shortcut_not_mass`（同一压缩：快捷层成立、`MassInv` 不成立）。

审计 12 行，全部只依赖三条标准公理。

**边界（诚实）**：结构层完成；运行级双层状态（合并改 `f`、压缩改 `p`、不变式 `Shortcut f p` 的保持）与 `idx`/`lev` 沿层的记账实例化（`T(m,r)` 会合）未写；义务 4 不变。

## 第四百批（RankGrad，469 行，依赖计数 3272→3293）

- **单步**：`log2_parent_lt_root`（链上点旧父非根 ⟹ 压缩后父 `log₂` 秩严格上升；轨道段 `p v → rootO` 上 `log2_sz_lt_of_reach`）；`orbit_inj_below`（`dep` 之前轨道单射）。
- **秩势**：`rankUsed := Σ_{p v ≠ v} log₂ (sz (p v))`；`rankUsed_le_card`（`≤ |V|·log₂|V|`）；`rankUsed_step`（压缩不降；链上分 `rootO = v`／`p v = v`／否则三支）。
- **毕业集**：`gradSet := (range (dep−1)).image (orbit · x)`；`mem_gradSet`；`gradSet_card = dep−1`（`card_image_of_injOn` + `orbit_inj_below`）；`rankUsed_grad_step`（毕业点 `+1` 以上）。
- **收支**：`compress_pot_add : rankUsed + |gradSet| ≤ rankUsed'`（逐点 `+` 指示函数求和，`Finset.sum_ite_mem` 收基数）；`compress_find_budget : dep + 1 + rankUsed ≤ rankUsed' + 2`。
- **运行**：`costFind`／`runCompress`／`costRun`；`rankBudget := cap − rankUsed`（递减）；`find_budget_decr : dep + 1 + 预算' ≤ 预算 + 2`（用 `rankUsed_le_card` 于压缩态）；`run_budget : cost + 末预算 ≤ 初预算 + 2m`（列表归纳）；**`run_cost_le : costRun ≤ 2m + |V|·log₂|V|`**。
- **实例**：`tP : Fin 4`（`0→1→3, 2→3, 3→3`）、`tSz = 1,2,1,4`；`t_acyclic`（轨道公式四分法）、`t_size`（三个字段 `decide`）、`t_dep_eq = 2`、`t_rootO = 3`、`t_compress`、`t_rankUsed = 5`／`t_rankUsed' = 6`、`t_gradSet_card = 1`、`t_graduation : 5+1 ≤ 6`、`t_run_cost`。
- **陷阱**：递减预算与递增势的归纳方向（递增势会使归纳式要求 `R' ≤ R`，矛盾——必须用 `cap − rankUsed`）；`mem_gradSet.mp` 被解析为常量名 `mem_gradSet.mp`（需 `(mem_gradSet hac).mp`）；`rw [hkv]` 与 `rw [← hkv]` 在 `p v ≠ v` 目标上的方向（目标含 `v`，需 `←`）；`rw [h]`/`rw [← h]` 在 `orbit_add_reach` 结论上的方向；`t_graduation` 中 `rw [...]` 直接闭合目标导致 `exact` 多余（改用 `omega` 组合三条等式）。
- **边界（诚实）**：`log₂` 秩毕业账（路径压缩单用经典 `O(m + n log₂ n)`），**不是** `T(m,r) ≤ T(m, log₂ r) + O(m)` 的 `log*` 迭代——`lev`/`idx` 逐层递推（`hrec` 实例化）未写；`link` 段仍用第 386 批粗界；无 RAM 计时；义务 4 不变。

## 第四百零一批（RankLink，169 行，依赖计数 3293→3303）

- **合并抬秩**：`rankUsed_linkP_ge : rankUsed + 1 ≤ rankUsed (linkP p a b) (sizeLink sz a b)`（`a`、`b` 为根、相异；`b` 格秩势 `0 → log₂ (sz a + sz b) ≥ 1`，其余点逐点不降；`univ.erase b` 上比较，`Finset.sum_erase_add` 拆和）。
- **合并耗预算**：`link_rankBudget_decr : 1 + 预算' ≤ 预算`（压缩态收顶用 `rankUsed_le_card` + `sizeLink_linkP_sizeInv` + `linkAcyclic`）。
- **`PSS` 层**：`run_link_step`（同陈述，直接给三段组合用）。
- **三段总账**：`runPhaseRank_budget : cost₁ + 1 + cost₂ ≤ 2m₁ + 2m₂ + 预算₀`（`run_budget`、`run_link_step`、`run_budget` 线性组合）；`runPhaseRank_cost : ≤ 2m₁ + 2m₂ + |V|·log₂|V|`。
- **实例**（`Fin 2` 平坦态合并 `0 ← 1`）：`flat_base_rankUsed = 0`、`flat_link_rankUsed = 1`、`flat_link_graduation : 0+1 ≤ 1`、`flat_link_budget : 2 → 1`、`flat_phase_demo`。
- **陷阱**：`if_neg` 方向（条件为 `a = b`，用 `if_neg hab`）；`runPhase_cost` 与第 386 批重名（改名 `runPhaseRank_*`）；`decide` 化不动含 `noncomputable linkP`/`Nat.log2` 的 `Finset.sum`（用 `Fin.sum_univ_two` + `simp`）；未用的 `ha` 从 `rankUsed_linkP_ge` 删除。
- **边界（诚实）**：查找＋合并交替总账 `≤ 2m + 2n + |V|·log₂|V|` 机检成立（取代第 386 批每次合并 `≤ |V|` 的粗界）；仍是 `log₂` 秩账，**不是** `T(m,r) ≤ T(m, log₂ r) + O(m)` 的 `log*` 迭代（`lev`/`idx` 逐层递推未写；第 400 批已排除两条自然猜想）；无 RAM 计时；义务 4 不变。

## 第四百零二批（TwoLayer，179 行，依赖计数 3303→3312）

- **工具**：`exists_orbit_rootO_of_ne`（非根 ⟹ 轨道 ≥1 步到根）；`fix_of_rootO_self`（`rootO p v = v` ⟹ `p v = v`）。
- **合并保持**：`Shortcut.linkP : Shortcut f p → f b = b → a ≠ b → Shortcut (linkP f a b) (linkP p a b)`（按 `p v = b` 分支；直达者用 `Nat.find` 首次命中原根、`orbit_link_shadow` 前缀一致；非直达者整个前缀不碰 `b`）。
- **`p`-根来源**：`Shortcut.p_fix_of_f_root`（`f`-根即 `p`-根：`dep = 0` + `rootO_eq` + `fix_of_rootO_self`）。
- **压缩保持**：`shortcut_compressChain : Shortcut f p → Shortcut f (compressChain p hp x)`（`f` 不动；链上换根到 `f`、链外复用原见证）。
- **实例**（`Fin 2`）：`flat_sc`、`flat_link_sc`、`flat_p_fix`、`flat_compress_sc`。
- **陷阱**：非成员支见证必须复用 `hs v`（`k=1` 会把 `p v` 误当 `f v`）；`orbit f 0 v` 的化简要显式 `orbit_zero`（未注册 simp）；`show ... from ha` 依赖 `orbit` 零步 defeq。
- **边界（诚实）**：关系层保持完成；`LSS` 运行状态（三不变量打包 + `find`/`link` 迁移）未写；`idx`/`T(m,r)` 未写；义务 4 不变。

## 第四百零三批（LSS，165 行，依赖计数 3312→3328）

- **状态**：`LSS` = `f`／`acf`／`sz`／`sinv : SizeInv f sz`／`mass : MassInv f sz`／`p`／`hsc : Shortcut f p`；`LSS.acp`（`p` 无环，`Shortcut.acyclic`）。
- **迁移**：`LSS.find`（只压快捷层：`compressChain` + `shortcut_compressChain`）；`LSS.link`（两层同转挂：`linkAcyclic`／`sizeLink_linkP_sizeInv`／`MassInv_linkP`／`Shortcut.linkP`）。
- **投影**：`LSS.toPSS`（`sizeInv_of_shortcut`）。
- **访问式**：`find_p/find_f/find_sz`、`link_p/link_f/link_sz`、`toPSS_p/toPSS_sz`（全 `rfl`）；`runFind` + `runFind_f`／`runFind_sz`。
- **实例**（`Fin 2`）：`flat_mass`（`desc = {v}`）、`flatLSS_find_sz`、`flatLSS_link_sz`、`flatLSS_link_mass`、`flatLSS_link_sc`。
- **陷阱**：命题定义用 `theorem`（`defProp` linter）；`noncomputable def`（依赖 `compressChain`/`linkP`）；`orbit_of_fix` 的 `hz` 是单点等式（传 `rfl`）。
- **边界（诚实）**：`runFind` ↔ `runCompress L.toPSS` 模拟引理需 `dep` 对无环性证明无关（`dep_congr` 族）——未写；`idx`/`T(m,r)` 未写；义务 4 不变。

## 第四百零四批（TwoLayerSim，202 行，依赖计数 3328→3342）

- **证明无关**：`dep_congr`（`dep` 只由 `p` 与点的首次不动点决定，与无环性证明项无关；双向用 `dep_min`/`dep_fix` + `omega`）；`rootO_congr`（`show` + `dep_congr`）；`chainSet_congr`（`mem_chainSet` 逐点化，`constructor` 两支）；`compressChain_congr`（`funext`，`rw [chainSet_congr, rootO_congr]`）。
- **跨 `p` 运输**：`dep_congr_p`；`compress_congr_aux`（`subst hpq` 避开 "motive is not type correct"）。
- **运行一致性**：`runCompress_p_sz_congr`（对查找串归纳；步进 `compress_congr_aux` + `simpa [PSS.compress]`；`generalizing S T` 后 ih 传 `hp' hs'`）；`costFind_congr_p`（`congrArg (· + 1)`）；`costRun_congr_p`。
- **模拟**：`LSS.runFind_p_sz`（`LSS.find x` ↔ `L.toPSS.compress x` 由 `runCompress_p_sz_congr` 桥接，归纳后 `simpa [LSS.runFind, runCompress]` 收口）。
- **账本**：`LSS.costFind`/`LSS.costRun`（`noncomputable def`，`dep` 依赖 `Nat.find`）；**`LSS.costRun_eq`**（两套运行同一笔账：`h1` 用 `dep_congr_p (by simp [LSS.toPSS])`，`h2` 用 `runCompress` 级 `costRun_congr_p`）；**`LSS.runFind_cost`**（`rw [LSS.costRun_eq]; exact run_cost_le L.toPSS l`）。
- **实例**（`Fin 2` 平坦态）：`flatLSS_cost_nil`（`rfl`）、`flatLSS_ledger`（`LSS.runFind_cost LSSDemo.flatLSS [0,1]`）。
- **陷阱**：命名空间内 `LSS.costRun`/`LSS.costFind` 抢非限定名消解（`costRun L.toPSS` 报 "expected LSS"）——调用点限定 `Session.costRun`/`Session.costFind`；`generalizing` 后状态参数是隐式（`ih hp' hs'`）；`L.runFind []` 桥接需展开 `LSS.toPSS`（`simp [... , LSS.toPSS]`）。
- **边界（诚实）**：合并段运行时对接（`LSS.link` ↔ `PSS.link` 的账、`runPhaseRank` 在 `LSS` 上重启）未写；`idx` 沿层记账与 `T(m,r)` 会合未写；义务 4 不变。

## 第四百零五批（PhaseLSS，117 行，依赖计数 3342→3348）

- **装配**：`LSS.p_fix_of_f_root`（`Shortcut.p_fix_of_f_root L.hsc L.acf L.acp ha`）。
- **投影访问式**：`LSS.link_toPSS_p`／`LSS.link_toPSS_sz`（均 `rfl`）。
- **三段总账**：**`LSS.runPhase_budget`**（查找串①–合并–查找串②，`≤ 2m₁+2m₂+rankBudget L.toPSS.p L.toPSS.sz`）：`h1`/`h2` 用 `LSS.costRun_eq` 换到投影；`hap`/`hbp` 用 `LSS.runFind_p_sz` 的 `p` 桥 + `LSS.p_fix_of_f_root`；`hlep`/`hcardp` 用 `sz` 桥；`hpEq` 由 `simp [LSS.toPSS_p, LSS.link_p, PSS.link, hP]`；`hc := costRun_congr_p hpEq l2`；`rw [h1,h2,hc]` 后 `runPhaseRank_budget`。
- **无预算形**：**`LSS.runPhase_cost`**（`rankUsed_le_card` + `unfold rankBudget at h` + `omega`）。
- **实例**：`flatLSS_phase`（`Fin 2` 平坦双层态，空串 → 合并 `1↦0` → 查 `0`）。
- **陷阱**：`runPhaseRank_budget` 在 `RankLink` 模块（`TwoLayerSim` 只导入 `LSS`）——需 `import DLMST.RankLink`。
- **边界（诚实）**：`log₂` 秩账的双层三段收支完成；`idx`/`lev` 逐层记账与 `T(m,r)` 会合未写；无 RAM 计时；义务 4 不变。

## 第四百零六批（LSSRun，174 行，依赖计数 3348→3362）

- **预算步进**：`LSS.runFind_budget`（`costRun l + 预算(L.runFind l) ≤ 2|l| + 预算(L)`；`costRun_eq` + `runFind_p_sz` 对齐 + `run_budget` + `omega` 调换加法序）；`LSS.link_budget`（`1 + 预算(link) ≤ 预算`；`p_fix_of_f_root` 转根 + `link_rankBudget_decr`）。
- **轨迹类型**：`LTrace : LSS V → LSS V → Type _`（索引族；`Type` 固定过小会报 universe 错）。
- **代价与配额**：`LTrace.cost`（`noncomputable`，`.finds` 取 `L.costRun l`）、`LTrace.len`（查找串计 `|l|`、合并计 1；`noncomputable` 因类型涉及 `runFind`）。
- **总账**：**`LTrace.cost_budget`**（对轨迹归纳，两分支 `omega`）；**`LTrace.cost_le`**（`rankUsed_le_card` + `unfold rankBudget at h` + `omega`）。
- **实例**：`flat_root0/1`、`flat_ne/le/card`、`flatLinked_p0`（`rw [LSS.link_p, linkP_of_ne …]; rfl`）、`flatLinked_cost0`（`dep_eq_zero_of_fix` + 同名证明项匹配）、`demo_cost = 2`、`demo_len = 2`、`demo_ledger`。
- **陷阱**：`simp` 无法在语句层把 `runFind []` 与 `flatLSS` 互换（`implicit` 透明层）；`def` 内证明项被抽成 `_proof_N` 导致无法回指——轨迹形状改为不含 `runFind []`，并把链路假设提为文件级定理（`flat_root0` 等）以保证两侧同形。
- **边界（诚实）**：`log₂` 秩账的任意轨迹形式完成；`T(m,r) ≤ T(m, log₂ r) + O(m)` 迭代与 `idx`/`lev` 逐层充电未写；无 RAM 计时；义务 4 不变。

## 第四百零七批（TarjanIter，74 行，依赖计数 3362→3365）

- **迭代装配**：**`iter_logStar`**（`(∀ m r, 2 ≤ r → T m r ≤ T m (log₂ r) + c·m) → ∀ m r, 1 ≤ r → T m r ≤ T m 1 + c·m·log* r`；`Nat.strong_induction_on`，基底 `r = 1` 用 `lgStar_one`；步进用 `Nat.log2_lt`＋`Nat.lt_two_pow_self`、`log2_pos_of_two_le`、`lgStar_eq`＋`if_neg`）。
- **非空**：`iter_premise_demo`（前提对 `T := c·m·log*` 成立）、`iter_demo`（结论触发）。
- **陷阱**：`Nat.log2_pos`/`Nat.log2_lt_self` 在此 mathlib 不存在；`1 + lgStarAux …` 与 `lgStar … + 1` 的交换用 `show` + `omega`；`rw` 后目标已闭时 `omega` 报 "No goals"。
- **边界（诚实）**：**条件性装配**——递推本体（具体并查集的 `T(m,r) ≤ T(m, log₂ r) + O(m)`，Tarjan `idx` 充电）未写；无 RAM 计时；义务 4 不变。

## 第四百零八批（LevelPath，108 行，依赖计数 3365→3373）

- **层单调**：`lev_p_ge`；`lev_orbit_mono`（对 `j = i + k` 归纳，`orbit_succ`）；`lev_rootO_ge`；`lev_chain_le_lgStar`。
- **压缩不降层**：**`lev_compressChain_ge`**（链上 `mem_chainSet` + 单调到 `dep`；链外 `lev_p_ge`）。
- **实例**：`flat_lev_p`、`flat_lev_root`、`flat_lev_compress`。
- **陷阱**：`obtain ⟨k, rfl⟩` 后 `induction k` 会泛化 `hij`（ih 带前件，要传 `Nat.le_add_right i k`）；`rootO` 与 `orbit dep` 的 defeq 用 `simpa [rootO]`。
- **边界（诚实）**：结构不变量（充电骨架）；`idx` 严格增计数未写；递推本体未写；无 RAM 计时；义务 4 不变。

## 第四百零九批（LevelCount，165 行，依赖计数 3373→3386）

- **计数**：`riseCount`（`f k < f (k+1)` 的次数，可计算）、`riseCount_const`、`riseCount_mono`（前缀单调）。
- **记账核心**：**`riseCount_le`**（逐步不降 ⟹ `f 0 + riseCount f N ≤ f N`；每升一层至少花 1 个规模单位，归纳 + `split_ifs` + `omega`）。
- **查找上的界**：**`lev_riseCount_le`**（一次查找沿 `dep` 步轨道严格升层 ≤ `log* |V|`：`lev_orbit_mono` 给逐步不降，`lev_chain_le_lgStar` 给层顶）；`lev_riseCount_le_of_le`（任意前缀同界）。
- **实例**：平坦态 `flat_lev_zero`／`flat_riseCount = 0`／`flat_rise_ledger`；陡态 `steepP`／`steepS`／`steepAcyclic`／`steepInv`／`steepPSS`，`steep_lev0 = 0`、`steep_lev1 = 1`、**`steep_rise = 1`**（非空洞的真实升层）、`steep_ledger`。
- **陷阱**：`rw [Nat.add_succ]` 后的 `(N+k).succ` 与 `show` 写的 `N+k+1` 不认 defeq（改 `simp only [riseCount]` + `omega`）；`by decide` 遇自由变量报错（`flat_lev_zero` 用 `fin_cases` + 具体点）；`fin_cases` 替换出的 `(fun i => i) ⟨0,⋯⟩` 与字面 `0` 不同形（`steepAcyclic` 改一般 `x` 分支，`heq : 1 = x` 直接收口）。
- **边界（诚实）**：升层计数骨架，不是 `T(m,r)` 递推本体；Tarjan 索引充电（未升层步摊到 `idx`/层得 `O(m α)`）未写；无 RAM 计时；义务 4 不变。

## 第四百一十批（LevelWindow，185 行，依赖计数 3386→3402）

- **算术核心**：`two_pow_mul_le_of_double`（逐步翻倍 ⟹ `a·2^N ≤ f N`）、`window_lt_of_double`。
- **轨道翻倍**：`orbit_double_step`（`k < dep`，`dep_min` + `SizeInv.doub` + `orbit_succ`）、`orbit_window_growth`（`N ≤ dep`）。
- **同层窗口**：**`orbit_same_window_lt`**（`tpow ℓ ≤ sz x`、`sz (orbit N) < tpow (ℓ+1)` ⟹ `N < tpow ℓ`；`tpow ℓ·2^N < 2^(tpow ℓ)` 与 `Nat.pow_le_pow_right` 矛盾）；**`lev_run_lt_tpow`**（`lev` 首尾同为 `ℓ` ⟹ `N < tpow ℓ`，`lev_spec`/`lev_lt` 取窗）。
- **实例**：`flat_dep`／`flat_window`／`flat_run`；`steep_growth`；`winP`／`winS`／`winAcyclic`／`winInv`／`winPSS`（`Fin 8`，`4 → 8`）上 `win_lev0`／`win_lev3`／**`win_run : 1 < tpow 2`**。
- **陷阱**：`rw` 会把已成 `rfl` 的目标先关掉并错定隐式 `a`（用 `have h0' : a ≤ sz (orbit 0) := h0`）；`hlo ▸ lev_spec h1` 方向必要；`fin_cases` 分点后 `hv` 不同形（真非根点 `absurd rfl hv`，其余 `decide`）。
- **边界（诚实）**：块大小是记账输入；层块整链总账与 `idx` 跨查找充电（`O(m α)`）未写；无 RAM 计时；义务 4 不变。

## 第四百一十一批（TraceLevel，154 行，依赖计数 3402→3412）

- **合并侧**：`sizeLink_self_le`（只有被挂根支变长）、`sizeLink_pos`、**`lev_mono_table`**（跨规模表同一点层单调）、**`lev_sizeLink_ge`**。
- **轨迹**：**`LTrace.sz_mono`**／**`LTrace.lev_mono`**（任意查找/合并交错下逐点规模与层不减；查找支 `runFind_sz` 换表，合并支 `link_sz` + `sizeLink_self_le`/`lev_sizeLink_ge`）、**`LTrace.lev_between`**（`lev 初 ≤ lev 末 ≤ log* |V|`）。
- **实例**：`flat_trace_lev`；**`demo_lev_strict`**（合并后点 `0` 的层 `0 → 1`，用 `hfun : sz = fun z => if z = 0 then 2 else 1` 形式只因目标里 `sz` 未展平）；`demo_trace_mono`。
- **陷阱**：`rw [LSS.runFind_sz]` 先关 `rfl` 目标；`lev_sizeLink_ge … a b` 还须应用 `v`；点等式 `hsz` 无法穿透 `lev` 的函数参数（用函数等式 `hfun`）。
- **边界（诚实）**：跨状态的层单调（时间骨架）；`idx` 核计 / `T(m,r)` 递推未写；无 RAM 计时；义务 4 不变。

## 第四百一十二批（RootStable，75 行，依赖计数 3412→3417）

- **压缩不动根**：**`PSS.rootO_compress`**（`rootO (S.compress x) v = rootO S v`——`compressChain_shortcut` + `Shortcut.rootO_eq` 收口）。
- **双层状态**：**`LSS.find_rootO`**（一次查找不动根）、**`LSS.runFind_rootO`**（一串查找不动根，对列表归纳）。
- **实例**：`flat_find_root`、`flat_run_root`（平坦态 `[0,1]` 两查找）。
- **陷阱**：`PSS.compress` 的 `p` 是 `compressChain` 包装（`show` 展开；`Shortcut.rootO_eq` 参数序「快捷、原无环、新无环」）；`LSS.find` 只换 `p`，一侧用 `LSS.find_p` 换形。
- **边界（诚实）**：合并侧根迁移公式 `rootO (linkP p a b) v` 未写（需 `linkP` 轨道追踪，库中无 `orbit_linkP`/`rootO_linkP`）；跨时间翻倍计数与 `idx` 核计（`O(m α)`）未写；无 RAM 计时；义务 4 不变。

## 第四百一十三批（MergeRoot，225 行，依赖计数 3417→3429）

- **根迁移**：**`rootO_linkP`**（`rootO (linkP p a b) v = if rootO p v = b then a else rootO p v`——`orbit_link_shadow` + `fix_unique_orbit`，两分支以 `dep_min`/`orbit_eq_rootO` 排除碰 `b`）；**`rootO_linkP_a`**（留 `a`）、**`rootO_linkP_b`**（迁 `a`）。
- **`LSS` 层**：**`LSS.link_rootO`**（`f`-根转 `p`-根 + `rootO_congr` 桥接无环性证明）、**`LSS.link_find_rootO`**（合并后再查找根不变）。
- **实例**：`flat_rootO_all`／`flat_link_root`／`flat_link_find_root`（`Fin 2`）；`demoP3_acyclic`／`demo_rootO_two`／`demo_link_root_two`／`demo_link_root_zero`（`Fin 3` 链 `2→1→1`）。
- **陷阱**：`Nat.le_or_lt` 不存在（用 `Nat.le_total`）；`orbit_link_shadow` 避让前提是有界型；`rootO_congr` 的 `p` 隐式；`rw` 不在 `= rootO` 上自动收口（显式 `rfl`）；`fin_cases` 字面形状用 `change`。
- **边界（诚实）**：单次合并的静态迁移；跨时间翻倍计数与 `idx` 核计（`O(m α)`）未写；无 RAM 计时；义务 4 不变。

## 第四百一十四批（IdxFail，238 行，依赖计数 3429→3446）

- **真命题**：**`idx_eq_zero_of_lev_zero`**（`lev sz v = 0 → idx sz p v = 0`——小点从不欠账，由 `idx_le_lev` 直接收口）。
- **猜想 1 的机检反驳**：`Fin 4` 上 `pA : 0↦0, 1↦0, 2↦1, 3↦0`、`szA : 4,2,1,1`（`pAInv` 机检；`auxA`／`pAAcyclic` 机检无环）；点 `2` 的父从 `1` 改到根 `0`，`lev 2 = 0`（`levA_two`）故 `idx 2 = idx' 2 = 0`（`idxA_two`／`findA_idx_two`），**`idx_strict_fails : ¬ (S4.idx 2 < (S4.find 2).idx 2)`**——「压缩严格升索引」不成立。
- **猜想 2 的机检反驳**：`Fin 8` 上 `pB : 1↦0, 2↦1, 3↦2`、`szB : 8,4,2,1`（`pBInv` 机检；`auxB`／`pBAcyclic` 机检无环）；压缩 `3` 时点 `2` 的父从 `1` 改到根 `0`，而 `lev 4 = lev 8 = 2`（`levB_one`／`levB_zero`，同处 `[tpow 2, tpow 3)` 窗口）、`rootO 2 = 0`（`rootB_two`），**`lev_parent_not_strict : ¬ (lev szB 1 < lev szB (rootO pB _ 2))`**——「压缩严格升父层」不成立。
- **意义**：第 408–413 批文末的「第 400 批已排除两条自然猜想」此前只是分析性结论；本批把它变成机检见证（用户方针：反面要有机检见证）。
- **陷阱**：`orbit_add p a b x` 的右端是 `orbit p b (orbit p a x)`（先远后近）；无环性 `k = 1` 支不能用 `decide`（目标是假的 `p x = x`，须 `exact heq`）；`k ≥ 3` 支用 `auxA`／`auxB`（`j + 3` 步到 `0`）+ `subst`；`succ (succ (succ j))` 与 `j + 3` 的 defeq 偏差须 `have … := heq` 换形；`S4.sz` 与 `szA` 不同形（先 `show S4.sz = szA from rfl`）。
- **边界（诚实）**：本批是**反驳**；Tarjan 真正的 `idx` 充电（另一索引定义下的「同层扫描 ⟹ 索引上升」内核 + 运行级 telescoping，`O(m α)`）**仍未写**；跨时间翻倍计数未写；无 RAM 计时；义务 4 不变。

## 第四百一十五批（RootCount，150 行，依赖计数 3446→3451）

- **`LTrace.changes v`**：轨迹中 `v` 的根在合并步上改变的次数（查找步不改根——第 412 批）。
- **`LTrace.root_double`**：`2 ^ c ≤ 初态根规模 ⟹ 2 ^ (c + changes) ≤ 末态根规模`（对 `LTrace` 归纳；合并步「根是 `b`」支：`LSS.link_rootO` 迁根 + `sizeLink_a` 给 `sz' a = sz a + sz b ≥ 2 sz b`——翻倍；另一支：`sizeLink_self_le` 不减；查找支：`runFind_sz`／`runFind_rootO` 搬前提）。
- **`LTrace.changes_le`**：`changes v ≤ Nat.log2 (Fintype.card V)`（初 `SizeInv.pos`、末 `Shortcut.rootO_eq` 换根 + `SizeInv.card_le`、`Nat.le_log2`）。
- **实例**（`Fin 2` 平坦层）：`flatTrace`（合并 `1 ↦ 0`）、`flat_link_changes = 1`（贴边 `2 = |V|`）、`flat_link_changes_root = 0`、`flat_changes_le`。
- **陷阱**：`SizeInv` 挂在冻结森林 `f` 上（`p`-根先经 `Shortcut.rootO_eq` 换 `f`-根再 `card_le`）；`card_le` 顶点参数显式；含 `LSS.link` 的实例须 `noncomputable def`；自定义递归定义在 `simp` 裸调下不展开（须 `simp [LTrace.changes]`）；`links` 模式未用变量命名 `_a`。
- **边界（诚实）**：合并侧计数；查找侧（被有效压缩次数 ≤ `log₂|V|`）与 Tarjan `idx` α 核计（`O(m α)`）未写；无 RAM 计时；义务 4 不变。

## 第四百一十六批（GradCount，218 行，依赖计数 3451→3465）

- **`PSS.eff S x v`**：这次 `compress x` 是否**有效**改写 `v` 的父指针（`v ∈ chainSet` 且 `S.p v ≠ 根`）——有效记 1，否则 0。
- **`PSS.prk_compress_ge`**：单步压缩下秩 `log₂ sz (p v)` **不减**；**`PSS.prk_compress_lt_of_eff`**：**有效**压缩使秩**严格上升**（`compress_p_mem` 把 `p v` 换成根 ＋ 第 408 批 `log2_parent_lt_root`）。
- **`PSS.effCount S l v`**：沿压缩序列 `l` 累加 `eff`；**`PSS.effCount_add_le`**：`c ≤ log₂ sz (p v) ⟹ c + effCount ≤ log₂ (末态 sz (p v))`（对 `l` 归纳，逐步 `eff = 1` 秩严格升、`eff = 0` 不减）。
- **`PSS.prk_le_card`**：`log₂ sz (p v) ≤ log₂ |V|`（`p v = v` 支 `SizeInv.card_le`；非根支 `sz_orbit_le_root`＋`orbit_one`＋`rootO_fix`）；**`PSS.effCount_le`**：`effCount S l v ≤ log₂ |V|`。
- **实例**（`Fin 8` 链 `3→2→1→0`，复用第 414 批 `IdxFailDemo.pB／szB`）：`chainPSS`、`chain_root_three`、**`demo_eff_three = 1`**、**`demo_eff_two = 1`**、`demo_eff_root = 0`（根不在 `chainSet`）、`chain_compress_two`（`compress 3` 后 `p 2 = 0`）、**`chain_eff_two_after = 0`**（已直挂到根，重压无效）、`demo_effCount [3] 2 = 1`、`demo_effCount [3,2] 2 = 1`、`demo_effCount_le`。
- **意义**：第 413／415 批文末点名的第二个剩余项（查找侧有效压缩计数）落地；与第 415 批合并侧 `changes` 共同给出「每顶点至多 `log₂ |V|` 次根变动 / 有效压缩」的两侧 `log₂` 计数。
- **陷阱**：`mem_chainSet` 的界是**严格** `k < dep`（`decide` 卡在非计算的 `dep`，须 `lt_dep_of_nonfix` 取界、`by decide` 证轨道等式）；`SizeInv.card_le` 在非根支要先换根；`PSS.rootO_compress` 须 `import DLMST.RootStable`；`chain_eff_two_after` 的 `rw [PSS.rootO_compress]` 使目标化为关于点 2 的根式（`exact IdxFailDemo.rootB_two`）。
- **边界（诚实）**：这是**查找串**（`compress` 序列）层的计数；与第 415 批 `changes` 并列的**轨迹层**统一计（`LTrace` 上的 `effTotal`，需 `LSS`↔`PSS.compress` 的桥与合并非降引理）未写；Tarjan `idx` 层 α 核计（`O(m α)`）仍未写；无 RAM 计时；义务 4 不变。

## 第四百一十七批（LinkRank，134 行，依赖计数 3465→3473）

- **`prk_linkP_ge`**：裸父函数层——`p b = b` ⟹ `log₂ (sz (p v)) ≤ log₂ (sizeLink sz a b ((linkP p a b) v))`；`v = b` 支：`linkP_b` 后新父 `a`，`sizeLink_a` 给 `sz' a = sz a + sz b ≥ sz b`；`v ≠ b` 支：`linkP_of_ne` 父不动，`sizeLink_self_le` 处处不减。
- **`PSS.prk_link_ge`**：`PSS.link` 上的封装（`sz`/`p` 字段 `rfl` 归约到 `sizeLink`/`linkP`）。
- **实例**（`Fin 4` 两块根 `0`、`2`，链 `1→0`、`3→2`）：`pC`／`szC`（根各 2、叶各 1）、`szC_*` 值引理、`orbit_pC_two`（一步后稳定：`orbit 2 = orbit 1`）、`orbit_pC_step`（任意正步轨道 = 一步后位置）、`pC_acyclic`（用 `orbit_pC_step` + `orbit_one`）、`pC_inv`（三字段 `fin_cases`/`decide`）、`SC`、`SC_p`/`SC_sz`、**`demo_prk_link_strict`**（合并 `2 ↦ 0` 后点 `2` 父秩 `log₂ 2 = 1 → log₂ 4 = 2`）、**`demo_prk_link_three`**（点 `3` 不减，实为相等）。
- **意义**：至此单步三件事齐备——查找压缩秩严格升（416）、合并不降秩（本批）、跨轨迹根变更翻倍（415）；为轨迹层统一计（`LTrace.effTotal`）备好合并非降这一支。
- **陷阱**：`subst` 消去 `b` 后 `sz b` 不再存在（用 `rw [hvb]` 保变量）；`fin_cases` 产生的 `x` 显示成 `(fun i => i) ⟨1,⋯⟩`，字面量 `orbit ... 1` 的 `rw` 匹配失败（改为对变量 `x` 的 `orbit_pC_step` 重写）；`SC.link` 的 `ha`/`hb` 是依赖 `SC.p` 的证明，`rw` 改 `SC.p` 会破坏 motive（`show` 到裸函数形再算）。
- **边界（诚实）**：单步合并秩不减；轨迹层统一计 `LTrace.effTotal`（需 `LSS`↔`PSS.compress` 桥）未写；Tarjan `idx` 层 α 核计（`O(m α)`）仍未写；无 RAM 计时；义务 4 不变。

## 第四百一十八批（EffTrace，118 行，依赖计数 3473→3480）

- **`LSS.find_toPSS_p`／`LSS.find_toPSS_sz`**：单步查找后投影的 `p`/`sz` 等于投影的全链压缩（`simp [LSS.toPSS, LSS.find, PSS.compress]`）。
- **`LTrace.effTotal t v`**：轨迹中 `v` 被有效压缩总次数——查找步 `PSS.effCount L.toPSS l v + rest`，合并步 `rest`（合并只迁根不压缩）。
- **`LTrace.effTotal_add_le`**：`c ≤ log₂ (L.sz (L.p v)) ⟹ c + effTotal ≤ log₂ (L'.sz (L'.p v))`（对 `LTrace` 归纳；finds 支：`PSS.effCount_add_le`＋`runFind_p_sz` 的 `hmid` 桥；links 支：`PSS.prk_link_ge`（417）＋`le_trans`）。
- **`LTrace.effTotal_le`**：`effTotal ≤ log₂ |V|`（初 `prk_le_card`，末界同 `PSS.prk_le_card L'.toPSS`）。
- **实例**（`flatLSS`）：`flat_eff_zero`（`dep_eq_zero_of_fix`＋`mem_chainSet` 的严格界 `k < dep = 0` ⇒ 链集空）、`flatFinds`、`demo_flat_eff = 0`、`demo_flat_eff_le`。
- **意义**：第 413 批点名的「查找侧计数」升到**任意交错轨迹层**——与第 404/405 批的代价账（`LTrace.cost_le ≤ 2m + |V|log₂|V|`）并列，同一 `LTrace` 上现在同时有：代价账、根变更账（415）、有效压缩账（本批）。
- **陷阱**：须 `import DLMST.GradCount`（`PSS.eff`/`effCount`/`prk_le_card` 在那里，`LinkRank` 不带）；`dep_fix` ≠「不动点 `dep = 0`」（那是 `dep_eq_zero_of_fix`）；`eff` 的 `if` 条件须统一用 `toPSS` 字段，否则 `hmem` 不匹配。
- **边界（诚实）**：只有有效压缩；`changes` 与 `effTotal` 的联合式未写；带 `MassInv` 非平凡链的轨迹演示未写；Tarjan `idx` α 核计（`O(m α)`）仍未写；无 RAM 计时；义务 4 不变。

## 第四百一十九批（ChainTrace，294 行，依赖计数 3480→3497）

- **状态**：`Fin 8`，`pD`（`2→1→0`，其余 `→0`）、`szD`（`0↦8`、`1↦2`、其余 `1`），`f = pD`（`Shortcut.of_eq rfl`）。
- **轨道闭式**：`pD_ne_two`（`z ≠ 2 ⟹ pD z = 0`）、`orbit_pD_off`（`w ≠ 2`：`k = 0` 原地、之后恒 0）、`orbit_pD_two`（`0↦2`、`1↦1`、之后 0）；`pD_acyclic`。
- **`MassInv`**：`desc_pD_zero`（`= univ`）、`desc_pD_one`（`= {1,2}`）、`desc_pD_two`（`= {2}`）、`desc_pD_other`（`= {v}`），`pD_mass`；`SizeInv`：`pD_size`（仅在根 `0` 上 `card_le`）。
- **轨迹**：`LD : LSS (Fin 8)`、`tD : LTrace LD (LD.runFind [2])`、`pD_root_two`（`rootO 2 = 0`，`fix_unique_orbit`）、`mem_chain_two`（`k = 0 < dep`）、`eff_cond_two`；**`demo_effTotal_two : tD.effTotal 2 = 1`**、**`demo_find_p_two : (LD.find 2).p 2 = 0`**（`compressChain_of_mem`）、`demo_effTotal_le`、`demo_effTotal_root`（`rootO_not_mem_chainSet`）。
- **意义**：第 418 批的轨迹层账在**含 `MassInv` 的真实链**上有了非空洞见证（有效压缩计 1，且压缩真改父指针）。
- **陷阱**：`orbit p 0 x = x` 是 `rfl`（`simp` 不展开）；`if 0 = 0` 的 `ite` 在 `simp at hk` 下不化简（`rw [if_pos rfl] at hk`）；`SizeInv.doub` 假设是 `≠`——`z = 1` 支必须正面 `decide`；`hk : w = 2`（自由 `w`）时 `by decide` 不适用（`absurd hk hw`）。
- **边界（诚实）**：单条查找轨迹；`changes`/`effTotal` 联合式未写；Tarjan `idx` α 核计（`O(m α)`）仍未写；无 RAM 计时；义务 4 不变。

## 第四百二十批（JointBill，121 行，依赖计数 3497→3508）

- `LTrace.bill`（`changes + effTotal`）、`LTrace.bill_le`（`≤ 2 log₂|V|`）；
- `LTrace.totalBill`、`LTrace.totalBill_le`（`≤ |V| · 2 log₂|V|`）；
- 实例：`Fin 2` 合并轨迹 `demo_flat_bill = 1`／`demo_flat_bill_root = 0`；`Fin 8` 链查找轨迹 `demo_tD_bill_two = 1`／`demo_tD_bill_root = 0`；定额 `demo_tD_bill_le`、`demo_tD_totalBill_le`、`demo_flat_totalBill_le`。
- 边界：`O(|V| log₂|V|)` 联合账，非 `O(m α)`；Tarjan `lev` 层分摊未写；无 RAM 计时；义务 4 不变。

## 第四百二十一批（IdxTrace，366 行，依赖计数 3508→3536）

- `lev_congr`、`idx_mono_of_parent_le'`（两函数版索引单调）；
- `PSS.idx_link_ge`、`PSS.idx_compress_ge_all`、`PSS.idx_runCompress_ge`；
- `LSS.idx_find_ge`、`LSS.idx_runFind_ge`、`LTrace.idx_nondec`、`LTrace.idx_le_lgStar`；
- `idx_grow`（越过下一 ack 层 ⟹ 索引严格上升）、`PSS.idx_compress_grow`；
- `Fin 16` 链 `2→1→0`：`pE`/`szE`/`SE`、`idxE_two_before = 0`、`idxE_two_after = 1`、`demo_idx_grow`、`demo_idx_grow_value`；既有轨迹实例 `demo_ld_idx_nondec`／`demo_flat_idx_nondec`／`demo_ld_idx_le_lgStar`。
- 边界：`O(m α)` 分摊 telescoping 仍未写；无 RAM 计时；义务 4 不变。

## 第四百二十二批（LevelTrace，227 行，依赖计数 3536→3555）

- `lev_mono_of_le`（两函数版层单调）、`PSS.szp_le_card`（父规模 ≤ |V|）；
- `PSS.level_compress_ge`、`PSS.level_link_ge`、`PSS.level_runCompress_ge`、`LSS.level_find_ge`、`LSS.level_runFind_ge`、`LTrace.level_nondec`、`LTrace.level_le_lgStar`；
- `roots_level_card_mul_le`（`tpow k · #{根 : sz ≥ tpow k} ≤ |V|`）、`roots_level_card_le_div`（`≤ |V| / tpow k`）；
- 实例：`demo_ld_level_before = 1`、`demo_ld_level_after = 2`、`demo_level_strict`（1 → 2）、`demo_level_nondec`、`demo_level_le_lgStar`、`demo_roots_level = 1`、`demo_roots_level_le`、`demo_roots_level_div`。
- 边界：`O(m α)` 分摊 telescoping 仍未写；无 RAM 计时；义务 4 不变。

## 第四百二十三批（SameLevel，287 行，依赖计数 3555→3575）

- 同层扫描结构律：`idx_eq_zero_of_same_level`（同层 ⟹ 索引 0）、`lev_parent_lt_of_idx_eq_lev`（顶格 ⟹ 父层严格升）、`idx_zero_or_lev_lt_parent`（判别式）；
- 记账工具：`dep_le_of_fix`（首次不动点不晚于任何不动点，只走 `dep` API）、`countP`／`countP_le_riseCount`（必升位置计数 ≤ `riseCount`）；
- 查找级结论：`posIdxCount`／`posIdxCount_le`（一次查找中正索引链点 ≤ `log* |V|`）、`LSS.posIdxCount_le`（双层态经 `toPSS`）；
- 实例：`Fin 8` 链点 `1`（规模 4、父 0 规模 8，同层 2）`same_level_demo`；点 `2`（层 1、父层 2）`demo_rise`／`demo_or`；`Fin 16` 链 `SE.compress 2`：`dep_compress_two = 1`、`compress_p_two/zero`、`depE_two = 2`、`not_mem_zeroE`、`demo_pos_count = 1`、`demo_pos_count_le`；平坦态 `flat_pos_count = 0`。
- 陷阱：`lev_spec` 前提是 `1 ≤ sz v`；`PSS.` 前缀声明体内裸 `idx` 解析为 `PSS.idx`（改用非前缀 `posIdxCount`）；`LSS.` 前缀体内裸 `posIdxCount_le` 自指（用 `_root_.DLMST.Session.posIdxCount_le`）；`dep` 用经典可判定实例，演示不得直接引用 `Nat.find` 引理；`mem_chainSet` 首参是无环性；`flatPSS` 的 `rw` 用 `flatPSS.ac`。
- 边界：本批上界是 `log* |V|`（层/塔，非更细 `α`）；`O(m α)` 分摊 telescoping 仍未写（约 300–600 行，3–5 批）；无 RAM 计时；义务 4 不变。

## 第四百二十四批（IdxSplit，392 行，依赖计数 3575→3645）

- 正索引 ⟹ 父层严格升：`idx_pos_imp_lev_lt_parent`（423 判别式强化，放开顶格限制）。
- 计数工具：`countP_le_of_imp`（逐点蕴涵单调）、`countP_add_of_excl`（互斥覆盖计数和为长度）、`countP_one_of`／`countP_one_of_not`（长度 1 的两端，**axiom-free**）。
- 二分（一）零/正索引：`zeroIdxCount`／`posIdxCount`、`zeroIdxCount_add_posIdxCount`（`dep = zero + pos`）、`dep_le_zeroIdx_add_lgStar`。
- 二分（二）同层/升层：`sameLevCount`／`riseStepCount`、`sameLev_add_rise`（`dep = sameLev + rise`）、`riseStepCount_le_lgStar`、`dep_le_sameLev_add_lgStar`。
- 两把尺子互夹：`sameLevCount_le_zeroIdxCount`（同层 ⟹ 索引 0）、`posIdxCount_le_riseStepCount`（正索引 ⟹ 升层）；同层段层恒定 `lev_eq_of_sameLev_steps`；双层态 `LSS.zeroIdx_add_posIdx`／`LSS.sameLev_add_rise`。
- 实例：`Fin 8` 链 `1→0`（同层 2）`s8_sameLev=1`／`s8_rise=0`／`s8_zeroIdx=1`／`s8_posIdx=0`、`s8_split`／`s8_zeroSplit`／`s8_dep_bound`；`Fin 16` `SE.compress 2`（升层正索引）`sev_rise`／`sev_riseStep=1`／`sev_sameLev=0`／`sev_split`；`winPSS` 同层段 `win_const`；平坦态 `flat_sameLev=0`／`flat_zeroSplit=0`。
- 陷阱：`rw [h1, if_pos h]` 已闭合后多余的 `rfl` 报 No goals；具象 `lev`/`idx` 禁交 `decide`/`split_ifs`（`tpow 5 = 2^65536`）；`rw` 对投影/包装项按语法匹配——用 `show` 归一或精确形状包装引理；分裂定理须显式 `(N := dep …)`。
- 边界：逐次操作核计的二分量；沿轨迹求和/`T(m,r)` 递推的 telescoping 仍未写（约 300–600 行，3–5 批，需跨查找压掉残量 `sameLevCount`）；上界 `log* |V|` 非更细 `α`；无 RAM 计时；义务 4 不变。

## 第四百二十五批（LevelSplit，352 行，依赖计数 3645→3671）

- 计数工具：`countP_eq_zero`（逐点皆假 ⟹ 0，axiom-free）、`countP_le_of_imp_lt`（带界逐点蕴涵单调）、`countP_eq_sum_range`（`f k < B` ⟹ 计数 = 按 `f` 值分类的计数之和）。
- 任意起点同层窗口：`lev_window_from`（`a ≤ b ≤ dep`、两层都 `ℓ` ⟹ `b - a < tpow ℓ`；`orbit_add` 平移 + `dep_min` 取翻倍）；`countP_window`（区间计数 = `min N (a+L) - a`）、`window_sub_le`（≤ L）。
- 按层残量：`sameLevAt`（第 ℓ 层同层步数）、`sameLevAt_le_tpow`（**< tpow ℓ**，`Nat.find_min` 取最小层点 + 窗口）、`sameLevCount_eq_sum`（按层直方图恒等式）、`sameLevCount_le_sum_tpow`、`dep_le_sum_tpow_add_lgStar`（`dep ≤ Σ tpow + log*`）；`LSS` 两个包装。
- 实例：`Fin 8` `S8` 上 `s8_level_two = 1`、`s8_level_three = 0`、`s8_lt_tpow_two`（1 < 4）、`s8_sum_eq`／`s8_sum_bound`／`s8_dep_bound`；平坦态 `flat_sameLevAt`／`flat_sum_bound`；`Fin 16` 升层态 `sev_level_bound`／`sev_sum_bound`。
- 陷阱：本库求和记号只有 `∑ x ∈ s,`（`∑ x in s,` 解析失败）；`Finset.sum_ite_eq` 无成员假设参数、结论自带 `if a ∈ s`；`orbit` 的 0/1 步先 `simp only [orbit_zero, orbit_one, Nat.zero_add]` 归一。
- 边界：单次查找内的按层分解；跨查找「第 ℓ 层块数 ≤ |V|/tpow ℓ」记账（`O(m α)` 的轨迹求和/`T(m,r)` 递推）仍未写（约 200–400 行，3–4 批）；无 RAM 计时；义务 4 不变。

## 第四百二十六批（LevelCard，249 行，依赖计数 3671→3687）

- 模块：`DLMST/LevelCard.lean`（`import DLMST.LevelSplit`、`import DLMST.RankCount`），`lake env lean` 通过、无 `sorry`；umbrella 与 `Axioms.lean` 均 RC=0。
- 求和工具（自证）：`sum_range_add'`（区间拆分）、`div_pow_shift`（`X/2^(a+j) = X/2^a/2^j`）、`geom_div_aux`（`Σ_{j<m} Y/2^j ≤ 2Y − 2(Y/2^m)`，`Nat.div_add_mod` 处理取整）、`geom_div_le`（`≤ 2Y`）。
- 层-秩窗口：`log2_lt_tpow_of_lev`（`lev = ℓ` ⟹ `log₂ < tpow ℓ`）、`tpow_le_log2_of_lev`（`ℓ ≥ 1`、`lev = ℓ` ⟹ `tpow (ℓ−1) ≤ log₂`）。
- 层类计数：`levelClass`／`levelFiber`（含成员刻画）、**`levelClass_card_mul_le`**（`card · tpow ℓ ≤ 2·|V|`）、`levelClass_card_le`（除法形）、`LSS.levelClass_card_mul_le`。
- 实例：`Fin 4` `demoSz` 上 `demo_level_zero`／`demo_level_two`／`demo_level_two_div`、层值 `demo_two_lev`（`lev demoSz 2 = 2`）与 `demo_zero_lev`（`= 0`）。
- 陷阱：本库无 `Finset.eq_empty_iff_forall_not_mem`（用 `Finset.filter_eq_empty_iff`）、无 `Finset.sum_range_add`（自证）；`set a := tpow ℓ` 后目标里是别名 `a`，`rw [hpow]` 前须 `rw [ha]`。
- 边界：只给层**顶点数**的几何界；块融合计数（每层融合 ≤ 块数、`Σ_ℓ #块 ≤ 4|V|`，接 `T(m,r)`/`iter_logStar` 收口 `O(m α)`）仍未写（约 150–300 行，2–3 批）；`MassInv` 为显式假设；无 RAM 计时；义务 4 不变。

## 第四百二十七批（ChargeInj，190 行，依赖计数 3687→3700）

- 模块：`DLMST/ChargeInj.lean`（`import DLMST.LevelCard`、`import DLMST.RankGrad`），`lake env lean` 通过、无 `sorry`；umbrella 与 `Axioms.lean` 均 RC=0。
- 桥梁：`countP_eq_card_filter`（`countP = #filter`）、`orbit_inj_le_dep`（轨道在 `[0, dep]` 单射，补 400 批端点）。
- 主定理：**`sameLevAt_le_levelClass`**（同层步的父点单射入层类）；`sameLevAt_le_card_bound`（配 426：`≤ 2|V|/tpow ℓ`）、`sameLevAt_le_min`（与 425 取小）、`sameLevCount_le_sum_min`、`dep_le_sum_min_add_lgStar`（`dep ≤ Σ min + log*`）；`LSS.sameLevAt_le_levelClass`。
- 实例：`Fin 8` `S8` 的 `s8_charge`；`Fin 4` `S4`（`demoP ≡ 2`）上 `demo_levelClass`／`demo_min`／`demo_sum_min`／`demo_dep_min`。
- 陷阱：无 `Finset.range_succ`（用 `range_add_one`）；集合强制的 `∈ ↑(image …)` 先 `simp only [Finset.mem_coe, Finset.mem_image]`；`card_insert_of_notMem` 重写已闭真分支。
- 边界：仍单次查找内（同层步 ↪ 层类）；块融合记账（跨查找、接 `T(m,r)`/`iter_logStar` 收口 `O(m α)`）仍未写（约 150–300 行，2–3 批）；`MassInv` 显式；无 RAM 计时；义务 4 不变。

## 第四百二十八批（ChargeSum，245 行，依赖计数 3700→3719）

- 结果：把 424–427 的逐查找按层账推到运行/轨迹层。（1）状态级 `dep_le_minSum_of_levelClass`：`dep ≤ minSum |V| + log* |V|`，层类计数以显式假设 `hcls : (levelClass S.sz ℓ).card ≤ 2|V|/tpow ℓ` 输入——**刻意绕开** `MassInv S.p S.sz`（第 398 批机检压缩不保持它），从而在压缩后的状态上同样成立；（2）串级 `costRun_le_of_levelClass`：`costRun ≤ |l|·minBound |V|`（`minSum N := Σ_{ℓ≤log*N} min (tpow ℓ) (2N/tpow ℓ)`，`minBound N := minSum N + log* N + 1`），对串归纳、状态随 `PSS.compress` 推进、`hcls` 经 `sz` 不变搬运；（3）`LSS.costRun_le`：`hcls` 由冻结森林 `L.sinv`/`L.acf`/`L.mass` 经 426 批 `levelClass_card_le` 一次供给（`f`/`sz` 不随查找变）；（4）`LTrace.cost_le_persplit`：`cost ≤ len·minBound`（查找步用串级、合并步用 `1 ≤ minBound`）；（5）塔算术 `two_mul_le_pow`、`two_mul_tpow_le`、`geom_tpow_le_pred`；（6）闭式 `minSum_le_two_card`（`minSum ≤ 2N`，`N ≥ 1`）⇒ `LSS.costRun_le_two_card`/`LTrace.cost_le_persplit_two_card`：`cost ≤ len·(2|V| + log*|V| + 1)`，与 405 批摊销账并列取小 `LTrace.cost_le_min`。
- 实例：`minSum 2 = 3`、`minSum 4 = 5`、`minBound 2 = 5`（`decide`，塔值 ≤ `tpow 2 = 4` 安全）、`minSum_two_card`；平坦双层态 `flat_run_bound`（`[0,1]` 两连查找）、示例轨迹 `demo_trace_bound`/`demo_trace_min`。
- 陷阱：`two_mul_le_pow` 是 `∀ x, 1 ≤ x → 2x ≤ 2^x` 的可计算归纳定义，应用须先给 `x` 再给证明（`two_mul_le_pow (tpow j) (tpow_pos j)`）；`geom_tpow_le_pred` 的 `m = 0` 分支需要 `simp [tpow]` 才能把 `tpow 0` 还原成 1。
- 边界（诚实）：按层额度是**逐查找**量、跨查找不衰减——闭式 `len·(2|V|+log*|V|+1)` 对 `len ≥ 1` 被 405 批摊销账支配，**本批不是 `O(m α)`**；块融合记账（每层同层步在森林增长下至多引发块规模翻倍、跨查找 `Σ_ℓ #块 ≤ 4|V|`，接 395/407 的 `T(m,r)`/`iter_logStar`）仍未写（约 250–400 行，3–4 批）；`MassInv` 仅在冻结森林层显式使用；无 RAM 计时；义务 4 不变。结论仍为：**可信，未确认**。

## 第四百二十九批（WindowChain，178 行，依赖计数 3719→3730）

- Module: `DLMST/WindowChain.lean` (imports `DLMST.ChargeSum`).
- 结果（静态计数）：
  - `doubling_chain_window`：`1 ≤ a`、`2·f i ≤ f (i+1)`、`a ≤ f i < 2^a`（`i < k`）⇒ `k ≤ a`——窗口内翻倍链长 ≤ 窗口指数。
  - `sameLevNodes`（父非己、`lev sz v = lev sz (p v) = ℓ`）+ `mem_sameLevNodes`；`sameLevNodes_le_levelClass`（⊆ 层类）。
  - `sameLevNodes_mul_le`：`(sameLevNodes S ℓ).card · tpow ℓ ≤ 2|V|`（接 426 `levelClass_card_mul_le`）。
  - `sum_sameLevNodes_mul_le`：`Σ_{ℓ≤log*|V|} #·tpow ℓ ≤ 2|V|(log*|V|+1)`。
  - `LSS` 包装：`LSS.sameLevNodes_mul_le` / `LSS.sum_sameLevNodes_mul_le`（容量由冻结森林供给，`LSS.levelClass_card_mul_le`）。
- 实例（非空洞）：`chain_demo`（`[4,16)` 内 `4,8`）；`s4_sameLevNodes_mul_le`/`s4_sum_le`（`Fin 4` 常函数态 + `demo_mass`）；`flat_sum_le`（`flatLSS`）。
- 陷阱：`levelClass_card_mul_le` 重载（须 `LSS.levelClass_card_mul_le L ℓ`）；`S8` 不满足 `MassInv`（`szB 1 = 4 ≠ 3`），带 `MassInv` 的实例用 `S4`。
- 边界（诚实）：静态数字两项相乘即同层步总数 `≤ 2|V|(log*+1)`；跨查找事件计数（沿 `LTrace` 的顶点×层×新父规模翻倍链记录）仍未写（~150–250 行，2 批）；`MassInv` 显式假设；无 RAM 计时；义务 4 不变；结论仍可信，未确认。
- 审计：+11 条（3730 条 / 4424 行），全库 38 条 axiom-free，无新增。

## 第四百三十批（ChargeTrace，321 行，依赖计数 3730→3747）

**目标**：把 429 批的两个静态因子接上「跨查找同层步的事件计数」——沿 `LTrace` 证明每对（顶点, 层）的充电次数 ≤ `tpow ℓ`，求和得 `chgAll ≤ 2|V|(log*|V|+1)`。

**新结果**：
- **松弛函数**：`winSlack ℓ s = tpow ℓ − Nat.log2 s`；`winSlack_le`（≤ `tpow ℓ`）、`winSlack_mono`（`s ≤ s'` ⇒ 反变）、**`winSlack_decr`**（`s ≠ 0`、`s < tpow (ℓ+1)`、`2s ≤ s'` ⇒ `winSlack ℓ s' + 1 ≤ winSlack ℓ s`；`Nat.log2_lt` + `log2_le_log2` + `Nat.log2_two_mul` + `omega`）。
- **单步父规模不减**：`LSS.sz_p_find_ge`（查找后 `sz(p u)` 不减：链外 `compressChain_of_not_mem`，链点 `k+1 < dep` 用 `sz_orbit_le_root`，omega 需先做 `have hinv : SizeInv L.p L.sz := L.toPSS.inv` 对齐原子）；`LSS.sz_p_link_ge`（合并后不减：`u = b` 用 `linkP_b`/`sizeLink_a`/`p_fix_of_f_root`，`p u = a` 用 `sizeLink_a`，其余 `sizeLink_of_ne`）。
- **充电事件几何**：`chargedIn S x u := ∃ k, k+1 < dep S.p S.ac x ∧ orbit S.p k x = u ∧ lev S.sz u = lev S.sz (S.p u)`；**`charge_rootO`**（`2·sz(p u) ≤ sz(rootO x)`：`dep_min` 给出每级 `p` 非不动 ⇒ `SizeInv.doub` 逐级翻倍，`orbit_succ` 显式实参重写）、**`charge_win`**（`sz(p u) < tpow(lev u + 1)`：`lev_lt` + 同层等式回代）。
- **计数与松弛账**：`chgList`（一串查找上的 `(u, ℓ)` 计数，状态随 `find` 演化）、`LTrace.chg`（轨迹上求和）、`chgAll := Σ_u chg u (lev 末态 u)`；**`find_slack`**（单步：`1_{充电} + 新松弛 ≤ 旧松弛`；充电分支用 `charge_rootO` + `charge_win` + `winSlack_decr`，非充电分支用 `winSlack_mono` + `sz_p_find_ge`）；归纳 `chgList_slack`（串）与 **`LTrace.chg_slack`**（整条轨迹）⇒ **`LTrace.chg_le_tpow : chg u ℓ ≤ tpow ℓ`**（初始松弛 ≤ `tpow ℓ`）。
- **汇总**：`sum_tpow_lev_eq`（`Σ_u tpow (lev sz u) = Σ_{ℓ ≤ log*|V|} #(levelClass ℓ)·tpow ℓ`；`Finset.sum_fiberwise_of_maps_to` 换序，映射性由 `lgStar_ge_iff` + `lev_spec` + `sz_le_card` 给出）、`sum_levelClass_mul_le`（426 批层类容量和 ≤ `2|V|(log*+1)`）、**`LTrace.chgAll_le : chgAll ≤ 2|V|·(log*|V|+1)`**。
- **实例（非空洞）**：`winSlack_zero`、`winSlack_demo`（`winSlack 2 4 + 1 ≤ winSlack 2 2`，`tpow 3 = 16` 可决）、`flat_chgAll_le`（平坦双层态轨迹上的 `chgAll_le`）。

**陷阱**：`if h : P then … else …` 是 `dite`，与 `ite` 不是同一项——`find_slack` 的陈述与 `chgList` 定义必须同形，否则 `rw [if_pos]` 找不到模式、omega 原子分裂；`obtain ⟨a, b⟩ := h` 会**消去** `h`（后续引用 ``hc`` 报 unknown identifier，须先算完再解构）；深层投影链 `hcharge.1.2.2.2` 触发内核 `(kernel) invalid projection ⋯.1`（改用 `obtain` 一次解构 `⟨k, hk1, hku, hsame⟩`）；`L.p/L.acp` 与 `L.toPSS.p/L.toPSS.ac` 在 omega 中是不同原子，须做可定义性标注（`have hk1' : k + 1 < dep L.p L.acp x := hk1`、`have hp : 1 ≤ L.sz (L.p u) := L.toPSS.inv.pos (L.p u)`）；`rw [← orbit_succ]` 模式含元变量（`?p (orbit ?p ?n ?x)`）会失败，须给显式实参 `rw [← orbit_succ S.p (k + 1) x]`；`subst hub` 可能消去 `b` 而非 `u`，改用 `rw [hub]`。

**边界（诚实）**：本批只证「充电事件总数 ≤ `2|V|(log*+1)`」。它与 `sameLevCount`（424/425 的逐查找同层步）和 `cost` 的**最终合成**——即每查找 `sameLevCount ≤ 该查找内充电数 + 1`（末位同层步至多 1，非末位同层索引经轨道单射充到（顶点, 层）对）——是**第 431 批**的事；`MassInv` 为显式建模假设（`LSS.mass`）；无 RAM 计时；义务 4 按约定排除；结论仍为 **可信，未确认**。

**记账**：模块 392→393，行数 74959→75280，审计条目 3730→3747（+17），审计行 4424→4441。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`、38 条 axiom-free。

## 第四百三十一批（FinalCharge，528 行，依赖计数 3747→3774）

**目标**：边界 (ii) 的**最终合成**——把 424/425 的逐查找同层步、430 的跨查找充电总数与运行代价 `cost` 接成单条 `log*` 上界。

**合成公式（逐层）**：同层步 `k` 若 `k+1 < dep`（非末位）且层为 `ℓ`，则它使父规模在 `[tpow ℓ, tpow(ℓ+1))` 内翻倍——这正是 430 的 `chargedIn`；末位同层步至多一步。故第 `ℓ` 层同层步 ≤ 该层充电数 + 1。

**证明要点**：

* **每查找充电计数**：`chargedAt S x ℓ`／`chargedCnt S x`；纤维化 `chargedCnt = Σ_ℓ chargedAt`（`Finset.sum_comm` 交换两重和，逐 `u` 用 `Finset.sum_eq_single` 把「层恰为自身层」的单点指示压成 1；层的范围由 `lev_le_lgStar` + `sz_le_card`）。
* **每层同层步的充电界** `sameLevAt_le_chargedAt_add`：`countP_eq_card_filter` 把计数变过滤基数；`dep = d + 1` 时分出末位 `k = d`（`Finset.card_insert_le` 付 +1），剩余 `k < d` 经 `Set.MapsTo` 单射 `k ↦ orbit k` 进入 `chargedAt` 的过滤集（成员即 `⟨k, hd, rfl, orbit_succ = hlev⟩`）；单射性用 `orbit_inj_le_dep`。
* **每查找合成**：`sameLevCount ≤ chargedCnt + (log*+1)`（逐层求和，`Finset.sum_add_distrib` + `Finset.sum_const`）；配 424 的 `dep ≤ sameLev + log*` 得 **`dep ≤ chargedCnt + (2·log*+1)`**。
* **低于起点层的充电为零** `chg_eq_zero_of_lt`：若 `ℓ < lev(起点 u)`，则 `tpow (ℓ+1) ≤ sz(p u)`（根：`lev_spec` 直接给；非根：再叠 `SizeInv.doub` 的翻倍），用 `Nat.le_log2` 得 `tpow ℓ ≤ log₂ sz(p u)`，即起点松弛 `winSlack ℓ (sz(p u)) = 0`；配 `chg_slack` 直接得 `chg = 0`。辅助 `two_mul_le_two_pow`／`sum_tpow_range_le_two_mul`（塔和由顶项支配）本批自证。
* **末层以上的充电为零** `chg_eq_zero_of_gt`：事件层 = 当时层（定义里的 `if` 条件），而层沿轨迹不减（`LTrace.lev_between`），故高于末层的 `ℓ` 不可能出现；串查找分支 `chgList_eq_zero_of_ne`（查找不改规模，层恒定）。
* **每顶点窗口和** `sum_chg_u_le`：`Σ_ℓ chg u ℓ ≤ Σ_{ℓ ≤ lev 末态} tpow ℓ ≤ 2·tpow(lev 末态)`（`chg_le_tpow` 逐项 + 窗口外的零 + `Finset.sum_le_sum_of_subset_of_nonneg` 放大到完整塔和）。
* **总充电** `chgTot_le : chgTot ≤ 4|V|(log*+1)`：`Σ_u 2·tpow(lev 末态 u) = 2·Σ_ℓ #层类 ℓ·tpow ℓ ≤ 2·2|V|(log*+1)`（430 的 `sum_tpow_lev_eq` + `sum_levelClass_mul_le`）。
* **代价合成**：`LSS.costRun_eq_depSum`（`costFind = dep + 1` 逐项展开，归纳时状态随 `L.find x` 推进）；`sum_chgList_eq`（`chgList` 的双重和 = `chgSumList`，同样归纳）；`depSumList_le_chg`；轨迹层 `depSum_le_chgTot_add`（`chg` 的分解经 `Finset.sum_add_distrib` 两重）、`cost_le_depSum_add`；终得 **`LTrace.cost_le_logStar : cost ≤ 4|V|(log*|V|+1) + len·(2·log*|V|+3)`**，并与 405 批 `2len + |V|log₂|V|` 取小 **`cost_le_min_logStar`**。
* **实例（非空洞）**：`two_mul_demo`、`sum_tpow_demo`；以及**具体轨迹** `LSSRunDemo.demoTrace`（`Fin 2` 平坦态先合并 `1 ↦ 0` 再查找 `0`）上的 `demoTrace_chgTot`／`demoTrace_cost`／`demoTrace_min`——证明链在真实轨迹上落地。

**陷阱**：`Finset.card_filter` 的新形直接给出 `∑ i ∈ s, if p i then 1 else 0`，对 `univ` 而言与 `∑ u : V, …` 可定义同形，`rw` 即闭合（再跟 `simp` 报 no goals）；`rw [if_neg h]` 的目标若是 `refine` 待定形（`0 = Σ` vs `Σ = 0`）会报 `AddCommMonoid ?m` 卡死，改 `Eq.symm (Finset.sum_eq_zero …)` 或全程 `Finset.sum_eq_single`；`Finset.card_le_card_of_injOn` 的 `MapsTo` 成员以 `Set` 强制呈现，`rw [Finset.mem_coe, Finset.mem_filter]` 后是**左嵌套** `∈ univ ∧ (chargedIn ∧ lev = ℓ)`，`⟨by simp, ?_, hℓk⟩` 一次给足；`refine ⟨k, ?_, rfl, ?_⟩` 留下的 goal 含 beta 残余 `(fun k => orbit …) k`，须 `change` 后 `rw [← orbit_succ S.p k x]`（`orbit_succ` 是「先步后轨」向）；`log2_le_log2` 的隐式实参不可猜，改 `Nat.le_log2 hne`；omega 对 `L.p` vs `L.toPSS.p` 仍分裂原子，须可定义性类型标注（`hpu`、`hlev`、`hd` 三处）；`(n+1)*B` 与 `n*B` 乘积项 omega 不展开，改 `calc` 分段 + `ring`；`induction t` 会把 `L'` 抽象成 `L'✝`，引用 `LTrace.lev_between` 的结论时不要自拟含 `L'` 的类型标注。

**边界（诚实）**：这是边界 (ii) 上界路线的**完整收口**——任意交错轨迹的代价 `≤ 4|V|(log*|V|+1) + len·(2log*|V|+3)`，与 `2len + |V|log₂|V|` 取小；常数未优化；`MassInv` 仍为显式建模假设；无 RAM 计时；义务 4 按约定排除；Tarjan 式块融合 `O(m α)` 的收紧未写（非必需）。结论仍 **可信，未确认**。

**记账**：模块 393→394，行数 75280→75808，审计条目 3747→3774（+27），审计行 4441→4468。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`、38 条 axiom-free。

## 第四百三十二批（ScanUF，669 行，依赖计数 3774→3805）

把 §3 驱动的**声明式**森林 `F = preF sc t²` 与第 384–431 批的**可执行** `LSS`/`LTrace` 记账焊成一条链，并把 ④（`MassInv` 作显式假设）在扫描层清掉。

* **初始态由构造落地（④）**：`orbit_id`／`orbitId_acyclic`／`sizeInv_id`（pos/card_le/doub 三字段逐条机检）／`desc_id`（`desc id v = {v}`）／`massInv_id`；`initLSS : LSS V`（`f := id`、`sz := 1`、`p := id`、`Shortcut.of_eq rfl`）及其根读回 `initLSS_rootO`；`conn_empty : Conn G ∅ u v ↔ u = v`（对 `Conn` 归纳，`Finset.notMem_empty` 排除 step）。
* **规格与每边一步**：`ScanSpec G L F := ∀ u v, Conn G F u v ↔ rootO L.f L.acf u = rootO L.f L.acf v`；`scanL1 = runFind [src, dst]`、`scanA`/`scanB` 为其根，读回 `scanL1_rootO`/`scanA_eq`/`scanB_eq`、规格传递 `scanL1_spec`；`scanHa`/`scanHb`（根不动）、`mass_add_le_card`（`desc_disjoint_roots` + `Finset.card_le_univ`）与 `scanHcard`/`scanHcardSwap`（`MassInv` 给合并的大小账）；**`rootO_linkP_eq_iff`**：`linkP` 后根相等 ⟺ 原根相等 ∨ (b,a) ∨ (a,b)（四分支手工等价）；**`spec_of_link`**：`insert e F` 的连通 ⟺ 合并后根相等——正向 `conn_insert_sep_conn` 三分支逐一落到 `hF` 的根相等，反向由 `Conn.mono` 把两条 `F`-路径搬进 `insert e F` 再过 `Conn.step e (mem_insert_self …)`。
* **逐步与逐轮**：`scanStepT : Σ L' , LTrace L L'`（同根：两次查找即止；异根：按大小（必要时交换）合并；`dif_pos`/`dif_neg` 分情形）、`scanStep_spec`、`scanRun` 归纳 `scanRun_spec`、`init_spec`；轨迹拼接 `LTrace.trans`（含 `trans_cost`/`trans_len`，`omega` 逐项）；**预算**`scanStepT_budget`（两次查找各 `LSS.runFind_budget`、至多一次 `LSS.link_budget`，`≤ 4 + 初预算`）与 `scanStepT_len ≤ 3`；`scanTrace` 归纳得 `scanTrace_budget`、**`scanTrace_cost_le : cost ≤ 4·|es| + |V|·log₂|V|`**（`rankUsed_le_card`）、`scanTrace_len_le ≤ 3|es|`、**`scanTrace_cost_le_logStar : cost ≤ 4|V|(log*|V|+1) + 3|es|(2log*|V|+3)`**（复用 431 的 `LTrace.cost_le_logStar`）。
* **驱动实例**：`flat R = (List.range (t^2)).flatMap R.sc`；`scanOfSlot_nodup`（排序表 Nodup）、`flat_nodup`（`List.nodup_flatMap` + `pairwise_iff_getElem` + `List.getElem_range` 改写 + `scanOfSlot_slot` 的槽位函数性）、`flat_toFinset = E₀`（`scanOfSlot_sub`/`scanOfSlot_cover` 双向）、`flat_length = E₀.card`（`List.toFinset_card_of_nodup`）；**`scan_spec`**（`roundData_F` + `preF_eq_K_flat` + 归纳）与 `scanTrace_spec`；`scan_cost_le : cost ≤ 4·E₀.card + |V|log₂|V|`、`scan_cost_le_logStar`。
* **非空洞实例**：`Gpath3`（`Fin 3` 上的路径 `0—1—2`，两边的 `src`/`dst` 逐条 `simp` 化简）、`path3_conn`（两段 `K_conn_of_mem` 串接）、`demo_root`（扫描终态的根相等由 `scan_spec` 读回）、`demo_cost_le`（`4·2 + 3·log₂3`）。

**陷阱**：`{L' // LTrace L L'}` 被拒（`LTrace` 是 `Type` 不是 `Prop`）——改 `Σ L' , LTrace L L'`；`Conn.trans` 的 `F` 由目标类型先行统一，裸 `Conn.trans h1 step` 会把 `h1` 逼成 `insert e F` 上的路径——须先 `Conn.mono (Finset.subset_insert e F)` 抬升；`Finset.sort_nodup` 需显式给 `_ _`；`preF_eq_K_flat` 带 `[Nonempty E]` 段变量（KruskalSpan 的变量块），驱动侧变量块须补同一实例；`Nat.le_of_not_le` 不是通用 `le_of_not_le` 的裸引用。

**边界（诚实）**：本批只是**桥**：驱动侧仍是声明式（`R.roundData.F = preF R.sc t²`），账单是「每份调用的扫描」的计数模型；全算法级对 `Level.chain` 各层求和（②）是下一批；`MassInv` 在 `LSS` 构造链上已是定理，但子调用森林那一段的几何产出（`hconn`/`hlift`/`hspokeW`、`hproj` 一般分支等）不变；常数未优化；结论仍 **可信，未确认**。

**记账**：模块 394→395，行数 75808→76477，审计条目 3774→3805（+31），审计行 4468→4499。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`、38 条 axiom-free。

## 第四百三十三批（DrvRam，412 行，依赖计数 3805→3823）

② 把第 432 批「每份调用的扫描账单」沿 §3.6 递归的各层求和，与第 348 批的工作量线性界对接。

* **单实例/按实例账单**：`scanBill R = (scanTrace G initLSS R.flat).2.cost`、`callBill DL a = scanBill (DL a.1 a.2)`；`scanBill_le`／`scanBill_le_logStar`（直接引 432 的 `DriverLite.scan_cost_le(_logStar)`）、`callBill_le`／`callBill_le_logStar`。
* **空端口集实例账单为零**（`callBill_eq_zero_of_empty`）：`P = ∅` ⇒ `E₀ = ∅`（`hends` 逼 `src e ∈ ∅`，`by_contra` + `Finset.nonempty_iff_ne_empty`）⇒ `flat = []`（`flat_length`）⇒ 轨迹为 `nil`、代价 `rfl` 为 0。
* **账单摊到顶点**：`callBill_le_verts : callBill DL a ≤ 4|E₀| + |V|log₂|V|·|P|`（`P = ∅` 两边为 0；否则 `1 ≤ |P|` 吸收常数）、`callBill_le_verts_logStar`（同法，第二项先 `ring` 成 `3(2L*+3)·|E₀|` 形以匹配层求和）。
* **层与全链求和**：`level_bill_le`（`Σ_{a∈insts} ≤ 4·edges + K·verts`，`Finset.sum_le_sum` + `sum_add_distrib` + 两次 `mul_sum`）、`level_bill_le_logStar`；`family_bill_le`（`≤ (4+K)·Σ_{d<D}(verts+edges)`，逐层 `4e+Kv ≤ (4+K)(v+e)` 由 `ring` 恒等式 + `omega`）、`family_bill_le_logStar`；`family_bill_real_le`／`_logStar`（给定实数层和界 `B` ⇒ `≤ (4+K)·B`，`exact_mod_cast` + `push_cast; ring` + `mul_le_mul_of_nonneg_left`，非负性 `positivity`）。
* **全算法接口**：`whole_algo_bill_log2`／`whole_algo_bill_logStar`——把 348 批 `work_linear_of_driver_lite` 的 §3.6 实数界（`Σ(verts+edges) ≤ 4/3 n + 4/3(m + 10γ²·40000√(mn) + (64γ⁷·202²¹·2 + 2·40000γ² + 40000γ)n)`）作为 `B`，得计数账 `≤ (4 + |V|log₂|V|)·B`（`log*` 形常数 `4|V|(L*+1) + 3(2L*+3)`）。
* **非空洞实例**：`Gloop` 上 `demo_scanBill : scanBill exLite ≤ 4`、`demo_scanBill_logStar ≤ 13`（`lgStar 1 = 0` 由 `decide`）、`demo_level_bill`（`Level.root` 上 `≤ 4`，`edges = 1` 由 `simp [Level.edges, Level.root]`）。

**陷阱**：新 namespace 不继承上文 `variable` 实例——补写时须重列 `[Fintype V]` 等（否则 `Fintype V` 缺失 + `whnf` 超时）；`((a*b) : ℕ) : ℝ` 的括号须整体包住乘积（写成 `(a * (b : ℕ) : ℝ)` 会被解析成 `a * ↑b`）；`EvidenceOn`／`KidBound` 在 `DLMST.DriverLite` 命名空间内，须限定名；`rw [h0, hc]` 的顺序要按目标里出现顺序（`Fintype.card (Fin 1)` 先于 `lgStar 1`）；`Finset.eq_empty_iff_forall_not_mem` 不存在，用 `by_contra` + `Finset.nonempty_iff_ne_empty`。

**边界（诚实，重要）**：记账建在**环境顶点型 `V`** 上的并查集：每份调用的 `rankBudget` 上限含 `|V|·log₂|V|`（`initLSS` 处 `rankUsed = 0`），故全链求和得 `(4 + |V|log₂|V|) × §3.6 工作量` 量级——**不是**论文 §3.6 的线性总数；论文的线性工作量本身即 348 批的实数界。把每份调用的并查集改到子实例顶点子类型（`LSS ↾ P_a`）才能让计数账也线性/`log*`：**该层尚未写，约 500 行**（非替代方案）。常数未优化；`MassInv` 由 432 的 `initLSS` 在扫描层落地；义务 4 按约定排除；结论仍 **可信，未确认**。

**记账**：模块 395→396，行数 76477→76889，审计条目 3805→3823（+18），审计行 4499→4517。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`、38 条 axiom-free。

## 第四百三十四批（BudgetP，460 行，依赖计数 3823→3848）

把 433 的「环境 `|V|` 计费」收紧为「每份调用自己的端口集 `P` 计费」，全算法计数账从 `(4 + |V|log₂|V|) × 工作量` 收到 `(4 + log₂|V|) × 工作量`。

* **关键观察**：预算账 `scanTrace_budget` 形如 `cost + rankBudget(末) ≤ 4|es| + rankBudget(初)`，而 `initLSS` 处 `rankUsed = 0`（`rankUsed_init`），故环境常数 `4 + |V|log₂|V|` 在两端**相消**：`cost ≤ 4|es| + rankUsed(末)`——只需给末态秩势一个按 `P` 的上界。
* **`P`-不变量**：`PInv S L`（`f_closed`：`f` 把 `S` 映入 `S`；`p_closed`：`p` 把 `S` 映入 `S`；`p_nonroot`：`p v ≠ v ⟹ v ∈ S`）；`PInv.univ`（全集自动）、`PInv.init`（两层恒等，`p_nonroot` 由 `rfl` 反驳）；`orbit_mem_of_closed`／`rootO_mem_of_closed`（从 `S` 内出发的轨道整段在 `S`）。
* **保持**：`PInv.find`（压缩只把链上点挂到根，链上点由 `orbit_mem_of_closed` 在 `S`、链外靠旧不变量；`change` 展开 `LSS.find` 后按 `compressChain` 两分支）、`PInv.link`（两层都只在 `v = b` 处改成 `a ∈ S`）、`PInv.runFind`（逐查找归纳）、`PInv.scanStep`（`runFind [src,dst]` 后合并两 `f`-根，二者由 `rootO_mem_of_closed` 在 `S`；`dif_pos`/`dif_neg` 三情形）、`PInv.scanRun`（逐边归纳，只需每边端点在 `S`）。
* **`P`-限制秩上限**：**`rankUsed_le_cardFinset : PInv S L ⟹ rankUsed L.p L.sz ≤ |S|·log₂|S|`**——`v ∉ S` 时 `p v = v`（`p_nonroot` 逆否），由 `Shortcut`（`orbit f j w = p w`）与冻结森林无环得 `f w = w`，故 `desc f (p v) ⊆ S`（后代不可能从 `S` 外进 `S`），`sz ≤ |S|`（`MassInv`）；非根项都在 `S` 上求和（`Finset.sum_subset` 补零）得 `|S|·log₂|S|`。
* **整串与驱动账单**：`scanTrace_cost_le_S : cost ≤ 4|es| + |S|log₂|S|`（预算账 + `rankUsed_le_cardFinset` + 环境截断 `rankUsed_le_card` 供 `omega` 消 `C − R`）；`DriverLite.flat_ends`（`flat ⊆ E₀` ⇒ 端点在 `P`）、**`DriverLite.scan_cost_le_P : cost ≤ 4|E₀| + |P|log₂|P|`**。
* **逐实例/逐层/逐族求和**：`callBill_le_P`、`level_bill_le_P`（`Σ ≤ 4·edges + log₂|V|·verts`，逐项 `|a.1|log₂|a.1| ≤ log₂|V|·|a.1|` 先 `Nat.mul_comm` 再 `mul_le_mul_right`）、`family_bill_le_P`（`≤ (4+log₂|V|)·Σ(verts+edges)`，逐层 `ring` + `omega`）、`family_bill_real_le_P`（实数版，`exact_mod_cast` + `push_cast; ring` + `mul_le_mul_of_nonneg_left`）、**`whole_algo_bill_linear : ≤ (4 + log₂|V|) × §3.6 工作量线性界`**（复用 348 批 `work_linear_of_driver_lite` 作 `B`）。
* **非空洞实例**：`BudgetPDemo.demo_pinv_init`（`{0,1} ⊆ Fin 3` 上的初始态）、`demo_pinv_step`（`Gpath3` 扫一条边后 `univ` 仍满足不变量）、`demo_rankUsed_le`（初始秩势 0 ≤ `2·log₂2`）、`demo_scan_P`（真实扫描 `≤ 4·1 + 3·log₂3`）、`demo_scanBill_P_val`（`Gloop` 自环实例 `≤ 4`）。

**陷阱**：`show … at h` 不是合法改写（`show` 只作用于目标）——改 `change … at h`，且 `LSS.find`/`LSS.link` 的投影需 `change` 才展开到 `compressChain`/`linkP`；`PInv.scanStep`/`scanRun` 的 `hS` 必须放在第一个显式参数位（点号记法要求接收者在首位），否则 `hS.scanStep G` 把 `G` 喂到 `hS` 槽；`List.not_mem_nil` 无显式参数；`List.mem_cons_of_mem` 的首参是表头元素；本文件第二个 `namespace DriverLite` 变量块须补 `[LinearOrder E] [Nonempty E]`（`scanOfSlot` 排序需要）；`Nat.log2_le_log2` 在 `DLMST` 根命名空间（Ackermann）。

**边界（诚实，重要）**：本批消掉的是**环境顶点因子 `|V|`**（每份调用按自己的 `P` 计费），剩余 `log₂|V|` 是秩毕业账（400/401）的固有粒度——**不是**论文 §3.6 的线性总数，也不是 `O(m α)`。把 `log₂` 换成 `log*` 需把第 421–431 批的层窗口充电整套**限制到 `S`**（充电事件只发生在 `S` 内链点，层类计数在 `S` 内重做 `class_card_le` 一族）——**未写，约 600–800 行**，纯收紧项（与 ③ Tarjan 同级）；本批的 `P` 是每份调用自带的端口集（驱动实例字段），不是把并查集状态建在子类型 `↾ P_a` 上（后者同一结论但需重造顶点类型）。常数未优化；义务 4 按约定排除；结论仍 **可信，未确认**。

**记账**：模块 396→397，行数 76889→77349，审计条目 3823→3848（+25），审计行 4517→4542。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`、38 条 axiom-free。

### 口径更正（第四百三十四批附注，2026-11-29）

核对 final.pdf 全文后更正一处归属：**论文没有并查集**。论文的算法（Algorithm 1）与全部证明只数「边权比较 + 成功可采纳性测试」；`union–find` 只在历史回顾里出现（Tarjan 的 α、Ω(mα) 下界）；线性时间由 Pettie–Ramachandran [PR02] 的比较树→运行时间归约给出（外部引用，未机检）。第 362–434 批的 `LSS`/扫描/预算账（含 `T(m,r)` 递推、`log₂`/`log*` 记账、`BudgetP`）是**自建的可选实现层**——给「F≤p(e) 连通」这个判定配一个具体数据结构与单位计费——不属于论文方法；其 log 因子是该实现选择的产物，不是论文线性证明的一环，也不需要「收紧到 log*」来支持论文结论。论文口径下已机检的部分是 §3.6 的比较计数线性（第 348 批 `work_linear_of_driver_lite`）。此前 README/边界中「论文把并查集代价 T(m,r) 迭代成 log*」「与论文线性总数的差距」等表述已一并更正。

**补记（第四百六十九–七十二批，2026-11-29）**：即便论文不需要，本层仍把 `BudgetP` 的 `log₂` 账**整套收紧到 `log*`**（纯收紧、非论文所需）：第 469 批 `SectCount`（`rootsIn_sum_eq`、`rankClassIn_card_le`、`levelClassIn_card_mul_le`、`S` 内层 ≤ `log*|S|`）；第 470 批 `SectCharge`（`dep ≤ chargedCntIn + 2log*|S| + 1`）；第 471 批 `SectTrace`（`LTrace.good`、`chgTotInS ≤ 4|S|(log*|S|+1)`、`cost ≤ 4|S|(log*+1) + len(2log*+3)`）；第 472 批 `SectScanTrace`（`scanTrace_good`、`scanTrace_cost_le_logStar_S`、`DriverLite.scan_cost_le_P_logStar` 与第 434 批 `scan_cost_le_P` 并列取小）。原「未写，约 600–800 行」一项**闭合**（实际 1249 行）。

### 逐层口径扫描（第四百三十五批，2026-11-29）

起点是「并查集是你自己想出的方法吧」的延伸指令「逐层扫一遍其他自建装置」。方法：逐文件读模块头/定理注释，与 `final.pdf` 全文及分节版 `paper/*.pdf` 对照；**只改注释，不动任何证明**；每条更正落到具体文本。

**表 A：论文原样（机检内容与论文方法一致，未被自建装置污染）**

| 层 | 机检载体 | 对应论文 |
|---|---|---|
| §2 基础 | MsfKernel/Path/Tree/Exchange/LightSpan/CutCycle/Filtering/Greedy/Borůvka/Contract | Fact 2.2–2.5、交换论证、"滤掉被支持边" |
| §3.1–3.3 | Batch/Portals/Sel*/Schedule/DriverPrefFidelity | 批次、门户（Lemma 3.2）、选择（Lemma 3.3 = [BFP+72] 确定性中位分割）、Def 3.4（≤ 2t 坏轮） |
| §3.4–3.5 | History/Geometric/Queries/Est/Prob* | Def 3.8、Lemma 3.10/3.11、Claim 3.12（`k = 2t(log|A|+1)`） |
| §3.6 | Level*/CallTree/Section36/Procedure + 348 `work_linear_of_driver_lite` | §3.6 显示与比较计数线性 |
| §4 | Tower*/LooseCall 310–313/LooseContract/LooseDisplay | 递归塔、`2W` 记账（分节版，见表 D） |
| 主定理接口 | StopWitness 等 | 第 243 批已删空真族；可满足接口保留 |

**表 B：自建装置（机检但*不是*论文方法；可选实现层）**

| 装置 | 批次/载体 | 论文实况 |
|---|---|---|
| 并查集 + 秩 + 路径压缩 + Tarjan α + `log₂`/`log*` 记账 | 362–434（LSS/ScanUF/DrvRam/BudgetP/RankCount…） | 无并查集（全文只在历史处提 union–find） |
| 两参数递推 `T(m,r) ≤ T(m,log₂r)+O(m)` | 395–434 约 20 处注释 | 单参数 `T(m) = T(m/2) + O(m)`（§1，经 [Kom85] 与 exact MSF 子调用） |
| 排序代价账（插入/归并/扫描排序） | 354–361 | 不排序；"Beating sorting" 只在历史 |
| 单位代价 RAM 模型 | 317/318/376/433/434 | 只数边权比较 + 成功测试；时间经 [PR02]（外部、未机检、义务 4 排除） |
| 线性扫描取最小（`minAcc`/`minFset`） | 353 | 「辐条 = 代表最小值」是论文事实；「怎么取」是本层实现选择 |

**表 C：接口假设（比论文强或额外；均已显式标注）**

| 假设 | 位置 | 与论文的关系 |
|---|---|---|
| `hne`（逐顶点选择非空） | 348 `work_linear_of_driver_lite`、434 `whole_algo_bill_linear`、DriverLiteDerived | **强于论文**：论文允许 `σ = ⊥` 并证明该情形 §3.5 估计仍成立；`⊥` 分支已编码（346/352）但主线仍消费 `hne`——**未接主线的缺口**（不是错误） |
| `MassInv`（规模 = 后代基数） | 396 起；扫描层由 `initLSS` 构造落地 | 显式建模假设 |
| `hshr`（`4·|kidV| ≤ |P|`） | ContractSize 等 | 论文的 `4^{-(d-1)}` 衰减，忠实 |
| `hproj` | 投影接口（B8） | 论文投影义务的接口；一般分支已机检 |
| `DriverCall.hsupply` | DriverCall | 供给是建模假设（343）；344 起由无 supply 的 DriverLite 取代 |

**表 D：版本与记号**

| 项 | 本层 | 论文 |
|---|---|---|
| `t` | `t_d = γ(d+1)³`、链下标 `t_c = γ(d−c+1)³` | 只写 `t = γ·d³`（"For a call at recursion level d"）；`+1`/`d−c+1` 是本层 0 基深度/链下标换算 |
| `2W`/§1.6 | LooseCall 310/312 引用 | 只在**分节版** `paper/mst-O-m--certificate-procedure.pdf`；`final.pdf` 无 §1.6、无 `2W`（两份文本记账表述不同） |
| `MSF(G[F ∪ D])` | 有序续扫 `preF` 兑现同一契约 | Algorithm 1 行 19/21 调用完整递归 MSF（Algorithm 2） |

**改动清单**：25 个 Lean 文件头/注释（TarjanIter、TarjanIdx、ChainCompress、LSSRun、PhaseLSS、RankGrad、RankLink、CostModel、ConnDecide、SortCost、ScanSortCost、MergeSortCost、ScanMergeCost、SpokeMinCost、KruskalMSF、KruskalRound、SelPivot、FinalCharge、LooseCall、LooseContract、LooseDisplay、DriverLiteDerived、Assembly、CostLinear、LevelSize），README 3 处（第 5 行状态、318 批、394 批），本文件 2 处旧批注（317/318 批、393 批）。**无一行证明改动。**

**复核**：25 个改动模块逐个 `lake env lean` RC=0；umbrella RC=0；`Axioms.lean` RC=0（3848 条审计条目、0 `sorryAx`、0 `ofReduceBool`、38 条 axiom-free，其余只依赖 `propext/Classical.choice/Quot.sound`）。模块 397、行数 77373（注释 +24）、审计 4542 行不变。

**边界**：本批是文本归属更正——不新增定理、不关闭任何数学缺口；表 C 的 `hne` 主线切换、表 B 的 `log₂→log*` 收紧（约 600–800 行）、B6/B8 等缺口不变；结论仍 **可信，未确认**。

## 第四百三十六批（Theorem41，313 行，依赖计数 3848→3854）

**动机**：论文 §4 的线性时间证明 = 递归（每个子调用输入减半）＋ display（`Σ|Eᵢ| ≤ (1/8)m + C√(mn)`）＋ Borůvka 后的顶点减半。语料中「display + 减半 ⟹ 每个实例 `T ≤ 2c|E₀|`」与「`Σ|Eᵢ| ≤ m/2` ⟹ `O(m)`」两层已有（`CostLinear` / `BranchRec` / `Recurrence` / `LinearTime`），但接 RoundData 计数的那一段仍走 `Assembly.display_of_roundData_sampling`：该定理带 `hnpos : ∀ P', 1 ≤ P'.card`（**不可满足**，取 `P' = ∅`），且把 `n − 1` 读作实数减法（在 `(∅,∅)` 实例上为假），因此空洞；同时 `Strategy.ofRoundDataT` 在 `E₀ = ∅` 仍有 `t²k` 个孩子，`Leaf` 不成立，论文基例无机器见证。本批把两端补齐。

**新定理（全部 RC=0，六条只依赖三条标准公理）**：
| 定理 | 内容 |
| --- | --- |
| `Strategy.ofRoundDataTLeaf` (+`_wf`/`_leaf`) | 论文基例的可执行策略：`E₀ = ∅` 返回 `leafCall`，其余与 `ofRoundDataT` 一致 |
| `display_of_roundDataLeaf_nat` | 从 RoundData 的 §3.5 估计与 p. 24 输入计数（自然数减法）、每根级别戳 `t = γ(d+1)³` 得 `Σ|Eᵢ| ≤ εm + displayC γ·√(mn)`；**无任何非空前提** |
| `theorem_4_1_of_display` | `ε = 1/8`、`C_ε = displayC γ`、`j` 由相位计数给出、逐节点 display ⟹ 每实例 `T ≤ 2c|E₀|`；Strict 由 `children_shrink`+`strict_of_shrink` 导出、空节点由 `Leaf` 归零 |
| `theorem_4_1` | 消相位计数：`∃ c', 0 ≤ c' ∧ ∀ 实例, T ≤ c'·m`（论文 "total comparisons `O(m)`" 的诚实形式） |
| `theorem_4_1_of_counts` | display 换回来源：每链实例 §3.5/p. 24 计数 + 相位计数 ⟹ 同上（`cost_linear_of_counts` 定常数） |

**复核（旧链的空洞化，证明不动、注释更正）**：`Assembly.display_of_roundData_sampling`、`Assembly.sum_kidE_le_paper_bound`、`LevelSize.display_of_roundData_nodes`、`DriverCall.display_of_driver` 的 `hnpos` 不可满足 ⟹ 空洞真；`hrnd` 的实数 `n−1` 在退化实例上为假。四处 docstring 已标注 vacuous，并写明非空洞替代为 `Theorem41.display_of_roundDataLeaf_nat`。另确认：`ofRoundDataT` 在 `k > 0` 时不可能 `Leaf`（元数恒 `t²k`），故叶子化不可省。

**边界（诚实）**：`T` 由调用方给出（论文无 RAM 模型，B4）；[PR02] 归约（义务 4）未机检；单实例 `tOf` 不可能在所有节点同时满足级别戳（`htd_all_roots_impossible`），display 只能是「每节点数据 + 每根从计数产出」，即 B2 口径；`hrec` 为分支递推输入。本批机检的是 §4 的算术与组装，不是完整可执行 `T`。结论：**可信，未确认**。

**记账**：模块 397→398，行数 77373→77695（+322；Theorem41 313 行，另 3 个旧模块注释 +9 行），审计条目 3848→3854（+6），审计行 4542→4548。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`、38 条 axiom-free。

## 第四百三十七批（ExecCost，244 行，依赖计数 3854→3863）

**动机**：第 436 批把 §4 的算术组合机检完毕，但计数测度 `T` 仍是 `theorem_4_1` 的参数、分支递推 `hrec` 仍是输入。本批把 `T` 变成**定义**（结构递归、可执行），证明其定义方程满足分支递推，并把 Theorem 4.1 端到端套上——「完整可执行」。

**新定理（全部 RC=0，九条只依赖三条标准公理）**：
| 定理 | 内容 |
| --- | --- |
| `costFN`（+`costFN_zero`/`costFN_succ`，均 `rfl`） | 燃料有界代价：`0` 层为 `0`，`D+1` 层为 `k·|E₀| + Σᵢ costFN D (kidᵢ)`；`Nat.rec` 带函数动机故方程按 `rfl` |
| `sum_univ_leaf` | `Leaf ⟹ 元数 0`，故 `∑ i : Fin (S P ∅).1, f i = 0`（经 `IsEmpty (Fin _)` + `Finset.univ = ∅`，绕开元数的依赖改写） |
| `costFN_empty`、`costFN_stab`、`costFN_eq_of_card_le` | 空实例恒 0；燃料饱和 `E₀.card ≤ D ⟹ value D = value (D+1)`（`Strict` 严格缩小 + `Leaf` 空和）；由此燃料无关 |
| `treeCost`（`= costFN S k E₀.card`） | 深度精确的计数代价函数 |
| `treeCost_eq` | 非空实例的定义方程 `treeCost = k·|E₀| + Σᵢ treeCost(kidᵢ)` |
| `treeCost_empty`、`treeCost_ge`、`treeCost_zero` | `∅` 上为 0；`k·|E₀| ≤ treeCost`（非退化）；`k = 0` 时恒 0（无隐藏递归残余） |
| `treeCost_rec` | `T ≤ ΣT(kidᵢ) + c·|E₀|`（`c = k`）**被证明**，不再是输入 |
| `theorem_4_1_cost` | `T := treeCost` 的 Theorem 4.1：`∃ c', 0 ≤ c' ∧ ∀ 实例, treeCost ≤ c'·m`；关于 `T` 无任何假设，只剩 §4 两条 display 前提 |
| `treeCost_ofSlotLeaf_ge` | 在已机检的 `Strategy.ofSlotLeaf` 上实例化：每个非空实例记入一层 |

**复核**：`theorem_4_1`/`theorem_4_1_of_display`/`theorem_4_1_of_counts` 的签名与第 436 批一致（证明不动），`treeCost_rec` 是其 `hrec` 的具体见证；`treeCost_zero` 兼作定义忠实性检查。接口衔接：`hdisp` 一端由 `display_of_roundDataLeaf_nat` 每根产出，本批不再要求任何 `hrec`。

**边界（诚实）**：`k·|E₀|` 是本层建模代价（每调用每边常数，吸收 §3.6 常数；任意 `k` 合法，最终常数 `2k`），不是论文实际比较次数——论文无 RAM 模型（B4）；把 §3.6/§3.5 计数接进 `T` 属于 `hdisp` 一侧，未做；[PR02] 比较树→墙钟仍外部（义务 4）。`hnphase`（Borůvka 后顶点减半）仍是输入（`displayC γ` 对 γ ≥ 128 极大，小图无法具体满足）。故演示取「定义方程 + 下界」，不给封闭值。结论：**可信，未确认**。

**记账**：模块 398→399，行数 77695→77939（+244），审计条目 3854→3863（+9），审计行 4548→4557。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`、38 条 axiom-free。

## 第四百三十八–四百四十批（KidsShrink 183 行 + LinearMain 140 行，§4 线性时间闭合，依赖计数 3863→3875）

**动机**：第 437 批后 §4 仅剩两条输入：每点 display 与每点顶点减半。复核论文 Theorem 4.1 证明原文（`final.pdf` 26–28 页）时发现语料 §4 组合的一处**读数错误**：论文的 display 是 `|F|+|U(F)|+Σ|Eᵢ| ≤ (1/8)m + C√(m·n′)`，其中 `n′` 是 **Borůvka 收缩后**的顶点数（Lemma 3.1 作用于子图 `G′`），减半是 `n′ ≤ n/2^k`（`n` 为本次调用自身顶点数），再由 `n ≤ 2m` 收尾；语料此前（`CostLinear.children_shrink`）把 display 的顶点数读成调用自身的 `|P|`，于是要求在**每个点**都有 `|P| ≤ 2m/2^{2j}`——严格强于论文，且在自身顶点数接近 `2m` 的路径型实例上不可满足。本批按论文读数重建 §4 组合并给出标题定理。

**新定理（全部 RC=0，十二条只依赖三条标准公理）**：

| 定理 | 内容 |
| --- | --- |
| `kidsVerts`（`= ⋃ᵢ kidVᵢ`）、`mem_kidsVerts` | 调用的收缩顶点集 `n′`（证书轮调用的门户并集） |
| `kidsVerts_subset_P`／`kidsVerts_card_le_P` | `n′ ≤ n`（`CallOut.hkidV` + `Wf`） |
| `kidsVerts_card_le_sum`／`kidsVerts_quarter` | **`4·n′ ≤ n` 直接来自结构字段** `hshrink : 4·Σ|kidVᵢ| ≤ |P|`——减半侧在 `k = 2` 处是调用结构的字段，不是假设 |
| `display_imp_display_P` | 成立的蕴含方向：`n′` 处 display ⟹ 任意超集（含 `P`）处 display（`√` 单调）；反向不成立，这正是语料旧 display 不能喂 `children_shrink_kids` 的原因 |
| `children_shrink_kids` | 论文原样：`n′` 处 display + `n′ ≤ n/2^{2j}` + `n ≤ 2m` ⟹ `Σ|Eᵢ| ≤ m/2`（`Bookkeeping.closure`） |
| `cost_linear_of_counts_kids` | §4 整链（`cost_linear` + 每点 shrink）在论文前提上 |
| `treeCost_le_two_mul_kids` | 可执行代价**逐实例** `treeCost ≤ 2k·|E₀|` |
| `kidsVerts_halve_of_phases` | Borůvka 供给减半：逐实例相位森林族 + `compCount(0) ≤ |P|` + 桥 `n′ ≤ compCount(F 2j)`，经机检的 `compCount_pow_halves`（`2^K·compCount ≤ compCount₀`）得 `n′ ≤ n/2^{2j}` |
| `linear_time`／`linear_time_of_phases` | **Theorem 4.1 的论文形状**：`∃ c', 0 ≤ c' ∧ ∀ P E₀, treeCost ≤ c'·|E₀|`（`c' = 2k`）；后者把减半由相位数据结构性消去 |

**复核**：论文读数更正后，§4 不再需要「每点自身顶点减半」；`hshrink` 还免费给出 `k = 2` 的减半，更大 `k`（仅为吸收 `displayC γ` 常数）由 Borůvka 相位数供给——与论文 `k` 的用法一致（`ε = 1/8`、`C_{1/8}·2^{(1−k)/2} ≤ 3/8` 等价于 `displayC γ·2/2^j ≤ 3/8`，即 `Bookkeeping.exists_phase`）。`CostLinear` 旧链（自身 `P` 读数）保留原样：它是**另一组**（更强、仅覆盖预减半实例的）前提，不删除、不冒充论文。`compCount_halves` 等 Borůvka 计数此前已机检，本批只是接上。

**边界（诚实）**：① `hdisp`（`n′` 处 display）即论文 Lemma 3.1 作用于收缩子图——语料 §3.5/§3.6 计数层（`LevelWork`/`Assembly`）证明的是**以实例自身 `P` 为顶点数**的同一算术；把 `kidsVerts` 当实例参数重跑 §3.5/§3.6 未写（约 400–600 行重参数化，纯搬运），本批按论文把 Lemma 3.1 的结论作为输入消费。② 语料 `Strategy` 单一顶点类型、无收缩（`kidV ⊆ P`），故「收缩图 = 相位森林商图」的识别显式为桥假设 `hbridge`；计数半（`k` 相除 `2^k`）已机检。③ `k` 的常数条件对 `γ ≥ 128` 需要极大 `j`（`displayC γ` 天文数字），机上只有 `exists_phase` 的存在性，无具体数值演示。④ `[PR02]` 比较树→墙钟仍外部（义务 4）；结论：**可信，未确认**。

**记账**：模块 399→401，行数 77939→78262（+323），审计条目 3863→3875（+12），审计行 4557→4569。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`、38 条 axiom-free。

## 第四百四十一批（KidsDisplay，457 行，依赖计数 3875→3888）

**动机**：第 438–440 批把 §4 按论文读数重建后，边界 ① 是「`hdisp` 是 `n′` 处 display，而语料计数层只证了以自身 `P` 为顶点数的同一算术，`kidsVerts` 重参数化约 400–600 行未写」。本批把这段纯搬运写出来：§3.6 计数层的每个 `√(m·n)` 都不再固定 `n = a.1.card`，而是把 `n′` 作为实例参数供给。

**新定理（全部 RC=0，十三条只依赖三条标准公理）**：

| 定理 | 内容 |
| --- | --- |
| `CallOut.callVerts`（+`mem_callVerts`） | 任意外调用的收缩顶点集 `⋃ᵢ kidV i`（论文的 `n′`） |
| `Strategy.kidsVerts_eq_callVerts` | 上批 `kidsVerts` 的调用形（`rfl`） |
| `Strategy.levelKids`（+`levelKids_zero`） | 层上收缩顶点数之和（§3.6 的 `nL` 在 §4 读数下）；根处 `= |kidsVerts|` |
| `Level.errors_le_verts`／`inputs_le_verts` | §3.6 逐层 Cauchy–Schwarz 对**任意逐实例顶点序列** `nF`（原 `_coef` 版本是 `nF = a.1.card` 特例） |
| `display_of_counts_kids` | 抽象 §3.6 合成（`errors_levels_poly_coef` + `lemma12_bound_extra`）于原始层数据、`n := n′`、`m := |E₀|`、`|F| ≤ n′` |
| `Strategy.display_of_strategy_of_calls_kids` | 策略级 display 于 `√(|E₀|·n′)`：消费 `kidsVerts` 处逐实例误差/输入界、减半序列 `levelKids d·4^d ≤ n′`、`n′ ≤ 2|E₀|`、`|F| ≤ n′` |
| `Strategy.display_of_strategy_kids_of_counts` | 同上，从论文 p. 24 计数（自然数减法，`n := n′`）出发 |
| `card_U_le_number_bound_of_tableOn_n` | §3.5 `U` 计数在**任意** `n`（`hlost` 于 `√(|E₀|·n)`）——`n′` 处 `herrU` 前提的落地口 |
| `DriverCall.EvidenceOn.card_U_le_number_bound_at`／`_kids`、`DriverLite.EvidenceOn.…`（同名两条） | 驱动包装 |

**复核**：`n′ ≤ 2|E₀|` 由 `Wf`/`CallOut`（`kidsVerts_card_le_P` + `|P| ≤ 2m`）得来、非假设；减半序列按链陈述（Borůvka 相位供给，第 438 批的去重障碍使其不单从 `hshrink` 导出）；`|F| ≤ n′` 对应论文「`F` 是收缩实例的生成森林」，语料 `CallOut` 只记 `|F| ≤ |P|`，故仍为显式接口前提。

**边界（诚实）**：`hdisp` 从此只含论文自己的前提：`kidsVerts` 处逐实例 `herrU`/`hrnd`（443/444 批在 `⊥` 编码上产出）、`|P| ≤ 2m`、减半序列、`|F| ≤ n′`。义务 4 不变。结论：**可信，未确认**。

**记账**：模块 401→402，行数 78262→78719（+457），审计条目 3875→3888（+13），审计行 4569→4582。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`、38 条 axiom-free。

## 第四百四十二批（OptGeom，441 行，依赖计数 3888→3891）

**动机**：第 346 批把动作层 `Option` 化（`prefFindOpt`／`actOfOpt`）、第 352 批建了 `HistoryOpt`，但边界写的是「几何产出（`S_e`、解码、`truth ∈ A`）仍走全 `E` 值 `History`」。本批把 §3.5 几何整体 `Option` 化。

**新定理（全部 RC=0，三条只依赖三条标准公理）**：

| 定理 | 内容 |
| --- | --- |
| `wOpt`／`pEOpt` | 辐条权重与阈值；缺处取 `0`（只在两端都有辐条时参与解码） |
| `spokePairOpt`／`bothSpokesOpt`／`distinctPortalsOpt`／`sSetOpt` | 候选集几何；`kick` 只在**两端都缺**辐条时注入——含义是「决策恒为 `find`，与取哪个候选无关」（`geoPrefOpt` 的 else 分支），故注入不改变任何解码值，只保证 argmax 族非空（`sSetOpt_nonempty`）；与哑元编码的关键区别：**注入边不进任何阈值/几何判断** |
| `prefFindOpt_iff_conn_of_bothSpokes`／`prefFindOpt_of_not_case`／`prefFindOpt_iff_trail_weight` | §3.5 三件套的 `Option` 版（与全 `E` 值版本逐字对应） |
| `actOfOpt_eq_geoPrefOpt` | **解码定理的 `Option` 版**（同 `hP1`/`hP2`、同五种情形） |
| `spkEOpt`／`fibreKeyOpt`／`roundSOpt`／`roundCandOpt`／`truth_mem_roundCandOpt`／`roundCandOpt_card_le` | 纤维打包：真偏好 ∈ `A` 与 `A` 的基数界 |

**设计选择（诚实）**：基集取全体 `E`（不是 `image σ ∪ F`）。解码定理对任意候选成立、`truth ∈ A` 只需存在最大值；代价只是 `argmaxFamily` 的 `|A|` 界变大，而下游 `hlost` 本就是前提，故不损失。

**边界（诚实）**：`pEOpt` 缺辐条时取 `0` 未与论文对齐（论文该情形不做阈值判断），由 `actOfOpt_eq_geoPrefOpt` 的情形分析证明**不可观测**；`hFsp` 仍为显式假设；计数层与 §3.6 重跑在 443/444 批。结论：**可信，未确认**。

**记账**：模块 402→403，行数 78719→79160（+441），审计条目 3888→3891（+3），审计行 4582→4587。

## 第四百四十三批（OptCount，569 行，依赖计数 3891→3896）

**动机**：第 344 批把 `hFsp` 从总供给解耦，但主线的辐条仍是 `spokeOf`——空选择退回 `Classical.arbitrary E`，于是「辐条不进森林」要靠 `hne`/`hadm` **外加**；这正是论文没有的东西（论文允许 `σ = ⊥`）。

**新定理（全部 RC=0，五条只依赖三条标准公理）**：

| 定理 | 内容 |
| --- | --- |
| `HistoryOpt.badFor`／`lostOn`／`errOf` | 只看 `pref` 的两个计数原语（与第 13 批 `History` 版同形） |
| `HistoryOpt.lemma311_onOpt` | **Lemma 3.11 的搬运**：经 `H.encode d` 注入全 `E` 值史 + `card_image_le` + `Real.log_le_log`；空情形空洞 |
| `spokeOfOpt`（+`_none_iff`／`_mem`／`_incident`） | 选择非空取 `some (min')`、空则 `none`——**无** `Classical.arbitrary` 退路、**不需要** `[Nonempty E]` |
| `spokeOfOpt_notMem` | `some g` ⇒ `g ∉ F`，由 `selAt` 成员 + `IsRep.2.1`（可采纳性）直接得，**无需** `hadm`/`hne` |
| `spokeTableOpt`、`historyOptOfData`／`historyOptOfRoundData`／`historyOptOfTable` | 表前端与史构造（一致性、森林性） |
| `historyOptOfTable_hFsp` | **无条件 `hFsp`**：`none` 不是辐条、`some` 必在 `selAt`、森林 ⊂ `D.F`——论文「`⊥ ∉ F`」的字面转写 |
| `geomFamilyOnOpt`、`truth_of_historyOpt_slotOn`、`est_of_choiceOnOpt` | 几何族与真/估计产出（`Option` 版） |
| `card_U_le_lost_add_misOnOpt`／`_all_misOnOpt`／`_queriesOnOpt` | §3.3 `U` 链**直接**在 `HistoryOpt` 上（`card_U_le_pred` 本与史无关，无需 `encode`） |
| `card_U_le_number_bound_of_tableOpt` | §3.5 的 `10t²√(|E₀||P|) + 4|E₀|/t`，假设里**无** `[Nonempty E]`、`hne`、`hadm`、`hk` |
| `DriverLite.schedOpt`／`historyOpt`／`eNOpt`／`EvidenceOpt`／`EvidenceOpt.card_U_le_number_bound` | 驱动侧接口（`schedOpt` 只是去掉旧节的 `[Nonempty E]`） |

**复核**：`GG` 实例上 `spokeOfOpt` 取到 `some 5`（最小表示元）与 `none`（空批次）两支，`historyOptOfTable_hFsp` 无假设成立——非空洞。

**边界（诚实）**：本批是 §3.5 层；§3.6 主线重跑在 444 批。`hconn`／`hlift`／`hspokeW`／`hproj` 一般分支／`hBfroz`／`hret`／`hsub`／B6／排序代价／均摊／义务 4 不变。结论：**可信，未确认**。

**记账**：模块 403→404，行数 79160→79729（+569），审计条目 3891→3896（+5），审计行 4587→4594。

## 第四百四十四批（OptDriver，268 行，依赖计数 3896→3901）

**动机**：`DriverLiteDerived` 的 §3.6 推导唯一消费 `hne` 之处是 §3.5 的逐点选择非空。443 批给了无条件的 `⊥` 忠实计数，本批重跑 §3.6。

**新定理（全部 RC=0，五条只依赖三条标准公理）**：

| 定理 | 内容 |
| --- | --- |
| `driverStrategyL_wf_opt`／`driverStrategyL_U_opt`／`sum_kidE_driverStrategyL_opt`／`hrnd_strategyL_opt`／`hrnd_strategyL_cast_opt`／`hrnd_chainOpt` | 旧副本的 `[Nonempty E]`-free 重建（证明逐字；底层核心 `CallOut.reindex_*`／`sum_kidE_reindex`／`KidBound.hrnd` 本就无实例） |
| `herrU_strategyOpt`／`herrU_chainOpt` | §3.5 每调用界由 `EvidenceOpt` 提供，**假设里没有 `hne`**；链形带 `t_d = γ(d+1)³` |
| `display_of_driver_opt` | §3.6 display，常数与论文一致，`agree` 的形状换成 `Option` 族 |
| `work_linear_of_driver_opt` | §3.6 线性工时 |
| `driver_display_and_work_opt` | 两条结论的合取；全程**无** `[Nonempty E]`、`hne`、`hadm` |

**复核**：策略层不动——`driverStrategyL` 只依赖 `roundData`（`Strategy.ofRoundDataT tOf (fun P E₀ => (DL P E₀).roundData)`），`hrnd` 的核心不读史；旧定理携带 `[Nonempty E]` 纯属所在节的实例包含，语句本身不需要。

**边界（诚实）**：`hlost` 与 `agree` 仍是论文 §3.5 的输入（前者可由 `lemma311_onOpt` 兑现，后者是算法自己的采样协议）；其余边界同上批；义务 4 不变。这是「缺失辐条一等化」主线的收口：§3.6 两条结论现在只以论文自己的输入为假设。结论：**可信，未确认**。

**记账**：模块 404→405，行数 79729→79997（+268），审计条目 3896→3901（+5），审计行 4594→4599。全库：405 模块 / 79997 行 / 3901 条审计条目（4599 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百四十五批（S4Driver，570 行，依赖计数 3901→3919）

**动机**：441 给的是 `n′` 处的策略级 display，438–440 给的 `linear_time` 是策略抽象形。本批把两者接到 **`⊥` 忠实的叶化驱动** `driverLeaf`（`Strategy.ofRoundDataTLeaf`，`E₀ = ∅` 处取叶调用）上，使 Theorem 4.1 的结论直接从 §3.5／§3.6 的 `Option` 主线兑现、全程无 `hne`／`hadm`／`[Nonempty E]`。

**新定理（全部 RC=0，18 条只依赖三条标准公理）**：

| 定理 | 内容 |
| --- | --- |
| `CallOut.callVerts_reindex` | `(O.reindex e).callVerts = O.callVerts` |
| `Strategy.kidsVerts_ofRoundDataT` | `kidsVerts = roundData.toCall.callVerts` |
| `card_U_le_number_bound_of_tableOpt_n` | §3.5 `U` 计数在**任意** `n`（`hlost` 于 `√(|E₀|·n)`） |
| `KidBoundKids`（含 `hrnd`／`hrnd_cast`） | p. 24 逐轮计数，`r = 8t³`、`n = callVerts.card` |
| `EvidenceOpt.card_U_le_number_bound_kids` | `n := callVerts.card` 的 §3.5 逐调用界 |
| `driverLeaf`＋`_wf`／`_leaf` | 叶化驱动；`Wf`／`Leaf` 由构造 |
| `arity_zero_sum`／`arity_zero_kidsVerts` | 叶处子调用数与 `kidsVerts` 为 0 |
| `driverLeaf_eq_of_ne`／`kidsVerts_driverLeaf_of_ne`／`kidsVerts_driverStrategyL` | 非空处与 `driverStrategyL` 一致 |
| `herrU_driverLeaf_kids` | 逐调用 `U ≤ 10t²√(|E₀|n′) + 4|E₀|/t` |
| `hrounds_driverLeaf_kids` | 逐调用 kidE 计数 |
| `display_driverLeaf_kids` | `Σ|kidE| ≤ (1/8)m + displayC γ·√(m n′)` |
| `strict_driverLeaf` | `Strategy.Strict (driverLeaf DL)` |
| `theorem_4_1_driver_opt` | `∃ c', 0 ≤ c' ∧ ∀ P E₀, treeCost (driverLeaf DL) kn P E₀ ≤ c'|E₀|` |

**复核（机检发现的方向性事实）**：`n′ ≤ |P|` ⇒ `√(|E₀|n′) ≤ √(|E₀||P|)`，故 `n′` 处 §3.5 界更**强**，自身 `n` 的界**不能**下传——§4 真需要 §3.5（Lemma 3.11）在 `G′`／`n′` 处成立，这正是论文的读法。主线前提 `hlostKids` 据此单列；`hnmK` 由 `kidsVerts_card_le_P`＋`hnm`＋`Wf` 消掉。

**边界（诚实）**：`hlostKids`／`hFkids`／`hnK`／`hnm`／`htd`／`EvOn`／`agree`／`KidBoundKids` 仍是论文自己给出的输入（前四条：Lemma 3.11 于 `n′`、生成森林计数、减半序列、无孤立点 `n ≤ 2m`；`htd` 是 B2 深度戳的分层约定；后两条是 §3.5 采样协议与 p. 24 计数数据）；`hhalve` 可由 `kidsVerts_halve_of_phases` 供给。义务 4 不变。

**记账**：模块 405→406，行数 79997→80567（+570），审计条目 3901→3919（+18），审计行 4599→4619。全库：406 模块 / 80567 行 / 3919 条审计条目（4619 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百四十六批（S4OwnP，184 行，依赖计数 3919→3922）

**按论文原样（`final.pdf` 25 页）把 §4 收尾链落在叶化驱动上：display 的顶点数是证书调用自身的 `|P|`。**

| 定理／定义 | 陈述 |
| --- | --- |
| `LeafDriver.display_driverLeaf_ownP` | 逐实例 `Σ|kidE| ≤ (1/8)m + displayC γ·√(m·|P|)`（`OptDriver.display_of_driver_opt` 自身 `n` 处；空实例 `arity_zero_sum`；常数 `rfl` 对齐） |
| `LeafDriver.shrink_driverLeaf_ownP` | 逐实例 `Σ|kidE| ≤ m/2`（`Strategy.children_shrink`，`hP` 由 `driverLeaf_wf` 以 `rw` 形给出） |
| `LeafDriver.theorem_4_1_driver_ownP` | `∃ c', 0 ≤ c' ∧ ∀ P E₀, treeCost (driverLeaf DL) kn P E₀ ≤ c'·|E₀|`（`c' = 2kn`；`hnm` 由 `hnP` 经 `div_le_self` 导出） |

**复核**：`|F| ≤ |P|` = `CallOut.hFcard`（定理）；减半链 = `LevelChain.verts`（定理）；逐调用预减半 `|P| ≤ 2|E₀|/2^{2j}` = Algorithm 2 行 1（输入）。故 438–445 批的 `n′ = |⋃ᵢ kidVᵢ|` 参数化是更强读法（`⋃`≠`Σ` 使 `hnK` 不可由 `hshrink` 导出；`n′ ≤ |P|` 使自身界不能下传），其 `hlostKids`／`hFkids`／`hnK` 论文不需要；本批切换主线，`n′` 链留作可选加强。

**边界（诚实）**：表面剩 `EvOn`／`agree`／`KB`／`htd`／`hj`／`hnP`；义务 4 不变。

**记账**：模块 406→407，行数 80568→80752（+184），审计条目 3919→3922（+3），审计行 4619→4622。`AX_RC=0`、0 `sorryAx`。

## 第四百四十七批（S4Truth，141 行，依赖计数 3922→3926）

**真值候选证据构造搬到 `⊥` 主线：`EvidenceOpt` 的 `hc` 与 §3.5 的 `agree` 从 §4 表面消失（`DriverEvidence` 的 `Option` 对应物）。**

| 定理／定义 | 陈述 |
| --- | --- |
| `DriverLite.truthCandOpt` | `fun _ x => R.historyOpt.pref x.1 (schedOpt x.1).1 (schedOpt x.1).2` |
| `DriverLite.truthCandOpt_hc` | 候选 ∈ 每轮几何族（`truth_of_historyOpt_slotOn`；一致性／森林性／`hFsp` 由 `DriverLite.historyOpt_*` 无条件） |
| `DriverLite.agree_truthOpt` | 采样协议对真值候选按定义成立（`rw [x.2.2]`） |
| `DriverLite.evidenceOpt_of_truth` | `EvidenceOpt` 构造：表面输入只剩 `hlost`（Lemma 3.11 于 `|P|`）与 `hedge`（Lemma 3.7 逐边步） |
| `DriverLite.card_U_le_number_bound_of_truthOpt` | §3.5 每调用 `U` 计数，**无** `agree` 前提 |
| `LeafDriver.theorem_4_1_driver_ownP_truth` | `EvOn`／`agree` 换成 `hlost`／`hedge`，结论同 `treeCost ≤ 2kn·|E₀|` |

**复核**：真值候选不能反过来消掉 `hedge`（代入真值后 `edge_ok` 成「不支持边是坏轮」，非恒真——与第 115 批同形）；`hlost` 仍有内容（`⊥` 支路经编码覆盖，不靠 `hne`）。

**边界（诚实）**：§4 表面 = `hlost`／`hedge`／`KB`／`htOf`／`hnP`／`htd`／常数条件，全部是论文自己的输入或读法约定；义务 4 不变。

**记账**：模块 407→408，行数 80752→80893（+141），审计条目 3922→3926（+4），审计行 4622→4626。全库：408 模块 / 80893 行 / 3926 条审计条目（4630 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百四十八批（S4BadFor，101 行，依赖计数 3926→3928）

**证据的逐边前提 = Lemma 3.7 原命题（估计项不在表面）。**

| 定理／定义 | 陈述 |
| --- | --- |
| `DriverLite.evidenceOpt_of_badFor` | `edge_ok := Or.inl ∘ hbad`；`c := truthCandOpt`、`hc := truthCandOpt_hc` |
| `DriverLite.card_U_le_number_bound_of_badFor` | §3.5 每调用 `U` 计数，前置只有 `hlost` + `hbad` |
| `LeafDriver.theorem_4_1_driver_ownP_badFor` | 表面 = `hlost`／`hbad`／`KB`／`htOf`／`hnP`／`htd`／常数；结论 `treeCost ≤ 2kn·|E₀|` |

**复核**：与第 230 批 `badFor_of_unsupp_one`／`badFor_of_procChains` 同一读法；真值候选下 `errOf` 的估计支恒假。

**边界（诚实）**：`hbad` 过程侧（⊥ 版单层推导）未写；`hlost`（B6）仍是论文输入；义务 4 不变。

**记账**：模块 408→409，行数 80893→80994（+101），审计条目 3926→3928（+2），审计行 4630→4634。`AX_RC=0`、0 `sorryAx`。

## 第四百四十九批（ProjRuleOpt，104 行，依赖计数 3928→3931）

**投影规则搬到 ⊥ 忠实层：`hproj` 由状态推出。**

| 定理 | 陈述 |
| --- | --- |
| `not_prefFindOpt_of_unsupp` | 两端辐条 `some` + 门户相异 + 辐条 ≤ `w(e)` + 不支持 ⟹ `¬ prefFindOpt` |
| `DriverLite.pref_project_of_unsuppOpt` | 同上 + `forestUpTo ⊆ D.F` + 一致性 ⟹ `pref e (sched e) = project` |
| `HistoryOpt.badFor_one` | `t = 1` 时任意轮次对任意边都坏 |

**复核**：`prefFindOpt_of_not_case` 表明缺辐条/门户重合时决策恒 `find` ⟹ 规则只在几何三条成立时有内容（与第 126 批清单一致）。

**边界（诚实）**：⊥ 版 `StepData`（`hfroz` 块冻结、辐条存在、`LiftsLe` 的 `Option` 版、⊥ 版 Claim 3.6）未写，约 400–700 行。

**记账**：模块 409→410，行数 80994→81098（+104），审计条目 3928→3931（+3），审计行 4634→4639。全库：410 模块 / 81098 行 / 3931 条审计条目（4639 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百五十批（RoundsOpt，165 行，依赖计数 3931→3934）

**§3.4 两件套的 `Option` 直译：Claim 3.6 与 Lemma 3.7。**

| 定理 | 陈述 |
| --- | --- |
| `portalOpt` + `_of_some`／`_of_none` | 缺辐条时 portal 取自身（决策已短路，值不可观测） |
| `claim_3_6Opt` | `IsMSFOf` 子森林 + `some` 辐条入射且属 `S` + `Option` portal 升举路径（边 ∈ `S`、权重 ≤ `w(e)`）⟹ `Conn` 于 `belowLe F₁ (max w(e) pEOpt)` |
| `lemma37_project_stepOpt` | 块内 `act = actOfOpt` + `¬ prefFindOpt` + 后续包含 + 子集 + 返回连接 ⟹ `supported` |
| `lemma37_project_errorOpt` | 不支持 ⟹ `error`（坏轮或估计错） |

**复核**：与 `claim_3_6`／`lemma37_project_step`／`lemma37_project_error` 逐句对应；差异仅在辐条 `Option` 形与 portal 缺省值。

**边界（诚实）**：`hfroz`／`hret`／`hsub`／`hmsf`／`hlift` 仍为数据前提；`hpref` 在下一步以 `hproj` 字段进 `StepDataOpt`。

**记账**：模块 410→411，行数 81098→81263（+165），审计条目 3931→3934（+3），审计行 4639→4644。

## 第四百五十一批（StepDataOpt，149 行，依赖计数 3934→3939）

**`⊥` 世界单层数据：`hbad` 降为逐边算法数据。**

| 定理 | 陈述 |
| --- | --- |
| `StepDataOpt` | `HistoryOpt` 上的 `StepData`：`hcons`／`hproj`／`hfroz`／`hret`／`hsub`／`S`／`es`／`hmsf`／`hspoke`／`hσS`／`hlift`／`hliftmem` |
| `StepDataOpt.hpref`／`haction` | 投影动作 ⟹ `¬ prefFindOpt`；块内动作 = 冻结辐条的 `actOfOpt` |
| `StepDataOpt.conn`／`step_error`／`badFor` | Claim 3.6（Opt）+ Lemma 3.7（Opt）+ 槽位坏轮 |
| `DriverLite.badFor_of_stepsOnOpt` | 每边一层数据 ⟹ `hbad`（无估计项） |
| `LeafDriver.theorem_4_1_driver_ownP_steps` | Theorem 4.1：表面 = 逐边 `StepDataOpt` + `hlost` + `KB` + `htOf` + `hnP` + `htd` |

**复核**：`hnot` 作用于层森林 `F = roundData.F`（与 `OneStep` 一致）；`hsub : F₁ ⊆ F`。

**边界（诚实）**：`hproj` 仍是字段（Lemma 3.7 前提）；几何三条成立时由第 449 批规则推出，其余情形算法取 `find`。`hfroz` 仍是前提。义务 4 不变。

**记账**：模块 411→412，行数 81263→81412（+149），审计条目 3934→3939（+5），审计行 4644→4651。全库：412 模块 / 81412 行 / 3939 条审计条目（4651 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百五十二批（SlotData，225 行，依赖计数 3939→3944）

**槽位数据表面：`hproj` 与辐条权重消去。**

| 定理 | 陈述 |
| --- | --- |
| `spokeOfOpt_weight_le_of_mem` | `e` ∈ `selAt` ⟹ `some` 辐条 ≤ `e`（权序） |
| `DriverLite.historyOpt_spoke_eq`／`_weight_le_of_mem`／`_incident` | 表史辐条 = `spokeOfOpt`，性质转移 |
| `StepDataOpt.ofSlotData` | `hproj` 由第 449 批规则 + 权重界推出；`hspoke` 由入射性推出 |
| `DriverLite.badFor_of_slotData` | `hbad`：子递归数据 + 几何三条 + 槽位成员 + 权序 |
| `LeafDriver.theorem_4_1_driver_ownP_slot` | Theorem 4.1：表面同上 + `hlost`／`KB`／`htOf`／`hnP`／`htd` |

**复核**：`sel` 即第 128 批「轮内扫描给出 `e ∈ selAt`」的口径；`spk` 是几何三条。

**边界（诚实）**：`sel`／`spk`／`hfroz`／子递归数据仍为表面前提（论文该轮自己的数据；驱动模型不记录轮内次序与块冻结构造）。`hlost`（B6）仍输入。义务 4 不变。

**记账**：模块 412→413，行数 81412→81637（+225），审计条目 3939→3944（+5），审计行 4651→4658。全库：413 模块 / 81637 行 / 3944 条审计条目（4658 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百五十三批（BatchData，248 行，依赖计数 3944→3951）

**`sel` 消去：`hbad` 只需批次成员。**

| 定理 | 陈述 |
| --- | --- |
| `spokeOfOpt_eq_min'` | 辐条 = `repsAt` 最小元（无 `[Nonempty E]`） |
| `repsAt_nonempty_of_spokeOfOpt_some` | 辐条 `some` ⟹ 代表集非空 |
| `spokeOfOpt_le_of_adm_edge` | 辐条不重于任一可采纳批次入边 |
| `DriverLite.historyOpt_spoke_weight_le_of_batch` | `f ∈ B`、入射、`f ∉ F` ⟹ 辐条不重于 `f` |
| `StepDataOpt.ofBatchData` | 单层数据由批次成员构造 |
| `DriverLite.badFor_of_batchData` | 表面 = `hbB` + 几何三条 + 子递归数据 |
| `LeafDriver.theorem_4_1_driver_ownP_batch` | Theorem 4.1 的批次表面 |

**复核**：`¬ supported ⟹ e ∉ F` 由 `supported_of_mem` 逆否。

**边界（诚实）**：`hbB` 是结构条件（`e` 在其轮的批次里）；`spk`、子递归数据、`hlost`／`KB`／`hnP`／`htd` 不变。义务 4 不变。

**记账**：模块 413→414，行数 81637→81885（+248），审计条目 3944→3951（+7），审计行 4658→4665。

## 第四百五十四批（FrozenDriver，190 行，依赖计数 3951→3956）

**`hfroz` 消去：块内辐条冻结成为构造。**

| 定理 | 陈述 |
| --- | --- |
| `DriverLite.frozen` | 每块取轮首槽位批次 `B b 0` |
| `frozen_roundData`／`frozen_schedOpt` | 定义相等 |
| `frozen_spoke_eq` | 冻结辐条对第二下标定义相等（`rfl`） |
| `frozen_badFor_of_batchData` | 无 `hfroz` 的 `hbad` |
| `treeCost_driverLeaf_frozen` | 冻结不改变策略树（`rfl`） |
| `frozenOf`／`LeafDriver.theorem_4_1_driver_ownP_batchFrozen` | Theorem 4.1 的冻结表面 |

**复核**：`driverLeaf` 只读槽位派生的 `roundData`，故计数不变。

**边界（诚实）**：冻结是 §3.3「一轮一次辐条」的直译建模；`hbB` 在冻结驱动上读作块成员。义务 4 不变。

**记账**：模块 414→415，行数 81885→82075（+190），审计条目 3951→3956（+5），审计行 4665→4670。

## 第四百五十五批（BlockBatch，164 行，依赖计数 3956→3961）

**块批次构造：`hfroz` 与 `hbB` 同时由构造给出。**

| 定理 | 陈述 |
| --- | --- |
| `DriverLite.blockBatch` | 第 `b` 块批次 = 调度第一下标为 `b` 的 `E₀` 边 |
| `blockBatch_frozen` | 它恰是冻结驱动 |
| `blockBatch_mem_B` | `e ∈ E₀` ⟹ 在自己的块批次里 |
| `DriverLite.blockBatch_badFor` | 无 `hfroz`／`hbB` 的 `hbad` |
| `LeafDriver.theorem_4_1_driver_ownP_block` | Theorem 4.1 的块批次表面 |

**复核**：`sc`／`roundData`／`schedOpt` 与原驱动相等，计数不变。

**边界（诚实）**：块组织是建模选择；其余表面前提不变。义务 4 不变。

**记账**：模块 415→416，行数 82075→82239（+164），审计条目 3956→3961（+5），审计行 4670→4675。

## 第四百五十六批（SpokeInBatch，200 行，依赖计数 3961→3966）

**`hσS` 降为批次包含 `B ⊆ S`。**

| 定理 | 陈述 |
| --- | --- |
| `DriverLite.historyOpt_spoke_mem_B` | `some` 辐条 ∈ 批次（`selAt ⊆ Bv ⊆ B`） |
| `StepDataOpt.ofBatchDataSB` | 子实例子前提 = `hSB : B ⊆ S` |
| `DriverLite.badFor_of_batchSB` | `hbad` 的批次包含表面 |
| `DriverLite.blockBatch_badFor_SB` | 块批次驱动上无 `hfroz`／`hbB`／`hσS` |
| `LeafDriver.theorem_4_1_driver_ownP_blockSB` | Theorem 4.1 的最终表面（本层） |

**复核**：批次一般严格大于辐条集，故 `hSB` 弱于 `hσS`。

**边界（诚实）**：最终表面的算法数据前提 = `spk` + `F₁`／`hret`／`hsub`／`S`／`es`／`hmsf`／`hSB`／`hlift`／`hliftmem`；论文输入 = `hlost`／`hw`／`htOf`／`hnP`／`KB`／`htd`／常数条件。`|cbatch| ≤ 2(n−1)`（`KidData`）仍未写出（约 200–400 行）。义务 4 不变。

**记账**：模块 416→417，行数 82239→82439（+200），审计条目 3961→3966（+5），审计行 4675→4680。全库：417 模块 / 82439 行 / 3966 条审计条目（4680 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百五十七批（BatchSize，99 行，依赖计数 3966→3971）

**`|cbatch r| ≤ 2(n−1)` 不是算法事实：机检反驳。**

| 定理 | 陈述 |
| --- | --- |
| `sum_card_cbatch` | `Σ_p |cbatch p| = |E₀|`（批次划分） |
| `card_le_of_batch_card_bound` | `hcard` ⟹ `|E₀| ≤ t²·2(n−1)`（调度约束） |
| `cbatch_gt_two_mul_pred` | `Fin 2`×`Fin 5`、`t = 1`：批次 5 > `2(n−1) = 2` |
| `ceG_hends` | 反驳实例满足 `hends` 形状 |
| `hcard_not_derivable` | 逐轮界不能从「`slot` 是调度」推出 |

**复核（论文口径）**：`final.pdf` p. 24 的 `2(n−1)` 是精确 MSF 调用输入的界（旧森林 + 子森林各 ≤ n−1），`KidBoundCall.ofForests` 是论文式接口；本批反驳的是把它读成批次规模界。

**边界（诚实）**：`kidBoundOfBatches` 仍是条件定理；本层未编码 §3.6 的覆盖声明「派发轮边 ∈ 保留集 ∪ ⋃(MSF 输入)」（建模缺口）。义务 4 不变。

**记账**：模块 417→418，行数 82439→82538（+99），审计条目 3966→3971（+5），审计行 4680→4691。全库：418 模块 / 82538 行 / 3971 条审计条目（4691 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百五十八批（ProjSplit，209 行，依赖计数 3971→3975）

**Lemma 3.7 两支分派：`spk`／`hw`／`hproj` 消去。**

| 定理 | 陈述 |
| --- | --- |
| `DriverLite.badFor_of_proj` | 投影支：动作 = 投影 + 不被支持 ⟹ 坏轮（真值估计） |
| `DriverLite.badFor_of_projOrFind` | 两支合并：投影支 + `hfind` |
| `DriverLite.blockBatch_badFor_SB_split` | 块批次驱动的分派表面 |
| `LeafDriver.theorem_4_1_driver_ownP_blockSplit` | Theorem 4.1：分派表面（无 spk/hw/hproj/hσS） |

**复核**：`spk` 非论文事实（缺辐条取 `find`）；其唯一用途推出 `hproj`，现由动作分支替代。`hfind` 弱于论文 find 支（论文证「无错 ⟹ 支持」）。

**边界（诚实）**：表面 = `hfind` + 子调用数据 + `hlost`/`KB`/`htOf`/`hnP`/`htd`/常数条件。义务 4 不变。

**记账**：模块 418→419，行数 82538→82747（+209），审计条目 3971→3975（+4），审计行 4691→4697。全库：419 模块 / 82747 行 / 3975 条审计条目（4697 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百五十九批（NextForest）

| 定理 | 陈述 |
| --- | --- |
| `DriverLite.nextForestL` | 下一轮森林（块末轮取整个调用森林 `roundData.F`） |
| `DriverLite.hret_of_next` | `F₁ ⊆ nextForestL e` ⟹ 落在所有后续轮森林（`forestUpTo_mono`） |
| `DriverLite.hsub_of_next` | 同前提 ⟹ `F₁ ⊆ roundData.F` |
| `DriverLite.badFor_of_projOrFind_next` | 分派表面：`hret`∧`hsub` 并作 `hnext` |
| `DriverLite.blockBatch_badFor_SB_next` | 块批次驱动的 `hbad`（下一轮表面） |
| `LeafDriver.theorem_4_1_driver_ownP_blockNext` | Theorem 4.1：下一轮表面 |

**复核**：论文行 19「子森林在它自己的轮次被精确 MSF 调用吸收」的直译；块末轮无该轮，子森林直接落在调用森林内——`if` 分支合并两情形。

**边界（诚实）**：表面 = `hfind` + `hnext` + 子调用数据（`F₁`/`S`/`es`/`hmsf`/`hSB`/`hlift`/`hliftmem`）+ 论文输入（`hlost`/`KB`/`htOf`/`hnP`/`htd`/常数条件）。义务 4 不变。

**记账**：模块 419→420，行数 82747→82940（+193），审计条目 3975→3981（+6），审计行 4697→4705。全库：420 模块 / 82940 行 / 3981 条审计条目（4705 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百六十批（FindBranch）

| 定理 | 陈述 |
| --- | --- |
| `exists_later_find_of_not_badFind` | 好 `find` 轮后还有 `find` 轮（Definition 3.4 组合） |
| `conn_portalOpt_self` | 辐条关联/在 `F₁`/≤`W` ⟹ 顶点与门户在 `F≤W` 连通 |
| `conn_of_cert` | 门户重合 ∨ `F′≤W` 连通（+ `F′ ⊆ F₁`）⟹ `F₁≤W` 连通 |
| `conn_of_find_cert` | `find` + 好轮 + 证书 ⟹ `F₁≤W` 连通 |
| `badFor_of_find` | `W ≤ w(e)` + `¬supported` ⟹ `find` 轮必坏（`hfind` 的论文式证明） |
| `DriverLite.badFor_of_find_driver` | 驱动层（`pEOpt` 版） |
| `DriverLite.blockBatch_badFor_SB_find` | 块批次驱动 `hbad`：`hfind` → `hWle` + `hcert` |
| `LeafDriver.theorem_4_1_driver_ownP_blockFind` | Theorem 4.1：find 支表面 |

**复核**：与 Lemma 3.7 证明第二段逐句对照（Lemma 3.2 二分 + 好轮 ⟹ 后一个 `find` 轮 + 「门户重合或 `F≤p` 连通」）。

**边界（诚实）**：表面 = `hWle`（Lemma 3.2 第二支）+ `hcert`（后一个 `find` 轮的证书）+ `hnext` + 子调用数据 + 论文输入。义务 4 不变。

**记账**：模块 420→421，行数 82940→83228（+288），审计条目 3981→3989（+8），审计行 4705→4715。全库：421 模块 / 83228 行 / 3989 条审计条目（4715 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百六十一批（FindBranch2）

| 定理 | 陈述 |
| --- | --- |
| `prefFindOpt_of_actOpt_find` | `actOfOpt = find ⟹ prefFindOpt` |
| `dichotomy_of_find` | `find` + 两端辐条+权重界 ⟹ 门户重合 ∨ `F≤W` 连通（导出） |
| `DriverLite.spoke_incident` | 驱动史辐条关联性无条件（`selAt` 构造） |
| `DriverLite.dichotomy_driver` | 驱动史内的二分（一致性 + 展开） |
| `DriverLite.badFor_of_find_driver2` | find 支：`hcert` → `hsome`+`hspokeF`+`hforest` |
| `DriverLite.blockBatch_badFor_SB_find2` | 块批次驱动（收敛版） |
| `LeafDriver.theorem_4_1_driver_ownP_blockFind2` | Theorem 4.1：find 支收敛表面 |

**复核**：`hcert` 的第 (i) 支（二分）与关联性现由 `prefFindOpt` 展开 + `spokeTableOpt_incident` 导出。

**边界（诚实）**：表面 = `hsome`（find 轮辐条存在）+ `hspokeF` + `hforest` + `hWle` + `hnext` + 子调用数据 + 论文输入。义务 4 不变。

**记账**：模块 421→422，行数 83228→83476（+248），审计条目 3989→3996（+7），审计行 4715→4724。全库：422 模块 / 83476 行 / 3996 条审计条目（4724 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百六十二批（FindBranch3）

| 定理 | 内容 |
|---|---|
| `DriverLite.forest_sub_roundData` | 历史森林 ⊆ `roundData.F`（`forestUpTo_sub` 直接） |
| `DriverLite.badFor_of_find_driver3` | find 支：`hcert` → `hsome`+`hspokeF`（`hforest` 消去） |
| `DriverLite.blockBatch_badFor_SB_find3` | 块批次驱动（收敛版） |
| `LeafDriver.theorem_4_1_driver_ownP_blockFind3` | Theorem 4.1：find 支收敛表面 |

**复核**：`hforest` 是结构性免费项——`historyOpt.forest` 落在 `forestUpTo R.roundData` 上，而后者的每一轮都是 `roundData.F` 的子集，故对任意 `c j` 恒有 `forest c j ⊆ roundData.F`。461 把它列为前提偏保守，本批删除。

**边界（诚实）**：表面 = `hWle` + `hsome` + `hspokeF` + `hnext` + 子调用数据 + 论文输入。义务 4 不变。

**记账**：模块 422→423，行数 83476→83659（+183），审计条目 3996→4000（+4），审计行 4724→4730。全库：423 模块 / 83659 行 / 4000 条审计条目（4730 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百六十三批（FindBranch4）

| 定理 | 内容 |
|---|---|
| `DriverLite.spoke_notMem_F` | 反驳：`some` 辐条 ∉ `roundData.F`（`adm = · ∉ D.F`） |
| `DriverLite.spoke_in_F_conflict` | 反驳：459–462 的「辐条 ∈ F」前提不可满足 |
| `conn_of_cert_conn` | 连通式证书：门户连通 + 二分 ⟹ `F₁≤W` 连通 |
| `conn_of_find_cert_conn` | find 支 ⟹ 连通（连通式） |
| `badFor_of_find_conn` | `hfind` = `W ≤ w(e)` + 连通式证书 |
| `DriverLite.badFor_of_find_driver_conn` | 驱动层：三合取证书 |
| `DriverLite.badFor_of_find_driver4` | 驱动层导出式：`hsome`+`hspokeW`+`hspokeConn` |
| `DriverLite.blockBatch_badFor_SB_findConn` | 块批次驱动（连通式） |
| `LeafDriver.theorem_4_1_driver_ownP_blockFindConn` | Theorem 4.1：find 支修正表面 |

**复核**：论文 Lemma 3.7 的「spokes meet at a common portal ⟹ F≤p(e′) connects u′,v′」是**连通**陈述（经 Fact 2.5），459–462 的「辐条边 ∈ F」是强读法且被机检反驳（`spoke_notMem_F`）；修正版按原文重建，主线以 `*_blockFindConn` 为准。

**边界（诚实）**：表面 = `hWle` + `hsome` + `hspokeW` + `hspokeConn` + `hnext` + 子调用数据 + 论文输入。义务 4 不变。

**记账**：模块 423→424，行数 83659→83984（+325），审计条目 4000→4009（+9），审计行 4730→4741。全库：424 模块 / 83984 行 / 4009 条审计条目（4741 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百六十四批（FindWle）

| 定理 | 内容 |
|---|---|
| `supported_of_mem_self` | `e ∈ F ⟹ supported`（单边走步） |
| `DriverLite.blockBatch_hWle_not` | 辐条存在 + `¬supported` ⟹ `pEOpt ≤ w(e)` |
| `DriverLite.blockBatch_badFor_SB_findWle` | 块批次：`hWle` → `spk` |
| `LeafDriver.theorem_4_1_driver_ownP_blockFindWle` | Theorem 4.1：`hWle` 消去表面 |

**复核**：`p(e)` 由指派轮（`e` 自己的批次）的辐条决定，`spokeOfOpt` 的最小性使辐条不重于 `e`；`¬supported ⟹ e ∉ F` 使其可采纳。FindBranch4 的 ∀-层 `hWle` 相应收紧为「`¬supported` 时」。

**边界（诚实）**：表面 = `spk` + `hsome` + `hspokeW` + `hspokeConn` + `hnext` + 子调用数据 + 论文输入。

**记账**：模块 424→425，行数 83984→84190（+206），审计条目 4009→4013（+4），审计行 4741→4747。全库：425 模块 / 84190 行 / 4013 条审计条目（4747 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`、0 `ofReduceBool`。

## 第四百六十五批（FindConn）

| 定理 | 内容 |
|---|---|
| `conn_portal_of_conn` | 端点连通 + 关联 + `w(g) ≤ θ` ⟹ 端点与门户在 `F≤θ` 连通 |
| `DriverLite.blockBatch_spoke_mem_E₀` | 批次辐条 ∈ `E₀`（`selAt ⊆ Bv ⊆ B c j`） |
| `DriverLite.blockBatch_supported_of_spoke` | 批次辐条被 `roundData.F` 支持（扫描支持） |
| `DriverLite.blockBatch_hspokeConn_of_ord` | `hspokeConn` 由 `hord` + `hmono` + `hsome` + `hspokeW` 导出 |
| `DriverLite.blockBatch_badFor_SB_findConnDerived` | 块批次：`hspokeConn` → `hmono` |
| `LeafDriver.theorem_4_1_driver_ownP_blockFindConnDerived` | Theorem 4.1：`hspokeConn` 消去表面 |

**复核**：辐条取自批次 `B c j = E₀.filter ·`，故 ∈ `E₀`；`scanOfSlot_cover` 给出它被某轮扫到，`preF_supported_of_scanned_le`（+ `scanOfSlot_sorted` / `hband_of_slot_mono`）给出 `≤w(g)` 轻边连通；`conn_portal_of_conn` 平移到门户、`hspokeW` 抬到阈值 `p(e)`。

**边界（诚实）**：本批两条表面定理带 `[Nonempty E]`（扫描支持链自第 183 批起的实例参数；`E` 空时 `E₀ = ∅`，结论平凡）。`hmono`（§3.4 调度相容，可满足性已机检）+ `spk` + `hsome` + `hspokeW`（§3.2 辐条更新动态，未建模）+ `hnext` + 子调用数据 + 论文输入。

**记账**：模块 425→426，行数 84190→84471（+281），审计条目 4013→4019（+6），审计行 4747→4755。全库：426 模块 / 84471 行 / 4019 条审计条目（4755 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`。

## 第四百六十六批（HistoryCum）

| 定理 | 内容 |
|---|---|
| `cumSpoke_weight_le_of_selAt` | 累积辐条不重于本块 `selAt` 里的边（代表 + 最小性 + 权序） |
| `cumSpoke_weight_le_of_batch` | 累积辐条不重于本块批次里的可采纳入射边（`hWle` 的累积机制） |

**复核**：两定理均以 `_paper.txt` 853–854 / 955–957 行的更新语义为准；定义与 9 条基本引理在 `OptCount` §3b。

**边界（诚实）**：候选 = 每轮 `spokeOfOpt`，配额截断不影响最小值（`spokeOfOpt_eq_min'`）。义务 4 不变。

**记账**：模块 426→427，行数 84471→84557（+86）。全库：427 模块 / 84557 行。

## 第四百六十七批（FindInputs；主线改接）

| 定理 | 内容 |
|---|---|
| `cumSet`／`cumSpoke`（OptCount §3b） | 块累积辐条 = `⋃_{p.1≤b} spokeOfOpt` 的最小元或 `none` |
| `mem_cumSet`／`cumSet_mono`／`cumSpoke_mem`／`cumSpoke_none_iff`／`cumSpoke_some_of_nonempty` | 累积模型的基本性质 |
| `cumSpoke_exists_of_le`／`cumSpoke_weight_le`／`cumSpoke_incident`／`cumSpoke_notMem` | 存在单调、跨块权重不增、入射、`F` 外 |
| `DriverLite.historyOpt_spoke(_frozen)` | 主线辐条 = `cumSpoke`（`rfl`，块内冻结） |
| `card_U_le_number_bound_of_historyOpt`（OptCount） | §3.5 计数吃任意驱动史（一致 + 森林 + `hFsp`） |
| `card_U_le_number_bound_of_historyOpt_n`（S4Driver） | 同上，顶点数参数化 |
| `DriverLite.blockBatch_hsome_of_cum` | `spk` + 累积单调 ⟹ 后轮辐条存在（`hsome` 消去） |
| `DriverLite.blockBatch_hspokeW_of_cum` | `spk` + 权序 + `pEOpt_eq_max` ⟹ 后轮辐条不重于本边（`hspokeW` 消去） |
| `LeafDriver.theorem_4_1_driver_ownP_blockFindCum` | Theorem 4.1：find 支无 `hsome`／`hspokeW`／`hspokeConn`／`hWle` |

**复核**：`hSB` 改前缀形（所有 `p.1 ≤ 本轮块` 的批次 ⊆ `S`）；`historyOpt_spoke_mem_B` 返回 `∃ p, p.1 ≤ b ∧ g ∈ R.B p.1 p.2`；22 个模块 + umbrella 重编。

**边界（诚实）**：表面 = `spk` + `hmono` + `hnext` + 子调用数据（含前缀形 `hSB`）+ 论文输入（`hlost`／`hw`／`KB`／`htOf`／`hnP`／`htd`）；`[Nonempty E]` 为扫描链既有代价；义务 4 不变。

**记账**：模块 427→428，行数 84557→84967（+410），审计条目 4019→4037（+18），审计行 4755→4777。全库：428 模块 / 84967 行 / 4037 条审计条目（4777 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`。

## 第四百六十八批（FindSplit；`spk` 由批次成员导出）

| 定理 | 内容 |
|---|---|
| `blockBatch_cumSpoke_some_of_unsupp` | `e ∈ E₀` 且 `¬ supported e` ⟹ 指派轮累积辐条存在（批次成员 + 自身可容许 + `selAt` 非空） |
| `blockBatch_spoke_some_of_unsupp` | 端点形（`src`／`dst` 两个 `some`） |
| `blockBatch_hsome_cond` | 后块辐条存在（`cumSpoke_exists_of_le` 延续指派轮） |
| `blockBatch_hspokeW_cond` | 后块辐条权重 ≤ `pEOpt`（`cumSpoke_weight_le` + `pEOpt_eq_max`） |
| `blockBatch_hspokeConn_cond` | 后块门户连通（`conn_portal_of_conn` + `blockBatch_supported_of_spoke`） |
| `blockBatch_hWle_cond` | `pEOpt ≤ w(e)`（`blockBatch_hWle_not`） |
| `blockBatch_badFor_find_split` | find 支（`badFor_of_find_driver4`，四条前提条件形式） |
| `blockBatch_badFor_SB_splitCum` | 两支合流（投影 `badFor_of_proj` + find 支；`hσS` 由 `hSB` 前缀形） |
| `LeafDriver.theorem_4_1_driver_ownP_blockSplitCum` | Theorem 4.1 叶化表面，`spk` 消失 |

**复核**：`spk` 从 `FindInputs`／`FindConn` 的表面项改为「条件形式 + 批次成员」导出；`hw`／`hmono` 两支共用；`FindSplit` + umbrella RC=0。

**边界（诚实）**：表面 = `hw` + `hmono` + `hnext` + 子调用数据 + 论文输入（`hlost`／`KB`／`htOf`／`hnP`／`htd`）；`[Nonempty E]` 不变；`hlost`（B6）是唯一未证分析性义务；义务 4 不变。

**记账**：模块 428→429，行数 84967→85254（+287），审计条目 4037→4046（+9），审计行 4777→4786。全库：429 模块 / 85254 行 / 4046 条审计条目（4786 行）/ 38 条 axiom-free。`AX_RC=0`、0 `sorryAx`。

## 第四百六十九批（SectCount；`S` 限制的静态秩／层计数）

| 定理 | 内容 |
|---|---|
| `fix_of_pfix` | `Shortcut f p` + `p`-不动 ⟹ `f`-不动 |
| `desc_subset_of_mem` | `p` 在 `S` 外固定 + 无环 + 快捷 + `q ∈ S` ⟹ `desc f q ⊆ S` |
| `rootsIn_sum_eq` | `Σ_{rootsIn f S} sz = |S|` |
| `rankClassIn_card_le` | `#(S ∩ {log₂ sz = r})·2^r ≤ |S|` |
| `levelClassIn_card_mul_le` | `#(S ∩ {lev = ℓ})·tpow ℓ ≤ 2|S|` |
| `lev_le_lgStar_finset` / `LSS.lev_le_lgStar_of_PInv` | `S` 内点层 ≤ `log*|S|` |
| `demo_univ_rootsSum` / `demo_proper_level` 等 | `Fin 4` 上 `univ` 与 `S = {0,1}` 两口径实例 |

**复核**：3 处名字遮蔽（LSS 包装 ↔ 裸定理同名），`_root_` 全限定修复；RC=0。

**记账**：模块 429→430，+366 行，条目 4046→4055（+9）。

**边界（诚实）**：实现层收紧第一步；论文 §2–§4 不依赖（见第 434 批补记）。

## 第四百七十批（SectCharge；`S` 限制的每查找充电）

| 定理 | 内容 |
|---|---|
| `chargedIn_mem_of_PInv` | `PInv S L` + 起点 ∈ `S` ⟹ 充电点 ∈ `S` |
| `LSS.chargedCntIn_eq_sum_chargedAtIn` | `S` 口径充电按层拆，窗口 `ℓ < log*|S| + 1` |
| `LSS.sameLevAt_le_chargedAtIn_add` | 同层段 ≤ 充电数 + 1 |
| `LSS.sameLevCount_le_chargedCntIn` | 同层总段数 ≤ `S` 内充电数 |
| `LSS.dep_le_chargedCntIn_add` | **`dep ≤ chargedCntIn + 2log*|S| + 1`** |
| `demo_flat_dep` / `demo_charged_le` | `Fin 2`／`Fin 4` 非空实例 |

**复核**：补 `open Classical`（7 处实例失败）；filter 实例差异 → 裸 `PSS` 层共享引理 + LSS 薄包装；5 处 `_root_` 修复。

**记账**：模块 430→431，+324 行，条目 4055→4062（+7）。

**边界（诚实）**：纯收紧，无新假设。

## 第四百七十一批（SectTrace；`S` 上轨迹层充电账）

| 定理 | 内容 |
|---|---|
| `LTrace.good` + `good_init`／`good_final` | 一致谓词（每节点 `PInv S`、每查找参数 ∈ `S`） |
| `chgList_eq_zero_off_S` / `chargedCnt_eq_chargedCntIn` | `S` 外零充电 |
| `sum_event_eq_chargedCntIn` / `sum_chgList_eq_S` | `S` 口径双重和 = `chgSumListIn` |
| `depSumList_le_chgIn` | `depSum ≤ chgSumListIn + |l|(2log*|S|+1)` |
| `LTrace.sum_chg_u_le_S` | 每点总充电 ≤ `2·tpow(末层)` |
| `sum_tpow_lev_S_eq` / `LSS.sum_levelClassIn_mul_le` | `Σ_{u∈S} tpow(lev u) ≤ 2|S|(log*|S|+1)` |
| `LTrace.chgTotInS_le` | **`chgTotInS ≤ 4|S|(log*|S|+1)`** |
| `LTrace.cost_le_logStar_S` | **`cost ≤ 4|S|(log*+1) + len(2log*+3)`** |
| `demo_nil_cost_le` / `demo_find_cost_le` | 空轨迹与一次查询实例 |

**复核**：`lev` 的 `toPSS.sz`／`L.sz` 双拼法只 defeq 不语法相等 → 统一 `L.sz` 并在边界 `show` 转换；变量×变量 `omega` 失败 → `ring` 归一；`nil` 的 `rfl` → `simp`。RC=0。

**记账**：模块 431→432，+397 行，条目 4062→4078（+16）。

**边界（诚实）**：`good` 为显式前提，由第 472 批兑现。

## 第四百七十二批（SectScanTrace；扫描轨迹接线，收紧完成）

| 定理 | 内容 |
|---|---|
| `LTrace.trans_good` | 一致轨迹接连仍一致 |
| `scanStepT_good` | 一步扫描（两查找＋≤1 合并）产出一致轨迹 |
| `scanTrace_good` | 整串扫描一致（= `BudgetP` 的 `hends`） |
| `scanTrace_cost_le_logStar_S` | **扫描轨迹 `S` 口径 log* 代价界** |
| `DriverLite.scan_cost_le_P_logStar` | **`≤ 4|P|(log*|P|+1) + 3|E₀|(2log*|P|+3)`**，与 `scan_cost_le_P` 取小 |
| `demo_scanTrace_good` / `demo_scanTrace_cost` | `Fin 2` 单边自环图实例 |

**复核**：`induction t₁` 的意外泛化 → `match` 递归（与 `LTrace.trans` 同构）；补 `[Fintype E] [DecidableEq E]`；`List.mem_cons_self` 在本工具链是已应用形态；四模块 + umbrella RC=0。

**记账**：模块 432→433，+162 行，条目 4078→4084（+38 合计）。全库：433 模块 / 86503 行 / 4084 条审计条目 / 38 条 axiom-free；`AX_RC=0`、0 `sorryAx`。`_ax.log` 原始 4122 行（「审计行」自本批起按原始行计）。

**边界（诚实）**：2026-11-29 清单中「余 `log₂→log*` 收紧」一项**闭合**（1249 行）；实现层选择，非论文所需（第 434 批补记）。`hlost`（B6）仍是唯一未证分析性义务；`[Nonempty E]` 与义务 4 不变。结论：**可信，未确认**。

## 第四百七十三批（HlostOpt；Lemma 3.10／3.11 的 `Option` 版，去 `[Nonempty E]`）

| 定理 | 内容 |
|---|---|
| `card_spokeValSet` | 顶点处合法 `Option` 辐条取值数 = `deg_{E₀}(v)+1` |
| `card_spokeOKOpt_le` | 辐条向量数 ≤ `∏_{v∈P}(deg+1)`（无默认边、无 `e₀`） |
| `LegalOpt` / `card_historiesOpt_le` / `log_card_historiesOpt_le` | Lemma 3.10（`Option` 史） |
| `lemma311_onOpt` | **Lemma 3.11（`Option` 史）**：`E₀=∅` 平凡，否则编码回 `History` |
| `exists_good_scheduleOpt` | **对所有合法史同时好的 ρ\***（`(2√2+4)t²√(|E₀||P|)+2|E₀|/t`） |

**复核**：`noncomputable`、`Option.some_ne_none`、`(F p).card`、`History.lemma311_on` 限定名、`Real.log_le_log` 左端正性。

**记账**：模块 433→434，+349 行，条目 4084→4088。`AX_RC=0`、0 `sorryAx`。

**边界（诚实）**：重述＋去实例化；`hmono`／义务 4 不变。结论：**可信，未确认**。

## 第四百七十四批（DriverHlost；`hlost` 从表面消去）

| 定理 | 内容 |
|---|---|
| `historyOpt_legalOpt` | `B ⊆ E₀`、`P ≠ ∅` ⟹ 块批次史 `LegalOpt` |
| `goodSchedOf` / `goodSchedOf_spec` | 取 Lemma 3.11 的 ρ\* 及其规格 |
| `withSched` / `withSched_schedOpt` / `goodSchedOf_withSched` | 换调度驱动，`schedOpt` 定义上 = ρ |
| `hlost_blockBatch_sched` | `R.schedOpt = ρ*` ⟹ **`hlost` 不等式成定理**（`P.card=0` 分支平凡） |
| `hlost_blockBatch_withSched` | 对 `withSched R ρ*` 直接成立，无附加假设 |
| `theorem_4_1_driver_ownP_blockSplitCum_sched` | **表面 `hlost` → `hsched`**（调度取 ρ\*） |
| `demo_hlost` 等 3 条 | `Fin 1`／`Fin 1`／`t=2` 实例 |

**复核**：`Exists` 三元组缺见证、`rw` 遇 `blockBatch` 类型依赖、`rw at h ⊢` 二次匹配失败 → `simpa only`。

**记账**：模块 434→435，+247 行，条目 4088→4095。全库 435 模块 / 87099 行 / 4095 条（depends 4057 + axiom-free 38）/ `_ax.log` 4135 行；`AX_RC=0`、0 `sorryAx`。

**边界（诚实）**：`[Nonempty E]` = ⊥ 编码的类型类产物，**非义务**（473 已在本链去掉）；`hlost` 的数学内容早已机检，本批补的是表面接线，表面换成 `hsched`（算法选择）；`hmono`／`hsupply` 为独立建模边界；义务 4 不动。结论：**可信，未确认**。

## 第四百七十五批（S4Hlost；`EvOn`／`agree`／`hlost` 从 §4 表面消去）

| 定理 | 内容 |
|---|---|
| `hlost_of_sched` | 任意驱动：`B ⊆ E₀` 且 `schedOpt = ρ*` ⟹ §3.6 数值不等式 |
| `evidenceOpt_of_sched` | 证据由 `truthCandOpt` + `hbad` + 导出的 `hlost` 构造 |
| `card_U_le_number_bound_of_sched` | §3.5 `U` 计数，表面 = `hB`+`hsched`+`hbad` |
| `display_driverLeaf_ownP_sched` / `shrink_..._sched` / `theorem_4_1_driver_ownP_sched` | §4 三条收尾定理的 `_sched` 版 |

**记账**：模块 435→436，+185 行，条目 4095→4101。RC=0，0 `sorryAx`。

**边界（诚实）**：`hsched` 是算法选择；`hnP` 仍在表面（477／478 消去）；`hmono`／`hsupply`／义务 4 不动。结论：**可信，未确认**。

## 第四百七十六批（S4Constants；`γ = 128` 常数机检）

| 定理 | 内容 |
|---|---|
| `sqrt2_le_two` | `√2 ≤ 2` |
| `displayC_128_le` | `displayC 128 ≤ 2^221` |
| `displayC_128_hj` | `displayC 128 · 2 / 2^226 ≤ 3/8` |
| `theorem_4_1_driver_ownP_sched_128` / `..._blockSplitCum_sched_128` | 474／475 表面的 `γ := 128` 特化 |

**记账**：模块 436→437，+147 行，条目 4101→4106。RC=0，0 `sorryAx`。

**边界（诚实）**：纯常数；`hnP` 仍在 474／475 表面；义务 4 不动。结论：**可信，未确认**。

## 第四百七十七批（S4Linear；§4 递推的潜函数闭包，无 `hnP`）

| 定理 | 内容 |
|---|---|
| `sum_sqrt_le_half` / `pot_step`（private） | 纯算术：Cauchy–Schwarz + `√(mn/4)=√(mn)/2`；`k·m + (8k/7)(m/8+2C√) = (8k/7)(m+2C√)` |
| `Strategy.costFN_le_potential` | `costFN ≤ (8k/7)(m + 2C√(mn))`，任意燃料（无需 `Strict`／`Leaf`） |
| `treeCost_le_potential` | 燃料 `= |E₀|` |
| `treeCost_linear` | 根 `n ≤ 2m` ⟹ `∃ c' = (8k/7)(1+2√2C), ∀ P E₀, treeCost ≤ c'·|E₀|` |

**复核**：直接对 `Fin ((S P E₀).1)` 上大和式 `positivity`／`mul_le_mul` 在 `isDefEq` 上 800k 心跳超时 → 算术抽成抽象 `Fintype` 引理后一次实例化。RC=0。

**记账**：模块 437→438，+227 行，条目 4106→4109。RC=0，0 `sorryAx`。

**边界（诚实）**：前提 = display + 逐实例 `n ≤ 2m`（`hnm`，弱于 `hnP`、与 `j` 无关）；**不需要** `hnP`／`j`／`hj`；义务 4 不动。结论：**可信，未确认**。

## 第四百七十八批（S4LinearDriver；`hnP`／`j`／`hj` 从 §4 表面消失）

| 定理 | 内容 |
|---|---|
| `theorem_4_1_driver_ownP_badFor_linear` | 表面 = `hlost`+`hbad`+`KB`+`hγ128`+`hnm`+`htd`+`kn` |
| `theorem_4_1_driver_ownP_sched_linear` | `hlost` → `hsched`，display 用 475 的 `_sched` 版 |
| `theorem_4_1_driver_ownP_blockSplitCum_sched_linear`（`[Nonempty E]`） | 合流表面：`hlost`／`hbad` 分别由 474／468 兑现 |
| `..._sched_linear_128` / `..._blockSplitCum_sched_linear_128` | `γ = 128` 特化 |

**记账**：模块 438→439，+213 行，条目 4109→4114。全库 439 模块 / 87871 行 / 4114 条（depends 4076 + axiom-free 38）/ `_ax.log` 4168 行；`AX_RC=0`，0 `sorryAx`。

**边界（诚实）**：`hnm` 替代 `hnP` 是实质省略（Borůvka 轮数不再出现在 §4 表面）；`hB`／`hmono`／`hw`／子调用数据／`KB`／`htOf`／`htd`／`kn` 照旧；义务 4 不做。结论：**可信，未确认**。

## 第四百七十九批（S4Admissible；统一 `n ≤ 2m` 表面前提的空真纠正）

| 定理 | 内容 |
|---|---|
| `not_uniform_nm` / `not_uniform_nP` | 机检反驳：`∀ P E₀, |P| ≤ 2|E₀|`（及 `/2^{2j}` 形）在 `P = {v}, E₀ = ∅` 上不成立 ⇒ 旧表面空真 |
| `Adm` / `adm_pair_singleton` | 逐实例无孤立点；单边两端点给出可满足见证 |
| `adm_card_le_two_mul` | `Adm ⟹ |P| ≤ 2|E₀|`（`ForestCard.card_le_two_mul_card_of_subset_ends` 的实数形式） |
| `costFN_le_potential_adm` / `treeCost_le_potential_adm` / `treeCost_linear_adm` | 潜函数闭包只在 `Adm` 实例上要 display，加孩子保留性 `hpres`；结论只对 `Adm` 实例 |
| `theorem_4_1_driver_ownP_badFor_linearAdm` | 驱动表面 = `hlost`+`hbad`+`KB`+`htOf`+`hγ128`+`hAdmPres`+`htd`+`kn` |
| `theorem_4_1_driver_ownP_blockSplitCum_sched_linearAdm`（`[Nonempty E]`） | 合流表面：`hlost`／`hbad` 由 474／468 兑现 |

**复核**：446／448／475–478 的模块头已加「第 479 批更正」，指向非空真替换；旧定理保留为条件定理。`pot_step`／`sum_sqrt_le_half` 在新文件存私有副本。RC=0，无告警。

**记账**：模块 439→440，+368 行（新文件）+19 行（头部更正），条目 4114→4123。全库 440 模块 / 88258 行 / 4123 条（depends 4085 + axiom-free 38）/ `_ax.log` 4181 行；`AX_RC=0`，0 `sorryAx`。

**边界（诚实）**：新表唯一「无孤立点」类输入是 `hAdmPres`（预处理在每个调用处再生效；`kidV`／`kidE` 自由数据）；`KB`／`htOf`／`htd`／`kn`／`hmono`／`hw`／子调用数据／`[Nonempty E]` 照旧；义务 4 不做。结论：**可信，未确认**。

## 第四百八十批（S4KidForests；p. 24 输入数据的论文原形 ⟹ `KidBound`）

| 定理 | 内容 |
|---|---|
| `KidBound.ofForests` | 轮输入 ⊆ `Fold∪Fnew i`、块输入 ⊆ `Fold∪Dset b`、`|Fold|,|Fnew i|≤n−1`、`|Dset b|≤r²n`（`r=8t³`）＋ `hsub` ⟹ `KidBound`（数字表由 `card_roundIn_le`／`card_blkIn_le` 推出） |
| `KidBound.hrnd_ofForests` | 同数据直接给出 p. 24 计数 `Σ|Eᵢ| ≤ U + 2t²(n−1) + t((n−1)+(8t³)²n)` |
| `theorem_4_1_driver_ownP_sched_linearAdm`（S4Admissible，+30 行） | `_sched` 表面的非空真版（display 用 475 的 `_sched` 版） |

**复核**：与 457 批 `KidBoundCall.ofForests`（DriverCall 层）逐字段同形；`hrnd` 复用 `KidBound.hrnd`。RC=0，无告警。

**记账**：模块 440→441，+78 行（新文件）+30 行（`_sched_linearAdm`），条目 4123→4126。全库 441 模块 / 88366 行 / 4126 条（depends 4088 + axiom-free 38）/ `_ax.log` 4186 行；`AX_RC=0`，0 `sorryAx`。

**边界（诚实）**：论文原形化，非新义务；`Fold`／`Fnew`／`Dset` 取值与 `hsub` 仍是驱动数据（B1 覆盖）；其余表面照旧；义务 4 不做。结论：**可信，未确认**。

## 第四百八十一批（S4AdmWitness；策略层线性闭包的非空真见证）

| 定理／定义 | 内容 |
|---|---|
| `rejectAll` | 「全拒」策略：每个实例 `CallOut.ofClass P E₀ ∅ ∅ (fun _ => none)`（无森林、无孩子、全部边入 `U(F)`） |
| `rejectAll_wf` / `_disp` / `_pres` | `Wf`；display 孩子和 `0` ≤ 非负右端；保留性空真（无孩子） |
| `treeCost_rejectAll` | `treeCost (rejectAll G) k P E₀ = k·|E₀|`（分 `0`／`n+1` 情形） |
| `rejectAll_linear` | `∃ c', ∀ P E₀, Adm P E₀ → k·|E₀| ≤ c'·|E₀|`（`treeCost_linear_adm` 实例） |
| `G2` / `adm_G2` / `rejectAll_linear_demo` | 两顶点单边图的真实 `Adm` 实例（`v=0` 源端、`v=1` 异端），得数值命题 `k ≤ c'` |

**复核**：`hmove` 因 `ι = Fin 0` 空真（`Fin.elim0`）；其余 `ofClass` 字段由空集／`IsForest.empty`／`simp` 兑现。RC=0，无告警。

**记账**：模块 441→442，+116 行，条目 4126→4133。全库 442 模块 / 88482 行 / 4133 条（depends 4095 + axiom-free 38）/ `_ax.log` 4193 行；`AX_RC=0`，0 `sorryAx`。

**边界（诚实）**：只证**策略层**表面（display＋保留性＋`Adm`）可满足；驱动层 `hdisp` 依赖 §3.5 证据与 `hlost`／`hbad`（468／474 兑现），其余驱动表面输入照旧；义务 4 不做。结论：**可信，未确认**。

## 第四百八十二批（`[Nonempty E]` 拆除；无新定理）

**新结果**：
* `[Nonempty E]` 在合并表面是**段变量残留**，来源是 `KruskalSpan` 的 `variable` 块；Lean 把段变量无条件烘焙进声明签名，故它沿 `KruskalMsfOf`→`KruskalBanded`→`KruskalThreshold`→`KruskalRound`→`KruskalCertify`→`KruskalUnsupp`、`KruskalWeight`／`Unique`／`Union`／`Root`／`RoundSup`／`Idem`／`Absorb`／`Below`／`Process`、`ScanBridge`、`FindConn`、`FindSplit`、`DriverHlost`、`S4LinearDriver`、`S4Admissible` 一路传播到 `theorem_4_1_driver_ownP_blockSplitCum`／`_sched`／`_linear`／`_linearAdm`。逐文件删除后全部 RC=0。
* 全量拓扑重建（442 模块，11 分块）442/442 RC=0；伞模块 RC=0；审计 4133 条不变（depends 4095 + axiom-free 38），`_ax.log` 4193 行，0 `sorryAx`。
* 头部更正：`KruskalSpan`／`FindConn`／`FindSplit` 各加「更正（第 482 批）」段。

**复核**：拆前拆后 `#print axioms` 输出逐行相同——比「能编译」更强的证据：若该实例曾在任何证明中被消费，删除后条目依赖集必然变化或编译失败。此前的「`E` 空时结论平凡、参数是唯一代价」的说法是**误判**，本批更正：该参数从未被使用，与 `E` 是否为空无关。

**记账**：模块 442（不变），行数 88482→88491（+9 纯注释），条目 4133（不变）。

**边界（诚实）**：消去的只是 Lean 机制层残渣，不是内容假设；合并表面其余输入（`hw`／`hmono`／`hnext`／`hlost`／`hsched`／`KB`（含 `hsub`）／`htOf`／`htd`／`hnP`／`_linear`／`_linearAdm`／`hAdmPres`／子调用数据／`kn`）照旧；义务 4 不做。结论：**可信，未确认**。

## 第四百八十三批（`[Nonempty E]` 全库分诊；无新定理）

**新结果**：
* 逐文件试删＋编译（108 个文件；注释区解析跳过）：**16 文件 + 4 处声明**的实例是残留，已删（`AnswerScan`／`ChildReturn`／`ChildTrigger`／`DriverSupply`／`ExecSel`／`KruskalSubgraphBridge`／`RankSlot`／`ScanMergeEquiv`／`ScanOnce`／`ScanUF`／`SpanTransport`／`WeightSort`／`WindowCount`／`WindowMax`／`S4Constants`／`DriverSelect`；`FindConn`／`FindInputs` 的 LeafDriver 段、`ConnDecide.isMSFOf_KK`／`exists_isMSFOf_KK`、`CostModel.KKW_isMSFOf`）。
* 其余 **92 文件**的实例为真需要：`spokeOf` 以 `Classical.arbitrary E` 总化缺省辐条，展开处必须 `[Nonempty E]`。
* **定量探针**：`#check @DLMST.<name>` × 4133 条审计条目 → **117 条**类型带 `[Nonempty E]`（`DriverCall` 22、`DriverLite` 20、`AlgoBill` 17、其余散在 `Spokes`／`SpokeUpd`／`Canon`／`Window`／`Project`／`HistoryOpt.lemma311_onOpt` 等）；**`theorem_4_1_*` 为零**。
* 全量重建 442/442 RC=0；伞 RC=0；审计 4133／4193 行／0 `sorryAx` 不变。

**复核**：首轮「删成裸 `variable`」造成 5 个语法假失败（`DriverCall`／`DriverLite`／`DriverSelect`／`OptCount`／`S4Constants`），重测后仅 `DriverSelect`／`S4Constants` 为真残留，另三者确为真需要。`Spokes.lean` 头部新增残余说明段。

**记账**：442 模块（不变），88491→88498 行（+7 注释），4133 条（不变）。

**边界（诚实）**：剩余 117 条为总化产物（`E = ∅` 时平凡），彻底消除需把 E 值谱系改写为 Option 值——**未写，约 1200–2000 行**；不影响任何 §4 主定理。结论：**可信，未确认**。

## 第四百八十四批：全库「未验证命题」总盘点 + `hP0` 空真判决

**新结果**：
* **全语料公理审计**（超出精选表）：命名空间跟踪脚本为 442 模块 + 伞模块中全部 4658 个 `theorem`／`lemma` 名字生成 `#print axioms` 并编译 → **4636 条仅用三条标准公理，28 条公理自由，0 非常规，0 `sorryAx`**；仅 2 个「未知常量」是注释散文（`DLMST.about`／`DLMST.conditioned`）。无任何未证陈述。
* 静态清扫：`sorry`／`admit`／`axiom`／`constant`／`unsafe`／`partial`／`opaque`／`native_decide` 全库计数为 0。
* **新空真族**：`KidAnswerCount` 四条收尾定理的 `hP0 : ∀ P E₀, 0 < P.card` 不可满足（`P = ∅`）。新增判决 `not_uniform_pos_card`／`not_uniform_pos_card_pair`；四条定理与文件头加更正注记。与 436 批 `hnpos` 同类，离主线；逐实例 `card_U_le_number_bound_of_kidAnswers` 不空真。

**复核**：既有空真／否证清单（`hshr`、`hsupply`、`towerInputs`／`hact`、126–128 几何、成员形式 find 证书、`hnpos`、一致 `hnm`／`hnP`）逐条有判决在案；`[Nonempty V]` 6 文件 14 处均真实需要。

**记账**：442 模块（不变），88498→88533 行（+35），审计 4133→4135 条（+2），`_ax.log` 4195 行，`AX_RC=0`、0 `sorryAx`。

**边界（诚实）**：已机检 ≠ 与论文一致；驱动层假设包（`hAdmPres`／`KB`／子调用数据）的非空真见证**未写，约 200–400 行**；`hmono` 为论文外建模补充；117 条 `[Nonempty E]` 总化条目 Option 重构约 1200–2000 行未写；义务 4 不做。结论：**可信，未确认**。

## 第四百八十五批（VacVerdicts，空真前提的机检判决）

**新结果**：
* `hnpos : ∀ P', 1 ≤ P'.card` 的否定首次机检：`not_uniform_one_card`／`not_uniform_one_card_pair`（取 `P' = ∅`）。此前 `Assembly`／`DriverCall`／`LevelSize`／`LevelWork`／`Theorem41` 的「不可满足」只是注释。
* `structure UniformPosCard`／`UniformOneCard` + `IsEmpty`（`uniformPosCard_isEmpty`／`uniformOneCard_isEmpty`）：以 `hP0`（484）或 `hnpos` 为输入的接口无实例。
* 模块头登记全部既有判决（`hshr_refuted`、`no_driverCall_Gtree2`、`not_uniform_nm/nP`、`htd_all_roots_impossible`、VacAudit 几何族、`spoke_in_F_conflict`、`cbatch_gt_two_mul_pred`、`towerInputs_false`）。

**复核**：全库 40 处「不可满足／unsatisfiable」逐处有判决在案；`DriverPortal(All)` 的「单驱动全称空性」明确非一般不可满足性定理（诚实边界）；`LevelWork:506` 的实减法括号说明未单独机检（约 100 行），实质由 `display_of_strategy_of_nat_counts` 承担。

**记账**：模块 442→443，88533→88600 行（+67），审计 4135→4139 条（+4），`_ax.log` 4199 行，`AX_RC=0`、0 `sorryAx`。

**边界（诚实）**：主线建模输入不变；义务 4 不做。结论：**可信，未确认**。

## 第四百八十六批（`real_rounds_unsat_empty`，`LevelWork:506` 括号说明的机检判决）

**新结果**：把第 485 批最后一条「未写」落成判决——`display_of_strategy_of_counts` 的实减法计数前提在 `(∅,∅)` 空实例（`Level.chain` 的根，`d = 0`）上不成立：`U ⊆ E₀ = ∅`、`kidE i ⊆ E₀ = ∅` ⇒ 左侧 `0`，右侧 `−2γ² − γ < 0`（`γ ≥ 1`）。即 docstring 的括号说明（`n − 1 = −1`）为真，且正是平凡边界；nat-减法版 `display_of_strategy_of_nat_counts` 给出 `0 ≤ 0`。

**复核**：只用 `CallOut.hkidE`／`U_sub`／`Strategy.Wf` 的 `E₀` 分量与根成员，无需展开 `allChildren`；审计确认只依赖三条标准公理。

**记账**：443 模块（不变），88600→88646 行（+46），审计 4139→4140 条（+1），`_ax.log` 4200 行，`AX_RC=0`、0 `sorryAx`。

**边界（诚实）**：仅确认该括号说明；主线读数与建模输入不变；义务 4 不做。结论：**可信，未确认**。

## 第四百八十七批（`S4HtdVerdict`，全局 `htd` 前提的机检反驳）

**新结果**：
* `DriverLite.global_htd_false`：S4 收尾表面的 `htd : ∀ P E₀ d, ∀ a ∈ chain …, tOf a = γ(d+1)³`（**全局无界**）不可满足（`E` 非空时）。取非空 `E₀`，`htd` 在深度 `0` 给出 `tOf ∅ E₀ = γ ≥ 128` ⇒ 根调用 arity `tOf² > 0`、孩子下标存在（此分支由 `htd` 自身推出）；同一孩子在母根深度 `1` 得 `8γ`、在自身根深度 `0` 得 `γ`，矛盾。
* `DriverLite.blockSplitCum_htd_false`：`DL` 取 `blockBatch` 合成时，与 `S4Admissible:378` 的 `htd` 陈述逐字一致。

**复核**：`S4Admissible` 头条与三个 `_linearAdm` docstring 加 487 批空真警示；全库 34 处 `∀ P E₀ d` 全局 `htd` 表面逐一清点（清单见 README 487 节）；逐根 `htd` 表面（`Theorem41.display_of_roundDataLeaf_nat`、S4Driver:418 等）不受影响，是诚实读数。第 484/485 批的「`htd` 全局不可满足」措辞此前只有有界全根形式（`htd_all_roots_impossible`）支撑，本批把无界形式（收尾表面实际写的形式）直接反驳。

**记账**：模块 443→444，88646→88751 行（+105），审计 4140→4142 条（+2），`_ax.log` 4202 行，`AX_RC=0`、0 `sorryAx`。

**边界（诚实）**：确认空真、非修正数学；缺口是模型索引化（实例索引 `tOf` vs 调用位置索引 `t`）。逐根端到端重述（`t` 移入调用数据）**未写，约 400–800 行**；其余建模输入不变；义务 4 不做。结论：**可信，未确认**。

## 第四百八十八批（`S4DispEndpoints`，487 空真的解决）

**新结果**：487 的全局 `htd` 空真可以解决，且是陈述打包问题——潜函数归纳逐节点只消费 `hdisp`，不跨根合并 `tOf`。新增「逐实例 display 前提」收尾：
* `theorem_4_1_driver_ownP_disp`（一般 `DL`）；
* `theorem_4_1_driver_ownP_blockSplitCum_disp`（`blockBatch` 合成）。
两者非空真，取代三个 `_linearAmd` 收尾（`badFor`／`sched` 的差别只在 `hdisp` 推导，故合并为一条定理）。

**复核**：逐实例 `htd ⟹ display`（`display_driverLeaf_ownP`）保留；单实例 `htd` 不被 487 判决触及。非空见证在策略层已有机检（481 `rejectAll_linear_demo`）；端点层缺具体 `DriverLite` 实例（建模输入边界，与 487 相同）。

**记账**：模块 444→445，88751→88838 行（+87），审计 4142→4144 条（+2），`_ax.log` 4206 行，`AX_RC=0`、0 `sorryAx`。

**边界（诚实）**：`hdisp` 的逐实例推导仍需子调用数据与证据输入；论文式「`t` 随调用数据携带」的端到端重构约 400–800 行未写，但不是非空真的必要条件；义务 4 不做。结论：**可信，未确认**。

## 第四百八十九批（`S4DriverVacuity`，85 行，总族前提的机检反驳）

**新结果**：
* `DriverLite.no_lite_of_src_not_mem`／`no_lite_empty_P`：`DriverLite.hends` 与「端点不在 `P` 里」或「`P = ∅`」的实例矛盾；
* `no_total_family`／`no_total_family_exists`：488 收尾面（及 S4 全部驱动收尾）的总族前提 `DL : ∀ P E₀, DriverLite G P E₀ (tOf P E₀)` 在 `E` 非空时**无居民**——489 的判决把 488 的「端点层缺具体实例」升级为「总族根本不空真」。

**复核**：487 的全局 `htd` 判决与 488 的逐实例收尾不变。

**记账**：模块 445→446，88838→88923 行（+85），审计 4144→4148 条（+4），`_ax.log` 4228 行，`AX_RC=0`、0 `sorryAx`。

**边界（诚实）**：判决是打包层的，不是数学缺口——诚实的读数是 488 的逐实例 `hdisp` 表面（`Theorem41.display_of_roundDataLeaf_nat` 一族）。修复见 490。义务 4 不做。结论：**可信，未确认**。

## 第四百九十批（`S4DriverFix`，290 行，总族空真的修复＋`Gloop` 端点级见证）

**新结果**：
* `EndsIn`——`DriverLite.hends` 的显式化（实例每条边两端都在调用点集里）；局部族 `DL : ∀ P E₀, EndsIn G P E₀ → DriverLite G P E₀ (tOf P E₀)`；
* `driverLeafCompat`——**总** `Strategy`：`EndsIn` 实例用 `DL` 的 round data，非法实例用空调用 `rejectCall`；孩子数写在 `Sigma` 第一分量（`compatCall` 单独定型，避开依赖改写）；
* `theorem_4_1_driver_ownP_disp_compat`／`_blockSplitCum_disp_compat`——可实例化的收尾（`hdisp`／`hAdmPres` 只在 `Adm ∧ EndsIn` 实例上要求）；
* `Strategy.sum_kidE_le_E₀`——`Wf` 策略孩子边总数 `≤ |E₀|`；
* `Gloop` 具体见证：`exDL`（具体局部族）、`exDL_disp`（逐实例 display 是定理）、`exDL_pres`（`kidV = ∅`）、`adm_gloop`、`demo_disp_gloop`／`demo_disp_gloop_value`（488 收尾面的字面实例化）。

**复核**：487／488 判决不变；修复是包装（论域缩到 `EndsIn` 实例＋空调用补齐），潜函数闭包（`treeCost_linear_adm`）逐节点消费的正是逐实例 `hdisp`／`hAdmPres`。

**记账**：模块 446→447，88923→89213 行（+290），审计 4148→4162 条（+14），`_ax.log` 4228 行，`AX_RC=0`、0 `sorryAx`。

**边界（诚实）**：`hdisp` 的逐实例推导链（§3.5 证据＋`KB`＋子调用数据＋逐实例 `htd`）仍是建模输入——本批在具体族上直接**证明**了 `hdisp`；`hAdmPres` 在本见证中因 `kidV = ∅` 空真成立。义务 4 不做。结论：**可信，未确认**。

## 第四百九十一批（`S4KidBoundWitness`，116 行，`KB` 的非空见证）

**新结果**：`KidBound` 在 490 的 `Gloop` 局部族上有具体居民：`exDL_roundIn`／`exDL_blkIn`（轮输入全空、块输入取 `E₀`）、`exDL_inp_sub`（`ofScan` 输入是 `E₀` 的过滤）、`exDL_hsub`（孩子输入进块并）、`exDL_kidBound`（完整居民，`hround`／`hblk` 用 `|P| = 1`、`|E₀| ≤ 1` 与数字限额）、`endsIn_gloop_singleton`／`demo_kb_gloop`。

**复核**：与 `adm_gloop`／`exDL_pres` 并置即「`Adm ∧ EndsIn` 实例上 `Adm`／`hAdmPres`／`KB` 三者同时可满足」。

**记账**：模块 447→448，89213→89329 行（+116），审计 4162→4167 条（+5），`_ax.log` 4233 行，`AX_RC=0`、0 `sorryAx`。实现注记：`⋃` 对 `Fin (128)` 的折叠令结构字段类型定义等价检查很深（`maxRecDepth 8000`）。

**边界（诚实）**：见证的是 `KB` 结构自身可满足，不是 §3.5 → display 推导链；子调用数据仍未给见证（本批补上，见 492）；义务 4 不做。结论：**可信，未确认**。

## 第四百九十二批（`S4ChildDataWitness`，122 行，子调用数据包的实例见证）

**新结果**：
* `isMSFOf_gloop_empty`——`Gloop` 全边集的 MSF 是 `∅`（唯一的边是自环；经 `isMSFOf_KK`，`KK_gloop_singleton` 以 `decide` 机检 Kruskal 输出 `∅`，`sorted_gloop_singleton` 证 `[0]` 有序）；
* `portalOpt_gloop_eq_zero`——`Gloop` 上任何辐条的门户都退回顶点 `0`（自环另一端即自己），故 `hlift` 的门户两端重合；
* `exists_childData_demoLite`——`demoLite`（`Gloop`、`P = E₀ = univ`、`t = 2`）上取 `F₁ := ∅`、`S := univ`、`es := []`，八个建模输入 `F₁`／`hnext`／`S`／`es`／`hmsf`／`hSB`／`hlift`／`hliftmem` 同时可满足。

**复核**：`demoLite`／`blockBatch` 既有定义不变；487／489／490／491 判决不变。至此 490 列出的全部建模输入（具体 `DriverLite` 实例、`hAdmPres`、`KB`、子调用数据包）均有端点是机检见证。

**记账**：模块 448→449（`DLMST.lean` 加一行导入），行数 89329→89451（+122），审计 4167→4172（+5），`_ax.log` 4238 行，新增 5 条只依赖 {propext, Classical.choice, Quot.sound}；`AX_RC=0`、0 `sorryAx`。

**边界（诚实）**：`F₁ = ∅` 是退化但忠实的子森林（子实例只有自环，MSF 确为空）；非退化子森林（真边两层递归返回非空 MSF）需要 `≥ 2` 顶点与真边的具体两层驱动实例，**未写，约 200–400 行**；本见证只针对数据包本身——收尾面还带 479 空真的 `hnP` 与 487 空真的全局 `htd`，整条 `blockSplitCum_sched` 不能实例化，可实例化的收尾是 490 的 `_disp_compat`；`hlift` 在本实例上与辐条取值无关；`spk` 形状（两门户不同）在单顶点图上仍是空真，本批未触及。义务 4 不做。结论：**可信，未确认**。

## 第四百九十三批（`S4ChildDataNontrivial`，260 行，子调用数据包的**非退化**见证）

**新结果**：
* 一般引理链：`repsAt_eq_empty`（批次内无可采纳边 ⟹ 代表集空）、`selAt_eq_empty_of_repsAt`、`spokeOfOpt_eq_none_of_selAt`、`spokeOfOpt_eq_none_of_batch`、`cumSpoke_eq_none`（各块候选全缺 ⟹ 累积辐条缺失）——辐条缺失从 `adm` 的全假传到 `historyOpt.spoke = none`；
* 实例 `G2e`（两顶点、真边 `0 : 0—1`、权重 0）与驱动 `probeLite`（`t = 2`、槽 3、批次全空）：`sched_probeLite`（`schedOpt = (1,1)`）、`sc_probeLite_{zero,one,two,three}`（只有第 3 轮扫 `[0]`）、`F_probeLite`（`roundData.F = {0}`，Kruskal 保留真边）、`probeLite_spoke_none`（全部 `b i v` 辐条缺失，因 `adm = (· ∉ F)` 在唯一边上全假）、`sorted_g2e`／`KK_g2e`／`isMSFOf_g2e_singleton`（单真边图全边集的 MSF 即该边，**非空**）；
* `DriverLite.exists_childData_g2e`——`F₁ := {0}`、`S := univ`、`es := [0]`：八个建模输入同时可满足，`hlift` 是**真实路径** `Path.edge 0`，两门户为 `0`／`1`（**相异**），`hliftmem` 非空真。

**复核**：492 的单顶点退化见证保留；487／489／490／491／492 判决不变；`probeLite` 的 `t = 2` 与 `htOf` 相容。

**记账**：模块 449→450（`DLMST.lean` 加一行导入；删除临时探针 `ProbeChildData.lean`／`SortProbe.lean`），行数 89451→89711（+260），审计 4172→4188 条（+16），`_ax.log` 4254 行，`UMB_RC=0`、`AX_RC=0`、0 `sorryAx`；新增 16 条只依赖 {propext, Classical.choice, Quot.sound}。

**边界（诚实）**：`hlift` 路径用 `e` 自身（本驱动辐条全空，属无辐条时的合法退化；论文在辐条存在时经由辐条边的路径仍未见证）；`spk` 形状（门户相异**且辐条非空**）仍未在 `historyOpt` 层见证；收尾面仍带 479 空真的 `hnP` 与 487 空真的全局 `htd`，可实例化的收尾仍是 490 的 `_disp_compat`（`hdisp` 推导链为建模输入）；`hmono` 在论文之外；义务 4 不做。结论：**可信，未确认**。

## 第四百九十四批（`S4LevelCounts`，399 行，从**层级计数**导出 `hdisp`，端点不假 `htd`／`hdisp`／`hnm`）

**新结果**：
* `hdisp_of_levelCounts`——在 `driverLeafCompat DL` 上实例化 `display_of_strategy_of_nat_counts`：`Wf` 给字段、`Adm` 经 `adm_card_le_two_mul` 给根版 `n ≤ 2m`（`hnm` 被导出而非假设）、`herrU`／`hrounds`（`t = γ(d+1)³` 的逐层计数）给 `Σ|kidE| ≤ (1/8)m + displayC γ·√(mn)`；
* `theorem_4_1_driver_levelCounts`／`theorem_4_1_driver_blockSplitCum_levelCounts`——前提只剩局部族 `DL`、`C = displayC γ`、`hAdmPres`、`kn` 与两条层级计数；**`htd`／`hdisp`／`hnm` 全部不在前提里**；结论 `∃ c' ≥ 0, ∀ Adm 实例, treeCost ≤ c'·|E₀|`；
* `Gloop` 见证：`Gloop_supported`（自环经 `Conn.refl` 支持）→ `Gloop_unsupp`（`unsupp = ∅`）→ `CallOut.U_eq_empty_of_Gloop` → `exDL_levelCounts`（`U = ∅` 使 `herrU` 为 `0 ≤ RHS`）；`exDL_kidV_empty`、`compat_kidE_empty`；`exDL_levelRounds`（`d ≤ 1`；`d = 0` 用 `|E₀| ≤ 1`、`EndsIn ⟹ |P| ≥ 1`、`t = 128`、`(8t³)² ≥ 1`；`d = 1` 的孩子实例点集为空，无孩子）；
* `demo_levelCounts_gloop`／`demo_levelCounts_gloop_value`——端点字面落到 `Adm {0} {0}` 上。

**复核**：490 的 `exDL_disp`／`exDL_pres` 复用；487 的 `htd` 判决不变（新面不用它）；479 语义不变；493 见证不受影响。**MassInv**：`initLSS` 给出基例（`massInv_id`）、`LSS.link` 经 `MassInv_linkP` 保持、`LSS.find` 不动冻结森林——所有可达状态由这两个构造子产生，收费面只需状态不变量，故闭环不需要新增 MassInv 工作；压力测试（`mass_compress_fails`）说明它只能挂冻结森林，与现行结构一致。

**记账**：模块 450→451（`DLMST.lean` 加一行导入），行数 89711→90110（+399），审计 4188→4200 条（+12），`_ax.log` 4268 行，`UMB_RC=0`、`AX_RC=0`、0 `sorryAx`；12 条新增只依赖 {propext, Classical.choice, Quot.sound}。

**边界（诚实）**：两条层级计数是论文 §3.4–3.5 的逐层记账前提，本批当输入并在 `Gloop` 上机检可满足；一般实例上的推导焊接（Rounds 账单 + `EvidenceOpt` 误差计数，约 200–400 行）**未写**；`hAdmPres` 仍是输入（见证里空真）；`hmono` 在论文之外；`spk`／一般 `hlift` 受 493 边界约束；义务 4 不做。结论：**可信，未确认**。

**第四百九十五批（`spk` 的 `historyOpt` 层见证——辐条非空且 `other` 不同）**。493 批在 `G2e` 上机检了子调用数据包的非退化可满足，但 `spk`（`BatchData.badFor_of_batchData` 的前提：每条实例边两端的 `historyOpt` 辐条都存在且 `other` 不同）在该驱动上全空，只在 `σ` 给定层（`ChildTriggerDemo.demo_portal_ne`）有见证。新模块 **`S4SpokeSome.lean`（326 行）** 补上 `historyOpt` 层：**`G5`**——四顶点五边，树边 `0:(0,1)`、`1:(1,2)`、`2:(2,3)`，非树边 `3:(0,2)`、`4:(1,3)`；**`spkLite`**——`t = 3`，槽 `e ↦ ⟨e⟩`（每边独占一轮），`B ≡ univ`，`quota = 1`；**`F_spkLite : roundData.F = {0,1,2}`**——三轮接受（`step_accept`，`¬Conn` 由闭集引理 `conn_iff_mem_of_closed` 机检）、两轮拒绝（`conn_of_joins`）；**辐条被强制**——`F = {0,1,2}` 使每顶点恰有一条可采纳入射边（`0↦3`、`1↦4`、`2↦3`、`3↦4`），`repsAt`／`selAt`／`spokeOfOpt` 在每顶点都是单元素（`repsAt_G5_*`、`spokeOfOpt_G5`）；**`spk_of_spkLite`**——对**每条** `e ∈ E₀`（含树边）两端辐条都 `some` 且 `other` 不同，连同 `hbB`（`B ≡ univ`），正是 `spk`／`hbB` 的前提形状，`spkLite_spoke` 是 `spk` 分量的直接读数。

**复核**：493 的子调用数据见证不变；473／474 系 `hlost` 路线的输入面形状未动。**记账**：模块 451→452，行数 90110→90436（+326），审计 4200→4220（+20）。**边界（诚实）**：①辐条选取只用 `min'`（单元素选择集），一般 `k ≥ 2` 的选择未及；②`hfroz`／`hret`／`hsub`／`hlift` 等其余批次数据面不在本批（493 已给退化与非退化见证）；③`spk` 只在本见证上**可满足**，不是对每个驱动成立；④义务 4 不动。结论：**可信，未确认**。

**第四百九十六批（`hAdmPres` 的边界——根无孤立点推不出子调用无孤立点，但可满足）**。494 表面留的最后一个「无孤立点」建模输入 `hAdmPres`（每个子调用 `kidV i` 在其 `kidE i` 上无孤立点）本批机检两侧。新模块 **`S4AdmPresGap.lean`（217 行）**：**不可推出**（`hAdmPres_not_derivable`）——`CallOut.ofClass` 模型里 `kidV i ≡ P'`（共享门户集，`Procedure.lean` 的 `kidV := fun _ => P'`），`kidE i = E₀.filter (cls · = some i)` 可全空；构造八顶点九边图 **`Gadm8`**（路 `0—…—7` 加弦 `7:(0,1)`、`8:(1,2)`），`F = {0,1}`、`E₀ = P = univ`、`P' = {0,2}`、`cls ≡ none`：根 `Adm univ univ` 成立（`Adm_G8_univ`），每个子调用是 `Adm {0,2} ∅`——假（`not_Adm_G8_empty`）；**可满足**（`hAdmPres_satisfiable`）——同一图，`cls` 把两条被 `F` 支持的弦 `7,8` 分给唯一子调用，`kidE 0 = {7,8}`、`kidV 0 = {0,2}`，`Adm {0,2} {7,8}` 机检成立（`Adm_G8_pair`、`supported_G8_seven/eight`、`kidE_clsW`）。

**数学原因**：`kidV` 是共享门户集（论文 §3.1 门户预算 `4·#ι·|P'| ≤ |P|`），子调用输入只是 `F` 支持但不在 `F` 里的边；一条弦两端点不保证覆盖 `P'` 的每个顶点——`Gadm8` 反例正是 `P' = {0,2}` 里没有子边可覆盖的顶点。把 `kidV` 改为逐子调用的端点在模型中不可行：`hshrink`（`4·Σ|kidV| ≤ |P|`）依赖门户的四倍收缩。**复核**：494 端点不变（`hAdmPres` 仍作输入）；479 `Adm` 语义不变；490 `exDL_pres` 不受影响。**记账**：模块 452→453，行数 90436→90653（+217），审计 4220→4229（+9）。**边界（诚实）**：①只判可推出性与可满足性，不改 `ofClass` 模型；②`hAdmPres` 在逐实例层面仍是输入——论文 Algorithm 2 每次调用先删孤立点，删点这一步本身未模型化；③义务 4 不动。结论：**可信，未确认**。

**第四百九十七批（按层索引的递归——层级计数推导的结构层）**。494 把 `hdisp` 从两条层级计数推出，但计数本身是输入；487 机检「实例自身的 `tOf` 等式版」不可满足，根因是**模型索引**：`Strategy` 只按实例 `(P, E₀)` 索引，论文按**层**索引（第 `d` 层每个调用以 `t_d = γ(d+1)³` 轮运行，与实例别处出现的深度无关）。新模块 **`S4LevelIndexed.lean`（192 行）** 给出结构层：**`StrategyL`**——`(d : ℕ) → (P) → (E₀) → Sigma N, CallOut G (Fin N)`，附 `Wf`／`Strict`／`Leaf` 的逐层版（`d` 全称量化）；**`Level.nextL`／`Level.subchainL`**——从 `(P, E₀)` 在全局层 `d0` 出发的子树各级，第 `k` 级用 `SL (d0 + k)`；**`Step.subchainL_step`**——相邻级是递归步（`Step.ofCalls`，对调用族无策略假设）；**`LevelChain`** 的 `verts`／`edges` 已对任意 `L : ℕ → Level` 成立，本批补 `subchainL` 版的根值（`subchainL_zero` 为 `rfl`）、次层边等式（`subchainL_edges_succ`）与 `subchainL_edges_le_card`。

**复核**：494 表面不变（计数推导在下一批）；487 判决不变。**记账**：模块 453→454，行数 90653→90845（+192），审计 4229→4235（+6）。**边界（诚实）**：①只给结构层；②`subchainL` 与 494 的平坦 `Level.chain` 不互相蕴含（平坦链无法表达「同一实例在不同深度用不同 `t`」，这正是 487 空真的来源）；③`StrategyL.Wf` 是逐层全称，非全局打包；④义务 4 不动。结论：**可信，未确认**。

**第四百九十八批（层级计数的推导——`herrU`／`hrounds` 不再是前提）**。本批把两条层级计数**推出**（层级索引的表述；494 的平坦端点本身体不改写，见边界②）：它们从该层自己的 `t_d = 128(d+1)³` 上的论文 §3.5 证据（`EvidenceOpt`，443 批的 ⊥ 忠实层；初稿用 `EvidenceOn`，其 `hne`／`[Nonempty E]` 表面在 343 批已被机检为带边实例上不可满足，收尾时整批改用 `EvidenceOpt`）与 p. 24 输入数据（`KidBound`）得出。新模块 **`S4LevelIndexedCounts.lean`（627 行）**：**`Td d = 128·(d+1)³`**（`γ = 128` 的整数值；`Td_cast`／`Td_pos`／`Td_two_le`）；**`compatCallL`／`SLI`**——局部族（只在 `EndsIn` 实例上有定义）叶化成按层索引的 `StrategyL`，`EndsIn` 实例用该层 lite 调用（`roundData.toCall` 经 `Fin (t²·1)` 重编号）、其余用 `rejectCall`（`SLI_wf`／`SLI_eq_lite`）；**`subchainL_endsIn`**——孩子留在 `EndsIn` 里（门户几何的显式输入 `hendsPres`）；**`U_le_level`**——逐实例 §3.5 `|U_a| ≤ 10t_k²√(m_an_a) + 4m_a/t_k`（`EvidenceOpt.card_U_le_number_bound`，输入 `hEv : EvidenceOpt`／`hagree`；表面里没有 `hne`／`[Nonempty E]`）；**`kid_level_of`**——逐实例 §3.6 输入计数经 `input_poly_of_nat` 化成 `A(k+1)²¹n_a`，`A = 2·128² + 128 + 64·128⁷`；**`err_level`／`in_level`**——逐层聚合（`Level.errors_le_coef`，`K = 10`；`Level.inputs_le_coef`），即两条层级计数的层级形状；**`display_levelIndexed_root`**——根调用 display 由计数推出（`display_of_callout_poly_coef`，常数恰为 `displayC 128`）；**`subchainL_edges_succ_zero`**——`subchainL_edges_succ` 的 `d0 = 0` 变体（索引写 `k` 而非 `0+k`；`(SLI SL (0+k) …)` 在改写下降价爆炸，故在抽象 `SL` 上证一次、实例化廉价——本批唯一的 Lean 工程陷阱，已写入头注与陷阱记忆）；**`subchainL_edges_step`**——层边总数一步递推 `m_{k+1} ≤ 10t_k²√(m_kn_k) + 4m_k/t_k + (2t_k²+t_k+64t_k⁷)n_k`；**`theorem_4_1_levelIndexed`**——线性收尾 `∃ c' ≥ 0, ∀ Adm 实例, kn·Σ_d (n_d+m_d) ≤ c'·|E₀|`（`level_work_poly`，`c' = kn·(4/3)(3+Rcon)`，`Rcon = 10·128²·40000·√2 + 2·(64·128⁷·(202²¹·2) + 2·40000·128² + 40000·128)`），逐层假设置换为 `hEv`（`EvidenceOpt`）／`hagree`／`hKB`／`hendsPres`。

**复核**：494 的 `hdisp_of_levelCounts` 前置计数现在有层级版本的机检推导（其余输入不变）；487 的 `htd` 判决与新面无关（`t` 写在调用点深度上，正是论文 `t_d` 的原形）；479 `Adm` 语义不变；493／495／496 见证不受影响。**记账**：模块 454→455（`DLMST.lean` 加 4 行导入），行数 90845→91472（+627；初稿 638 行、`EvidenceOn` 表面，收尾改 `EvidenceOpt` 时删 11 行注释），审计 4235→4252（+17），`_ax.log` 4268→4320 行，`UMB_RC=0`、`AX_RC=0`、0 `sorryAx`，17 条新增审计条目全部只依赖 {propext, Classical.choice, Quot.sound}（全库 4214 条 depends + 38 条 axiom-free）。**边界（诚实）**：①`hendsPres` 是新输入（论文 §3.4 门户几何：孩子的边两端仍在门户集里），与 493 未见证的 `hlift` 同类，本批不推导；②只做根的 display——逐实例子树 display（`treeCost` 潜函数路线所需）在子树局部层号与全局层号不一致处需要「同一实例在更深 `t` 上的计数」，那不是 §3.5 的结论，仍留 494 表面（第五百零一批已补任意起点深度的子树 display，常数随深度增长并以图规模封顶）；③`hEv`（`EvidenceOpt`）／`hagree`／`hKB` 是论文 §3.5／p. 24 原始数据，未被替换；④义务 4 不动。结论：**可信，未确认**。
**第四百九十九批（`hendsPres` 的边界——门户几何推不出孩子端点闭合，但可满足）**。498 的层级计数面留下几何输入 `hendsPres`：`EndsIn` 实例的每个孩子 `(kidV, kidE)` 仍端点闭合。新模块 **`S4EndsPresGap.lean`（280 行）** 在 `RoundData → ofClass` 层判定两侧：**不可推出**（`hendsPres_not_derivable`）——`kidV i ≡ P'` 是各子调用**共享**的门户集（`RoundData.toCall` 就是 `ofClass P E₀ F P' cls`），派发边的端点不受 `P'` 约束（`ofClass` 对 `cls e = some i` 只要求 `e ∉ F` 且 `e ∉ U(F)`）；同一 `Gadm8`（八顶点九边，路 `0—…—7` 加弦 `7:(0,1)`、`8:(1,2)`）取 `F = {0,1}`、`P' = {0}`、唯一子调用的输入边集为 `univ`：根 `EndsIn univ univ` 成立（`RD8b_F`），被派发的弦 `7:(0,1)` 使孩子 `kidV = {0}` 不含端点 `1`（`RD8b_kidE_sub`）；**可满足**（`hendsPres_satisfiable`）——同一图取 `P' = {1,2}`、唯一子调用输入只含弦 `8:(1,2)`（门户预算恰紧 `4·1·2 = 8 = |P|`），孩子 `EndsIn {1,2} {8}` 成立且 `kidE` 非空。

**数学原因**：`kidV` 是共享门户集（论文 §3.1 门户预算 `4·#ι·|P'| ≤ |P|`），子调用输入只是 `F` 支持（或干脆全部）输入边；一条派发边的端点是门户的某两个，不保证落在 `P'` 里。把 `kidV` 改成逐子调用的端点集在模型中不可行：`hshrink`（`4·Σ|kidV| ≤ |P|`）依赖门户的四倍收缩。故 `hendsPres` 与 493 的 `hlift` 同类，是**门户几何输入**，只能逐实例假定。**复核**：498 端点不变（`hendsPres` 仍作输入）；496 的 `hAdmPres` 判决是同类结论（共享 `P'` 不保证覆盖）；494／495 见证不受影响。**记账**：模块 455→456，行数 91472→91752（+280），审计 4252→4256（+4），0 `sorryAx`。**边界（诚实）**：①只判可推出性与可满足性，不改 `RoundData`／`ofClass` 模型；②`hendsPres` 在逐实例层面仍是**输入**——论文 §3.4 的压缩式递归正是保证端点闭合的那一步，该步本身未在此模型化；③义务 4 不动。结论：**可信，未确认**。

**第五百批（`spk` 的 `k ≥ 2` 见证——选择集两个候选、`min'` 取轻者）**。495 在 `historyOpt` 层见证了 `spk`，但辐条选取只用**单元素**选择集（`min'` 无事可做）；本批消掉该边界。新模块 **`S4SpokeSomeGen.lean`（351 行）**：**`G6`**——四顶点六边（路 `0—1—2—3` 为边 `0,1,2`，加弦 `3:(0,2)`、`4:(1,3)`、`5:(0,3)`）；**`spkLiteG`**——`t = 3`，槽 `e ↦ ⟨e⟩`（每边独占一轮），`B ≡ univ`，`quota = 1`；**`F_spkLiteG : roundData.F = {0,1,2}`**——三轮接受（`sc_spkLiteG_lt`／`sc_spkLiteG_ge`，`¬Conn` 由 `not_conn_G6_zero_one`／`not_conn_G6_two_three` 等机检）、三轮拒绝（`conn_of_joins`）；**`repsAt_G6_zero = {3,5}`**——顶点 `0` 有**两条**可采纳、`other` 不同的入射边（`other 0 3 = 2`、`other 0 5 = 3`；`Bv_G6_*`／`repsAt_G6_*` 逐顶点给出），顶点 `3` 同样 `{4,5}`；**`selAt_G6_zero_two : selAt … 2 0 = {3,5}`**——`k = 2` 时选择集**确实**有两个候选（通用引理 `selAt_eq_of_card_le`：`k ≥ |reps|` 时取全集；`selAt_G6_*_two`／`selAt_G6_zero_card` 逐点读数）；`min'_G6_pair`／`min'_G6_pair45` 机检 `min'` 取较轻者，`spokeOfOpt_G6` 得四顶点辐条仍是被强制的 `0↦3`、`1↦4`、`2↦3`、`3↦4`；**`spk_of_spkLiteG`**——`spk` 对**每条** `e ∈ E₀`（含新增弦 `5`）成立，`hbB`（`B ≡ univ`）同时成立，`spkLiteG_spoke` 是 `spk` 分量的直接读数。

**复核**：495 的 `G5` 见证不变（`G6` 是在其上加一条弦）；493 的子调用数据见证不变；`spokeOfOpt` 语义不变。**记账**：模块 456→457，行数 91752→92103（+351），审计 4256→4288（+32），0 `sorryAx`。**边界（诚实）**：①本见证仍是 `t = 3` 的小实例；`k ≥ 2` 的含义是选择集规模 `≥ 2`（此处恰 `2`），不是一般配额；②`spk` 只被证**可满足**，不证对每个驱动成立；③其余批次数据面与义务 4 不动。结论：**可信，未确认**。

**第五百零一批（任意深度子树的 display——`t_d = 128(d+1)³` 的深度依赖被显式化）**。498 的 `display_levelIndexed_root` 只处理**根**（全局层 `d0 = 0`）；本批给任意起点深度 `d0` 的逐调用 display：`Σ_i |kidE i| ≤ |E₀|/8 + displayCd d0·√(|E₀||P|)`。新模块 **`S4LevelIndexedDeep.lean`（616 行）**：**双尺度 §3.6 层和**（`errors_levels_poly_coef_two`／`hrest_of_levels_poly_coef_two`／`display_of_callout_poly_coef_two`，`√` 项用 `γ`、`4m/t` 项用独立 `γm`；收束走 `lemma12_bound_extra`，取 `γ := 128`、`K' := (Td d0/128)²·(80000·10)`，因 `128²·K' = (Td d0)²·800000`）；**两个尺度的数论**（`Td_mono`／`Td_shift_le`／`Td_le_shift`；单尺度 `herr` 形状不可用——「用 `4m/γ` 打底」被数论否掉：`16m/Td d0 < m/16` 在 `d0 ≥ 1` 已不成立）；**调度侧平移**（`subchainL_endsIn_shift`／`U_le_level_shift`／`kid_level_of_shift`／`err_level_shift`／`in_level_shift`，把 498 的逐层结论整体平移到深度 `d0+k`）；**两个新定理**——`display_level_d0`（任意 `d0`，常数 `displayCd d0 = √2 + (Td d0)²·800000 + √2·(A·(d0+1)²¹·(202²¹·2))`，`A = 2·128²+128+64·128⁷`）与 `display_level_uniform`（**整图统一常数** `displayCd (card V)`，经 `depth_le_card`：链上非空实例 `d0 ≤ |V|`，由 `LevelChain.verts` 的 `4^{-d}` 衰减与 `self_le_four_pow` 得 `4^{d0} ≤ |V|`）；`displayCd_zero : displayCd 0 = displayC 128` 与 498 根常数一致；**诚实发现（深度依赖不可消）**：`displayCd` 关于 `d0` **严格增长**（`displayCd_mono`），故「每个子树同一个常数」在按层索引的计划下**不成立**——正是 487「全局 `htd` 不可满足」的常数侧镜像，能成立的是图规模封顶的统一常数。

**复核**：498 的 `display_levelIndexed_root` 是 `d0 = 0` 的特例；487 判决不变；494 平坦端点不改写；479／490／493／495／496／499／500 见证不受影响。**记账**：模块 457→458（`DLMST.lean` 加一行导入），行数 92103→92719（+616），审计 4288→4305（+17），`_ax.log` 4373 行，`UMB_RC=0`、`AX_RC=0`、0 `sorryAx`，17 条只依赖 {propext, Classical.choice, Quot.sound}（全库 4267 条 depends + 38 条 axiom-free）。**边界（诚实）**：①本批 display 是**按调用位**（`d0` + 实例）的，`DriverLite.tOf` 是**按实例**索引，故给不出 490 `_disp` 端点的逐实例 `hdisp`——剩下的是 487／488 的「实例索引 vs 调用位索引」**包装差**（按调用位重述约 400–800 行，未写），不是分析缺口；②`hEv`（`EvidenceOpt`）／`hagree`／`hKB`／`hendsPres` 仍为输入（499 已机检 `hendsPres` 两侧）；③义务 4 与 `hmono` 不做。结论：**可信，未确认**。

**第五百零二批（`EvidenceOpt` 的具体见证）**。新模块 **`S4EvidenceWitness.lean`（165 行）** 在 493 的 `probeLite`（`G2e`，`P = univ : Finset (Fin 2)`，`E₀ = univ : Finset (Fin 1)`，`t = 2`，`F = {0}`）上造出 `DriverLite.EvidenceOpt`：真偏好即证据——`truthChoice`／`truthChoice_mem`（直接来自 `truth_of_historyOptOn`）、`truthChoice_edge_ok`（`F` 覆盖 `E₀` ⇒ 空真）、`truthChoice_agree`（对**全纤维点**成立，强于所需），封包 `evidenceOptOfSupports`；实例化 `EvidenceOpt.card_U_le_number_bound`（`evidence_probeLite_card_U`）；辅以 `supported_probeLite`、`unsupp_probeLite_eq_empty`、`U_probeLite_eq_empty`、`lostOn_probeLite_le`、`hlost_probeLite`（`8√2+17 ≥ 1` 对 `≤ 1`）、`card_U_probeLite_zero`。**数学原因**：`EvidenceOpt` 的「真」侧字段由真偏好同时满足，`agree` 退化为恒等。**复核**：491／493／499／501 见证不动。**记账**：模块 458→459，行数 92719→92884（+165），审计 4305→4317（+12），`_ax.log` 4385 行，`UMB_RC=0`、`AX_RC=0`、0 `sorryAx`。**边界（诚实）**：这是可满足性见证，不是 §3.5 采样的推导（算法实际 `c` 的执行语义未写，约 100–300 行，不在论文数学层）；其余边界（117 条 `[Nonempty E]`、487／488 包装差）不变；义务 4 与 `hmono` 不做。结论：**可信，未确认**。
