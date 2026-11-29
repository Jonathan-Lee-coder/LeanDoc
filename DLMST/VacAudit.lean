/-
# 空真审计（第一百三十二批）

把此前**作为前提使用、后来被判为空真**的条件族逐条机检。每个族给出一个可复用的
verdict 定理，结论一律是 `False`（前提不相容）或「结论分支为空」（`¬supported` 不可达）。

本批覆盖：

1. §3.6 的 126／127／128 三族封装（几何化 / 下一轮森林 / 选择集）：
   在**它们各自的前提语言**下，实例边的 `¬supported` 不可达。第 129 批逐边用的是
   `hsel` 版本；本批直接对齐封装的 `hwu`／`hwv`、`F₁`／`nextForest`、`hsel` 三种前提。
   附带的 `_all_supported` 表明前提把 `U` 清空，因而 `edge_ok` 结论空真、计数界平凡。
2. §4 的无界激活族：`contractDisplay`／`contractDisplay_log` 的前提与
   `activated_false_of_pos` 冲突（`Main.lean` 已对其余三条给出 companion，本批补齐这两条）。
   **第 243 批**：这两条被判空真的定理连同 `mst_main*`、`tower_sound(_small…)`、`treeOfBd*`
   等已全部**废除**，本批的判决定理保留。

不在本批（已有专条，见 README 审计表）：
* `mst_main`／`mst_main_weight`／`mst_main_log`／`mst_main_root_conn`：`Main.lean` 的
  `towerInputs_false`／`mst_main_log_hypotheses_false`／`mst_main_root_conn_hypotheses_false`；
* `hshr`：`LinearTime.hshr_refuted`／`hshr_refuted_stop`（8 顶点 17 边实例）；
* 见证实例上的 `edge_ok`：`WitnessSupported.badFor_vacuous`；
* 被推出而不再作前提的字段：`hchild`（124）、`hσS`（126）、`hret`／`hsub`（127）、
  `hU`／`hrnd`（114）。

未决、**不能**记为空真：`StepData` 的子返回字段 `hmsf`／`hlift` 在一般（`pE > w(e)`）
分支上的可满足性——第 131 批只演示了返回连接足够，没有给出完整 `StepData` 的实例。
-/
import DLMST.LightVacuous
import DLMST.Main

namespace DLMST
open Classical
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **126 族的单边判据**：辐条不重于 `e`（`hwu`／`hwv`）＋子实例 MSF 经提升路径连上投影
＋辐条在子实例内 ⟹ `e` 被支持。与第 129 批相比只把 `hsel` 换成封装用的权重不等式。 -/
theorem supported_of_geomObligations (R : DriverCall G P E₀ t) {e : E}
    (hwu : G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src e)) ≤ G.weight e)
    (hwv : G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst e)) ≤ G.weight e)
    (F₁ : Finset E) (hsub : F₁ ⊆ R.roundData.F) (S : Finset E)
    (hBS : R.B (R.sched e).1 (R.sched e).2 ⊆ S) (es : List E)
    (hmsf : IsMSFOf G S F₁)
    (hlift : LiftsLe G (R.history.spoke (R.sched e).1 (R.sched e).2) S (G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e)) es
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))) :
    supported G R.roundData.F e := by
  have hsp : ∀ x, incident G x (R.history.spoke (R.sched e).1 (R.sched e).2 x) :=
    R.history_spoke_incident (R.sched e).1 (R.sched e).2
  have hσS : ∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S :=
    fun x => R.history_spoke_mem_of_batch hBS x
  have hp : pE G (R.history.spoke (R.sched e).1 (R.sched e).2) e ≤ G.weight e :=
    max_le hwu hwv
  have hconn := claim_3_6_supported hmsf hsp hlift hσS hp
  exact hconn.mono (belowLe_subset hsub _)

/-- **126 族的空真性**：同一组前提加上「`e` 不被支持」即矛盾。`badFor_of_geomObligations`
的 `¬supported` 分支不可达，其结论空真。 -/
theorem geomObligations_unsupp_false (R : DriverCall G P E₀ t) {e : E}
    (hwu : G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src e)) ≤ G.weight e)
    (hwv : G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst e)) ≤ G.weight e)
    (F₁ : Finset E) (hsub : F₁ ⊆ R.roundData.F) (S : Finset E)
    (hBS : R.B (R.sched e).1 (R.sched e).2 ⊆ S) (es : List E)
    (hmsf : IsMSFOf G S F₁)
    (hlift : LiftsLe G (R.history.spoke (R.sched e).1 (R.sched e).2) S (G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e)) es
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hnot : ¬ supported G R.roundData.F e) : False :=
  hnot (R.supported_of_geomObligations hwu hwv F₁ hsub S hBS es hmsf hlift)

/-- **126 族前提让 `U` 清空**：按封装自己的 `∀ e ∈ E₀` 前提，每条实例边都被支持。因此该族
的 `edge_ok` 结论空真，计数界也取空集。`hret` 在其中完全不必要。 -/
theorem geomObligations_all_supported (R : DriverCall G P E₀ t)
    (hwu : ∀ e ∈ E₀,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src e)) ≤ G.weight e)
    (hwv : ∀ e ∈ E₀,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst e)) ≤ G.weight e)
    (F₁ : E → Finset E) (hsub : ∀ e ∈ E₀, F₁ e ⊆ R.roundData.F)
    (S : E → Finset E) (hBS : ∀ e ∈ E₀, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (es : E → List E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hlift : ∀ e ∈ E₀, LiftsLe G (R.history.spoke (R.sched e).1 (R.sched e).2) (S e)
      (G.weight e) (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e)) (es e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))) :
    ∀ e ∈ E₀, supported G R.roundData.F e :=
  fun e he => R.supported_of_geomObligations (hwu e he) (hwv e he) (F₁ e) (hsub e he)
    (S e) (hBS e he) (es e) (hmsf e he) (hlift e he)

/-- **127 族的空真性**：孩子森林取 `nextForest`，其余前提同 127 的封装。 -/
theorem geomObligations_next_unsupp_false (R : DriverCall G P E₀ t) {e : E}
    (hwu : G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src e)) ≤ G.weight e)
    (hwv : G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst e)) ≤ G.weight e)
    (S : Finset E) (hBS : R.B (R.sched e).1 (R.sched e).2 ⊆ S) (es : List E)
    (hmsf : IsMSFOf G S (nextForest R e))
    (hlift : LiftsLe G (R.history.spoke (R.sched e).1 (R.sched e).2) S (G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e)) es
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hnot : ¬ supported G R.roundData.F e) : False :=
  hnot (R.supported_of_geomObligations hwu hwv (nextForest R e) (R.nextForest_sub e)
    S hBS es hmsf hlift)

/-- **127 族前提让 `U` 清空**（`∀ e ∈ E₀` 形态）。 -/
theorem geomObligations_next_all_supported (R : DriverCall G P E₀ t)
    (hwu : ∀ e ∈ E₀,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src e)) ≤ G.weight e)
    (hwv : ∀ e ∈ E₀,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst e)) ≤ G.weight e)
    (S : E → Finset E) (hBS : ∀ e ∈ E₀, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (es : E → List E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (nextForest R e))
    (hlift : ∀ e ∈ E₀, LiftsLe G (R.history.spoke (R.sched e).1 (R.sched e).2) (S e)
      (G.weight e) (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e)) (es e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))) :
    ∀ e ∈ E₀, supported G R.roundData.F e :=
  fun e he => R.supported_of_geomObligations (hwu e he) (hwv e he) (nextForest R e)
    (R.nextForest_sub e) (S e) (hBS e he) (es e) (hmsf e he) (hlift e he)

/-- **128 族的空真性**：轻辐条条件用选择集成员表述，其余同 128 的封装。 -/
theorem selObligations_unsupp_false (R : DriverCall G P E₀ t) (hw : OrderedByWeight G) {e : E}
    (hselU : e ∈ selAt G (R.B (R.sched e).1 (R.sched e).2)
      (fun f => f ∉ R.roundData.F) R.quota (G.src e))
    (hselV : e ∈ selAt G (R.B (R.sched e).1 (R.sched e).2)
      (fun f => f ∉ R.roundData.F) R.quota (G.dst e))
    (S : Finset E) (hBS : R.B (R.sched e).1 (R.sched e).2 ⊆ S) (es : List E)
    (hmsf : IsMSFOf G S (nextForest R e))
    (hlift : LiftsLe G (R.history.spoke (R.sched e).1 (R.sched e).2) S (G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e)) es
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hnot : ¬ supported G R.roundData.F e) : False :=
  hnot (R.supported_of_geomObligations
    (R.history_spoke_weight_le_of_mem hw hselU)
    (R.history_spoke_weight_le_of_mem hw hselV)
    (nextForest R e) (R.nextForest_sub e) S hBS es hmsf hlift)

/-- **128 族前提让 `U` 清空**（`∀ e ∈ E₀` 形态）。 -/
theorem selObligations_all_supported (R : DriverCall G P E₀ t) (hw : OrderedByWeight G)
    (S : E → Finset E) (hBS : ∀ e ∈ E₀, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (es : E → List E)
    (hselU : ∀ e ∈ E₀,
      e ∈ selAt G (R.B (R.sched e).1 (R.sched e).2)
        (fun f => f ∉ R.roundData.F) R.quota (G.src e))
    (hselV : ∀ e ∈ E₀,
      e ∈ selAt G (R.B (R.sched e).1 (R.sched e).2)
        (fun f => f ∉ R.roundData.F) R.quota (G.dst e))
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (nextForest R e))
    (hlift : ∀ e ∈ E₀, LiftsLe G (R.history.spoke (R.sched e).1 (R.sched e).2) (S e)
      (G.weight e) (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e)) (es e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))) :
    ∀ e ∈ E₀, supported G R.roundData.F e :=
  fun e he => R.supported_of_geomObligations
    (R.history_spoke_weight_le_of_mem hw (hselU e he))
    (R.history_spoke_weight_le_of_mem hw (hselV e he))
    (nextForest R e) (R.nextForest_sub e) (S e) (hBS e he) (es e) (hmsf e he) (hlift e he)

end DriverCall

/-! ## §4 无界激活族：`contractDisplay` 的两条 companion

**第 243 批**：被判空真的 `contractDisplay`／`contractDisplay_log` 本身已从语料中废除；
下面两条判决保留，作为「其前提不相容」的机器记录。 -/

/-- **被废除的 `contractDisplay` 的前提不相容**：与 `Main.mst_main_log_hypotheses_false` 同源，
这里对齐它原来的签名（含深度 `d` 与 `hd`）。 -/
theorem contractDisplay_hypotheses_false {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hact : ∀ (d i : ℕ), i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (d : ℕ) (_hd : P.card ≤ 4 ^ d) : False :=
  activated_false_of_pos hPE hP hact

/-- **被废除的 `contractDisplay_log` 的前提不相容**（同一口径，不含深度参数）。 -/
theorem contractDisplay_log_hypotheses_false {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hact : ∀ (d i : ℕ), i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e) :
    False :=
  activated_false_of_pos hPE hP hact

end DLMST