import DLMST.S4BadFor

/-!
# 第四百四十九批：`⊥` 世界的投影规则（`hproj` 由状态推出）

第一百二十五批（`ProjectRule`）把 `StepData.hproj`（「边在其被指派的轮次上偏好 `project`」）由
§3.1 的偏好规则推出：辐条关联、门户相异、辐条不重于边、且边在调用森林里不受支持 ⟹ 必为
`project`——没有估计、没有调度自由度。本批把这条规则搬进 `⊥` 忠实层（`Option` 辐条）：

* `not_prefFindOpt_of_unsupp` —— 状态级：两端辐条都是 `some`、门户相异、辐条不重于 `e`，
  且 `e` 不被 `F` 支持 ⟹ `¬ prefFindOpt`（经 `prefFindOpt_iff_conn_of_bothSpokes`：
  `prefFindOpt` 的「已连通」支恰好就是不支持的反面，`pEOpt ≤ w(e)` 由两条辐条界给出）；
* `DriverLite.pref_project_of_unsuppOpt` —— 记录级：轮森林 `forestUpTo ⊆ D.F` 把「不支持」
  搬到该轮，一致性给出 `pref = actOfOpt`，于是由 `actOfOpt_project` 得 `project`；
* `HistoryOpt.badFor_one` —— `t = 1` 时每个轮次对每条边都是坏轮（与 `History.badFor_one` 逐字同形）。

这是把第四百四十八批的 `hbad` 朝「算法自己的状态」推的第一步；余下的每边层级数据
（`hfroz`／`hret`／`hsub`／`hmsf`／`hlift`／`hσS` 的 `Option` 版，以及 `⊥` 版 Claim 3.6）
仍未写，见文件末的边界说明。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 1. 状态级规则 -/

/-- **投影规则（`Option` 辐条版）**：两端辐条 `some`、门户相异、辐条不重于 `e`，则不受支持的
边不会取 `find`——「`F≤p(e)` 已连通」那条支路恰好就是「受支持」的否定。 -/
theorem not_prefFindOpt_of_unsupp {F : Finset E} {σ : V → Option E} {e a b : E}
    (ha : σ (G.src e) = some a) (hb : σ (G.dst e) = some b)
    (h3 : other G (G.src e) a ≠ other G (G.dst e) b)
    (hwu : G.weight a ≤ G.weight e) (hwv : G.weight b ≤ G.weight e)
    (hnot : ¬ supported G F e) : ¬ prefFindOpt G σ F e := by
  intro h
  have hconn := (prefFindOpt_iff_conn_of_bothSpokes ha hb h3).mp h
  have hpem : pEOpt G σ e = max (G.weight a) (G.weight b) := pEOpt_eq_max ha hb
  refine hnot (Conn.mono ?_ hconn)
  intro x hx
  exact belowLe_mono (by rw [hpem]; exact max_le hwu hwv) hx

/-- 支持在森林扩大下保持（本模块自足的小引理）。 -/
theorem supported_monoOpt {F F' : Finset E} (h : F ⊆ F') {e : E} (hs : supported G F e) :
    supported G F' e :=
  Conn.mono (fun _ hx => Finset.mem_filter.mpr
    ⟨h (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩) hs

/-! ## 2. 记录级规则（`DriverLite` 的表史在边自己轮次上的动作） -/

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **表史在 `e` 自己轮次上的动作是 `project`，由状态推出。** 轮森林是 `forestUpTo`，它含于调用
森林 `D.F`，故「`D.F` 不支持」蕴含该轮不支持；一致性把记录变成 `actOfOpt`，投影规则随即给出
`project`。 -/
theorem pref_project_of_unsuppOpt (R : DriverLite G P E₀ t) {e a b : E}
    (ha : R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 (G.src e) = some a)
    (hb : R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 (G.dst e) = some b)
    (h3 : other G (G.src e) a ≠ other G (G.dst e) b)
    (hwu : G.weight a ≤ G.weight e) (hwv : G.weight b ≤ G.weight e)
    (hnot : ¬ supported G R.roundData.F e) :
    R.historyOpt.pref e (R.schedOpt e).1 (R.schedOpt e).2 = Pref.project := by
  have hround : ¬ supported G (R.historyOpt.forest (R.schedOpt e).1 (R.schedOpt e).2) e := by
    intro hs
    refine hnot (supported_monoOpt ?_ hs)
    show forestUpTo R.roundData ((R.schedOpt e).1, (R.schedOpt e).2) ⊆ R.roundData.F
    exact forestUpTo_sub R.roundData _
  rw [R.historyOpt_consistent e (R.schedOpt e).1 (R.schedOpt e).2]
  exact actOfOpt_project (not_prefFindOpt_of_unsupp ha hb h3 hwu hwv hround)

end DriverLite

/-! ## 3. `t = 1` 的坍塌（`Option` 史版） -/

namespace HistoryOpt

/-- **单轮调用上每个轮次对每条边都是坏轮**：`badProject`／`badFind` 的全称尾巴在 `Fin 1` 上没有实例。 -/
theorem badFor_one (H : HistoryOpt V E 1) (e : E) (p : Fin 1 × Fin 1) : H.badFor e p := by
  obtain ⟨b, i⟩ := p
  have hb : b = 0 := Fin.ext (Nat.lt_one_iff.mp b.isLt)
  have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  rw [hb, hi]
  have hlt : ∀ j : Fin 1, ¬ ((0 : Fin 1) < j) := by
    intro j
    have h' : ¬ ((0 : ℕ) < (j : ℕ)) := by
      rw [Nat.lt_one_iff.mp j.isLt]
      exact Nat.lt_irrefl 0
    exact h'
  unfold HistoryOpt.badFor bad badProject badFind
  cases H.pref e 0 0 with
  | find => exact Or.inr ⟨rfl, fun c hc => absurd hc (hlt c)⟩
  | project => exact Or.inl ⟨rfl, fun j hj => absurd hj (hlt j)⟩

end HistoryOpt

end DLMST
