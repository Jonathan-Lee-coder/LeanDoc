/-
DriverGeneralT.lean —— 第 214 批：逐 `T` 孩子证书在真实驱动上的非空实例化（`callGG`）

第 213 批在 `DriverCall` 层把辐条界收紧到子方 MSF `T`；但此前该接口在驱动上没有任何
实例化（第 212 批只在抽象的 `StepData` 层给了一般分支见证）。本批在第 134 批的真实驱动
`GeneralWitness.callGG`（4 顶点、7 边，批次恒 `{4,5,6}`、配额 2、辐条 `σGG`）上把
`StepData.ofChildObligationsT` 的每一项前提逐条兑现：

* 子实例 `S = {0,1,3,4,5,6} = F ∪ B`，孩子森林 `F₁ = {0,1,3}`（`isMSFOf_F1`，第 134 批）；
* 门户图 `portalGraph GG σGG` 在 `S` 上的 MSF 取 `T = {0}`（最轻平行边 `w = 1`）：
  `hT0GG`（森林 + 张成 + 最小性；最小性由「非自环边权 ≥ 1」收口）；
* 阈值 `w(2) = 50` 上门户 `2`、`3` 经边 `0`（`w = 1`）连通：`hconnGG`；
* 逐 `T` 辐条界 `hspT0GG`（`σGG 2 = σGG 3 = 4`，`w = 10 ≤ 50`）；
* 对照项 `hspokeS_fails_GG`：全 `S` 辐条界在该驱动上**为假**（`f = 5` 的端点 `0` 的辐条
  是 `5` 本身，`w = 200 > 50`）——第 213 批的削弱在此真实驱动上确有必要。

于是 `stepGGT : StepData` 由 `ofChildObligationsT` 组装（`es`／`hlift` 由 `T` 的证书经
`liftsLe_of_childConnT` 导出，`es ⊆ T` 由 `stepGGT_es_sub` 机检），并在未支持边 `2` 上
非空真地给出 `badFor`（`stepGGT_badFor`，与第 134 批 `callGG_badFor` 同一结论、不同推导）。

诚实边界：`hconn`（子实例阈值连通）与 `hmsf`（父方孩子森林是 MSF）在本文件里都是**证明**，
不是新前提——但它们是针对这一个见证的证明；一般实例上「子调用返回」的产出过程仍未建模
（B1 其余）；B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.ChildRouteT
import DLMST.DriverGeneral

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open Classical
open DriverGeneral

noncomputable section

namespace DriverGeneral

/-! ## 门户图上的孩子 MSF：`T = {0}` -/

/-- 门户图里边 `0` 是 `3 → 2`。 -/
theorem pgGG_zero : (portalGraph GG σGG).src (0 : Fin 7) = 3 ∧
    (portalGraph GG σGG).dst (0 : Fin 7) = 2 := by
  constructor <;> decide

/-- `{0}` 是门户图的森林。 -/
theorem forest_T0 : IsForest (portalGraph GG σGG) ({0} : Finset (Fin 7)) :=
  IsForest.add IsForest.empty
    (by
      have h := pgGG_zero
      rw [h.1, h.2]
      decide)
    (by
      intro h
      have h' := conn_empty_eq (G := portalGraph GG σGG) h
      have hz := pgGG_zero
      rw [hz.1, hz.2] at h'
      exact absurd h' (by decide))

/-- `{0}` 在门户图上张成 `S`：所有非自环边都连 `2–3`，自环边（`f = 1`）前提为空。 -/
theorem span_T0 : ∀ e ∈ ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)),
    (portalGraph GG σGG).src e ≠ (portalGraph GG σGG).dst e →
    Conn (portalGraph GG σGG) ({0} : Finset (Fin 7))
      ((portalGraph GG σGG).src e) ((portalGraph GG σGG).dst e) := by
  intro e he hne
  have h0 : (0 : Fin 7) ∈ ({0} : Finset (Fin 7)) := by decide
  fin_cases e
  · change Conn (portalGraph GG σGG) ({0} : Finset (Fin 7)) 3 2
    exact Conn.step 0 h0
  · exfalso
    change ((3 : Fin 4) ≠ (3 : Fin 4)) at hne
    exact absurd rfl hne
  · exact absurd he (by decide)
  · change Conn (portalGraph GG σGG) ({0} : Finset (Fin 7)) 2 3
    exact (Conn.step 0 h0).symm
  · change Conn (portalGraph GG σGG) ({0} : Finset (Fin 7)) 3 2
    exact Conn.step 0 h0
  · change Conn (portalGraph GG σGG) ({0} : Finset (Fin 7)) 2 3
    exact (Conn.step 0 h0).symm
  · change Conn (portalGraph GG σGG) ({0} : Finset (Fin 7)) 3 2
    exact Conn.step 0 h0

/-- **`T = {0}` 的最小性**：任何生成森林含一条非自环边（否则只能全用自环 `1`，连接不到
`2`），而非自环边权都 `≥ 1 = w(0)`。 -/
theorem min_T0 : ∀ T', IsSpanningForestOf (portalGraph GG σGG)
    ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)) T' →
    wsum (portalGraph GG σGG) ({0} : Finset (Fin 7)) ≤ wsum (portalGraph GG σGG) T' := by
  intro T' hT'
  obtain ⟨hT'f, hT'S, hT'sp⟩ := hT'
  have hc23 : Conn (portalGraph GG σGG) T' (2 : Fin 4) (3 : Fin 4) := by
    have h := hT'sp (3 : Fin 7) (by decide) (by
      change ((2 : Fin 4) ≠ (3 : Fin 4))
      decide)
    change Conn (portalGraph GG σGG) T' 2 3 at h
    exact h
  have hex : ∃ e ∈ T', e ≠ (1 : Fin 7) := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    have hsub : T' ⊆ ({1} : Finset (Fin 7)) := by
      intro x hx
      rw [Finset.mem_singleton]
      exact h x hx
    have hloop : ∀ e ∈ T', (portalGraph GG σGG).src e = (3 : Fin 4) ∧
        (portalGraph GG σGG).dst e = (3 : Fin 4) := by
      intro e he
      have h1 : e = (1 : Fin 7) := Finset.mem_singleton.mp (hsub he)
      subst h1
      constructor <;> decide
    have hP : ∀ e ∈ T', ((portalGraph GG σGG).src e ∈ (Finset.univ.erase (2 : Fin 4)) ↔
        (portalGraph GG σGG).dst e ∈ (Finset.univ.erase (2 : Fin 4))) := by
      intro e he
      obtain ⟨hs, hd⟩ := hloop e he
      rw [hs, hd]
    have hmem : (2 : Fin 4) ∉ Finset.univ.erase (2 : Fin 4) := by simp
    have h3 : (3 : Fin 4) ∈ Finset.univ.erase (2 : Fin 4) := by simp
    exact hmem ((conn_iff_mem hP hc23).mpr h3)
  obtain ⟨e, heT, he1⟩ := hex
  have hwge : (1 : ℝ) ≤ GG.weight e := by
    have heS : e ∈ ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)) := hT'S heT
    fin_cases e <;>
      (simp_all [w_zero, w_one, w_two, w_three, w_four, w_five, w_six] <;> norm_num)
  have hnonneg : ∀ x ∈ T', (0 : ℝ) ≤ GG.weight x := by
    intro x hx
    have hxS := hT'S hx
    fin_cases x <;>
      (simp_all [w_zero, w_one, w_two, w_three, w_four, w_five, w_six] <;> norm_num)
  have hle : GG.weight e ≤ wsum GG T' := by
    show GG.weight e ≤ T'.sum GG.weight
    exact Finset.single_le_sum hnonneg heT
  have h0val : wsum (portalGraph GG σGG) ({0} : Finset (Fin 7)) = 1 := by
    show (({0} : Finset (Fin 7)).sum (portalGraph GG σGG).weight) = 1
    rw [Finset.sum_singleton]
    exact w_zero
  have hT'val : wsum (portalGraph GG σGG) T' = wsum GG T' := rfl
  rw [h0val, hT'val]
  linarith

/-- **`T = {0}` 是门户图在 `S` 上的 MSF。** -/
theorem hT0GG : IsMSFOf (portalGraph GG σGG) ({0, 1, 3, 4, 5, 6} : Finset (Fin 7))
    ({0} : Finset (Fin 7)) :=
  ⟨⟨forest_T0, by decide, span_T0⟩, min_T0⟩

/-! ## 阈值连通与逐 `T` 辐条界 -/

/-- 阈值 `w(2) = 50` 上的门户边只剩 `{0, 4}`；端口 `2`、`3` 经边 `0`（`w = 1`）连通。 -/
theorem hconnGG : Conn (portalGraph GG σGG)
    (({0, 1, 3, 4, 5, 6} : Finset (Fin 7)).filter
      fun f => GG.weight f ≤ GG.weight (2 : Fin 7))
    (portal GG σGG (GG.src (2 : Fin 7))) (portal GG σGG (GG.dst (2 : Fin 7))) := by
  rw [src_two, dst_two, portal_0, portal_1]
  have hmem : (0 : Fin 7) ∈ ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)).filter
      (fun f => GG.weight f ≤ GG.weight (2 : Fin 7)) := by
    rw [Finset.mem_filter]
    exact ⟨by decide, by rw [w_zero, w_two]; norm_num⟩
  have hstep : Conn (portalGraph GG σGG)
      (({0, 1, 3, 4, 5, 6} : Finset (Fin 7)).filter
        fun f => GG.weight f ≤ GG.weight (2 : Fin 7)) 3 2 := by
    have h := Conn.step (G := portalGraph GG σGG) (0 : Fin 7) hmem
    change Conn (portalGraph GG σGG)
      (({0, 1, 3, 4, 5, 6} : Finset (Fin 7)).filter
        fun f => GG.weight f ≤ GG.weight (2 : Fin 7)) 3 2 at h
    exact h
  exact hstep.symm

/-- 逐 `T` 辐条界：`T = {0}` 两端的辐条都是 `4`（`w = 10 ≤ 50 = w(2)`）。 -/
theorem hspT0GG : ∀ f ∈ ({0} : Finset (Fin 7)),
    GG.weight (σGG (GG.src f)) ≤ GG.weight (2 : Fin 7) ∧
    GG.weight (σGG (GG.dst f)) ≤ GG.weight (2 : Fin 7) := by
  intro f hf
  have hf0 : f = (0 : Fin 7) := Finset.mem_singleton.mp hf
  subst hf0
  constructor
  · rw [src_zero, σGG_2, w_four, w_two]
    norm_num
  · rw [dst_zero, σGG_3, w_four, w_two]
    norm_num

/-- `σGG` 的取值都在 `S` 内。 -/
theorem hσS0 : ∀ x : Fin 4, σGG x ∈ ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)) := by
  intro x
  fin_cases x <;> decide

/-- **对照项：全 `S` 辐条界在该驱动上为假**——`f = 5` 的端点 `0` 的辐条是 `5` 本身
（`w = 200 > 50`），故第 213 批收紧到 `T` 是必需的。 -/
theorem hspokeS_fails_GG :
    ¬ (∀ f ∈ ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)),
        GG.weight (σGG (GG.src f)) ≤ GG.weight (2 : Fin 7) ∧
        GG.weight (σGG (GG.dst f)) ≤ GG.weight (2 : Fin 7)) := by
  intro h
  have h5 := (h 5 (by decide)).1
  rw [src_five, σGG_0, w_five, w_two] at h5
  norm_num at h5

/-! ## 驱动版本：`R.history.spoke (sched 2)` 口径 -/

/-- `hT0GG` 换成驱动辐条口径。 -/
theorem hT0S : IsMSFOf
    (portalGraph GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2))
    ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)) ({0} : Finset (Fin 7)) := by
  rw [callGG_sched_two, callGG_spoke_eq]
  exact hT0GG

/-- `hconnGG` 换成驱动辐条口径。 -/
theorem hconnS : Conn
    (portalGraph GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2))
    (({0, 1, 3, 4, 5, 6} : Finset (Fin 7)).filter
      fun f => GG.weight f ≤ GG.weight (2 : Fin 7))
    (portal GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2) (GG.src (2 : Fin 7)))
    (portal GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2) (GG.dst (2 : Fin 7))) := by
  rw [callGG_sched_two, callGG_spoke_eq]
  exact hconnGG

/-- 逐 `T` 辐条界的驱动口径。 -/
theorem hspTS : ∀ f ∈ ({0} : Finset (Fin 7)),
    GG.weight (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2 (GG.src f)) ≤ GG.weight (2 : Fin 7) ∧
    GG.weight (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2 (GG.dst f)) ≤ GG.weight (2 : Fin 7) := by
  intro f hf
  rw [callGG_sched_two, callGG_spoke_eq]
  exact hspT0GG f hf

/-- 辐条归属的驱动口径。 -/
theorem hσSS : ∀ x, callGG.history.spoke (callGG.sched (2 : Fin 7)).1
    (callGG.sched (2 : Fin 7)).2 x ∈ ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)) := by
  intro x
  rw [callGG_sched_two, callGG_spoke_eq]
  exact hσS0 x

/-! ## 组装 -/

/-- **真实驱动上的逐 `T` `StepData`**：所有字段由 `callGG` 的数据或本文件的证书供给，
`es`／`hlift` 经 `liftsLe_of_childConnT` 从 `T = {0}` 的证书导出。 -/
noncomputable def stepGGT : StepData (G := GG) callGG.history (2 : Fin 7)
    callGG.roundData.F ({0, 1, 3} : Finset (Fin 7)) (0 : Fin 4) (2 : Fin 4) :=
  DriverCall.StepData.ofChildObligationsT (R := callGG) (e := (2 : Fin 7))
    (F := callGG.roundData.F) (F₁ := ({0, 1, 3} : Finset (Fin 7)))
    (fun _ _ _ => rfl) callGG_pref_two
    (by
      intro i hi
      rw [callGG_sched_two] at hi ⊢
      have hi2 : (2 : ℕ) + 1 ≤ (i : ℕ) := hi
      have hi3 : 3 ≤ (i : ℕ) := by omega
      rw [forest_ge hi3])
    (by
      intro x hx
      rw [DriverCall.roundData_F, callGG_sc, show (4 : ℕ) ^ 2 = 16 from rfl,
        preF_sixteen]
      exact hx)
    {0, 1, 3, 4, 5, 6} isMSFOf_F1 {0} hT0S hconnS hspTS hσSS

/-- 导出链的边都落在 `T = {0}` 内。 -/
theorem stepGGT_es_sub : ∀ f ∈ stepGGT.es, f ∈ ({0} : Finset (Fin 7)) := by
  have hspec := Classical.choose_spec
    (liftsLe_of_childConnT (θ := GG.weight (2 : Fin 7)) hT0S hconnS
      (fun f hf => ⟨hσSS _, (hspTS f hf).1, hσSS _, (hspTS f hf).2⟩))
  exact fun f hf => hspec.1 f hf

/-- **非空真**：第 213 批组装出的 `StepData` 在 `callGG` 的未支持边 `2` 上给出坏轮。 -/
theorem stepGGT_badFor :
    callGG.history.badFor (2 : Fin 7) (callGG.sched (2 : Fin 7)) :=
  stepGGT.badFor callGG_not_supported

end DriverGeneral

end

end DLMST