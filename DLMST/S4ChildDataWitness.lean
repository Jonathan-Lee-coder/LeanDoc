import DLMST.S4KidBoundWitness
import DLMST.DriverHlost
import DLMST.ConnDecide
import DLMST.LightSpan

/-!
# 第四百九十二批：子调用数据包的实例见证——`Gloop` 上的 `F₁`／`S`／`es`

第四百九十／四百九十一批依次机检了具体 `DriverLite` 实例、`hAdmPres` 与 `KB` 在 `Gloop`
上的可满足性。本批补上最后一个列出的建模输入 **子调用数据包**：Theorem 4.1 收尾面
（`DriverHlost.theorem_4_1_driver_ownP_blockSplitCum_sched`）的
`F₁ : ∀ P E₀, E → Finset E`、`hnext`（`F₁ e ⊆ nextForestL`）、`S`、`es`、
`hmsf`（`IsMSFOf G (S e) (F₁ e)`）、`hSB`（批次 ⊆ `S e`）、`hlift`（门户间路径）、
`hliftmem`（路径边 ∈ `S` 且不重于 `e`）——在 `demoLite`（`Gloop`、`P = E₀ = univ`、`t = 2`）
这一具体实例上**同时可满足**：

* `isMSFOf_gloop_empty`——`Gloop` 唯一的边是自环，任何森林都不含自环，故全边集的 MSF 是 `∅`
  （经 `isMSFOf_KK`、`KK_gloop_singleton` 机检：Kruskal 在单环上拒绝该边）；
* `portalOpt_gloop_eq_zero`——`Gloop` 上任何辐条的门户都退回唯一的顶点 `0`
  （自环的另一端即自己），故 `hlift` 的门户两端**重合**，空路径 `Path.nil` 即是见证；
* `exists_childData_demoLite`——取 `F₁ := ∅`、`S := univ`、`es := []`：
  `hnext` 是 `∅ ⊆ ·`，`hmsf` 是上一段（子调用在一个只有自环的实例上返回空森林，语义忠实），
  `hSB` 是 `B ⊆ univ`，`hlift` 是空路径，`hliftmem` 空真。

**边界（诚实）**：①`F₁ = ∅` 是**退化**但忠实的子森林——子实例只有自环，其 MSF 确为空；
非退化的子森林（真边进入子调用、经两层递归返回非空 MSF）需要 `≥ 2` 顶点与真边的具体两层驱动
实例，**未写，约 200–400 行**；②本见证只针对**数据包本身**；收尾面还带 479 空真的 `hnP` 与
487 空真的全局 `htd`，故整条收尾面不能实例化（488／490 的 `_disp_compat` 表面才是可实例化的
收尾，其 `hdisp` 推导链仍是建模输入）；③`hlift` 在本实例上与辐条取值无关（门户恒为 `0`），
辐条非空与否不影响结论；④义务 4 不动。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## 1. `Gloop` 上的 MSF 与门户求值 -/

/-- `[0]` 单边列表按重量有序（`Gloop` 权重恒 `0`，结论是 `0 ≤ 0`）。 -/
theorem sorted_gloop_singleton : Sorted Gloop ([0] : List (Fin 1)) := by
  intro as a bs _ b _
  show Gloop.weight a ≤ Gloop.weight b
  simp [Gloop]

/-- 单环上 Kruskal 拒绝自环：`KK` 输出空集（闭包含起点，`dst = src` 已被连通）。 -/
theorem KK_gloop_singleton : KK Gloop ([0] : List (Fin 1)) ∅ = ∅ := by
  decide

/-- **单环图（`Gloop`）的 MSF 是空集**：唯一的边是自环，任何森林都不含自环。 -/
theorem isMSFOf_gloop_empty :
    IsMSFOf Gloop (Finset.univ : Finset (Fin 1)) ∅ := by
  have h := isMSFOf_KK (G := Gloop) ([0] : List (Fin 1)) sorted_gloop_singleton
  rw [KK_gloop_singleton] at h
  have huniv : ([0] : List (Fin 1)).toFinset = (Finset.univ : Finset (Fin 1)) := by decide
  rwa [huniv] at h

/-- **`Gloop` 上任何辐条的门户都退回顶点本身**（自环的另一端即自己）。 -/
theorem portalOpt_gloop_eq_zero (σ : Fin 1 → Option (Fin 1)) (v : Fin 1) :
    portalOpt Gloop σ v = 0 := by
  cases hv : σ v with
  | none =>
    rw [portalOpt_of_none hv]
    exact Subsingleton.elim v 0
  | some a =>
    rw [portalOpt_of_some hv]
    show other Gloop v a = 0
    by_cases hs : Gloop.src a = v
    · rw [other_src hs]
      show Gloop.dst a = 0
      rfl
    · have hd : Gloop.dst a = v := by
        show (0 : Fin 1) = v
        exact (Subsingleton.elim v 0).symm
      rw [other_dst hd]
      show Gloop.src a = 0
      rfl

namespace DriverLite

/-- **子调用数据包在具体实例上可满足**（`demoLite`：`Gloop`、`P = E₀ = univ`、`t = 2`）：
`F₁ := ∅`（自环图的 MSF 确为空）、`S := univ`、`es := []`（门户两端重合）。 -/
theorem exists_childData_demoLite :
    ∃ (F₁ : Fin 1 → Finset (Fin 1)) (S : Fin 1 → Finset (Fin 1))
      (es : Fin 1 → List (Fin 1)),
      (∀ e ∈ (Finset.univ : Finset (Fin 1)),
        F₁ e ⊆ nextForestL (blockBatch demoLite) e) ∧
      (∀ e ∈ (Finset.univ : Finset (Fin 1)), IsMSFOf Gloop (S e) (F₁ e)) ∧
      (∀ e ∈ (Finset.univ : Finset (Fin 1)), ∀ p : Fin 2 × Fin 2,
        p.1 ≤ ((blockBatch demoLite).schedOpt e).1 →
          (blockBatch demoLite).B p.1 p.2 ⊆ S e) ∧
      (∀ e ∈ (Finset.univ : Finset (Fin 1)),
        Path Gloop
          (portalOpt Gloop ((blockBatch demoLite).historyOpt.spoke
            ((blockBatch demoLite).schedOpt e).1 ((blockBatch demoLite).schedOpt e).2)
            (Gloop.src e))
          (es e)
          (portalOpt Gloop ((blockBatch demoLite).historyOpt.spoke
            ((blockBatch demoLite).schedOpt e).1 ((blockBatch demoLite).schedOpt e).2)
            (Gloop.dst e))) ∧
      (∀ e ∈ (Finset.univ : Finset (Fin 1)), ∀ g ∈ es e,
        g ∈ S e ∧ Gloop.weight g ≤ Gloop.weight e) := by
  refine ⟨fun _ => ∅, fun _ => Finset.univ, fun _ => [], ?_, ?_, ?_, ?_, ?_⟩
  · intro e _
    exact Finset.empty_subset _
  · intro e _
    exact isMSFOf_gloop_empty
  · intro e _ _ _
    exact Finset.subset_univ _
  · intro e _
    rw [portalOpt_gloop_eq_zero, portalOpt_gloop_eq_zero]
    exact Path.nil 0
  · intro e _ g hg
    simp at hg

end DriverLite

end DLMST
