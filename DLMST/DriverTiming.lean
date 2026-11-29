import DLMST.DriverLite
import DLMST.ForestMono

/-!
# 第三百四十七批：lite 驱动的 §3.3 时序义务——`hBfroz`／`hret`／`hsub` 与 `MonoRow`

第 127 批为完整驱动证明了两条「时序」义务对前缀森林**自动成立**：`hret`（孩子森林落在其后
每一轮的森林里）与 `hsub`（孩子森林 ⊆ 调用森林）；§3.3 的块内单调（`MonoRow`）由「辐条冻结
＋森林增长」导出。本批把这三件事搬到第三百四十五批的忠实结构 `DriverLite` 上（它们只用到
`roundData`／`history`／`sched`，都不依赖供给）：

* `history_forest_mono`／`history_forest_sub_F`／`nextForest`／`nextForest_sub`／`hret_nextForest`
  ——`hret`／`hsub` 的 lite 版本，F₁ 取 `nextForest` 时两义务是定理；
* `history_spoke_frozen`——批次块内相等 ⟹ 辐条块内相等（`spokeTable` 只读批次与配额）；
* `monoRow_of_frozen`——一致历史 + 冻结 + 增长 ⟹ 每边每块的偏好行是 `PPPPFFF`；
* `good_project_succ_frozen`——§3.3 实际引用的推论（好的 `project` 轮之后仍是 `project`）；
* `withBatches`——**`hBfroz` 的可满足性**：把批次换成「每块一个集合」的表，仍是 `DriverLite`，
  且 `withBatches_B`（块内相等）是 `rfl`。论文的批次本来就是块级对象，于是 `hBfroz` 可以
  由构造给出，不是额外假设。

**边界（诚实）**：本批是 lite 世界的时序记账，不产出几何；`hconn`／`hlift`／`hspokeW`、`hproj`
一般分支、B6 一般调度、排序代价、均摊与义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- Same-block forests grow with the round index. -/
theorem history_forest_mono (R : DriverLite G P E₀ t) {b i j : Fin t} (hij : i ≤ j) :
    R.history.forest b i ⊆ R.history.forest b j :=
  CallOut.forestUpTo_mono R.roundData (roundIdx_le_of_le hij)

/-- Every prefix forest lies in the call's forest. -/
theorem history_forest_sub_F (R : DriverLite G P E₀ t) (b i : Fin t) :
    R.history.forest b i ⊆ R.roundData.F :=
  forestUpTo_sub R.roundData (b, i)

/-- The forest of the round after `e`'s round (the call's forest at the last round). -/
noncomputable def nextForest (R : DriverLite G P E₀ t) (e : E) : Finset E :=
  if h : (R.sched e).2.val + 1 < t then
    R.history.forest (R.sched e).1 ⟨(R.sched e).2.val + 1, h⟩
  else R.roundData.F

/-- `nextForest` lies in the call's forest — `hsub`, without hypotheses. -/
theorem nextForest_sub (R : DriverLite G P E₀ t) (e : E) :
    nextForest R e ⊆ R.roundData.F := by
  unfold nextForest
  by_cases h : (R.sched e).2.val + 1 < t
  · rw [dite_eq_left h]
    exact R.history_forest_sub_F _ _
  · rw [dite_eq_right h]

/-- `nextForest` lies in the forest of every round after `e`'s — `hret`, without hypotheses. -/
theorem hret_nextForest (R : DriverLite G P E₀ t) (e : E) :
    ∀ i, (((R.sched e).2).val + 1 : ℕ) ≤ i.val →
      nextForest R e ⊆ R.history.forest (R.sched e).1 i := by
  intro i hi
  unfold nextForest
  rw [dite_eq_left (lt_of_le_of_lt hi i.isLt)]
  exact R.history_forest_mono (Fin.le_def.mpr hi)

/-- **Block-frozen batches give block-frozen spokes**: the spoke table reads only the batch and the
quota. -/
theorem history_spoke_frozen (R : DriverLite G P E₀ t) (hB : ∀ b i j, R.B b i = R.B b j)
    (b i j : Fin t) : R.history.spoke b i = R.history.spoke b j := by
  funext v
  show spokeOf (G := G) (R.B b i) (fun e => e ∉ R.roundData.F) R.quota v =
    spokeOf (G := G) (R.B b j) (fun e => e ∉ R.roundData.F) R.quota v
  rw [hB b i j]

/-- **§3.3's `PPPPFFF` for one block**, from frozen batches and forest growth. -/
theorem monoRow_of_frozen_row (R : DriverLite G P E₀ t) (hB : ∀ b i j, R.B b i = R.B b j)
    (e : E) (b : Fin t) :
    MonoRow (fun _ i => R.history.pref e b i) :=
  History.monoRow_of_grow R.history R.history_consistent
    (fun b => if h : Nonempty (Fin t) then
        ⟨R.history.spoke b (Classical.choice h),
          fun i => R.history_spoke_frozen hB b i (Classical.choice h)⟩
      else
        ⟨fun _ => Classical.arbitrary E, fun i => absurd ⟨i⟩ h⟩)
    (fun _ _ _ hij => R.history_forest_mono hij) b e

/-- **§3.3's `PPPPFFF` for every block**, i.e. the `MonoRow` the schedule layer consumes. -/
theorem monoRow_of_frozen (R : DriverLite G P E₀ t) (hB : ∀ b i j, R.B b i = R.B b j)
    (e : E) : MonoRow (R.history.pref e) :=
  fun b i j hij h => R.monoRow_of_frozen_row hB e b b i j hij h

/-- **§3.3's quoted corollary**: a good `project` round is followed by a `project` round. -/
theorem good_project_succ_frozen (R : DriverLite G P E₀ t) (hB : ∀ b i j, R.B b i = R.B b j)
    {b i : Fin t} (hi : (i.val + 1 : ℕ) < t) {e : E}
    (hp : R.history.pref e b i = Pref.project)
    (hgood : ¬ bad (R.history.pref e) (b, i)) :
    R.history.pref e b ⟨i.val + 1, hi⟩ = Pref.project :=
  good_project_succ (R.monoRow_of_frozen hB e) hi hp hgood

/-- **Frozen batches are a `DriverLite`**: replace the table by block-constant ones.  This is the
paper's §3.4 object (batches are decided at block start), so `hBfroz` is a construction, not a
hypothesis about arbitrary data. -/
noncomputable def withBatches (R : DriverLite G P E₀ t) (C : Fin t → Finset E) :
    DriverLite G P E₀ t where
  slot := R.slot
  Pp := R.Pp
  hP' := R.hP'
  hbudget := R.hbudget
  hends := R.hends
  B := fun b _ => C b
  quota := R.quota
  hquota := R.hquota

theorem withBatches_B (R : DriverLite G P E₀ t) (C : Fin t → Finset E) (b i j : Fin t) :
    (R.withBatches C).B b i = (R.withBatches C).B b j := rfl

theorem withBatches_slot (R : DriverLite G P E₀ t) (C : Fin t → Finset E) :
    (R.withBatches C).slot = R.slot := rfl

theorem withBatches_monoRow (R : DriverLite G P E₀ t) (C : Fin t → Finset E) (e : E) :
    MonoRow ((R.withBatches C).history.pref e) :=
  (R.withBatches C).monoRow_of_frozen (fun _ _ _ => rfl) e

end DriverLite

end DLMST