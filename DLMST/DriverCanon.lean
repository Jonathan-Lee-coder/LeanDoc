import DLMST.BatchProc
import DLMST.SepReduce

/-!
# 第三百三十五批：B6 的计数路线首次被实例运行——规范驱动器由调度产出

第三百零六批给出 `DriverCall.ofCbatchOfSize`（供给由计数条件 `hbig` 经
`supply_of_card_gt` **作为定理**导出），但该路线此前**没有任何实例**：`DriverGeneral` 的
`callGG` 是逐字段字面构造，`hsupply` 是输入的。本批第一次让这条路线跑起来：

* `Bcanon_one`：`t = 1` 时规范批次就是整个实例 `E₀`（`Fin 1` 单一槽）；
* **`exists_driverCall_one`**：单轮驱动器的存在性——给定调度槽、门户集与预算、
  端点归属、`|P| > 0`，以及**每个顶点的实例内入射数 `> |P| − 1`**，就存在
  `DriverCall G P E₀ 1`，且其批次恰为 `E₀`；
* 具体见证：两点四平行边图 `Gpar4`（`P = V = univ`，`Pp = ∅`，`t = 1`），
  `Bv_Gpar4`（每顶点在整批中入射全部四条边）⟹ `hbig` 由 `simp` 算出，
  `RC := ofCbatchOfSize …` 是一台**真正由调度产出的**驱动器；
* `RC_B`、`RC_supply`（每顶点都有落在扫描前缀森林之外的批次边——直接来自结构字段
  `hsupply`，而该字段在 `RC` 上是定理）、`RC_history_consistent` 展示装配链可用。

**边界（诚实）**：`hbig`（每轮每顶点入射数 `> |P| − 1`）仍是 B6 的联合选择内容——
本批只把它变成可判定的计数条件并在一个实例上机检，**没有**证明任意实例都存在满足它的
调度（一般情形下需要 §3.4 的采样/分批论证，且与 `t` 的取法耦合）；
`σS`／`conn`／`spokeW`、`hproj`（一般分支）、`hret`／`hsub`、`hBfroz` 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- `t = 1` 的规范批次就是整个实例。 -/
theorem Bcanon_one (E₀ : Finset E) (slot : E → Fin (1 ^ 2)) (i j : Fin 1) :
    Bcanon E₀ slot i j = E₀ := by
  have hsub : ∀ a b : Fin (1 ^ 2), a = b := fun a b => Fin.ext (by
    have ha : a.val < 1 := by simp
    have hb : b.val < 1 := by simp
    omega)
  ext e
  rw [Bcanon, mem_cbatch]
  exact ⟨fun h => h.1, fun h => ⟨h, hsub _ _⟩⟩

/-- **单轮驱动器的存在性**：供给由逐顶点计数条件作为定理导出。 -/
theorem exists_driverCall_one {P : Finset V} {E₀ : Finset E}
    (slot : E → Fin (1 ^ 2)) (Pp : Finset V) (hP' : Pp ⊆ P)
    (hbudget : 4 * (Fintype.card (Fin (1 ^ 2)) * Pp.card) ≤ P.card)
    (hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P)
    (hP0 : 0 < P.card)
    (hbig : ∀ v : V, P.card - 1 < (Bv G v E₀).card) :
    ∃ R : DriverCall G P E₀ 1, ∀ (i j : Fin 1), R.B i j = E₀ := by
  refine ⟨DriverCall.ofCbatchOfSize slot Pp hP' hbudget hends 1 le_rfl hP0 ?_, ?_⟩
  · intro i j v
    rw [Bcanon_one]
    exact hbig v
  · intro i j
    show Bcanon E₀ slot i j = E₀
    exact Bcanon_one E₀ slot i j

/-! ## 具体见证：两点四平行边 -/

/-- 两点、四平行边（`0–1`，权 `0,1,2,3`）。 -/
def Gpar4 : WGraph (Fin 2) (Fin 4) where
  endpoints _ := (0, 1)
  weight e := ((e : ℕ) : ℝ)

/-- 每个顶点在整批中入射全部四条边。 -/
theorem Bv_Gpar4 (v : Fin 2) :
    Bv Gpar4 v (Finset.univ : Finset (Fin 4)) = Finset.univ := by
  ext e
  rw [mem_Bv]
  refine ⟨fun _ => Finset.mem_univ _, fun _ => ⟨Finset.mem_univ _, ?_⟩⟩
  show (0 : Fin 2) = v ∨ (1 : Fin 2) = v
  fin_cases v <;> simp

/-- **规范驱动器**：由调度（常槽 `0`）、空门户集与计数条件产出，供给是定理。 -/
noncomputable def RC :
    DriverCall Gpar4 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 4)) 1 :=
  DriverCall.ofCbatchOfSize (G := Gpar4) (P := (Finset.univ : Finset (Fin 2)))
    (E₀ := (Finset.univ : Finset (Fin 4))) (fun _ => 0) ∅ (Finset.empty_subset _)
    (by simp [Fintype.card_fin])
    (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩) 1 le_rfl (by simp)
    (fun i j v => by rw [Bcanon_one]; rw [Bv_Gpar4]; simp [Fintype.card_fin])

theorem RC_B (i j : Fin 1) : RC.B i j = (Finset.univ : Finset (Fin 4)) := by
  show Bcanon (Finset.univ : Finset (Fin 4)) (fun _ => (0 : Fin (1 ^ 2))) i j =
    (Finset.univ : Finset (Fin 4))
  exact Bcanon_one _ _ i j

/-- **供给在 `RC` 上非空真**：每个顶点都有落在扫描前缀森林之外的批次边。 -/
theorem RC_supply (v : Fin 2) :
    ∃ e ∈ Bv Gpar4 v (Finset.univ : Finset (Fin 4)),
      e ∉ preF (G := Gpar4)
        (scanOfSlot (fun _ => (0 : Fin (1 ^ 2))) (Finset.univ : Finset (Fin 2))
          (Finset.univ : Finset (Fin 4))) (1 ^ 2) := by
  have h := RC.hsupply (0 : Fin 1) (0 : Fin 1) v
  rwa [RC_B] at h

/-- 装配链可用：`RC` 的历史一致。 -/
theorem RC_history_consistent : RC.history.Consistent (G := Gpar4) := RC.history_consistent

/-- 装配链可用：`RC` 的保留森林落在实例内。 -/
theorem RC_roundData_F_sub : RC.roundData.F ⊆ (Finset.univ : Finset (Fin 4)) :=
  RC.roundData_F_sub

end DLMST