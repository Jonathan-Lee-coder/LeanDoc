import DLMST.ProjectRule

/-!
# 第 126 批：辐条落在本轮的批次里，以及几何化的每边义务

第 125 批把 `hcons`／`hfroz`／`hspoke` 交给接口，并给出 `hproj` 的推导（投影规则）。本批再收
两件：

1. **`hσS`**：记录里的每条辐条都是 `spokeOf` 从本轮批次 `B b i` 的 `Bv` 中选出的代表，所以它
   落在 `B b i` 里；于是只要本轮批次整体落进子实例 `S`（`B b i ⊆ S`，即「本轮的批次边属于子实例」），
   `hσS`（辐条 ∈ `S`）就自动成立；
2. **几何化的每边义务**：`hproj` 不再作为前提——由入射性（接口）、沿门的两个端点互异、以及
   两根辐条不重于 `e`（这三条都是 §3.5 的几何事实，见第 125 批的投影规则）推出。

由此，`badFor`／`EvidenceOn`／§3.5 数值界 的每边义务收拢为
`hret`／`hsub`／`hmsf`／`hlift` 四条算法数据，加上 `B b i ⊆ S`（子实例包含本轮批次）与几何三条
（门互异、辐条不重）。

**第 243 批废除**：本批原先的封装 `badFor_of_geomObligations`／`evidenceOn_of_geomObligations`／
`card_U_le_number_bound_of_geomObligations` 已删除——它们的几何前提（含 `hmsf`／`hlift`）迫使
`e ∈ E₀` 全部 `supported`，于是每边前提 `¬ supported` 不可满足（`VacAudit.geomObligations_unsupp_false`
即为该反驳）。保留下来的只有两条「辐条 ∈ 本轮批次」的引理。

本文件不改动任何既有定义，只新增引理与封装。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **辐条属于本轮的批次。** 表历史的辐条就是 `spokeOf` 在本轮选择 `selAt` 上的最小值，而
`selAt ⊆ Bv ⊆ B`。 -/
theorem history_spoke_mem_B (R : DriverCall G P E₀ t) (b i : Fin t) (v : V) :
    R.history.spoke b i v ∈ R.B b i := by
  change spokeTable (G := G) R.B (fun e => e ∉ R.roundData.F) R.quota b i v ∈ R.B b i
  have hne : (selAt G (R.B b i) (fun e => e ∉ R.roundData.F) R.quota v).Nonempty :=
    selAt_nonempty_of_adm R.hquota
      (by
        obtain ⟨e, he, hout⟩ := R.hsupply b i v
        refine ⟨e, he, ?_⟩
        rw [roundData_F]
        simpa [sc] using hout)
  have hmem : spokeTable (G := G) R.B (fun e => e ∉ R.roundData.F) R.quota b i v
      ∈ selAt G (R.B b i) (fun e => e ∉ R.roundData.F) R.quota v :=
    spokeTable_mem (G := G) R.B _ R.quota b i v hne
  exact (mem_Bv.mp
    ((batchSpec_selAt G (R.B b i) (fun e => e ∉ R.roundData.F) R.quota).sel_sub v hmem)).1

/-- **`hσS` 由「批次 ⊆ 子实例」推出。** -/
theorem history_spoke_mem_of_batch (R : DriverCall G P E₀ t) {S : Finset E} {b i : Fin t}
    (hBS : R.B b i ⊆ S) (v : V) : R.history.spoke b i v ∈ S :=
  hBS (R.history_spoke_mem_B b i v)

end DriverCall

end DLMST