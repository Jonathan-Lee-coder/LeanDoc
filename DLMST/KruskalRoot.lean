/-
# 第一百八十五批：Kruskal 森林自带全图证书（KruskalRoot）

`unsupp G F = ∅` 的意思是「`F` 支持全图的每条边」——§3.4 根调用恰好需要这一点（`RootCall`，第 155 批
以驱动记录假设之）。本批证明它**对 Kruskal 输出无条件成立**：取全边集的一张排序列表，`K G l ∅` 是
MSF（第 177 批），且它支持 `l` 的每条边（第 182 批），而 `l` 覆盖全部边——于是未支持集为空。

* **`unsupp_eq_empty_iff`** — `U(F) = ∅ ↔ 每条边都被 `F` 支持`；
* `K_unsupp_empty` — 列表覆盖全部边时 `unsupp (K G l ∅) = ∅`；
* **`kruskal_self_certifying`** — `∃ l, Sorted G l ∧ IsMSF G (K G l ∅) ∧ ∀ e, supported G (K G l ∅) e`；
* **`exists_msf_unsupp_empty`** — `∃ F, IsMSF G F ∧ unsupp G F = ∅`：根调用的 `U = ∅` 不再需要假设；
* `G4` 运行例。

诚实口径：这只说**根调用**不需要递归（§3.4 的 `U = ∅` 在根上成立）；子调用的 `U` 是父调用看不到的
部分，其合并与计数（B1/B7）不变；「线性时间」仍是 `totalWork` 触碰计数（B2）。
-/
import DLMST.KruskalRoundSup

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **`U(F) = ∅` 等价于 `F` 支持每条边。** -/
theorem unsupp_eq_empty_iff (F : Finset E) :
    unsupp G F = ∅ ↔ ∀ e, supported G F e := by
  constructor
  · intro h e
    by_contra hc
    have : e ∈ unsupp G F := mem_unsupp.mpr hc
    rw [h] at this
    exact Finset.notMem_empty e this
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    exact (mem_unsupp.mp he) (h e)

/-- **覆盖全边集的排序扫描，其森林未支持集为空。** -/
theorem K_unsupp_empty (l : List E) (hsorted : Sorted G l) (hfull : ∀ e : E, e ∈ l) :
    unsupp G (K G l ∅) = ∅ :=
  (unsupp_eq_empty_iff (G := G) (K G l ∅)).mpr fun e =>
    K_supported_of_mem l hsorted (List.mem_toFinset.mpr (hfull e))

/-- **Kruskal 森林自带全图证书**：存在排序列表，其 Kruskal 输出既是 MSF，又支持每条边。 -/
theorem kruskal_self_certifying :
    ∃ l : List E, Sorted G l ∧ IsMSF G (K G l ∅) ∧ ∀ e, supported G (K G l ∅) e := by
  obtain ⟨l, hl, hfull⟩ := sortedScan_spec (G := G)
  exact ⟨l, hl, kruskal_correct (G := G) l hl hfull,
    fun e => K_supported_of_mem l hl (List.mem_toFinset.mpr (hfull e))⟩

/-- **存在 `U = ∅` 的 MSF**：§3.4 根调用的证书不需要额外假设。 -/
theorem exists_msf_unsupp_empty : ∃ F : Finset E, IsMSF G F ∧ unsupp G F = ∅ := by
  obtain ⟨l, hl, hmsf, hsup⟩ := kruskal_self_certifying (G := G)
  exact ⟨K G l ∅, hmsf, (unsupp_eq_empty_iff _).mpr hsup⟩

/-- **运行例 `G4`**：全边集的排序扫描给出 `U = ∅` 的 MSF。 -/
theorem demo_G4_root_certificate :
    ∃ F : Finset (Fin 3), IsMSF G4 F ∧ unsupp G4 F = ∅ :=
  exists_msf_unsupp_empty (G := G4)

end DLMST