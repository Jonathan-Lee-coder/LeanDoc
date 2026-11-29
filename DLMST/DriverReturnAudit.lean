import DLMST.SpokeInst

/-!
# 第 246 批：驱动层返回打包的前提为空——反驳与审计

第 244／245 批曾把 `StepData` 的子返回打包成 `DriverCall.ForestReturn`／`PortalReturn`：
结构同时要求

* `σS : ∀ x, history.spoke (sched e).1 (sched e).2 x ∈ S`（辐条落在子实例里），
* `sub : S ⊆ roundData.F`（子实例落在调用森林里）。

本批机检这两条不可能同时成立，因此那些打包结构不可实现、其上的收尾定理
（`badFor_of_forestReturns`／`card_U_le_number_bound_of_forestReturns`／
`badFor_of_portalReturns`／`card_U_le_number_bound_of_portalReturns`）前提集为假，
已按整肃方针从语料删除（第 244／245 批的 `StepData` 层构造不依赖它们，保留）。

原因很直接：表历史的辐条是 `selAt` 里的元素，而 `selAt` 只保留满足 `adm` 的边
（`IsRep` 的第二项），本模型的 `adm` 是 `e ∉ roundData.F`；所以辐条必逃逸调用森林，
不可能落在任何 `S ⊆ F` 里（`history_spoke_adm`）。这与第 131 批的发现一致：返回要
进入的是**下一轮之后**的森林（`ReturnFix.aug_badFor` 的增广史），而不是本调用的 `F`。

结论仍为**可信，未确认**。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **辐条逃逸调用森林。** 辐条是本轮 `selAt` 的最小元，而 `selAt` 只含 `adm` 边
（`IsRep` 的第二项），`adm` 取 `e ∉ roundData.F`。 -/
theorem history_spoke_adm (R : DriverCall G P E₀ t) (b i : Fin t) (v : V) :
    R.history.spoke b i v ∉ R.roundData.F := by
  change spokeTable (G := G) R.B (fun e => e ∉ R.roundData.F) R.quota b i v
    ∉ R.roundData.F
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
  exact ((batchSpec_selAt G (R.B b i) (fun e => e ∉ R.roundData.F) R.quota).rep
    v _ hmem).2.1

/-- **第 244／245 批打包的形状不可能实现。** 对一个顶点 `v`：辐条 ∈ `S` 与 `S ⊆ F`
不能同时成立。 -/
theorem no_returnSet (R : DriverCall G P E₀ t) {v : V} (e : E) (S : Finset E)
    (hσS : R.history.spoke (R.sched e).1 (R.sched e).2 v ∈ S)
    (hsub : S ⊆ R.roundData.F) : False :=
  history_spoke_adm R (R.sched e).1 (R.sched e).2 v (hsub hσS)

/-- 上述的形状版：不存在同时容纳全部辐条又落在调用森林内的子实例 `S`。 -/
theorem forestReturn_shape_false (R : DriverCall G P E₀ t) {v : V} (e : E) :
    ¬ ∃ S : Finset E,
      (∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S) ∧
        S ⊆ R.roundData.F := by
  rintro ⟨S, hσS, hsub⟩
  exact history_spoke_adm R (R.sched e).1 (R.sched e).2 v (hsub (hσS v))

/-- **辐条的身份**：它属于本轮批次且不在调用森林内——这正是需要第 131 批「增广史」的原因。 -/
theorem spoke_mem_B_not_mem_F (R : DriverCall G P E₀ t) (b i : Fin t) (v : V) :
    R.history.spoke b i v ∈ R.B b i ∧ R.history.spoke b i v ∉ R.roundData.F :=
  ⟨R.history_spoke_mem_B b i v, history_spoke_adm R b i v⟩

end DriverCall

end DLMST