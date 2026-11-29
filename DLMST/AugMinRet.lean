import DLMST.AugMaxRet

/-!
# 第 259 批：`retOf` 的最优性——满足时序前提的最小返回表

第 258 批用 `retOf R D`（每轮各边 `F₁` 之并）消去了计数定理的 `hRetF`。本批补上它的**最优性**：

* `retOf_le`：**任何**满足 `hRetF` 的返回表 `Ret` 都包含 `retOf R D`——`retOf` 是最小的。
* `augCrossHist_forest_retOf_le`：于是 `retOf` 给出的增广森林也最小（对任何合法 `Ret`，
  第 257 批的单调性直接用上）。
* `retOf_mono`：逐边 `F₁` 增长 ⟹ 返回表增长。

**边界**：最小性只在「表包含所有 `F₁`」这一约束族里；`pref`／`badFor` 仍不随返回表单调
（第 257 批的边界照旧）。B1 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **最小性**：任何满足时序前提 `hRetF` 的返回表都包含 `retOf R D`。 -/
theorem retOf_le (R : DriverCall G P E₀ t) (D : ∀ e : E, PortalStep (G := G) R e)
    (Ret : Fin t × Fin t → Finset E)
    (hRetF : ∀ e : E, (D e).F₁ ⊆ Ret (R.sched e)) (q : Fin t × Fin t) :
    retOf R D q ⊆ Ret q := by
  intro x hx
  simp only [retOf, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨e, heq, hxe⟩ := hx
  rw [← heq]
  exact hRetF e hxe

/-- **最小增广森林**：任何满足 `hRetF` 的返回表的增广森林都包含 `retOf` 的。 -/
theorem augCrossHist_forest_retOf_le (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e) (Ret : Fin t × Fin t → Finset E)
    (hRetF : ∀ e : E, (D e).F₁ ⊆ Ret (R.sched e)) (b i : Fin t) :
    (R.augCrossHist (G := G) (retOf R D)).forest b i
      ⊆ (R.augCrossHist (G := G) Ret).forest b i :=
  History.augCross_forest_mono R.history (fun q => retOf_le R D Ret hRetF q) b i

/-- **逐边 `F₁` 增长 ⟹ 返回表增长**。 -/
theorem retOf_mono (R : DriverCall G P E₀ t)
    {D₁ D₂ : ∀ e : E, PortalStep (G := G) R e}
    (hD : ∀ e : E, (D₁ e).F₁ ⊆ (D₂ e).F₁) (q : Fin t × Fin t) :
    retOf R D₁ q ⊆ retOf R D₂ q := by
  intro x hx
  simp only [retOf, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨e, heq, hxe⟩ := hx
  exact ⟨e, heq, hD e hxe⟩

end DriverCall

end DLMST