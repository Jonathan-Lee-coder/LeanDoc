import DLMST.AugPreserve

/-!
# 第 257 批：增广对返回表的单调性——返回越多，森林越大

第 255｜256 批说明空返回表恢复原史；本批给出方向性的结构事实：**返回表增长只增不减**。

* `augAll_forest_mono`／`augCross_forest_mono`：逐轮返回 `Ret₁ r ⊆ Ret₂ r` ⟹ 增广森林逐轮包含。
* `augAll_forest_empty_le`／`augCross_forest_empty_le`：空返回表给出**最小**增广森林
  （原史森林 ⊆ 任意增广森林，与第 250｜253 批的 `*_forest_le` 相互印证）。
* 驱动层 `DriverCall.augHist_forest_mono`／`augCrossHist_forest_mono`：同一事实接到统一增广史。

**边界**：这是森林层的单调性；`pref` 由 `actOf` 重算，不随返回表单调；`badFor` 也不单调
（动作表可以改向）。B1 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace History

variable {t : ℕ} {H : History V E t}

/-- **返回表增长 ⟹ 增广森林增长**（块内统一增广）。 -/
theorem augAll_forest_mono (H : History V E t) {Ret₁ Ret₂ : Fin t → Finset E}
    (hRet : ∀ r, Ret₁ r ⊆ Ret₂ r) (b i : Fin t) :
    (H.augAll (G := G) Ret₁).forest b i ⊆ (H.augAll (G := G) Ret₂).forest b i := by
  intro x hx
  simp only [augAll, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx ⊢
  rcases hx with hx | ⟨r, hr, hxr⟩
  · exact Or.inl hx
  · exact Or.inr ⟨r, hr, hRet r hxr⟩

/-- **返回表增长 ⟹ 增广森林增长**（跨块增广）。 -/
theorem augCross_forest_mono (H : History V E t) {Ret₁ Ret₂ : Fin t × Fin t → Finset E}
    (hRet : ∀ q, Ret₁ q ⊆ Ret₂ q) (b i : Fin t) :
    (H.augCross (G := G) Ret₁).forest b i ⊆ (H.augCross (G := G) Ret₂).forest b i := by
  intro x hx
  simp only [augCross, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx ⊢
  rcases hx with hx | ⟨q, hq, hxq⟩
  · exact Or.inl hx
  · exact Or.inr ⟨q, hq, hRet q hxq⟩

/-- **空返回表是最小增广**（块内统一增广）。 -/
theorem augAll_forest_empty_le (H : History V E t) (Ret : Fin t → Finset E) (b i : Fin t) :
    (H.augAll (G := G) (fun _ => (∅ : Finset E))).forest b i
      ⊆ (H.augAll (G := G) Ret).forest b i :=
  augAll_forest_mono H (fun r x hx => by simp at hx) b i

/-- **空返回表是最小增广**（跨块增广）。 -/
theorem augCross_forest_empty_le (H : History V E t) (Ret : Fin t × Fin t → Finset E)
    (b i : Fin t) :
    (H.augCross (G := G) (fun _ => (∅ : Finset E))).forest b i
      ⊆ (H.augCross (G := G) Ret).forest b i :=
  augCross_forest_mono H (fun q x hx => by simp at hx) b i

end History

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **驱动层**：统一增广史对返回表单调（块内）。 -/
theorem augHist_forest_mono (R : DriverCall G P E₀ t) {Ret₁ Ret₂ : Fin t → Finset E}
    (hRet : ∀ r, Ret₁ r ⊆ Ret₂ r) (b i : Fin t) :
    (R.augHist (G := G) Ret₁).forest b i ⊆ (R.augHist (G := G) Ret₂).forest b i :=
  History.augAll_forest_mono R.history hRet b i

/-- **驱动层**：统一增广史对返回表单调（跨块）。 -/
theorem augCrossHist_forest_mono (R : DriverCall G P E₀ t)
    {Ret₁ Ret₂ : Fin t × Fin t → Finset E}
    (hRet : ∀ q, Ret₁ q ⊆ Ret₂ q) (b i : Fin t) :
    (R.augCrossHist (G := G) Ret₁).forest b i
      ⊆ (R.augCrossHist (G := G) Ret₂).forest b i :=
  History.augCross_forest_mono R.history hRet b i

end DriverCall

end DLMST