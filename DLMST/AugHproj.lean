import DLMST.AugCausal

/-!
# 第 270 批：`hproj` 转移的弱化——更早返回只要已在该轮森林内

第 260 批的 `pref_project_of_empty_before`／`pref_project_augHist` 要求 `e` 轮之前的返回
**全空**。但增广只按并集改写森林，`pref` 由 `actOf G spoke forest` 决定，所以真正需要的是
「更早的返回并集不改变该轮森林」。本批机检这个更弱的条件：

* `augCross_pref_of_ret_sub_forest`：早于 `(b,i)` 的每个返回 `⊆ H.forest b i` ⟹ 该轮动作不变；
* `augAll_pref_of_ret_sub_forest`：块内版；
* 驱动层 `pref_project_of_ret_sub_forest`／`pref_project_augHist_ret_sub`：
  **`hproj` 只需在原史上证明**，只要更早返回落在 `e` 轮的原森林内。

**诚实边界**：「更早返回 ⊆ `e` 轮原森林」对论文调度是否成立未机检（返回是子调用 MSF，
与 `e` 轮森林的关系属装配，B1）；本批只把第 260 批的空返回条件弱化为集合包含。B8 的
其余内容不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace History

variable {t : ℕ} {H : History V E t}

/-- **动作不变（跨块）**：早于 `(b,i)` 的返回都落在 `H.forest b i` 内 ⟹ 该轮动作与原史相同。 -/
theorem augCross_pref_of_ret_sub_forest (H : History V E t) (hc : H.Consistent (G := G))
    (Ret : Fin t × Fin t → Finset E) (e : E) (b i : Fin t)
    (hsub : ∀ q : Fin t × Fin t, roundIdx t q < roundIdx t (b, i) → Ret q ⊆ H.forest b i) :
    (H.augCross (G := G) Ret).pref e b i = H.pref e b i := by
  have hU : (Finset.univ.filter
      (fun q : Fin t × Fin t => roundIdx t q < roundIdx t (b, i))).biUnion Ret
      ⊆ H.forest b i :=
    Finset.biUnion_subset.mpr fun q hq => hsub q (by simpa using hq)
  simp only [augCross]
  rw [Finset.union_eq_left.mpr hU, hc e b i]

/-- **动作不变（块内）**：块内更早返回都落在 `H.forest b i` 内 ⟹ 该轮动作与原史相同。 -/
theorem augAll_pref_of_ret_sub_forest (H : History V E t) (hc : H.Consistent (G := G))
    (Ret : Fin t → Finset E) (e : E) (b i : Fin t)
    (hsub : ∀ r : Fin t, r < i → Ret r ⊆ H.forest b i) :
    (H.augAll (G := G) Ret).pref e b i = H.pref e b i := by
  have hU : (Finset.univ.filter fun r : Fin t => r < i).biUnion Ret ⊆ H.forest b i :=
    Finset.biUnion_subset.mpr fun r hr => hsub r (by simpa using hr)
  simp only [augAll]
  rw [Finset.union_eq_left.mpr hU, hc e b i]

end History

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **`hproj` 只需在原史上证明（跨块，弱条件）**。 -/
theorem pref_project_of_ret_sub_forest (R : DriverCall G P E₀ t)
    (Ret : Fin t × Fin t → Finset E) (e : E)
    (hproj : R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hsub : ∀ q : Fin t × Fin t, roundIdx t q < roundIdx t (R.sched e) →
      Ret q ⊆ R.history.forest (R.sched e).1 (R.sched e).2) :
    (R.augCrossHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2 = Pref.project :=
  (History.augCross_pref_of_ret_sub_forest R.history R.history_consistent Ret e
    (R.sched e).1 (R.sched e).2 (fun q hq => hsub q (by simpa using hq))).trans hproj

/-- **`hproj` 只需在原史上证明（块内，弱条件）**。 -/
theorem pref_project_augHist_ret_sub (R : DriverCall G P E₀ t)
    (Ret : Fin t → Finset E) (e : E)
    (hproj : R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hsub : ∀ r : Fin t, r < (R.sched e).2 →
      Ret r ⊆ R.history.forest (R.sched e).1 (R.sched e).2) :
    (R.augHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2 = Pref.project :=
  (History.augAll_pref_of_ret_sub_forest R.history R.history_consistent Ret e
    (R.sched e).1 (R.sched e).2 (fun r hr => hsub r (by simpa using hr))).trans hproj

end DriverCall

end DLMST