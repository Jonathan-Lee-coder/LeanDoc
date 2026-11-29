import DLMST.AugMono

/-!
# 第 258 批：极大返回表——把计数定理的时序前提 `hRetF` 消成构造

第 252｜254 批的计数定理都带一个「时序输入」：每边的返回 `F₁` 必须落在该边轮次的
返回表里（`hRetF : ∀ e, F₁ ⊆ Ret (e 的轮)`）。本批证明这个前提**不必假设**：由每边打包
本身可以构造出满足它的返回表：

* `retOf R D`：轮次 `q` 的返回取所有调度在 `q` 的边的 `F₁` 之并（对全部 `E` 取）。
* `retOf_mem`：`(D e).F₁ ⊆ retOf R D (R.sched e)`——`hRetF` 按构造成立。
* `retOf_sub_F`：每份 `F₁ ⊆ roundData.F`（`D.sub`）⟹ 返回表不越界，故
  `augCrossHist_hFsp_retOf`／`augCrossHist_forest_sub_F_retOf` 自动可用。
* `PortalStep.toStepDataMax`、`badFor_of_maxSteps`、`card_U_le_number_bound_of_maxSteps`：
  第 254 批三条主定理去掉 `hRetF`。

**边界**：消掉的只是**时序**前提；`hproj`（在极大增广史上的算法陈述，B8）与 `hlost`
（Lemma 3.11 的解析估计）仍是前提。B1 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **极大返回表**：轮次 `q` 的返回 = 所有调度在 `q` 的边的 `F₁` 之并。 -/
noncomputable def retOf (R : DriverCall G P E₀ t) (D : ∀ e : E, PortalStep (G := G) R e) :
    Fin t × Fin t → Finset E :=
  fun q => (Finset.univ.filter fun e : E => R.sched e = q).biUnion fun e => (D e).F₁

/-- **时序前提按构造成立**：每边的返回都在自己轮次的极大返回里。 -/
theorem retOf_mem (R : DriverCall G P E₀ t) (D : ∀ e : E, PortalStep (G := G) R e)
    (e : E) :
    (D e).F₁ ⊆ retOf R D (R.sched e) := by
  intro x hx
  simp only [retOf, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨e, rfl, hx⟩

/-- **极大返回表不越界**：每份返回 ⊆ `roundData.F`，并集也在其中。 -/
theorem retOf_sub_F (R : DriverCall G P E₀ t) (D : ∀ e : E, PortalStep (G := G) R e)
    (q : Fin t × Fin t) :
    retOf R D q ⊆ R.roundData.F := by
  intro x hx
  simp only [retOf, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨e, _, hxe⟩ := hx
  exact (D e).sub hxe

/-- 极大增广史保持 `hFsp`（`augCrossHist_hFsp` 的 `hRet` 已由构造给出）。 -/
theorem augCrossHist_hFsp_retOf (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e) :
    ∀ (b i : Fin t) (g : E), g ∈ (R.augCrossHist (G := G) (retOf R D)).forest b i →
      ¬ IsSpoke ((R.augCrossHist (G := G) (retOf R D)).spoke b i) g :=
  R.augCrossHist_hFsp (retOf R D) (fun q => retOf_sub_F R D q)

/-- 极大增广史不越界。 -/
theorem augCrossHist_forest_sub_F_retOf (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e) (b i : Fin t) :
    (R.augCrossHist (G := G) (retOf R D)).forest b i ⊆ R.roundData.F :=
  R.augCrossHist_forest_sub_F (retOf R D) (fun q => retOf_sub_F R D q) b i

/-- **每边打包 → 极大增广史里的 `StepData`**：只剩 `hproj` 一个时序输入（其余由构造）。 -/
noncomputable def toStepDataMax (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hproj : ∀ e : E, (R.augCrossHist (G := G) (retOf R D)).pref e (R.sched e).1 (R.sched e).2
      = Pref.project)
    (e : E) :
    StepData (G := G) (R.augCrossHist (G := G) (retOf R D)) e R.roundData.F (D e).F₁
      (R.sched e).1 (R.sched e).2 :=
  (D e).toStepDataCross (retOf R D) (hproj e) (retOf_mem R D e)

/-- **极大增广史里的坏轮**：所有不支持边在**同一个**历史里 `badFor`，`hRetF` 已消去。 -/
theorem badFor_of_maxSteps (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hproj : ∀ e : E, (R.augCrossHist (G := G) (retOf R D)).pref e (R.sched e).1 (R.sched e).2
      = Pref.project) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e →
      (R.augCrossHist (G := G) (retOf R D)).badFor e (R.sched e) :=
  R.badFor_of_crossSteps (retOf R D) D hproj (fun e => retOf_mem R D e)

/-- **§3.5 的逐调用计数，落在极大增广史上**：`hRetF` 已由 `retOf` 消去。 -/
theorem card_U_le_number_bound_of_maxSteps (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hproj : ∀ e : E, (R.augCrossHist (G := G) (retOf R D)).pref e (R.sched e).1 (R.sched e).2
      = Pref.project)
    (ht : 0 < t)
    (hlost : ((R.augCrossHist (G := G) (retOf R D)).lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  R.card_U_le_number_bound_of_crossSteps (retOf R D) D hproj
    (fun e => retOf_mem R D e) ht hlost

end DriverCall

end DLMST