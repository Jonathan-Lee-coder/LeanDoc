import DLMST.AugCross
import DLMST.AugCount

/-!
# 第 254 批：驱动层跨块增广史及其 §3.5 计数

第 251／252 批把**块内**统一增广史接到驱动与计数；第 253 批给出**跨块**版本
（`History.augCross`，沿扁平轮序传播）。本批把两者合起来：

* `DriverCall.augCrossHist R Ret`（`Ret : Fin t × Fin t → Finset E`，逐轮返回）；
  `augCrossHist_consistent`；`augCrossHist_hFsp`／`augCrossHist_forest_sub_F`
  （每份返回 ⊆ `roundData.F`）。
* `PortalStep.toStepDataCross`：第 247 批每边打包 → 跨块增广史里的 `StepData`，
  唯一时序输入 `F₁ ⊆ Ret (e 的轮)`；`badFor_of_crossSteps`：**同一个**跨块增广史
  对所有不支持边坏轮。
* `cross_truth_misOn` 与 `card_U_le_number_bound_of_crossSteps`：在跨块增广史（真值估计
  口径）上重跑 §3.5——`|U| ≤ 10t²√(|E₀||P|) + 4|E₀|/t`，逐边前提同第 252 批
  （`PortalStep`、`hproj`、`F₁ ⊆ Ret`、`0 < t`）加 Lemma 3.11 的 `hlost`。

**边界（不变）**：仍无真正子调用对象（B1）；`hproj` 是对增广史的算法义务（B8）；
`hlost` 是解析前提、本库未证；并集不保森林性，`geomFamily`／采样协议未在增广史上重述。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **调用的跨块增广史**：逐轮返回 `Ret (b,i)` 沿扁平轮序传播。 -/
noncomputable def augCrossHist (R : DriverCall G P E₀ t) (Ret : Fin t × Fin t → Finset E) :
    History V E t :=
  R.history.augCross (G := G) Ret

theorem augCrossHist_consistent (R : DriverCall G P E₀ t)
    (Ret : Fin t × Fin t → Finset E) :
    (R.augCrossHist (G := G) Ret).Consistent (G := G) :=
  History.augCross_consistent R.history Ret

/-- **跨块增广史保持 `hFsp`**：每份返回 ⊆ `roundData.F`。 -/
theorem augCrossHist_hFsp (R : DriverCall G P E₀ t) (Ret : Fin t × Fin t → Finset E)
    (hRet : ∀ q, Ret q ⊆ R.roundData.F) :
    ∀ (b i : Fin t) (g : E), g ∈ (R.augCrossHist (G := G) Ret).forest b i →
      ¬ IsSpoke ((R.augCrossHist (G := G) Ret).spoke b i) g :=
  History.augCross_hFsp (G := G) (H := R.history) (F := R.roundData.F) Ret
    (fun b i g hg => R.history_hFsp b i g hg)
    (fun b i _ hg => R.history_avoids_F b i hg) hRet

/-- **跨块增广史不越界**。 -/
theorem augCrossHist_forest_sub_F (R : DriverCall G P E₀ t)
    (Ret : Fin t × Fin t → Finset E) (hRet : ∀ q, Ret q ⊆ R.roundData.F) (b i : Fin t) :
    (R.augCrossHist (G := G) Ret).forest b i ⊆ R.roundData.F :=
  History.augCross_forest_sub (G := G) (H := R.history) (Ret := Ret)
    (F := R.roundData.F) (hHF := fun b i => R.history_forest_sub_F b i) hRet b i

/-- **每边打包 → 跨块增广史里的 `StepData`**：唯一时序输入 `F₁ ⊆ Ret (e 的轮)`。 -/
noncomputable def PortalStep.toStepDataCross {e : E} (D : PortalStep (G := G) R e)
    (Ret : Fin t × Fin t → Finset E)
    (hproj : (R.augCrossHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2
      = Pref.project)
    (hRetF : D.F₁ ⊆ Ret (R.sched e)) :
    StepData (G := G) (R.augCrossHist (G := G) Ret) e R.roundData.F D.F₁
      (R.sched e).1 (R.sched e).2 :=
  StepData.ofPortalMSFCross (H := R.history) Ret D.S hproj D.froz D.sub
    (fun x => R.history_spoke_incident (R.sched e).1 (R.sched e).2 x)
    D.msf D.σS D.conn D.spokeW hRetF

/-- **同一跨块增广史里的坏轮**。 -/
theorem PortalStep.badFor_cross {e : E} (D : PortalStep (G := G) R e)
    (Ret : Fin t × Fin t → Finset E)
    (hproj : (R.augCrossHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2
      = Pref.project)
    (hRetF : D.F₁ ⊆ Ret (R.sched e))
    (hnot : ¬ supported G R.roundData.F e) :
    (R.augCrossHist (G := G) Ret).badFor e (R.sched e) :=
  (D.toStepDataCross Ret hproj hRetF).badFor hnot

/-- **跨块统一端局**：同一个跨块增广史对所有不支持边 `badFor`。 -/
theorem badFor_of_crossSteps (R : DriverCall G P E₀ t) (Ret : Fin t × Fin t → Finset E)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hproj : ∀ e : E, (R.augCrossHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2
      = Pref.project)
    (hRetF : ∀ e : E, (D e).F₁ ⊆ Ret (R.sched e)) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e →
      (R.augCrossHist (G := G) Ret).badFor e (R.sched e) :=
  fun e _ hnot => (D e).badFor_cross Ret (hproj e) (hRetF e) hnot

/-- **跨块增广史的真值估计没有误估边**。 -/
theorem cross_truth_misOn (R : DriverCall G P E₀ t) (Ret : Fin t × Fin t → Finset E) :
    (E₀.filter fun e =>
      (R.augCrossHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2 ≠
        (R.augCrossHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2) = ∅ := by
  ext e
  simp

/-- **§3.5 的逐调用计数，落在跨块增广史上**（与第 252 批同形）。 -/
theorem card_U_le_number_bound_of_crossSteps (R : DriverCall G P E₀ t)
    (Ret : Fin t × Fin t → Finset E)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hproj : ∀ e : E, (R.augCrossHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2
      = Pref.project)
    (hRetF : ∀ e : E, (D e).F₁ ⊆ Ret (R.sched e))
    (ht : 0 < t)
    (hlost : ((R.augCrossHist (G := G) Ret).lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) := by
  refine CallOut.RoundData.card_U_le_number_bound_of_all_misOn (D := R.roundData)
    (H := R.augCrossHist (G := G) Ret)
    (est := fun e => (R.augCrossHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2)
    (slot := R.sched) (m := (E₀.card : ℝ)) (n := (P.card : ℝ)) ht
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl ?_ hlost ?_
  · intro e he hnot
    exact Or.inl (R.badFor_of_crossSteps Ret D hproj hRetF e he hnot)
  · rw [R.cross_truth_misOn Ret]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)

end DriverCall

end DLMST