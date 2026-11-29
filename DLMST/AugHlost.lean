import DLMST.AugNotForest

/-!
# 第 262 批：`hlost` 的组合充分条件——`t = 1` 时自动成立

第 252／254／258 批的计数定理都带 Lemma 3.11 形的 `hlost`。本批给出一个**组合**充分条件，
并说明它在 `t = 1` 时必然满足：

* `hB_one`：纯数值引理——`m log 2 ≤ (2√2+4)·1²·√(mn) + 2m/1`（用 `log 2 ≤ 1` 与 `2m ≤ 右端`）。
* `augCrossHist_hlost_of_card`：任何增广史的 `hlost` 由 `|E₀| log 2 ≤ B` 蕴含
  （`lostOn ≤ |E₀|`，`lostOn_log_le_of_bound`）。
* `augCrossHist_hlost_one`：`t = 1` 时 `hlost` 对**任意**返回表的极大增广史自动成立。
* `card_U_le_number_bound_of_maxSteps_one`：`t = 1` 时第 258 批计数定理去掉 `hlost`，
  只剩 `hproj` 一个前提。

**诚实边界**：这是 `hlost` 的**粗糙充分条件**（用 `lostOn ≤ |E₀|` 的平凡界），**不是** Lemma 3.11：
一般 `t` 下它比论文的解析界强得多；只有 `t = 1` 这类数值上足够的情形才自动。B1 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **纯数值**：`t = 1` 时 `m log 2` 被 §3.5 的 `hlost` 右端dominates。 -/
theorem hB_one (m n : ℝ) (hm : 0 ≤ m) :
    m * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * ((1 : ℕ) : ℝ) ^ 2 * Real.sqrt (m * n) +
        2 * m / ((1 : ℕ) : ℝ) := by
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_two_lt_d9
    linarith
  have h1 : m * Real.log 2 ≤ m := by
    simpa using mul_le_mul_of_nonneg_left hlog hm
  have hc : (0 : ℝ) ≤ (2 * Real.sqrt 2 + 4) * ((1 : ℕ) : ℝ) ^ 2 * Real.sqrt (m * n) :=
    mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Real.sqrt_nonneg _)
  have h2m : 2 * m / ((1 : ℕ) : ℝ) = 2 * m := by norm_num
  rw [h2m]
  nlinarith [hc]

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **`hlost` 的组合充分条件**：右端被 `|E₀| log 2` 的数值界支配时，任何增广史都满足。 -/
theorem augCrossHist_hlost_of_card (R : DriverCall G P E₀ t)
    (Ret : Fin t × Fin t → Finset E)
    (hB : (E₀.card : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ)) :
    ((R.augCrossHist (G := G) Ret).lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ) :=
  lostOn_log_le_of_bound (E₀ := E₀) hB (R.augCrossHist (G := G) Ret) R.sched

/-- **`t = 1` 时 `hlost` 自动成立**（任意返回表、任意驱动调用）。 -/
theorem augCrossHist_hlost_one (R : DriverCall G P E₀ 1)
    (Ret : Fin 1 × Fin 1 → Finset E) :
    ((R.augCrossHist (G := G) Ret).lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * ((1 : ℕ) : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / ((1 : ℕ) : ℝ) :=
  augCrossHist_hlost_of_card R Ret
    (hB_one _ _ (Nat.cast_nonneg _))

/-- **`t = 1` 的计数**：第 258 批的极大增广史计数去掉 `hlost`，只剩 `hproj`。 -/
theorem card_U_le_number_bound_of_maxSteps_one (R : DriverCall G P E₀ 1)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hproj : ∀ e : E, (R.augCrossHist (G := G) (retOf R D)).pref e (R.sched e).1 (R.sched e).2
      = Pref.project) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * ((1 : ℕ) : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / ((1 : ℕ) : ℝ) :=
  R.card_U_le_number_bound_of_maxSteps D hproj (by norm_num)
    (R.augCrossHist_hlost_one (retOf R D))

end DriverCall

end DLMST