import DLMST.AugHlost

/-!
# 第 263 批：`hlost` 的规模充分条件——主项吸收平凡界

第 262 批用 `lostOn ≤ |E₀|` 的平凡界给出 `hlost` 的数值充分条件，但只覆盖 `t = 1`。
本批把条件换成**规模**形式，覆盖一般 `t`：

* `hB_of_le_four`：若 `m ≤ t⁴·n`（且 `m, n ≥ 0`），则
  `m log 2 ≤ (2√2+4)·t²·√(mn) + 2m/t`——因为 `√m ≤ t²√n`，整个 `m` 被主项
  `(2√2+4)·t²√(mn)` 吸收，`2m/t` 项不必起作用，**不需要** `t ≥ 4`。
* `hB_of_card_small`：基数版（`|E₀| ≤ t⁴·|P|`）。
* `augCrossHist_hlost_of_small`／`card_U_le_number_bound_of_maxSteps_small`：极大增广史上
  去掉 `hlost`，只剩 `hproj` 与规模条件 `|E₀| ≤ t⁴·|P|`。

**诚实边界**：这仍是 `hlost` 的**充分条件**（平凡界 `lostOn ≤ |E₀|`，见第 262 批），
**不是** Lemma 3.11 的解析估计；与论文参数区（`t` 取 `n` 的四次根之类）是否吻合、
`|E₀| ≤ t⁴·|P|` 在实际算法中是否成立，均**未**机检。B1 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **纯数值（规模版）**：`m ≤ t⁴·n` 时 `m log 2` 被主项吸收（`2m/t` 项只是非负加项）。 -/
theorem hB_of_le_four (m n : ℝ) (hm : 0 ≤ m) {t : ℕ}
    (hsmall : m ≤ (t : ℝ) ^ 4 * n) :
    m * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt (m * n) + 2 * m / (t : ℝ) := by
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_two_lt_d9
    linarith
  have h1 : m * Real.log 2 ≤ m := by
    have h' := mul_le_mul_of_nonneg_left hlog hm
    simpa using h'
  have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm
  have hle : Real.sqrt m ≤ (t : ℝ) ^ 2 * Real.sqrt n := by
    have h := Real.sqrt_le_sqrt hsmall
    rw [show (t : ℝ) ^ 4 * n = ((t : ℝ) ^ 2) ^ 2 * n by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg (t : ℝ))] at h
    exact h
  have hsqmn : Real.sqrt (m * n) = Real.sqrt m * Real.sqrt n := Real.sqrt_mul hm n
  have hC : (1 : ℝ) ≤ 2 * Real.sqrt 2 + 4 := by
    have := Real.sqrt_nonneg 2
    nlinarith
  have hm_le : m ≤ (2 * Real.sqrt 2 + 4) * ((t : ℝ) ^ 2 * Real.sqrt (m * n)) := by
    have hstep : Real.sqrt m * Real.sqrt m
        ≤ ((t : ℝ) ^ 2 * Real.sqrt n) * Real.sqrt m :=
      mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
    have hrew : ((t : ℝ) ^ 2 * Real.sqrt n) * Real.sqrt m
        = (t : ℝ) ^ 2 * Real.sqrt (m * n) := by
      rw [hsqmn]; ring
    have hnn : 0 ≤ (t : ℝ) ^ 2 * Real.sqrt (m * n) := by positivity
    have hmono : (t : ℝ) ^ 2 * Real.sqrt (m * n)
        ≤ (2 * Real.sqrt 2 + 4) * ((t : ℝ) ^ 2 * Real.sqrt (m * n)) := by
      nlinarith [hC, hnn]
    calc m = Real.sqrt m * Real.sqrt m := hsq.symm
      _ ≤ ((t : ℝ) ^ 2 * Real.sqrt n) * Real.sqrt m := hstep
      _ = (t : ℝ) ^ 2 * Real.sqrt (m * n) := hrew
      _ ≤ (2 * Real.sqrt 2 + 4) * ((t : ℝ) ^ 2 * Real.sqrt (m * n)) := hmono
  have h2 : (0 : ℝ) ≤ 2 * m / (t : ℝ) := by positivity
  linarith [h1, hm_le, h2]

/-- **基数版**：`|E₀| ≤ t⁴·|P|` 蕴含 `hlost` 的数值前提。 -/
theorem hB_of_card_small (m n : ℕ) {t : ℕ} (hsmall : m ≤ t ^ 4 * n) :
    (m : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * (n : ℝ)) +
        2 * (m : ℝ) / (t : ℝ) :=
  hB_of_le_four _ _ (Nat.cast_nonneg _) (by exact_mod_cast hsmall)

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **规模条件下 `hlost` 自动成立**（任意返回表、任意驱动调用）。 -/
theorem augCrossHist_hlost_of_small (R : DriverCall G P E₀ t)
    (Ret : Fin t × Fin t → Finset E)
    (hsmall : E₀.card ≤ t ^ 4 * P.card) :
    ((R.augCrossHist (G := G) Ret).lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ) :=
  augCrossHist_hlost_of_card R Ret (hB_of_card_small _ _ hsmall)

/-- **规模区间的计数**：第 258 批的极大增广史计数去掉 `hlost`，只剩 `hproj` 与
`|E₀| ≤ t⁴·|P|`。 -/
theorem card_U_le_number_bound_of_maxSteps_small (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hproj : ∀ e : E, (R.augCrossHist (G := G) (retOf R D)).pref e (R.sched e).1 (R.sched e).2
      = Pref.project)
    (ht : 0 < t) (hsmall : E₀.card ≤ t ^ 4 * P.card) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  R.card_U_le_number_bound_of_maxSteps D hproj ht
    (R.augCrossHist_hlost_of_small (retOf R D) hsmall)

end DriverCall

end DLMST