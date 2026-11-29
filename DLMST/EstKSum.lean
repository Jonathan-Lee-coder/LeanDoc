import DLMST.EstKRound

/-!
# 第 280 批：查询预算求和 `Σ_r k_r ≤ 16√2·t²·√n·√m + 8t³`

第 279 批把逐轮预算写成 `k_r ≤ 16√2·t·√n·√m_r + 8t`。本批对轮 `r` 求和：

* `sum_roundK_le`：`Σ_r k_r ≤ 16√2·t²·√n·√m + 8t³`，其中 `m = |E|`。
  求和后出现 `Σ_r √m_r`；对它用 Cauchy–Schwarz
  （`Real.sum_sqrt_mul_sqrt_le`，`g ≡ 1`）：

    `Σ_r √m_r ≤ √(Σ_r m_r) · √(t²) = √m · t`，

  其中 `Σ_r m_r = |E|` 是第 278 批的 `sum_roundCards_eq`，`√(t²) = t` 用
  `Real.sqrt_mul_self`。剩下的 `8t · t²` 合并为 `8t³`。

**诚实边界**：这是论文 `|S*| = O(t·√(mn))` 的显式常数版（含 `8t³` 低阶项）。它只界查询集大小之和；
「算法真的只查这些坐标并得到一致估计」仍是过程侧（B1/B2）。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-- **查询预算的求和**：所有轮的 `k_r = paperKOfLog t (roundLogBound n m_r)` 之和
≤ `16√2·t²·√n·√m + 8t³`。 -/
theorem sum_roundK_le (slot : E → Fin t × Fin t) (n : ℕ) :
    (∑ r : Fin t × Fin t,
        (paperKOfLog t (roundLogBound n (Fintype.card {e : E // slot e = r})) : ℝ)) ≤
      16 * Real.sqrt 2 * (t : ℝ) ^ 2 * Real.sqrt (n : ℝ) *
          Real.sqrt (Fintype.card E : ℝ) + 8 * (t : ℝ) ^ 3 := by
  classical
  have hterm : ∀ r : Fin t × Fin t,
      (paperKOfLog t (roundLogBound n (Fintype.card {e : E // slot e = r})) : ℝ) ≤
        16 * Real.sqrt 2 * (t : ℝ) * Real.sqrt (n : ℝ) *
          Real.sqrt (Fintype.card {e : E // slot e = r} : ℝ) + 8 * (t : ℝ) :=
    fun r => roundK_le_sqrt_mul t n _
  -- Cauchy–Schwarz：`Σ_r √m_r · √1 ≤ √(Σ m_r) · √(Σ 1)`
  have hCS := Real.sum_sqrt_mul_sqrt_le (s := (Finset.univ : Finset (Fin t × Fin t)))
    (f := fun r => (Fintype.card {e : E // slot e = r} : ℝ))
    (g := fun _ => (1 : ℝ))
    (fun r => Nat.cast_nonneg _) (fun _ => zero_le_one)
  have hsigma : (∑ r : Fin t × Fin t, Real.sqrt (Fintype.card {e : E // slot e = r} : ℝ)) =
      ∑ r : Fin t × Fin t, Real.sqrt (Fintype.card {e : E // slot e = r} : ℝ) * Real.sqrt 1 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Real.sqrt_one, mul_one]
  have hbound : (∑ r : Fin t × Fin t, Real.sqrt (Fintype.card {e : E // slot e = r} : ℝ)) ≤
      (t : ℝ) * Real.sqrt (Fintype.card E : ℝ) := by
    rw [hsigma]
    refine le_trans hCS ?_
    have hcard : (∑ r : Fin t × Fin t, (Fintype.card {e : E // slot e = r} : ℝ)) =
        (Fintype.card E : ℝ) := sum_roundCards_eq slot
    have hones : (∑ _r : Fin t × Fin t, (1 : ℝ)) = (t : ℝ) * (t : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [hcard, hones, Real.sqrt_mul_self (by positivity)]
    rw [mul_comm]
  have hstep : (∑ r : Fin t × Fin t,
      (16 * Real.sqrt 2 * (t : ℝ) * Real.sqrt (n : ℝ) *
        Real.sqrt (Fintype.card {e : E // slot e = r} : ℝ) + 8 * (t : ℝ))) =
      16 * Real.sqrt 2 * (t : ℝ) * Real.sqrt (n : ℝ) *
        (∑ r : Fin t × Fin t, Real.sqrt (Fintype.card {e : E // slot e = r} : ℝ)) +
        8 * (t : ℝ) * ((t : ℝ) * (t : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  calc (∑ r : Fin t × Fin t,
        (paperKOfLog t (roundLogBound n (Fintype.card {e : E // slot e = r})) : ℝ))
      ≤ ∑ r : Fin t × Fin t,
          (16 * Real.sqrt 2 * (t : ℝ) * Real.sqrt (n : ℝ) *
            Real.sqrt (Fintype.card {e : E // slot e = r} : ℝ) + 8 * (t : ℝ)) :=
        Finset.sum_le_sum fun r _ => hterm r
    _ = 16 * Real.sqrt 2 * (t : ℝ) * Real.sqrt (n : ℝ) *
          (∑ r : Fin t × Fin t, Real.sqrt (Fintype.card {e : E // slot e = r} : ℝ)) +
          8 * (t : ℝ) * ((t : ℝ) * (t : ℝ)) := hstep
    _ ≤ 16 * Real.sqrt 2 * (t : ℝ) * Real.sqrt (n : ℝ) *
          ((t : ℝ) * Real.sqrt (Fintype.card E : ℝ)) +
          8 * (t : ℝ) * ((t : ℝ) * (t : ℝ)) := by
        have hc : 0 ≤ 16 * Real.sqrt 2 * (t : ℝ) * Real.sqrt (n : ℝ) := by positivity
        linarith [mul_le_mul_of_nonneg_left hbound hc]
    _ = 16 * Real.sqrt 2 * (t : ℝ) ^ 2 * Real.sqrt (n : ℝ) *
          Real.sqrt (Fintype.card E : ℝ) + 8 * (t : ℝ) ^ 3 := by
        ring

end DLMST