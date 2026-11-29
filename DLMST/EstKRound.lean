import DLMST.EstTotal

/-!
# 第 279 批：逐轮查询预算的乘积形式 `16√2·t·√n·√m_r + 8t`

第 274 批的 `roundK_le_real` 给出逐轮 `k_r ≤ 2t(8√(2n·m_r) + 4)`。第 280 批要对 `r` 求和，
需要对每个 `m_r` 分开看——把 `√(2n·m_r)` 拆成 `√2·√n·√m_r`：

* **`roundK_le_sqrt_mul`**：`k_r ≤ 16√2·t·√n·√m_r + 8t`，即论文 `O(t√(mn))` 的逐轮乘积形。
  `√(2n·m_r) = √2·√n·√m_r` 由两次 `Real.sqrt_mul` 得到（`2n ≥ 0`、`2 ≥ 0`）。

**诚实边界**：这只是逐轮预算的改写；`Σ_r √m_r ≤ t√m`（Cauchy–Schwarz）在第 280 批。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

/-- **逐轮查询预算（乘积形）**：`paperKOfLog t (roundLogBound n m) ≤ 16√2·t·√n·√m + 8t`。 -/
theorem roundK_le_sqrt_mul (t n m : ℕ) :
    (paperKOfLog t (roundLogBound n m) : ℝ) ≤
      16 * Real.sqrt 2 * (t : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ) + 8 * (t : ℝ) := by
  have hsq : Real.sqrt ((2 * n : ℝ) * (m : ℝ)) =
      Real.sqrt 2 * Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  calc (paperKOfLog t (roundLogBound n m) : ℝ)
      ≤ 2 * (t : ℝ) * (8 * Real.sqrt ((2 * n : ℝ) * (m : ℝ)) + 4) := roundK_le_real t n m
    _ = 16 * Real.sqrt 2 * (t : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ) + 8 * (t : ℝ) := by
        rw [hsq]
        ring

end DLMST