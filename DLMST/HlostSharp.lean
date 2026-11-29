import DLMST.AugHlostFew

/-!
# 第 266 批：规模条件不可省——Lemma 3.11 的解析内容是真的

第 263 批用 `lostOn ≤ |E₀|` 的平凡界给出充分条件 `|E₀| ≤ t⁴·|P|`。本批证明这条规模条件
**不能去掉**：参数在另一侧时，最坏损失 `lostOn = |E₀|` 已违反 `hlost` 的不等式。

* `hB_fails_of_large`：若 `t ≥ 4` 且 `m ≥ 4096·t⁴·n`（`m > 0`），则
  `(2√2+4)·t²·√(mn) + 2m/t < m·log 2`——即 `hlost` 的右端压不住平凡界的左端。
  证明：`√(mn) ≤ m/(64t²)`（由 `4096·t⁴·n ≤ m` 两边乘 `m` 开方），主项
  `≤ (2√2+4)·m/64`；`2m/t ≤ m/2`；而 `(2√2+4)/64 + 1/2 ≤ 7/64 + 1/2 < log 2`
  （`√2 < 3/2`、`log 2 > 0.693…`）。
* `hlost_not_from_trivial_card_real`：因此**不存在**仅由平凡界 `lostOn ≤ |E₀|` 推出 `hlost`
  的一般定理——`∀ m n t` 的形式被数值 `(m, n, t) = (1048576, 1, 4)` 否证。

**诚实边界**：否证的是**不等式**在 `m ≥ 4096 t⁴ n` 的成立性，不是「存在损失恰为 `|E₀|` 的历史」
（后者的可达性未机检）；结论因此是：Lemma 3.11 的统计/解析步骤在一般参数下**不可省**，
第 263／264 批的充分条件只是条件性的。B1／B2 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

/-- **规模条件另一侧的数值失败**：`m ≥ 4096·t⁴·n`、`t ≥ 4`、`m > 0` 时右端严格小于 `m log 2`。 -/
theorem hB_fails_of_large (m n : ℝ) (hm : 0 < m) {t : ℕ} (ht : 4 ≤ t)
    (hmn : 4096 * (t : ℝ) ^ 4 * n ≤ m) :
    (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt (m * n) + 2 * m / (t : ℝ) <
      m * Real.log 2 := by
  have ht0 : (0 : ℝ) < (t : ℝ) := by
    have : (0 : ℕ) < t := by omega
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ m := hm.le
  have hkey : m * n ≤ m ^ 2 / (4096 * (t : ℝ) ^ 4) := by
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hmn hm0
    have h2 := mul_le_mul_of_nonneg_left hm0 hm0
    nlinarith
  have hsquare : (m / (64 * (t : ℝ) ^ 2)) ^ 2 = m ^ 2 / (4096 * (t : ℝ) ^ 4) := by
    field_simp
    ring
  have hsqrt_le : Real.sqrt (m * n) ≤ m / (64 * (t : ℝ) ^ 2) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [hsquare]; exact hkey⟩
  have hmain : (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt (m * n) ≤
      (2 * Real.sqrt 2 + 4) * m / 64 := by
    have hcoef : 0 ≤ (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_left hsqrt_le hcoef
    have heq : (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * (m / (64 * (t : ℝ) ^ 2))
        = (2 * Real.sqrt 2 + 4) * m / 64 := by
      field_simp
    linarith [h, heq.le, heq.ge]
  have hdiv : 2 * m / (t : ℝ) ≤ m / 2 := by
    have hstep : 2 * m ≤ (m / 2) * (t : ℝ) := by
      have h2t : (2 : ℝ) ≤ (t : ℝ) / 2 := by
        have ht' : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        linarith
      calc 2 * m = m * 2 := by ring
        _ ≤ m * ((t : ℝ) / 2) := mul_le_mul_of_nonneg_left h2t hm0
        _ = (m / 2) * (t : ℝ) := by ring
    rw [div_le_iff₀ ht0]
    exact hstep
  have hC7 : 2 * Real.sqrt 2 + 4 < 7 := by
    have h := Real.sqrt_two_lt_three_halves
    nlinarith
  have hconst : (2 * Real.sqrt 2 + 4) / 64 + 1 / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  calc (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt (m * n) + 2 * m / (t : ℝ)
      ≤ (2 * Real.sqrt 2 + 4) * m / 64 + m / 2 := add_le_add hmain hdiv
    _ = m * ((2 * Real.sqrt 2 + 4) / 64 + 1 / 2) := by ring
    _ < m * Real.log 2 := mul_lt_mul_of_pos_left hconst hm

/-- **平凡损失界推不出 `hlost`**：全称形式被 `(m, n, t) = (1048576, 1, 4)` 否证。 -/
theorem hlost_not_from_trivial_card_real :
    ¬ ∀ (m n : ℝ) (t : ℕ), 0 < m → 0 ≤ n → 4 ≤ t → 4096 * (t : ℝ) ^ 4 * n ≤ m →
      m * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt (m * n) + 2 * m / (t : ℝ) := by
  intro h
  have hle := h 1048576 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlt := hB_fails_of_large 1048576 1 (by norm_num) (t := 4)
    (by norm_num) (by norm_num)
  linarith

/-- **基数版否证**：`|E₀| ≥ 4096·t⁴·|P|`、`t ≥ 4` 时，最坏损失 `lostOn = |E₀|` 使 `hlost` 失败
（把 `m`、`n` 取为基数）。 -/
theorem hlost_not_from_trivial_card (m n : ℕ) {t : ℕ} (hm : 0 < m) (ht : 4 ≤ t)
    (hmn : 4096 * t ^ 4 * n ≤ m) :
    ¬ ((m : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * (n : ℝ)) +
        2 * (m : ℝ) / (t : ℝ)) := by
  intro hle
  have hmm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlt := hB_fails_of_large (m : ℝ) (n : ℝ) hmm ht
    (by exact_mod_cast hmn)
  linarith

end DLMST