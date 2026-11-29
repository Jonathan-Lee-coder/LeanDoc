import DLMST.ProbSample

/-!
# 第 269 批：候选族规模的抽象计数与论文样本量 `k = 2t(log|A|+1)`

`Sampling.lean` 的头部记着论文用 `k = 2t(log|A|+1)` 个样本；第 267／268 批的机检版以
`k ≥ t·log(3|A|²)` 为条件。本批把「`|A|` 多大」这一步在抽象层收口：

* `card_le_pow_card`：`A : Finset (α → β)` 的基数 ≤ 全部函数数 `|β|^|α|`（`Fintype.card_fun`）；
* `log_card_le`：`|β| ≥ 1` 时 `log|A| ≤ |α|·log|β|`；
* `log_three_mul_sq_le`：`log(3|A|²) ≤ log 3 + 2|α|·log|β|`；
* `real_log_three_le_two`：`log 3 ≤ 2`（`log 3 ≤ log 4 = 2 log 2 < 2`）；
* `bad_prob_le_third_of_card_bound`：只假设 `k ≥ t·(log 3 + 2|α|log|β|)`；
* **`bad_prob_le_third_of_two_log`**：假设 `k ≥ t·(2 log|A| + 2)`——正是论文的
  `k = 2t(log|A|+1)`，不再出现 `|A|²` 里的常数 3；
* `exists_good_sample_of_two_log`：同条件下的好样本存在性。

**诚实边界**：论文的 Lemma 3.10（`log|A| = O(t²√(mn))`，中间是 Lemma 3.9 的 Fredman 界
`C(n+m-1, m)`）已在 `HistoryCount.lean` 机检（`log_card_histories_le`），并经 `SamplingCount.lean`
与 Claim 3.12 合流；`|α|`／`|β|` 与 `(m, n, t)` 的对应由 `ProbHistory.lean` 的
`paperKOfLog` 直接吃对数界给出，不必走本批的 `|β|^|α|`。本批只是把「函数总数」与
「`log 3` 常数」两处消去，使采样侧的前提只剩显式数值。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty α]

/-- **候选族不超过函数总数**：`|A| ≤ |β|^|α|`。 -/
theorem card_le_pow_card (A : Finset (α → β)) :
    A.card ≤ (Fintype.card β) ^ (Fintype.card α) := by
  have h := Finset.card_le_univ A
  rwa [Fintype.card_fun] at h

/-- **`log|A| ≤ |α|·log|β|`**（`|β| ≥ 1`）。 -/
theorem log_card_le (A : Finset (α → β)) (hβ : 1 ≤ Fintype.card β) :
    Real.log (A.card : ℝ) ≤ (Fintype.card α : ℝ) * Real.log (Fintype.card β : ℝ) := by
  have hb : (0 : ℝ) ≤ Real.log (Fintype.card β : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hβ)
  rcases Nat.eq_zero_or_pos A.card with hA | hA
  · rw [hA, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hb
  · have h1 : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA
    have hle : (A.card : ℝ) ≤ (Fintype.card β : ℝ) ^ (Fintype.card α) := by
      have := card_le_pow_card A
      exact_mod_cast this
    have h2 := Real.log_le_log h1 hle
    have h3 : Real.log ((Fintype.card β : ℝ) ^ (Fintype.card α))
        = (Fintype.card α : ℝ) * Real.log (Fintype.card β : ℝ) := Real.log_pow _ _
    linarith

/-- **`log(3|A|²) ≤ log 3 + 2|α|·log|β|`**（`|β| ≥ 1`）：去掉平方与常数 3。 -/
theorem log_three_mul_sq_le (A : Finset (α → β)) (hβ : 1 ≤ Fintype.card β) :
    Real.log (3 * (A.card : ℝ) ^ 2)
      ≤ Real.log 3 + 2 * ((Fintype.card α : ℝ) * Real.log (Fintype.card β : ℝ)) := by
  have hb : (0 : ℝ) ≤ Real.log (Fintype.card β : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hβ)
  have hα : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos A.card with hA | hA
  · have h0 : Real.log (3 * (0 : ℝ) ^ 2) = 0 := by norm_num [Real.log_zero]
    have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    rw [hA, Nat.cast_zero, h0]
    nlinarith [mul_nonneg hα hb, h3]
  · have h1 : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA
    have hne1 : (3 : ℝ) ≠ 0 := by norm_num
    have hne2 : ((A.card : ℝ) ^ 2) ≠ 0 := by positivity
    have hmul : Real.log (3 * (A.card : ℝ) ^ 2)
        = Real.log 3 + Real.log ((A.card : ℝ) ^ 2) := Real.log_mul hne1 hne2
    have hpow : Real.log ((A.card : ℝ) ^ 2) = 2 * Real.log (A.card : ℝ) := by
      rw [Real.log_pow]
      push_cast
      ring
    have hcard := log_card_le A hβ
    linarith

/-- **`log 3 ≤ 2`**：`log 3 ≤ log 4 = 2 log 2 < 2`。 -/
theorem real_log_three_le_two : Real.log 3 ≤ 2 := by
  have h1 : (3 : ℝ) ≤ 4 := by norm_num
  have h2 : (0 : ℝ) < 3 := by norm_num
  have hl := Real.log_le_log h2 h1
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hl
  push_cast at hl
  linarith [Real.log_two_lt_d9]

/-- **只假设显式数值样本量**：`k ≥ t·(log 3 + 2|α|log|β|)` ⟹ `P[Bad] ≤ 1/3`。 -/
theorem bad_prob_le_third_of_card_bound (A : Finset (α → β)) (hA : A.Nonempty) {t q k : ℕ}
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t) (hβ : 1 ≤ Fintype.card β)
    (hk : (t : ℝ)
      * (Real.log 3 + 2 * ((Fintype.card α : ℝ) * Real.log (Fintype.card β : ℝ)))
      ≤ (k : ℝ)) :
    unifProb (Finset.univ.filter (fun s : Fin k → α => Bad A q k s)) ≤ 1 / 3 := by
  refine bad_prob_le_third_of_sample A hA ht hq ?_
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hlog := log_three_mul_sq_le A hβ
  have hm := mul_le_mul_of_nonneg_left hlog ht0
  linarith

/-- **论文的样本量 `k = 2t(log|A|+1)`**：`k ≥ t·(2 log|A| + 2)` ⟹ `P[Bad] ≤ 1/3`。 -/
theorem bad_prob_le_third_of_two_log (A : Finset (α → β)) (hA : A.Nonempty) {t q k : ℕ}
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t)
    (hk : (t : ℝ) * (2 * Real.log (A.card : ℝ) + 2) ≤ (k : ℝ)) :
    unifProb (Finset.univ.filter (fun s : Fin k → α => Bad A q k s)) ≤ 1 / 3 := by
  refine bad_prob_le_third_of_sample A hA ht hq ?_
  have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  have hlogA : (0 : ℝ) ≤ Real.log (A.card : ℝ) := Real.log_nonneg hA1
  have hpos : (0 : ℝ) < (A.card : ℝ) := by linarith
  have hne1 : (3 : ℝ) ≠ 0 := by norm_num
  have hne2 : ((A.card : ℝ) ^ 2) ≠ 0 := by positivity
  have hmul : Real.log (3 * (A.card : ℝ) ^ 2)
      = Real.log 3 + Real.log ((A.card : ℝ) ^ 2) := Real.log_mul hne1 hne2
  have hpow : Real.log ((A.card : ℝ) ^ 2) = 2 * Real.log (A.card : ℝ) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hstep : Real.log (3 * (A.card : ℝ) ^ 2) ≤ 2 * Real.log (A.card : ℝ) + 2 := by
    linarith [real_log_three_le_two]
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hm := mul_le_mul_of_nonneg_left hstep ht0
  linarith

/-- **论文样本量下的好样本存在性**。 -/
theorem exists_good_sample_of_two_log (A : Finset (α → β)) (hA : A.Nonempty) {t q k : ℕ}
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t)
    (hk : (t : ℝ) * (2 * Real.log (A.card : ℝ) + 2) ≤ (k : ℝ)) :
    ∃ s : Fin k → α, ¬ Bad A q k s := by
  have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  have hlogA : (0 : ℝ) ≤ Real.log (A.card : ℝ) := Real.log_nonneg hA1
  have hpos : (0 : ℝ) < (A.card : ℝ) := by linarith
  have hne1 : (3 : ℝ) ≠ 0 := by norm_num
  have hne2 : ((A.card : ℝ) ^ 2) ≠ 0 := by positivity
  have hmul : Real.log (3 * (A.card : ℝ) ^ 2)
      = Real.log 3 + Real.log ((A.card : ℝ) ^ 2) := Real.log_mul hne1 hne2
  have hpow : Real.log ((A.card : ℝ) ^ 2) = 2 * Real.log (A.card : ℝ) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hstep : Real.log (3 * (A.card : ℝ) ^ 2) ≤ 2 * Real.log (A.card : ℝ) + 2 := by
    linarith [real_log_three_le_two]
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hk' : (t : ℝ) * Real.log (3 * (A.card : ℝ) ^ 2) ≤ (k : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hstep ht0
    linarith
  have hprob := good_prob_ge_two_thirds_of_sample A hA ht hq hk'
  have hpos' : 0 < unifProb (Finset.univ.filter (fun s : Fin k → α => ¬ Bad A q k s)) := by
    linarith
  obtain ⟨s, hs⟩ := exists_of_unifProb_pos hpos'
  exact ⟨s, (Finset.mem_filter.mp hs).2⟩

end DLMST