import DLMST.ProbCard

/-!
# 第 271 批：与论文样本量的对应——`k = 2t(⌈log|A|⌉+1)` 一个数同时够两件事

`Sampling.lean` 的 `claim312` 用 `k = 2t(⌈log|A|⌉+1)` 通过计数得到一个分离集 `S`（`|S| ≤ k`），
`sample_budget` 用同一个 `k` 证明 `|A|²(1−1/t)^k < 1`。第 267–269 批的概率结论则以
`k ≥ t(2log|A|+2)` 为条件。本批把两者**对齐**：

* `paperK t N := 2t(⌈log N⌉+1)`——与 `claim312` 中 `S.card` 上界逐字相同的表达式；
* `log_three_mul_sq_le_two_log`：`A` 非空时 `log(3|A|²) ≤ 2log|A| + 2`（`log 3 ≤ 2`）；
* `sample_le_paperK`：`t(2log|A|+2) ≤ paperK t |A|`（`Nat.le_ceil`）；
* `bad_prob_le_third_of_paperK`／`good_prob_ge_two_thirds_of_paperK`／`exists_good_sample_of_paperK`：
  在 `k := paperK t |A|` 处的概率界与好样本存在性；
* **`claim312_correspondence`**：同一个 `paperK t |A|` 既是好样本的长度，又是分离集的基数上界
  ——论文 Claim 3.12 的两半在同一 `k` 上机检。

**诚实边界**：本批只保证「同一个 `k` 同时够用」，不保证 `k` 本身是 `O(t√(mn))`。第 273 批
（`ProbHistory.lean`）把这一步补上：以 `HistoryCount.log_card_histories_le` 的对数界 `L` 定义
`paperKOfLog t L`，`paperK_le_paperKOfLog` 证本批的 `paperK t |A|` 被它覆盖，
`claim312_histories_prob_real` 给出 `|S| ≤ 2t(2L+4)` 的显式常数。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty α]

/-- 论文的样本量 `k = 2t(⌈log N⌉ + 1)`，与 `claim312` 的 `S.card` 上界同一表达式。 -/
noncomputable def paperK (t N : ℕ) : ℕ := 2 * t * (Nat.ceil (Real.log (N : ℝ)) + 1)

/-- **`log(3|A|²) ≤ 2log|A| + 2`**（`A` 非空）：消去常数 3。 -/
theorem log_three_mul_sq_le_two_log (A : Finset (α → β)) (hA : A.Nonempty) :
    Real.log (3 * (A.card : ℝ) ^ 2) ≤ 2 * Real.log (A.card : ℝ) + 2 := by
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
  linarith [real_log_three_le_two]

/-- **`t(2log|A|+2) ≤ paperK t |A|`**：论文的 `k` 满足第 269 批的样本条件。 -/
theorem sample_le_paperK (A : Finset (α → β)) {t : ℕ} :
    (t : ℝ) * (2 * Real.log (A.card : ℝ) + 2) ≤ (paperK t A.card : ℝ) := by
  have hlog : Real.log (A.card : ℝ) ≤ (Nat.ceil (Real.log (A.card : ℝ)) : ℝ) := Nat.le_ceil _
  have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hstep : 2 * Real.log (A.card : ℝ) + 2
      ≤ 2 * (Nat.ceil (Real.log (A.card : ℝ)) : ℝ) + 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep ht
  calc (t : ℝ) * (2 * Real.log (A.card : ℝ) + 2)
      ≤ (t : ℝ) * (2 * (Nat.ceil (Real.log (A.card : ℝ)) : ℝ) + 2) := hmul
    _ = (paperK t A.card : ℝ) := by
        unfold paperK
        push_cast
        ring

/-- **论文 `k` 处的概率界**：`k = 2t(⌈log|A|⌉+1)` 时 `P[Bad] ≤ 1/3`。 -/
theorem bad_prob_le_third_of_paperK (A : Finset (α → β)) (hA : A.Nonempty) {t q : ℕ}
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t) :
    unifProb (Finset.univ.filter
      (fun s : Fin (paperK t A.card) → α => Bad A q (paperK t A.card) s)) ≤ 1 / 3 :=
  bad_prob_le_third_of_two_log (k := paperK t A.card) A hA ht hq (sample_le_paperK (t := t) A)

/-- **论文 `k` 处的好样本概率 ≥ 2/3**。 -/
theorem good_prob_ge_two_thirds_of_paperK (A : Finset (α → β)) (hA : A.Nonempty) {t q : ℕ}
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t) :
    (2 / 3 : ℝ) ≤
      unifProb (Finset.univ.filter
        (fun s : Fin (paperK t A.card) → α => ¬ Bad A q (paperK t A.card) s)) := by
  refine good_prob_ge_two_thirds_of_sample (k := paperK t A.card) A hA ht hq ?_
  have h1 : (t : ℝ) * Real.log (3 * (A.card : ℝ) ^ 2)
      ≤ (t : ℝ) * (2 * Real.log (A.card : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left (log_three_mul_sq_le_two_log A hA) (Nat.cast_nonneg t)
  linarith [sample_le_paperK (t := t) A]

/-- **论文 `k` 处的好样本存在性**。 -/
theorem exists_good_sample_of_paperK (A : Finset (α → β)) (hA : A.Nonempty) {t q : ℕ}
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t) :
    ∃ s : Fin (paperK t A.card) → α, ¬ Bad A q (paperK t A.card) s :=
  exists_good_sample_of_two_log (k := paperK t A.card) A hA ht hq (sample_le_paperK (t := t) A)

/-- **Claim 3.12 的对应**：同一个 `paperK t |A|` 既给出好样本，又给出分离集
（`S.card ≤ paperK t |A|` 且 `S` 分离 `A` 中任意一对）。 -/
theorem claim312_correspondence (A : Finset (α → β)) (hA : A.Nonempty) (t q : ℕ)
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t) :
    (∃ s : Fin (paperK t A.card) → α, ¬ Bad A q (paperK t A.card) s) ∧
    ∃ S : Finset α, S.card ≤ paperK t A.card ∧
      ∀ a ∈ A, ∀ b ∈ A, (∀ x ∈ S, a x = b x) →
        (Finset.univ.filter (fun x => a x ≠ b x)).card ≤ q := by
  constructor
  · exact exists_good_sample_of_paperK A hA ht hq
  · obtain ⟨S, hcard, hsep⟩ := claim312 A t q ht hq
    exact ⟨S, by unfold paperK; exact hcard, hsep⟩

end DLMST