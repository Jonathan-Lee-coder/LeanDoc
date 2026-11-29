import DLMST.ProbUnion

/-!
# 第 267 批：Claim 3.12 的定量收尾——成功概率 ≥ 2/3

`ProbUnion.lean` 把 Claim 3.12 推到 `P[bad] ≤ |A|²·(1 − 1/t)^k`，但没走「指数化」这一步，
所以「取多大 `k` 才够」在机检里是空的。本批补上：

* `one_sub_pow_le_exp_neg`：`0 ≤ x ≤ 1` 时 `(1 − x)^k ≤ e^{−kx}`（`log(1−x) ≤ −x` + `exp` 单调）；
* `bad_prob_le_exp`：`P[bad] ≤ |A|²·e^{−k/t}`（代入 `x = 1/t`，`t ≥ 2`）；
* `bad_prob_le_third`：若 `3|A|² ≤ e^{k/t}`，则 `P[bad] ≤ 1/3`；
* `bad_prob_le_third_of_sample`：若 `k ≥ t·log(3|A|²)`（`A` 非空），则 `P[bad] ≤ 1/3`——
  即论文的「`k` 个样本以概率 ≥ 2/3 是好的」，样本量 `k = t·log(3|A|²)`。

**诚实边界**：这是 Claim 3.12 的概率陈述（B4 的旁路）；候选族 `A` 的规模 `|A| ≤ n^{O(t)}`
这一步（把 `log(3|A|²)` 写成 `O(t log n)`）仍属别的模块的计数，本批不涉及；算法仍是确定性的
（好样本只用来证明好调度**存在**）。B1／B2 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

/-- **`(1 − x)^k ≤ e^{−kx}`**（`0 ≤ x ≤ 1`）。 -/
theorem one_sub_pow_le_exp_neg (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k ≤ Real.exp (-(k : ℝ) * x) := by
  rcases eq_or_lt_of_le hx1 with h | h
  · subst h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp
    · have h0 : (1 - (1 : ℝ)) ^ k = 0 := by
        rw [show (1 : ℝ) - 1 = 0 by norm_num, zero_pow hk.ne']
      rw [h0]
      exact (Real.exp_pos _).le
  · have hpos : (0 : ℝ) < 1 - x := by linarith
    have hlog : Real.log (1 - x) ≤ -x := by
      have h := Real.log_le_sub_one_of_pos hpos
      linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc (1 - x) ^ k = Real.exp (Real.log ((1 - x) ^ k)) :=
          (Real.exp_log (pow_pos hpos k)).symm
      _ = Real.exp ((k : ℝ) * Real.log (1 - x)) := by rw [Real.log_pow]
      _ ≤ Real.exp ((k : ℝ) * (-x)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith
      _ = Real.exp (-(k : ℝ) * x) := by ring_nf

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] [Nonempty α]

/-- **`P[bad] ≤ |A|²·e^{−k/t}`**：Claim 3.12 的指数形式。 -/
theorem bad_prob_le_exp (A : Finset (α → β)) {t q k : ℕ} (ht : 2 ≤ t)
    (hq : q = Fintype.card α / t) :
    unifProb (Finset.univ.filter (fun s : Fin k → α => Bad A q k s)) ≤
      (A.card : ℝ) ^ 2 * Real.exp (-(k : ℝ) / (t : ℝ)) := by
  have ht0 : (0 : ℝ) < (t : ℝ) := by
    have : (0 : ℕ) < t := by omega
    exact_mod_cast this
  have hx0 : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
  have hx1 : 1 / (t : ℝ) ≤ 1 := by
    rw [div_le_one ht0]
    have : (1 : ℕ) ≤ t := by omega
    exact_mod_cast this
  have hpow := one_sub_pow_le_exp_neg (1 / (t : ℝ)) hx0 hx1 k
  have hA2 : (0 : ℝ) ≤ (A.card : ℝ) ^ 2 := by positivity
  have h1 : (A.card : ℝ) ^ 2 * (1 - 1 / (t : ℝ)) ^ k
      ≤ (A.card : ℝ) ^ 2 * Real.exp (-(k : ℝ) * (1 / (t : ℝ))) :=
    mul_le_mul_of_nonneg_left hpow hA2
  have h2 : (A.card : ℝ) ^ 2 * Real.exp (-(k : ℝ) * (1 / (t : ℝ)))
      = (A.card : ℝ) ^ 2 * Real.exp (-(k : ℝ) / (t : ℝ)) := by
    congr 2
    rw [mul_one_div]
  linarith [bad_prob_le_union (k := k) A ht hq, h1, h2]

/-- **`3|A|² ≤ e^{k/t}` ⟹ `P[bad] ≤ 1/3`**。 -/
theorem bad_prob_le_third (A : Finset (α → β)) {t q k : ℕ} (ht : 2 ≤ t)
    (hq : q = Fintype.card α / t)
    (hbig : 3 * (A.card : ℝ) ^ 2 ≤ Real.exp ((k : ℝ) / (t : ℝ))) :
    unifProb (Finset.univ.filter (fun s : Fin k → α => Bad A q k s)) ≤ 1 / 3 := by
  have ht0 : (0 : ℝ) < (t : ℝ) := by
    have : (0 : ℕ) < t := by omega
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos A.card with hA | hA
  · have hz : (A.card : ℝ) ^ 2 = 0 := by rw [hA]; norm_num
    have hb := bad_prob_le_exp (k := k) A ht hq
    rw [hz, zero_mul] at hb
    linarith
  · have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA
    have hA2pos : (0 : ℝ) < (A.card : ℝ) ^ 2 := by positivity
    have hexp_pos : (0 : ℝ) < Real.exp ((k : ℝ) / (t : ℝ)) := Real.exp_pos _
    have hinv : Real.exp (-(k : ℝ) / (t : ℝ)) ≤ 1 / (3 * (A.card : ℝ) ^ 2) := by
      have hneg : Real.exp (-(k : ℝ) / (t : ℝ)) = (Real.exp ((k : ℝ) / (t : ℝ)))⁻¹ := by
        rw [← Real.exp_neg]
        ring_nf
      rw [hneg]
      have h3 : (0 : ℝ) < 3 * (A.card : ℝ) ^ 2 := by positivity
      simpa [one_div] using (inv_le_inv₀ hexp_pos h3).mpr hbig
    have hmul : (A.card : ℝ) ^ 2 * Real.exp (-(k : ℝ) / (t : ℝ))
        ≤ (A.card : ℝ) ^ 2 * (1 / (3 * (A.card : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hinv hA2pos.le
    have hval : (A.card : ℝ) ^ 2 * (1 / (3 * (A.card : ℝ) ^ 2)) = 1 / 3 := by
      field_simp
    rw [hval] at hmul
    exact (bad_prob_le_exp (k := k) A ht hq).trans hmul

/-- **样本量 `k ≥ t·log(3|A|²)` 时 `P[bad] ≤ 1/3`**（`A` 非空）：Claim 3.12 的「成功概率 ≥ 2/3」。 -/
theorem bad_prob_le_third_of_sample (A : Finset (α → β)) (hA : A.Nonempty) {t q k : ℕ}
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t)
    (hk : (t : ℝ) * Real.log (3 * (A.card : ℝ) ^ 2) ≤ (k : ℝ)) :
    unifProb (Finset.univ.filter (fun s : Fin k → α => Bad A q k s)) ≤ 1 / 3 := by
  have ht0 : (0 : ℝ) < (t : ℝ) := by
    have : (0 : ℕ) < t := by omega
    exact_mod_cast this
  have hApos : (0 : ℝ) < (A.card : ℝ) := by
    have := Finset.card_pos.mpr hA
    exact_mod_cast this
  have h3pos : (0 : ℝ) < 3 * (A.card : ℝ) ^ 2 := by positivity
  have hlog : Real.log (3 * (A.card : ℝ) ^ 2) ≤ (k : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ ht0]
    linarith
  have hexp : 3 * (A.card : ℝ) ^ 2 ≤ Real.exp ((k : ℝ) / (t : ℝ)) := by
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log h3pos] at h
  exact bad_prob_le_third A ht hq hexp

end DLMST