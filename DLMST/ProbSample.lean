import DLMST.ProbThird

/-!
# 第 268 批：好样本的存在性——样本量取到具体值

第 267 批给出了「`k ≥ t·log(3|A|²)` 时 `P[Bad] ≤ 1/3`」，但 `k` 还是参数。本批把它取成
`k = ⌈t·log(3|A|²)⌉`（前提自动满足），并把结论翻到补集一侧：

* `bad_prob_le_third_of_ceil`：`k = ⌈t·log(3|A|²)⌉` 时 `P[Bad] ≤ 1/3`；
* `good_prob_ge_two_thirds`：`3|A|² ≤ e^{k/t}` 时 `P[好样本] ≥ 2/3`（补集概率）；
* `good_prob_ge_two_thirds_of_sample`：`k ≥ t·log(3|A|²)` 时同上；
* `exists_good_sample`：`A` 非空、`k ≥ t·log(3|A|²)` 时**存在**好样本 `s : Fin k → α`
  （`P[好] ≥ 2/3 > 0` ⟹ 事件非空，`exists_of_unifProb_pos`）。

**诚实边界**：这是 Claim 3.12 的「采样存在好样本」半段，供确定性算法做论证用（B4）；
候选族规模 `|A| ≤ n^{O(t)}` 的计数仍未写；好样本到好调度的转化仍是别的模块；B1／B2 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] [Nonempty α]

/-- 把第 267 批的样本量取成上整：`k = ⌈t·log(3|A|²)⌉`，前提自动成立。 -/
theorem bad_prob_le_third_of_ceil (A : Finset (α → β)) (hA : A.Nonempty) {t q : ℕ}
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t) :
    unifProb (Finset.univ.filter
      (fun s : Fin (Nat.ceil ((t : ℝ) * Real.log (3 * (A.card : ℝ) ^ 2))) → α =>
        Bad A q (Nat.ceil ((t : ℝ) * Real.log (3 * (A.card : ℝ) ^ 2))) s)) ≤ 1 / 3 := by
  exact bad_prob_le_third_of_sample (k := Nat.ceil ((t : ℝ) * Real.log (3 * (A.card : ℝ) ^ 2)))
    A hA ht hq (Nat.le_ceil _)

/-- **好样本概率 ≥ 2/3**（`3|A|² ≤ e^{k/t}`）：坏事件补集的概率。 -/
theorem good_prob_ge_two_thirds (A : Finset (α → β)) {t q k : ℕ} (ht : 2 ≤ t)
    (hq : q = Fintype.card α / t)
    (hbig : 3 * (A.card : ℝ) ^ 2 ≤ Real.exp ((k : ℝ) / (t : ℝ))) :
    (2 / 3 : ℝ) ≤ unifProb (Finset.univ.filter (fun s : Fin k → α => ¬ Bad A q k s)) := by
  set bad : Finset (Fin k → α) := Finset.univ.filter (fun s => Bad A q k s) with hbad
  set good : Finset (Fin k → α) := Finset.univ.filter (fun s => ¬ Bad A q k s) with hgood
  have hgood_eq : good = Finset.univ \ bad := by
    ext x
    rw [hgood, hbad]
    simp [Finset.mem_sdiff, Finset.mem_filter]
  have hN : (Fintype.card (Fin k → α) : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := Fin k → α)
    exact_mod_cast this.ne'
  have hval : unifProb good = 1 - unifProb bad := by
    unfold unifProb
    rw [hgood_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Nat.cast_sub (Finset.card_le_univ bad)]
    field_simp [hN]
  have hb : unifProb bad ≤ 1 / 3 := bad_prob_le_third (k := k) A ht hq hbig
  rw [hval]
  linarith

/-- **好样本概率 ≥ 2/3**（`k ≥ t·log(3|A|²)`，`A` 非空）。 -/
theorem good_prob_ge_two_thirds_of_sample (A : Finset (α → β)) (hA : A.Nonempty) {t q k : ℕ}
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t)
    (hk : (t : ℝ) * Real.log (3 * (A.card : ℝ) ^ 2) ≤ (k : ℝ)) :
    (2 / 3 : ℝ) ≤ unifProb (Finset.univ.filter (fun s : Fin k → α => ¬ Bad A q k s)) := by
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
  exact good_prob_ge_two_thirds A ht hq hexp

/-- **好样本存在**：`A` 非空、`k ≥ t·log(3|A|²)` 时存在 `s : Fin k → α` 避开所有坏事件。 -/
theorem exists_good_sample (A : Finset (α → β)) (hA : A.Nonempty) {t q k : ℕ}
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t)
    (hk : (t : ℝ) * Real.log (3 * (A.card : ℝ) ^ 2) ≤ (k : ℝ)) :
    ∃ s : Fin k → α, ¬ Bad A q k s := by
  have hprob := good_prob_ge_two_thirds_of_sample A hA ht hq hk
  have hpos : 0 < unifProb (Finset.univ.filter (fun s : Fin k → α => ¬ Bad A q k s)) := by
    linarith
  obtain ⟨s, hs⟩ := exists_of_unifProb_pos hpos
  exact ⟨s, (Finset.mem_filter.mp hs).2⟩

end DLMST