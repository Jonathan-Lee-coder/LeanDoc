import DLMST.ProbPaperK
import DLMST.SamplingCount

/-!
# 第二百七十三批：Lemma 3.10 的对数界进入概率层（ProbHistory）

第 267–272 批在**一般**候选族 `A : Finset (α → β)` 上机检了 Claim 3.12 的概率侧，样本量
`paperK t |A| = 2t(⌈log|A|⌉+1)`；第 269 批另用 `|A| ≤ |β|^|α|` 给出了 `|A|` 的一个上界。
第 171 批（`SamplingCount`）已把 Lemma 3.10 的历史计数 `log|H| ≤ t²(2√(2mn)+4√(m(n−1)))`
与 Claim 3.12 的**组合**侧接上，但概率侧始终没有吃过这个对数界。本批补上这一环：

* `log_three_mul_sq_le_two_log_of_log_le`：`log|A| ≤ L ⟹ log(3|A|²) ≤ 2L + 2`；
* `paperKOfLog t L := 2t(⌈2L+2⌉+1)`：以**对数界**（而非 `|A|` 的函数总数）给出的样本量；
* `sample_le_paperKOfLog`：`t(2L+2) ≤ paperKOfLog t L`；
* `bad_prob_le_third_of_log_bound`／`good_prob_ge_two_thirds_of_log_bound`／
  `exists_good_sample_of_log_bound`：在 `log|A| ≤ L` 下的概率三件（任意 `k ≥ t(2L+2)`）；
* `bad_prob_le_third_of_paperKOfLog`／`exists_good_sample_of_paperKOfLog`：在 `k := paperKOfLog t L` 处；
* `claim312_of_paperKOfLog`：同一 `k` 上「好样本存在」与「分离集 ≤ k」并存；
* `paperK_le_paperKOfLog`：第 271 批的 `paperK t |A|` 不超过本批的 `paperKOfLog t L`
  （`log|A| ≤ L` 时），故本批是第 271 批的加强，不是替代；
* **历史层**：`log_card_image_le_historyLogBound`（`A = Hs.image prefVec` 时 `log|A| ≤ L`，
  `L := historyLogBound V E t`）、`exists_good_sample_of_histories`、
  `claim312_histories_prob`（好样本与分离集在同一 `k` 上）、`claim312_histories_prob_real`
  （`|S| ≤ 2t(2L+4)`，即论文的 `O(t·t²√(mn))`，常数全部显式）。

**诚实边界**：`Legal` 仍是 Lemma 3.10 的计数域；「实际调度产生的历史落在该域内」归 §3.4 过程侧
（B1/B2 不变）。本批只把**验证过的**对数界 `log_card_histories_le` 送进**验证过的**概率层，
不新增任何前提。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section Log

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **`log(3|A|²) ≤ 2L + 2`**（`A` 非空，`log|A| ≤ L`）：把第 271 批的 `log 3 ≤ 2` 换成
对数界本身，不再需要 `|A|` 的具体值。 -/
theorem log_three_mul_sq_le_two_log_of_log_le (A : Finset (α → β)) (hA : A.Nonempty)
    {L : ℝ} (hlog : Real.log (A.card : ℝ) ≤ L) :
    Real.log (3 * (A.card : ℝ) ^ 2) ≤ 2 * L + 2 := by
  have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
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

/-- 以**对数界**给出的样本量：`k = 2t(⌈2L+2⌉+1)`。 -/
noncomputable def paperKOfLog (t : ℕ) (L : ℝ) : ℕ := 2 * t * (Nat.ceil (2 * L + 2) + 1)

/-- `t(2L+2) ≤ paperKOfLog t L`。 -/
theorem sample_le_paperKOfLog {t : ℕ} {L : ℝ} :
    (t : ℝ) * (2 * L + 2) ≤ (paperKOfLog t L : ℝ) := by
  have hc : 2 * L + 2 ≤ (Nat.ceil (2 * L + 2) : ℝ) := Nat.le_ceil _
  have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hstep : 2 * L + 2 ≤ 2 * (Nat.ceil (2 * L + 2) : ℝ) + 2 := by linarith
  have hm := mul_le_mul_of_nonneg_left hstep ht
  calc (t : ℝ) * (2 * L + 2)
      ≤ (t : ℝ) * (2 * (Nat.ceil (2 * L + 2) : ℝ) + 2) := hm
    _ = (paperKOfLog t L : ℝ) := by
        unfold paperKOfLog
        push_cast
        ring

/-- **本批的 `k` 覆盖第 271 批的 `k`**：`log|A| ≤ L` 时 `paperK t |A| ≤ paperKOfLog t L`。 -/
theorem paperK_le_paperKOfLog (A : Finset (α → β)) (hA : A.Nonempty) {t : ℕ} {L : ℝ}
    (hlog : Real.log (A.card : ℝ) ≤ L) :
    paperK t A.card ≤ paperKOfLog t L := by
  have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  have hL0 : (0 : ℝ) ≤ L := (Real.log_nonneg hA1).trans hlog
  have hceil : Nat.ceil (Real.log (A.card : ℝ)) ≤ Nat.ceil (2 * L + 2) := by
    apply Nat.ceil_le.mpr
    have h1 : 2 * L + 2 ≤ (Nat.ceil (2 * L + 2) : ℝ) := Nat.le_ceil _
    linarith
  unfold paperK paperKOfLog
  exact Nat.mul_le_mul_left (2 * t) (Nat.add_le_add_right hceil 1)

/-- `paperKOfLog t L ≤ 2t(2L+4)`（`L ≥ 0`）：论文的 `O(tL)`，常数显式。 -/
theorem paperKOfLog_le_real {t : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    (paperKOfLog t L : ℝ) ≤ 2 * (t : ℝ) * (2 * L + 4) := by
  have hc : (Nat.ceil (2 * L + 2) : ℝ) < 2 * L + 2 + 1 :=
    Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * L + 2)
  have hstep : (Nat.ceil (2 * L + 2) : ℝ) + 1 ≤ 2 * L + 4 := by linarith
  rw [show ((paperKOfLog t L : ℕ) : ℝ)
      = 2 * (t : ℝ) * ((Nat.ceil (2 * L + 2) : ℝ) + 1) by
    unfold paperKOfLog
    push_cast
    ring]
  exact mul_le_mul_of_nonneg_left hstep (by positivity)

end Log

section Prob

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty α]

/-- **`log|A| ≤ L` 下的坏事件概率界**：`k ≥ t(2L+2)` 时 `P[Bad] ≤ 1/3`。 -/
theorem bad_prob_le_third_of_log_bound (A : Finset (α → β)) (hA : A.Nonempty) {t q k : ℕ}
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t) {L : ℝ}
    (hlog : Real.log (A.card : ℝ) ≤ L)
    (hk : (t : ℝ) * (2 * L + 2) ≤ (k : ℝ)) :
    unifProb (Finset.univ.filter (fun s : Fin k → α => Bad A q k s)) ≤ 1 / 3 := by
  refine bad_prob_le_third_of_two_log (k := k) A hA ht hq ?_
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hstep : 2 * Real.log (A.card : ℝ) + 2 ≤ 2 * L + 2 := by linarith
  have hm := mul_le_mul_of_nonneg_left hstep ht0
  linarith

/-- **`log|A| ≤ L` 下的好样本概率 ≥ 2/3**。 -/
theorem good_prob_ge_two_thirds_of_log_bound (A : Finset (α → β)) (hA : A.Nonempty)
    {t q k : ℕ} (ht : 2 ≤ t) (hq : q = Fintype.card α / t) {L : ℝ}
    (hlog : Real.log (A.card : ℝ) ≤ L)
    (hk : (t : ℝ) * (2 * L + 2) ≤ (k : ℝ)) :
    (2 / 3 : ℝ) ≤ unifProb (Finset.univ.filter (fun s : Fin k → α => ¬ Bad A q k s)) := by
  refine good_prob_ge_two_thirds_of_sample (k := k) A hA ht hq ?_
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have h1 := log_three_mul_sq_le_two_log_of_log_le A hA hlog
  have hm := mul_le_mul_of_nonneg_left h1 ht0
  linarith

/-- **`log|A| ≤ L` 下的好样本存在性**。 -/
theorem exists_good_sample_of_log_bound (A : Finset (α → β)) (hA : A.Nonempty)
    {t q k : ℕ} (ht : 2 ≤ t) (hq : q = Fintype.card α / t) {L : ℝ}
    (hlog : Real.log (A.card : ℝ) ≤ L)
    (hk : (t : ℝ) * (2 * L + 2) ≤ (k : ℝ)) :
    ∃ s : Fin k → α, ¬ Bad A q k s := by
  have h1 := log_three_mul_sq_le_two_log_of_log_le A hA hlog
  have hk' : (t : ℝ) * Real.log (3 * (A.card : ℝ) ^ 2) ≤ (k : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg t)
    linarith
  exact exists_good_sample A hA ht hq hk'

/-- 在 `k := paperKOfLog t L` 处的坏事件概率界。 -/
theorem bad_prob_le_third_of_paperKOfLog (A : Finset (α → β)) (hA : A.Nonempty) {t q : ℕ}
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t) {L : ℝ}
    (hlog : Real.log (A.card : ℝ) ≤ L) :
    unifProb (Finset.univ.filter
      (fun s : Fin (paperKOfLog t L) → α => Bad A q (paperKOfLog t L) s)) ≤ 1 / 3 :=
  bad_prob_le_third_of_log_bound A hA ht hq hlog sample_le_paperKOfLog

/-- 在 `k := paperKOfLog t L` 处的好样本存在性。 -/
theorem exists_good_sample_of_paperKOfLog (A : Finset (α → β)) (hA : A.Nonempty) {t q : ℕ}
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t) {L : ℝ}
    (hlog : Real.log (A.card : ℝ) ≤ L) :
    ∃ s : Fin (paperKOfLog t L) → α, ¬ Bad A q (paperKOfLog t L) s :=
  exists_good_sample_of_log_bound A hA ht hq hlog sample_le_paperKOfLog

/-- **Claim 3.12 与 Lemma 3.10 的对数对应**：同一 `paperKOfLog t L` 既是好样本的长度，
又是分离集的基数上界（`log|A| ≤ L`，`L ≥ 0`）。 -/
theorem claim312_of_paperKOfLog (A : Finset (α → β)) (hA : A.Nonempty) (t q : ℕ)
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t) {L : ℝ} (hL : 0 ≤ L)
    (hlog : Real.log (A.card : ℝ) ≤ L) :
    (∃ s : Fin (paperKOfLog t L) → α, ¬ Bad A q (paperKOfLog t L) s) ∧
    ∃ S : Finset α, S.card ≤ paperKOfLog t L ∧
      ∀ a ∈ A, ∀ b ∈ A, (∀ x ∈ S, a x = b x) →
        (Finset.univ.filter (fun x => a x ≠ b x)).card ≤ q := by
  refine ⟨exists_good_sample_of_paperKOfLog A hA ht hq hlog, ?_⟩
  have hlog2 : Real.log (A.card : ℝ) ≤ 2 * L + 2 := by linarith
  obtain ⟨S, hS, hprop⟩ := claim312_of_log_le A t q ht hq
    (L := 2 * L + 2) hlog2
  exact ⟨S, by simpa [paperKOfLog] using hS, hprop⟩

end Prob

section History

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
  {G : WGraph V E} {t : ℕ}

/-- **Lemma 3.10 直接给候选族的对数界**：`A = Hs.image prefVec` 时 `log|A| ≤ historyLogBound`。 -/
theorem log_card_image_le_historyLogBound (e₀ : E) (Hs : Finset (History V E t))
    (hleg : ∀ H ∈ Hs, Legal (G := G) e₀ (Fintype.card V) H) (hpos : 0 < Hs.card) :
    Real.log ((Hs.image prefVec).card : ℝ) ≤ historyLogBound V E t := by
  have hlog := log_card_histories_le (G := G) e₀ Hs hleg hpos
  have himg : (Hs.image prefVec).card ≤ Hs.card := Finset.card_image_le
  have hne : (Hs.image prefVec).Nonempty := by
    obtain ⟨H, hH⟩ := Finset.card_pos.mp hpos
    exact ⟨prefVec H, Finset.mem_image.mpr ⟨H, hH, rfl⟩⟩
  have hpos' : (0 : ℝ) < ((Hs.image prefVec).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have himgR : ((Hs.image prefVec).card : ℝ) ≤ (Hs.card : ℝ) := by
    exact_mod_cast himg
  exact (Real.log_le_log hpos' himgR).trans hlog

/-- `log(3|A|²)` 在历史族上的界，`A = Hs.image prefVec`。 -/
theorem log_three_mul_sq_le_histories (e₀ : E) (Hs : Finset (History V E t))
    (hleg : ∀ H ∈ Hs, Legal (G := G) e₀ (Fintype.card V) H) (hpos : 0 < Hs.card) :
    Real.log (3 * ((Hs.image prefVec).card : ℝ) ^ 2) ≤
      2 * historyLogBound V E t + 2 := by
  have hne : (Hs.image prefVec).Nonempty := by
    obtain ⟨H, hH⟩ := Finset.card_pos.mp hpos
    exact ⟨prefVec H, Finset.mem_image.mpr ⟨H, hH, rfl⟩⟩
  exact log_three_mul_sq_le_two_log_of_log_le _ hne
    (log_card_image_le_historyLogBound e₀ Hs hleg hpos)

/-- **历史层的好样本存在性**（`k = paperKOfLog t (historyLogBound V E t)`）。 -/
theorem exists_good_sample_of_histories (e₀ : E) (Hs : Finset (History V E t))
    (hleg : ∀ H ∈ Hs, Legal (G := G) e₀ (Fintype.card V) H) (hpos : 0 < Hs.card)
    (ht : 2 ≤ t) (q : ℕ) (hq : q = Fintype.card (E × Fin t × Fin t) / t) :
    ∃ s : Fin (paperKOfLog t (historyLogBound V E t)) → (E × Fin t × Fin t),
      ¬ Bad (Hs.image prefVec) q (paperKOfLog t (historyLogBound V E t)) s := by
  haveI : Nonempty (E × Fin t × Fin t) :=
    ⟨(Classical.arbitrary E, ⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hne : (Hs.image prefVec).Nonempty := by
    obtain ⟨H, hH⟩ := Finset.card_pos.mp hpos
    exact ⟨prefVec H, Finset.mem_image.mpr ⟨H, hH, rfl⟩⟩
  exact exists_good_sample_of_paperKOfLog (Hs.image prefVec) hne ht hq
    (log_card_image_le_historyLogBound e₀ Hs hleg hpos)

/-- **Lemma 3.10 + Claim 3.12，概率侧**：同一 `k = paperKOfLog t L` 上，好样本存在，
且分离集大小 `≤ k`（`L = historyLogBound V E t`）。 -/
theorem claim312_histories_prob (e₀ : E) (Hs : Finset (History V E t))
    (hleg : ∀ H ∈ Hs, Legal (G := G) e₀ (Fintype.card V) H) (hpos : 0 < Hs.card)
    (ht : 2 ≤ t) (q : ℕ) (hq : q = Fintype.card (E × Fin t × Fin t) / t) :
    (∃ s : Fin (paperKOfLog t (historyLogBound V E t)) → (E × Fin t × Fin t),
      ¬ Bad (Hs.image prefVec) q (paperKOfLog t (historyLogBound V E t)) s) ∧
    (∃ S : Finset (E × Fin t × Fin t),
      S.card ≤ paperKOfLog t (historyLogBound V E t) ∧
      ∀ a ∈ Hs.image prefVec, ∀ b ∈ Hs.image prefVec, (∀ x ∈ S, a x = b x) →
        (Finset.univ.filter (fun x => a x ≠ b x)).card ≤ q) := by
  haveI : Nonempty (E × Fin t × Fin t) :=
    ⟨(Classical.arbitrary E, ⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hne : (Hs.image prefVec).Nonempty := by
    obtain ⟨H, hH⟩ := Finset.card_pos.mp hpos
    exact ⟨prefVec H, Finset.mem_image.mpr ⟨H, hH, rfl⟩⟩
  exact claim312_of_paperKOfLog (Hs.image prefVec) hne t q ht hq
    (historyLogBound_nonneg V E t) (log_card_image_le_historyLogBound e₀ Hs hleg hpos)

/-- **实数形式**：分离集 `|S| ≤ 2t(2L+4)`，即论文的 `O(t·t²√(mn))`。 -/
theorem claim312_histories_prob_real (e₀ : E) (Hs : Finset (History V E t))
    (hleg : ∀ H ∈ Hs, Legal (G := G) e₀ (Fintype.card V) H) (hpos : 0 < Hs.card)
    (ht : 2 ≤ t) (q : ℕ) (hq : q = Fintype.card (E × Fin t × Fin t) / t) :
    (∃ s : Fin (paperKOfLog t (historyLogBound V E t)) → (E × Fin t × Fin t),
      ¬ Bad (Hs.image prefVec) q (paperKOfLog t (historyLogBound V E t)) s) ∧
    (∃ S : Finset (E × Fin t × Fin t),
      (S.card : ℝ) ≤ 2 * (t : ℝ) * (2 * historyLogBound V E t + 4) ∧
      ∀ a ∈ Hs.image prefVec, ∀ b ∈ Hs.image prefVec, (∀ x ∈ S, a x = b x) →
        (Finset.univ.filter (fun x => a x ≠ b x)).card ≤ q) := by
  obtain ⟨hgood, S, hS, hsep⟩ := claim312_histories_prob e₀ Hs hleg hpos ht q hq
  refine ⟨hgood, S, ?_, hsep⟩
  have hcast : (S.card : ℝ) ≤ (paperKOfLog t (historyLogBound V E t) : ℝ) := by
    exact_mod_cast hS
  exact hcast.trans (paperKOfLog_le_real (t := t) (historyLogBound_nonneg V E t))

end History

end DLMST