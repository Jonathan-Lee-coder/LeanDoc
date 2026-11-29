/-
# 第一百七十一批：Claim 3.12 与 Lemma 3.10 的合流——抽样集大小的具体界（SamplingCount）

`Sampling.claim312` 机检了抽样本身，但它的界里带着 `⌈log |A|⌉`；`HistoryCount.log_card_histories_le`
机检了合法历史族 `log |H| ≤ t²(2√(2mn) + 4√(m(n−1)))`（Lemma 3.10 的对数形式）。本批把两者接起来：

* `claim312_of_log_le` — 只要 `log |A| ≤ L`，Claim 3.12 的抽样集大小即可换成 `2t(⌈L⌉ + 1)`
  （`Nat.ceil_le` + `Nat.le_ceil`）；
* `historyLogBound` — Lemma 3.10 的界 `L = t²(2√(2mn) + 4√(m(n−1)))`，并证它非负；
* `claim312_histories` — 合法历史族上，抽样集大小 `≤ 2t(⌈L⌉ + 1)`（自然数形式）；
* `claim312_histories_real` — 实数形式 `|S| ≤ 2t(L + 2)`（`Nat.ceil_lt_add_one`），即论文的
  `|S| = O(t³√(mn))`，常数全部显式。

诚实口径：`Legal` 只含「一致 + 辐条合法 + 森林 ≤ n−1 条」，即 Lemma 3.10 的计数域；「实际调度产生的
历史真的落在该域内」仍归 §3.4 的过程侧（`Rounds`／`Spokes` 的口径），B2（无 RAM 模型）不变。
-/
import DLMST.Sampling
import DLMST.HistoryCount

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

/-- **Claim 3.12，对数界以参数给出**：`log |A| ≤ L` 时，抽样集大小 `≤ 2t(⌈L⌉ + 1)`。 -/
theorem claim312_of_log_le (A : Finset (α → β)) (t q : ℕ) (ht : 2 ≤ t)
    (hq : q = Fintype.card α / t) {L : ℝ} (hlog : Real.log (A.card : ℝ) ≤ L) :
    ∃ S : Finset α, S.card ≤ 2 * t * (Nat.ceil L + 1) ∧
      ∀ a ∈ A, ∀ b ∈ A, (∀ x ∈ S, a x = b x) →
        (Finset.univ.filter (fun x => a x ≠ b x)).card ≤ q := by
  obtain ⟨S, hS, hprop⟩ := claim312 A t q ht hq
  refine ⟨S, ?_, hprop⟩
  have hceil : Nat.ceil (Real.log (A.card : ℝ)) ≤ Nat.ceil L :=
    Nat.ceil_le.mpr (hlog.trans (Nat.le_ceil L))
  exact le_trans hS (Nat.mul_le_mul_left (2 * t) (Nat.add_le_add_right hceil 1))

/-- **Lemma 3.10 的对数界**：`t²(2√(2mn) + 4√(m(n−1)))`（`m = |E|`、`n = |V|`）。 -/
noncomputable def historyLogBound (V E : Type*) [Fintype V] [Fintype E] (t : ℕ) : ℝ :=
  (t : ℝ) ^ 2 * (2 * Real.sqrt (2 * (Fintype.card E : ℝ) * (Fintype.card V : ℝ)) +
    4 * Real.sqrt ((Fintype.card E : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ)))

theorem historyLogBound_nonneg (V E : Type*) [Fintype V] [Fintype E] (t : ℕ) :
    0 ≤ historyLogBound V E t := by
  unfold historyLogBound
  positivity

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : WGraph V E} {t : ℕ}

/-- 历史按边、块、轮次展开成偏好向量。 -/
def prefVec (H : History V E t) : E × Fin t × Fin t → Pref :=
  fun p => H.pref p.1 p.2.1 p.2.2

/-- **Claim 3.12 + Lemma 3.10（自然数形式）**：合法历史族的抽样集大小
`≤ 2t(⌈t²(2√(2mn) + 4√(m(n−1)))⌉ + 1)`，且族内任意两条在 `S` 上一致时差异坐标数 `≤ |α|/t`。 -/
theorem claim312_histories (e₀ : E) (Hs : Finset (History V E t))
    (hleg : ∀ H ∈ Hs, Legal (G := G) e₀ (Fintype.card V) H) (hpos : 0 < Hs.card)
    (ht : 2 ≤ t) (q : ℕ) (hq : q = Fintype.card (E × Fin t × Fin t) / t) :
    ∃ S : Finset (E × Fin t × Fin t),
      S.card ≤ 2 * t * (Nat.ceil (historyLogBound V E t) + 1) ∧
      ∀ a ∈ Hs.image prefVec, ∀ b ∈ Hs.image prefVec, (∀ x ∈ S, a x = b x) →
        (Finset.univ.filter (fun x => a x ≠ b x)).card ≤ q := by
  have hlog := log_card_histories_le (G := G) e₀ Hs hleg hpos
  have himg : (Hs.image prefVec).card ≤ Hs.card := Finset.card_image_le
  have hne : (Hs.image prefVec).Nonempty := by
    obtain ⟨H, hH⟩ := Finset.card_pos.mp hpos
    exact ⟨prefVec H, Finset.mem_image.mpr ⟨H, hH, rfl⟩⟩
  have hpos' : (0 : ℝ) < ((Hs.image prefVec).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have himgR : ((Hs.image prefVec).card : ℝ) ≤ (Hs.card : ℝ) := by
    exact_mod_cast himg
  have hlog' : Real.log ((Hs.image prefVec).card : ℝ) ≤ historyLogBound V E t := by
    unfold historyLogBound
    exact (Real.log_le_log hpos' himgR).trans hlog
  exact claim312_of_log_le (Hs.image prefVec) t q ht hq hlog'

/-- **Claim 3.12 + Lemma 3.10（实数形式）**：`|S| ≤ 2t(L + 2)`，即论文的 `O(t³√(mn))`。 -/
theorem claim312_histories_real (e₀ : E) (Hs : Finset (History V E t))
    (hleg : ∀ H ∈ Hs, Legal (G := G) e₀ (Fintype.card V) H) (hpos : 0 < Hs.card)
    (ht : 2 ≤ t) (q : ℕ) (hq : q = Fintype.card (E × Fin t × Fin t) / t) :
    ∃ S : Finset (E × Fin t × Fin t),
      (S.card : ℝ) ≤ 2 * (t : ℝ) * (historyLogBound V E t + 2) ∧
      ∀ a ∈ Hs.image prefVec, ∀ b ∈ Hs.image prefVec, (∀ x ∈ S, a x = b x) →
        (Finset.univ.filter (fun x => a x ≠ b x)).card ≤ q := by
  obtain ⟨S, hS, hprop⟩ := claim312_histories e₀ Hs hleg hpos ht q hq
  refine ⟨S, ?_, hprop⟩
  have hS' : (S.card : ℝ) ≤ 2 * (t : ℝ) * ((Nat.ceil (historyLogBound V E t) : ℝ) + 1) := by
    exact_mod_cast hS
  have hceil := Nat.ceil_lt_add_one (historyLogBound_nonneg V E t)
  have hstep : 2 * (t : ℝ) * ((Nat.ceil (historyLogBound V E t) : ℝ) + 1) ≤
      2 * (t : ℝ) * (historyLogBound V E t + 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  exact le_trans hS' hstep

end DLMST