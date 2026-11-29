import DLMST.EstPlan
import DLMST.Section36

/-!
# 第 282 批：查询计划接到 §3.6 的错误计数 `10t²√(mn) + 4m/t`

`Section36.error_count_le_of_U_add` 已经把两个错误源合成 `U ≤ 10t²√(mn) + 4m/t`，前提是

* `lost · log 2 ≤ (2√2+4)t²√(mn) + 2m/t`（第一类错误，Lemma 3.11 + 3.10，
  已由 `ScheduleBound.exists_schedule_lost_paper` 机检）；
* `err2 ≤ m/t`（第二类错误，§3.5）。

第 281 批的 `section35_plan` 恰好提供后者：**若**估计在计划查询集上与真值一致，**则**总误估 ≤ `|E|/t`。
本批把两边装起来：

* **`error_count_le_of_plan`**：给定历史 `H`（在族 `Hs` 中，且 `Hs` 满足 `Legal` 前提），存在
  1. 一族查询集 `S`，逐轮 `≤ paperKOfLog t (roundLogBound |V| m_r)`，总量 `≤ 16√2·t²·√|V|·√|E| + 8t³`；
  2. 一个确定性调度 `ρ`（`exists_schedule_lost_paper` 给出的那一个），`H.lost ρ · log 2` 有界；
  使得任何逐轮属于几何族、并在 `S` 上与真值一致的估计 `c`，只要保留集满足
  `U ≤ lost + misCount`，就有
  `U ≤ 10·t²·√(|E|·|V|) + 4·|E|/t`。

这就是论文 §3.6 一行的显式常数版，两个错误源都由前批机检结论提供。

**诚实边界**：`Legal`（历史由合法调用产生）、`H ∈ Hs`、`hpos` 仍是 §3.4 过程侧的前提；
「算法在 SELECT 中如何取到与回答一致的估计」是 B1/B2。本批只做数值/语义组装。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-- **§3.5 + §3.6 组装**：查询计划 + 调度 + 误差计数，一行 `10t²√(mn) + 4m/t`。 -/
theorem error_count_le_of_plan {e₀ : E} (H : History V E t) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (H.spoke b i) (H.forest b i) ≃
      Fin (Fintype.card (Ground G (H.spoke b i) (H.forest b i))))
    (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g)
    (ht : 2 ≤ t)
    {Hs : Finset (History V E t)} (hH : H ∈ Hs)
    (hleg : ∀ H' ∈ Hs, Legal (G := G) e₀ (Fintype.card V) H') (hpos : 0 < Hs.card) :
    ∃ (S : ∀ r : Fin t × Fin t, Finset {e : E // slot e = r}) (ρ : Sched E t),
      (∀ r, (S r).card ≤
        paperKOfLog t (roundLogBound (Fintype.card V)
          (Fintype.card {e : E // slot e = r}))) ∧
      (∑ r : Fin t × Fin t, ((S r).card : ℝ)) ≤
          16 * Real.sqrt 2 * (t : ℝ) ^ 2 * Real.sqrt (Fintype.card V : ℝ) *
            Real.sqrt (Fintype.card E : ℝ) + 8 * (t : ℝ) ^ 3 ∧
      ∀ (c : ∀ r : Fin t × Fin t, {e : E // slot e = r} → Pref) (U : ℝ),
        (∀ r, c r ∈ geomFamily (G := G) H slot eN r) →
        (∀ (r : Fin t × Fin t) (x : {e : E // slot e = r}), x ∈ S r →
          c r x = H.pref x.1 r.1 r.2) →
        U ≤ (H.lost ρ : ℝ) + (misCount H slot c : ℝ) →
        U ≤ 10 * (t : ℝ) ^ 2 *
              Real.sqrt ((Fintype.card E : ℝ) * (Fintype.card V : ℝ)) +
            4 * (Fintype.card E : ℝ) / (t : ℝ) := by
  obtain ⟨S, hsum, hS, hprop⟩ := section35_plan H slot eN hcons hF hFsp le_rfl ht
  obtain ⟨ρ, hρ⟩ := exists_schedule_lost_paper (G := G) (e₀ := e₀) ht Hs hleg hpos
  refine ⟨S, ρ, hS, hsum, ?_⟩
  intro c U hc hagree hU
  have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hm : (0 : ℝ) ≤ (Fintype.card E : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  exact error_count_le_of_U_add ht0 hm hn hU (hρ H hH) (hprop c hc hagree)

end DLMST