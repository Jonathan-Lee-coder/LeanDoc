import DLMST.EstKSum

/-!
# 第 281 批：§3.5 语义侧闭合——主定理 `section35_plan`

前面五批各给一块：

* 275 逐轮分离集 + 真值一致 ⟹ 该轮误估 ≤ `m_r/t`（`exists_separating_query`）；
* 276 全局误估集精确分解为逐轮误估数之和（`misSet_card_eq_misCount`）；
* 277 存在整族查询集，任何逐轮一致的估计总误估 ≤ `Σ_r m_r/t`（`exists_query_family`）；
* 278 `Σ_r m_r/t = |E|/t`，即论文的 `err2 ≤ m/t`（`exists_query_family_total`）；
* 279–280 每轮 `k_r = paperKOfLog t (roundLogBound n m_r)` 求和 ≤ `16√2·t²·√n·√m + 8t³`
  （`sum_roundK_le`）。

本批把它们装成一个**单一里程碑定理**：

* **`section35_plan`**：存在一族逐轮查询集 `S`，同时满足
  1. 总查询量 `Σ_r |S r| ≤ 16√2·t²·√n·√m + 8t³`（论文的 `O(t²√(mn))` 显式常数版）；
  2. 每轮 `|S r| ≤ paperKOfLog t (roundLogBound n m_r)`（逐轮预算）；
  3. **任何**逐轮属于几何族、且在 `S r` 上与真值一致的估计，总误估 ≤ `|E|/t`。
* **`section35_est`**：把 (3) 换成集合形式：全局误估集 `misSet` 的基数 ≤ `|E|/t`。

**诚实边界（过程侧不变）**：(1)–(3) 是语义闭合——「若估计与回答一致，则误估受限」与查询预算是
`O(t²√(mn))`。「算法能在只看 `S` 的前提下**算出/选到**与真值一致的估计、且这个 `S` 由实际历史产生」
仍是 B1（真实递归/子调用对象）与 B2（RAM 模型）的空白；本批不假装补上。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-- **§3.5 语义侧闭合（主定理）**：存在逐轮查询集族，总查询量 `≤ 16√2·t²·√n·√m + 8t³`、
逐轮 `≤ paperKOfLog t (roundLogBound n m_r)`，且任何与真值逐轮一致的估计总误估 ≤ `|E|/t`。 -/
theorem section35_plan (H : History V E t) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (H.spoke b i) (H.forest b i) ≃
      Fin (Fintype.card (Ground G (H.spoke b i) (H.forest b i))))
    (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g)
    {n : ℕ} (hV : Fintype.card V ≤ n) (ht : 2 ≤ t) :
    ∃ S : ∀ r : Fin t × Fin t, Finset {e : E // slot e = r},
      (∑ r : Fin t × Fin t, ((S r).card : ℝ)) ≤
          16 * Real.sqrt 2 * (t : ℝ) ^ 2 * Real.sqrt (n : ℝ) *
            Real.sqrt (Fintype.card E : ℝ) + 8 * (t : ℝ) ^ 3 ∧
      (∀ r, (S r).card ≤
        paperKOfLog t (roundLogBound n (Fintype.card {e : E // slot e = r}))) ∧
      ∀ c : (∀ r : Fin t × Fin t, {e : E // slot e = r} → Pref),
        (∀ r, c r ∈ geomFamily (G := G) H slot eN r) →
        (∀ (r : Fin t × Fin t) (x : {e : E // slot e = r}), x ∈ S r →
          c r x = H.pref x.1 r.1 r.2) →
        (misCount H slot c : ℝ) ≤ (Fintype.card E : ℝ) / t := by
  obtain ⟨S, hS, hprop⟩ := exists_query_family_total H slot eN hcons hF hFsp hV ht
  refine ⟨S, ?_, hS, hprop⟩
  have hsum : (∑ r : Fin t × Fin t, ((S r).card : ℝ)) ≤
      ∑ r : Fin t × Fin t,
        (paperKOfLog t (roundLogBound n (Fintype.card {e : E // slot e = r})) : ℝ) :=
    Finset.sum_le_sum fun r _ => by exact_mod_cast hS r
  exact le_trans hsum (sum_roundK_le slot n)

/-- **§3.5 语义侧闭合（集合版）**：同一族查询集下，全局误估集的基数 ≤ `|E|/t`。 -/
theorem section35_est (H : History V E t) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (H.spoke b i) (H.forest b i) ≃
      Fin (Fintype.card (Ground G (H.spoke b i) (H.forest b i))))
    (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g)
    {n : ℕ} (hV : Fintype.card V ≤ n) (ht : 2 ≤ t) :
    ∃ S : ∀ r : Fin t × Fin t, Finset {e : E // slot e = r},
      (∑ r : Fin t × Fin t, ((S r).card : ℝ)) ≤
          16 * Real.sqrt 2 * (t : ℝ) ^ 2 * Real.sqrt (n : ℝ) *
            Real.sqrt (Fintype.card E : ℝ) + 8 * (t : ℝ) ^ 3 ∧
      (∀ r, (S r).card ≤
        paperKOfLog t (roundLogBound n (Fintype.card {e : E // slot e = r}))) ∧
      ∀ c : (∀ r : Fin t × Fin t, {e : E // slot e = r} → Pref),
        (∀ r, c r ∈ geomFamily (G := G) H slot eN r) →
        (∀ (r : Fin t × Fin t) (x : {e : E // slot e = r}), x ∈ S r →
          c r x = H.pref x.1 r.1 r.2) →
        ((misSet H slot c).card : ℝ) ≤ (Fintype.card E : ℝ) / t := by
  obtain ⟨S, hsum, hS, hprop⟩ := section35_plan H slot eN hcons hF hFsp hV ht
  refine ⟨S, hsum, hS, fun c hc hagree => ?_⟩
  rw [misSet_card_eq_misCount]
  exact hprop c hc hagree

end DLMST