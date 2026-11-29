import DLMST.EstPerRound

/-!
# 第 278 批：总误估 ≤ `m/t`——逐轮 `m_r/t` 之和化为全图 `m/t`

第 277 批给出 `misCount ≤ Σ_r m_r/t`（`m_r` 是轮 `r` 的边数）。论文 §3.5 的 `err2 ≤ m/t` 里
分母上的 `m` 是**全部边数**，所以要一步 `Σ_r m_r = m`。本批：

* `misCount_le_total`：由 `misCount ≤ Σ_r m_r/t` 推出实数不等式
  `(misCount : ℝ) ≤ |E| / t`：逐项 `Nat.cast_div_le`（`m_r/t ≤ (m_r:ℝ)/t`），
  `Finset.sum_div` 提出分母，最后 `Σ_r m_r = |E|`（`Fintype.card_subtype` + `sum_roundEdges_card`）；
* `misSet_card_le_total`：把 `misCount` 换回全局误估集 `misSet`（`misSet_card_eq_misCount`），
  `|{e | 估计在 e 所在轮上 ≠ 真值}| ≤ |E|/t`——这正是 §3.5 的 `err2 ≤ m/t` 的集合版；
* `exists_query_family_total`：第 277 批的查询族与上面合并：一族查询集，
  每轮 `≤ paperKOfLog t (roundLogBound n m_r)`，任何逐轮一致的估计**总**误估 ≤ `|E|/t`。

**诚实边界**：这是语义侧（若估计与回答一致，则误估有界）。查询预算的显式 `O(t√(mn))` 求和是第 279–280 批；
把 `err2` 接到 `Section36.error_count_le_of_U_add` 是第 282 批。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-- **`Σ_r m_r = |E|`（实数版）**：逐轮边数之和就是全图边数。 -/
theorem sum_roundCards_eq (slot : E → Fin t × Fin t) :
    (∑ r : Fin t × Fin t, (Fintype.card {e : E // slot e = r} : ℝ)) =
      (Fintype.card E : ℝ) := by
  rw [← Nat.cast_sum]
  congr 1
  simp only [Fintype.card_subtype]
  exact sum_roundEdges_card slot

/-- **总误估 ≤ `m/t`**：`misCount ≤ Σ_r m_r/t` ⟹ `(misCount : ℝ) ≤ |E|/t`。 -/
theorem misCount_le_total (H : History V E t) (slot : E → Fin t × Fin t)
    {c : ∀ r : Fin t × Fin t, {e : E // slot e = r} → Pref}
    (h : misCount H slot c ≤
      ∑ r : Fin t × Fin t, Fintype.card {e : E // slot e = r} / t) :
    (misCount H slot c : ℝ) ≤ (Fintype.card E : ℝ) / t := by
  have h1 : ((misCount H slot c : ℕ) : ℝ) ≤
      ∑ r : Fin t × Fin t, ((Fintype.card {e : E // slot e = r} / t : ℕ) : ℝ) := by
    exact_mod_cast h
  calc (misCount H slot c : ℝ)
      ≤ ∑ r : Fin t × Fin t, ((Fintype.card {e : E // slot e = r} / t : ℕ) : ℝ) := h1
    _ ≤ ∑ r : Fin t × Fin t, (Fintype.card {e : E // slot e = r} : ℝ) / t :=
        Finset.sum_le_sum fun r _ => Nat.cast_div_le
    _ = (∑ r : Fin t × Fin t, (Fintype.card {e : E // slot e = r} : ℝ)) / t := by
        rw [Finset.sum_div]
    _ = (Fintype.card E : ℝ) / t := by rw [sum_roundCards_eq]

/-- **全局误估集的基数 ≤ `|E|/t`**：§3.5 的 `err2 ≤ m/t`，以集合形式。 -/
theorem misSet_card_le_total (H : History V E t) (slot : E → Fin t × Fin t)
    {c : ∀ r : Fin t × Fin t, {e : E // slot e = r} → Pref}
    (h : misCount H slot c ≤
      ∑ r : Fin t × Fin t, Fintype.card {e : E // slot e = r} / t) :
    ((misSet H slot c).card : ℝ) ≤ (Fintype.card E : ℝ) / t := by
  rw [misSet_card_eq_misCount]
  exact misCount_le_total H slot h

/-- **查询族 + 总误估界**：一族查询集（每轮至多 `paperKOfLog t (roundLogBound n m_r)` 个坐标），
任何逐轮与真值一致的估计，其全局误估数 ≤ `|E|/t`。 -/
theorem exists_query_family_total (H : History V E t) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (H.spoke b i) (H.forest b i) ≃
      Fin (Fintype.card (Ground G (H.spoke b i) (H.forest b i))))
    (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g)
    {n : ℕ} (hV : Fintype.card V ≤ n) (ht : 2 ≤ t) :
    ∃ S : ∀ r : Fin t × Fin t, Finset {e : E // slot e = r},
      (∀ r, (S r).card ≤
        paperKOfLog t (roundLogBound n (Fintype.card {e : E // slot e = r}))) ∧
      ∀ c : (∀ r : Fin t × Fin t, {e : E // slot e = r} → Pref),
        (∀ r, c r ∈ geomFamily (G := G) H slot eN r) →
        (∀ (r : Fin t × Fin t) (x : {e : E // slot e = r}), x ∈ S r →
          c r x = H.pref x.1 r.1 r.2) →
        (misCount H slot c : ℝ) ≤ (Fintype.card E : ℝ) / t := by
  obtain ⟨S, hS, hprop⟩ := exists_query_family H slot eN hcons hF hFsp hV ht
  exact ⟨S, hS, fun c hc hagree => misCount_le_total H slot (hprop c hc hagree)⟩

end DLMST