import DLMST.EstWrong

/-!
# 第 277 批：误估总数的逐轮求和与「查询族」的存在性

第 276 批把全局误估数 `misCount` 精确分解成逐轮误估数之和；第 275 批给出逐轮的
「分离集 + 真值一致 ⟹ 误估 ≤ `m_r/t`」。本批把两件合起来：

* **`misCount_le_of_sep`**：若每轮都有一个分离集 `S r`（对族内任意一对在 `S r` 上一致者，
  差异坐标 ≤ `m_r/t`），且估计 `c` 每轮都属于该轮几何族、并与真值在 `S r` 上一致，
  则 `misCount ≤ Σ_r m_r/t`——纯粹是 `Finset.sum_le_sum` 套第 275 批的逐轮结论；
* **`exists_query_family`**：存在一整族查询集 `S : ∀ r, Finset {e // slot e = r}`，
  `(S r).card ≤ paperKOfLog t (roundLogBound n m_r)`，且**任何**逐轮属于几何族、在 `S` 上与真值
  一致的估计，其总误估数 ≤ `Σ_r m_r/t`。非空轮由 `exists_separating_query` 给出；空轮取 `∅`，
  因为空纤维上的误估数 ≤ 0。

**诚实边界**：本批的界仍是 `Σ_r m_r/t`（逐轮的 `m_r/t` 相加）；把它化成论文的 `m/t`
（用 `Σ_r m_r = |E|`，即 `sum_roundEdges_card`）是第 278 批。且「算法如何选出与真值一致的估计」
仍是过程侧（B1/B2），这里只机检语义蕴含。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-- **误估总数的逐轮求和**：每轮分离成立 + 估计逐轮一致 ⟹ `misCount ≤ Σ_r m_r/t`。 -/
theorem misCount_le_of_sep (H : History V E t) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (H.spoke b i) (H.forest b i) ≃
      Fin (Fintype.card (Ground G (H.spoke b i) (H.forest b i))))
    (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g)
    {S : ∀ r : Fin t × Fin t, Finset {e : E // slot e = r}}
    (hsep : ∀ r : Fin t × Fin t, ∀ a ∈ geomFamily (G := G) H slot eN r,
      ∀ b ∈ geomFamily (G := G) H slot eN r, (∀ x ∈ S r, a x = b x) →
        (Finset.univ.filter (fun x => a x ≠ b x)).card ≤
          Fintype.card {e : E // slot e = r} / t)
    {c : ∀ r : Fin t × Fin t, {e : E // slot e = r} → Pref}
    (hc : ∀ r, c r ∈ geomFamily (G := G) H slot eN r)
    (hagree : ∀ (r : Fin t × Fin t) (x : {e : E // slot e = r}), x ∈ S r →
      c r x = H.pref x.1 r.1 r.2) :
    misCount H slot c ≤
      ∑ r : Fin t × Fin t, Fintype.card {e : E // slot e = r} / t := by
  unfold misCount
  refine Finset.sum_le_sum fun r _ => ?_
  exact wrongCount_le_of_separating H slot eN r hcons hF hFsp (hsep r) (hc r) (hagree r)

/-- **查询族的存在性**：一族逐轮查询集，每轮至多 `paperKOfLog t (roundLogBound n m_r)` 个坐标，
且任何逐轮与真值一致的估计总误估 ≤ `Σ_r m_r/t`。 -/
theorem exists_query_family (H : History V E t) (slot : E → Fin t × Fin t)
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
        misCount H slot c ≤
          ∑ r : Fin t × Fin t, Fintype.card {e : E // slot e = r} / t := by
  classical
  have hchoice : ∀ r : Fin t × Fin t,
      ∃ S : Finset {e : E // slot e = r},
        (S.card ≤ paperKOfLog t (roundLogBound n (Fintype.card {e : E // slot e = r}))) ∧
        ∀ est ∈ geomFamily (G := G) H slot eN r,
          (∀ x ∈ S, est x = H.pref x.1 r.1 r.2) →
            (Finset.univ.filter (fun x => est x ≠ H.pref x.1 r.1 r.2)).card ≤
              Fintype.card {e : E // slot e = r} / t := by
    intro r
    by_cases hm : 0 < Fintype.card {e : E // slot e = r}
    · exact exists_separating_query H slot eN r hcons hF hFsp hV hm ht
    · refine ⟨∅, by simp, ?_⟩
      intro est hest hagree
      have hm0 : Fintype.card {e : E // slot e = r} = 0 := by omega
      have hle := Finset.card_le_univ
        ((Finset.univ : Finset {e : E // slot e = r}).filter
          (fun x => est x ≠ H.pref x.1 r.1 r.2))
      rw [hm0] at hle
      rw [hm0]
      simp only [Nat.zero_div]
      omega
  choose S hP using hchoice
  refine ⟨S, fun r => (hP r).1, ?_⟩
  intro c hc hagree
  unfold misCount
  refine Finset.sum_le_sum fun r _ => ?_
  exact (hP r).2 (c r) (hc r) (hagree r)

end DLMST