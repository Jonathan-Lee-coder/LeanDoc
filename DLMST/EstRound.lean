import DLMST.ProbRound

/-!
# 第二百七十五批：§3.5 的语义步——分离集 + 真值一致 ⟹ 误估 ≤ `mᵢ/t`（EstRound）

第 274 批给出逐轮的分离集（`claim312_round`），但它说的是「族内任意一对在 `S` 上一致 ⟹ 差异坐标
≤ `m_r/t`」。§3.5 真正要用的是：**估计向量与真值在查询集上一致**时，估计错的边数 ≤ `m_r/t`。
本批把这一步机检：

* `sum_roundEdges_card`：槽 `slot : E → Fin t × Fin t` 的纤维基数之和 = `|E|`（第 278 批要用）；
* `truth_mem_geomFamily`：一致历史的真值向量属于该轮的几何族（`truth_of_history` 的封装）；
* `exists_separating_query`：存在逐轮查询集 `S`（`|S| ≤ paperKOfLog t (roundLogBound n m_r)`），
  使得**族内任何**与真值在 `S` 上一致的估计，误估边数 ≤ `m_r/t`。

**诚实边界**：`S` 的存在性是 Claim 3.12 的结论；「算法能只查 `S` 并取出一致的估计」是过程侧
（B1/B2），本批只机检「若一致，则误估受限」这一步。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-- **纤维恒等式（槽版）**：所有轮的边数之和 = `|E|`。 -/
theorem sum_roundEdges_card (slot : E → Fin t × Fin t) :
    (∑ r : Fin t × Fin t, (Finset.univ.filter fun e => slot e = r).card) =
      Fintype.card E := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset E))
    (t := (Finset.univ : Finset (Fin t × Fin t))) (f := slot) (fun e _ => Finset.mem_univ _)
  simpa using h.symm

/-- 真值向量属于该轮的几何族。 -/
theorem truth_mem_geomFamily (H : History V E t) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (H.spoke b i) (H.forest b i) ≃
      Fin (Fintype.card (Ground G (H.spoke b i) (H.forest b i))))
    (r : Fin t × Fin t) (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g) :
    (fun x : {e : E // slot e = r} => H.pref x.1 r.1 r.2) ∈
      geomFamily (G := G) H slot eN r :=
  truth_of_history (G := G) H hcons hF hFsp slot eN r

/-- **§3.5 的语义步（逐轮）**：沿 Claim 3.12 的分离集，族内任何与真值在 `S` 上一致的估计，
误估边数 ≤ `m_r/t`。 -/
theorem wrongCount_le_of_separating (H : History V E t) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (H.spoke b i) (H.forest b i) ≃
      Fin (Fintype.card (Ground G (H.spoke b i) (H.forest b i))))
    (r : Fin t × Fin t) (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g)
    {S : Finset {e : E // slot e = r}}
    (hsep : ∀ a ∈ geomFamily (G := G) H slot eN r,
      ∀ b ∈ geomFamily (G := G) H slot eN r, (∀ x ∈ S, a x = b x) →
        (Finset.univ.filter (fun x => a x ≠ b x)).card ≤
          Fintype.card {e : E // slot e = r} / t)
    {est : {e : E // slot e = r} → Pref} (hest : est ∈ geomFamily (G := G) H slot eN r)
    (hagree : ∀ x ∈ S, est x = H.pref x.1 r.1 r.2) :
    (Finset.univ.filter (fun x => est x ≠ H.pref x.1 r.1 r.2)).card ≤
      Fintype.card {e : E // slot e = r} / t :=
  hsep est hest _ (truth_mem_geomFamily H slot eN r hcons hF hFsp) hagree

/-- **存在逐轮查询集**：`|S| ≤ k_r`，且族内任何与真值在 `S` 上一致的估计误估 ≤ `m_r/t`。 -/
theorem exists_separating_query (H : History V E t) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (H.spoke b i) (H.forest b i) ≃
      Fin (Fintype.card (Ground G (H.spoke b i) (H.forest b i))))
    (r : Fin t × Fin t) (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g)
    {n : ℕ} (hV : Fintype.card V ≤ n)
    (hm : 0 < Fintype.card {e : E // slot e = r}) (ht : 2 ≤ t) :
    ∃ S : Finset {e : E // slot e = r},
      S.card ≤ paperKOfLog t (roundLogBound n (Fintype.card {e : E // slot e = r})) ∧
      ∀ est ∈ geomFamily (G := G) H slot eN r,
        (∀ x ∈ S, est x = H.pref x.1 r.1 r.2) →
          (Finset.univ.filter (fun x => est x ≠ H.pref x.1 r.1 r.2)).card ≤
            Fintype.card {e : E // slot e = r} / t := by
  obtain ⟨-, S, hS, hsep⟩ :=
    claim312_round (G := G) H slot eN r hcons hF hFsp hV hm ht
  exact ⟨S, hS, fun est hest hagree =>
    wrongCount_le_of_separating H slot eN r hcons hF hFsp hsep hest hagree⟩

end DLMST