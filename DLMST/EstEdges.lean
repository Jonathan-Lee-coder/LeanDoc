import DLMST.EstWitness

/-!
# 第 284 批：查询集搬到边层——每轮查询边集 `⊆ rEdges`，一致性与总预算不变

第 275–283 批的查询集住在纤维 `{e // slot e = r}` 上；论文里查询的是**边**。本批做最后一层搬运：

* `queryEdges slot r S := S.image Subtype.val`——把纤维上的查询集映回边集；
* `queryEdges_card_le`：`|queryEdges| ≤ |S|`（`Finset.card_image_le`）；
* `queryEdges_subset`：`queryEdges ⊆ {e | slot e = r}`，即 §3.4 的 `rEdges`（`Dispatch.rEdges` 同一集合）；
* `mem_queryEdges`：`e ∈ queryEdges ↔ ∃ x ∈ S, x.1 = e`；
* **`section35_edges`**：存在逐轮**边**查询集 `T`，每轮 `T r ⊆ {e | slot e = r}`、`|T r| ≤ k_r`、
  总量 `≤ 16√2·t²·√|V|·√|E| + 8t³`，且任何逐轮属于几何族、在被查询的边上与真值一致的估计，
  总误估 ≤ `|E|/t`——这是 `section35_plan` 的边层版本，§3.5 语义侧闭合的最后一块。

**诚实边界**：与 281 相同——「算法在查询这些边之后如何得到一致估计」仍是 B1/B2。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-- 把纤维 `{e // slot e = r}` 上的查询集映回边集。 -/
def queryEdges (slot : E → Fin t × Fin t) (r : Fin t × Fin t)
    (S : Finset {e : E // slot e = r}) : Finset E :=
  S.image Subtype.val

/-- 边的个数不超过纤维上查询坐标的个数（映回可能有重复）。 -/
theorem queryEdges_card_le (slot : E → Fin t × Fin t) (r : Fin t × Fin t)
    (S : Finset {e : E // slot e = r}) :
    (queryEdges slot r S).card ≤ S.card :=
  Finset.card_image_le

/-- 查询边都在自己那一轮里：`queryEdges ⊆ rEdges`。 -/
theorem queryEdges_subset (slot : E → Fin t × Fin t) (r : Fin t × Fin t)
    (S : Finset {e : E // slot e = r}) :
    queryEdges slot r S ⊆ Finset.univ.filter (fun e => slot e = r) := by
  intro e he
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩

/-- 边的成员资格：`e` 被查询当且仅当它作为轮 `r` 的纤维元素在 `S` 里。 -/
theorem mem_queryEdges (slot : E → Fin t × Fin t) (r : Fin t × Fin t)
    (S : Finset {e : E // slot e = r}) (e : E) :
    e ∈ queryEdges slot r S ↔ ∃ (h : slot e = r), (⟨e, h⟩ : {e : E // slot e = r}) ∈ S := by
  constructor
  · intro he
    obtain ⟨x, hx, hval⟩ := Finset.mem_image.mp he
    subst hval
    exact ⟨x.2, hx⟩
  · rintro ⟨h, hh⟩
    exact Finset.mem_image.mpr ⟨⟨e, h⟩, hh, rfl⟩

/-- **§3.5 语义侧闭合（边层）**：逐轮边查询集，`⊆ rEdges`、逐轮 `≤ k_r`、总量 `O(t²√(mn))`，
被查询边上与真值一致的估计总误估 ≤ `|E|/t`。 -/
theorem section35_edges (H : History V E t) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (H.spoke b i) (H.forest b i) ≃
      Fin (Fintype.card (Ground G (H.spoke b i) (H.forest b i))))
    (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g)
    {n : ℕ} (hV : Fintype.card V ≤ n) (ht : 2 ≤ t) :
    ∃ T : Fin t × Fin t → Finset E,
      (∀ r, T r ⊆ Finset.univ.filter (fun e => slot e = r)) ∧
      (∀ r, (T r).card ≤
        paperKOfLog t (roundLogBound n (Fintype.card {e : E // slot e = r}))) ∧
      (∑ r : Fin t × Fin t, ((T r).card : ℝ)) ≤
          16 * Real.sqrt 2 * (t : ℝ) ^ 2 * Real.sqrt (n : ℝ) *
            Real.sqrt (Fintype.card E : ℝ) + 8 * (t : ℝ) ^ 3 ∧
      ∀ c : (∀ r : Fin t × Fin t, {e : E // slot e = r} → Pref),
        (∀ r, c r ∈ geomFamily (G := G) H slot eN r) →
        (∀ (r : Fin t × Fin t) (x : {e : E // slot e = r}), x.1 ∈ T r →
          c r x = H.pref x.1 r.1 r.2) →
        (misCount H slot c : ℝ) ≤ (Fintype.card E : ℝ) / t := by
  obtain ⟨S, hsum, hS, hprop⟩ := section35_plan H slot eN hcons hF hFsp hV ht
  refine ⟨fun r => queryEdges slot r (S r), ?_, ?_, ?_, ?_⟩
  · exact fun r => queryEdges_subset slot r (S r)
  · intro r
    exact (queryEdges_card_le slot r (S r)).trans (hS r)
  · have h1 : (∑ r : Fin t × Fin t, ((queryEdges slot r (S r)).card : ℝ)) ≤
        ∑ r : Fin t × Fin t, ((S r).card : ℝ) :=
      Finset.sum_le_sum fun r _ => by exact_mod_cast queryEdges_card_le slot r (S r)
    exact le_trans h1 hsum
  · intro c hc hagree
    refine hprop c hc fun r x hx => ?_
    exact hagree r x (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

end DLMST