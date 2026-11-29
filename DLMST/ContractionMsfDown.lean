/-
# 第二百四十二批：Fact 2.4 的下行半边——MSF 投影到收缩图（ContractionMsfDown）

`Contract.lean` 已把 Fact 2.4 的**上行**方向整条机检了：`isForest_union_cGraph`（子森林提升为
原图森林）、`span_iff_span_cGraph`（连通性双向翻译）、`wsum_union_eq_child_wsum`／`wsum_splice_le_iff`
（重量账）、`isMSFOf_union_cGraph`／`isMSFOf_union_cGraph_child`（子实例的 MSF 拼回父实例的 MSF）。
缺的是**下行**：父实例的 MSF `M` 包含 `F` 时，投影 `M ∩ crossE` 是收缩实例的 MSF。本批补上：

* `isMSFOf_cGraph_of_union` — `M` 是 `G[E₀]` 的 MSF、`F ⊆ M` 是森林，则
  `(M ∩ crossE).subtype` 是 `cGraph G P F E₀` 全边集的 MSF。证明：生成森林半边取
  `isSpanningForest_cGraph_of_union`；最小性半边把任意下层候选 `B'` 拉回原图 `B = B'.image val`，
  用 `isForest_union_cGraph` + `span_iff_span_cGraph` 拼成 `G[E₀]` 的生成森林，`M` 的最小性给出
  `wsum M ≤ wsum (F ∪ B)`，再用 `eq_union_inter_crossE` 把 `M` 读成拼接、`wsum_splice_le_iff`
  把不等式翻译回收缩图。

与上行合起来，Fact 2.4 的「等式」两面在相对（`G[E₀]`）形式下都机检了；论文用「并列约定 ⟹ MSF
唯一」把两面收成同一个集合，这一句本身仍未形式化（权重唯一性在模型里不成立，见 241 批）。
判决仍是「可信，未确认」。
-/
import DLMST.Contract

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **Fact 2.4 的下行半边**：父实例 `G[E₀]` 的 MSF `M`（`F ⊆ M`，`F` 森林）投影到收缩实例
`cGraph G P F E₀` 后，仍是该实例（全边集）的 MSF。 -/
theorem isMSFOf_cGraph_of_union {P : Finset V} {E₀ F M : Finset E}
    (hP : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P)
    (hFf : IsForest G F) (hM : IsMSFOf G E₀ M) (hFM : F ⊆ M) :
    IsMSFOf (cGraph G P F E₀) (Finset.univ : Finset {e // e ∈ crossE G F E₀})
      ((M ∩ crossE G F E₀).subtype (fun e => e ∈ crossE G F E₀)) := by
  classical
  obtain ⟨⟨hMf, hME, hMspan⟩, hMmin⟩ := hM
  have hPF : ∀ e ∈ F, G.src e ∈ P ∧ G.dst e ∈ P := fun e he => hP e (hME (hFM he))
  have hspanProj : IsSpanningForest (cGraph G P F E₀)
      ((M ∩ crossE G F E₀).subtype (fun e => e ∈ crossE G F E₀)) :=
    isSpanningForest_cGraph_of_union (G := G) (P := P) (E₀ := E₀) hP hPF hMf hFM hME hMspan
  refine ⟨⟨hspanProj.1, Finset.subset_univ _, fun q _ hne => hspanProj.2 q hne⟩, ?_⟩
  intro B' hB'
  obtain ⟨hB'f, -, hB'span⟩ := hB'
  -- 把下层候选拉回原图
  set B : Finset E := B'.image Subtype.val with hBdef
  have hB : ∀ e ∈ B, e ∈ crossE G F E₀ := by
    intro e he
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp he
    exact y.2
  have hBeq : B.subtype (fun e => e ∈ crossE G F E₀) = B' := by
    ext x
    rw [Finset.mem_subtype, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have h : y = x := Subtype.ext hxy
      exact h ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  -- 拼成 `G[E₀]` 的生成森林
  have hupForest : IsForest G (F ∪ B) :=
    isForest_union_cGraph (G := G) (P := P) (E₀ := E₀) hFf hPF hB (hBeq ▸ hB'f)
  have hupSub : F ∪ B ⊆ E₀ := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact hME (hFM h)
    · exact crossE_subset (G := G) F E₀ (hB e h)
  have hupSpan : ∀ e ∈ E₀, G.src e ≠ G.dst e → Conn G (F ∪ B) (G.src e) (G.dst e) := by
    intro e he hne
    by_cases hc : Conn G F (G.src e) (G.dst e)
    · exact Conn.mono Finset.subset_union_left hc
    · have hec : e ∈ crossE G F E₀ := (mem_crossE (G := G) F E₀ (e := e)).2 ⟨he, hc⟩
      have hne' : (cGraph G P F E₀).src ⟨e, hec⟩ ≠ (cGraph G P F E₀).dst ⟨e, hec⟩ :=
        repOf_ne_of_crossE (G := G) (P := P) (F := F) (E₀ := E₀) hP
      have hconn' : Conn (cGraph G P F E₀)
          (B.subtype (fun e => e ∈ crossE G F E₀))
          ((cGraph G P F E₀).src ⟨e, hec⟩) ((cGraph G P F E₀).dst ⟨e, hec⟩) := by
        simpa [hBeq] using hB'span ⟨e, hec⟩ (Finset.mem_univ _) hne'
      exact (conn_iff_conn_cGraph (G := G) (P := P) (F := F) (E₀ := E₀) hP hPF hB
        (hP e he).1 (hP e he).2).2 hconn'
  have hMle := hMmin (F ∪ B) ⟨hupForest, hupSub, hupSpan⟩
  have hEq := eq_union_inter_crossE (G := G) (F := F) (E₀ := E₀) hMf hFM hME
  have hMle' : wsum G (F ∪ (M ∩ crossE G F E₀)) ≤ wsum G (F ∪ B) := hEq ▸ hMle
  have hcross1 : ∀ e ∈ M ∩ crossE G F E₀, e ∈ crossE G F E₀ :=
    fun e he => (Finset.mem_inter.mp he).2
  have hdown := (wsum_splice_le_iff (G := G) (P := P) (F := F) (E₀ := E₀)
    (B₁ := M ∩ crossE G F E₀) (B₂ := B) hcross1 hB).mp hMle'
  rwa [hBeq] at hdown

end

end DLMST