/-
ChildConnTDemo.lean —— 第 212 批见证：`GeneralWitness` 一般分支上逐 `T` 孩子证书可满足

第 207/208 批的孩子证书要求「全 `S` 辐条界」；在 `GeneralWitness` 的一般分支上这不可满足
（`S ∋ e`，而 `e` 自身两端的辐条是重边 `x, y`，权 `5 > 1 = w(e)`）。第 212 批的 `ChildConnT`
把界放宽到子方 MSF `T` 的边，`T = {l}` 避开重辐条边，于是整个孩子证书在该见证上可满足：

* `hT_W : IsMSFOf (portalGraph GW σW) {l, x, y} {l}`（门户图里 `e` 与 `l` 都连 `2–3`，`l` 最轻）；
* `hconn_W`：门户图在阈值 `1` 上经 `l` 连通端口 `2, 3`；
* `hspT_W`：`l` 两端的辐条都是 `l`，权 `1`；
* `stepWT := StepData.ofChildConnT …` 把 `stepW`（第 133 批，`hlift` 是手给数据）的 `es`/`hlift`
  换成**由孩子证书导出**，并仍非空真地得出 `HW.badFor 0 (0,0)`。

对比项 `hspokeW_fails_W` 机检「全 `S` 界在该见证上为假」——这正是放宽的必要性。
-/
import DLMST.ChildConnT
import DLMST.GeneralBranch

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Classical
open GeneralWitness

noncomputable section

/-! ## 门户图的端点 -/

theorem pgW_src0 : (portalGraph GW σW).src (0 : Fin 4) = 2 := by
  rw [src_portalGraph, GW_src0, portal_0]

theorem pgW_dst0 : (portalGraph GW σW).dst (0 : Fin 4) = 3 := by
  rw [dst_portalGraph, GW_dst0, portal_1]

theorem pgW_src1 : (portalGraph GW σW).src (1 : Fin 4) = 3 := by
  rw [src_portalGraph, GW_src1, portal_2]

theorem pgW_dst1 : (portalGraph GW σW).dst (1 : Fin 4) = 2 := by
  rw [dst_portalGraph, GW_dst1, portal_3]

theorem pgW_src2 : (portalGraph GW σW).src (2 : Fin 4) = 2 := by
  rw [src_portalGraph, GW_src2, portal_0]

theorem pgW_dst2 : (portalGraph GW σW).dst (2 : Fin 4) = 3 := by
  rw [dst_portalGraph, GW_dst2, portal_2]

theorem pgW_src3 : (portalGraph GW σW).src (3 : Fin 4) = 3 := by
  rw [src_portalGraph, GW_src3, portal_1]

theorem pgW_dst3 : (portalGraph GW σW).dst (3 : Fin 4) = 2 := by
  rw [dst_portalGraph, GW_dst3, portal_3]

/-- 阈值 `w(e) = 1` 上的子实例边集只剩 `l = 1`。 -/
theorem S_filter_W :
    ({1, 2, 3} : Finset (Fin 4)).filter
      (fun f => GW.weight f ≤ GW.weight (0 : Fin 4)) = {1} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  constructor
  · rw [Finset.mem_filter]
    refine ⟨by decide, ?_⟩
    show GW.weight (1 : Fin 4) ≤ GW.weight (0 : Fin 4)
    norm_num [GW_w1, GW_w0]
  · intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨hfS, hw⟩ := hf
    fin_cases f
    · exact absurd hfS (by decide)
    · rfl
    · exfalso
      change GW.weight (2 : Fin 4) ≤ GW.weight (0 : Fin 4) at hw
      rw [GW_w2, GW_w0] at hw
      norm_num at hw
    · exfalso
      change GW.weight (3 : Fin 4) ≤ GW.weight (0 : Fin 4) at hw
      rw [GW_w3, GW_w0] at hw
      norm_num at hw

/-! ## 子方 MSF：`T = {l}` -/

/-- `{l}` 是门户图的森林：单边 `3 ≠ 2`，空边集不连通两端。 -/
theorem forest_W1 : IsForest (portalGraph GW σW) ({1} : Finset (Fin 4)) :=
  IsForest.add IsForest.empty (by rw [pgW_src1, pgW_dst1]; decide)
    (by
      intro h
      have h' := conn_empty_eq (G := portalGraph GW σW) h
      rw [pgW_src1, pgW_dst1] at h'
      exact absurd h' (by decide))

/-- `{l}` 在门户图上张成 `S`：每条 `S` 内边的门户端点都由 `l` 连接。 -/
theorem span_W : ∀ e ∈ ({1, 2, 3} : Finset (Fin 4)),
    (portalGraph GW σW).src e ≠ (portalGraph GW σW).dst e →
    Conn (portalGraph GW σW) ({1} : Finset (Fin 4))
      ((portalGraph GW σW).src e) ((portalGraph GW σW).dst e) := by
  intro e he _
  fin_cases e
  · exact absurd he (by decide)
  · change Conn (portalGraph GW σW) ({1} : Finset (Fin 4)) 3 2
    exact Conn.step 1 (by decide)
  · change Conn (portalGraph GW σW) ({1} : Finset (Fin 4)) 2 3
    exact (Conn.step 1 (by decide)).symm
  · change Conn (portalGraph GW σW) ({1} : Finset (Fin 4)) 3 2
    exact Conn.step 1 (by decide)

/-- **`T = {l}` 是门户图在 `S` 上的 MSF**：`S` 的每条边都连 `2–3`，故任何生成森林的边都落在
`{2,3}` 上；分量计数给出 `|T'| ≤ 1`，非空性由边 `e` 的门户端点 `2 ≠ 3` 给出。 -/
theorem hT_W : IsMSFOf (portalGraph GW σW) ({1, 2, 3} : Finset (Fin 4))
    ({1} : Finset (Fin 4)) := by
  refine ⟨⟨forest_W1, by decide, span_W⟩, ?_⟩
  intro T' hT'
  obtain ⟨hT'f, hT'S, hT'sp⟩ := hT'
  have hP : ∀ e ∈ T', ((portalGraph GW σW).src e ∈ ({2, 3} : Finset (Fin 4)) ↔
      (portalGraph GW σW).dst e ∈ ({2, 3} : Finset (Fin 4))) := by
    intro e he
    have heS : e ∈ ({1, 2, 3} : Finset (Fin 4)) := hT'S he
    fin_cases e
    · exact absurd heS (by decide)
    · change ((3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) ↔
        (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)))
      decide
    · change ((2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) ↔
        (3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)))
      decide
    · change ((3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) ↔
        (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)))
      decide
  have hP' : ∀ e ∈ T', ((portalGraph GW σW).src e ∈ ({0, 2, 3} : Finset (Fin 4)) ↔
      (portalGraph GW σW).dst e ∈ ({0, 2, 3} : Finset (Fin 4))) := by
    intro e he
    have heS : e ∈ ({1, 2, 3} : Finset (Fin 4)) := hT'S he
    fin_cases e
    · exact absurd heS (by decide)
    · change ((3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) ↔
        (2 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)))
      decide
    · change ((2 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) ↔
        (3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)))
      decide
    · change ((3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) ↔
        (2 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)))
      decide
  have h02 : comp (portalGraph GW σW) T' (0 : Fin 4) ≠ comp (portalGraph GW σW) T' 2 := by
    intro heq
    have hc : Conn (portalGraph GW σW) T' (0 : Fin 4) 2 := conn_of_comp_eq heq
    exact absurd ((conn_iff_mem hP hc).mpr (by decide)) (by decide)
  have h01 : comp (portalGraph GW σW) T' (0 : Fin 4) ≠ comp (portalGraph GW σW) T' 1 := by
    intro heq
    have hc : Conn (portalGraph GW σW) T' (0 : Fin 4) 1 := conn_of_comp_eq heq
    exact absurd ((conn_iff_mem hP' hc).mp (by decide)) (by decide)
  have h12 : comp (portalGraph GW σW) T' (1 : Fin 4) ≠ comp (portalGraph GW σW) T' 2 := by
    intro heq
    have hc : Conn (portalGraph GW σW) T' (1 : Fin 4) 2 := conn_of_comp_eq heq
    exact absurd ((conn_iff_mem hP hc).mpr (by decide)) (by decide)
  have hc3 : 3 ≤ compCount (portalGraph GW σW) T' := by
    have hsub : ({comp (portalGraph GW σW) T' (0 : Fin 4), comp (portalGraph GW σW) T' 1,
        comp (portalGraph GW σW) T' 2} : Finset (Finset (Fin 4))) ⊆
        Finset.univ.image (comp (portalGraph GW σW) T') := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rcases hc with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    have hcard : ({comp (portalGraph GW σW) T' (0 : Fin 4), comp (portalGraph GW σW) T' 1,
        comp (portalGraph GW σW) T' 2} : Finset (Finset (Fin 4))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]),
        Finset.card_singleton]
    calc 3 = _ := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hcard := card_add_compCount (G := portalGraph GW σW) hT'f
  have hV : Fintype.card (Fin 4) = 4 := by simp
  rw [hV] at hcard
  have hone : T'.card ≤ 1 := by omega
  have hne0 : T' ≠ ∅ := by
    intro h0
    have hc : Conn (portalGraph GW σW) T'
        ((portalGraph GW σW).src (1 : Fin 4)) ((portalGraph GW σW).dst 1) :=
      hT'sp 1 (by decide) (by rw [pgW_src1, pgW_dst1]; decide)
    rw [h0] at hc
    have h' := conn_empty_eq (G := portalGraph GW σW) hc
    rw [pgW_src1, pgW_dst1] at h'
    exact absurd h' (by decide)
  have hpos : 0 < T'.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne0)
  have hcard1 : T'.card = 1 := by omega
  obtain ⟨f, hfT⟩ := Finset.card_eq_one.mp hcard1
  rw [hfT]
  have hfS : f ∈ ({1, 2, 3} : Finset (Fin 4)) := hT'S (by rw [hfT]; exact Finset.mem_singleton_self f)
  show wsum (portalGraph GW σW) ({1} : Finset (Fin 4)) ≤
    wsum (portalGraph GW σW) ({f} : Finset (Fin 4))
  rw [wsum, wsum, Finset.sum_singleton, Finset.sum_singleton]
  show GW.weight (1 : Fin 4) ≤ GW.weight f
  have hfcase : f = 1 ∨ f = 2 ∨ f = 3 := by
    rcases Finset.mem_insert.mp hfS with h | h
    · exact Or.inl h
    · rcases Finset.mem_insert.mp h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp h))
  rcases hfcase with rfl | rfl | rfl <;> norm_num [GW_w1, GW_w2, GW_w3]

/-! ## 孩子证书的其余两项 -/

/-- 门户图在阈值 `1` 上经 `l` 连通端口 `2` 与 `3`。 -/
theorem hconn_W : Conn (portalGraph GW σW)
    (({1, 2, 3} : Finset (Fin 4)).filter fun f => GW.weight f ≤ GW.weight (0 : Fin 4))
    (portal GW σW (GW.src (0 : Fin 4))) (portal GW σW (GW.dst (0 : Fin 4))) := by
  rw [S_filter_W, GW_src0, GW_dst0, portal_0, portal_1]
  show Conn (portalGraph GW σW) ({1} : Finset (Fin 4)) 2 3
  rw [← pgW_dst1, ← pgW_src1]
  exact (Conn.step 1 (by decide)).symm

/-- `l` 两端的辐条都是 `l`（权 `1`），满足逐 `T` 的辐条界。 -/
theorem hspT_W : ∀ f ∈ ({1} : Finset (Fin 4)),
    σW (GW.src f) ∈ ({1, 2, 3} : Finset (Fin 4)) ∧
    GW.weight (σW (GW.src f)) ≤ GW.weight (0 : Fin 4) ∧
    σW (GW.dst f) ∈ ({1, 2, 3} : Finset (Fin 4)) ∧
    GW.weight (σW (GW.dst f)) ≤ GW.weight (0 : Fin 4) := by
  intro f hf
  have hf1 : f = 1 := Finset.mem_singleton.mp hf
  subst hf1
  rw [GW_src1, GW_dst1, σW_2, σW_3, GW_w1, GW_w0]
  exact ⟨by decide, le_refl _, by decide, le_refl _⟩

/-- **全 `S` 辐条界在该见证上不可满足**：`x = 2` 的端点 `0` 上的辐条是 `x` 本身（权 `5`）。 -/
theorem hspokeW_fails_W :
    ¬ (∀ f ∈ ({1, 2, 3} : Finset (Fin 4)),
        GW.weight (σW (GW.src f)) ≤ GW.weight (0 : Fin 4) ∧
        GW.weight (σW (GW.dst f)) ≤ GW.weight (0 : Fin 4)) := by
  intro h
  have h2 := (h 2 (by decide)).1
  rw [GW_src2, σW_0, GW_w2, GW_w0] at h2
  norm_num at h2

/-! ## 导出 `StepData`：`es`/`hlift` 由孩子证书取出 -/

/-- 见证的 `StepData`，`hlift` 由 `liftsLe_of_childConnT` 从 `T = {l}` 的证书导出。 -/
noncomputable def stepWT : StepData (G := GW) HW (0 : Fin 4)
    ({1, 2, 3} : Finset (Fin 4)) ({1, 2, 3} : Finset (Fin 4)) (0 : Fin 2) (0 : Fin 2) :=
  StepData.ofChildConnT (G := GW) (H := HW) (e := 0) (F := {1, 2, 3}) (F₁ := {1, 2, 3})
    (b := 0) (r := 0)
    (fun _ _ _ => rfl) HW_pref_00 (fun _ => rfl)
    (by
      intro i hi
      have hi1 : i = (1 : Fin 2) := by
        apply Fin.ext
        show (i : ℕ) = 1
        have := i.isLt
        omega
      rw [hi1]
      show ({1, 2, 3} : Finset (Fin 4)) ⊆ FW 0 1
      rw [HW_FW_01])
    (fun _ h => h) {1, 2, 3} isMSFOf_W
    (by
      intro x
      fin_cases x
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inr (by decide))
    (by intro x; fin_cases x <;> decide)
    {1} hT_W hconn_W hspT_W

/-- 导出链的边都落在 `T = {l}` 内。 -/
theorem stepWT_es_sub : ∀ f ∈ stepWT.es, f ∈ ({1} : Finset (Fin 4)) := by
  have hspec := Classical.choose_spec
    (liftsLe_of_childConnT (θ := GW.weight (0 : Fin 4)) hT_W hconn_W hspT_W)
  exact hspec.1

/-- 导出链就是 `StepData.hlift`：非手给数据。 -/
theorem stepWT_hlift :
    LiftsLe GW σW ({1, 2, 3} : Finset (Fin 4)) (GW.weight (0 : Fin 4))
      (portal GW σW (GW.src (0 : Fin 4))) stepWT.es (portal GW σW (GW.dst (0 : Fin 4))) :=
  stepWT.hlift

/-- **非空真**：孩子证书组装的 `StepData` 在不支持边上仍给出 `badFor`。 -/
theorem stepWT_badFor : HW.badFor (0 : Fin 4) ((0 : Fin 2), (0 : Fin 2)) :=
  stepWT.badFor stepW_not_supported

end

end DLMST