/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# 门户图口径的 MSF 与父图口径的 MSF：可迁移性与不可迁移性

第 136 批（`PortalGraph.lean`）把子实例重建为门户图 `portalGraph G σ`（两端替换为门户、权重
保留），并在图层面证明了「返回路径存在 ↔ 门户图在阈值上连通」。第 137 批的收尾记录里留下的
候选是：**把 `StepData.hmsf`（父方口径 `IsMSFOf G S T`）换到门户图口径**——问题在于这一步是
否可导。

本批把这个问题机器化。结论分三层：

1. **一致即可迁移**（构件，无条件）：若两张图在边集 `A` 上端点与权重一致（`AgreeOn G G' A`），
   那么 `Conn`、`IsForest`、`wsum`、`IsSpanningForestOf`、`IsMSFOf` 这五个概念在 `A` 内的边集上
   逐一对应（`conn_congr` … `isMSFOf_congr`）。特别地，若 `S` 内的边两端都是不动点
   （`portal G σ v = v`），则门户图与父图在 `S` 上一致，从而
   `msfOf_portal_iff_of_fixed : IsMSFOf (portalGraph G σ) S T ↔ IsMSFOf G S T`。

2. **一般情形不可迁移（父方足够、门户方不够）**：在 3 顶点 4 边的见证图 `GT` 上，
   `T = {1}` 是门户图上的 MSF（权重和 2，任何门户生成森林至少含 `e1`（权重 2）或 `e3`（权重 4）），
   但在父图上 `{1}` 连 `e0` 的两端都连不上——`¬ IsMSFOf GT univ {1}`。

3. **反方向也不可迁移（门户方足够、父方不够）**：同一张图上 `T = {0,1}` 是父图上的 MSF
   （生成森林，权重和 3；任何父方生成森林必须含 `e1` 或 `e3`，且含 `e0` 或再含一条边，
   逐情形下界为 3），但在门户图上 `e0` 是自环 `2–2`，森林不可能含自环——`¬ IsForest`，
   于是 `¬ IsMSFOf (portalGraph GT σT) univ {0,1}`。

因此 `StepData.hmsf` 若改用门户图口径，是**附加假设而非可导结论**，除非另有「`S` 上端点为不动点」
一类的一致性条件。这落实了第 136 批文档里的注：多出来的假设不是空的，两个方向都能给出反例。

边界（未确认项，与既有一致）：本批只处理 MSF 口径的迁移与反例，不触及一般情形 Lemma 3.7 的
过程证明（不支持 ⇒ 自身轮次为坏轮），也不触及论文递归（B1/B7）。结论仍为「可信，未确认」。
-/

import DLMST.PortalGraph
import DLMST.GeneralBranch

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G G' : WGraph V E}

/-! ## 一致性与迁移 -/

/-- **两张图在边集 `A` 上一致**：每条 `A` 内的边端点与权重都相同。 -/
def AgreeOn (G G' : WGraph V E) (A : Finset E) : Prop :=
  ∀ f ∈ A, G.src f = G'.src f ∧ G.dst f = G'.dst f ∧ G.weight f = G'.weight f

theorem AgreeOn.symm {A : Finset E} (h : AgreeOn G G' A) : AgreeOn G' G A :=
  fun f hf => ⟨(h f hf).1.symm, (h f hf).2.1.symm, (h f hf).2.2.symm⟩

/-- 一致性把连通性搬过去（两个方向，`A` 内的边集）。 -/
theorem conn_congr {A : Finset E} (h : AgreeOn G G' A) :
    ∀ {F : Finset E}, F ⊆ A → ∀ {u v : V}, (Conn G F u v ↔ Conn G' F u v) := by
  intro F hF u v
  constructor
  · intro hc
    induction hc with
    | refl x => exact Conn.refl x
    | step e he =>
        have h1 := (h e (hF he)).1
        have h2 := (h e (hF he)).2.1
        rw [h1, h2]
        exact Conn.step e he
    | symm _ ih => exact Conn.symm ih
    | trans _ _ ih₁ ih₂ => exact Conn.trans ih₁ ih₂
  · intro hc
    induction hc with
    | refl x => exact Conn.refl x
    | step e he =>
        have h1 := (h e (hF he)).1
        have h2 := (h e (hF he)).2.1
        rw [← h1, ← h2]
        exact Conn.step (G := G) e he
    | symm _ ih => exact Conn.symm ih
    | trans _ _ ih₁ ih₂ => exact Conn.trans ih₁ ih₂

theorem wsum_congr {A : Finset E} (h : AgreeOn G G' A) {F : Finset E} (hF : F ⊆ A) :
    wsum G F = wsum G' F :=
  Finset.sum_congr rfl fun f hf => (h f (hF hf)).2.2

/-- 一致性把森林性搬过去（单向；两个方向用 `h.symm`）。 -/
theorem IsForest.of_agree {A : Finset E} (h : AgreeOn G G' A) :
    ∀ {F : Finset E}, IsForest G F → F ⊆ A → IsForest G' F := by
  intro F hT
  induction hT with
  | empty => intro _; exact IsForest.empty
  | @add F e hF' he hnot ih =>
      intro hsub
      have hsubF : F ⊆ A := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have heA : e ∈ A := hsub (Finset.mem_insert_self e F)
      have he' : G'.src e ≠ G'.dst e := by
        rw [← (h e heA).1, ← (h e heA).2.1]
        exact he
      have hnot' : ¬ Conn G' F (G'.src e) (G'.dst e) := by
        intro hc
        have hc' : Conn G F (G.src e) (G.dst e) := by
          rw [(h e heA).1, (h e heA).2.1]
          exact (conn_congr h hsubF).mpr hc
        exact hnot hc'
      exact IsForest.add (ih hsubF) he' hnot'

theorem isForest_congr {A : Finset E} (h : AgreeOn G G' A) {F : Finset E} (hF : F ⊆ A) :
    IsForest G F ↔ IsForest G' F :=
  ⟨fun hT => IsForest.of_agree h hT hF, fun hT => IsForest.of_agree h.symm hT hF⟩

theorem IsSpanningForestOf.of_agree {A S : Finset E} (h : AgreeOn G G' A) (hSA : S ⊆ A)
    {T : Finset E} (hT : IsSpanningForestOf G S T) : IsSpanningForestOf G' S T := by
  obtain ⟨hfor, hTS, hspan⟩ := hT
  have hTA : T ⊆ A := hTS.trans hSA
  refine ⟨(isForest_congr h hTA).mp hfor, hTS, ?_⟩
  intro e he hne
  have heA := hSA he
  have hne' : G.src e ≠ G.dst e := by
    rw [(h e heA).1, (h e heA).2.1]
    exact hne
  have hc := hspan e he hne'
  have hc' : Conn G' T (G'.src e) (G'.dst e) := by
    rw [← (h e heA).1, ← (h e heA).2.1]
    exact (conn_congr h hTA).mp hc
  exact hc'

theorem isSpanningForestOf_congr {A S : Finset E} (h : AgreeOn G G' A) (hSA : S ⊆ A)
    (T : Finset E) :
    IsSpanningForestOf G S T ↔ IsSpanningForestOf G' S T :=
  ⟨IsSpanningForestOf.of_agree h hSA, IsSpanningForestOf.of_agree h.symm hSA⟩

theorem IsMSFOf.of_agree {A S : Finset E} (h : AgreeOn G G' A) (hSA : S ⊆ A)
    {T : Finset E} (hT : IsMSFOf G S T) : IsMSFOf G' S T := by
  obtain ⟨hsp, hmin⟩ := hT
  refine ⟨IsSpanningForestOf.of_agree h hSA hsp, ?_⟩
  intro T' hT'
  have hspG : IsSpanningForestOf G S T' := (isSpanningForestOf_congr h hSA T').mpr hT'
  have hTA : T ⊆ A := hsp.2.1.trans hSA
  have hT'A : T' ⊆ A := hspG.2.1.trans hSA
  calc wsum G' T = wsum G T := (wsum_congr h hTA).symm
    _ ≤ wsum G T' := hmin T' hspG
    _ = wsum G' T' := wsum_congr h hT'A

theorem isMSFOf_congr {A S : Finset E} (h : AgreeOn G G' A) (hSA : S ⊆ A) (T : Finset E) :
    IsMSFOf G S T ↔ IsMSFOf G' S T :=
  ⟨IsMSFOf.of_agree h hSA, IsMSFOf.of_agree h.symm hSA⟩

/-- **不动点条件给出一致性**：若 `S` 内每条边的两端门户都是其自身，则父图与门户图在 `S` 上一致。 -/
theorem agreeOn_portal_of_fixed {σ : V → E} {S : Finset E}
    (hfix : ∀ e ∈ S, portal G σ (G.src e) = G.src e ∧ portal G σ (G.dst e) = G.dst e) :
    AgreeOn G (portalGraph G σ) S := by
  intro f hf
  refine ⟨?_, ?_, rfl⟩
  · rw [src_portalGraph]
    exact (hfix f hf).1.symm
  · rw [dst_portalGraph]
    exact (hfix f hf).2.symm

/-- **不动点条件下的口径等价**：门户图上的 MSF 当且仅当父图上的 MSF。这是 `StepData.hmsf`
换口径的充分条件。 -/
theorem msfOf_portal_iff_of_fixed {σ : V → E} {S T : Finset E}
    (hfix : ∀ e ∈ S, portal G σ (G.src e) = G.src e ∧ portal G σ (G.dst e) = G.dst e) :
    IsMSFOf (portalGraph G σ) S T ↔ IsMSFOf G S T :=
  (isMSFOf_congr (agreeOn_portal_of_fixed hfix) (Finset.Subset.refl S) T).symm

/-! ## 反例：一般情形两方向都不可迁移

见证图 `GT`：3 顶点 4 条边，`e0 = 0–1 (1)`、`e1 = 1–2 (2)`、`e2 = 0–1 (3)`、`e3 = 0–2 (4)`；
辐条 `σT = (e3, e1, e1)`，门户 `p = (2, 2, 1)`。门户图：`e0, e2` 是 `2–2` 自环，
`e1, e3` 都是 `2–1`。 -/

namespace PortalMSFDemo

/-- 3 顶点 4 边的见证图。权重取 `e + 1`，端点：`e1 = 1–2`、`e3 = 0–2`、其余 `0–1`。 -/
def GT : WGraph (Fin 3) (Fin 4) where
  endpoints e := if e = 1 then (1, 2) else if e = 3 then (0, 2) else (0, 1)
  weight e := ((e : ℕ) : ℝ) + 1

/-- 辐条：`σ 0 = e3`（0–2），`σ 1 = σ 2 = e1`（1–2）。门户 `p = (2, 2, 1)`。 -/
def σT : Fin 3 → Fin 4 := fun v => if v = 0 then 3 else 1

theorem src0 : GT.src (0 : Fin 4) = 0 := by decide
theorem dst0 : GT.dst (0 : Fin 4) = 1 := by decide
theorem src1 : GT.src (1 : Fin 4) = 1 := by decide
theorem dst1 : GT.dst (1 : Fin 4) = 2 := by decide
theorem src2 : GT.src (2 : Fin 4) = 0 := by decide
theorem dst2 : GT.dst (2 : Fin 4) = 1 := by decide
theorem src3 : GT.src (3 : Fin 4) = 0 := by decide
theorem dst3 : GT.dst (3 : Fin 4) = 2 := by decide

theorem portal_0 : portal GT σT (0 : Fin 3) = 2 := by decide
theorem portal_1 : portal GT σT (1 : Fin 3) = 2 := by decide
theorem portal_2 : portal GT σT (2 : Fin 3) = 1 := by decide

theorem psrc0 : (portalGraph GT σT).src (0 : Fin 4) = 2 := by
  rw [src_portalGraph, src0, portal_0]
theorem pdst0 : (portalGraph GT σT).dst (0 : Fin 4) = 2 := by
  rw [dst_portalGraph, dst0, portal_1]
theorem psrc1 : (portalGraph GT σT).src (1 : Fin 4) = 2 := by
  rw [src_portalGraph, src1, portal_1]
theorem pdst1 : (portalGraph GT σT).dst (1 : Fin 4) = 1 := by
  rw [dst_portalGraph, dst1, portal_2]
theorem psrc2 : (portalGraph GT σT).src (2 : Fin 4) = 2 := by
  rw [src_portalGraph, src2, portal_0]
theorem pdst2 : (portalGraph GT σT).dst (2 : Fin 4) = 2 := by
  rw [dst_portalGraph, dst2, portal_1]
theorem psrc3 : (portalGraph GT σT).src (3 : Fin 4) = 2 := by
  rw [src_portalGraph, src3, portal_0]
theorem pdst3 : (portalGraph GT σT).dst (3 : Fin 4) = 1 := by
  rw [dst_portalGraph, dst3, portal_2]

/-- `Fin 4` 的枚举（`decide` 一次，避免 `fin_cases` 的转换项）。 -/
theorem fin4_cases (e : Fin 4) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by
  revert e
  decide

theorem w_nonneg : ∀ e : Fin 4, 0 ≤ GT.weight e := by
  intro e
  have := Nat.cast_nonneg (α := ℝ) (e : ℕ)
  simp only [GT]
  linarith

theorem wsum_single1 : wsum GT ({1} : Finset (Fin 4)) = 2 := by
  rw [wsum, Finset.sum_singleton]
  norm_num [GT]

theorem wsum_single3 : wsum GT ({3} : Finset (Fin 4)) = 4 := by
  rw [wsum, Finset.sum_singleton]
  norm_num [GT]

theorem wsum_pair01 : wsum GT ({0, 1} : Finset (Fin 4)) = 3 := by
  rw [wsum, Finset.sum_pair (by decide)]
  norm_num [GT]

/-- 门户图权重与父图一致（逐边同函数），故权重和也一致。 -/
theorem pwsum_single1 : wsum (portalGraph GT σT) ({1} : Finset (Fin 4)) = 2 :=
  wsum_single1

theorem pwsum_single3 : wsum (portalGraph GT σT) ({3} : Finset (Fin 4)) = 4 :=
  wsum_single3

/-! ### 方向一：门户图 MSF 但父图非 MSF -/

/-- 父图上 `F ⊆ {1}` 时连不上 `e0` 的两端（着色 `{1,2}`）。 -/
theorem not_conn01_of_single_subset {F : Finset (Fin 4)} (hF : F ⊆ ({1} : Finset (Fin 4))) :
    ¬ Conn GT F (0 : Fin 3) (1 : Fin 3) := by
  intro hc
  have hP : ∀ e ∈ F,
      (GT.src e ∈ ({1, 2} : Finset (Fin 3)) ↔ GT.dst e ∈ ({1, 2} : Finset (Fin 3))) := by
    intro e he
    have he1 : e = 1 := by have := hF he; simpa using this
    subst he1
    rw [src1, dst1]
    decide
  have hmem := conn_iff_mem (G := GT) hP hc
  exact absurd (hmem.mpr (by decide)) (by decide)

/-- 父图上 `{1}` 连不上 `e0` 的两端。 -/
theorem not_conn01_single : ¬ Conn GT ({1} : Finset (Fin 4)) (0 : Fin 3) (1 : Fin 3) :=
  not_conn01_of_single_subset (Finset.Subset.refl _)

theorem not_span_01_single :
    ¬ IsSpanningForestOf GT (Finset.univ : Finset (Fin 4)) ({1} : Finset (Fin 4)) := by
  intro hsp
  exact not_conn01_single (hsp.2.2 0 (Finset.mem_univ _) (by rw [src0, dst0]; decide))

theorem not_msf_GT_single : ¬ IsMSFOf GT (Finset.univ : Finset (Fin 4)) ({1} : Finset (Fin 4)) :=
  fun h => not_span_01_single h.1

theorem p_forest_1 : IsForest (portalGraph GT σT) ({1} : Finset (Fin 4)) := by
  have h := IsForest.add (IsForest.empty (G := portalGraph GT σT)) (e := (1 : Fin 4)) ?_ ?_
  · simpa using h
  · rw [psrc1, pdst1]
    decide
  · intro hc
    have h := conn_empty_eq hc
    rw [psrc1, pdst1] at h
    exact absurd h (by decide)

theorem p_span_1 :
    IsSpanningForestOf (portalGraph GT σT) (Finset.univ : Finset (Fin 4))
      ({1} : Finset (Fin 4)) := by
  refine ⟨p_forest_1, Finset.subset_univ _, ?_⟩
  intro e _ hne
  rcases fin4_cases e with rfl | rfl | rfl | rfl
  · rw [psrc0, pdst0] at hne
    exact absurd rfl hne
  · simpa [psrc1, pdst1] using
      Conn.step (G := portalGraph GT σT) (1 : Fin 4) (by decide)
  · rw [psrc2, pdst2] at hne
    exact absurd rfl hne
  · simpa [psrc3, pdst3, psrc1, pdst1] using
      Conn.step (G := portalGraph GT σT) (1 : Fin 4) (by decide)

/-- 门户图上连通 `2` 与 `1` 的边集必含 `e1` 或 `e3`（`e0, e2` 是 `2–2` 自环）。 -/
theorem p_mem_one_or_three {F : Finset (Fin 4)}
    (h : Conn (portalGraph GT σT) F (2 : Fin 3) (1 : Fin 3)) :
    (1 : Fin 4) ∈ F ∨ (3 : Fin 4) ∈ F := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h3⟩ := hcon
  have hsub : F ⊆ ({0, 2} : Finset (Fin 4)) := by
    intro e he
    rcases fin4_cases e with rfl | rfl | rfl | rfl
    · simp
    · exact absurd he h1
    · simp
    · exact absurd he h3
  have hP : ∀ e ∈ F,
      ((portalGraph GT σT).src e ∈ ({2} : Finset (Fin 3)) ↔
        (portalGraph GT σT).dst e ∈ ({2} : Finset (Fin 3))) := by
    intro e he
    have he' := hsub he
    have he02 : e = 0 ∨ e = 2 := by simpa using he'
    rcases he02 with rfl | rfl <;> decide
  have hmem := conn_iff_mem (G := portalGraph GT σT) hP h
  exact absurd (hmem.mp (by decide)) (by decide)

theorem p_msf_1 :
    IsMSFOf (portalGraph GT σT) (Finset.univ : Finset (Fin 4)) ({1} : Finset (Fin 4)) := by
  refine ⟨p_span_1, ?_⟩
  intro T' hT'
  have hc := hT'.2.2 1 (Finset.mem_univ _) (by rw [psrc1, pdst1]; decide)
  have hmem := p_mem_one_or_three (F := T') hc
  have hle : (2 : ℝ) ≤ wsum (portalGraph GT σT) T' := by
    rcases hmem with h1 | h3
    · have := Finset.single_le_sum (f := (portalGraph GT σT).weight)
          (fun i _ => w_nonneg i) h1
      have hw1 : (portalGraph GT σT).weight (1 : Fin 4) = 2 := by
        show GT.weight (1 : Fin 4) = 2
        norm_num [GT]
      rw [hw1] at this
      have hge : (2 : ℝ) ≤ wsum (portalGraph GT σT) T' := this
      exact hge
    · have := Finset.single_le_sum (f := (portalGraph GT σT).weight)
          (fun i _ => w_nonneg i) h3
      have hw3 : (portalGraph GT σT).weight (3 : Fin 4) = 4 := by
        show GT.weight (3 : Fin 4) = 4
        norm_num [GT]
      rw [hw3] at this
      have hge : (4 : ℝ) ≤ wsum (portalGraph GT σT) T' := this
      linarith
  rw [pwsum_single1]
  exact hle

/-- **方向一**：`{1}` 是门户图上的 MSF，但不是父图上的 MSF。 -/
theorem portal_msf_not_parent :
    IsMSFOf (portalGraph GT σT) (Finset.univ : Finset (Fin 4)) ({1} : Finset (Fin 4)) ∧
      ¬ IsMSFOf GT (Finset.univ : Finset (Fin 4)) ({1} : Finset (Fin 4)) :=
  ⟨p_msf_1, not_msf_GT_single⟩

/-! ### 方向二：父图 MSF 但门户图非 MSF -/

theorem forest_GT_01 : IsForest GT ({0, 1} : Finset (Fin 4)) := by
  have h0 : IsForest GT ({0} : Finset (Fin 4)) := by
    have h := IsForest.add (IsForest.empty (G := GT)) (e := (0 : Fin 4)) ?_ ?_
    · simpa using h
    · rw [src0, dst0]
      decide
    · intro hc
      have h := conn_empty_eq hc
      rw [src0, dst0] at h
      exact absurd h (by decide)
  have h1 : IsForest GT (insert (1 : Fin 4) ({0} : Finset (Fin 4))) := by
    refine IsForest.add h0 ?_ ?_
    · rw [src1, dst1]
      decide
    · intro hc
      have hP : ∀ e ∈ ({0} : Finset (Fin 4)),
          (GT.src e ∈ ({0, 1} : Finset (Fin 3)) ↔ GT.dst e ∈ ({0, 1} : Finset (Fin 3))) := by
        intro e he
        have he0 : e = 0 := by simpa using he
        subst he0
        rw [src0, dst0]
        decide
      have hmem := conn_iff_mem (G := GT) hP hc
      exact absurd (hmem.mp (by decide)) (by decide)
  rw [show ({0, 1} : Finset (Fin 4)) = insert 1 ({0} : Finset (Fin 4)) by decide]
  exact h1

theorem span_GT_01 :
    IsSpanningForestOf GT (Finset.univ : Finset (Fin 4)) ({0, 1} : Finset (Fin 4)) := by
  refine ⟨forest_GT_01, Finset.subset_univ _, ?_⟩
  intro e _ hne
  rcases fin4_cases e with rfl | rfl | rfl | rfl
  · exact Conn.step (G := GT) (0 : Fin 4) (by decide)
  · exact Conn.step (G := GT) (1 : Fin 4) (by decide)
  · exact Conn.step (G := GT) (0 : Fin 4) (by decide)
  · exact (Conn.step (G := GT) (0 : Fin 4) (by decide)).trans
      (Conn.step (G := GT) (1 : Fin 4) (by decide))

/-- 父图上连通 `1` 与 `2` 的边集必含 `e1` 或 `e3`（`e0, e2` 只在 `{0,1}` 内）。 -/
theorem mem_one_or_three {F : Finset (Fin 4)}
    (h : Conn GT F (1 : Fin 3) (2 : Fin 3)) :
    (1 : Fin 4) ∈ F ∨ (3 : Fin 4) ∈ F := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h3⟩ := hcon
  have hsub : F ⊆ ({0, 2} : Finset (Fin 4)) := by
    intro e he
    rcases fin4_cases e with rfl | rfl | rfl | rfl
    · simp
    · exact absurd he h1
    · simp
    · exact absurd he h3
  have hP : ∀ e ∈ F,
      (GT.src e ∈ ({0, 1} : Finset (Fin 3)) ↔ GT.dst e ∈ ({0, 1} : Finset (Fin 3))) := by
    intro e he
    have he' := hsub he
    have he02 : e = 0 ∨ e = 2 := by simpa using he'
    rcases he02 with rfl | rfl
    · rw [src0, dst0]
      decide
    · rw [src2, dst2]
      decide
  have hmem := conn_iff_mem (G := GT) hP h
  exact absurd (hmem.mp (by decide)) (by decide)

/-- 父图生成森林必含 `e1` 或 `e3`，且若只多一条边则再必含 `e0` 或 `e2`；据此下界为 3。 -/
theorem wsum_ge_three {T' : Finset (Fin 4)}
    (hT' : IsSpanningForestOf GT (Finset.univ : Finset (Fin 4)) T') :
    (3 : ℝ) ≤ wsum GT T' := by
  have hc := hT'.2.2 1 (Finset.mem_univ _) (by rw [src1, dst1]; decide)
  have hmem := mem_one_or_three (F := T') hc
  rcases hmem with h1 | h3
  · by_cases h0 : (0 : Fin 4) ∈ T'
    · have hsub : ({0, 1} : Finset (Fin 4)) ⊆ T' := by
        intro x hx
        rcases (by simpa using hx : x = 0 ∨ x = 1) with rfl | rfl
        · exact h0
        · exact h1
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => w_nonneg i)
      have hle' : wsum GT ({0, 1} : Finset (Fin 4)) ≤ wsum GT T' := hle
      rw [wsum_pair01] at hle'
      linarith
    · by_cases h2 : (2 : Fin 4) ∈ T'
      · have := Finset.single_le_sum (f := GT.weight) (fun i _ => w_nonneg i) h2
        have hw2 : GT.weight (2 : Fin 4) = 3 := by norm_num [GT]
        rw [hw2] at this
        have hge : (3 : ℝ) ≤ wsum GT T' := this
        exact hge
      · by_cases h3m : (3 : Fin 4) ∈ T'
        · have := Finset.single_le_sum (f := GT.weight) (fun i _ => w_nonneg i) h3m
          have hw3 : GT.weight (3 : Fin 4) = 4 := by norm_num [GT]
          rw [hw3] at this
          have hge : (4 : ℝ) ≤ wsum GT T' := this
          linarith
        · exfalso
          have hsub1 : T' ⊆ ({1} : Finset (Fin 4)) := by
            intro x hx
            rcases fin4_cases x with rfl | rfl | rfl | rfl
            · exact absurd hx h0
            · simp
            · exact absurd hx h2
            · exact absurd hx h3m
          exact not_conn01_of_single_subset hsub1
            (hT'.2.2 0 (Finset.mem_univ _) (by rw [src0, dst0]; decide))
  · have := Finset.single_le_sum (f := GT.weight) (fun i _ => w_nonneg i) h3
    have hw3 : GT.weight (3 : Fin 4) = 4 := by norm_num [GT]
    rw [hw3] at this
    have hge : (4 : ℝ) ≤ wsum GT T' := this
    linarith

theorem msf_GT_01 :
    IsMSFOf GT (Finset.univ : Finset (Fin 4)) ({0, 1} : Finset (Fin 4)) :=
  ⟨span_GT_01, fun T' hT' => by
    rw [wsum_pair01]
    exact wsum_ge_three hT'⟩

theorem p_not_forest_01 : ¬ IsForest (portalGraph GT σT) ({0, 1} : Finset (Fin 4)) := by
  intro hF
  have hne := hF.nloop (f := (0 : Fin 4)) (by decide)
  rw [psrc0, pdst0] at hne
  exact hne rfl

theorem p_not_span_01 :
    ¬ IsSpanningForestOf (portalGraph GT σT) (Finset.univ : Finset (Fin 4))
      ({0, 1} : Finset (Fin 4)) :=
  fun h => p_not_forest_01 h.1

/-- **方向二**：`{0,1}` 是父图上的 MSF，但不是门户图上的 MSF。 -/
theorem parent_msf_not_portal :
    IsMSFOf GT (Finset.univ : Finset (Fin 4)) ({0, 1} : Finset (Fin 4)) ∧
      ¬ IsMSFOf (portalGraph GT σT) (Finset.univ : Finset (Fin 4)) ({0, 1} : Finset (Fin 4)) :=
  ⟨msf_GT_01, fun h => p_not_span_01 h.1⟩

/-- 不动点假设在这张见证图上确实不成立（`e1` 的一端 `1` 的门户是 `2`）。 -/
theorem not_fixed_endpoints :
    ¬ ∀ e ∈ (Finset.univ : Finset (Fin 4)),
        portal GT σT (GT.src e) = GT.src e ∧ portal GT σT (GT.dst e) = GT.dst e := by
  intro hfix
  have h := (hfix 1 (Finset.mem_univ _)).2
  rw [dst1, portal_2] at h
  exact absurd h (by decide)

end PortalMSFDemo

end DLMST