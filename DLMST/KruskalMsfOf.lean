/-
# 第一百七十七批：相对 Kruskal——排序扫描的输出是所扫边集的 **MSF**（KruskalMsfOf）

第 176 批只证了「Kruskal 前缀 = 所扫边集的生成森林」。本批补上**最小性**，即把 `IsMSFOf` 整条证出：

* `kruskal_stepOf` — 相对版贪心步：若 `T` 是 `G[S]` 的 MSF、`F ⊆ T`、`e ∈ S` 且 `e` 比 `F` 尚未
  连通的每条 `S` 边都轻，则某个 `G[S]` 的 MSF 含 `insert e F`（交换用 `IsMSFOf.exchange`，
  割边与分离用 `Tree.lean` 的 `crossing`／`sep_of_mem_trail`，只是把「全部边」换成 `S`）；
* `kruskal_invOf` — 相对版循环不变量（`hopen` 只约束 `S` 内的开放边）；
* **`isMSFOf_K`** — `Sorted G l ⟹ IsMSFOf G l.toFinset (K G l ∅)`：排序扫描的 Kruskal 输出是
  所扫边集的最小生成森林（第 176 批的生成森林 + 本批的最小性）；
* `exists_isMSFOf_K` — 每个有限带权图都有排序列表 `l`，使 `K G l ∅` 是**全边集**上的 MSF
  （形状正是第 124 批 `StepData.hmsf : IsMSFOf G S F₁` 在 `S = univ` 的情形）；
* `G4` 运行例。

诚实口径：这把 `StepData` 的父方 `hmsf` 从「未机检的谓词」变成「排序扫描下**可计算地成立**的谓词」，
且对每个 `G` 全边集可满足。仍未写的是：驱动过程要在**同一轮**里同时产出 `F₁`、`S`、`hlift`（子返回）
——`hmsf` 的形状已可满足，但驱动数据里这些字段的**联合**产出仍是未形式化的算法过程。B1/B2 不变。
-/
import DLMST.KruskalSpan
import DLMST.LightSpan

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **相对版贪心步**：`T` 是 `G[S]` 的 MSF、`F ⊆ T`、`e ∈ S` 比 `F` 未连通的每条 `S` 边都轻时，
某个 `G[S]` 的 MSF 含 `insert e F`。 -/
theorem kruskal_stepOf {S T F : Finset E} (hT : IsMSFOf G S T) (hsub : F ⊆ T) {e : E}
    (he : e ∈ S) (hconn : ¬ Conn G F (G.src e) (G.dst e))
    (hmin : ∀ f, f ∈ S → ¬ Conn G F (G.src f) (G.dst f) → G.weight e ≤ G.weight f) :
    ∃ T', IsMSFOf G S T' ∧ insert e F ⊆ T' := by
  classical
  obtain ⟨hTf, hTS, hTsp⟩ := hT.1
  have hne : G.src e ≠ G.dst e := fun heq => hconn (heq ▸ Conn.refl (G.src e))
  -- the `T`-trail between the ends of `e`, reduced so that each of its edges is used once
  obtain ⟨es0, p0, hmem0⟩ := path_of_conn (hTsp e he hne)
  obtain ⟨es, p, hmem, hf⟩ := hTf.exists_consecFree_trail es0 p0 hmem0
  let C : Set V := { x | Conn G F (G.src e) x }
  obtain ⟨g, hg, hcr⟩ : ∃ g ∈ es, (G.src g ∈ C ∧ G.dst g ∉ C) ∨ (G.src g ∉ C ∧ G.dst g ∈ C) :=
    crossing p C (Conn.refl (G.src e)) hconn
  have hgF : ¬ Conn G F (G.src g) (G.dst g) := by
    rcases hcr with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact fun hh => hd (hs.trans hh)
    · exact fun hh => hs (hd.trans hh.symm)
  have hgT : g ∈ T := hmem g hg
  have hgS : g ∈ S := hTS hgT
  have hsep : ¬ Conn G (T.erase g) (G.src e) (G.dst e) := hTf.sep_of_mem_trail p hmem hf hg
  refine ⟨insert e (T.erase g), IsMSFOf.exchange hT hgT he hsep (hmin g hgS hgF), ?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxF
  · exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hsub hxF⟩)
    intro hxg
    exact hgF (Conn.step g (hxg ▸ hxF))

/-- **相对版循环不变量**：`rest` 待扫、`F` 是累加器、某个 `G[S]` 的 MSF 扩展 `F`、`F` 未连通的
每条 `S` 边都在 `rest` 里、`rest` 是排序扫描 `l` 的后缀，则某个 `G[S]` 的 MSF 扩展 `K G rest F`。 -/
theorem kruskal_invOf (l : List E) (hsorted : Sorted G l) {S : Finset E}
    (hSsub : ∀ e, e ∈ l → e ∈ S) :
    ∀ (rest : List E) (F : Finset E), F ⊆ S → (∃ T, IsMSFOf G S T ∧ F ⊆ T) →
      (∀ f, f ∈ S → ¬ Conn G F (G.src f) (G.dst f) → f ∈ rest) →
      (∃ pre, pre ++ rest = l) → ∃ T, IsMSFOf G S T ∧ K G rest F ⊆ T := by
  intro rest
  induction rest with
  | nil => intro F _ hT _ _; rw [K_nil]; exact hT
  | cons e rest' ih =>
    classical
    intro F hFS hextend hopen hsuf
    obtain ⟨pre, hpre⟩ := hsuf
    obtain ⟨T, hTmsf, hFT⟩ := hextend
    have hsuf' : ∃ p, p ++ rest' = l := ⟨pre ++ [e], by rw [List.append_assoc]; exact hpre⟩
    rcases step_eq_or_conn G F e with ⟨hr, hcon⟩ | ⟨ha, hacc⟩
    · -- rejected: the accumulator does not move, and nothing is retired
      have hopen' : ∀ f, f ∈ S → ¬ Conn G F (G.src f) (G.dst f) → f ∈ rest' := by
        intro f hfS hf
        rcases List.mem_cons.mp (hopen f hfS hf) with heq | h
        · subst heq
          exact absurd hcon hf
        · exact h
      obtain ⟨T', hT', hsub⟩ := ih F hFS ⟨T, hTmsf, hFT⟩ hopen' hsuf'
      exact ⟨T', hT', by rw [K_cons, hr]; exact hsub⟩
    · -- accepted: one relative `kruskal_stepOf`, priced by the edges the scan has already retired
      have hel : e ∈ l := by rw [← hpre]; exact List.mem_append.mpr (Or.inr List.mem_cons_self)
      have heS : e ∈ S := hSsub e hel
      have hmin : ∀ f, f ∈ S → ¬ Conn G F (G.src f) (G.dst f) → G.weight e ≤ G.weight f := by
        intro f hfS hf
        rcases List.mem_cons.mp (hopen f hfS hf) with heq | h
        · rw [heq]
        · exact hsorted pre e rest' hpre.symm f h
      have hopen' : ∀ g, g ∈ S → ¬ Conn G (insert e F) (G.src g) (G.dst g) → g ∈ rest' := by
        intro g hgS hg
        rcases List.mem_cons.mp
            (hopen g hgS (fun hc => hg (Conn.mono (Finset.subset_insert e F) hc))) with heq | h
        · rw [heq] at hg
          exfalso
          exact hg (conn_of_mem (Finset.mem_insert_self e F))
        · exact h
      obtain ⟨T₁, hT₁, h₁⟩ := kruskal_stepOf hTmsf hFT heS hacc hmin
      obtain ⟨T₂, hT₂, h₂⟩ := ih (insert e F) (Finset.insert_subset_iff.mpr ⟨heS, hFS⟩)
        ⟨T₁, hT₁, h₁⟩ hopen' hsuf'
      exact ⟨T₂, hT₂, by rw [K_cons, ha]; exact h₂⟩

/-- **Kruskal 前缀是所扫边集的最小生成森林**：排序扫描 ⟹ `IsMSFOf G l.toFinset (K G l ∅)`。 -/
theorem isMSFOf_K (l : List E) (hsorted : Sorted G l) :
    IsMSFOf G l.toFinset (K G l ∅) := by
  classical
  obtain ⟨T₀, hT₀⟩ := exists_msfof (G := G) l.toFinset
  obtain ⟨T, hT, hKT⟩ := kruskal_invOf l hsorted
    (fun e he => List.mem_toFinset.mpr he)
    l ∅ (Finset.empty_subset _) ⟨T₀, hT₀, Finset.empty_subset T₀⟩
    (fun f hf _ => List.mem_toFinset.mp hf) ⟨[], rfl⟩
  have hTK : T ⊆ K G l ∅ := by
    intro f hf
    by_contra hnk
    have hfl : f ∈ l := List.mem_toFinset.mp (hT.1.2.1 hf)
    rcases mem_or_conn_of_mem (G := G) l (∅ : Finset E) f hfl with hmem | hconn
    · exact hnk hmem
    · refine absurd (Conn.mono ?_ hconn) (IsForest.bridge hT.1.1 hf)
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxf => hnk (hxf ▸ hx), hKT hx⟩
  have hEq : K G l ∅ = T := Finset.Subset.antisymm hKT hTK
  refine ⟨isSpanningForestOf_K l, fun T' hT' => ?_⟩
  rw [hEq]
  exact hT.2 T' hT'

/-- **每个图的全边集都有排序扫描下的 Kruskal MSF**——`StepData.hmsf`（`S = univ`）的形状可满足。 -/
theorem exists_isMSFOf_K :
    ∃ l : List E, Sorted G l ∧ IsMSFOf G (Finset.univ : Finset E) (K G l ∅) := by
  obtain ⟨l, hl, hfull⟩ := sortedScan_spec (G := G)
  have hS : l.toFinset = (Finset.univ : Finset E) := by
    ext e
    rw [List.mem_toFinset]
    exact ⟨fun _ => Finset.mem_univ e, fun _ => hfull e⟩
  exact ⟨l, hl, by rw [← hS]; exact isMSFOf_K l hl⟩

/-- **运行例 `G4`**：4 顶点实例的全边集上存在排序列表，其 Kruskal 输出是 MSF。 -/
theorem demo_G4_isMSFOf_K :
    ∃ l : List (Fin 3), Sorted G4 l ∧ IsMSFOf G4 (Finset.univ : Finset (Fin 3)) (K G4 l ∅) :=
  exists_isMSFOf_K

end DLMST