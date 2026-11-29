/-
# 第一百八十九批：`MSF(G[F ∪ D])` 的最优性（KruskalUnion）

第 184 批只写出 `F ← MSF(G[F ∪ D])` 的**支撑集**半。本批补上**最优性**半：

* `conn_of_conn_of_mem` — 逐边在 `M` 中连通，则 `P` 中任何连通都搬进 `M`（对 `Conn` 归纳）；
* **`IsMSFOf.of_union`** — 若 `F = MSF(S)`、`M = MSF(S ∪ D)`、`M ⊆ F ∪ D` 且 `M` 跨连 `F ∪ D`，
  则 `M = MSF(F ∪ D)`：任一 `F ∪ D` 的生成森林 `T'` 也是 `S ∪ D` 的生成森林
  （`F ⊆ S`，且 `S` 的边都被 `F` 支持，支撑路径的每条 `F` 边两端都被 `T'` 连通），
  故 `wsum M ≤ wsum T'`；
* `scannedUpTo_succ` — `scannedUpTo sc (k+1) = scannedUpTo sc k ∪ (sc k).toFinset`；
* **`roundUpdate_paper`** — 分带扫描下 `preF sc (k+1)` 就是 `G[preF sc k ∪ (sc k).toFinset]` 的 MSF：
  论文 Algorithm 1 的更新 `F ← MSF(G[F ∪ D])` 在 `D =` 本轮批次时逐字成立；
* `G4` 运行例。

诚实口径：这里 `D` 是本轮**批次**；论文的 `D` 是子调用归约的代表边集，其如何落进批次仍是驱动义务
（B1/B7）。B2 不变。
-/
import DLMST.KruskalBelow

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **连通性搬运**：若 `P` 的每条边两端都在 `M` 中连通，则 `P` 上的连通都在 `M` 中。 -/
theorem conn_of_conn_of_mem {P M : Finset E}
    (h : ∀ f ∈ P, Conn G M (G.src f) (G.dst f)) {u v : V} (hc : Conn G P u v) :
    Conn G M u v := by
  induction hc with
  | refl => exact Conn.refl _
  | step e he => exact h e he
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **`MSF(F ∪ D)` 的判别准则**：`MSF(S ∪ D)` 若落回 `F ∪ D` 并跨连它，它就是 `MSF(F ∪ D)`。 -/
theorem IsMSFOf.of_union {S F D M : Finset E} (hF : IsMSFOf G S F)
    (hM : IsMSFOf G (S ∪ D) M) (hMsub : M ⊆ F ∪ D)
    (hMspan : ∀ e ∈ F ∪ D, G.src e ≠ G.dst e → Conn G M (G.src e) (G.dst e)) :
    IsMSFOf G (F ∪ D) M := by
  refine ⟨⟨hM.1.1, hMsub, hMspan⟩, fun T' hT' => hM.2 T' ?_⟩
  refine ⟨hT'.1, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp (hT'.2.1 he) with h1 | h2
    · exact Finset.mem_union_left _ (hF.1.2.1 h1)
    · exact Finset.mem_union_right _ h2
  · intro e he hne
    rcases Finset.mem_union.mp he with heS | heD
    · by_cases heF : e ∈ F
      · exact hT'.2.2 e (Finset.mem_union_left _ heF) hne
      · have hsupF : supported G F e :=
          (IsMSFOf.supported_iff hF).mp (supported_of_mem heS)
        refine conn_of_conn_of_mem (P := belowLe G F (G.weight e)) ?_ hsupF
        intro f hf
        rw [belowLe_mem] at hf
        by_cases hloop : G.src f = G.dst f
        · rw [hloop]; exact Conn.refl _
        · exact hT'.2.2 f (Finset.mem_union_left _ hf.1) hloop
    · exact hT'.2.2 e (Finset.mem_union_right _ heD) hne

/-- **已扫集的一步分解**：第 `k+1` 轮的已扫集 = 前 `k` 轮已扫集 ∪ 本轮批次。 -/
theorem scannedUpTo_succ (sc : ℕ → List E) (k : ℕ) :
    scannedUpTo sc (k + 1) = scannedUpTo sc k ∪ (sc k).toFinset := by
  change ((List.range (k + 1)).flatMap sc).toFinset
    = ((List.range k).flatMap sc).toFinset ∪ (sc k).toFinset
  have hfm : (List.range (k + 1)).flatMap sc = (List.range k).flatMap sc ++ sc k := by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
  rw [hfm, List.toFinset_append]

/-- **Algorithm 1 的轮更新，逐字形态**：`preF sc (k+1)` 就是 `G[preF sc k ∪ 本轮批次]` 的 MSF。 -/
theorem roundUpdate_paper (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    (k : ℕ) :
    IsMSFOf G (preF (G := G) sc k ∪ (sc k).toFinset) (preF (G := G) sc (k + 1)) := by
  refine IsMSFOf.of_union (S := scannedUpTo sc k) (D := (sc k).toFinset)
    (F := preF (G := G) sc k) (M := preF (G := G) sc (k + 1)) ?_ ?_ ?_ ?_
  · exact isMSFOf_preF_sorted sc hround hband k
  · rw [← scannedUpTo_succ]
    exact roundUpdate_MSFOf sc hround hband k
  · exact roundUpdate_subset sc k
  · exact (roundUpdate_spanning sc k).2.2

/-- **运行例 `G4`**：第 0 轮更新把 `∅ ∪ {0,1,2}` 的 MSF 交给 `preF sc 1`。 -/
theorem demo_G4_round_paper :
    IsMSFOf G4 ((∅ : Finset (Fin 3)) ∪ ([0, 1, 2] : List (Fin 3)).toFinset)
      (preF (G := G4) (fun k => if k = 0 then [0, 1, 2] else []) 1) := by
  have hband : ∀ i j, i < j → ∀ a ∈ scG4T i, ∀ b ∈ scG4T j, G4.weight a ≤ G4.weight b :=
    hband_of_threshold (G := G4) (fun i => 2 * (i : ℝ)) scG4T
      scG4T_θ_mono scG4T_lo scG4T_hi
  have h := roundUpdate_paper (G := G4) scG4T scG4T_round hband 0
  have h0 : preF (G := G4) scG4T 0 = ∅ := preF_zero (G := G4) scG4T
  rwa [h0] at h

end DLMST