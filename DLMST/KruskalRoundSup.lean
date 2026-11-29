/-
# 第一百八十四批：轮更新只动 `F ∪ D` 的边（KruskalRoundSup）

论文 Algorithm 1 的更新是 `F ← MSF(G[F ∪ D])`：新森林必须落在旧森林与本轮批次之并里。
第 180 批把更新实现为「从 `F` 起续扫 `D`」，但没写出这条**支撑集**事实。本批补上：

* **`K_sub_union`** — 从 `F` 起扫 `es`，结果总在 `F ∪ es` 里（Kruskal 只挑列表里的边）；
* `preF_subset_scanned` — `preF sc k ⊆ scannedUpTo sc k`；
* `scannedUpTo_mono` — 已扫集随轮数单调；
* **`roundUpdate_subset`** — `preF sc (k+1) ⊆ preF sc k ∪ (sc k).toFinset`（`D = sc k`）；
* **`roundUpdate_spanning`** — 更新结果还是 `G[F ∪ D]` 的**生成**森林（森林 + 包含 + 跨连）；最小性半留作前提（见诚实口径）。

诚实口径：`G[F ∪ D]` 的**最小性**（而不只是生成性）还需要「`F` 与所扫集在每个阈值上轻边分量一致」
（Fact 2.5 的逆用），本批未写，约 60–100 行；B1/B2 不变。
-/
import DLMST.KruskalUnsupp

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- Kruskal 的一步只可能把当前边加进来，不会引入别的边。 -/
theorem step_subset_insert (F : Finset E) (a : E) : step G F a ⊆ insert a F := by
  unfold step
  split <;> simp

/-- **扫描不越界**：从 `F` 起扫 `es`，结果总在 `F ∪ es` 里。 -/
theorem K_sub_union (es : List E) (F : Finset E) : K G es F ⊆ F ∪ es.toFinset := by
  induction es generalizing F with
  | nil =>
    intro x hx
    exact Finset.mem_union_left _ hx
  | cons a as ih =>
    rw [K_cons]
    intro x hx
    have h1 : x ∈ step G F a ∪ as.toFinset := ih (step G F a) hx
    rcases Finset.mem_union.mp h1 with h2 | h2
    · rcases Finset.mem_insert.mp (step_subset_insert F a h2) with rfl | h4
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_left _ h4
    · exact Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_cons_of_mem a
          (List.mem_toFinset.mp (show x ∈ as.toFinset from h2))))

/-- **`preF` 只含扫过的边。** -/
theorem preF_subset_scanned (sc : ℕ → List E) (k : ℕ) :
    preF (G := G) sc k ⊆ scannedUpTo sc k := by
  intro e he
  have h1 : e ∈ K G ((List.range k).flatMap sc) ∅ := by
    rw [← preF_eq_K_flat]; exact he
  exact K_sub_toFinset _ h1

/-- **已扫集随轮数单调。** -/
theorem scannedUpTo_mono (sc : ℕ → List E) {j k : ℕ} (hjk : j ≤ k) :
    scannedUpTo sc j ⊆ scannedUpTo sc k := by
  change ((List.range j).flatMap sc).toFinset ⊆ ((List.range k).flatMap sc).toFinset
  intro e he
  obtain ⟨i, hi, hei⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp he)
  exact List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by have := List.mem_range.mp hi; omega), hei⟩)

/-- **轮更新只动 `F ∪ D`**：第 `k+1` 轮的森林落在第 `k` 轮森林与本轮批次之并里。 -/
theorem roundUpdate_subset (sc : ℕ → List E) (k : ℕ) :
    preF (G := G) sc (k + 1) ⊆ preF (G := G) sc k ∪ (sc k).toFinset := by
  rw [roundUpdate_eq]
  exact K_sub_union (sc k) (preF (G := G) sc k)

/-- **本轮批次已落进第 `k+1` 轮的已扫集。** -/
theorem batch_subset_scanned_succ (sc : ℕ → List E) (k : ℕ) :
    (sc k).toFinset ⊆ scannedUpTo sc (k + 1) := by
  intro e he
  exact List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega),
      List.mem_toFinset.mp (show e ∈ (sc k).toFinset from he)⟩)

/-- **轮更新结果还是 `G[F ∪ D]` 的生成森林**：森林、只含 `F ∪ D` 的边、把 `F ∪ D` 的每条
非环边跨连。最小性半未写（见文件头）。 -/
theorem roundUpdate_spanning (sc : ℕ → List E) (k : ℕ) :
    IsSpanningForestOf G (preF (G := G) sc k ∪ (sc k).toFinset)
      (preF (G := G) sc (k + 1)) := by
  have hsp := isSpanningForestOf_preF (G := G) sc (k + 1)
  refine ⟨isForest_preF (G := G) sc (k + 1), roundUpdate_subset sc k, ?_⟩
  intro e he hne
  rcases Finset.mem_union.mp he with hF | hD
  · exact hsp.2.2 e (scannedUpTo_mono sc (Nat.le_succ k) (preF_subset_scanned sc k hF)) hne
  · exact hsp.2.2 e (batch_subset_scanned_succ sc k hD) hne

/-- **运行例 `G4`**：第 0 轮更新只动 `∅ ∪ {0,1,2}`，且其结果是全图的生成森林。 -/
theorem demo_G4_round_spanning :
    IsSpanningForestOf G4 ((∅ : Finset (Fin 3)) ∪ ([0, 1, 2] : List (Fin 3)).toFinset)
      (preF (G := G4) (fun k => if k = 0 then [0, 1, 2] else []) 1) :=
  roundUpdate_spanning (G := G4) (fun k => if k = 0 then [0, 1, 2] else []) 0

end DLMST