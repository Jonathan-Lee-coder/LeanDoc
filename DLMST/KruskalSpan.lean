/-
# 第一百七十六批：Kruskal 前缀是所扫边集的**生成森林**（KruskalSpan）

§4 的算法每轮做 `F ← MSF(G[F ∪ D])`；第 124 批的 `StepData` 里 `hmsf : IsMSFOf G S F₁` 正是这一句。
本批把它拆开、先机检**生成森林**那一半（森林 + 子集 + 跨越性）：

* `K_sub_toFinset` — Kruskal 累加器 `K G l ∅` 只含列表里的边；
* `K_conn_of_mem` — 列表里的每条边，其两端都被 `K G l ∅` 连通；
* `isForest_K_empty` — `K G l ∅` 是森林（第 300 余批之前的 `isForest_K` 直接给出）；
* **`isSpanningForestOf_K`** — `IsSpanningForestOf G l.toFinset (K G l ∅)`；
* `preF_eq_K_flat` — `preF sc k` 就是「前 `k` 轮扫描拼起来的列表」上的 Kruskal 累加器；
* `scannedUpTo` / **`isSpanningForestOf_preF`** — 故 `preF sc k` 是「前 `k` 轮所扫边集」的生成森林；
* `G4` 运行例（Kruskal 与 preF 两条）。

诚实口径：`IsMSFOf` 的**最小性**（第二个合取，`∀ T' … wsum ≤ wsum`）**不在本批**——它需要全局有序
扫描上的交换论证；本批只把「生成森林」三件机检。因此 `StepData.hmsf` 仍未被本批完全推出，但它
的两个「结构」前提（森林、跨越）已是定理，所余只是权重最小性。B1/B2 不变。

**更正（第 482 批）**：本文件（及其下游 `KruskalMsfOf` 至 `KruskalUnsupp`、`ScanBridge`、
`FindConn`／`FindSplit` 一族）曾带的 `[Nonempty E]` 段变量是**残留**——证明从未使用它；已拆除，
定理不再带实例参数（`exists_msfof` 本就无此参数）。
-/
import DLMST.Greedy
import DLMST.RoundScan
import DLMST.StopWitness

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- Kruskal 累加器只含扫描过的边。 -/
theorem K_sub_toFinset (l : List E) : K G l ∅ ⊆ l.toFinset := by
  intro e he
  rcases mem_K_or l ∅ he with h | h
  · simp at h
  · exact List.mem_toFinset.mpr h

/-- 列表里的每条边，其两端都被累加器连通。 -/
theorem K_conn_of_mem {l : List E} {e : E} (he : e ∈ l.toFinset) :
    Conn G (K G l ∅) (G.src e) (G.dst e) := by
  rcases mem_or_conn_of_mem (G := G) l ∅ e (List.mem_toFinset.mp he) with h | h
  · exact Conn.step e h
  · exact h

/-- 从空集出发的累加器是森林。 -/
theorem isForest_K_empty (l : List E) : IsForest G (K G l ∅) :=
  isForest_K l IsForest.empty

/-- **Kruskal 前缀是所扫边集的生成森林**。 -/
theorem isSpanningForestOf_K (l : List E) :
    IsSpanningForestOf G l.toFinset (K G l ∅) :=
  ⟨isForest_K_empty l, K_sub_toFinset l, fun _ he _ => K_conn_of_mem he⟩

/-- `preF sc k` = 前 `k` 轮扫描拼接成的列表上的 Kruskal 累加器。 -/
theorem preF_eq_K_flat (sc : ℕ → List E) (k : ℕ) :
    preF (G := G) sc k = K G ((List.range k).flatMap sc) ∅ := by
  induction k with
  | zero => rw [preF_zero]; rfl
  | succ k ih =>
      rw [preF_succ, ih]
      have hfm : (List.range (k + 1)).flatMap sc = (List.range k).flatMap sc ++ sc k := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      rw [hfm, K_append]

/-- 前 `k` 轮扫描到的边（去重成集合）。 -/
def scannedUpTo (sc : ℕ → List E) (k : ℕ) : Finset E :=
  ((List.range k).flatMap sc).toFinset

/-- **`preF` 是前 `k` 轮所扫边集的生成森林**。 -/
theorem isSpanningForestOf_preF (sc : ℕ → List E) (k : ℕ) :
    IsSpanningForestOf G (scannedUpTo sc k) (preF (G := G) sc k) := by
  rw [preF_eq_K_flat]
  exact isSpanningForestOf_K _

/-- **运行例 `G4`**：三条边的列表上，Kruskal 累加器是 `{0,1,2}` 的生成森林。 -/
theorem demo_G4_K_spanning :
    IsSpanningForestOf G4 (({0, 1, 2} : Finset (Fin 3))) (K G4 [0, 1, 2] ∅) :=
  isSpanningForestOf_K [0, 1, 2]

/-- **运行例 `G4`**：`preF` 在第 1 轮后是前 1 轮所扫边集的生成森林。 -/
theorem demo_G4_preF_spanning :
    IsSpanningForestOf G4 (scannedUpTo (fun _ => [0, 1, 2]) 1)
      (preF (G := G4) (fun _ => [0, 1, 2]) 1) :=
  isSpanningForestOf_preF _ 1

end DLMST