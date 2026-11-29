/-
# 第一百八十一批：Kruskal 输出权重与排序取舍无关（KruskalUnique）

第 177 批证明排序扫描的 Kruskal 输出是所扫边集的 MSF。MSF 的最优性只在权重上陈述，因此**同一
边集的任何两张排序列表给出同权的输出**——算法不依赖并列元素的具体次序。本批机检这条：

* `IsMSFOf.wsum_le` — MSF 不重于任何生成森林（`IsMSFOf` 最小性的直接形态）；
* `IsMSFOf.wsum_antisymm` — 同一 `S` 的两个 MSF 同权（`le_antisymm` 两侧；
  `MsfUnique.lean` 自第 161 批已有同名结论 `IsMSFOf.wsum_eq`，本批不重声明，改用此名）；
* **`K_wsum_eq_of_sorted`** — `l₁`／`l₂` 都排序且 `l₁.toFinset = l₂.toFinset` 时，
  `wsum (K l₁ ∅) = wsum (K l₂ ∅)`（两侧都是 `IsMSFOf` 同一集合，经 `wsum_eq`）；
* `sorted_G4_102` — `G4` 上 `[1,0,2]` 与 `[0,1,2]` 同为排序（权重 `1,1,2`）；
* `demo_G4_listing_indep` — `G4` 两种并列次序输出同权。

诚实口径：这只陈述 Kruskal 输出的**权重**不依赖排序细节；输出集合本身可能不同（并列时不同
`K` 结果都是 MSF，集合不必相等）。仍未写的是驱动过程的联合产出与一般 Lemma 3.7。B1/B2 不变。
-/
import DLMST.KruskalBanded

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- MSF 不重于 `S` 的任何生成森林（最小性的直接形态）。 -/
theorem IsMSFOf.wsum_le {S T T' : Finset E} (hT : IsMSFOf G S T)
    (hT' : IsSpanningForestOf G S T') : wsum G T ≤ wsum G T' :=
  hT.2 T' hT'

/-- 同一 `S` 的两个 MSF 同权。 -/
theorem IsMSFOf.wsum_antisymm {S T T' : Finset E} (hT : IsMSFOf G S T) (hT' : IsMSFOf G S T') :
    wsum G T = wsum G T' :=
  le_antisymm (hT.wsum_le hT'.1) (hT'.wsum_le hT.1)

/-- **排序输出的权重与排序取舍无关**：同一边集的两张排序列表，Kruskal 输出同权。 -/
theorem K_wsum_eq_of_sorted (l₁ l₂ : List E) (h₁ : Sorted G l₁) (h₂ : Sorted G l₂)
    (hset : l₁.toFinset = l₂.toFinset) :
    wsum G (K G l₁ ∅) = wsum G (K G l₂ ∅) := by
  have hm1 : IsMSFOf G l₁.toFinset (K G l₁ ∅) := isMSFOf_K l₁ h₁
  have hm2 : IsMSFOf G l₁.toFinset (K G l₂ ∅) := hset.symm ▸ isMSFOf_K l₂ h₂
  exact IsMSFOf.wsum_antisymm hm1 hm2

/-- **运行例 `G4`**：`[1,0,2]` 也是排序（权重 `1,1,2`）。 -/
theorem sorted_G4_102 : Sorted G4 [1, 0, 2] := by
  refine Sorted.cons 1 [0, 2] ?_ ?_
  · refine Sorted.cons 0 [2] ?_ ?_
    · refine Sorted.cons 2 [] Sorted.nil ?_
      intro b hb
      exact absurd hb (by simp)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · simp [G4_w0, G4_w2]
      · exact absurd hb' (by simp)
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · simp [G4_w1, G4_w0]
    · rcases List.mem_cons.mp hb' with rfl | hb''
      · simp [G4_w1, G4_w2]
      · exact absurd hb'' (by simp)

/-- **运行例 `G4`**：`[0,1,2]` 与 `[1,0,2]` 两种并列次序的输出同权。 -/
theorem demo_G4_listing_indep :
    wsum G4 (K G4 [0, 1, 2] ∅) = wsum G4 (K G4 [1, 0, 2] ∅) := by
  have hset : ([0, 1, 2] : List (Fin 3)).toFinset = ([1, 0, 2] : List (Fin 3)).toFinset := by
    decide
  exact K_wsum_eq_of_sorted [0, 1, 2] [1, 0, 2] sorted_G4_012 sorted_G4_102 hset

end DLMST