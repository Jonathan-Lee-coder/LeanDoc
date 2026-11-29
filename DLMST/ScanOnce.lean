/-
# 第一百九十八批：扫描每条边恰好一次（ScanOnce）

§3 的调用内代价是「把本实例的边各读一遍」。本批机检这个集合论部分（仍是**图口径**，不是 RAM 触碰计数）：

* `list_toFinset_flatMap` —— 扁平化列表的 `toFinset` 是 `biUnion`（`List` 层无现成引理）；
* `scanOfSlot_toFinset_eq` —— 第 `k` 轮的边集 = 「槽号为 `k`」的纤维（`E₀.filter (slot e).val = k`）；
* `scanOfSlot_toFinset_disjoint` —— 不同轮次的边集**不相交**；
* **`scan_reads_total`** —— `t²` 轮的**总读取条数**（含重复计数的长度和）= `|E₀|`；
* **`scannedUpTo_card_scanOfSlot`** —— 扫过边集的**不同边数** = `|E₀|`（合上一条：恰好各一次）；
* `demo_G4_scan_reads` —— `G4` 上任一槽映射扫过 3 条边。

诚实口径：这是「每条边被读一次」的集合论表述，**不是**时间复杂度定理（B2：无 RAM 模型；
`totalWork` 仍是模型内的触碰计数）。§3.6 子接口（B1/B7）、一般 Lemma 3.7 不变。
-/
import DLMST.ScanOfSlot
import DLMST.KruskalSpan

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- 扁平化列表的 `toFinset` 是 `biUnion`。 -/
theorem list_toFinset_flatMap (l : List ℕ) (f : ℕ → List E) :
    (l.flatMap f).toFinset = l.toFinset.biUnion (fun a => (f a).toFinset) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.flatMap_cons, List.toFinset_append, List.toFinset_cons, ih, Finset.biUnion_insert]

/-- **第 `k` 轮的边集是其槽号纤维**（`k < t²` 时）。 -/
theorem scanOfSlot_toFinset_eq {t : ℕ} (slot : E → Fin (t ^ 2)) (P : Finset V)
    (E₀ : Finset E) {k : ℕ} (hk : k < t ^ 2) :
    (scanOfSlot slot P E₀ k).toFinset = E₀.filter (fun e => (slot e).val = k) := by
  unfold scanOfSlot
  rw [dite_eq_left hk, Finset.sort_toFinset]
  refine Finset.filter_congr (fun e _ => ?_)
  exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩

/-- **不同轮次的边集不相交**。 -/
theorem scanOfSlot_toFinset_disjoint {t : ℕ} (slot : E → Fin (t ^ 2)) (P : Finset V)
    (E₀ : Finset E) {i j : ℕ} (hi : i < t ^ 2) (hj : j < t ^ 2) (hij : i ≠ j) :
    Disjoint ((scanOfSlot slot P E₀ i).toFinset) ((scanOfSlot slot P E₀ j).toFinset) := by
  rw [scanOfSlot_toFinset_eq slot P E₀ hi, scanOfSlot_toFinset_eq slot P E₀ hj,
    Finset.disjoint_left]
  intro e hei hej
  rw [Finset.mem_filter] at hei hej
  exact hij (by rw [← hei.2, hej.2])

/-- **总读取条数**（长度和，含可能的重复计数）恰为 `|E₀|`。 -/
theorem scan_reads_total {t : ℕ} (slot : E → Fin (t ^ 2)) (P : Finset V) (E₀ : Finset E) :
    ((List.range (t ^ 2)).flatMap (scanOfSlot slot P E₀)).length = E₀.card := by
  rw [List.length_flatMap,
    ← List.sum_toFinset (fun k => (scanOfSlot slot P E₀ k).length) (List.nodup_range),
    List.toFinset_range]
  have hsum : ∑ k ∈ Finset.range (t ^ 2), (scanOfSlot slot P E₀ k).length
      = ∑ k ∈ Finset.range (t ^ 2), (E₀.filter (fun e => (slot e).val = k)).card :=
    Finset.sum_congr rfl (fun k hk => by
      have hk' := Finset.mem_range.mp hk
      rw [← scanOfSlot_toFinset_eq slot P E₀ hk']
      unfold scanOfSlot
      rw [dite_eq_left hk', Finset.length_sort, Finset.sort_toFinset])
  rw [hsum, ← Finset.card_eq_sum_card_fiberwise (f := fun e => (slot e).val) (s := E₀)
    (t := Finset.range (t ^ 2)) (fun e _ => Finset.mem_range.mpr (slot e).isLt)]

/-- **扫过的不重复边数**恰为 `|E₀|`（合上「总读取 = 扫描轮数 × 每轮集大小」，每条边恰好一次）。 -/
theorem scannedUpTo_card_scanOfSlot {t : ℕ} (slot : E → Fin (t ^ 2)) (P : Finset V)
    (E₀ : Finset E) :
    (scannedUpTo (scanOfSlot slot P E₀) (t ^ 2)).card = E₀.card := by
  rw [scannedUpTo, list_toFinset_flatMap, List.toFinset_range]
  rw [Finset.card_biUnion]
  · have hsum : ∑ u ∈ Finset.range (t ^ 2), (scanOfSlot slot P E₀ u).toFinset.card
        = ∑ u ∈ Finset.range (t ^ 2), (E₀.filter (fun e => (slot e).val = u)).card :=
      Finset.sum_congr rfl
        (fun u hu => by rw [scanOfSlot_toFinset_eq slot P E₀ (Finset.mem_range.mp hu)])
    rw [hsum, ← Finset.card_eq_sum_card_fiberwise (f := fun e => (slot e).val) (s := E₀)
      (t := Finset.range (t ^ 2)) (fun e _ => Finset.mem_range.mpr (slot e).isLt)]
  · intro i hi j hj hij
    exact scanOfSlot_toFinset_disjoint slot P E₀ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      hij

/-- 运行例 `G4`：任一槽映射扫描后恰有 3 条不同边。 -/
theorem demo_G4_scan_reads (slot : Fin 3 → Fin (2 ^ 2)) :
    (scannedUpTo (scanOfSlot slot (Finset.univ : Finset (Fin 4)) Finset.univ) (2 ^ 2)).card = 3 := by
  rw [scannedUpTo_card_scanOfSlot (t := 2) slot (Finset.univ : Finset (Fin 4)) Finset.univ]
  simp

end

end DLMST