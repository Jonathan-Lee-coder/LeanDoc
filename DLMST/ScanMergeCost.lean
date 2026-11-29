import DLMST.ScanSortCost
import DLMST.MergeSortCost

/-!
# 第三百五十七批：`O(m log m)` 账单接进扫描

第三百五十五批把插入排序接进扫描（二次账单），第三百五十六批给了归并排序的 `n log n` 账单。
本批把后者接进扫描，得到可执行路线的 `O(m log m)` 账单（**论文不排序**）：

* `scanMFin slot E₀ k`：第 `k` 轮批次，用 `msortW` 排；
* `scanMFin_mem_iff`／`scanMFin_toFinset`：语义仍是槽 `k` 的过滤（`scanMFin_sub`／`scanMFin_cover` 对齐接口，
  `scanMFin_sorted` 是 `Greedy.Sorted`）；
* `scanMCostFin_le`：若该轮条数 `n_k ≤ 2^d`，则 `cost_k ≤ d·n_k`；
* **`scanMTot_le`**：若 `m = |E₀| ≤ 2^d`，则总账单 `≤ d·m`——取 `d = ⌈log₂ m⌉` 即 `O(m log m)`。

**边界（诚实）**：单位代价比较模型（`ℝ` 权重的经典判定，`noncomputable`）；`scanOfSlot` 本身
（`DriverLite.sc`）尚未换成 `scanMFin`——下游只用「批次 ⊆ 实例 + 覆盖 + 有序」三条，本批与第 355 批
都已逐条给出；换名重证 §3.3–§3.6 是机械的但未做。`⌈log₂ m⌉` 没有显式化为 `Nat.log2`。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-- 归并排序输出与原表等长。 -/
theorem msortW_length (l : List E) : (msortW (G := G) l).1.length = l.length :=
  (msortW_perm l).length_eq

/-- 第 `k` 轮的批次（`k : Fin (t²)`），用归并排序产出。 -/
noncomputable def scanMFin (slot : E → Fin (t ^ 2)) (E₀ : Finset E) (k : Fin (t ^ 2)) :
    List E :=
  (msortW (G := G) ((E₀.filter (fun e => slot e = k)).val.toList)).1

/-- 该轮批次的比较计数。 -/
noncomputable def scanMCostFin (slot : E → Fin (t ^ 2)) (E₀ : Finset E) (k : Fin (t ^ 2)) : ℕ :=
  (msortW (G := G) ((E₀.filter (fun e => slot e = k)).val.toList)).2

/-- **语义不变**：归并排序的批次恰是槽过滤后的边集。 -/
theorem scanMFin_mem_iff {slot : E → Fin (t ^ 2)} {E₀ : Finset E} {k : Fin (t ^ 2)} {e : E} :
    e ∈ scanMFin (G := G) slot E₀ k ↔ e ∈ E₀ ∧ slot e = k := by
  unfold scanMFin
  rw [(msortW_perm (G := G) _).mem_iff]
  simp [Multiset.mem_toList]

/-- 集合层面与 `scanOfSlot` 对齐。 -/
theorem scanMFin_toFinset {slot : E → Fin (t ^ 2)} {E₀ : Finset E} {k : Fin (t ^ 2)} :
    (scanMFin (G := G) slot E₀ k).toFinset = E₀.filter (fun e => slot e = k) := by
  unfold scanMFin
  ext e
  rw [List.mem_toFinset, (msortW_perm (G := G) _).mem_iff, Multiset.mem_toList,
    Finset.mem_val, Finset.mem_filter]

/-- 批次的边都在实例内。 -/
theorem scanMFin_sub {slot : E → Fin (t ^ 2)} {E₀ : Finset E} {k : Fin (t ^ 2)} {e : E}
    (he : e ∈ scanMFin (G := G) slot E₀ k) : e ∈ E₀ :=
  (scanMFin_mem_iff.mp he).1

/-- 覆盖：实例的每条边都在它自己槽的那一轮里。 -/
theorem scanMFin_cover {slot : E → Fin (t ^ 2)} (E₀ : Finset E) {e : E} (he : e ∈ E₀) :
    e ∈ scanMFin (G := G) slot E₀ (slot e) :=
  scanMFin_mem_iff.mpr ⟨he, rfl⟩

/-- **输出有序**：`Greedy.Sorted`。 -/
theorem scanMFin_sorted (slot : E → Fin (t ^ 2)) (E₀ : Finset E) (k : Fin (t ^ 2)) :
    Sorted G (scanMFin (G := G) slot E₀ k) :=
  sorted_of_sortedL _ (msortW_sorted _)

/-- **每轮 `O(n log n)` 账单**：`n_k ≤ 2^d ⟹ cost_k ≤ d·n_k`。 -/
theorem scanMCostFin_le (slot : E → Fin (t ^ 2)) (E₀ : Finset E) (k : Fin (t ^ 2)) (d : ℕ)
    (hd : (E₀.filter (fun e => slot e = k)).card ≤ 2 ^ d) :
    scanMCostFin (G := G) slot E₀ k ≤ d * (E₀.filter (fun e => slot e = k)).card := by
  have h := msortW_snd_le_pow (G := G) d ((E₀.filter (fun e => slot e = k)).val.toList) (by
    rw [show ((E₀.filter (fun e => slot e = k)).val.toList).length
        = (E₀.filter (fun e => slot e = k)).card from listLen_val _]
    exact hd)
  unfold scanMCostFin
  rw [show ((E₀.filter (fun e => slot e = k)).val.toList).length
      = (E₀.filter (fun e => slot e = k)).card from listLen_val _] at h
  exact h

/-- `t²` 轮的总比较数。 -/
noncomputable def scanMTot (slot : E → Fin (t ^ 2)) (E₀ : Finset E) : ℕ :=
  ∑ k : Fin (t ^ 2), scanMCostFin (G := G) slot E₀ k

/-- **总账单**：若 `m = |E₀| ≤ 2^d`，则 `t²` 轮排序的比较总数 `≤ d·m`。 -/
theorem scanMTot_le (slot : E → Fin (t ^ 2)) (E₀ : Finset E) (d : ℕ) (hd : E₀.card ≤ 2 ^ d) :
    scanMTot (G := G) slot E₀ ≤ d * E₀.card := by
  have hper : ∀ k : Fin (t ^ 2),
      scanMCostFin (G := G) slot E₀ k ≤ d * (E₀.filter (fun e => slot e = k)).card := by
    intro k
    refine scanMCostFin_le slot E₀ k d ?_
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hd
  calc scanMTot (G := G) slot E₀
      = ∑ k : Fin (t ^ 2), scanMCostFin (G := G) slot E₀ k := rfl
    _ ≤ ∑ k : Fin (t ^ 2), d * (E₀.filter (fun e => slot e = k)).card :=
        Finset.sum_le_sum (fun k _ => hper k)
    _ = d * ∑ k : Fin (t ^ 2), (E₀.filter (fun e => slot e = k)).card :=
        (Finset.mul_sum (Finset.univ : Finset (Fin (t ^ 2)))
          (fun k => (E₀.filter (fun e => slot e = k)).card) d).symm
    _ = d * E₀.card := by rw [← sum_round_card slot E₀]; rfl

/-- 运行例：`|E₀| = 3 ≤ 2^2` 时总账单 `≤ 2·3`。 -/
theorem scanMTot_demo (G' : WGraph (Fin 2) (Fin 3)) (slot : Fin 3 → Fin (2 ^ 2)) :
    scanMTot (G := G') (t := 2) slot (Finset.univ : Finset (Fin 3)) ≤ 2 * 3 := by
  have := scanMTot_le (G := G') (t := 2) slot (Finset.univ : Finset (Fin 3)) 2 (by simp)
  simpa using this

end DLMST