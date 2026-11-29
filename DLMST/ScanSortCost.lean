import DLMST.SortCost
import DLMST.ScanOfSlot

/-!
# 第三百五十五批：把带计数的排序接到驱动层的扫描上

第三百五十四批给了带计数的插入排序 `isortW`；本批把它装进第 331 批的扫描
`scanOfSlot` 的形状里，让「每轮批次 = 实例边按槽过滤后按权排序」变成一张**带计数的执行**：

* `scanWFin slot E₀ k`：第 `k` 轮的批次，用 `isortW` 排（不是 `Finset.sort`）；
* `scanWFin_mem_iff`／`scanWFin_toFinset`：语义不变——正是 `E₀.filter (slot · = k)`，
  所以 `scanWFin_sub`／`scanWFin_cover`（与 `scanOfSlot` 的接口逐条对齐）；
* `scanWFin_sorted`：输出是 `Greedy.Sorted`，`K`／`kruskal_correct` 可直接消费；
* `scanWCostFin`：该轮的比较计数，**`scanWCostFin_two_mul_le`**：`2·cost_k ≤ n_k(n_k+1)`；
* `scanWTot`：`t²` 轮的总比较数，**`scanWTot_two_mul_le`**：`2·总账单 ≤ m(m+1)`，
  其中 `m = |E₀|`（`sum_round_card`：各轮过滤大小之和恰为 `m`）。

**边界（诚实）**：仍是二次排序账单，不是可执行扫描路线所需的 `O(m log m)`（论文不排序）；
本批只把账单接到**扫描的集合语义**上，
没有把 `DriverLite.sc` 换成 `scanWFin` 后重证 §3.3–§3.6 的全部下游（方向已明确：所有下游只用到
「批次 ⊆ 实例 + 覆盖 + 有序」，本批已逐条给出）。归并排序未做；`ℝ` 权重比较仍是经典判定
（`noncomputable` 的单位代价测试）。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-- 第 `k` 轮的批次（`k : Fin (t²)`），用带计数的插入排序产出。 -/
noncomputable def scanWFin (slot : E → Fin (t ^ 2)) (E₀ : Finset E) (k : Fin (t ^ 2)) :
    List E :=
  (isortW (G := G) ((E₀.filter (fun e => slot e = k)).val.toList)).1

/-- 该轮批次的比较计数。 -/
noncomputable def scanWCostFin (slot : E → Fin (t ^ 2)) (E₀ : Finset E) (k : Fin (t ^ 2)) : ℕ :=
  (isortW (G := G) ((E₀.filter (fun e => slot e = k)).val.toList)).2

/-- 该轮待排序的条数。 -/
noncomputable def scanWN (slot : E → Fin (t ^ 2)) (E₀ : Finset E) (k : Fin (t ^ 2)) : ℕ :=
  (E₀.filter (fun e => slot e = k)).card

/-- `s.val.toList` 的长度就是 `s.card`。 -/
theorem listLen_val (s : Finset E) : s.val.toList.length = s.card := by
  rw [Multiset.length_toList]
  rfl

/-- **语义不变**：可执行排序的批次恰是槽过滤后的边集。 -/
theorem scanWFin_mem_iff {slot : E → Fin (t ^ 2)} {E₀ : Finset E} {k : Fin (t ^ 2)} {e : E} :
    e ∈ scanWFin (G := G) slot E₀ k ↔ e ∈ E₀ ∧ slot e = k := by
  unfold scanWFin
  rw [(isortW_perm (G := G) _).mem_iff]
  simp [Multiset.mem_toList]

/-- **集合层面对齐 `scanOfSlot`**：第 `k` 轮扫到的边集就是槽 `k` 的过滤。 -/
theorem scanWFin_toFinset {slot : E → Fin (t ^ 2)} {E₀ : Finset E} {k : Fin (t ^ 2)} :
    (scanWFin (G := G) slot E₀ k).toFinset = E₀.filter (fun e => slot e = k) := by
  unfold scanWFin
  ext e
  rw [List.mem_toFinset, (isortW_perm (G := G) _).mem_iff, Multiset.mem_toList,
    Finset.mem_val, Finset.mem_filter]

/-- 批次的边都在实例内。 -/
theorem scanWFin_sub {slot : E → Fin (t ^ 2)} {E₀ : Finset E} {k : Fin (t ^ 2)} {e : E}
    (he : e ∈ scanWFin (G := G) slot E₀ k) : e ∈ E₀ :=
  (scanWFin_mem_iff.mp he).1

/-- 覆盖：实例的每条边都在它自己槽的那一轮里。 -/
theorem scanWFin_cover {slot : E → Fin (t ^ 2)} (E₀ : Finset E) {e : E} (he : e ∈ E₀) :
    e ∈ scanWFin (G := G) slot E₀ (slot e) :=
  scanWFin_mem_iff.mpr ⟨he, rfl⟩

/-- 批次的长度就是该轮的条数。 -/
theorem scanWFin_length {slot : E → Fin (t ^ 2)} {E₀ : Finset E} {k : Fin (t ^ 2)} :
    (scanWFin (G := G) slot E₀ k).length = scanWN slot E₀ k := by
  unfold scanWFin scanWN
  rw [(isortW_perm (G := G) _).length_eq, listLen_val]

/-- **输出有序**：`Greedy.Sorted`，即 `kruskal_correct` 要的形状。 -/
theorem scanWFin_sorted (slot : E → Fin (t ^ 2)) (E₀ : Finset E) (k : Fin (t ^ 2)) :
    Sorted G (scanWFin (G := G) slot E₀ k) :=
  sorted_of_isortW _

/-- **每轮的二次账单**：`2·比较数 ≤ n_k(n_k+1)`。 -/
theorem scanWCostFin_two_mul_le (slot : E → Fin (t ^ 2)) (E₀ : Finset E) (k : Fin (t ^ 2)) :
    2 * scanWCostFin (G := G) slot E₀ k ≤ scanWN slot E₀ k * (scanWN slot E₀ k + 1) := by
  have h := isortW_snd_two_mul_le (G := G) ((E₀.filter (fun e => slot e = k)).val.toList)
  have hlen : ((E₀.filter (fun e => slot e = k)).val.toList).length
      = (E₀.filter (fun e => slot e = k)).card := listLen_val _
  unfold scanWCostFin scanWN
  rw [hlen] at h
  exact h

/-- 各轮过滤大小之和恰为实例大小 `m`。 -/
theorem sum_round_card (slot : E → Fin (t ^ 2)) (E₀ : Finset E) :
    (∑ k : Fin (t ^ 2), scanWN slot E₀ k) = E₀.card := by
  unfold scanWN
  rw [← Finset.card_eq_sum_card_fiberwise (f := slot) (s := E₀) (t := (Finset.univ : Finset (Fin (t ^ 2))))
    (fun e _ => Finset.mem_univ _)]

/-- `t²` 轮的总比较数。 -/
noncomputable def scanWTot (slot : E → Fin (t ^ 2)) (E₀ : Finset E) : ℕ :=
  ∑ k : Fin (t ^ 2), scanWCostFin (G := G) slot E₀ k

/-- **总账单**：`2·总比较数 ≤ m(m+1)`，`m = |E₀|`。 -/
theorem scanWTot_two_mul_le (slot : E → Fin (t ^ 2)) (E₀ : Finset E) :
    2 * scanWTot (G := G) slot E₀ ≤ E₀.card * (E₀.card + 1) := by
  have hper : ∀ k : Fin (t ^ 2),
      2 * scanWCostFin (G := G) slot E₀ k ≤ scanWN slot E₀ k * (scanWN slot E₀ k + 1) :=
    fun k => scanWCostFin_two_mul_le slot E₀ k
  have hsum : 2 * scanWTot (G := G) slot E₀
      ≤ ∑ k : Fin (t ^ 2), scanWN slot E₀ k * (scanWN slot E₀ k + 1) := by
    unfold scanWTot
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => hper k)
  have hm : ∑ k : Fin (t ^ 2), scanWN slot E₀ k = E₀.card := sum_round_card slot E₀
  have hbound : ∀ k ∈ (Finset.univ : Finset (Fin (t ^ 2))), scanWN slot E₀ k ≤ E₀.card := by
    intro k _
    unfold scanWN
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hsq : ∑ k : Fin (t ^ 2), scanWN slot E₀ k * scanWN slot E₀ k
      ≤ E₀.card * ∑ k : Fin (t ^ 2), scanWN slot E₀ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk => Nat.mul_le_mul_right _ (hbound k hk))
  have hsplit : (∑ k : Fin (t ^ 2), scanWN slot E₀ k * (scanWN slot E₀ k + 1))
      = (∑ k : Fin (t ^ 2), scanWN slot E₀ k * scanWN slot E₀ k)
        + ∑ k : Fin (t ^ 2), scanWN slot E₀ k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => Nat.mul_succ _ _)
  nlinarith

/-- 运行例：`|E₀| = 3` 时总账单 ≤ 6。 -/
theorem scanWTot_demo (G' : WGraph (Fin 2) (Fin 3)) (slot : Fin 3 → Fin (2 ^ 2)) :
    2 * scanWTot (G := G') (t := 2) slot (Finset.univ : Finset (Fin 3)) ≤ 3 * (3 + 1) := by
  have := scanWTot_two_mul_le (G := G') (t := 2) slot (Finset.univ : Finset (Fin 3))
  simpa using this

end DLMST