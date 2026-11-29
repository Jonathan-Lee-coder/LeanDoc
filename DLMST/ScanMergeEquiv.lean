import DLMST.SortedEquiv
import DLMST.ScanBridge

/-!
# 第三百六十批：驱动层换用可执行归并排序（`scanMFin ≈ scanOfSlot`）

第 357–359 批给了可执行、带 `O(m log m)` 账单的按槽扫描 `scanMFin`（归并排序），
但其轮次列表与驱动层 `scanOfSlot`（环境序 + `Finset.sort`）**逐轮相等**此前未证。
本批补上：

* `filter_slot_fin_eq` — `Fin` 版槽纤维与 `ℕ` 版槽纤维是同一集合；
* `scanOfSlot_perm_fiber` — `scanOfSlot` 每轮是其槽纤维的排列（`Multiset.sort_eq`）；
* `scanMFin_perm_fiber`／`scanMFin_sortedL` — `scanMFin` 每轮同纤维、按权有序；
* **`scanMFin_eq_scanOfSlot`** — `hord`（环境序保权）+ 权重互异（`hinj`）⟹
  `scanMFin slot E₀ k = scanOfSlot slot P E₀ k.val`（第 359 批的唯一性 `eq_of_sortedL_perm`）；
* `scanMFinN`（把 `Fin` 轮号铺到 `ℕ`，越界为 `[]`）+ 逐轮相等 + `scannedUpTo`／`preF` 全等；
* **`scanMFinN_process`** — 于是第 193 批 `scanOfSlot_process` 的三项结论整份搬到 `scanMFinN`：
  `E₀ = univ` 时终点是全图 MSF、`U = ∅`、每轮是 `F ← MSF(G[F ∪ D])`。

**边界（诚实）**：代价是**比较计数**（`scanMCostFin`，单位代价模型），不是 RAM 计时；
权重互异（`hinj`）是假设；槽映射的「随权重单调」（`hmono`）仍是驱动前提（第 60 批口径）。
B2 的 RAM 模型、§3.6 子调用（B1/B7）不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- `Fin` 版槽纤维与 `ℕ` 版槽纤维是同一集合。 -/
theorem filter_slot_fin_eq {t : ℕ} (slot : E → Fin (t ^ 2)) (E₀ : Finset E) (k : Fin (t ^ 2)) :
    E₀.filter (fun e => slot e = k) = E₀.filter (fun e => (slot e).val = k.val) :=
  Finset.filter_congr (fun _ _ => ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩)

/-- `scanOfSlot` 的每一轮是其槽纤维的排列。 -/
theorem scanOfSlot_perm_fiber {t : ℕ} (slot : E → Fin (t ^ 2)) (P : Finset V) (E₀ : Finset E)
    {k : ℕ} (hk : k < t ^ 2) :
    (scanOfSlot slot P E₀ k).Perm
      (E₀.filter (fun e => (slot e).val = k)).val.toList := by
  unfold scanOfSlot
  rw [dite_eq_left hk]
  refine Multiset.coe_eq_coe.mp ?_
  rw [Finset.sort_eq, Multiset.coe_toList]
  exact congrArg Finset.val (filter_slot_fin_eq slot E₀ ⟨k, hk⟩)

/-- `scanMFin` 的每一轮是其槽纤维的排列。 -/
theorem scanMFin_perm_fiber {t : ℕ} (slot : E → Fin (t ^ 2)) (E₀ : Finset E) (k : Fin (t ^ 2)) :
    (scanMFin (G := G) slot E₀ k).Perm (E₀.filter (fun e => slot e = k)).val.toList :=
  msortW_perm (G := G) _

/-- `scanMFin` 的每一轮按权有序。 -/
theorem scanMFin_sortedL {t : ℕ} (slot : E → Fin (t ^ 2)) (E₀ : Finset E) (k : Fin (t ^ 2)) :
    SortedL (G := G) (scanMFin (G := G) slot E₀ k) :=
  msortW_sorted (G := G) _

/-- **逐轮相等**：环境序保权 + 权重互异时，归并排序扫描与环境序扫描是同一列表。 -/
theorem scanMFin_eq_scanOfSlot {t : ℕ} (slot : E → Fin (t ^ 2)) (P : Finset V) (E₀ : Finset E)
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f)
    (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) (k : Fin (t ^ 2)) :
    scanMFin (G := G) slot E₀ k = scanOfSlot slot P E₀ k.val := by
  have hperm : (scanMFin (G := G) slot E₀ k).Perm (scanOfSlot slot P E₀ k.val) := by
    refine List.Perm.trans (scanMFin_perm_fiber slot E₀ k) ?_
    rw [filter_slot_fin_eq slot E₀ k]
    exact (scanOfSlot_perm_fiber slot P E₀ k.isLt).symm
  exact eq_of_sortedL_perm (scanMFin_sortedL slot E₀ k)
    (sortedL_of_sorted (scanOfSlot_sorted slot P E₀ hord k.val)) hperm hinj

/-- 把 `Fin` 轮号铺到 `ℕ`（越界为 `[]`），供 `scannedUpTo`／`preF` 消费。 -/
noncomputable def scanMFinN {t : ℕ} (slot : E → Fin (t ^ 2)) (E₀ : Finset E) (k : ℕ) : List E :=
  if h : k < t ^ 2 then scanMFin (G := G) slot E₀ ⟨k, h⟩ else []

/-- 铺开后与 `scanOfSlot` 逐轮相等（含越界轮）。 -/
theorem scanMFinN_eq_scanOfSlot {t : ℕ} (slot : E → Fin (t ^ 2)) (P : Finset V) (E₀ : Finset E)
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f)
    (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) (k : ℕ) :
    scanMFinN (G := G) slot E₀ k = scanOfSlot slot P E₀ k := by
  unfold scanMFinN
  by_cases hk : k < t ^ 2
  · rw [dite_eq_left hk]
    exact scanMFin_eq_scanOfSlot slot P E₀ hord hinj ⟨k, hk⟩
  · rw [dite_eq_right hk]
    unfold scanOfSlot
    rw [dite_eq_right hk]

/-- 逐轮相等的函数给相同的扫过集。 -/
theorem scannedUpTo_congr {N : ℕ} {f g : ℕ → List E} (h : ∀ k < N, f k = g k) :
    scannedUpTo f N = scannedUpTo g N := by
  unfold scannedUpTo
  rw [List.flatMap_congr fun k hk => h k (List.mem_range.mp hk)]

/-- 逐轮相等的函数给相同的前缀森林。 -/
theorem preF_congr {N : ℕ} {f g : ℕ → List E} (h : ∀ k < N, f k = g k) :
    preF (G := G) f N = preF (G := G) g N := by
  induction N with
  | zero => rfl
  | succ m ih =>
    rw [preF_succ, preF_succ, h m (Nat.lt_succ_self m),
      ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]

/-- `scanMFinN` 与 `scanOfSlot` 扫过相同边集。 -/
theorem scannedUpTo_scanMFinN {t : ℕ} (slot : E → Fin (t ^ 2)) (P : Finset V) (E₀ : Finset E)
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f)
    (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) (N : ℕ) :
    scannedUpTo (scanMFinN (G := G) slot E₀) N = scannedUpTo (scanOfSlot slot P E₀) N :=
  scannedUpTo_congr fun k _ => scanMFinN_eq_scanOfSlot slot P E₀ hord hinj k

/-- `scanMFinN` 与 `scanOfSlot` 给相同的前缀森林。 -/
theorem preF_scanMFinN {t : ℕ} (slot : E → Fin (t ^ 2)) (P : Finset V) (E₀ : Finset E)
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f)
    (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) (N : ℕ) :
    preF (G := G) (scanMFinN (G := G) slot E₀) N = preF (G := G) (scanOfSlot slot P E₀) N :=
  preF_congr fun k _ => scanMFinN_eq_scanOfSlot slot P E₀ hord hinj k

/-- **可执行扫描上的过程结论**：第 193 批的三项整体搬到 `scanMFinN`。 -/
theorem scanMFinN_process {t : ℕ} (slot : E → Fin (t ^ 2))
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f)
    (hinj : ∀ a b : E, G.weight a = G.weight b → a = b)
    (hmono : ∀ e f : E, G.weight e < G.weight f → slot e ≤ slot f) (P : Finset V) :
    IsMSFOf G (Finset.univ : Finset E)
        (preF (G := G) (scanMFinN (G := G) slot (Finset.univ : Finset E)) (t ^ 2)) ∧
      unsupp G (preF (G := G) (scanMFinN (G := G) slot (Finset.univ : Finset E)) (t ^ 2)) = ∅ ∧
      (∀ k, k < t ^ 2 → IsMSFOf G
        (preF (G := G) (scanMFinN (G := G) slot (Finset.univ : Finset E)) k ∪
          (scanMFinN (G := G) slot (Finset.univ : Finset E) k).toFinset)
        (preF (G := G) (scanMFinN (G := G) slot (Finset.univ : Finset E)) (k + 1))) := by
  have h := scanOfSlot_process (G := G) slot hord hmono P
  have htot := preF_scanMFinN (G := G) slot P (Finset.univ : Finset E) hord hinj (t ^ 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [htot]; exact h.1
  · rw [htot]; exact h.2.1
  · intro k hk
    have hk1 := preF_scanMFinN (G := G) slot P (Finset.univ : Finset E) hord hinj (k + 1)
    have hk0 := preF_scanMFinN (G := G) slot P (Finset.univ : Finset E) hord hinj k
    have hr := scanMFinN_eq_scanOfSlot slot P (Finset.univ : Finset E) hord hinj k
    rw [hk1, hk0, hr]
    exact h.2.2 k hk

end

end DLMST