import DLMST.ScanMergeEquiv

/-!
# 第三百六十四批：可执行排序的语义刻画（`msortW` = 权序规范排序）

第 356–361 批的归并排序只被证明「有序 + 排列」。本批补上**语义刻画**：权重互异时，
它算出的就是**唯一的权序**——`Finset.sort` 在权序下的输出：

* `wsort G hinj s`：`s` 按权序（`weight a ≤ weight b`）排序；权序的
  `IsTrans`／`Std.Antisymm`／`Std.Total` 局部实例中，反对称性由 `hinj` 提供；
* `wsort_pairwise`（输出逐对按权有序）、`wsort_perm`（输出是 `s` 的排列）；
* **`msortW_eq_wsort`**：`Nodup` 表上 `msortW l = wsort (l.toFinset)`；
* **`scanMFin_eq_wsort`**：`scanMFin slot E₀ k = wsort (E₀.filter (slot = k))`；
* **`scanOfSlot_eq_wsort`**：环境序 + `hord` + `hinj` 下，`scanOfSlot` 的每轮
  **也是**权序规范排序——环境序与权序在驱动轮次上给出同一列表。

**边界（诚实）**：权重互异（`hinj`）是前提（有并列时「唯一」不成立，第 359 批已注明；
此时 `scanMFin` 与 `scanOfSlot` 仍只是排列，第 360 批）。B2 无 RAM 模型；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

set_option warn.classDefReducibility false

set_option linter.defProp false

set_option linter.style.haveILetI false

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- 权序的传递性实例。 -/
theorem wTrans : IsTrans E (fun a b : E => G.weight a ≤ G.weight b) :=
  ⟨fun _ _ _ => le_trans⟩

/-- 权序的反对称性实例（权重互异）。 -/
theorem wAnti (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) :
    Std.Antisymm (fun a b : E => G.weight a ≤ G.weight b) :=
  ⟨fun a b h1 h2 => hinj a b (le_antisymm h1 h2)⟩

/-- 权序的全序实例。 -/
theorem wTotal : Std.Total (fun a b : E => G.weight a ≤ G.weight b) :=
  ⟨fun _ _ => le_total _ _⟩

/-- 按权序排序（反对称性来自权重互异）。 -/
noncomputable def wsort (hinj : ∀ a b : E, G.weight a = G.weight b → a = b)
    (s : Finset E) : List E :=
  letI := wTrans (G := G)
  letI := wAnti (G := G) hinj
  letI := wTotal (G := G)
  s.sort (fun a b : E => G.weight a ≤ G.weight b)

/-- 输出逐对按权有序。 -/
theorem wsort_pairwise (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) (s : Finset E) :
    (wsort (G := G) hinj s).Pairwise (fun a b : E => G.weight a ≤ G.weight b) := by
  let := wTrans (G := G)
  let := wAnti (G := G) hinj
  let := wTotal (G := G)
  unfold wsort
  exact Finset.pairwise_sort _ _

/-- 输出是 `s` 的排列。 -/
theorem wsort_perm (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) (s : Finset E) :
    (wsort (G := G) hinj s).Perm s.val.toList := by
  let := wTrans (G := G)
  let := wAnti (G := G) hinj
  let := wTotal (G := G)
  unfold wsort
  exact Multiset.coe_eq_coe.mp (by rw [Finset.sort_eq, Multiset.coe_toList])

/-- **归并排序算出唯一的权序**（`Nodup` 表上）。 -/
theorem msortW_eq_wsort (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) {l : List E}
    (hnd : l.Nodup) : (msortW (G := G) l).1 = wsort (G := G) hinj l.toFinset := by
  refine eq_of_sortedL_perm (msortW_sorted l) (wsort_pairwise hinj l.toFinset) ?_ hinj
  refine List.Perm.trans (msortW_perm l) ?_
  have hval : (↑l : Multiset E) = l.toFinset.val := congrArg Finset.val (List.toFinset_eq hnd)
  have hpermL : l.Perm l.toFinset.val.toList :=
    Multiset.coe_eq_coe.mp (by rw [Multiset.coe_toList]; exact hval)
  exact List.Perm.trans hpermL (wsort_perm hinj l.toFinset).symm

/-- **`scanMFin` 的每轮就是权序规范排序**。 -/
theorem scanMFin_eq_wsort {t : ℕ} (slot : E → Fin (t ^ 2)) (E₀ : Finset E)
    (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) (k : Fin (t ^ 2)) :
    scanMFin (G := G) slot E₀ k
      = wsort (G := G) hinj (E₀.filter (fun e => slot e = k)) := by
  have hnd : ((E₀.filter (fun e => slot e = k)).val.toList).Nodup := Finset.nodup_toList _
  have h := msortW_eq_wsort (G := G) hinj hnd
  show (msortW (G := G) ((E₀.filter (fun e => slot e = k)).val.toList)).1
      = wsort (G := G) hinj (E₀.filter (fun e => slot e = k))
  exact h.trans (congrArg (wsort (G := G) hinj) (Finset.toList_toFinset _))

/-- **`scanOfSlot` 的每轮也是权序规范排序**（环境序 + `hord` + 权重互异）。 -/
theorem scanOfSlot_eq_wsort {t : ℕ} (slot : E → Fin (t ^ 2)) (P : Finset V) (E₀ : Finset E)
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f)
    (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) {k : ℕ} (hk : k < t ^ 2) :
    scanOfSlot slot P E₀ k
      = wsort (G := G) hinj
          (E₀.filter (fun e => slot e = (⟨k, hk⟩ : Fin (t ^ 2)))) := by
  refine eq_of_sortedL_perm (sortedL_of_sorted (scanOfSlot_sorted slot P E₀ hord k))
    (wsort_pairwise hinj _) ?_ hinj
  refine List.Perm.trans (scanOfSlot_perm_fiber slot P E₀ hk) ?_
  have hf : E₀.filter (fun e => slot e = (⟨k, hk⟩ : Fin (t ^ 2)))
      = E₀.filter (fun e => (slot e).val = k) := filter_slot_fin_eq slot E₀ ⟨k, hk⟩
  rw [← hf]
  exact (wsort_perm hinj _).symm

end

end DLMST