import DLMST.ScanMergeCost

/-!
# 第三百五十九批：两种「有序」的桥接与「权重互异 ⟹ 排序唯一」

`Greedy.Sorted`（「每个后继都不轻于它」的拼接式定义，`kruskal_correct` 消费）与
`SortedL`（`List.Pairwise` 的逐对式定义，`isortW`／`msortW` 产出）是同一件事的两种写法：

* `sortedL_of_sorted`：`Sorted G l ⟹ SortedL l`（反向的 `sorted_of_sortedL` 在第 354 批）；
* `eq_of_sortedL_perm`：**权重互异时排序唯一**——两个按权有序的表若互为排列则相等
  （`List.Perm.eq_of_pairwise` + 权的反对称性）。

这条唯一性是「把驱动层 `scanOfSlot`（环境序 + `hord`）换成可执行归并排序（按权）」
的语义前提：修复后再证两个扫描产出同一批次列表只是排列论证。

**边界（诚实）**：权重互异是假设（`hinj`），一般带并列权的图未覆盖；驱动层替换本身未做。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **拼接式有序 ⟹ 逐对式有序**：`Sorted G` 的每一对前后都满足 `weight ≤`。 -/
theorem sortedL_of_sorted {l : List E} (h : Sorted G l) : SortedL (G := G) l := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons c cs ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih ?_⟩
    · intro b hb
      exact h [] c cs rfl b hb
    · intro as a bs hcs
      exact h (c :: as) a bs (by rw [List.cons_append, hcs])

/-- **权重互异时排序唯一**：互为排列的两个按权有序表相等。 -/
theorem eq_of_sortedL_perm {l₁ l₂ : List E} (h1 : SortedL (G := G) l₁)
    (h2 : SortedL (G := G) l₂) (hp : l₁.Perm l₂)
    (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) : l₁ = l₂ :=
  List.Perm.eq_of_pairwise
    (fun a b _ _ hab hba => hinj a b (le_antisymm hab hba)) h1 h2 hp

/-- 拼接式与逐对式有序的等价（两方向合起来）。 -/
theorem sorted_iff_sortedL (l : List E) : Sorted G l ↔ SortedL (G := G) l :=
  ⟨sortedL_of_sorted, sorted_of_sortedL l⟩

/-- 运行例：真值表的权重互异假设可推出两个单元素重排相等（平凡但检验反称性用法）。 -/
theorem eq_of_sortedL_perm_singleton {a b : E} (hinj : ∀ a b : E, G.weight a = G.weight b → a = b)
    (h : G.weight a ≤ G.weight b) (h' : G.weight b ≤ G.weight a) : [a] = [b] := by
  have hab : a = b := hinj a b (le_antisymm h h')
  rw [hab]

end DLMST