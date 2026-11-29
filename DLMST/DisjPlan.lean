import DLMST.UnionPlan
import DLMST.TreeFindBridge

/-!
# 第三百八十一批：`memT` ⇄ `List.Mem` 桥与 `disj` 的产生（DisjPlan）

第 380 批停在树侧（`dep`／`path` 的 log 界）；接到抽象 `UF` 实例的桥
`findCW_work_le_log2` 还需要 `disj (tree p)`。本批把它补上：

* **`memT_or`**：`memT (node l r) v = true ↔ memT l v = true ∨ memT r v = true`；
* **`memT_tree_iff`**：`memT (tree p) v = true ↔ v ∈ leaves p`
  （`leaf` 走 `(w == v) = true ↔ w = v`，由 `DecidableEq` 派生的 `BEq` 满足 `==  = decide (· = ·)`；
  `join` 对 `merge` 的两种挂法分别 `Bool.or_eq_true` + `List.mem_append`
  ——注意 `merge` 可能把 `tree b` 挂在 `tree a` 之上，析取要交换）；
* **`disj_tree_of_nodup`**：`(leaves p).Nodup ⟹ disj (tree p)`
  （`List.nodup_append` 拆出两侧 `Nodup` 与 `Disjoint`，`join` 的两个分支对称处理）；
* **`tree_findCW_le_log2`**：`Nodup` 的计划的 `UF` 实例上，成员查询 `≤ log₂ (size p) + 1`
  （`findCW_work_le_log2` + `sz_tree`）——**B2 的并/查两侧至此在同一棵树上接通**；
* 4 叶实例：`p4_nodup`、`p4_disj`、`p4_findCW_le`（`≤ 3`）。

**边界（诚实）**：这是**静态**并序列的闭包（计划一次给定）；交错「并-查-并-查」的
动态分摊（逆 Ackermann α 阶）仍未写；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace UPlan

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- `memT` 对结点是析取。 -/
theorem memT_or (l r : UBS.T V) (v : V) :
    UBS.T.memT (UBS.T.node l r) v = true ↔
      (UBS.T.memT l v = true ∨ UBS.T.memT r v = true) := by
  rw [UBS.T.memT_node]
  cases hl : UBS.T.memT l v <;> cases hr : UBS.T.memT r v <;> simp

/-- **成员桥**：计划树的 `memT` 恰是叶子表成员。 -/
theorem memT_tree_iff : ∀ (p : UPlan V) (v : V),
    UBS.T.memT (tree p) v = true ↔ v ∈ leaves p
  | leaf w, v => by
    show (w == v) = true ↔ v ∈ [w]
    simp
    exact eq_comm
  | join a b, v => by
    show UBS.T.memT (UBS.T.merge (tree a) (tree b)) v = true ↔ v ∈ leaves a ++ leaves b
    unfold UBS.T.merge
    split_ifs with hs
    · rw [memT_or, memT_tree_iff a v, memT_tree_iff b v, List.mem_append]
    · rw [memT_or, memT_tree_iff b v, memT_tree_iff a v, List.mem_append]
      constructor
      · intro h
        rcases h with hv | hv
        · exact Or.inr hv
        · exact Or.inl hv
      · intro h
        rcases h with hv | hv
        · exact Or.inr hv
        · exact Or.inl hv

/-- **`disj` 的产生**：叶子表互异（`Nodup`）的计划树叶子集互斥。 -/
theorem disj_tree_of_nodup : ∀ (p : UPlan V), (leaves p).Nodup → UBS.T.disj (tree p)
  | leaf _, _ => trivial
  | join a b, h => by
    obtain ⟨h1, h2, hd⟩ := List.nodup_append.mp h
    show UBS.T.disj (UBS.T.merge (tree a) (tree b))
    unfold UBS.T.merge
    split_ifs with hs
    · refine ⟨disj_tree_of_nodup a h1, disj_tree_of_nodup b h2, ?_⟩
      intro v hv
      have hva : v ∈ leaves a := (memT_tree_iff a v).mp hv
      have hnb : v ∉ leaves b := fun hvb => hd v hva v hvb rfl
      cases hb : UBS.T.memT (tree b) v with
      | false => rfl
      | true => exact absurd ((memT_tree_iff b v).mp hb) hnb
    · refine ⟨disj_tree_of_nodup b h2, disj_tree_of_nodup a h1, ?_⟩
      intro v hv
      have hvb : v ∈ leaves b := (memT_tree_iff b v).mp hv
      have hna : v ∉ leaves a := fun hva => hd v hva v hvb rfl
      cases ha : UBS.T.memT (tree a) v with
      | false => rfl
      | true => exact absurd ((memT_tree_iff a v).mp ha) hna

section UF

variable [Fintype V]

/-- **并/查接通**：`Nodup` 计划的 `UF` 实例上，成员查询 `≤ log₂ (size p) + 1`。 -/
theorem tree_findCW_le_log2 (p : UPlan V) (hnd : (leaves p).Nodup) (v : V)
    (hm : UBS.T.memT (tree p) v = true) :
    ((UFofTree (tree p) (disj_tree_of_nodup p hnd)).findCW v).2
      ≤ Nat.log2 (size p) + 1 := by
  have h := UBS.T.findCW_work_le_log2 (tree p) (disj_tree_of_nodup p hnd)
    (tree_bal p) v hm
  rwa [sz_tree] at h

end UF

/-! ## 4 叶实例 -/

theorem p4_nodup : (leaves p4).Nodup := by decide

theorem p4_disj : UBS.T.disj (tree p4) := disj_tree_of_nodup p4 p4_nodup

theorem p4_findCW_le :
    ((UFofTree (tree p4) (disj_tree_of_nodup p4 p4_nodup)).findCW 0).2 ≤ 2 + 1 := by
  have h := tree_findCW_le_log2 p4 p4_nodup 0 (by decide)
  have h2 : Nat.log2 4 = 2 := by decide
  rwa [p4_size, h2] at h

end UPlan

end DLMST