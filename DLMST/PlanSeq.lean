import DLMST.FindSeq
import DLMST.DisjPlan

/-!
# 第三百八十三批：计划树上的查找序列总账（PlanSeq）

把第 371 批的序列总账（`UFTree_seq_le`）落到并序列产生侧（第 380/381 批的计划树）：

* **`UPlan.foldFindCost_le`**：`Nodup` 计划的 `UF` 实例上，任意成员列表 `l` 的总查找代价
  `≤ |l| · (log₂ (size p) + 1)`（`UFTree_seq_le` + `sz_tree`）；
* 4 叶实例：`p4_seq_le`（`≤ |l| · 3`）、`p4_seq_four`（全 4 点 `≤ 4 · 3`）。

**边界（诚实）**：这是静态并序列 + 静态查找列表的总账，仍是 `O(|l| log n)` 量级；
**不是**交错并-查的逆 Ackermann α 分摊本体（未写，约 600–900 行）；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace UPlan

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **计划树上的序列总账**：成员列表的查找总代价 `≤ |l| · (log₂ size + 1)`。 -/
theorem foldFindCost_le (p : UPlan V) (hnd : (leaves p).Nodup) (l : List V)
    (h : ∀ v ∈ l, UBS.T.memT (tree p) v = true) :
    (UFofTree (tree p) (disj_tree_of_nodup p hnd)).foldFindCost l
      ≤ l.length * (Nat.log2 (size p) + 1) := by
  have h' := UBS.T.UFTree_seq_le (tree p) (disj_tree_of_nodup p hnd) (tree_bal p) l h
  rwa [sz_tree] at h'

/-- 4 叶计划：任意成员列表总代价 `≤ |l| · 3`。 -/
theorem p4_seq_le (l : List (Fin 4))
    (h : ∀ v ∈ l, UBS.T.memT (tree p4) v = true) :
    (UFofTree (tree p4) (disj_tree_of_nodup p4 p4_nodup)).foldFindCost l
      ≤ l.length * 3 := by
  have h' := foldFindCost_le p4 p4_nodup l h
  have h2 : Nat.log2 4 = 2 := by decide
  rwa [p4_size, h2] at h'

/-- 全 4 点实例：`≤ 4 · 3`。 -/
theorem p4_seq_four :
    (UFofTree (tree p4) (disj_tree_of_nodup p4 p4_nodup)).foldFindCost [0, 1, 2, 3]
      ≤ 4 * 3 :=
  p4_seq_le [0, 1, 2, 3] (by decide)

end UPlan

end DLMST