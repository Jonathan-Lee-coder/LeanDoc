import DLMST.FindTree

/-!
# 第三百八十批：合并计划——从并操作序列到平衡树（UnionPlan）

B2 的「按大小合并」此前只有两张静态照片：树 `T`（`Bal` 不变量）与 `UF` 实例。
本批补上**并序列的产生侧**：一个合并计划（二叉括号化）经按大小合并生成的树，
自动携带 `Bal`，其叶子数 = 规模，深度 ≤ log₂ 规模，可执行查找步数同样 ≤ log₂ 规模。

* `UPlan`：叶子 `leaf v`（单点分量）、`join a b`（把两分量按大小合并）；
* `tree`：计划 → 合并树；`leaves`／`size`：叶子表与规模；
* **`tree_bal`**：任何计划的树都 `Bal`（归纳 + `bal_merge`）；
* `sz_tree`（`sz (tree p) = size p`）、`size_eq_length`、`size_pos`；
* **`tree_dep_le_log2`**：深度 `≤ log₂ (size p)`（`dep_le_log2` 的搬运）；
* **`tree_find_steps_le_log2`**：可执行查找（`path`）步数 `≤ log₂ (size p)`；
* 4 叶实例 `p4`：`size = 4`、深度 ≤ 2、查找步数 ≤ 2，且 `path` 恰为 `[0,1,3]`。

**边界（诚实）**：这是树侧（无可达 `disj` 假设）的并序列闭包；接到 `UF` 实例的
桥 `findCW_work_le_log2` 还需 `disj (tree p)`，而对任意 `V` 从叶子互异证 `disj`
需要把 `memT` 的 `==` 与 `List.Mem` 打通（未写）；逆 Ackermann α 分摊本体仍未写；
义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

/-- 合并计划：叶子是单点分量，`join` 表示一次按大小合并。 -/
inductive UPlan (V : Type*) where
  | leaf : V → UPlan V
  | join : UPlan V → UPlan V → UPlan V

namespace UPlan

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- 计划生成的合并树。 -/
def tree : UPlan V → UBS.T V
  | leaf v => UBS.T.leaf v
  | join a b => UBS.T.merge (tree a) (tree b)

/-- 计划的叶子表（顶点的出现顺序）。 -/
def leaves : UPlan V → List V
  | leaf v => [v]
  | join a b => leaves a ++ leaves b

/-- 分量规模（叶子数）。 -/
def size : UPlan V → ℕ
  | leaf _ => 1
  | join a b => size a + size b

/-- **合并保持平衡**：任何计划的树都满足按大小合并的不变量。 -/
theorem tree_bal : ∀ p : UPlan V, UBS.T.Bal (tree p)
  | leaf _ => trivial
  | join a b => UBS.T.bal_merge (tree a) (tree b) (tree_bal a) (tree_bal b)

/-- 树的叶子数 = 计划规模。 -/
theorem sz_tree : ∀ p : UPlan V, UBS.T.sz (tree p) = size p
  | leaf _ => rfl
  | join a b => by
    show UBS.T.sz (UBS.T.merge (tree a) (tree b)) = size a + size b
    rw [UBS.T.sz_merge, sz_tree a, sz_tree b]

/-- 规模就是叶子表长度。 -/
theorem size_eq_length : ∀ p : UPlan V, size p = (leaves p).length
  | leaf _ => rfl
  | join a b => by
    show size a + size b = (leaves a ++ leaves b).length
    rw [List.length_append, size_eq_length a, size_eq_length b]

/-- 规模恒正。 -/
theorem size_pos : ∀ p : UPlan V, 1 ≤ size p
  | leaf _ => le_rfl
  | join a b => by
    have h1 := size_pos a
    have h2 := size_pos b
    show 1 ≤ size a + size b
    omega

/-- **深度对数界**：任何计划的树上，任一顶点的父链跳数 ≤ log₂ 规模。 -/
theorem tree_dep_le_log2 (p : UPlan V) (v : V) :
    UBS.T.dep (tree p) v ≤ Nat.log2 (size p) := by
  have h := UBS.T.dep_le_log2 (tree p) (tree_bal p) v
  rwa [sz_tree] at h

/-- **查询步数对数界**：成员 `v` 的可执行查找跳数 ≤ log₂ 规模。 -/
theorem tree_find_steps_le_log2 (p : UPlan V) (v : V)
    (hm : UBS.T.memT (tree p) v = true) :
    (UBS.T.path (tree p) v).length - 1 ≤ Nat.log2 (size p) := by
  have h := UBS.T.findT_steps_le_log2 (tree p) (tree_bal p) v hm
  rwa [sz_tree] at h

/-- 4 叶平衡计划。 -/
def p4 : UPlan (Fin 4) :=
  join (join (leaf 0) (leaf 1)) (join (leaf 2) (leaf 3))

theorem p4_leaves : leaves p4 = [0, 1, 2, 3] := rfl

theorem p4_size : size p4 = 4 := rfl

theorem p4_dep_le (v : Fin 4) : UBS.T.dep (tree p4) v ≤ 2 := by
  have h := tree_dep_le_log2 p4 v
  have h2 : Nat.log2 4 = 2 := by decide
  rwa [p4_size, h2] at h

theorem p4_find_steps : (UBS.T.path (tree p4) 0).length - 1 ≤ 2 := by
  have h := tree_find_steps_le_log2 p4 0 (by decide)
  have h2 : Nat.log2 4 = 2 := by decide
  rwa [p4_size, h2] at h

theorem p4_path : UBS.T.path (tree p4) 0 = [0, 1, 3] := by decide

end UPlan

end DLMST