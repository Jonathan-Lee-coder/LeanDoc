import DLMST.UnionBySize

/-!
# 第三百六十五批：B2 的可执行查找——父链与 `dep` 逐跳相等（FindTree）

第 362 批定义的 `dep` 是「到根的父指针跳数」，但只是语义约定。本批把它接到**可执行的查找**上：

* `rootT`：合并树的根（沿右链到叶子）；`rootT_mem`（根在树中）；
* `path`：从 `v` 沿父链到根的**显式路径**（成员时端点齐全，非成员时为空）；
* **`path_spec`**：`memT t v = true → |path t v| = dep t v + 1 ∧ last(path t v) = rootT t`，
  且 `memT t v = false → path t v = []`；
* `findT := (path t v).getLast?`：可执行查找，`findT_eq_rootT`／`findT_eq_none`；
* **`findT_steps`**：查找跳数 `|path| - 1` **恰等于** `dep t v`——`dep` 的记账就是 find 的步数；
* `findT_steps_le_log2`：按大小合并的树上查找 `≤ log₂(sz t)`（接第 362 批 `dep_le_log2`）；
* 4 叶实例：`path demoTree 0 = [0, 1, 3]`、`findT demoTree 0 = some 3`、2 跳 ≤ log₂4。

**边界（诚实）**：仍是合并树模型（`T` 由按大小合并的调用序列生成，非任意 `UF` 状态）；
**无路径压缩**（`path` 是未压缩父链，故界是对数而非逆 Ackermann 分摊）；无 RAM 计时模型；
义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

set_option linter.unusedSectionVars false

namespace UBS

namespace T

variable {V : Type*} [DecidableEq V]

/-- 合并树的根（代表元）：沿右链走到叶子。 -/
def rootT : T V → V
  | leaf w => w
  | node _ r => rootT r

/-- 根在树中。 -/
theorem rootT_mem (t : T V) : memT t (rootT t) = true := by
  induction t with
  | leaf w => simp [memT, rootT]
  | node l r ih_l ih_r =>
    show memT l (rootT r) || memT r (rootT r) = true
    rw [ih_r]
    simp

/-- 从 `v` 沿父链到根的显式路径（含起点与终点；非成员时为空）。 -/
def path : T V → V → List V
  | leaf w, v => if w == v then [v] else []
  | node l r, v => if memT l v then path l v ++ [rootT r] else path r v

/-- **父链规格**：成员时长度 `= dep + 1` 且末元素是根；非成员时为空。 -/
theorem path_spec : ∀ (t : T V) (v : V),
    (memT t v = true →
      (path t v).length = dep t v + 1 ∧ (path t v).getLast? = some (rootT t)) ∧
    (memT t v = false → path t v = []) := by
  intro t
  induction t with
  | leaf w =>
    intro v
    by_cases h : w = v
    · subst h
      constructor
      · intro _
        exact ⟨by simp [path, dep], by simp [path, rootT]⟩
      · intro hf
        simp [memT] at hf
    · have hb : (w == v) = false := by simp [h]
      constructor
      · intro hm
        have hm' : (w == v) = true := by simpa [memT] using hm
        rw [hb] at hm'
        cases hm'
      · intro _
        simp [path, hb]
  | node l r ih_l ih_r =>
    intro v
    constructor
    · intro hm
      by_cases hl : memT l v = true
      · have ih := (ih_l v).1 hl
        refine ⟨?_, ?_⟩
        · simp [path, dep, hl, ih.1]
        · simp [path, hl, rootT]
      · have hlf : memT l v = false := by
          cases hbb : memT l v
          · rfl
          · exact absurd hbb hl
        have hmr : memT r v = true := by
          simpa [memT, hlf] using hm
        have ih := (ih_r v).1 hmr
        refine ⟨?_, ?_⟩
        · simp [path, dep, hlf, ih.1]
        · simp [path, hlf]
          exact ih.2
    · intro hf
      by_cases hl : memT l v = true
      · have hnode : memT (node l r) v = true := by simp [memT, hl]
        rw [hnode] at hf
        cases hf
      · have hlf : memT l v = false := by
          cases hbb : memT l v
          · rfl
          · exact absurd hbb hl
        have hfr : memT r v = false := by
          simpa [memT, hlf] using hf
        simp [path, hlf, (ih_r v).2 hfr]

/-- 可执行查找：走父链取末元素。 -/
def findT (t : T V) (v : V) : Option V := (path t v).getLast?

/-- 成员在树中时，`findT` 返回根。 -/
theorem findT_eq_rootT (t : T V) (v : V) (hm : memT t v = true) :
    findT t v = some (rootT t) := ((path_spec t v).1 hm).2

/-- 非成员时 `findT` 返回 `none`。 -/
theorem findT_eq_none (t : T V) (v : V) (hm : memT t v = false) :
    findT t v = none := by
  unfold findT
  rw [(path_spec t v).2 hm]
  rfl

/-- **查找跳数恰等于 `dep`**（父链长度减一）。 -/
theorem findT_steps (t : T V) (v : V) (hm : memT t v = true) :
    (path t v).length - 1 = dep t v := by
  have h := ((path_spec t v).1 hm).1
  omega

/-- 按大小合并的树上，查找步数 `≤ log₂(叶子数)`。 -/
theorem findT_steps_le_log2 (t : T V) (hb : Bal t) (v : V) (hm : memT t v = true) :
    (path t v).length - 1 ≤ Nat.log2 (sz t) := by
  rw [findT_steps t v hm]
  exact dep_le_log2 t hb v

/-- 实例：根是 3。 -/
theorem demo_rootT : rootT demoTree = 3 := by decide

/-- 实例：`0` 的父链 `0 → 1 → 3`。 -/
theorem demo_path : path demoTree 0 = [0, 1, 3] := by decide

/-- 实例：查找返回根。 -/
theorem demo_find : findT demoTree 0 = some 3 := by decide

/-- 实例：2 跳。 -/
theorem demo_steps : (path demoTree 0).length - 1 = 2 := by decide

/-- 实例：2 跳 ≤ log₂4。 -/
theorem demo_find_le : (path demoTree 0).length - 1 ≤ Nat.log2 (sz demoTree) :=
  findT_steps_le_log2 demoTree demo_bal 0 (by decide)

end T

end UBS

end DLMST