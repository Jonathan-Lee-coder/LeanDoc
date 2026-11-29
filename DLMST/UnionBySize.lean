import DLMST.FindCost

/-!
# 第三百六十二批：B2 的并查集——按大小合并 ⟹ 单次查找 `≤ log₂n`（UnionBySize）

第 320–326 批的并查集给了「按秩下降 ⟹ 至多 `rk x` 步」与路径压缩的语义，但没有哪条论证
说明**秩或深度本身是对数级**。本批在合并树模型上补上这条经典论证：

* `UBS.T V`：二叉树，`leaf v` 或 `node l r`（`l` 是被挂到 `r` 之下的那一边）；
* `UBS.sz`：叶子数；`UBS.memT`：叶子成员（`Bool`）；**`UBS.dep t v`：`v` 到根的父指针跳数**
  （只有「所在的子树被挂到更大的子树下」才 +1——这正是 find 的步数语义）；
* `UBS.Bal`：按大小合并的不变量（递归：两子树都平衡且 `sz l ≤ sz r`）；
* `UBS.one_le_sz`；`UBS.log2_mono`；
* **`UBS.dep_le_log2 : Bal t ⟹ dep t v ≤ log₂(sz t)`**——每挂一次，所在分量的大小至少翻倍，
  故最多 `log₂n` 跳；
* `UBS.merge`／`sz_merge`／**`bal_merge`**：按大小合并**保持** `Bal`（不变量是闭的）；
* `UBS.demoTree`（4 叶平衡树）：`Bal` 可判定、`dep = 2 = log₂4`、上界实例。

**边界（诚实）**：这是**合并树模型**的账——`Bal` 就是按大小合并的不变量，`merge` 证明它闭；
但「`dep` 等于 `UF.find` 的测试次数」这一模型对应只是语义约定（未证逐次相等），
且**没有路径压缩**（所以是对数届，不是逆 Ackermann 分摊）。B2 仍无 RAM 计时模型；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

set_option linter.unusedSectionVars false

namespace UBS

variable {V : Type*} [DecidableEq V]

/-- 合并树：`node l r` 表示把 `l` 的根挂到 `r` 的根之下。 -/
inductive T (V : Type*) where
  | leaf : V → T V
  | node : T V → T V → T V

namespace T

/-- 叶子数。 -/
def sz : T V → ℕ
  | leaf _ => 1
  | node l r => sz l + sz r

/-- 叶子成员（`Bool`，供可计算的跳数使用）。 -/
def memT : T V → V → Bool
  | leaf w, v => w == v
  | node l r, v => memT l v || memT r v

/-- `v` 到根的父指针跳数：只有所在子树被挂到更大子树之下才 +1。 -/
def dep : T V → V → ℕ
  | leaf _, _ => 0
  | node l r, v => if memT l v then dep l v + 1 else dep r v

/-- 按大小合并的不变量：两子树各自平衡，且被挂的一边不大于接收的一边。 -/
def Bal : T V → Prop
  | leaf _ => True
  | node l r => Bal l ∧ Bal r ∧ sz l ≤ sz r

theorem sz_pos : ∀ t : T V, 1 ≤ sz t
  | leaf _ => le_rfl
  | node l r => by
    have hl := sz_pos l
    have hr := sz_pos r
    simp only [sz]
    omega

/-- `Nat.log2` 的单调性。 -/
theorem log2_mono {a b : ℕ} (ha : a ≠ 0) (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  have hb : b ≠ 0 := by omega
  rw [Nat.le_log2 hb]
  exact le_trans ((Nat.le_log2 ha).mp le_rfl) h

/-- **对数跳数界**：按大小合并的树中，任何叶子的父链长度 `≤ log₂(叶子数)`。 -/
theorem dep_le_log2 (t : T V) (hb : Bal t) (v : V) : dep t v ≤ Nat.log2 (sz t) := by
  induction t with
  | leaf w =>
    show 0 ≤ Nat.log2 1
    simp
  | node l r ih_l ih_r =>
    obtain ⟨hb_l, hb_r, hle⟩ := hb
    have hszl : 1 ≤ sz l := sz_pos l
    have hszr : 1 ≤ sz r := sz_pos r
    by_cases hm : memT l v = true
    · show (if memT l v then dep l v + 1 else dep r v) ≤ Nat.log2 (sz l + sz r)
      rw [ite_eq_left hm]
      have h1 : dep l v + 1 ≤ Nat.log2 (sz l) + 1 := Nat.add_le_add_right (ih_l hb_l) 1
      have h2 : Nat.log2 (sz l) + 1 ≤ Nat.log2 (sz l + sz r) := by
        have heq : Nat.log2 (sz l) + 1 = Nat.log2 (2 * sz l) := by
          rw [Nat.log2_two_mul (by omega : sz l ≠ 0)]
        rw [heq]
        refine log2_mono (by omega : 2 * sz l ≠ 0) ?_
        omega
      exact le_trans h1 h2
    · show (if memT l v then dep l v + 1 else dep r v) ≤ Nat.log2 (sz l + sz r)
      rw [ite_eq_right hm]
      exact le_trans (ih_r hb_r) (log2_mono (by omega : sz r ≠ 0) (by omega))

/-- 按大小合并：小的挂到大的之下。 -/
def merge (t₁ t₂ : T V) : T V :=
  if sz t₁ ≤ sz t₂ then node t₁ t₂ else node t₂ t₁

theorem sz_merge (t₁ t₂ : T V) : sz (merge t₁ t₂) = sz t₁ + sz t₂ := by
  unfold merge
  split
  · rfl
  · simp only [sz]; omega

/-- **不变量闭性**：按大小合并保持 `Bal`。 -/
theorem bal_merge (t₁ t₂ : T V) (h₁ : Bal t₁) (h₂ : Bal t₂) : Bal (merge t₁ t₂) := by
  unfold merge
  split_ifs with h
  · show Bal t₁ ∧ Bal t₂ ∧ sz t₁ ≤ sz t₂
    exact ⟨h₁, h₂, h⟩
  · show Bal t₂ ∧ Bal t₁ ∧ sz t₂ ≤ sz t₁
    exact ⟨h₂, h₁, by omega⟩

/-- 4 叶平衡树。 -/
def demoTree : T (Fin 4) :=
  node (node (leaf 0) (leaf 1)) (node (leaf 2) (leaf 3))

theorem demo_bal : Bal demoTree := by simp [Bal, demoTree, sz]

theorem demo_dep : dep demoTree 0 = 2 := by decide

/-- 实例：`dep ≤ log₂(sz)` 在 4 叶树上取到 `2 ≤ 2`。 -/
theorem demo_dep_le : dep demoTree 0 ≤ Nat.log2 (sz demoTree) :=
  dep_le_log2 demoTree demo_bal 0

end T

end UBS

end DLMST