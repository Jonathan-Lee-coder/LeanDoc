import DLMST.UnionPlan

/-!
# 第三百八十八批：边界 (i)——合并跳数记账 `Σ min 子树 ≤ n·log₂ n`（UnionJump）

第 386 批的会话势能里，合并单步只给到粗界 `Φ' ≤ Φ + |V|`。要得到论文的
`O(m log n)` 合并总账，需要按**分量规模**记账：按大小合并时，被挂起（较小）那一侧
的每个顶点父链 +1，故总增量是「各次合并中较小孩子的叶数」之和。

本批在合并树／合并计划模型上把这件事证死：

* `T.jsum`（合并树上的**总跳数**）：叶为 0；内部结点记入 `min (sz l) (sz r)`——
  恰是那一次合并里被抬高的顶点数；
* `T.jsum_merge`：`jsum (merge t₁ t₂) = min (sz t₁) (sz t₂) + jsum t₁ + jsum t₂`；
* **`T.jsum_le`：`Bal t ⟹ jsum t ≤ sz t · log₂ (sz t)`**——即
  `Σ 合并增量 ≤ n·log n`。证：`min ≤ sz l`、归纳假设、`log₂ (2·sz l) = log₂ (sz l) + 1`
  与 `log₂` 单调（被挂的一侧翻倍后仍不超过合并后的规模）；
* `leavesT`（叶子表）、`sz_eq_length_leavesT`、`memT_leavesT_iff`；
* **`T.sum_dep_eq_jsum`**：叶子互异时 `Σ_{叶} dep = jsum`（每次内部合并恰把较小孩子
  的叶子各抬 1），把计数与深度语义接上；
* 计划层：`UPlan.jsum`、`UPlan.jsum_le`、`UPlan.jsum_join`、`UPlan.leavesT_tree`、
  `UPlan.jsum_eq_sum_dep`（`(leaves p).Nodup` 时）与 `p4` 的数值实例 `jsum p4 = 4`。

**边界（诚实）**：本批把「合并总增量 ≤ `n·log n`」在**合并树／合并计划模型**上证死，
并给出「总跳数 = 叶子深度和」的语义等式；「合并树 ↔ 会话父函数」的**运行轨迹**翻译
（每个时刻的父森林与计划树一致）仍是单独的一层，本批未写；Tarjan 的 `α` 折算
（边界 (ii)）未动。义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST
set_option linter.unusedSectionVars false

/-! ## 通用列表和工具 -/

/-- `Σ (f + 1) = Σ f + 长度`。 -/
theorem sum_map_succ {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map (fun x => f x + 1)).sum = (l.map f).sum + l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show f a + 1 + (t.map (fun x => f x + 1)).sum = (f a + (t.map f).sum) + (t.length + 1)
    rw [ih]
    omega

namespace UBS

namespace T

variable {V : Type*} [DecidableEq V]

/-- 叶子表。 -/
def leavesT : T V → List V
  | leaf v => [v]
  | node l r => leavesT l ++ leavesT r

/-- 叶子数 = `sz`。 -/
theorem sz_eq_length_leavesT : ∀ t : T V, sz t = (leavesT t).length
  | leaf _ => rfl
  | node l r => by
    show sz l + sz r = (leavesT l ++ leavesT r).length
    rw [List.length_append, sz_eq_length_leavesT l, sz_eq_length_leavesT r]

/-- 成员判定与叶子表一致。 -/
theorem memT_leavesT_iff (t : T V) (v : V) :
    memT t v = true ↔ v ∈ leavesT t := by
  induction t with
  | leaf w =>
    show (w == v) = true ↔ v ∈ [w]
    rw [beq_iff_eq, List.mem_singleton]
    exact eq_comm
  | node l r ihl ihr =>
    show (memT l v || memT r v) = true ↔ v ∈ leavesT l ++ leavesT r
    rw [Bool.or_eq_true_iff, ihl, ihr, List.mem_append]

/-- **合并总跳数**：每个内部结点计入较小孩子的叶子数。 -/
def jsum : T V → ℕ
  | leaf _ => 0
  | node l r => min (sz l) (sz r) + jsum l + jsum r

/-- 一次合并的增量 = 较小孩子的叶数。 -/
theorem jsum_merge (t₁ t₂ : T V) :
    jsum (merge t₁ t₂) = min (sz t₁) (sz t₂) + jsum t₁ + jsum t₂ := by
  unfold merge
  split <;> simp only [jsum, Nat.min_comm, Nat.add_comm, Nat.add_left_comm]

/-- 叶子表对合并可加（到排列）。 -/
theorem leavesT_merge (t₁ t₂ : T V) :
    (leavesT (merge t₁ t₂)).Perm (leavesT t₁ ++ leavesT t₂) := by
  unfold merge
  split
  · exact List.Perm.refl _
  · exact List.perm_append_comm

/-- **总跳数 ≤ `n·log₂ n`**（按大小合并）。 -/
theorem jsum_le : ∀ (t : T V), Bal t → jsum t ≤ sz t * Nat.log2 (sz t)
  | leaf _, _ => by
    show 0 ≤ 1 * Nat.log2 1
    simp
  | node l r, hb => by
    obtain ⟨hbl, hbr, hle⟩ := hb
    have ihl := jsum_le l hbl
    have ihr := jsum_le r hbr
    have hsl : 1 ≤ sz l := sz_pos l
    have hsr : 1 ≤ sz r := sz_pos r
    have hmin : min (sz l) (sz r) ≤ sz l := Nat.min_le_left _ _
    have hstep : Nat.log2 (sz l) + 1 ≤ Nat.log2 (sz l + sz r) := by
      rw [← Nat.log2_two_mul (by omega : sz l ≠ 0)]
      exact log2_mono (by omega : 2 * sz l ≠ 0) (by omega)
    have heq1 : sz l + sz l * Nat.log2 (sz l) = sz l * (Nat.log2 (sz l) + 1) := by
      rw [Nat.mul_succ]
      omega
    have h1 : sz l + sz l * Nat.log2 (sz l) ≤ sz l * Nat.log2 (sz l + sz r) := by
      rw [heq1]
      exact Nat.mul_le_mul_left _ hstep
    have h2 : sz r * Nat.log2 (sz r) ≤ sz r * Nat.log2 (sz l + sz r) :=
      Nat.mul_le_mul_left _ (log2_mono (by omega : sz r ≠ 0) (by omega))
    have hL : (sz l + sz r) * Nat.log2 (sz l + sz r)
        = sz l * Nat.log2 (sz l + sz r) + sz r * Nat.log2 (sz l + sz r) :=
      Nat.add_mul _ _ _
    show jsum (node l r) ≤ (sz l + sz r) * Nat.log2 (sz l + sz r)
    rw [hL]
    show min (sz l) (sz r) + jsum l + jsum r ≤
      sz l * Nat.log2 (sz l + sz r) + sz r * Nat.log2 (sz l + sz r)
    omega

/-- **叶子深度和 = 合并总跳数**：叶子互异时每次内部合并恰把较小孩子的叶子各抬 1。 -/
theorem sum_dep_eq_jsum :
    ∀ (t : T V), Bal t → (leavesT t).Nodup →
      ((leavesT t).map (fun v => dep t v)).sum = jsum t
  | leaf _, _, _ => rfl
  | node l r, hb, hnd => by
    obtain ⟨hbl, hbr, hle⟩ := hb
    obtain ⟨hndl, hndr, _⟩ := List.nodup_append'.mp hnd
    have hdisj := List.disjoint_of_nodup_append hnd
    have hdisj' : ∀ a ∈ leavesT r, a ∉ leavesT l := by
      intro a ha hla
      exact hdisj hla ha
    have hmapl : (leavesT l).map (fun v => dep (node l r) v)
        = (leavesT l).map (fun v => dep l v + 1) := by
      refine List.map_congr_left ?_
      intro v hv
      have hm : memT l v = true := (memT_leavesT_iff l v).mpr hv
      show (if memT l v then dep l v + 1 else dep r v) = dep l v + 1
      rw [ite_eq_left hm]
    have hmapr : (leavesT r).map (fun v => dep (node l r) v)
        = (leavesT r).map (fun v => dep r v) := by
      refine List.map_congr_left ?_
      intro v hv
      have hnl : v ∉ leavesT l := hdisj' v hv
      show (if memT l v then dep l v + 1 else dep r v) = dep r v
      rw [ite_eq_right (fun h : memT l v = true => hnl ((memT_leavesT_iff l v).mp h))]
    rw [leavesT, List.map_append, List.sum_append_nat, hmapl, hmapr]
    have hL' : ((leavesT l).map (fun v => dep l v + 1)).sum
        = ((leavesT l).map (fun v => dep l v)).sum + sz l := by
      have h := sum_map_succ (leavesT l) (fun v => dep l v)
      rw [sz_eq_length_leavesT l]
      exact h
    rw [hL', sum_dep_eq_jsum l hbl hndl, sum_dep_eq_jsum r hbr hndr]
    show jsum l + sz l + jsum r = min (sz l) (sz r) + jsum l + jsum r
    rw [Nat.min_eq_left hle]
    omega

end T

end UBS

/-! ## 计划层 -/

namespace UPlan

variable {V : Type*} [DecidableEq V]

/-- 计划的总跳数。 -/
def jsum (p : UPlan V) : ℕ := UBS.T.jsum (tree p)

/-- **边界 (i) 的计划版**：总跳数 ≤ 规模 · `log₂` 规模。 -/
theorem jsum_le (p : UPlan V) : jsum p ≤ size p * Nat.log2 (size p) := by
  have h := UBS.T.jsum_le (tree p) (tree_bal p)
  rwa [sz_tree] at h

/-- 一次合并的增量 = 较小分量的规模。 -/
theorem jsum_join (a b : UPlan V) :
    jsum (join a b) = min (size a) (size b) + jsum a + jsum b := by
  show UBS.T.jsum (UBS.T.merge (tree a) (tree b)) =
    min (size a) (size b) + UBS.T.jsum (tree a) + UBS.T.jsum (tree b)
  rw [UBS.T.jsum_merge, sz_tree, sz_tree]

/-- 计划树的叶子表与计划的叶子表互排列。 -/
theorem leavesT_tree : ∀ p : UPlan V, (UBS.T.leavesT (tree p)).Perm (leaves p)
  | leaf _ => List.Perm.refl _
  | join a b => by
    show (UBS.T.leavesT (UBS.T.merge (tree a) (tree b))).Perm (leaves a ++ leaves b)
    exact (UBS.T.leavesT_merge (tree a) (tree b)).trans
      ((leavesT_tree a).append (leavesT_tree b))

/-- **总跳数 = 叶子深度和**（计划层，叶子互异时）。 -/
theorem jsum_eq_sum_dep (p : UPlan V) (hnd : (leaves p).Nodup) :
    ((leaves p).map (fun v => UBS.T.dep (tree p) v)).sum = jsum p := by
  have hperm : (UBS.T.leavesT (tree p)).Perm (leaves p) := leavesT_tree p
  have hndT : (UBS.T.leavesT (tree p)).Nodup := hperm.symm.nodup hnd
  have h := UBS.T.sum_dep_eq_jsum (tree p) (tree_bal p) hndT
  have h2 : ((UBS.T.leavesT (tree p)).map (fun v => UBS.T.dep (tree p) v)).sum
      = ((leaves p).map (fun v => UBS.T.dep (tree p) v)).sum :=
    List.Perm.sum_nat (hperm.map _)
  show ((leaves p).map (fun v => UBS.T.dep (tree p) v)).sum = UBS.T.jsum (tree p)
  rw [← h2]
  exact h

/-- 4 叶平衡计划的总跳数：`4`。 -/
theorem p4_jsum : jsum p4 = 4 := by decide

/-- 4 叶平衡计划满足总账界。 -/
theorem p4_jsum_le : jsum p4 ≤ size p4 * Nat.log2 (size p4) := jsum_le p4

end UPlan

end DLMST
