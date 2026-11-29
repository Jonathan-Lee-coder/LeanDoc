import DLMST.DisjPlan

/-!
# 第三百八十二批：深度与规模翻倍（SizeDouble）

`dep_le_log2`（第 362 批）的引擎其实是更强的逐层不等式：**每上升一层，所在分量规模至少翻倍**，
即 `2 ^ dep t v ≤ sz t`。本批把它显式取出（α 的「层」按规模分档时正是用这条）：

* **`UBS.T.two_pow_dep_le`**：`Bal t`、`v` 是成员 ⟹ `2 ^ dep t v ≤ sz t`
  （对 `t` 归纳：左挂时 `2^(d+1) = 2·2^d ≤ 2·sz l ≤ sz l + sz r`，末步用 `Bal` 的 `sz l ≤ sz r`；
  右挂时 `2^d ≤ sz r ≤ sz l + sz r`）；
* `UBS.T.dep_le_log2_again`：由翻倍式与 `Nat.le_log2` 重推 `dep ≤ log₂ sz`（与第 362 批交叉核对）；
* `UPlan.two_pow_dep_le_size`：计划树上 `2 ^ dep (tree p) v ≤ size p`；
* 实例 `UPlan.p4_two_pow`（4 叶计划，深度 2 ⟹ `4 ≤ 4`）。

**边界（诚实）**：这是「层」的规模侧不等式，仍**不是**交错并-查的逆 Ackermann α 分摊本体
（那需要按 `log*` 分档的层势函数与并/查交错序列，约 600–900 行，未写）；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace UBS

namespace T

variable {V : Type*} [DecidableEq V]

/-- **规模翻倍**：成员每上一层，分量规模至少翻倍；故 `2 ^ dep ≤ sz`。 -/
theorem two_pow_dep_le (t : T V) (hb : Bal t) (v : V) (hm : memT t v = true) :
    2 ^ dep t v ≤ sz t := by
  induction t with
  | leaf w => simp [dep, sz]
  | node l r ihl ihr =>
    have hb' : Bal l ∧ Bal r ∧ sz l ≤ sz r := hb
    obtain ⟨hbl, hbr, hslr⟩ := hb'
    by_cases hl : memT l v = true
    · have hdep : dep (node l r) v = dep l v + 1 := by simp [dep, hl]
      have hsz : sz (node l r) = sz l + sz r := rfl
      have hih := ihl hbl hl
      rw [hdep, hsz, Nat.pow_succ]
      have h2 : sz l * 2 ≤ sz l + sz r := by omega
      exact le_trans (Nat.mul_le_mul_right 2 hih) h2
    · have hlf : memT l v = false := by
        cases h' : memT l v with
        | false => rfl
        | true => exact absurd h' hl
      have hdep : dep (node l r) v = dep r v := by simp [dep, hlf]
      have hsz : sz (node l r) = sz l + sz r := rfl
      have hih := ihr hbr (memT_right hm hlf)
      rw [hdep, hsz]
      omega

/-- 由翻倍式重推对数界（与第 362 批 `dep_le_log2` 交叉核对）。 -/
theorem dep_le_log2_again (t : T V) (hb : Bal t) (v : V) (hm : memT t v = true) :
    dep t v ≤ Nat.log2 (sz t) := by
  have h := two_pow_dep_le t hb v hm
  have hsz : sz t ≠ 0 := by have := sz_pos t; omega
  exact (Nat.le_log2 hsz).mpr h

end T

end UBS

namespace UPlan

variable {V : Type*} [DecidableEq V]

/-- 计划树上：`2 ^ dep ≤ size`。 -/
theorem two_pow_dep_le_size (p : UPlan V) (v : V)
    (hm : UBS.T.memT (tree p) v = true) :
    2 ^ UBS.T.dep (tree p) v ≤ size p := by
  have h := UBS.T.two_pow_dep_le (tree p) (tree_bal p) v hm
  rwa [sz_tree] at h

/-- 4 叶计划：深度 2，翻倍式 `2^2 ≤ 4`。 -/
theorem p4_two_pow : 2 ^ UBS.T.dep (tree p4) 0 ≤ 4 :=
  two_pow_dep_le_size p4 0 (by decide)

end UPlan

end DLMST