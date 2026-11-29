import DLMST.Selection
import DLMST.Halving

/-!
# 第 265 批：配额 1 搜索的输入互不相交——`Halving` 的 `hsearch` 账目

`Halving.lean` 的 `lemma33_comparisons` 把「配额 1 搜索的输入不相交且都在被弃半区」写成
前提 `hsearch : (search m).sum ≤ m / 2`；`Selection.lean` 的头部明言这一步未形式化。本批补上：

* `fiber_disjoint`：同一分组映射 `grp` 的两个不同纤维不相交。
* `sum_fiber_card_eq`：一组纤维的基数之和等于它们的并集基数（`Finset.card_biUnion`）。
* `sum_fiber_card_le_discarded`：任何纤维族的并集仍 ⊆ 被弃半区 `D`，故和 ≤ `|D|`。
* `quota1_inputs_le`：`|D| ≤ m/2` 时，配额 1 搜索输入总和 ≤ `m/2`——正是 `hsearch` 的形状。

**边界**：`|D| ≤ m/2`（中位分割真的把候选集减半）是 `[BFP+72]` 的算法事实，这里作为前提，
未形式化中位选择过程本身；纤维与「子调用 / 顶点批次」的对应（哪一族是配额 1 搜索）仍属算法
装配（B1）；B2 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {E ι : Type*} [DecidableEq E] [DecidableEq ι]

/-- **不同纤维不相交**。 -/
theorem fiber_disjoint (grp : E → ι) (D : Finset E) {j k : ι} (hjk : j ≠ k) :
    Disjoint (D.filter fun e => grp e = j) (D.filter fun e => grp e = k) := by
  classical
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  rw [Finset.mem_filter] at hx hx'
  exact hjk (hx.2.symm.trans hx'.2)

/-- **纤维的基数之和 = 并集基数**（互不相交）。 -/
theorem sum_fiber_card_eq (grp : E → ι) (D : Finset E) (J : Finset ι) :
    (∑ j ∈ J, (D.filter fun e => grp e = j).card)
      = (J.biUnion fun j => D.filter fun e => grp e = j).card := by
  classical
  rw [Finset.card_biUnion]
  intro j _ k _ hjk
  exact fiber_disjoint grp D hjk

/-- **配额 1 搜索输入总和 ≤ 被弃半区大小**：纤维族各成员都 ⊆ `D`。 -/
theorem sum_fiber_card_le_discarded (grp : E → ι) (D : Finset E) (J : Finset ι) :
    (∑ j ∈ J, (D.filter fun e => grp e = j).card) ≤ D.card := by
  classical
  rw [sum_fiber_card_eq]
  refine Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ => ?_)
  exact Finset.filter_subset _ _

/-- **`Halving.hsearch` 的形状**：被弃半区 `D` 有 `|D| ≤ m/2` 时，配额 1 搜索的输入总和 ≤ `m/2`。 -/
theorem quota1_inputs_le (grp : E → ι) (D : Finset E) (J : Finset ι) {m : ℕ}
    (hD : D.card ≤ m / 2) :
    (∑ j ∈ J, (D.filter fun e => grp e = j).card) ≤ m / 2 :=
  Nat.le_trans (sum_fiber_card_le_discarded grp D J) hD

end DLMST