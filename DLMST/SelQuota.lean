import DLMST.SelParts
import DLMST.SelResidual

/-!
# 第 304 批：配额补偿与答案基数的递归一致

第 302 批给出分支 B 的 `|答案| = |reps L| + |残余答案|`；第 297 批给出
`|答案| = min k |reps|`。本批把两者接成**算术恒等式**，说明递归在基数上不丢失任何东西：

* `selAnswer_zero`：配额 0 的答案是空集（递归基例）。
* `selAnswer_mono`：`k ≤ k' ⟹ selAnswer U k ⊆ selAnswer U k'`。
* **`min_quota_split`**（自然数算术）：`a ≤ k ⟹ min k (a+b) = a + min (k−a) b`——
  配额被「通过的 `a` 个」抵扣后，剩余配额作用于剩余部分。
* **`answer_card_branchB`**：分支 B 中 `|答案| = |reps L| + min (k−|reps L|) |reps residual|`。
* **`min_consistent`**：`min k |reps U| = |reps L| + min (k−|reps L|) |reps residual|`
  （结合 `card_repsOf_eq_pass_add`）——两分支的基数账与整体账一致。
* `min_consistent_pass`（分支 A）：`min k |reps U| = min k |reps L|`。

**边界**：纯组合/算术；中位枢轴理想化与 B1/B2 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {E ι : Type*} [DecidableEq E] [DecidableEq ι] [LinearOrder E] {grp : E → ι}
  {adm : E → Prop}

/-- 配额 0 输出空集。 -/
theorem selAnswer_zero (U : Finset E) : selAnswer grp adm U 0 = ∅ := by
  have h : (selAnswer grp adm U 0).card = 0 := by
    rw [answer_card_eq_min]
    simp
  exact Finset.card_eq_zero.mp h

/-- 配额单调：`k ≤ k' ⟹ selAnswer U k ⊆ selAnswer U k'`。 -/
theorem selAnswer_mono {U : Finset E} {k k' : ℕ} (h : k ≤ k') :
    selAnswer grp adm U k ⊆ selAnswer grp adm U k' := by
  intro e he
  have ha := mem_answer.mp he
  exact mem_answer.mpr ⟨ha.1, Nat.lt_of_lt_of_le ha.2 h⟩

/-- **配额补偿（自然数算术）**：`a ≤ k ⟹ min k (a+b) = a + min (k−a) b`。 -/
theorem min_quota_split {a b k : ℕ} (h : a ≤ k) :
    min k (a + b) = a + min (k - a) b := by
  rcases Nat.le_total b (k - a) with hb | hb
  · have h1 : a + b ≤ k := by omega
    rw [Nat.min_eq_right h1, Nat.min_eq_right hb]
  · have h1 : k ≤ a + b := by omega
    have h2 : k - a ≤ b := hb
    rw [Nat.min_eq_left h1, Nat.min_eq_left h2]
    omega

/-- **分支 B 的答案基数**：`|答案| = |reps L| + min (k−|reps L|) |reps residual|`。 -/
theorem answer_card_branchB {U : Finset E} {k : ℕ}
    (hLk : (repsOf grp adm (lowerHalf U)).card < k) :
    (selAnswer grp adm U k).card
      = (repsOf grp adm (lowerHalf U)).card +
        min (k - (repsOf grp adm (lowerHalf U)).card)
          (repsOf grp adm (residual grp adm U)).card := by
  rw [answer_card_of_lt (grp := grp) (adm := adm) hLk,
    answer_card_eq_min (grp := grp) (adm := adm)
      (U := residual grp adm U)
      (k := k - (repsOf grp adm (lowerHalf U)).card)]

/-- **整体基数一致（分支 B）**：`min k |reps U|` 等于两部分的配额账。 -/
theorem min_consistent {U : Finset E} {k : ℕ}
    (hLk : (repsOf grp adm (lowerHalf U)).card < k) :
    min k (repsOf grp adm U).card
      = (repsOf grp adm (lowerHalf U)).card +
        min (k - (repsOf grp adm (lowerHalf U)).card)
          (repsOf grp adm (residual grp adm U)).card := by
  rw [card_repsOf_eq_pass_add (grp := grp) (adm := adm) U]
  exact min_quota_split hLk.le

/-- **整体基数一致（分支 A）**：`min k |reps U| = min k |reps L|`。 -/
theorem min_consistent_pass {U : Finset E} {k : ℕ}
    (hk : k ≤ (repsOf grp adm (lowerHalf U)).card) :
    min k (repsOf grp adm U).card = min k (repsOf grp adm (lowerHalf U)).card := by
  rw [card_repsOf_eq_pass_add (grp := grp) (adm := adm) U]
  rw [Nat.min_eq_left (hk.trans (Nat.le_add_right _ _)), Nat.min_eq_left hk]

end DLMST