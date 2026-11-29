import DLMST.SelBranch

/-!
# 第 299 批：分割两分支的规模递降与代表数分解

第 293 批的 `split_process` 给出两个分支的答案；要用它们做**递归**（或证明递归终止），
需要规模的严格递降：

* `card_repsOf_le`：`|reps U| ≤ |U|`（代表是过滤）。
* **`card_repsOf_eq_pass_add`**：`|reps U| = |reps L| + |reps(residual)|`——通过组与残余组
  的代表数相加，名次分解 `rank_eq_pass_add` 的整体形式。
* `card_lowerHalf_lt`：`0 < |U|` 时 `|L| = |U|/2 < |U|`——**分支 A 严格缩小**。
* `half_pos_of_guard`：分支 B 的守卫 `|reps L| < k < |reps U|` 蕴含 `1 ≤ |U|/2`
  （否则 `|U| ≤ 1`，由 `|reps U| ≤ |U|` 与守卫矛盾）。
* `residual_card_lt_of_half`／**`branchB_card_lt`**：分支 B 中 `|residual| < |U|`
  （`|residual| ≤ |U| − |U|/2 < |U|`）——残余也严格缩小。

**边界**：这是**规模**事实，供后续（抽象选择的终止/正确性）使用；中位枢轴理想化与
B1/B2 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {E ι : Type*} [DecidableEq E] [DecidableEq ι] [LinearOrder E] {grp : E → ι}
  {adm : E → Prop}

/-- 代表数是过滤基数：`|reps U| ≤ |U|`。 -/
theorem card_repsOf_le (U : Finset E) : (repsOf grp adm U).card ≤ U.card := by
  classical
  unfold repsOf
  exact Finset.card_filter_le _ _

/-- **代表数分解**：`|reps U| = |reps L| + |reps residual|`。 -/
theorem card_repsOf_eq_pass_add (U : Finset E) :
    (repsOf grp adm U).card
      = (repsOf grp adm (lowerHalf U)).card + (repsOf grp adm (residual grp adm U)).card := by
  classical
  have hdisj : Disjoint (repsOf grp adm (lowerHalf U)) (repsOf grp adm (residual grp adm U)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (mem_repsOf_residual.mp he2).2 (mem_repsOf_lowerHalf.mp he1).2
  have hunion : repsOf grp adm (lowerHalf U) ∪ repsOf grp adm (residual grp adm U)
      = repsOf grp adm U := by
    ext e
    constructor
    · intro he
      rw [Finset.mem_union] at he
      rcases he with h | h
      · exact (mem_repsOf_lowerHalf.mp h).1
      · exact (mem_repsOf_residual.mp h).1
    · intro he
      by_cases hL : e ∈ lowerHalf U
      · exact Finset.mem_union.mpr (Or.inl (mem_repsOf_lowerHalf.mpr ⟨he, hL⟩))
      · exact Finset.mem_union.mpr (Or.inr (mem_repsOf_residual.mpr ⟨he, hL⟩))
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- **分支 A 的严格缩小**：`|L| = |U|/2 < |U|`（`|U| > 0`）。 -/
theorem card_lowerHalf_lt {U : Finset E} (h : 0 < U.card) :
    (lowerHalf U).card < U.card := by
  rw [card_lowerHalf]
  exact Nat.div_lt_self h (by norm_num)

/-- **分支 B 守卫蕴含下半区非空**：`|reps L| < k < |reps U| ⟹ 1 ≤ |U|/2`。 -/
theorem half_pos_of_guard {U : Finset E} {k : ℕ}
    (hLk : (repsOf grp adm (lowerHalf U)).card < k)
    (hkU : k < (repsOf grp adm U).card) : 1 ≤ U.card / 2 := by
  by_contra h
  have hc2 : U.card < 2 := by
    have hlt : U.card / 2 < 1 := by omega
    have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mp hlt
    omega
  have hL0 : (lowerHalf U).card = 0 := by
    rw [card_lowerHalf]
    omega
  have hR0 : (repsOf grp adm (lowerHalf U)).card = 0 := by
    have hle := card_repsOf_le (grp := grp) (adm := adm) (lowerHalf U)
    omega
  have hrep := card_repsOf_le (grp := grp) (adm := adm) U
  omega

/-- **分支 B 的严格缩小**（下半区非空时）：`|residual| ≤ |U| − |U|/2 < |U|`。 -/
theorem residual_card_lt_of_half {U : Finset E} (hhalf : 1 ≤ U.card / 2) :
    (residual grp adm U).card < U.card := by
  have h1 := card_residual_le (grp := grp) (adm := adm) U
  omega

/-- **分支 B 的严格缩小**（守卫版）。 -/
theorem branchB_card_lt {U : Finset E} {k : ℕ}
    (hLk : (repsOf grp adm (lowerHalf U)).card < k)
    (hkU : k < (repsOf grp adm U).card) :
    (residual grp adm U).card < U.card :=
  residual_card_lt_of_half (half_pos_of_guard (grp := grp) (adm := adm) hLk hkU)

end DLMST