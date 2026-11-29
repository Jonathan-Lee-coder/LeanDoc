import DLMST.SelRank
import DLMST.SelBranch

/-!
# 第 302 批：两分支答案的集合结构

第 293 批给出分支 B 的答案 `reps L ∪ selAnswer residual (k−|reps L|)`；本批把它的
**零件**看清（供逐层账目与「不丢答案」复用）：

* `disjoint_repsOf_lowerHalf_residual`：下半区代表与残余代表不交。
* `answer_residual_subset_sdiff`：残余答案 ⊆ `U \ L`。
* **`answer_inter_lowerHalf_of_lt`**（分支 B）：`selAnswer U k ∩ L = reps L`——
  递归带上半区输出的代表恰是「通过的组」。
* `answer_mem_of_lt`：分支 B 中 `e` 在答案 ⟺ `e ∈ reps L` 或 `e` 在残余答案中。
* **`answer_card_of_lt`**：分支 B 的答案大小 `= |reps L| + |残余答案|`。
* `answer_mem_iff_of_pass`／`answer_card_eq_of_pass`（分支 A）：答案即下半区答案，
  大小不变。

**边界**：纯集合/计数事实；中位枢轴理想化与 B1/B2 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {E ι : Type*} [DecidableEq E] [DecidableEq ι] [LinearOrder E] {grp : E → ι}
  {adm : E → Prop}

/-- 下半区代表与残余代表不交。 -/
theorem disjoint_repsOf_lowerHalf_residual (U : Finset E) :
    Disjoint (repsOf grp adm (lowerHalf U)) (repsOf grp adm (residual grp adm U)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  exact (mem_repsOf_residual.mp he2).2 (mem_repsOf_lowerHalf.mp he1).2

/-- 残余答案落在被弃半区：`⊆ U \ L`。 -/
theorem answer_residual_subset_sdiff {U : Finset E} {k' : ℕ} :
    selAnswer grp adm (residual grp adm U) k' ⊆ U \ lowerHalf U := by
  intro e he
  have heR := answer_subset_reps (grp := grp) (adm := adm)
    (residual grp adm U) k' he
  have h1 := (mem_repsOf_residual.mp heR).1
  have h2 := (mem_repsOf_residual.mp heR).2
  exact Finset.mem_sdiff.mpr ⟨(mem_repsOf.mp h1).1, h2⟩

/-- **分支 B 的答案零件**：`e` 在答案 ⟺ `e ∈ reps L` 或在残余答案中。 -/
theorem answer_mem_of_lt {U : Finset E} {k : ℕ}
    (hLk : (repsOf grp adm (lowerHalf U)).card < k) {e : E} :
    e ∈ selAnswer grp adm U k ↔
      e ∈ repsOf grp adm (lowerHalf U) ∨
        e ∈ selAnswer grp adm (residual grp adm U)
          (k - (repsOf grp adm (lowerHalf U)).card) := by
  rw [selAnswer_of_lt hLk, Finset.mem_union]

/-- **分支 B：答案 ∩ 下半区 = 通过的组**。 -/
theorem answer_inter_lowerHalf_of_lt {U : Finset E} {k : ℕ}
    (hLk : (repsOf grp adm (lowerHalf U)).card < k) :
    selAnswer grp adm U k ∩ lowerHalf U = repsOf grp adm (lowerHalf U) := by
  ext e
  rw [Finset.mem_inter, answer_mem_of_lt hLk]
  constructor
  · rintro ⟨h | h, heL⟩
    · exact h
    · exact absurd heL (Finset.mem_sdiff.mp (answer_residual_subset_sdiff h)).2
  · intro he
    exact ⟨Or.inl he, (mem_repsOf_lowerHalf.mp he).2⟩

/-- **分支 B 的答案大小**：`|答案| = |reps L| + |残余答案|`。 -/
theorem answer_card_of_lt {U : Finset E} {k : ℕ}
    (hLk : (repsOf grp adm (lowerHalf U)).card < k) :
    (selAnswer grp adm U k).card
      = (repsOf grp adm (lowerHalf U)).card +
        (selAnswer grp adm (residual grp adm U)
          (k - (repsOf grp adm (lowerHalf U)).card)).card := by
  rw [selAnswer_of_lt hLk]
  have hdisj : Disjoint (repsOf grp adm (lowerHalf U))
      (selAnswer grp adm (residual grp adm U)
        (k - (repsOf grp adm (lowerHalf U)).card)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_sdiff.mp (answer_residual_subset_sdiff he2)).2
      (mem_repsOf_lowerHalf.mp he1).2
  rw [Finset.card_union_of_disjoint hdisj]

/-- 分支 A：答案逐点相同。 -/
theorem answer_mem_iff_of_pass {U : Finset E} {k : ℕ}
    (hk : k ≤ (repsOf grp adm (lowerHalf U)).card) {e : E} :
    e ∈ selAnswer grp adm U k ↔ e ∈ selAnswer grp adm (lowerHalf U) k := by
  rw [selAnswer_eq_of_pass hk]

/-- 分支 A：答案大小不变。 -/
theorem answer_card_eq_of_pass {U : Finset E} {k : ℕ}
    (hk : k ≤ (repsOf grp adm (lowerHalf U)).card) :
    (selAnswer grp adm U k).card = (selAnswer grp adm (lowerHalf U) k).card := by
  rw [selAnswer_eq_of_pass hk]

end DLMST