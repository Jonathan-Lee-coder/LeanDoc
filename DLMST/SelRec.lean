import DLMST.SelResidual

/-!
# 第 301 批：抽象选择过程的**总函数**——燃料递归 `selRec` 与正确性

第 293 批的 `split_dichotomy` 只给「答案满足哪条分支」。本批把它变成**真正的递归函数**
（燃料版，结构递归于燃料）：

* `selRec grp adm n U k`：燃料 `n`。
  - 代表不足 `k`（`|reps U| ≤ k`）→ 直接输出 `reps U`；
  - 否则若 `k ≤ |reps L|` → 递归到 `L`（配额不变）；
  - 否则 → `reps L ∪ selRec (residual) (k − |reps L|)`。
* `repsOf_empty`。
* **`selRec_eq_selAnswer`**：`|U| ≤ n` 时 `selRec n U k = selAnswer U k`——
  两分支的规模递降（第 299 批）保证第 `n` 层燃料足够；基例用
  `answer_eq_repsOf_of_card_le`，分支 A 用 `selAnswer_eq_of_pass`（第 293 批），
  分支 B 用 `selAnswer_of_lt`（第 293 批）。
* `selRec_card`：燃料取 `|U|` 的推论。

**边界**：`selRec` 仍是 `noncomputable`（经典选择），且不做中位查找与真实数据结构的
代价核算（B1/B2）；这是「抽象选择过程是总函数且语义正确」的机检，不是可执行实现。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {E ι : Type*} [DecidableEq E] [DecidableEq ι] [LinearOrder E]

/-- **燃料版选择过程**：按第 293 批的两分支递归，燃料只用来保证停机。 -/
noncomputable def selRec (grp : E → ι) (adm : E → Prop) : ℕ → Finset E → ℕ → Finset E
  | 0, U, _ => repsOf grp adm U
  | n + 1, U, k =>
      if _h : (repsOf grp adm U).card ≤ k then repsOf grp adm U
      else if _h2 : k ≤ (repsOf grp adm (lowerHalf U)).card then
        selRec grp adm n (lowerHalf U) k
      else
        repsOf grp adm (lowerHalf U) ∪
          selRec grp adm n (residual grp adm U)
            (k - (repsOf grp adm (lowerHalf U)).card)

/-- 空集没有代表。 -/
theorem repsOf_empty (grp : E → ι) (adm : E → Prop) :
    repsOf grp adm (∅ : Finset E) = ∅ := by
  classical
  ext e
  rw [mem_repsOf]
  simp [IsRep]

/-- **正确性**：燃料 `≥ |U|` 时 `selRec` 等于 `selAnswer`。 -/
theorem selRec_eq_selAnswer (grp : E → ι) (adm : E → Prop) :
    ∀ (n : ℕ) {U : Finset E} {k : ℕ}, U.card ≤ n →
      selRec grp adm n U k = selAnswer grp adm U k
  | 0, U, k, hn => by
      have hU : U = ∅ := Finset.card_eq_zero.mp (by omega)
      have hunf : selRec grp adm 0 U k = repsOf grp adm U := rfl
      subst hU
      rw [hunf, repsOf_empty]
      have hsub : selAnswer grp adm (∅ : Finset E) k ⊆ (∅ : Finset E) := by
        intro e he
        exact absurd (mem_answer.mp he).1 (by simp [IsRep])
      rw [Finset.subset_empty.mp hsub]
  | n + 1, U, k, hn => by
      by_cases h : (repsOf grp adm U).card ≤ k
      · have hunf : selRec grp adm (n + 1) U k = repsOf grp adm U := by
          rw [selRec, dite_eq_left h]
        rw [hunf, answer_eq_repsOf_of_card_le h]
      · have hkU : k < (repsOf grp adm U).card := Nat.not_le.mp h
        have hpos : 0 < U.card := by
          have := card_repsOf_le (grp := grp) (adm := adm) U
          omega
        by_cases h2 : k ≤ (repsOf grp adm (lowerHalf U)).card
        · have hunf : selRec grp adm (n + 1) U k = selRec grp adm n (lowerHalf U) k := by
            rw [selRec, dite_eq_right h, dite_eq_left h2]
          have hLcard : (lowerHalf U).card ≤ n := by
            have := card_lowerHalf_lt (U := U) hpos
            omega
          rw [hunf, selRec_eq_selAnswer grp adm n hLcard, selAnswer_eq_of_pass h2]
        · have hunf : selRec grp adm (n + 1) U k
              = repsOf grp adm (lowerHalf U) ∪
                selRec grp adm n (residual grp adm U)
                  (k - (repsOf grp adm (lowerHalf U)).card) := by
            rw [selRec, dite_eq_right h, dite_eq_right h2]
          have hLk : (repsOf grp adm (lowerHalf U)).card < k := Nat.not_le.mp h2
          have hRcard : (residual grp adm U).card ≤ n := by
            have := branchB_card_lt (grp := grp) (adm := adm) (U := U) hLk hkU
            omega
          rw [hunf, selRec_eq_selAnswer grp adm n hRcard, selAnswer_of_lt hLk]

/-- 燃料取 `|U|` 即正确。 -/
theorem selRec_card (grp : E → ι) (adm : E → Prop) (U : Finset E) (k : ℕ) :
    selRec grp adm U.card U k = selAnswer grp adm U k :=
  selRec_eq_selAnswer grp adm U.card le_rfl

end DLMST