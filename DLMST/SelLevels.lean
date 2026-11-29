import DLMST.SelRecur

/-!
# 第 303 批：层序的包含、单调与减半

`SelRecur` 有 `lvl_subset`（相邻层）与 `card_lvl`（`|lvl U n| = |U|/2^n`）。本批补齐
层级序列的**序结构**（此前只在 `halving_lvl` 内部用到）：

* `lvl_subset_U`：`lvl U n ⊆ U`；`lvl_mono`：`n ≤ m ⟹ lvl U m ⊆ lvl U n`。
* `lvl_card_le`：`|lvl U n| ≤ |U|`。
* `lvl_card_succ_le`：`|lvl U (n+1)| ≤ |lvl U n| / 2`（逐步减半的显式形式）。
* `lvl_eq_empty_of_pow`：`2^n > |U| ⟹ lvl U n = ∅`（不经过 `Nat.log` 的停机判据）。
* `lvl_nonempty_iff`：`lvl U n` 非空 ⟺ `2^n ≤ |U|`。

**边界**：纯计数/包含事实；理想分割与 B1/B2 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {E : Type*} [LinearOrder E]

/-- 每一层都在原集合内。 -/
theorem lvl_subset_U (U : Finset E) : ∀ n : ℕ, lvl U n ⊆ U
  | 0 => Finset.Subset.refl _
  | n + 1 => (lvl_subset U n).trans (lvl_subset_U U n)

/-- **层序单调**：`n ≤ m ⟹ lvl U m ⊆ lvl U n`。 -/
theorem lvl_mono {U : Finset E} {n m : ℕ} (h : n ≤ m) : lvl U m ⊆ lvl U n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
      have hstep : lvl U (n + (d + 1)) ⊆ lvl U (n + d) := by
        rw [Nat.add_succ]
        exact lvl_subset U (n + d)
      exact hstep.trans (ih (Nat.le_add_right n d))

/-- 层大小不超过原大小。 -/
theorem lvl_card_le (U : Finset E) (n : ℕ) : (lvl U n).card ≤ U.card :=
  Finset.card_le_card (lvl_subset_U U n)

/-- 逐层减半（显式不等式形式）。 -/
theorem lvl_card_succ_le (U : Finset E) (n : ℕ) :
    (lvl U (n + 1)).card ≤ (lvl U n).card / 2 := by
  rw [card_lvl U (n + 1), card_lvl U n, Nat.div_div_eq_div_mul, pow_succ]

/-- **停机判据（幂形式）**：`2^n > |U| ⟹ lvl U n = ∅`。 -/
theorem lvl_eq_empty_of_pow {U : Finset E} {n : ℕ} (h : U.card < 2 ^ n) :
    lvl U n = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [card_lvl]
  exact Nat.div_eq_of_lt h

/-- **层级非空 ⟺ `2^n ≤ |U|`**。 -/
theorem lvl_nonempty_iff {U : Finset E} {n : ℕ} :
    (lvl U n).Nonempty ↔ 2 ^ n ≤ U.card := by
  rw [← Finset.card_pos, card_lvl]
  constructor
  · intro hpos
    by_contra h
    have hlt : U.card < 2 ^ n := Nat.lt_of_not_le h
    rw [Nat.div_eq_of_lt hlt] at hpos
    exact Nat.lt_irrefl 0 hpos
  · intro hle
    exact Nat.div_pos hle (pow_pos (by norm_num) n)

end DLMST