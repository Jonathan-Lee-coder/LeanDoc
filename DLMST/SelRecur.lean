import DLMST.SelSplit
import DLMST.Halving

/-!
# 第 289 批：真实层级序列与「`⌈m/2⌉` 搜索」版的 `4c·m` 比较界

第 288 批给出了具体下半区 `lowerHalf`。本批把它迭代成**真实的层级序列**，并把 `Halving` 的
抽象 `hdeep : deep m ≤ m/2` 换成一等式，同时补上论文「配额 1 搜索只占被弃半区」所允许的
**上取整**版本：

* `lvl U n`：反复取下半区（`lvl U 0 = U`，`lvl U (n+1) = lowerHalf (lvl U n)`）；
* `card_lvl`：`|lvl U n| = |U| / 2^n`——精确到整除；
* `halving_lvl`：层级基数是 `Halving`（`hdeep` 由等式给出）；
* `lvl_eq_empty`：`n > log₂|U|` 之后层级为空（真正终止）；
* `lvl_comparisons`：逐层 `c·m_n` 之和 `≤ 2c|U|`（`comparisons_main` 的实例）；
* `lvl_tests`：逐层成功测试 ≤ `k` 时总数 ≤ `k·(log₂|U| + 1)`（`tests_main` 的实例）；
* `search_inputs_le`：第 `n` 层配额 1 搜索输入总和 ≤ `|lvl U n| - |lvl U n|/2`；
* `comparisons_le_four`：**搜索输入 ≤ `m - m/2`（上取整）** 时总比较仍 `≤ 4c·m`——比
  `Halving.lemma33_comparisons` 的 `hsearch ≤ m/2` 更弱，足以覆盖奇数的被弃半区；
* `sel_cost`：`deep m = m/2`、`search` 任意的具体代价推论。

**诚实边界**：`lowerHalf` 是理想分割；`[BFP+72]` 的线性时间中位选择（B2 的代价模型）仍未
形式化。`comparisons_le_four` 只补了取整这一步，不改变「`O(m)` 每层」的结论。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {E ι : Type*} [LinearOrder E]

/-- **层级序列**：反复取下半区。 -/
noncomputable def lvl (U : Finset E) : ℕ → Finset E
  | 0 => U
  | n + 1 => lowerHalf (lvl U n)

theorem lvl_zero (U : Finset E) : lvl U 0 = U := rfl

theorem lvl_succ (U : Finset E) (n : ℕ) : lvl U (n + 1) = lowerHalf (lvl U n) := rfl

/-- 层级递减。 -/
theorem lvl_subset (U : Finset E) (n : ℕ) : lvl U (n + 1) ⊆ lvl U n :=
  lowerHalf_subset _

/-- **层级规模的精确公式**：`|lvl U n| = |U| / 2^n`。 -/
theorem card_lvl (U : Finset E) : ∀ n : ℕ, (lvl U n).card = U.card / 2 ^ n := by
  intro n
  induction n with
  | zero => simp [lvl]
  | succ n ih =>
      show (lowerHalf (lvl U n)).card = U.card / 2 ^ (n + 1)
      rw [card_lowerHalf, ih, Nat.div_div_eq_div_mul, ← pow_succ]

/-- **`Halving` 由构造成立**（`hdeep` 不再抽象）。 -/
theorem halving_lvl (U : Finset E) : Halving (fun n => (lvl U n).card) U.card := by
  refine ⟨?_, fun n => ?_⟩
  · show (lvl U 0).card ≤ U.card
    simp [lvl]
  · show (lvl U (n + 1)).card ≤ (lvl U n).card / 2
    rw [card_lvl U (n + 1), card_lvl U n, Nat.div_div_eq_div_mul, pow_succ]

/-- **真正终止**：`n > log₂|U|` 之后层级为空。 -/
theorem lvl_eq_empty (U : Finset E) {n : ℕ} (h : Nat.log 2 U.card < n) : lvl U n = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [card_lvl]
  exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt (by norm_num) h)

/-- **逐层比较线性**：`Σ_{n<d} c·|lvl U n| ≤ 2c|U|`。 -/
theorem lvl_comparisons (U : Finset E) (c : ℝ) (hc : 0 ≤ c) (d : ℕ) :
    (∑ n ∈ Finset.range d, c * ((lvl U n).card : ℝ)) ≤ 2 * c * (U.card : ℝ) :=
  comparisons_main c hc (halving_lvl U) d

/-- **逐层测试计数**：每层成功测试 ≤ `k` 且空层为零时，总数 ≤ `k·(log₂|U| + 1)`。 -/
theorem lvl_tests (U : Finset E) (k : ℕ) (tst : ℕ → ℕ) (htest : ∀ n, tst n ≤ k)
    (hempty : ∀ n, (lvl U n).card = 0 → tst n = 0) (d : ℕ) :
    (∑ n ∈ Finset.range d, tst n) ≤ k * (Nat.log 2 U.card + 1) :=
  tests_main k U.card (fun n => (lvl U n).card) tst (halving_lvl U) htest hempty d

/-- **第 `n` 层的搜索输入 ≤ 被弃半区**（纤维互不相交，`SelDisjoint` 的实例）。 -/
theorem search_inputs_le (U : Finset E) (grp : E → ι) (J : ℕ → Finset ι) (n : ℕ) :
    (∑ j ∈ J n,
        ((lvl U n \ lvl U (n + 1)).filter (fun e => grp e = j)).card)
      ≤ (lvl U n).card - (lvl U n).card / 2 := by
  refine (sum_fiber_card_le_discarded grp (lvl U n \ lvl U (n + 1)) (J n)).trans ?_
  rw [lvl_succ U n, Finset.card_sdiff_of_subset (lowerHalf_subset (lvl U n)), card_lowerHalf]

/-- **上取整版比较界**：`hsearch : search m ≤ m - m/2`（即 `≤ ⌈m/2⌉`）时仍 `T m ≤ 4c·m`。
证明用强归纳：`4c⌊m/2⌋ + 2c⌈m/2⌉ + cm ≤ 4cm`，奇数时严格。 -/
theorem comparisons_le_four (T : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (deep search : ℕ → ℕ) (hdeep : ∀ m, deep m ≤ m / 2)
    (hsearch : ∀ m, search m ≤ m - m / 2)
    (hT0 : T 0 ≤ 0)
    (hrec : ∀ m, T m ≤ T (deep m) + (2 * c) * (search m : ℝ) + c * m) :
    ∀ m, T m ≤ 4 * c * m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0
      simpa using hT0
    · have hdm : deep m < m :=
        lt_of_le_of_lt (hdeep m) (Nat.div_lt_self hm (by norm_num))
      have h1 := ih (deep m) hdm
      have hdeep' : ((deep m : ℕ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hdeep m
      have hse : ((search m : ℕ) : ℝ) ≤ (m : ℝ) - ((m / 2 : ℕ) : ℝ) := by
        have hcast : ((m - m / 2 : ℕ) : ℝ) = (m : ℝ) - ((m / 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (Nat.div_le_self m 2)]
        rw [← hcast]
        exact_mod_cast hsearch m
      have ha2 : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
        have h := Nat.mul_div_le m 2
        exact_mod_cast h
      have hc4 : (0 : ℝ) ≤ 4 * c := by linarith
      have hc2 : (0 : ℝ) ≤ 2 * c := by linarith
      calc T m ≤ T (deep m) + (2 * c) * (search m : ℝ) + c * m := hrec m
        _ ≤ 4 * c * ((m / 2 : ℕ) : ℝ) +
              (2 * c) * ((m : ℝ) - ((m / 2 : ℕ) : ℝ)) + c * m := by
            have h2 : T (deep m) ≤ 4 * c * ((m / 2 : ℕ) : ℝ) :=
              h1.trans (mul_le_mul_of_nonneg_left hdeep' hc4)
            have h3 : (2 * c) * (search m : ℝ) ≤
                (2 * c) * ((m : ℝ) - ((m / 2 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hse hc2
            linarith
        _ ≤ 4 * c * m := by
            have hkey : 4 * c * ((m / 2 : ℕ) : ℝ) +
                (2 * c) * ((m : ℝ) - ((m / 2 : ℕ) : ℝ)) + c * m
                = 3 * c * (m : ℝ) + c * (2 * ((m / 2 : ℕ) : ℝ)) := by ring
            rw [hkey]
            have hle : c * (2 * ((m / 2 : ℕ) : ℝ)) ≤ c * (m : ℝ) :=
              mul_le_mul_of_nonneg_left ha2 hc
            linarith

/-- **具体分割的代价**：`deep m = m/2`，搜索输入满足上取整界时，总比较 ≤ `4c·m`。 -/
theorem sel_cost (T : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (search : ℕ → ℕ)
    (hsearch : ∀ m, search m ≤ m - m / 2)
    (hT0 : T 0 ≤ 0)
    (hrec : ∀ m, T m ≤ T (m / 2) + (2 * c) * (search m : ℝ) + c * m) :
    ∀ m, T m ≤ 4 * c * m :=
  comparisons_le_four T c hc (fun m => m / 2) search (fun _ => le_rfl) hsearch hT0 hrec

end DLMST