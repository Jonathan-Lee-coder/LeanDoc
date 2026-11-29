import DLMST.SelInv
import DLMST.SelRecur

/-!
# 第 292 批：Lemma 3.3 的代价装配——主路径 + 配额 1 搜索

第 289 批给出层次序列 `lvl U n`（每次减半、`Halving` 成立、`log₂|U|` 层后为空），并把
`Halving.comparisons_main`／`tests_main` 实例化到它；第 291 批给出配额 1 搜索的账目实例。
本批把两者相加，得到 Lemma 3.3 的两个代价数字：

* `sel_comparisons_total`：主路径 `Σ c·|lvl U n| ≤ 2c|U|` 与搜索 `(2c)·Σ|输入| ≤ 2c|U|`
  （输入两两不交，`Halving.sum_card_disjoint_le`）相加 ≤ `4c|U|`。
* `sel_tests_total`：主路径 `≤ k(⌊log₂|U|⌋+1)` ＋ 搜索 `≤ k(⌊log₂|U|⌋+1)` = `2k(⌊log₂|U|⌋+1)`。
* `sel_tests_budget`：换成论文的实对数记号 `(2/log 2)·k·(log(|U|+1)+1)`（`Halving.tests_budget_real`）。
* `lemma33_counted`：两条合取的最终陈述。

**边界**：`tst` 是「每层成功测试数」的抽象（`htest` 即论文的「每层至多 `k` 次」），配额 1 搜索的
输入 `sz` 与「被弃半区」的对应只用到「`⊆ U` 且两两不交」；`[BFP+72]` 的中位选择本身、以及
「至多一个子调用配额 > 1」的调用树结构仍属算法装配（B1），本批只做求和。B2 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {E ι : Type*} [DecidableEq E] [DecidableEq ι] [LinearOrder E]

/-- **比较总量 ≤ `4c|U|`**：主路径 `2c|U|` ＋ 不交搜索输入 `2c|U|`。 -/
theorem sel_comparisons_total (U : Finset E) (c : ℝ) (hc : 0 ≤ c) (d : ℕ)
    (J : Finset ι) (sz : ι → Finset E)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (sz i) (sz j))
    (hsub : ∀ j ∈ J, sz j ⊆ U) :
    (Finset.sum (Finset.range d) fun n => c * ((lvl U n).card : ℝ)) +
        (2 * c) * ((Finset.sum J fun j => (sz j).card : ℕ) : ℝ) ≤ 4 * c * (U.card : ℝ) := by
  have h1 := lvl_comparisons U c hc d
  have h2 := quota1_searches_comparisons U J sz (c := c) hc hdisj hsub
  have hsum : 2 * c * (U.card : ℝ) + 2 * c * (U.card : ℝ) = 4 * c * (U.card : ℝ) := by ring
  linarith

/-- **测试总量 ≤ `2k(⌊log₂|U|⌋+1)`**：主路径每层至多 `k` 次、搜索至多 `k` 个。 -/
theorem sel_tests_total (U : Finset E) {k : ℕ} (tst : ℕ → ℕ) (d : ℕ)
    (J : Finset ι) (sz : ι → Finset E)
    (htest : ∀ n, tst n ≤ k) (hempty : ∀ n, (lvl U n).card = 0 → tst n = 0)
    (hJ : J.card ≤ k) (hsub : ∀ j ∈ J, sz j ⊆ U) :
    (Finset.sum (Finset.range d) fun n => tst n) +
        (Finset.sum J fun j => Nat.log 2 (sz j).card + 1) ≤ 2 * k * (Nat.log 2 U.card + 1) := by
  have h1 := lvl_tests U k tst htest hempty d
  have h2 := quota1_searches_tests U J sz hJ hsub
  have hnorm : k * (Nat.log 2 U.card + 1) + k * (Nat.log 2 U.card + 1)
      = 2 * k * (Nat.log 2 U.card + 1) := by ring
  rw [← hnorm]
  exact Nat.add_le_add h1 h2

/-- **测试总量（实常数版）**：`2k(⌊log₂|U|⌋+1) ≤ (2/log 2)·k·(log(|U|+1)+1)`，即论文的
`O(k log(|U|+1))`，绝对常数 `2/log 2`。 -/
theorem sel_tests_budget (U : Finset E) {k : ℕ} (tst : ℕ → ℕ) (d : ℕ)
    (J : Finset ι) (sz : ι → Finset E)
    (htest : ∀ n, tst n ≤ k) (hempty : ∀ n, (lvl U n).card = 0 → tst n = 0)
    (hJ : J.card ≤ k) (hsub : ∀ j ∈ J, sz j ⊆ U) :
    (((Finset.sum (Finset.range d) fun n => tst n) +
        (Finset.sum J fun j => Nat.log 2 (sz j).card + 1) : ℕ) : ℝ) ≤
      (2 / Real.log 2) * (k : ℝ) * (Real.log ((U.card : ℝ) + 1) + 1) := by
  have h1 : (((Finset.sum (Finset.range d) fun n => tst n) +
        (Finset.sum J fun j => Nat.log 2 (sz j).card + 1) : ℕ) : ℝ) ≤
      ((2 * k * (Nat.log 2 U.card + 1) : ℕ) : ℝ) := by
    exact_mod_cast sel_tests_total U tst d J sz htest hempty hJ hsub
  have h2 := tests_budget_real k U.card
  have hcast : ((2 * k * (Nat.log 2 U.card + 1) : ℕ) : ℝ)
      = 2 * (k : ℝ) * ((Nat.log 2 U.card : ℝ) + 1) := by
    push_cast
    ring
  linarith

/-- **Lemma 3.3 的代价（装配完成）**：比较 ≤ `4c|U|`，测试 ≤ `2k(⌊log₂|U|⌋+1)`。 -/
theorem lemma33_counted (U : Finset E) (c : ℝ) (hc : 0 ≤ c) (d : ℕ)
    {k : ℕ} (tst : ℕ → ℕ) (J : Finset ι) (sz : ι → Finset E)
    (htest : ∀ n, tst n ≤ k) (hempty : ∀ n, (lvl U n).card = 0 → tst n = 0)
    (hJ : J.card ≤ k)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (sz i) (sz j))
    (hsub : ∀ j ∈ J, sz j ⊆ U) :
    (Finset.sum (Finset.range d) fun n => c * ((lvl U n).card : ℝ)) +
        (2 * c) * ((Finset.sum J fun j => (sz j).card : ℕ) : ℝ) ≤ 4 * c * (U.card : ℝ) ∧
      (Finset.sum (Finset.range d) fun n => tst n) +
        (Finset.sum J fun j => Nat.log 2 (sz j).card + 1) ≤ 2 * k * (Nat.log 2 U.card + 1) :=
  ⟨sel_comparisons_total U c hc d J sz hdisj hsub,
    sel_tests_total U tst d J sz htest hempty hJ hsub⟩

end DLMST