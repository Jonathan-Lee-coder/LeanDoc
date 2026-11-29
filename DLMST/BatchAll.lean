import DLMST.BatchSum
import DLMST.VertexCost

/-!
# 第 300 批：单批 §3.3 账目主定理

把前三批的接口拼成一段批处理账目：

* 顶点 `v` 的比较成本 `comp v ≤ 4c·deg_v`（第 296 批 `vertex_comparisons_budget` 的形状）⟹
  `Σ comp ≤ 8c|B|`（第 295 批）。
* 顶点 `v` 的测试成本 `tst v ≤ (2/log 2)·k·(log(deg_v+1)+1)`（第 296 批
  `vertex_tests_budget` 的形状）⟹ `Σ tst ≤ (6/log 2)·k·√(2n|B|)`（第 294 批
  `lemma33_batch_sqrt`，`n ≤ 2|B|`）。

**边界**：`comp`／`tst` 是逐顶点的抽象计数，其「就是 §3.3 的运行选择」属 B1 装配；
B2 无时间模型不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {V E ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq ι]
  [LinearOrder E]

/-- **单批账目**：比较 `≤ 8c|B|`，测试 `≤ (6/log 2)·k·√(2n|B|)`。 -/
theorem batch_counted (src dst : E → V) (B : Finset E) (c : ℝ)
    (comp : V → ℝ) (hcomp : ∀ v, comp v ≤ 4 * c * (degIn src dst B v : ℝ))
    {k : ℕ} (tst : V → ℝ)
    (htst : ∀ v, tst v ≤ (2 / Real.log 2) * (k : ℝ) *
      (Real.log ((degIn src dst B v : ℝ) + 1) + 1))
    (hn : Fintype.card V ≤ 2 * B.card) :
    (∑ v : V, comp v) ≤ 8 * c * (B.card : ℝ) ∧
      (∑ v : V, tst v) ≤ (6 / Real.log 2) * (k : ℝ) *
        Real.sqrt ((Fintype.card V : ℝ) * ((2 * B.card : ℕ) : ℝ)) := by
  have hc1 : (∑ v : V, comp v) ≤ 8 * c * (B.card : ℝ) :=
    batch_comparisons_le src dst B c comp hcomp
  have h1 : (∑ v : V, tst v)
      ≤ ∑ v : V, (2 / Real.log 2) * (k : ℝ) *
          (Real.log ((degIn src dst B v : ℝ) + 1) + 1) :=
    Finset.sum_le_sum fun v _ => htst v
  have hdeg : (∑ v : V, (degIn src dst B v : ℝ)) = ((2 * B.card : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, sum_degIn]
  have h2 := lemma33_batch_sqrt (degIn src dst B) k (2 * B.card) hdeg hn
  exact ⟨hc1, h1.trans h2⟩

end DLMST