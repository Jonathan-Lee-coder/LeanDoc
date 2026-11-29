import DLMST.SelCost
import DLMST.Selection

/-!
# 第 294 批：Lemma 3.3 到 §3.2 批处理预算的最后一环

`Selection.lean` 的 §3.2 把逐顶点的「组数 × log(度+1)」经 Cauchy–Schwarz 加总为
`2k√(n·D)`；第 292 批给出**逐顶点**的 Lemma 3.3 实常数成本 `(2/log 2)·k·(log(d+1)+1)`。
本批把两者接起来：

* `sum_log_add_one_le`：`Σ_v log(d_v+1) ≤ 2√(n·Σd_v)`——`Selection.test_budget` 在 `k = 1` 的实例。
* `lemma33_batch_budget`：逐顶点成本求和
  `Σ_v (2/log 2)·k·(log(d_v+1)+1) ≤ (2/log 2)·k·(2√(n·Σd_v) + n)`——
  `+n` 就是 `⌊log₂u⌋+1` 里那个 `1` 的代价。
* `lemma33_batch_sqrt`：若 `n ≤ D = Σd_v`，`+n ≤ √(nD)`，于是
  `≤ (6/log 2)·k·√(n·D)`——论文 `O(k√(nD))` 的显式常数版。
* `batch_tests_le`：取 `k = r²`、`D = 2|B|`（握手：批内总度 = `2|B|`），
  `≤ (6/log 2)·r²·√(2n|B|)`，即 §3.2 显示式的 `O(r²√(n|B|))`，绝对常数 `6√2/log 2`。

**边界**：`2|B|` 是握手恒等式（`Selection.sum_degree` 已机检其组合内容），但「批内的度
`d_v` 恰是第 292 批成本的参数」仍属装配（B1：批 ↔ 顶点的邻域类）；B2 不变——这里只是把
**计数**相加，没有时间模型。`n ≤ D` 在批覆盖每个顶点时成立（每顶点至少一条边）。
-/

namespace DLMST

set_option linter.unusedSectionVars false

/-- **对数和的 Cauchy–Schwarz 界**：`Σ_v log(d_v+1) ≤ 2√(n·Σd_v)`（`test_budget` 的 `k = 1`）。 -/
theorem sum_log_add_one_le {α : Type*} [Fintype α] (d : α → ℕ) :
    (∑ v : α, Real.log ((d v : ℝ) + 1))
      ≤ 2 * Real.sqrt ((Fintype.card α : ℝ) * ∑ v : α, (d v : ℝ)) := by
  have := test_budget d 1
  simpa using this

/-- **Lemma 3.3 的逐顶点成本求和**：`(2/log 2)·k·(2√(n·D) + n)`。 -/
theorem lemma33_batch_budget {α : Type*} [Fintype α] (d : α → ℕ) (k : ℕ) :
    (∑ v : α, (2 / Real.log 2) * (k : ℝ) * (Real.log ((d v : ℝ) + 1) + 1))
      ≤ (2 / Real.log 2) * (k : ℝ) *
          (2 * Real.sqrt ((Fintype.card α : ℝ) * ∑ v : α, (d v : ℝ)) + Fintype.card α) := by
  have h20 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : (0 : ℝ) ≤ (2 / Real.log 2) * (k : ℝ) :=
    mul_nonneg (by positivity) (Nat.cast_nonneg _)
  have hA : (∑ v : α, (2 / Real.log 2) * (k : ℝ) * (Real.log ((d v : ℝ) + 1) + 1))
      = (2 / Real.log 2) * (k : ℝ) * (∑ v : α, (Real.log ((d v : ℝ) + 1) + 1)) := by
    rw [Finset.mul_sum]
  have hB : (∑ v : α, (Real.log ((d v : ℝ) + 1) + 1))
      = (∑ v : α, Real.log ((d v : ℝ) + 1)) + (Fintype.card α : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hlog := sum_log_add_one_le d
  calc (∑ v : α, (2 / Real.log 2) * (k : ℝ) * (Real.log ((d v : ℝ) + 1) + 1))
      = (2 / Real.log 2) * (k : ℝ) * (∑ v : α, (Real.log ((d v : ℝ) + 1) + 1)) := hA
    _ = (2 / Real.log 2) * (k : ℝ) *
          ((∑ v : α, Real.log ((d v : ℝ) + 1)) + (Fintype.card α : ℝ)) := by rw [hB]
    _ ≤ (2 / Real.log 2) * (k : ℝ) *
          (2 * Real.sqrt ((Fintype.card α : ℝ) * ∑ v : α, (d v : ℝ)) + Fintype.card α) :=
        mul_le_mul_of_nonneg_left (add_le_add hlog le_rfl) hcoef

/-- **批处理预算**：`n ≤ Σd_v = D` 时，`+n` 被 `√(nD)` 吸收，得 `(6/log 2)·k·√(nD)`。 -/
theorem lemma33_batch_sqrt {α : Type*} [Fintype α] (d : α → ℕ) (k D : ℕ)
    (hdeg : ∑ v : α, (d v : ℝ) = (D : ℝ)) (hn : Fintype.card α ≤ D) :
    (∑ v : α, (2 / Real.log 2) * (k : ℝ) * (Real.log ((d v : ℝ) + 1) + 1))
      ≤ (6 / Real.log 2) * (k : ℝ) * Real.sqrt ((Fintype.card α : ℝ) * (D : ℝ)) := by
  have hbase := lemma33_batch_budget d k
  rw [hdeg] at hbase
  have hcoef : (0 : ℝ) ≤ (2 / Real.log 2) * (k : ℝ) :=
    mul_nonneg (by positivity) (Nat.cast_nonneg _)
  have hn' : (Fintype.card α : ℝ) ≤ (D : ℝ) := by exact_mod_cast hn
  have hnn : (Fintype.card α : ℝ) ≤ Real.sqrt ((Fintype.card α : ℝ) * (D : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    nlinarith
  have hstep : 2 * Real.sqrt ((Fintype.card α : ℝ) * (D : ℝ)) + (Fintype.card α : ℝ)
      ≤ 3 * Real.sqrt ((Fintype.card α : ℝ) * (D : ℝ)) := by linarith
  calc (∑ v : α, (2 / Real.log 2) * (k : ℝ) * (Real.log ((d v : ℝ) + 1) + 1))
      ≤ (2 / Real.log 2) * (k : ℝ) *
          (2 * Real.sqrt ((Fintype.card α : ℝ) * (D : ℝ)) + (Fintype.card α : ℝ)) := hbase
    _ ≤ (2 / Real.log 2) * (k : ℝ) *
          (3 * Real.sqrt ((Fintype.card α : ℝ) * (D : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep hcoef
    _ = (6 / Real.log 2) * (k : ℝ) * Real.sqrt ((Fintype.card α : ℝ) * (D : ℝ)) := by ring

/-- **§3.2 的批处理预算（论文参数）**：配额 `k = r²`、批内总度 `D = 2|B|`（握手），
逐顶点 Lemma 3.3 成本之和 `≤ (6/log 2)·r²·√(2n|B|)`——论文显示的 `O(r²√(n|B|))`，
绝对常数 `6√2/log 2`。 -/
theorem batch_tests_le {α : Type*} [Fintype α] (d : α → ℕ) (r B : ℕ)
    (hdeg : ∑ v : α, (d v : ℝ) = ((2 * B : ℕ) : ℝ)) (hn : Fintype.card α ≤ 2 * B) :
    (∑ v : α, (2 / Real.log 2) * ((r * r : ℕ) : ℝ) * (Real.log ((d v : ℝ) + 1) + 1))
      ≤ (6 / Real.log 2) * ((r * r : ℕ) : ℝ) *
          Real.sqrt ((Fintype.card α : ℝ) * ((2 * B : ℕ) : ℝ)) :=
  lemma33_batch_sqrt d (r * r) (2 * B) hdeg hn

end DLMST