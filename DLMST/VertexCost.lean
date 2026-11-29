import DLMST.SelCost
import DLMST.BatchComp

/-!
# 第 296 批：逐顶点的 Lemma 3.3 账目（`U` = 批内入射边）

第 292 批的 `sel_tests_budget`／`sel_comparisons_total` 对任意 `U` 成立；§3.3 在顶点 `v`
上运行选择时 `U` 就是 `v` 的**批内入射边**
`batchAt v = (B.filter src=·v) ∪ (B.filter dst=·v)`。本批把规模换成批内度：

* `batchAt`、`batchAt_subset`、`card_batchAt_le`（`|batchAt v| ≤ degIn v`）。
* **`vertex_tests_budget`**：总测试 `≤ (2/log 2)·k·(log(deg_v+1)+1)`——`sel_tests_budget`
  在 `|U| ≤ deg` 下把 `log(|U|+1)` 换成 `log(deg+1)`。
* **`vertex_comparisons_budget`**：总比较 `≤ 4c·deg_v`——`sel_comparisons_total` 同理。

**边界**：`j ∈ J` 的搜索输入与 `tst n` 的语义仍按第 289/292 批抽象（计数，非时间模型，
B2）；「顶点选择确实作用在 `batchAt v` 上」是 §3.3 的算法事实（B1）。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {V E ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq ι]
  [LinearOrder E]

/-- 顶点 `v` 的批内入射边集（端点纤维之并，环出现在两个纤维里）。 -/
def batchAt (src dst : E → V) (B : Finset E) (v : V) : Finset E :=
  (B.filter fun e => src e = v) ∪ (B.filter fun e => dst e = v)

theorem batchAt_subset (src dst : E → V) (B : Finset E) (v : V) :
    batchAt src dst B v ⊆ B := by
  intro e he
  rw [batchAt, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at he
  rcases he with ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact h

theorem card_batchAt_le (src dst : E → V) (B : Finset E) (v : V) :
    (batchAt src dst B v).card ≤ degIn src dst B v :=
  Finset.card_union_le _ _

/-- **逐顶点测试账目**：`U = batchAt v` 时总测试 `≤ (2/log 2)·k·(log(deg_v+1)+1)`。 -/
theorem vertex_tests_budget (src dst : E → V) (B : Finset E) (v : V) {k : ℕ}
    (tst : ℕ → ℕ) (d : ℕ) (J : Finset ι) (sz : ι → Finset E)
    (htest : ∀ n, tst n ≤ k)
    (hempty : ∀ n, (lvl (batchAt src dst B v) n).card = 0 → tst n = 0)
    (hJ : J.card ≤ k) (hsub : ∀ j ∈ J, sz j ⊆ batchAt src dst B v) :
    (((Finset.sum (Finset.range d) fun n => tst n) +
        (Finset.sum J fun j => Nat.log 2 (sz j).card + 1) : ℕ) : ℝ) ≤
      (2 / Real.log 2) * (k : ℝ) * (Real.log ((degIn src dst B v : ℝ) + 1) + 1) := by
  have h := sel_tests_budget (batchAt src dst B v) tst d J sz htest hempty hJ hsub
  have hcard : ((batchAt src dst B v).card : ℝ) ≤ (degIn src dst B v : ℝ) := by
    exact_mod_cast card_batchAt_le src dst B v
  have hlog : Real.log (((batchAt src dst B v).card : ℝ) + 1) ≤
      Real.log ((degIn src dst B v : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : (0 : ℝ) ≤ (2 / Real.log 2) * (k : ℝ) :=
    mul_nonneg (div_nonneg (by norm_num) hlog2.le) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hlog le_rfl) hcoef)

/-- **逐顶点比较账目**：`U = batchAt v` 时总比较 `≤ 4c·deg_v`。 -/
theorem vertex_comparisons_budget (src dst : E → V) (B : Finset E) (v : V) (c : ℝ)
    (hc : 0 ≤ c) (d : ℕ) (J : Finset ι) (sz : ι → Finset E)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (sz i) (sz j))
    (hsub : ∀ j ∈ J, sz j ⊆ batchAt src dst B v) :
    (Finset.sum (Finset.range d) fun n => c * ((lvl (batchAt src dst B v) n).card : ℝ)) +
        (2 * c) * ((Finset.sum J fun j => (sz j).card : ℕ) : ℝ) ≤
      4 * c * (degIn src dst B v : ℝ) := by
  have h := sel_comparisons_total (batchAt src dst B v) c hc d J sz hdisj hsub
  have hcard : ((batchAt src dst B v).card : ℝ) ≤ (degIn src dst B v : ℝ) := by
    exact_mod_cast card_batchAt_le src dst B v
  have h4 : 4 * c * ((batchAt src dst B v).card : ℝ) ≤ 4 * c * (degIn src dst B v : ℝ) :=
    mul_le_mul_of_nonneg_left hcard (mul_nonneg (by norm_num) hc)
  linarith

end DLMST