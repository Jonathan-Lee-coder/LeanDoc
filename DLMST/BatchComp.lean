import DLMST.Selection

/-!
# 第 295 批：批内比较总数 `≤ 8c|B|`

§3.2 的握手（`Selection.sum_degree`：`Σᵥ deg_B(v) = 2|B|`，环计两次）与第 292 批的
**单次调用**比较界（Lemma 3.3：`≤ 4c|U|`）合成**整批**的比较账目：

* `degIn src dst B v`：`v` 的批内度（`src` 纤维 + `dst` 纤维，环计两次）。
* `sum_degIn`：`Σᵥ degIn = 2|B|`——`sum_degree` 的记法版。
* **`batch_comparisons_le`**：若每个顶点的选择成本 `comp v ≤ 4c·degIn v`，则
  `Σᵥ comp v ≤ 8c|B|`——等于把 `sel_comparisons_total`（`4c|U|`）逐顶点代入后求和。

**边界**：`comp` 是逐顶点比较数的抽象；`comp ≤ 4c·|U_v| ≤ 4c·degIn v` 的代入在
第 296/300 批完成。仍只加**计数**（B2 无时间模型）；「批纤维 = 顶点的入射边集」属 B1。
-/

namespace DLMST

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- 顶点 `v` 的批内度：入射边按端点纤维计数，环计两次。 -/
def degIn (src dst : E → V) (B : Finset E) (v : V) : ℕ :=
  (B.filter fun e => src e = v).card + (B.filter fun e => dst e = v).card

/-- 握手记法版：`Σᵥ degIn = 2|B|`。 -/
theorem sum_degIn (src dst : E → V) (B : Finset E) :
    (∑ v : V, degIn src dst B v) = 2 * B.card :=
  sum_degree src dst B

/-- **批内比较总数**：每顶点成本 `≤ 4c·degIn`，整批 `≤ 8c|B|`。 -/
theorem batch_comparisons_le (src dst : E → V) (B : Finset E) (c : ℝ) (comp : V → ℝ)
    (hcomp : ∀ v, comp v ≤ 4 * c * (degIn src dst B v : ℝ)) :
    (∑ v : V, comp v) ≤ 8 * c * (B.card : ℝ) := by
  have hsum := sum_degIn src dst B
  have h1 : (∑ v : V, comp v) ≤ ∑ v : V, 4 * c * (degIn src dst B v : ℝ) :=
    Finset.sum_le_sum fun v _ => hcomp v
  have h2 : (∑ v : V, 4 * c * (degIn src dst B v : ℝ)) = 8 * c * (B.card : ℝ) := by
    rw [← Finset.mul_sum]
    have hcast : ((∑ v : V, degIn src dst B v : ℕ) : ℝ) = (2 * B.card : ℕ) := by
      rw [hsum]
    rw [← Nat.cast_sum]
    rw [hcast]
    push_cast
    ring
  exact h1.trans h2.le

end DLMST