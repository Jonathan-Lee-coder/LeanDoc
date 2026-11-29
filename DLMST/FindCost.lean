import DLMST.UFAcyclic

/-!
# 第三百二十二批：B2 第五块——查找的计数版（FindCost）

第 321 批的 `findC` 用 `|V|` 作燃料。本批给它配上**显式计数**（与第 318 批的
单位代价模型同风格：每步一次「是否根」的测试计价 1）：

* `findNatW`：返回 `(根, 测试次数)` 的可执行查找；
* **`findNatW_fst`**：与 `findNat` 同值；**`findNatW_work`**：`次数 ≤ 燃料`；
* `findCW`（燃料 `|V|`）：**`findCW_fst`**（与 `findC` 同值）、
  **`findCW_work : ≤ |V|`**、`findCW_fix`（无环时返回根）；
* `U3` 上 `findCW 0 = (2, 3)` 的内核见证。

诚实边界：这只给**单次**查找的代价上界（`|V|` 次测试，且无压缩时最坏可达线性）；
整条 Kruskal 若要线性，还需要路径压缩＋逆 Ackermann 分摊（约 600–900 行），
本批不含。义务 4 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

namespace UF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 带计数的查找：每进入一次调用记一次根测试。 -/
def findNatW (U : UF V) : ℕ → V → V × ℕ
  | 0, x => (x, 0)
  | n + 1, x =>
    if U.par x = x then (x, 1)
    else ((U.findNatW n (U.par x)).1, 1 + (U.findNatW n (U.par x)).2)

theorem findNatW_fst (U : UF V) :
    ∀ (n : ℕ) (x : V), (U.findNatW n x).1 = U.findNat n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    by_cases hx : U.par x = x
    · simp [findNatW, findNat, hx]
    · simp [findNatW, findNat, hx]
      exact ih (U.par x)

theorem findNatW_work (U : UF V) :
    ∀ (n : ℕ) (x : V), (U.findNatW n x).2 ≤ n := by
  intro n
  induction n with
  | zero => intro x; simp [findNatW]
  | succ n ih =>
    intro x
    by_cases hx : U.par x = x
    · simp [findNatW, ite_eq_left hx]
    · have h := ih (U.par x)
      simp [findNatW, ite_eq_right hx]
      omega

/-- 计数版 `findC`。 -/
def findCW (U : UF V) (x : V) : V × ℕ := U.findNatW (Fintype.card V) x

theorem findCW_fst (U : UF V) (x : V) : (U.findCW x).1 = U.findC x :=
  U.findNatW_fst (Fintype.card V) x

/-- **单次查找 ≤ `|V|` 次测试**。 -/
theorem findCW_work (U : UF V) (x : V) : (U.findCW x).2 ≤ Fintype.card V :=
  U.findNatW_work (Fintype.card V) x

/-- 无环时计数版也返回根。 -/
theorem findCW_fix (U : UF V) (hac : U.Acyclic) (x : V) :
    U.par (U.findCW x).1 = (U.findCW x).1 := by
  rw [U.findCW_fst]
  exact U.findC_fix hac x

end UF

/-- `U3` 上 `findCW 0 = (2, 3)`：两步上升各一次测试，根处一次测试。 -/
theorem U3_findCW_zero : U3.findCW 0 = (2, 3) := by decide

/-- 该实例的代价上界（`≤ 3 = |V|`）。 -/
theorem U3_findCW_work : (U3.findCW 0).2 ≤ Fintype.card (Fin 3) :=
  U3.findCW_work 0

end DLMST