import DLMST.ConnDecide

/-!
# 第三百二十批：B2 第三块——并查集核心（UnionFindCore）

第 317／318 批把扫描决策变成可计算，但代价是每轮全扫 `F`（二次）。论文线性时间靠的是
近线性连通结构。本批写出它的**公理层之下的可执行核心**：

* `UF V`：父指针 `par : V → V` 加秩 `rk : V → ℕ`，并带**步降条件**
  `par x = x ∨ rk (par x) < rk x`（这正是按秩合并产生的不变量）。
* `anc n x`：第 `n` 代祖先。
* **`anc_rank_lt`**：若前 `n` 步都没有不动点，则 `rk (anc n x) + n ≤ rk x`——
  秩沿父链严格降，所以**迭代至多 `rk x` 步必须停**。
* `findNat`／`find`：可执行的带燃料查找（燃料 `rk x + 1` 足够）；
  **`find_fix`**：返回值是根（不动点）；`find_of_root`：根本身不动；`find_idem`。
* 3 点具体实例 `U3` 的 `decide` 见证。

诚实边界：本批只有**单次查找的终止与正确性**；`union`（按秩合并、根重定向后重新证
`step_le`）、`find` 的路径压缩及其分摊分析、以及「`find u = find v` ⟺ 边集上 `Conn`」
这个 Kruskal 接口仍缺（约 300–500 行），故「近线性连通结构」未闭合；义务 4 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

/-- 带秩的父指针结构：每个非根的父结点秩严格更低。 -/
structure UF (V : Type*) where
  par : V → V
  rk : V → ℕ
  step_le : ∀ x, par x = x ∨ rk (par x) < rk x

namespace UF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 第 `n` 代祖先。 -/
def anc (U : UF V) : ℕ → V → V
  | 0, x => x
  | n + 1, x => U.par (anc U n x)

@[simp] theorem anc_zero (U : UF V) (x : V) : U.anc 0 x = x := rfl

theorem anc_succ (U : UF V) (n : ℕ) (x : V) : U.anc (n + 1) x = U.par (U.anc n x) := rfl

/-- **秩沿无不动点的父链严格下降**：`n` 步都不停，则秩至少降 `n`。 -/
theorem anc_rank_lt (U : UF V) (x : V) :
    ∀ n, (∀ k, k < n → U.par (U.anc k x) ≠ U.anc k x) →
      U.rk (U.anc n x) + n ≤ U.rk x := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have hlt : U.rk (U.anc (n + 1) x) + 1 ≤ U.rk (U.anc n x) := by
      have hne := h n (Nat.lt_succ_self n)
      have hstep := U.step_le (U.anc n x)
      rcases hstep with heq | hlt
      · exact absurd heq hne
      · rw [anc_succ]
        omega
    have ih' := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    omega

/-- 父结点可以并入祖先代数：`anc (k+1) x = anc k (par x)`。 -/
theorem anc_succ' (U : UF V) : ∀ (k : ℕ) (x : V),
    U.anc (k + 1) x = U.anc k (U.par x)
  | 0, x => rfl
  | k + 1, x => by
    rw [anc_succ, anc_succ' U k x, anc_succ]

theorem anc_succ'_apply (U : UF V) (k : ℕ) (x : V) :
    U.anc (k + 1) x = U.anc k (U.par x) := anc_succ' U k x

/-- 带燃料查找：每步测一次「是否根」，否则走向父结点。 -/
def findNat (U : UF V) : ℕ → V → V
  | 0, x => x
  | n + 1, x => if U.par x = x then x else U.findNat n (U.par x)

theorem findNat_of_root (U : UF V) {x : V} (hx : U.par x = x) :
    ∀ n, U.findNat n x = x := by
  intro n
  cases n with
  | zero => rfl
  | succ n => simp [findNat, hx]

/-- 若前 `n` 步内存在不动点，则带燃料查找返回一个不动点。 -/
theorem findNat_fix (U : UF V) :
    ∀ (n : ℕ) (x : V),
      (∃ k, k ≤ n ∧ U.par (U.anc k x) = U.anc k x) →
        U.par (U.findNat n x) = U.findNat n x := by
  intro n
  induction n with
  | zero =>
    intro x h
    obtain ⟨k, hk0, hfix⟩ := h
    have hk : k = 0 := Nat.le_zero.mp hk0
    subst hk
    simpa [findNat] using hfix
  | succ n ih =>
    intro x h
    by_cases hx : U.par x = x
    · rw [U.findNat_of_root hx (n + 1)]
      exact hx
    · have h' : ∃ k, k ≤ n ∧ U.par (U.anc k (U.par x)) = U.anc k (U.par x) := by
        obtain ⟨k, hk, hfix⟩ := h
        cases k with
        | zero =>
          simp only [anc_zero] at hfix
          exact absurd hfix hx
        | succ k =>
          refine ⟨k, Nat.lt_succ_iff.mp hk, ?_⟩
          rw [anc_succ'_apply U k x] at hfix
          exact hfix
      have hstep : U.findNat (n + 1) x = U.findNat n (U.par x) := by
        change (if U.par x = x then x else U.findNat n (U.par x)) =
          U.findNat n (U.par x)
        rw [ite_eq_right hx]
      rw [hstep]
      exact ih (U.par x) h'

/-- 迭代至多 `rk x` 步必有不动点（否则秩变成负数）。 -/
theorem exists_fix_anc (U : UF V) (x : V) :
    ∃ k, k ≤ U.rk x + 1 ∧ U.par (U.anc k x) = U.anc k x := by
  by_contra h
  push Not at h
  have hne : ∀ k, k < U.rk x + 2 → U.par (U.anc k x) ≠ U.anc k x := by
    intro k hk
    exact h k (by omega)
  have hlt := U.anc_rank_lt x (U.rk x + 2) hne
  omega

/-- 可执行查找（燃料 `rk x + 1` 足够）。 -/
def find (U : UF V) (x : V) : V := U.findNat (U.rk x + 1) x

/-- **正确性**：`find` 返回根。 -/
theorem find_fix (U : UF V) (x : V) : U.par (U.find x) = U.find x :=
  U.findNat_fix (U.rk x + 1) x (U.exists_fix_anc x)

/-- 根本身不动。 -/
theorem find_of_root (U : UF V) {x : V} (hx : U.par x = x) : U.find x = x :=
  U.findNat_of_root hx (U.rk x + 1)

/-- 查找返回的是根，故幂等。 -/
theorem find_idem (U : UF V) (x : V) : U.find (U.find x) = U.find x :=
  U.find_of_root (U.find_fix x)

end UF

/-! ## 具体实例：三点链 `0 → 1 → 2` -/

/-- 三点链：`par 0 = 1`、`par 1 = 2`、`par 2 = 2`；秩 `2,1,0`。 -/
def U3 : UF (Fin 3) where
  par x := if x = 0 then 1 else if x = 1 then 2 else 2
  rk x := if x = 0 then 2 else if x = 1 then 1 else 0
  step_le := by
    intro x
    fin_cases x <;> decide

/-- `find 0 = 2`（内核计算：两步上升后停在 `2`）。 -/
theorem U3_find_zero : U3.find 0 = 2 := by decide

/-- `find(根) = 根`。 -/
theorem U3_find_two : U3.find 2 = 2 := by decide

/-- 幂等的内核见证。 -/
theorem U3_idem : U3.find (U3.find 0) = U3.find 0 := by decide

end DLMST