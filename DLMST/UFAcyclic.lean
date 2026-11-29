import DLMST.UnionFindCore

/-!
# 第三百二十一批：B2 第四块——无环不变量与 `|V|` 步查找（UFAcyclic）

第 320 批的查找终止靠**步降秩**，但按秩合并的并集并不保持步降（等秩合并必然出现
「父秩不小于子秩」）。真正支撑查找终止、也真正与森林语义对应的是**无环性**：

* `Acyclic U := ∀ x k, 0 < k → anc k x = x → par x = x`——沿父链回来只能是因为已在根。
* `anc_add`：`anc (i+k) x = anc k (anc i x)`。
* **`anc_ne_of_no_fix`**：只要前 `n` 步都没有不动点，则 `anc i x ≠ anc j x`（`i < j ≤ n`）：
  相等会形成正长度回路，而无环性说回路只可能是根。
* **`exists_fix_anc_card`**：无环 ⟹ `|V|` 步内必有不动点（鸽笼：`n+1` 个互异祖先
  不能放进 `|V|` 个顶点）。
* `findC`（燃料 `|V|`）、**`findC_fix`**、`findC_idem`。
* `U3` 满足无环（显式代数：`0 → 1 → 2`，`2` 是根）——不变量非空。

诚实边界：`union` 保持无环（合并两个不同根）与路径压缩的分摊分析仍未写；
Kruskal 接口（`find u = find v` ⟺ `Conn`）未写。义务 4 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

namespace UF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 父链可分解：第 `i + k` 代祖先，等于从第 `i` 代起再走 `k` 步。 -/
theorem anc_add (U : UF V) (i : ℕ) (x : V) :
    ∀ k, U.anc (i + k) x = U.anc k (U.anc i x) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, anc_succ, ih, anc_succ]

/-- **无环不变量**：沿父链回到原点，当且仅当原点已是根。 -/
def Acyclic (U : UF V) : Prop :=
  ∀ x k, 0 < k → U.anc k x = x → U.par x = x

/-- 前 `n` 步无不动点 ⟹ 前 `n+1` 个祖先两两互异。 -/
theorem anc_ne_of_no_fix (U : UF V) (hac : U.Acyclic) (x : V) :
    ∀ n, (∀ k, k ≤ n → U.par (U.anc k x) ≠ U.anc k x) →
      ∀ i j, i < j → j ≤ n → U.anc i x ≠ U.anc j x := by
  intro n hn i j hij hjn heq
  have hpos : 0 < j - i := Nat.sub_pos_of_lt hij
  have hcycle : U.anc (j - i) (U.anc i x) = U.anc i x := by
    rw [← anc_add, Nat.add_sub_of_le (Nat.le_of_lt hij), heq]
  have hfix := hac (U.anc i x) (j - i) hpos hcycle
  exact hn i (by omega) hfix

/-- **无环 ⟹ `|V|` 步内必有不动点**（鸽笼）。 -/
theorem exists_fix_anc_card (U : UF V) (hac : U.Acyclic) (x : V) :
    ∃ k, k ≤ Fintype.card V ∧ U.par (U.anc k x) = U.anc k x := by
  by_contra h
  push Not at h
  have hinj : Function.Injective (fun i : Fin (Fintype.card V + 1) => U.anc i.val x) := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact anc_ne_of_no_fix U hac x (Fintype.card V) h i.val j.val hlt (by omega) hij
    · exact hne (Fin.ext heq)
    · exact anc_ne_of_no_fix U hac x (Fintype.card V) h j.val i.val hgt
        (by omega) hij.symm
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

/-- 以 `|V|` 为燃料的查找。 -/
def findC (U : UF V) (x : V) : V := U.findNat (Fintype.card V) x

/-- **正确性**：无环时 `findC` 返回根。 -/
theorem findC_fix (U : UF V) (hac : U.Acyclic) (x : V) :
    U.par (U.findC x) = U.findC x :=
  U.findNat_fix (Fintype.card V) x (U.exists_fix_anc_card hac x)

/-- 根的 `findC` 就是它自己。 -/
theorem findC_of_root (U : UF V) {x : V} (hx : U.par x = x) : U.findC x = x :=
  U.findNat_of_root hx (Fintype.card V)

/-- `findC` 幂等。 -/
theorem findC_idem (U : UF V) (hac : U.Acyclic) (x : V) :
    U.findC (U.findC x) = U.findC x :=
  U.findC_of_root (U.findC_fix hac x)

end UF

/-! ## `U3` 的无环性（显式：`0 → 1 → 2`，`2` 为根） -/

theorem U3_par0 : U3.par 0 = 1 := by decide
theorem U3_par1 : U3.par 1 = 2 := by decide
theorem U3_par2 : U3.par 2 = 2 := by decide

theorem U3_anc_of_zero : ∀ k, U3.anc (k + 1) 0 = if k = 0 then 1 else 2 := by
  intro k
  induction k with
  | zero => rw [UF.anc_succ, UF.anc_zero, U3_par0]; simp
  | succ k ih =>
    rw [UF.anc_succ, ih]
    by_cases hk : k = 0
    · rw [ite_eq_left hk]
      simp [U3]
    · rw [ite_eq_right hk]
      simp [U3]

theorem U3_anc_of_one : ∀ k, U3.anc (k + 1) 1 = 2 := by
  intro k
  induction k with
  | zero => rw [UF.anc_succ, UF.anc_zero, U3_par1]
  | succ k ih => rw [UF.anc_succ, ih]; simp [U3]

theorem U3_anc_of_two : ∀ k, U3.anc k 2 = 2 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [UF.anc_succ, ih]; simp [U3]

theorem U3_anc_ne_zero : ∀ k, 0 < k → U3.anc k 0 ≠ 0 := by
  intro k hk
  cases k with
  | zero => omega
  | succ k =>
    rw [U3_anc_of_zero]
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0]
      decide
    · rw [ite_eq_right hk0]
      decide

theorem U3_anc_ne_one : ∀ k, 0 < k → U3.anc k 1 ≠ 1 := by
  intro k hk
  cases k with
  | zero => omega
  | succ k =>
    rw [U3_anc_of_one]
    decide

/-- `U3` 满足无环不变量。 -/
theorem U3_acyclic : U3.Acyclic := by
  intro x k hk heq
  fin_cases x
  · exact absurd (by simpa using heq) (U3_anc_ne_zero k hk)
  · exact absurd (by simpa using heq) (U3_anc_ne_one k hk)
  · simpa using U3_par2


/-- 无环实例上 `findC` 的内核计算。 -/
theorem U3_findC_zero : U3.findC 0 = 2 := by decide

/-- `findC` 幂等的内核见证。 -/
theorem U3_findC_idem : U3.findC (U3.findC 0) = U3.findC 0 := by decide

end DLMST