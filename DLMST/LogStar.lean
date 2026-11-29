import DLMST.RamModel

/-!
# 第三百七十七批：迭代对数 `log*` 的机检基础（LogStar）

逆 Ackermann 分析的标准工具是**迭代对数**：`log* n` = 反复取 `log₂` 到 `≤ 1` 的次数。
本批把它完整机检（可计算的燃料版 + 燃料无关性），为后续 α 阶论证铺地基：

* `lgStarAux k n`：燃料 `k` 的迭代对数（结构递归，**可计算**，供 `decide`）；
* `lgStarAux_zero`（值 0 恒为 0）；
* **`lgStarAux_fuel`**：燃料只要够（`n ≤ k ≤ k'`）结果与燃料无关；
* `lgStar n := lgStarAux n n`；**`lgStar_eq`**：`lgStar n = if n ≤ 1 then 0 else 1 + lgStarAux (log₂n) (log₂n)`
  （递归式，靠燃料无关性把外层燃料 `n` 换成 `log₂n`）；
* `lgStarAux_le_fuel`／**`lgStar_le_self`**：`log* n ≤ n`；
* 数值：`log* 0 = log* 1 = 0`、`log* 2 = log* 3 = 1`、`log* 4 = 2`、`log* 16 = 3`、`log* 65536 = 4`
  ——慢增长（`2↑↑k` 级才多一层）。

**边界（诚实）**：这是**工具层**（迭代对数的定义与基本性质），**不是**逆 Ackermann 分摊本身；
势函数 `Φ = Σ findCW` 的 α 阶分析（Tarjan 的层论证）仍未写；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

/-- 燃料版迭代对数：反复取 `log₂` 直到 `≤ 1`（第一参数为燃料）。 -/
def lgStarAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n ≤ 1 then 0 else 1 + lgStarAux k (Nat.log2 n)

/-- 值 0 恒为 0。 -/
theorem lgStarAux_zero : ∀ k, lgStarAux k 0 = 0
  | 0 => rfl
  | k + 1 => by
    show (if (0 : ℕ) ≤ 1 then 0 else 1 + lgStarAux k (Nat.log2 0)) = 0
    simp

/-- **燃料无关性**：`n ≤ k ≤ k'` 时结果与燃料无关。 -/
theorem lgStarAux_fuel : ∀ k k' n, k ≤ k' → n ≤ k → lgStarAux k n = lgStarAux k' n := by
  intro k
  induction k with
  | zero =>
    intro k' n hk hn
    have hn0 : n = 0 := by omega
    subst hn0
    rw [lgStarAux_zero 0, lgStarAux_zero k']
  | succ k ih =>
    intro k' n hk hn
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    show (if n ≤ 1 then 0 else 1 + lgStarAux k (Nat.log2 n))
      = (if n ≤ 1 then 0 else 1 + lgStarAux k'' (Nat.log2 n))
    by_cases h1 : n ≤ 1
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      congr 1
      apply ih k'' (Nat.log2 n) (by omega) ?_
      have hlt : Nat.log2 n < n := (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
      omega

/-- 迭代对数 `log* n`。 -/
def lgStar (n : ℕ) : ℕ := lgStarAux n n

/-- **递归式**：`log* n = if n ≤ 1 then 0 else 1 + log* 的下一层（燃料换成 log₂n）`。 -/
theorem lgStar_eq (n : ℕ) :
    lgStar n = if n ≤ 1 then 0 else 1 + lgStarAux (Nat.log2 n) (Nat.log2 n) := by
  cases n with
  | zero =>
    show lgStarAux 0 0 = (if (0 : ℕ) ≤ 1 then 0 else 1 + lgStarAux (Nat.log2 0) (Nat.log2 0))
    rw [lgStarAux_zero]
    simp
  | succ m =>
    show (if (m + 1) ≤ 1 then 0 else 1 + lgStarAux m (Nat.log2 (m + 1)))
      = if (m + 1) ≤ 1 then 0 else 1 + lgStarAux (Nat.log2 (m + 1)) (Nat.log2 (m + 1))
    by_cases h1 : m + 1 ≤ 1
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      congr 1
      have hlt : Nat.log2 (m + 1) < m + 1 :=
        (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
      exact (lgStarAux_fuel (Nat.log2 (m + 1)) m (Nat.log2 (m + 1))
        (by omega) (by omega)).symm

/-- 燃料版不超过燃料。 -/
theorem lgStarAux_le_fuel : ∀ k n, lgStarAux k n ≤ k
  | 0, _ => le_rfl
  | k + 1, n => by
    show (if n ≤ 1 then 0 else 1 + lgStarAux k (Nat.log2 n)) ≤ k + 1
    by_cases h : n ≤ 1
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      have := lgStarAux_le_fuel k (Nat.log2 n)
      omega

/-- `log* n ≤ n`。 -/
theorem lgStar_le_self (n : ℕ) : lgStar n ≤ n :=
  lgStarAux_le_fuel n n

/-! ## 数值（慢增长） -/

theorem lgStar_zero : lgStar 0 = 0 := rfl

theorem lgStar_one : lgStar 1 = 0 := by decide

theorem lgStar_two : lgStar 2 = 1 := by decide

theorem lgStar_three : lgStar 3 = 1 := by decide

theorem lgStar_four : lgStar 4 = 2 := by decide

theorem lgStar_sixteen : lgStar 16 = 3 := by decide

/-- `log* 65536 = 4`（`2^(2^(2^2))` 才多一层）。 -/
theorem lgStar_65536 : lgStar 65536 = 4 := by decide

end DLMST