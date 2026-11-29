import DLMST.SizeLev

/-!
# 第三百九十一批：Ackermann 层级、逆 Ackermann α 与「α ≤ log*」（Ackermann）

边界 (ii)（Tarjan 的 α 折算）需要的**函数层器具**，本批全部证死：

* `ack`：行层级 `ack 0 n = 2n`、`ack (k+1) n = (ack k)^[n+1] n`（Ackermann 行的标准迭代型）；
* `ack_self_le`／`ack_succ_ge`／`ack_mono_row`（行间单调）／`ack_mono_arg`（行内单调）；
* `ack_ge_succ`：`1 ≤ m ⟹ m+1 ≤ ack k m`（每行都线性涨，故行值无界）——α 良定义的基础；
* `double_iterate`／`ack_one_eq`：`ack 1 m = 2^(m+1)·m`；`ack_one_ge_pow`：`1 ≤ m ⟹ 2^m ≤ ack 1 m`；
* `ack_two_one`：`ack 2 1 = 128`；`ack_three_one_ge`：`2^128 ≤ ack 3 1`（天文数字只证下界，不展开）；
* `alphaN`：满足 `log₂ n ≤ ack k 1` 的最小 `k`（逆 Ackermann 的层数版）；
  `alphaN_spec`／`alphaN_min`／`alphaN_mono`／**`alphaN_lt_iff`**（`k < α(n) ↔ ack k 1 < log₂ n`）；
* **`tpow_le_ack`：`tpow k ≤ ack (k+1) 1`**（塔被 Ackermann 支配）；
* **`alphaN_le_lgStar`：`1 ≤ log₂ n ⟹ α(n) ≤ log*(log₂ n) + 2`**——经典的 α ≤ log*（常数 2）；
* 数值实例：`alphaN_zero`、`alphaN_four = 0`、`alphaN_32 = 2`、`alphaN_two_pow_65536 = 3`
  （即对 `n = 2^65536` 这只「巨兽」α 只有 3）。

**边界（诚实）**：本批只有**函数层**。把一次 find 的代价按「索引（index）/层（level）的
变动」摊开、得到整个运行序列的 `O(m α)` 总账（Tarjan 的 index 记账 + 逐层求和），
**仍未写**——还需要「运行轨迹」层（每个时刻的父森林与冻结规模表）作载体；估计 600–900 行。
义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

/-! ## Ackermann 行层级 -/

/-- Ackermann 行层级：`ack 0 n = 2n`，`ack (k+1) n = (ack k)^[n+1] n`。 -/
def ack : ℕ → ℕ → ℕ
  | 0, n => 2 * n
  | k + 1, n => (ack k)^[n + 1] n

theorem ack_zero (n : ℕ) : ack 0 n = 2 * n := rfl

theorem ack_succ (k n : ℕ) : ack (k + 1) n = (ack k)^[n + 1] n := rfl

/-- 每行都逐点不小于恒等。 -/
theorem ack_self_le : ∀ (k n : ℕ), n ≤ ack k n
  | 0, n => by
    show n ≤ 2 * n
    omega
  | k + 1, n => by
    show n ≤ (ack k)^[n + 1] n
    have hmono := Function.monotone_iterate_of_id_le (α := ℕ) (f := ack k)
      (fun x => ack_self_le k x)
    have h := hmono (Nat.zero_le (n + 1)) n
    simpa using h

/-- 行间：`ack k n ≤ ack (k+1) n`。 -/
theorem ack_succ_ge (k n : ℕ) : ack k n ≤ ack (k + 1) n := by
  show ack k n ≤ (ack k)^[n + 1] n
  have hmono := Function.monotone_iterate_of_id_le (α := ℕ) (f := ack k)
    (fun x => ack_self_le k x)
  have h := hmono (show 1 ≤ n + 1 by omega) n
  simpa [Function.iterate_one] using h

/-- 行间单调：`k ≤ k' ⟹ ack k n ≤ ack k' n`。 -/
theorem ack_mono_row {k k' : ℕ} (h : k ≤ k') (n : ℕ) : ack k n ≤ ack k' n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (ack_succ_ge _ n)

/-- 行内单调：`ack k` 单调。 -/
theorem ack_mono_arg (k : ℕ) : Monotone (ack k) := by
  induction k with
  | zero =>
    intro a b h
    show 2 * a ≤ 2 * b
    omega
  | succ k ih =>
    intro a b h
    show (ack k)^[a + 1] a ≤ (ack k)^[b + 1] b
    have hmono := Function.monotone_iterate_of_id_le (α := ℕ) (f := ack k)
      (fun x => ack_self_le k x)
    have h1 : (ack k)^[a + 1] a ≤ (ack k)^[b + 1] a := hmono (by omega) a
    have h2 : (ack k)^[b + 1] a ≤ (ack k)^[b + 1] b := (ih.iterate (b + 1)) h
    exact le_trans h1 h2

/-- 每行都严格涨：`1 ≤ m ⟹ m+1 ≤ ack k m`。 -/
theorem ack_ge_succ : ∀ (k : ℕ) {m : ℕ}, 1 ≤ m → m + 1 ≤ ack k m
  | 0, m, _ => by
    show m + 1 ≤ 2 * m
    omega
  | k + 1, m, hm => by
    show m + 1 ≤ (ack k)^[m + 1] m
    have hmono := Function.monotone_iterate_of_id_le (α := ℕ) (f := ack k)
      (fun x => ack_self_le k x)
    have h1 : (ack k)^[1] m ≤ (ack k)^[m + 1] m := hmono (show 1 ≤ m + 1 by omega) m
    have h2 : m + 1 ≤ (ack k)^[1] m := by
      simpa [Function.iterate_one] using ack_ge_succ k hm
    exact le_trans h2 h1

/-- 行值无界：`k + 1 ≤ ack k 1`。 -/
theorem ack_one_succ_le : ∀ k : ℕ, k + 1 ≤ ack k 1
  | 0 => by decide
  | k + 1 => by
    have ih := ack_one_succ_le k
    have h1 : ack k 1 + 1 ≤ ack k (ack k 1) :=
      ack_ge_succ k (ack_self_le k 1)
    have h2 : ack (k + 1) 1 = ack k (ack k 1) := by
      rw [ack_succ, Function.iterate_succ_apply']
      simp
    rw [h2]
    omega

/-- 每一行都在 `1` 处超过任意给定值，故 α 的阈值集合非空。 -/
theorem exists_ack_ge (N : ℕ) : ∃ k, N ≤ ack k 1 :=
  ⟨N, le_trans (Nat.le_succ N) (ack_one_succ_le N)⟩

/-! ## 第一行的显式形式 -/

/-- 迭代加倍：`(λ n, 2n)^[j] m = 2^j · m`。 -/
theorem double_iterate (m j : ℕ) : (fun n : ℕ => 2 * n)^[j] m = 2 ^ j * m := by
  induction j with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    ring

/-- 第一行显式：`ack 1 m = 2^(m+1) · m`。 -/
theorem ack_one_eq (m : ℕ) : ack 1 m = 2 ^ (m + 1) * m := by
  show (ack 0)^[m + 1] m = 2 ^ (m + 1) * m
  have h0 : ack 0 = fun n => 2 * n := funext ack_zero
  rw [h0]
  exact double_iterate m (m + 1)

/-- `1 ≤ m ⟹ 2^m ≤ ack 1 m`。 -/
theorem ack_one_ge_pow {m : ℕ} (hm : 1 ≤ m) : 2 ^ m ≤ ack 1 m := by
  rw [ack_one_eq]
  have h1 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (m + 1) ≤ 2 ^ (m + 1) * m := Nat.le_mul_of_pos_right _ (by omega)
  exact le_trans h1 h2

theorem ack_two_one : ack 2 1 = 128 := by decide

/-- `ack 3 1` 是天文数字；只证它超过 `2^128`。 -/
theorem ack_three_one_ge : 2 ^ 128 ≤ ack 3 1 := by
  have h3 : ack 3 1 = ack 2 (ack 2 1) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, ack_succ, Function.iterate_succ_apply',
      Function.iterate_one]
  rw [h3, ack_two_one]
  have h2 : ack 2 128 = (ack 1)^[129] 128 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ack_succ]
  rw [h2]
  -- 目标：`2^128 ≤ (ack 1)^[129] 128`
  have hmono := Function.monotone_iterate_of_id_le (α := ℕ) (f := ack 1)
    (fun x => ack_self_le 1 x)
  have h1 : ack 1 128 ≤ (ack 1)^[129] 128 :=
    hmono (show 1 ≤ 129 by omega) 128
  exact le_trans (ack_one_ge_pow (m := 128) (by omega)) h1

/-! ## 逆 Ackermann α -/

/-- 逆 Ackermann（层数版）：最小的 `k` 使 `log₂ n ≤ ack k 1`。 -/
noncomputable def alphaN (n : ℕ) : ℕ := Nat.find (exists_ack_ge (Nat.log2 n))

theorem alphaN_spec (n : ℕ) : Nat.log2 n ≤ ack (alphaN n) 1 :=
  Nat.find_spec (exists_ack_ge (Nat.log2 n))

theorem alphaN_min {n k : ℕ} (h : Nat.log2 n ≤ ack k 1) : alphaN n ≤ k :=
  Nat.find_min' (exists_ack_ge (Nat.log2 n)) h

/-- **阈值刻画**：`k < α(n) ↔ ack k 1 < log₂ n`。 -/
theorem alphaN_lt_iff {n k : ℕ} : k < alphaN n ↔ ack k 1 < Nat.log2 n := by
  constructor
  · intro h
    exact Nat.lt_of_not_le (Nat.find_min (exists_ack_ge (Nat.log2 n)) h)
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 : ack (alphaN n) 1 ≤ ack k 1 := ack_mono_row hcon 1
    have h2 := alphaN_spec n
    omega

/-- `Nat.log2` 的单调性（本工具链 core 未提供，自行证明）。 -/
theorem log2_le_log2 {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · omega
    · rw [Nat.le_log2 (by omega : b ≠ 0)]
      exact le_trans (Nat.log2_self_le (by omega : a ≠ 0)) h

theorem alphaN_mono {n n' : ℕ} (h : n ≤ n') : alphaN n ≤ alphaN n' := by
  refine alphaN_min ?_
  have h1 : Nat.log2 n ≤ Nat.log2 n' := log2_le_log2 h
  exact le_trans h1 (alphaN_spec n')

/-! ## 与 log* 的关系 -/

/-- **塔被 Ackermann 支配**：`tpow k ≤ ack (k+1) 1`。 -/
theorem tpow_le_ack : ∀ k : ℕ, tpow k ≤ ack (k + 1) 1
  | 0 => by decide
  | k + 1 => by
    show 2 ^ tpow k ≤ ack (k + 2) 1
    have ih := tpow_le_ack k
    have h1 : 2 ^ tpow k ≤ ack 1 (tpow k) := ack_one_ge_pow (tpow_pos k)
    have h2 : ack 1 (tpow k) ≤ ack (k + 1) (tpow k) := ack_mono_row (by omega) _
    have h3 : ack (k + 1) (tpow k) ≤ ack (k + 1) (ack (k + 1) 1) := ack_mono_arg (k + 1) ih
    have h4 : ack (k + 2) 1 = ack (k + 1) (ack (k + 1) 1) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, ack_succ, Function.iterate_succ_apply']
      simp
    rw [h4]
    exact le_trans h1 (le_trans h2 h3)

/-- **α ≤ log\***：`1 ≤ log₂ n ⟹ α(n) ≤ log*(log₂ n) + 2`
（塔的**极大性**：`tpow (log* a + 1) > a`，再用 `tpow_le_ack` 收尾）。 -/
theorem alphaN_le_lgStar {n : ℕ} (h : 1 ≤ Nat.log2 n) :
    alphaN n ≤ lgStar (Nat.log2 n) + 2 := by
  refine alphaN_min ?_
  have hmax : Nat.log2 n < tpow (lgStar (Nat.log2 n) + 1) := by
    have hle : ¬ (tpow (lgStar (Nat.log2 n) + 1) ≤ Nat.log2 n) := by
      intro hc
      have h' : lgStar (Nat.log2 n) + 1 ≤ lgStar (Nat.log2 n) := (lgStar_ge_iff h).mpr hc
      omega
    omega
  have h2 : tpow (lgStar (Nat.log2 n) + 1) ≤ ack (lgStar (Nat.log2 n) + 2) 1 :=
    tpow_le_ack _
  exact le_trans (le_of_lt hmax) h2

/-! ## 数值实例 -/

theorem alphaN_zero : alphaN 0 = 0 := by
  have h : alphaN 0 ≤ 0 := alphaN_min (by decide)
  omega

theorem alphaN_four : alphaN 4 = 0 := by
  have h : alphaN 4 ≤ 0 := alphaN_min (by decide)
  omega

theorem alphaN_32 : alphaN 32 = 2 := by
  have hub : alphaN 32 ≤ 2 := alphaN_min (by decide)
  have hlb : 2 ≤ alphaN 32 := by
    have h : 1 < alphaN 32 := alphaN_lt_iff.mpr (by decide)
    omega
  omega

/-- 对 `n = 2^65536`，`α(n) = 3`：巨兽上的 α 只有 3。 -/
theorem alphaN_two_pow_65536 : alphaN (2 ^ 65536) = 3 := by
  have hub : alphaN (2 ^ 65536) ≤ 3 := alphaN_min (by
    rw [Nat.log2_two_pow]
    have h16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
    rw [h16]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : (16 : ℕ) ≤ 128))
      ack_three_one_ge)
  have hlb : 3 ≤ alphaN (2 ^ 65536) := by
    have h : 2 < alphaN (2 ^ 65536) :=
      alphaN_lt_iff.mpr (by rw [Nat.log2_two_pow, ack_two_one]; norm_num)
    omega
  omega

end DLMST
