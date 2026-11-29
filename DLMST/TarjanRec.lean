import DLMST.TowerThreshold
import DLMST.LogStar

/-!
# 第三百九十五批：α 记账的递推骨架（TarjanRec）——`log₂` 迭代与主定理

边界（ii）（Tarjan 反阿克曼 `O(m α)` 记账）的**算术骨架**。本研究线的证明思路是
阈值递推：设 `T(m, r)` 是「按秩阈值 `r` 记账」的运行代价，压缩步按旧父结点的秩
分类，得到

  `T(m, r) ≤ T(m, log₂ r) + O(m)`（`s = log₂ r` 时窗口 `(m / 2^s)·r ≤ 2m` 吸收）。

反复代入（`log*` 次）即得 `T(m, r) ≤ T(m, 1) + O(m · log* r)`。本批把这条纯算术
迭代**机检**：

* `log2_lt_self`（`2 ≤ n ⟹ log₂n < n`）与 `log2_pos_of_two_le`（`2 ≤ n ⟹ 1 ≤ log₂n`）——
  迭代 `log₂` 严格下降、且不落 0，主定理的强归纳得以进行；
* **`lgStar_log2`**：`2 ≤ n ⟹ log* n = log* (log₂ n) + 1`（第 378 批 `lgStar_two_pow`
  的对偶形式；由 `lgStar_eq` 直接展开）；
* `log2_pow_window`：`r ≤ 2^(log₂ r + 1)`（`Nat.lt_pow_succ_log_self`）；
* **`window_mul_le`**：`(m / 2^(log₂ r)) * r ≤ 2m`——递推里「`#{秩 ≥ s} ≤ m/2^s` 个
  结点、每个至多 `r` 次毕业」的记账窗口；
* **`master`**：若 `∀ m r ≥ 2, cost m r ≤ cost m (log₂ r) + add m`，则
  `∀ m r ≥ 1, cost m r ≤ cost m 1 + add m · log* r`（强归纳，逐层套 `lgStar_log2`）；
* 非空实例 `demoCost m r = 2m·log* r` 满足递推（等式型），主定理给出其定额。

**边界（诚实）**：本批只是**算术层**——秩计数引理「`#{v : 2^r ≤ sz v} ≤ |V|/2^r`」
在裸 `SizeInv` 下**不成立**（反例：`V = 4`，两个根各 `sz = 4`；`SizeInv` 对根无加倍
约束），需要「根规模求和 = `|V|`」或冻结分量的层叠性（约 150–250 行）**未写**；
`T(m,r)` 的分步核算（第 393/394 批的索引层 + 全链压缩）到递推假设 `hrec` 的**实例化**
也**未写**。义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

/-- `2 ≤ n ⟹ log₂n < n`（`log₂` 迭代严格下降）。 -/
theorem log2_lt_self {n : ℕ} (h : 2 ≤ n) : Nat.log2 n < n := by
  rcases Nat.lt_or_ge (Nat.log2 n) n with hlt | hge
  · exact hlt
  · exfalso
    have hle := Nat.log2_le_self n
    have hlog : Nat.log2 n = n := by omega
    have hpow : 2 ^ Nat.log2 n ≤ n := by
      have hp := Nat.pow_log_le_self 2 (x := n) (by omega)
      rwa [← Nat.log2_eq_log_two] at hp
    rw [hlog] at hpow
    exact absurd hpow (not_le.mpr (Nat.lt_two_pow_self (n := n)))

/-- `2 ≤ n ⟹ 1 ≤ log₂n`（迭代不落 0）。 -/
theorem log2_pos_of_two_le {n : ℕ} (h : 2 ≤ n) : 1 ≤ Nat.log2 n := by
  have hn : n ≠ 0 := by omega
  have hk := (Nat.log2_eq_iff hn).mp rfl
  by_contra hc
  have h0 : Nat.log2 n = 0 := by omega
  rw [h0] at hk
  simp at hk
  omega

/-- **`log*` 的递推**：`2 ≤ n ⟹ log* n = log* (log₂ n) + 1`。 -/
theorem lgStar_log2 {n : ℕ} (h : 2 ≤ n) : lgStar n = lgStar (Nat.log2 n) + 1 := by
  rw [lgStar_eq]
  rw [ite_eq_right (show ¬ n ≤ 1 by omega)]
  rw [lgStar]
  omega

/-- `r ≤ 2^(log₂ r + 1)`（`log₂` 的定义性上界）。 -/
theorem log2_pow_window (r : ℕ) : r ≤ 2 ^ (Nat.log2 r + 1) := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) r
  rw [Nat.log2_eq_log_two]
  exact h.le

/-- **记账窗口**：`(m / 2^(log₂ r)) * r ≤ 2 * m`。 -/
theorem window_mul_le (m r : ℕ) : (m / 2 ^ Nat.log2 r) * r ≤ 2 * m := by
  have h1 : r ≤ 2 ^ (Nat.log2 r + 1) := log2_pow_window r
  have h2 : (m / 2 ^ Nat.log2 r) * r ≤ (m / 2 ^ Nat.log2 r) * 2 ^ (Nat.log2 r + 1) :=
    Nat.mul_le_mul_left _ h1
  have h3 : (m / 2 ^ Nat.log2 r) * 2 ^ (Nat.log2 r + 1)
      = 2 * ((m / 2 ^ Nat.log2 r) * 2 ^ Nat.log2 r) := by
    rw [pow_succ]; ring
  have h4 : (m / 2 ^ Nat.log2 r) * 2 ^ Nat.log2 r ≤ m := Nat.div_mul_le_self m _
  omega

/-- **主定理（`log*` 迭代）**：递推 `cost m r ≤ cost m (log₂ r) + add m`（`r ≥ 2`）
推出定额 `cost m r ≤ cost m 1 + add m · log* r`（`r ≥ 1`）。 -/
theorem master {cost : ℕ → ℕ → ℕ} (add : ℕ → ℕ)
    (hrec : ∀ m r, 2 ≤ r → cost m r ≤ cost m (Nat.log2 r) + add m) :
    ∀ m r, 1 ≤ r → cost m r ≤ cost m 1 + add m * lgStar r := by
  intro m r
  induction r using Nat.strong_induction_on generalizing m with
  | _ r ih =>
    intro hr
    rcases Nat.lt_or_ge r 2 with hlt | hge
    · have hr1 : r = 1 := by omega
      rw [hr1, lgStar_one, Nat.mul_zero]
      omega
    · have hstep := hrec m r hge
      have hlt' : Nat.log2 r < r := log2_lt_self hge
      have h1 : 1 ≤ Nat.log2 r := log2_pos_of_two_le hge
      have hIH := ih (Nat.log2 r) hlt' m h1
      have hlog := lgStar_log2 hge
      calc cost m r ≤ cost m (Nat.log2 r) + add m := hstep
        _ ≤ (cost m 1 + add m * lgStar (Nat.log2 r)) + add m :=
            Nat.add_le_add_right hIH (add m)
        _ = cost m 1 + add m * lgStar r := by
            rw [hlog]; ring_nf

/-- 非空实例：`cost m r = 2m · log* r` 恰满足递推（等式型）。 -/
def demoCost (m r : ℕ) : ℕ := 2 * m * lgStar r

theorem demo_hrec : ∀ m r, 2 ≤ r → demoCost m r ≤ demoCost m (Nat.log2 r) + 2 * m := by
  intro m r hr
  have hlog := lgStar_log2 hr
  show 2 * m * lgStar r ≤ 2 * m * lgStar (Nat.log2 r) + 2 * m
  rw [hlog]
  have he : 2 * m * (lgStar r.log2 + 1) = 2 * m * lgStar r.log2 + 2 * m := by ring
  omega

/-- 主定理作用于实例：`2m·log* r ≤ 2m·log* 1 + 2m·log* r`。 -/
theorem demo_master (m r : ℕ) (hr : 1 ≤ r) :
    demoCost m r ≤ demoCost m 1 + 2 * m * lgStar r :=
  master (fun m => 2 * m) demo_hrec m r hr

end DLMST
