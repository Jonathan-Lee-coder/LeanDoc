import DLMST.SessionRun
import DLMST.TowerThreshold

/-!
# 第三百八十七批：Tarjan 层函数（塔阈值版）——`lev` 的定义、夹逼、单调与 `log*` 定额（LevelFn）

第 379 批给了塔阈值 `tpow` 与 `log*` 的等价刻画。本批写出 α 分析里**层函数**的
机检版本（Tarjan 的 `ℓ(v) = max {k : size ≥ tpow k}`）：

* **`lev sz v := Nat.findGreatest (fun k => tpow k ≤ sz v) (sz v)`**（可计算，无需选择）；
* **`lev_spec`**（`tpow (lev v) ≤ sz v`）与 **`lev_lt`**（`sz v < tpow (lev v + 1)`）——
  层是**夹逼**意义下唯一确定的整数；
* `lev_le`（层 ≤ 规模）；**`lev_eq_of`**（夹逼 ⟹ 层相等）；
* **`lev_mono`**（规模单调 ⟹ 层单调）与 **`lev_le_lgStar`**（规模 ≤ `|V|` ⟹ 层 ≤ `log* |V|`）；
* `tpow_mono`、`lt_tpow`（塔的单调与增长）；
* 具体层值：`lev 1 = 0`、`lev 2 = lev 3 = 1`、`lev 4 = 2`、`lev 16 = 3`、`lev 65536 = 4`。

**边界（诚实）**：这是**层函数本身**（第 379 批层骨架的逐点版），不是 Tarjan 的
α 分摊：把「按层记账的合并增量 ⟹ `O(m α)`」那一步（层势对每次合并/查找的核算，
约数百行）**未写**；本批也不含 RAM 计时。义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

/-- 塔单调：`k ≤ k' ⟹ tpow k ≤ tpow k'`。 -/
theorem tpow_mono : Monotone tpow := by
  intro a b hab
  induction b with
  | zero =>
    have h : a = 0 := Nat.le_zero.mp hab
    rw [h]
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le hab with hlt | heq
    · have h1 : tpow a ≤ tpow b := ih (Nat.lt_succ_iff.mp hlt)
      have h2 : tpow b ≤ tpow (b + 1) := by
        show tpow b ≤ 2 ^ tpow b
        exact le_of_lt Nat.lt_two_pow_self
      exact le_trans h1 h2
    · rw [heq]

/-- 塔至少线性增长：`k ≤ tpow k`。 -/
theorem lt_tpow (k : ℕ) : k ≤ tpow k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h2 : tpow k < 2 ^ tpow k := Nat.lt_two_pow_self
    show k + 1 ≤ 2 ^ tpow k
    omega

/-- **层函数**：满足 `tpow k ≤ sz v` 的最大 `k`（Tarjan 层，塔阈值版）。 -/
def lev (sz : V → ℕ) [Fintype V] (v : V) : ℕ :=
  Nat.findGreatest (fun k => tpow k ≤ sz v) (sz v)

/-- 层不超过规模（因为 `tpow k ≥ k`）。 -/
theorem lev_le [Fintype V] (sz : V → ℕ) (v : V) : lev sz v ≤ sz v :=
  Nat.findGreatest_le _

/-- **层下界**：`tpow (lev v) ≤ sz v`。 -/
theorem lev_spec [Fintype V] {sz : V → ℕ} {v : V} (h1 : 1 ≤ sz v) :
    tpow (lev sz v) ≤ sz v := by
  by_cases h0 : lev sz v = 0
  · rw [h0]
    exact le_trans (le_of_eq tpow_zero) h1
  · exact ((Nat.findGreatest_eq_iff (m := lev sz v) (k := sz v)
      (P := fun k => tpow k ≤ sz v)).mp rfl).2.1 h0

/-- **层上界**：`sz v < tpow (lev v + 1)`。 -/
theorem lev_lt [Fintype V] {sz : V → ℕ} {v : V} (_h1 : 1 ≤ sz v) :
    sz v < tpow (lev sz v + 1) := by
  by_cases hb : lev sz v + 1 ≤ sz v
  · have hno : ¬ (tpow (lev sz v + 1) ≤ sz v) :=
      ((Nat.findGreatest_eq_iff (m := lev sz v) (k := sz v)
        (P := fun k => tpow k ≤ sz v)).mp rfl).2.2 (Nat.lt_succ_self _) hb
    omega
  · push Not at hb
    have := lt_tpow (lev sz v + 1)
    omega

/-- **夹逼 ⟹ 层相等**。 -/
theorem lev_eq_of [Fintype V] {sz : V → ℕ} {v : V} {k : ℕ}
    (hlo : tpow k ≤ sz v) (hhi : sz v < tpow (k + 1)) : lev sz v = k := by
  have h1 : 1 ≤ sz v := by
    rw [← tpow_zero]
    exact le_trans (tpow_pos 0) (le_trans (tpow_mono (Nat.zero_le k)) hlo)
  have hle : k ≤ lev sz v := by
    have hk : k ≤ sz v := le_trans (lt_tpow k) hlo
    exact Nat.le_findGreatest hk hlo
  have hge : lev sz v ≤ k := by
    by_contra hgt
    push Not at hgt
    have hP := lev_spec (sz := sz) (v := v) h1
    have hm : tpow (k + 1) ≤ tpow (lev sz v) := tpow_mono (Nat.succ_le_of_lt hgt)
    omega
  omega

/-- **层单调**：规模不减则层不减。 -/
theorem lev_mono [Fintype V] {sz : V → ℕ} {v w : V} (h : sz v ≤ sz w) (h1 : 1 ≤ sz v) :
    lev sz v ≤ lev sz w := by
  have hP : tpow (lev sz v) ≤ sz w := le_trans (lev_spec h1) h
  have hk : lev sz v ≤ sz w := le_trans (lev_le sz v) h
  exact Nat.le_findGreatest hk hP

/-- **`log*` 定额**：规模不超过 `|V|` 时层不超过 `log* |V|`。 -/
theorem lev_le_lgStar [Fintype V] {sz : V → ℕ} {v : V} (h1 : 1 ≤ sz v)
    (hcard : sz v ≤ Fintype.card V) : lev sz v ≤ lgStar (Fintype.card V) := by
  have hc : 1 ≤ Fintype.card V := le_trans h1 hcard
  rw [lgStar_ge_iff hc]
  exact le_trans (lev_spec h1) hcard

end Session

/-! ## 具体层值（`Unit` 上的常量规模表） -/

/-- 规模 1 ⟹ 层 0。 -/
theorem lev_one : Session.lev (fun _ : Unit => 1) () = 0 :=
  Session.lev_eq_of (sz := fun _ : Unit => 1) (v := ()) (k := 0) (by decide) (by decide)

/-- 规模 2 ⟹ 层 1。 -/
theorem lev_two : Session.lev (fun _ : Unit => 2) () = 1 :=
  Session.lev_eq_of (sz := fun _ : Unit => 2) (v := ()) (k := 1) (by decide) (by decide)

/-- 规模 3 ⟹ 层 1。 -/
theorem lev_three : Session.lev (fun _ : Unit => 3) () = 1 :=
  Session.lev_eq_of (sz := fun _ : Unit => 3) (v := ()) (k := 1) (by decide) (by decide)

/-- 规模 4 ⟹ 层 2。 -/
theorem lev_four : Session.lev (fun _ : Unit => 4) () = 2 :=
  Session.lev_eq_of (sz := fun _ : Unit => 4) (v := ()) (k := 2) (by decide) (by decide)

/-- 规模 16 ⟹ 层 3。 -/
theorem lev_sixteen : Session.lev (fun _ : Unit => 16) () = 3 :=
  Session.lev_eq_of (sz := fun _ : Unit => 16) (v := ()) (k := 3) (by decide) (by
    show 16 < tpow 4
    rw [tpow_four]
    decide)

/-- 规模 65536 ⟹ 层 4（`tpow 5 = 2^65536` 只能与 `Nat.lt_two_pow_self` 比）。 -/
theorem lev_65536 : Session.lev (fun _ : Unit => 65536) () = 4 :=
  Session.lev_eq_of (sz := fun _ : Unit => 65536) (v := ()) (k := 4) (by decide) (by
    show 65536 < 2 ^ 65536
    exact Nat.lt_two_pow_self)

/-- 层 ≤ `log*`：规模 65536 的点层 4 ≤ `log* (65536 + 1)` 之外的实例化示范。 -/
theorem lev_card_bound : Session.lev (fun _ : Fin 1 => 1) 0 ≤ lgStar (Fintype.card (Fin 1)) :=
  Session.lev_le_lgStar (sz := fun _ : Fin 1 => 1) (v := 0) (by decide) (by decide)

end DLMST
