import DLMST.LogStarTower

/-!
# 第三百七十九批：塔阈值与 `log*` 的等价刻画（TowerThreshold）

`log*` 的语义是「翻几次 `log₂` 才到 ≤1」。本批把它与**塔** `a₀ = 1, a_{k+1} = 2^{a_k}`
严格对应起来——这正是逆 Ackermann 分析里「层」的离散骨架：

* `tpow`：塔函数（可计算，结构递归）；`tpow_pos : 1 ≤ tpow k`；
* **`lgStar_tpow : log* (tpow k) = k`**（逐层套第 378 批 `lgStar_two_pow`）；
* **`lgStar_le_of_le_tpow`**：`a ≤ tpow k ⟹ log* a ≤ k`（单调 + 塔值）；
* **`tpow_le_of_lgStar_le`**：`1 ≤ a`、`k ≤ log* a ⟹ tpow k ≤ a`
  （对 `k` 归纳：`a ≥ 2` 时递归式给 `k ≤ log* (log₂ a)`，归纳假设给 `tpow k ≤ log₂ a`，
  再 `2^{tpow k} ≤ 2^{log₂ a} ≤ a`，末步是 `Nat.log2_self_le`）；
* **`lgStar_ge_iff`**：`1 ≤ a` 时 `k ≤ log* a ↔ tpow k ≤ a`——**塔阈值恰好刻画 `log*`**；
* 塔值实例 `tpow 0..5 = 1, 2, 4, 16, 65536, 2^65536`，并重推 `log* 65536 = 4`、
  `log* (2^65536) = 5`（与第 377/378 批交叉核对）。

**边界（诚实）**：这是 α 分析的**层骨架**，不是 α 分摊本体；把层接到
「合并+查找混合序列」的 Tarjan 势论证仍未写；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

/-- 塔：`tpow 0 = 1`，`tpow (k+1) = 2 ^ (tpow k)`。 -/
def tpow : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ tpow k

/-- 塔恒正。 -/
theorem tpow_pos : ∀ k, 1 ≤ tpow k
  | 0 => le_rfl
  | _ + 1 => Nat.one_le_two_pow

/-- **塔值就是 `log*` 的层**：`log* (tpow k) = k`。 -/
theorem lgStar_tpow : ∀ k, lgStar (tpow k) = k
  | 0 => lgStar_one
  | k + 1 => by
    show lgStar (2 ^ tpow k) = k + 1
    rw [lgStar_two_pow (tpow_pos k), lgStar_tpow k]

/-- `a ≤ tpow k ⟹ log* a ≤ k`。 -/
theorem lgStar_le_of_le_tpow {a k : ℕ} (h : a ≤ tpow k) : lgStar a ≤ k := by
  have h1 : lgStar a ≤ lgStar (tpow k) := lgStar_mono h
  rw [lgStar_tpow] at h1
  exact h1

/-- **反向**：`1 ≤ a`、`k ≤ log* a ⟹ tpow k ≤ a`。 -/
theorem tpow_le_of_lgStar_le : ∀ k a, 1 ≤ a → k ≤ lgStar a → tpow k ≤ a
  | 0, a, ha, _ => ha
  | k + 1, a, ha, hk => by
    have h0 : ¬ a ≤ 1 := by
      intro hle
      have hz : lgStar a = 0 := by
        rw [lgStar_eq]
        exact ite_eq_left hle
      omega
    have ha2 : 2 ≤ a := by omega
    have h1 : lgStar a = 1 + lgStarAux (Nat.log2 a) (Nat.log2 a) := by
      rw [lgStar_eq]
      exact ite_eq_right h0
    have h2 : lgStarAux (Nat.log2 a) (Nat.log2 a) = lgStar (Nat.log2 a) := by
      unfold lgStar
      rfl
    have hk' : k ≤ lgStar (Nat.log2 a) := by omega
    have hlog1 : 1 ≤ Nat.log2 a := (Nat.le_log2 (by omega)).mpr (by omega)
    have ih := tpow_le_of_lgStar_le k (Nat.log2 a) hlog1 hk'
    show 2 ^ tpow k ≤ a
    have hpk : 2 ^ tpow k ≤ 2 ^ (Nat.log2 a) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) ih
    have hla : 2 ^ (Nat.log2 a) ≤ a := Nat.log2_self_le (by omega)
    omega

/-- `tpow k ≤ a ⟹ k ≤ log* a`（单调向上）。 -/
theorem le_lgStar_of_tpow_le {a k : ℕ} (h : tpow k ≤ a) : k ≤ lgStar a := by
  have h1 : lgStar (tpow k) ≤ lgStar a := lgStar_mono h
  rw [lgStar_tpow] at h1
  exact h1

/-- **塔阈值刻画 `log*`**：`1 ≤ a` 时 `k ≤ log* a ↔ tpow k ≤ a`。 -/
theorem lgStar_ge_iff {a k : ℕ} (ha : 1 ≤ a) : k ≤ lgStar a ↔ tpow k ≤ a :=
  ⟨tpow_le_of_lgStar_le k a ha, le_lgStar_of_tpow_le⟩

/-! ## 塔值实例 -/

theorem tpow_zero : tpow 0 = 1 := rfl

theorem tpow_one : tpow 1 = 2 := by decide

theorem tpow_two : tpow 2 = 4 := by decide

theorem tpow_three : tpow 3 = 16 := by decide

theorem tpow_four : tpow 4 = 65536 := by decide

theorem tpow_five : tpow 5 = 2 ^ 65536 := by
  show 2 ^ tpow 4 = 2 ^ 65536
  rw [tpow_four]

/-- 重推 `log* 65536 = 4`（与第 377 批一致）。 -/
theorem lgStar_65536_again : lgStar 65536 = 4 := by
  have h := lgStar_tpow 4
  rw [tpow_four] at h
  exact h

/-- 重推 `log* (2^65536) = 5`（与第 378 批一致）。 -/
theorem lgStar_2_pow_65536_again : lgStar (2 ^ 65536) = 5 := by
  have h := lgStar_tpow 5
  rw [tpow_five] at h
  exact h

/-- 阈值实例：`3 ≤ log* 65536` 的塔侧见证是 `16 ≤ 65536`。 -/
theorem tpow_le_65536 : tpow 3 ≤ 65536 := by
  rw [tpow_three]
  decide

end DLMST