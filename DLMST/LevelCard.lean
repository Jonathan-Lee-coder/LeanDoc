import DLMST.LevelSplit
import DLMST.RankCount

/-!
# 第四百二十六批：层类顶点数的几何衰减（LevelCard）

边界（ii）的跨查找记账需要「第 `ℓ` 层只出现 `|V| / tpow ℓ` 个块」。
块根的上一层输入是**层类顶点数**：本批给出可机检的几何衰减：

* 求和工具：`sum_range_add'`（区间拆分，自证）、`div_pow_shift`（`X/2^(a+j) = X/2^a/2^j`）、
  **`geom_div_aux`**（`Σ_{j<m} Y/2^j ≤ 2Y − 2(Y/2^m)`，对 `m` 归纳、用 `Nat.div_add_mod`
  处理取整）与 **`geom_div_le`**（`Σ_{j<m} Y/2^j ≤ 2Y`）；
* **`log2_lt_tpow_of_lev`**：`lev sz v = ℓ` ⟹ `log₂ (sz v) < tpow ℓ`（层上界 `lev_lt`
  与 `Nat.log2_lt` 对接）；
* **`tpow_le_log2_of_lev`**：`ℓ ≥ 1`、`lev sz v = ℓ` ⟹ `tpow (ℓ−1) ≤ log₂ (sz v)`
  （层下界 `lev_spec` 与 `Nat.le_log2` 对接）；
* `levelClass sz ℓ`（层恰为 `ℓ` 的顶点集）、`levelFiber sz ℓ r`（其中秩 `log₂ = r` 的纤维）；
* **`levelClass_card_mul_le`**：`SizeInv + 无环 + MassInv` 下
  **`(levelClass sz ℓ).card · tpow ℓ ≤ 2 · |V|`**——每层顶点数按 `1/tpow ℓ` 衰减；
* `levelClass_card_le`：除法形 `(levelClass sz ℓ).card ≤ 2·|V| / tpow ℓ`；
* `LSS` 包装：`LSS.levelClass_card_mul_le`（直接落在冻结森林 `f` 上）。

证明骨架：按 `log₂` 秩把层类拆成纤维（`card_eq_sum_card_fiberwise`），纤维 ⊆ 秩类、
`class_card_le` 给 `≤ |V|/2^r`；窗口下界 `tpow (ℓ−1) ≤ r` 让 `r < tpow (ℓ−1)` 的纤维为空，
余下 `Σ_{j} (|V|/2^tpow(ℓ−1))/2^j ≤ 2·(|V|/2^tpow(ℓ−1))`，最后乘回
`tpow ℓ = 2^tpow(ℓ−1)`。

实例（非空洞）：`Fin 4` 常函数 `demoP ≡ 2`（`sz = 4` 与 `1`）上层 `0` 与层 `2`
的界落位；`lev demoSz 2 = 2`、`lev demoSz 0 = 0` 机检。

**边界（诚实）**：本批只给**层类顶点数**的几何界。真正把 `O(m α)` 收口的
**块融合计数**（每层融合次数 ≤ 块数，`Σ_ℓ #块 ≤ 4|V|`，再接第 395/407 批的
`T(m,r)` 递推与 `iter_logStar`）**仍未写**（~150–300 行，2–3 批）；`MassInv` 仍是
显式语义假设；本批不含 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 求和工具 -/

/-- 区间拆分：`Σ_{i<k+d} f i = Σ_{i<k} f i + Σ_{j<d} f (k+j)`。 -/
theorem sum_range_add' (f : ℕ → ℕ) (k d : ℕ) :
    (∑ i ∈ Finset.range (k + d), f i)
      = (∑ i ∈ Finset.range k, f i) + ∑ i ∈ Finset.range d, f (k + i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

/-- 幂移位：`X / 2^(a+j) = X / 2^a / 2^j`。 -/
theorem div_pow_shift (X a j : ℕ) : X / 2 ^ (a + j) = X / 2 ^ a / 2 ^ j := by
  rw [Nat.div_div_eq_div_mul, pow_add]

/-- 几何取整和：`Σ_{j<m} Y/2^j ≤ 2Y − 2(Y/2^m)`。 -/
theorem geom_div_aux (Y : ℕ) :
    ∀ m : ℕ, (∑ j ∈ Finset.range m, Y / 2 ^ j) ≤ 2 * Y - 2 * (Y / 2 ^ m)
  | 0 => by
    show (0 : ℕ) ≤ 2 * Y - 2 * (Y / 2 ^ 0)
    simp
  | m + 1 => by
    rw [Finset.sum_range_succ]
    have hs := geom_div_aux Y m
    have h1 : Y / 2 ^ (m + 1) = Y / 2 ^ m / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [h1]
    have h2 : 2 * (Y / 2 ^ m / 2) + (Y / 2 ^ m) % 2 = Y / 2 ^ m := Nat.div_add_mod _ 2
    have h3 : (Y / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have h4 : Y / 2 ^ m ≤ Y := Nat.div_le_self _ _
    omega

/-- 几何取整和的上界：`Σ_{j<m} Y/2^j ≤ 2Y`。 -/
theorem geom_div_le (Y m : ℕ) : (∑ j ∈ Finset.range m, Y / 2 ^ j) ≤ 2 * Y := by
  have h := geom_div_aux Y m
  omega

/-! ## 层与 `log₂` 秩的窗口对接 -/

/-- 层上界对接：`lev = ℓ` ⟹ `log₂ (sz v) < tpow ℓ`。 -/
theorem log2_lt_tpow_of_lev {sz : V → ℕ} {v : V} {ℓ : ℕ} (hpos : 1 ≤ sz v)
    (hlev : lev sz v = ℓ) : Nat.log2 (sz v) < tpow ℓ := by
  have hne : sz v ≠ 0 := by omega
  rw [Nat.log2_lt hne]
  have h := lev_lt (sz := sz) (v := v) hpos
  rw [hlev] at h
  rwa [show tpow (ℓ + 1) = 2 ^ tpow ℓ from rfl] at h

/-- 层下界对接：`ℓ ≥ 1`、`lev = ℓ` ⟹ `tpow (ℓ−1) ≤ log₂ (sz v)`。 -/
theorem tpow_le_log2_of_lev {sz : V → ℕ} {v : V} {ℓ : ℕ} (hpos : 1 ≤ sz v)
    (hℓ : 1 ≤ ℓ) (hlev : lev sz v = ℓ) : tpow (ℓ - 1) ≤ Nat.log2 (sz v) := by
  have hne : sz v ≠ 0 := by omega
  rw [Nat.le_log2 hne]
  have h := lev_spec (sz := sz) (v := v) hpos
  rw [hlev] at h
  have hpow : tpow ℓ = 2 ^ tpow (ℓ - 1) := by
    have h' : ℓ - 1 + 1 = ℓ := Nat.succ_pred_eq_of_pos hℓ
    rw [← h']
    rfl
  rwa [hpow] at h

/-! ## 层类与纤维 -/

/-- 层类：层恰为 `ℓ` 的顶点集。 -/
noncomputable def levelClass (sz : V → ℕ) (ℓ : ℕ) : Finset V :=
  Finset.univ.filter (fun v => lev sz v = ℓ)

/-- 层类的成员刻画。 -/
theorem mem_levelClass {sz : V → ℕ} {ℓ : ℕ} {v : V} :
    v ∈ levelClass sz ℓ ↔ lev sz v = ℓ := by
  rw [levelClass, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- 层类按秩 `log₂` 的纤维。 -/
noncomputable def levelFiber (sz : V → ℕ) (ℓ r : ℕ) : Finset V :=
  (levelClass sz ℓ).filter (fun v => Nat.log2 (sz v) = r)

/-- 纤维的成员刻画。 -/
theorem mem_levelFiber {sz : V → ℕ} {ℓ r : ℕ} {v : V} :
    v ∈ levelFiber sz ℓ r ↔ (lev sz v = ℓ ∧ Nat.log2 (sz v) = r) := by
  rw [levelFiber, Finset.mem_filter, mem_levelClass]

/-! ## 主定理：层类顶点数的几何衰减 -/

/-- **层类计数**：`(levelClass sz ℓ).card · tpow ℓ ≤ 2 · |V|`。 -/
theorem levelClass_card_mul_le {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (hmass : MassInv p sz) (ℓ : ℕ) :
    (levelClass sz ℓ).card * tpow ℓ ≤ 2 * Fintype.card V := by
  rcases Nat.eq_zero_or_pos ℓ with h0 | hℓ
  · subst h0
    have h1 : (levelClass sz 0).card ≤ Fintype.card V := Finset.card_le_univ _
    show (levelClass sz 0).card * 1 ≤ 2 * Fintype.card V
    omega
  · set a₀ := tpow (ℓ - 1) with ha₀
    set a := tpow ℓ with ha
    -- 层类的 `log₂` 秩落在 `range a`
    have hmap : ∀ v ∈ levelClass sz ℓ, Nat.log2 (sz v) ∈ Finset.range a := by
      intro v hv
      rw [Finset.mem_range, ha]
      exact log2_lt_tpow_of_lev (hwf.pos v) (mem_levelClass.mp hv)
    have hpart : (levelClass sz ℓ).card
        = ∑ r ∈ Finset.range a, (levelFiber sz ℓ r).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    have ha₀a : a₀ ≤ a := tpow_mono (Nat.sub_le ℓ 1)
    have hsplit :
        (∑ r ∈ Finset.range a, (levelFiber sz ℓ r).card)
          = (∑ r ∈ Finset.range a₀, (levelFiber sz ℓ r).card)
            + ∑ j ∈ Finset.range (a - a₀), (levelFiber sz ℓ (a₀ + j)).card := by
      have h := sum_range_add' (fun r => (levelFiber sz ℓ r).card) a₀ (a - a₀)
      rwa [Nat.add_sub_of_le ha₀a] at h
    -- 头段为空：秩下界 `tpow (ℓ−1) ≤ r`
    have hhead : (∑ r ∈ Finset.range a₀, (levelFiber sz ℓ r).card) = 0 := by
      refine Finset.sum_eq_zero (fun r hr => ?_)
      have hempty : levelFiber sz ℓ r = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr (fun v hv hlog => ?_)
        have hlow := tpow_le_log2_of_lev (sz := sz) (v := v) (hwf.pos v) hℓ
          (mem_levelClass.mp hv)
        rw [← ha₀] at hlow
        have hr' : r < a₀ := Finset.mem_range.mp hr
        omega
      rw [hempty]
      simp
    -- 尾段几何界
    have htail : (∑ j ∈ Finset.range (a - a₀), (levelFiber sz ℓ (a₀ + j)).card)
        ≤ 2 * (Fintype.card V / 2 ^ a₀) := by
      have step : ∀ j ∈ Finset.range (a - a₀),
          (levelFiber sz ℓ (a₀ + j)).card ≤ Fintype.card V / 2 ^ a₀ / 2 ^ j := by
        intro j _
        have h1 : (levelFiber sz ℓ (a₀ + j)).card ≤ (rankClass sz (a₀ + j)).card := by
          apply Finset.card_le_card
          intro v hv
          rw [mem_levelFiber] at hv
          rw [rankClass, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hv.2⟩
        have h2 : (rankClass sz (a₀ + j)).card ≤ Fintype.card V / 2 ^ (a₀ + j) :=
          class_card_le hwf hac hmass (a₀ + j)
        have h3 : Fintype.card V / 2 ^ (a₀ + j) = Fintype.card V / 2 ^ a₀ / 2 ^ j :=
          div_pow_shift _ _ _
        omega
      calc (∑ j ∈ Finset.range (a - a₀), (levelFiber sz ℓ (a₀ + j)).card)
          ≤ ∑ j ∈ Finset.range (a - a₀), Fintype.card V / 2 ^ a₀ / 2 ^ j :=
            Finset.sum_le_sum step
        _ ≤ 2 * (Fintype.card V / 2 ^ a₀) := geom_div_le _ _
    have hcard : (levelClass sz ℓ).card ≤ 2 * (Fintype.card V / 2 ^ a₀) := by
      rw [hpart, hsplit, hhead, Nat.zero_add]
      exact htail
    -- 乘回 `tpow ℓ = 2 ^ a₀`
    have hpow : tpow ℓ = 2 ^ a₀ := by
      have h' : ℓ - 1 + 1 = ℓ := Nat.succ_pred_eq_of_pos hℓ
      rw [← h', ha₀]
      rfl
    rw [ha, hpow]
    calc (levelClass sz ℓ).card * 2 ^ a₀
        ≤ (2 * (Fintype.card V / 2 ^ a₀)) * 2 ^ a₀ := Nat.mul_le_mul_right _ hcard
      _ = 2 * ((Fintype.card V / 2 ^ a₀) * 2 ^ a₀) := Nat.mul_assoc _ _ _
      _ ≤ 2 * Fintype.card V := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- 除法形：`(levelClass sz ℓ).card ≤ 2·|V| / tpow ℓ`。 -/
theorem levelClass_card_le {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (hmass : MassInv p sz) (ℓ : ℕ) :
    (levelClass sz ℓ).card ≤ 2 * Fintype.card V / tpow ℓ :=
  (Nat.le_div_iff_mul_le (tpow_pos ℓ)).mpr (levelClass_card_mul_le hwf hac hmass ℓ)

/-- 双层态：冻结森林上的层类计数（经 `f`）。 -/
theorem LSS.levelClass_card_mul_le (L : LSS V) (ℓ : ℕ) :
    (levelClass L.sz ℓ).card * tpow ℓ ≤ 2 * Fintype.card V :=
  _root_.DLMST.Session.levelClass_card_mul_le L.sinv L.acf L.mass ℓ

end Session

/-! ## 实例：`Fin 4` 常函数上两个层的界 -/

namespace LevelCardDemo

open Session

/-- 层 `0` 的界落位。 -/
theorem demo_level_zero :
    (levelClass demoSz 0).card * tpow 0 ≤ 2 * Fintype.card (Fin 4) :=
  levelClass_card_mul_le demo_size (OrbitAcyclic_const 2) demo_mass 0

/-- 层 `2` 的界落位。 -/
theorem demo_level_two :
    (levelClass demoSz 2).card * tpow 2 ≤ 2 * Fintype.card (Fin 4) :=
  levelClass_card_mul_le demo_size (OrbitAcyclic_const 2) demo_mass 2

/-- 层 `2` 上恰有一个顶点（规模 `4` 的 `2`）。 -/
theorem demo_two_lev : lev demoSz (2 : Fin 4) = 2 := by decide

/-- 层 `0` 上 `0` 的层值为零（规模 `1`）。 -/
theorem demo_zero_lev : lev demoSz (0 : Fin 4) = 0 := by decide

/-- 实例上的除法形界：`2` 个以上不出现——层 `2` 计数 ≤ `8 / 4 = 2`。 -/
theorem demo_level_two_div :
    (levelClass demoSz 2).card ≤ 2 * Fintype.card (Fin 4) / tpow 2 :=
  levelClass_card_le demo_size (OrbitAcyclic_const 2) demo_mass 2

end LevelCardDemo

end DLMST
