import DLMST.LooseCall
import DLMST.LooseContract
import DLMST.LooseRounds

/-!
# 第 313 批：LooseCall 的 §3.6 显示与 §4 数值输入接线

第 310–312 批建立了宽松接口及其两侧实例（驱动与 §4）。本批把**显示层**接上：

* `LooseCall.lhs_le_display`：对任意 `LooseCall`，若
  1. 孩子输入 ⊆ `U`（`Σ|kid| ≤ |U|`，分节版论文 `2W` 的方向），
  2. `|P| ≤ 2|E₀|`，
  3. `|U| ≤ 10 t² √(|E₀||P|) + 4|E₀|/t`（§3.3 的保留集计数形状），
  则 `|F| + |U| + Σ|kid| ≤ (8/t)|E₀| + (√2 + 20t²)√(|E₀||P|)`
  ——正是 §3.6 显示 `ε|E₀| + C√(|E₀||P|)` 的形状，`ε = 8/t`，`C = √2 + 20t²`
  （`|F| ≤ |P| ≤ √2√(|E₀||P|)` 由 `|P| ≤ 2|E₀|` 平方开根）；
* `LooseCall.lhs_le_display_of_eps`：任意 `ε ≥ 8/t`、`C ≥ √2 + 20t²` 的形状版本；
* `ContractOut.lhs_le_display`／**`ContractOut.answer_le_display`**：§4 节点实例化——
  §4 的应答 `answer` 满足 §3.6 的显示形状。这闭合「4 ↔ 3.6」的数值一侧：§4 的孩子（跨边）
  与 `U` 重叠被 `2W` 吸收（`lhs_le_two_U`），`|U|` 由保留集计数供数。

**边界（诚实）**：
- 本批是**单节点**（一次调用）的显示；沿调用链的组装定理是已机检的
  `display_of_strategy_of_nat_counts`（`t_d = γ(d+1)³`），本批不重复。
- `|U|` 的上界作为前提（§3.3 的计数形状）；把 §3.3 的 `lost` 计数产成此前提是历史侧接口
  （`card_U_le_lost` 等已机检），不在本批。
- 驱动的 `LooseCall` 孩子不 ⊆ `U`（派发边含被支持者），故走 311 的
  `toLoose_lhs_le_inp`→B1(ii) 路线，不走本批的 `2W` 路线——两条路线在 `display_of_strategy_of_nat_counts`
  的 `hrounds` 前提中合流。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace LooseCall

variable {ι : Type*} [Fintype ι] (L : LooseCall G ι)

/-- **§3.6 display from the retained-set count (the `2W` route).** -/
theorem lhs_le_display
    (hkidU : ∀ i, L.kidE i ⊆ L.U)
    (hnm : (L.P.card : ℝ) ≤ 2 * (L.E₀.card : ℝ))
    {t : ℕ} (ht : 0 < t)
    (hU : (L.U.card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) +
        4 * (L.E₀.card : ℝ) / (t : ℝ)) :
    (L.F.card : ℝ) + (L.U.card : ℝ) + ((∑ i, (L.kidE i).card : ℕ) : ℝ) ≤
      (8 / (t : ℝ)) * (L.E₀.card : ℝ) +
        (Real.sqrt 2 + 20 * (t : ℝ) ^ 2) *
          Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) := by
  have hreal : (L.F.card : ℝ) + (L.U.card : ℝ) + ((∑ i, (L.kidE i).card : ℕ) : ℝ)
      ≤ (L.F.card : ℝ) + 2 * (L.U.card : ℝ) := by
    have hcast : ((L.F.card + L.U.card + ∑ i, (L.kidE i).card : ℕ) : ℝ)
        ≤ ((L.F.card + 2 * L.U.card : ℕ) : ℝ) := by
      exact_mod_cast L.lhs_le_two_U hkidU
    push_cast at hcast ⊢
    linarith
  have hn0 : (0 : ℝ) ≤ (L.P.card : ℝ) := Nat.cast_nonneg _
  have hm : (L.P.card : ℝ) / 2 ≤ (L.E₀.card : ℝ) := by linarith
  have hsq : ((L.P.card : ℝ) / Real.sqrt 2) ^ 2 ≤ (L.E₀.card : ℝ) * (L.P.card : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [hm, hn0]
  have hs1 : (L.P.card : ℝ) / Real.sqrt 2 ≤
      Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) := by
    have h1 : Real.sqrt (((L.P.card : ℝ) / Real.sqrt 2) ^ 2) ≤
        Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have h2p : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have heq : Real.sqrt 2 * ((L.P.card : ℝ) / Real.sqrt 2) = (L.P.card : ℝ) := by
    rw [mul_comm (Real.sqrt 2) ((L.P.card : ℝ) / Real.sqrt 2), div_mul_cancel₀ _ h2p.ne']
  have hFle : (L.F.card : ℝ) ≤ (L.P.card : ℝ) := by exact_mod_cast L.hFcard
  have hF : (L.F.card : ℝ) ≤
      Real.sqrt 2 * Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) := by
    calc (L.F.card : ℝ) ≤ (L.P.card : ℝ) := hFle
      _ = Real.sqrt 2 * ((L.P.card : ℝ) / Real.sqrt 2) := heq.symm
      _ ≤ Real.sqrt 2 * Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg 2)
  have hU2 : 2 * (L.U.card : ℝ) ≤
      20 * (t : ℝ) ^ 2 * Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) +
        8 * (L.E₀.card : ℝ) / (t : ℝ) := by
    have h4 : 8 * (L.E₀.card : ℝ) / (t : ℝ) =
        2 * (4 * (L.E₀.card : ℝ) / (t : ℝ)) := by ring
    rw [h4]
    linarith [hU]
  calc (L.F.card : ℝ) + (L.U.card : ℝ) + ((∑ i, (L.kidE i).card : ℕ) : ℝ)
      ≤ (L.F.card : ℝ) + 2 * (L.U.card : ℝ) := hreal
    _ ≤ Real.sqrt 2 * Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) +
        (20 * (t : ℝ) ^ 2 * Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) +
          8 * (L.E₀.card : ℝ) / (t : ℝ)) := by linarith [hF, hU2]
    _ = (8 / (t : ℝ)) * (L.E₀.card : ℝ) +
        (Real.sqrt 2 + 20 * (t : ℝ) ^ 2) *
          Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) := by ring

/-- **The display shape with arbitrary `ε ≥ 8/t` and `C ≥ √2 + 20t²`.** -/
theorem lhs_le_display_of_eps
    (hkidU : ∀ i, L.kidE i ⊆ L.U)
    (hnm : (L.P.card : ℝ) ≤ 2 * (L.E₀.card : ℝ))
    {t : ℕ} (ht : 0 < t)
    (hU : (L.U.card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) +
        4 * (L.E₀.card : ℝ) / (t : ℝ))
    {ε C : ℝ} (hε : 8 / (t : ℝ) ≤ ε) (hC : Real.sqrt 2 + 20 * (t : ℝ) ^ 2 ≤ C) :
    (L.F.card : ℝ) + (L.U.card : ℝ) + ((∑ i, (L.kidE i).card : ℕ) : ℝ) ≤
      ε * (L.E₀.card : ℝ) +
        C * Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) := by
  have hbase := L.lhs_le_display hkidU hnm ht hU
  have hn0 : (0 : ℝ) ≤ (L.E₀.card : ℝ) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) := Real.sqrt_nonneg _
  have h1 : (8 / (t : ℝ)) * (L.E₀.card : ℝ) ≤ ε * (L.E₀.card : ℝ) :=
    mul_le_mul_of_nonneg_right hε hn0
  have h2 : (Real.sqrt 2 + 20 * (t : ℝ) ^ 2) *
      Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) ≤
        C * Real.sqrt ((L.E₀.card : ℝ) * (L.P.card : ℝ)) :=
    mul_le_mul_of_nonneg_right hC hr0
  linarith

end LooseCall

namespace ContractOut

variable (O : ContractOut G)

/-- **§4 node: the display left-hand side** `|F 2| + |U| + |crossE|` obeys the §3.6 shape. -/
theorem lhs_le_display {t : ℕ} (ht : 0 < t)
    (hnm : (O.P.card : ℝ) ≤ 2 * (O.E₀.card : ℝ))
    (hU : ((unsupp G (O.F 2) ∩ O.E₀).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((O.E₀.card : ℝ) * (O.P.card : ℝ)) +
        4 * (O.E₀.card : ℝ) / (t : ℝ)) :
    ((O.F 2).card : ℝ) + ((unsupp G (O.F 2) ∩ O.E₀).card : ℝ) +
        ((crossE G (O.F 2) O.E₀).card : ℝ) ≤
      (8 / (t : ℝ)) * (O.E₀.card : ℝ) +
        (Real.sqrt 2 + 20 * (t : ℝ) ^ 2) *
          Real.sqrt ((O.E₀.card : ℝ) * (O.P.card : ℝ)) := by
  have h := LooseCall.lhs_le_display O.toLoose (fun _ => O.kid_subset_U) hnm ht
    (by rw [O.toLoose_U]; exact hU)
  rw [O.toLoose_U] at h
  have hsum : (∑ i, (O.toLoose.kidE i).card) = (crossE G (O.F 2) O.E₀).card := by
    show (∑ _ : Unit, (crossE G (O.F 2) O.E₀).card) = (crossE G (O.F 2) O.E₀).card
    simp
  rw [hsum] at h
  exact h

/-- **§4's answer obeys the §3.6 display**: `|answer| ≤ (8/t)|E₀| + (√2 + 20t²)√(|E₀||P|)`.
This is the numeric closure of the §4↔§3.6 interface: the child's cross-edge input is charged by the
`2W` route, and the retained set by its §3.3 count. -/
theorem answer_le_display {t : ℕ} (ht : 0 < t)
    (hnm : (O.P.card : ℝ) ≤ 2 * (O.E₀.card : ℝ))
    (hU : ((unsupp G (O.F 2) ∩ O.E₀).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((O.E₀.card : ℝ) * (O.P.card : ℝ)) +
        4 * (O.E₀.card : ℝ) / (t : ℝ)) :
    (O.answer.card : ℝ) ≤
      (8 / (t : ℝ)) * (O.E₀.card : ℝ) +
        (Real.sqrt 2 + 20 * (t : ℝ) ^ 2) *
          Real.sqrt ((O.E₀.card : ℝ) * (O.P.card : ℝ)) := by
  have hsum : (∑ i, (O.toLoose.kidE i).card) = (crossE G (O.F 2) O.E₀).card := by
    show (∑ _ : Unit, (crossE G (O.F 2) O.E₀).card) = (crossE G (O.F 2) O.E₀).card
    simp
  have h1 : (O.answer.card : ℝ) ≤
      ((O.F 2).card : ℝ) + ((crossE G (O.F 2) O.E₀).card : ℝ) := by
    have hcast : O.answer.card ≤ (O.F 2).card + (crossE G (O.F 2) O.E₀).card := by
      have h := O.answer_card_le_lhs
      rw [hsum] at h
      exact h
    exact_mod_cast hcast
  have h2 := O.lhs_le_display ht hnm hU
  have hU0 : (0 : ℝ) ≤ (unsupp G (O.F 2) ∩ O.E₀).card := Nat.cast_nonneg _
  linarith

end ContractOut

end DLMST