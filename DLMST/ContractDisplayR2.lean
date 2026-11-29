import DLMST.ContractDisplayStop

/-!
# 第 309 批：T5——§4 → §3.6 的显示接口（R2：形状与常数，绕开 `hUkid` 冲突）

`ContractStrategy` 已证明 §4 与 §3.6 的**孩子输入**接口不可能相同：`CallOut.hUkid` 要求孩子
边被支持，而 §4 收缩恰好把孩子输入取为不支持的交错边
（`CallOut.not_subset_kidE_of_crossE`、`CallOut.not_mem_kidE_of_phase`）。那是**无解冲突**，
不是待补证明。

本批走另一条（可满足的）接口：§4 的**显示本身**并不需要 `hUkid`——它活在 `ContractOut`／
`answer` 上。把 §4 的输出界 `3|answer| ≤ 4|P|`（`answer_card_le_third_bd`）与 `|P| ≤ 2|E₀|`
合成 §3.6 显示的形状：

* `contract_answer_display`：`|answer| ≤ (1/8)|E₀| + 2√(|E₀||P|)`。
* `contract_display_shape`：对任意 `C ≥ 2`，`|answer| ≤ (1/8)|E₀| + C√(|E₀||P|)`——
  即 §3.6 三桶显示在「保留桶＝§4 答案、其余两桶为空」读法下的确切形式。
* `contract_display_r2`：附带 §3.6 分支递推的两个常数条件可满足性
  （`ε = 1/8 ≤ 1/8`、`C·2/2^4 ≤ 3/8`，即 4 个收缩相位足够）。

**边界**：这是**形状与常数**的接口，不是「§4 的孩子数据接进 §3.6」——后者被上面的无解
冲突封死。`hact` 仍是有界激活（第 296 批的停止形式），B1 其余、B2 不变；本批不引入任何
新假设，全部由 `ContractDisplayStop` 的已验证定理推出。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

/-- **§4 的答案满足 §3.6 的显示形状（常数 2）**：`3|answer| ≤ 4|P|` 与 `|P| ≤ 2|E₀|` 给出
`|answer| ≤ (1/8)|E₀| + 2√(|E₀||P|)`。系数来自 `4/3 = 61/48 + 1/16 ≤ √2 + 1/16`。 -/
theorem contract_answer_display {G : WGraph V E} {P : Finset V} {E₀ : Finset E} (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ)) :
    ((answer G P E₀ D ∅).card : ℝ) ≤
      (1 / 8) * (E₀.card : ℝ) + 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
  have hA : 3 * ((answer G P E₀ D ∅).card : ℝ) ≤ 4 * (P.card : ℝ) := by
    exact_mod_cast answer_card_le_third_bd (G := G) (P := P) (E₀ := E₀) hPE D hact (le_refl D)
  have hn0 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
  have hm : (P.card : ℝ) / 2 ≤ (E₀.card : ℝ) := by linarith
  have hs1 : (P.card : ℝ) / Real.sqrt 2 ≤ Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
    have hsq : ((P.card : ℝ) / Real.sqrt 2) ^ 2 ≤ (E₀.card : ℝ) * (P.card : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [hm, hn0]
    have h1 : Real.sqrt (((P.card : ℝ) / Real.sqrt 2) ^ 2) ≤
        Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hs2 : (61 / 48 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (61 / 48 : ℝ) = Real.sqrt ((61 / 48) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h_eq : 2 * ((P.card : ℝ) / Real.sqrt 2) = Real.sqrt 2 * (P.card : ℝ) := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2r : Real.sqrt 2 * (P.card : ℝ) ≤
      2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
    rw [← h_eq]
    linarith [hs1]
  have hs2n : (61 / 48) * (P.card : ℝ) ≤ Real.sqrt 2 * (P.card : ℝ) :=
    mul_le_mul_of_nonneg_right hs2 hn0
  nlinarith [hA, hs2n, h2r, hm, hn0]

/-- **§3.6 显示形状，任意 `C ≥ 2`**：`|answer| ≤ (1/8)|E₀| + C√(|E₀||P|)`。 -/
theorem contract_display_shape {G : WGraph V E} {P : Finset V} {E₀ : Finset E} (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ)) {C : ℝ} (hC : 2 ≤ C) :
    ((answer G P E₀ D ∅).card : ℝ) ≤
      (1 / 8) * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
  have h := contract_answer_display (G := G) (P := P) (E₀ := E₀) D hPE hact hnm
  have hroot : (0 : ℝ) ≤ Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := Real.sqrt_nonneg _
  have h2C : 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) ≤
      C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) :=
    mul_le_mul_of_nonneg_right hC hroot
  linarith

/-- **两个常数条件可满足**：`ε = 1/8` 满足 `ε ≤ 1/8`；`C = 2` 配 4 个收缩相位满足
`C·2/2^j ≤ 3/8`（即 `1/4 ≤ 3/8`）。 -/
theorem contract_display_r2_constants :
    ((1 / 8 : ℝ) ≤ 1 / 8) ∧ (2 * 2 / (2 : ℝ) ^ 4 ≤ 3 / 8) := by
  constructor
  · norm_num
  · norm_num

/-- **R2 接口定理**：§4 的答案占据 §3.6 显示的三桶（保留桶），形状与常数同时成立。 -/
theorem contract_display_r2 {G : WGraph V E} {P : Finset V} {E₀ : Finset E} (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ)) :
    ((answer G P E₀ D ∅).card : ℝ) ≤
        (1 / 8) * (E₀.card : ℝ) + 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) ∧
      (1 / 8 : ℝ) ≤ 1 / 8 ∧ (2 * 2 / (2 : ℝ) ^ 4 ≤ 3 / 8) :=
  ⟨contract_answer_display (G := G) (P := P) (E₀ := E₀) D hPE hact hnm,
    contract_display_r2_constants⟩

end DLMST