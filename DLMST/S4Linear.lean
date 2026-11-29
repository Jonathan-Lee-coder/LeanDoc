import DLMST.ExecCost

/-!
# 第四百七十七批：§4 的递推闭包——不用 Borůvka 后置条件 `hnP` 的潜函数法

第四百四十六批的收尾链把 display 落到每个实例上，再以 `hnP : |P| ≤ 2m/2^{2j}`（Algorithm 2
第 1 行的 2j 次 Borůvka 预处理）逐实例把 `Σ|Eᵢ| ≤ m/8 + C√(mn)` 压成 `Σ|Eᵢ| ≤ m/2`。这条
读数与论文 §4 的账一致（每一层都先跑 k 次 Borůvka，见 `final.pdf` 第 25 页），但 `hnP` 是
**未被建模的接口**：本仓库没有 Borůvka 预处理，所以 `DL` 的实例集里没有"预处理已完成"这一事实，
`hnP` 只能作为论文输入写在表面上。

本批给出第二条完全机检的递推闭包，**不使用 `hnP`**——它只用潜函数

`Φ(P,E₀) = (8k/7)·(m + 2C√(m·n))`，`n = |P|`, `m = |E₀|`，

在策略递推 `costFN (D+1) = k·m + Σᵢ costFN D (kidᵢ)` 下不增。关键两点（都是 `CallOut` 的
既有定理，不是前提）：

* `CallOut.sum_kidE_le`：`Σᵢ|kidEᵢ| ≤ m`（每个边至多传给一个孩子——四桶分割）；
* `CallOut.hshrink`：`4·Σᵢ|kidVᵢ| ≤ n`（§3.6 的 `t²·2nt/r = n/4`）。

于是 `Σᵢ√(mᵢnᵢ) ≤ √(Σmᵢ·Σnᵢ) ≤ √(m·n/4) = √(mn)/2`（Cauchy–Schwarz），而 display 的
`Σᵢ mᵢ ≤ m/8 + C√(mn)` 补上另一半 `C√(mn)`；两半正好凑出 `Φ` 的 `2C√(mn)`。递推步：
`k m + (8k/7)(m/8 + 2C√(mn)) = (8k/7)(m + 2C√(mn))`。

* `sum_sqrt_le_half`、`pot_step` —— 纯算术（Cauchy–Schwarz + `√(mn/4) = √(mn)/2`），
  不含策略项，因此 `isDefEq` 不碰 `Fin ((S P E₀).1)` 的依赖类型；
* `costFN_le_potential` —— 潜函数在任意燃料下成立（纯 `Nat.rec` 归纳，不需要 `Strict`/`Leaf`）；
* `treeCost_le_potential` —— 取燃料 `= |E₀|`；
* `treeCost_linear` —— 根的 `n ≤ 2m`（论文"无孤立点"）把 `√(mn) ≤ √2·m` 收进常数：
  `∃ c' = (8k/7)(1 + 2√2 C), ∀ P E₀, treeCost ≤ c'·|E₀|`。

**边界（诚实）**：这条链的前提只有 display（`hdisp`，由 §3.5/§3.6 的机检主线给出）与逐实例
`n ≤ 2m`（`hnm`，论文"删去孤立点"，可满足且由算法的预处理真正保证；本仓库不建模该预处理，
故列为输入）。它**不**需要 `hnP`、`j`、`hnK`。常数比论文宽松（`C` 以机检的保守值计），但
`∃ c'` 的形状与论文 Theorem 4.1 相同。义务 4 不变。

**更正（第 479 批）**：`hnm` 在此处是**统一**前提（`∀ P E₀`），它在 `P ≠ ∅, E₀ = ∅` 上机检
可反驳（`S4Admissible.not_uniform_nm`），故 `treeCost_linear` 作为定理是空真的。非空真的替换
是 `S4Admissible.treeCost_linear_adm`（display 只对 `Adm` 实例要求 ＋ 孩子保留性 `hpres`；
根的 `n ≤ 2m` 由 `adm_card_le_two_mul` 证明，不再出现在表面）。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **Cauchy–Schwarz 的 `√` 收缩**（纯算术）：若 `Σmᵢ ≤ m` 且 `4·Σnᵢ ≤ n`，则
`Σ√(mᵢnᵢ) ≤ √(mn)/2`。 -/
private lemma sum_sqrt_le_half {ι : Type*} [Fintype ι]
    (ms ns : ι → ℕ) {m n : ℕ}
    (hms : (∑ i, (ms i : ℝ)) ≤ (m : ℝ))
    (hns : 4 * (∑ i, (ns i : ℝ)) ≤ (n : ℝ)) :
    (∑ i, Real.sqrt ((ms i : ℝ) * (ns i : ℝ))) ≤ Real.sqrt ((m : ℝ) * (n : ℝ)) / 2 := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ ∑ i, (ms i : ℝ) := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
  have hN0 : (0 : ℝ) ≤ ∑ i, (ns i : ℝ) := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
  have hcs : (∑ i, Real.sqrt ((ms i : ℝ)) * Real.sqrt ((ns i : ℝ))) ≤
      Real.sqrt (∑ i, (ms i : ℝ)) * Real.sqrt (∑ i, (ns i : ℝ)) :=
    Real.sum_sqrt_mul_sqrt_le Finset.univ
      (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _)
  have hsum : (∑ i, Real.sqrt ((ms i : ℝ) * (ns i : ℝ))) =
      ∑ i, Real.sqrt ((ms i : ℝ)) * Real.sqrt ((ns i : ℝ)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact Real.sqrt_mul (Nat.cast_nonneg (ms i)) _
  rw [hsum]
  have hNs : (∑ i, (ns i : ℝ)) ≤ (n : ℝ) / 4 := by linarith
  have hprod : (∑ i, (ms i : ℝ)) * (∑ i, (ns i : ℝ)) ≤ (m : ℝ) * ((n : ℝ) / 4) :=
    mul_le_mul hms hNs hN0 hm0
  have hq : Real.sqrt ((∑ i, (ms i : ℝ)) * (∑ i, (ns i : ℝ))) ≤
      Real.sqrt ((m : ℝ) * (n : ℝ)) / 2 := by
    refine le_trans (Real.sqrt_le_sqrt hprod) ?_
    rw [show (m : ℝ) * ((n : ℝ) / 4) = ((m : ℝ) * (n : ℝ)) / 4 by ring,
      Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  calc (∑ i, Real.sqrt ((ms i : ℝ)) * Real.sqrt ((ns i : ℝ)))
      ≤ Real.sqrt (∑ i, (ms i : ℝ)) * Real.sqrt (∑ i, (ns i : ℝ)) := hcs
    _ = Real.sqrt ((∑ i, (ms i : ℝ)) * (∑ i, (ns i : ℝ))) :=
        (Real.sqrt_mul hM0 _).symm
    _ ≤ Real.sqrt ((m : ℝ) * (n : ℝ)) / 2 := hq

/-- **潜函数的一步递推**（纯算术）：在 `Σmᵢ ≤ m`、`4Σnᵢ ≤ n`、display 和下潜假设
`Tᵢ ≤ (8k/7)(mᵢ + 2C√(mᵢnᵢ))` 下，`k·m + ΣTᵢ ≤ (8k/7)(m + 2C√(mn))`。 -/
private lemma pot_step {ι : Type*} [Fintype ι] (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (ms ns : ι → ℕ) (T : ι → ℝ) {m n : ℕ}
    (hms : (∑ i, (ms i : ℝ)) ≤ (m : ℝ))
    (hns : 4 * (∑ i, (ns i : ℝ)) ≤ (n : ℝ))
    (hdisp : ((∑ i, ms i : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * (m : ℝ) +
      C * Real.sqrt ((m : ℝ) * (n : ℝ)))
    (hIH : ∀ i, T i ≤ (8 * (k : ℝ) / 7) *
      ((ms i : ℝ) + 2 * C * Real.sqrt ((ms i : ℝ) * (ns i : ℝ)))) :
    (k : ℝ) * (m : ℝ) + ∑ i, T i ≤
      (8 * (k : ℝ) / 7) * ((m : ℝ) + 2 * C * Real.sqrt ((m : ℝ) * (n : ℝ))) := by
  have hsum_le : ∑ i, T i ≤ (8 * (k : ℝ) / 7) *
      ((∑ i, (ms i : ℝ)) +
        2 * C * (∑ i, Real.sqrt ((ms i : ℝ) * (ns i : ℝ)))) := by
    calc ∑ i, T i ≤ ∑ i, (8 * (k : ℝ) / 7) *
          ((ms i : ℝ) + 2 * C * Real.sqrt ((ms i : ℝ) * (ns i : ℝ))) :=
          Finset.sum_le_sum (fun i _ => hIH i)
      _ = (8 * (k : ℝ) / 7) * ((∑ i, (ms i : ℝ)) +
            2 * C * (∑ i, Real.sqrt ((ms i : ℝ) * (ns i : ℝ)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS : (∑ i, Real.sqrt ((ms i : ℝ) * (ns i : ℝ))) ≤
      Real.sqrt ((m : ℝ) * (n : ℝ)) / 2 := sum_sqrt_le_half ms ns hms hns
  have hmix : (∑ i, (ms i : ℝ)) + 2 * C * (∑ i, Real.sqrt ((ms i : ℝ) * (ns i : ℝ))) ≤
      (m : ℝ) / 8 + 2 * C * Real.sqrt ((m : ℝ) * (n : ℝ)) := by
    rw [Nat.cast_sum] at hdisp
    have h1 : (∑ i, (ms i : ℝ)) ≤
        (m : ℝ) / 8 + C * Real.sqrt ((m : ℝ) * (n : ℝ)) := by linarith
    have h2C : (0 : ℝ) ≤ 2 * C := by linarith
    have h2 : 2 * C * (∑ i, Real.sqrt ((ms i : ℝ) * (ns i : ℝ))) ≤
        C * Real.sqrt ((m : ℝ) * (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hS h2C
      linarith
    linarith
  have hb : (0 : ℝ) ≤ 8 * (k : ℝ) / 7 := by positivity
  have hmix' : (8 * (k : ℝ) / 7) * ((∑ i, (ms i : ℝ)) +
        2 * C * (∑ i, Real.sqrt ((ms i : ℝ) * (ns i : ℝ)))) ≤
      (8 * (k : ℝ) / 7) * ((m : ℝ) / 8 + 2 * C * Real.sqrt ((m : ℝ) * (n : ℝ))) :=
    mul_le_mul_of_nonneg_left hmix hb
  have hA : (k : ℝ) * (m : ℝ) +
        (8 * (k : ℝ) / 7) * ((m : ℝ) / 8 + 2 * C * Real.sqrt ((m : ℝ) * (n : ℝ))) =
      (8 * (k : ℝ) / 7) * ((m : ℝ) + 2 * C * Real.sqrt ((m : ℝ) * (n : ℝ))) := by
    ring
  linarith [hsum_le, hmix', hA]

namespace Strategy

/-- **潜函数在每层递推下不增**：`costFN S k D P E₀ ≤ (8k/7)(m + 2C√(mn))`。
只用 `sum_kidE_le`（`Σmᵢ ≤ m`）、`hshrink`（`4Σnᵢ ≤ n`）与逐实例 display。 -/
theorem costFN_le_potential (S : Strategy G) (hS : Strategy.Wf S) (k : ℕ) {C : ℝ}
    (hC : 0 ≤ C)
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E),
      ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) :
    ∀ (D : ℕ) (P : Finset V) (E₀ : Finset E),
      ((costFN S k D P E₀ : ℕ) : ℝ) ≤
        (8 * (k : ℝ) / 7) * ((E₀.card : ℝ) +
          2 * C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) := by
  intro D
  induction D with
  | zero =>
    intro P E₀
    rw [costFN_zero, Nat.cast_zero]
    positivity
  | succ D ih =>
    intro P E₀
    obtain ⟨hP, hE⟩ := hS P E₀
    rw [costFN_succ]
    have hcast : (((k * E₀.card +
        ∑ i : Fin ((S P E₀).1),
          costFN S k D ((S P E₀).2.kidV i) ((S P E₀).2.kidE i) : ℕ)) : ℝ) =
        (k : ℝ) * (E₀.card : ℝ) +
        ∑ i : Fin ((S P E₀).1),
          ((costFN S k D ((S P E₀).2.kidV i) ((S P E₀).2.kidE i) : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast]
    refine pot_step k hC (fun i => ((S P E₀).2.kidE i).card)
      (fun i => ((S P E₀).2.kidV i).card)
      (fun i => ((costFN S k D ((S P E₀).2.kidV i) ((S P E₀).2.kidE i) : ℕ) : ℝ))
      ?_ ?_ ?_ ?_
    · have h := (S P E₀).2.sum_kidE_le
      rw [hE] at h
      have h2 : ((∑ i : Fin ((S P E₀).1), ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
          (E₀.card : ℝ) := by
        exact_mod_cast h
      rwa [Nat.cast_sum] at h2
    · have h := (S P E₀).2.hshrink
      rw [hP] at h
      have h2 : 4 * ((∑ i : Fin ((S P E₀).1), ((S P E₀).2.kidV i).card : ℕ) : ℝ) ≤
          (P.card : ℝ) := by
        exact_mod_cast h
      rwa [Nat.cast_sum] at h2
    · exact hdisp P E₀
    · exact fun i => ih ((S P E₀).2.kidV i) ((S P E₀).2.kidE i)

/-- **潜函数在无燃料损失处**：`treeCost = costFN` 取燃料 `|E₀|`。 -/
theorem treeCost_le_potential (S : Strategy G) (hS : Strategy.Wf S) (k : ℕ) {C : ℝ}
    (hC : 0 ≤ C)
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E),
      ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)))
    (P : Finset V) (E₀ : Finset E) :
    ((treeCost S k P E₀ : ℕ) : ℝ) ≤
      (8 * (k : ℝ) / 7) * ((E₀.card : ℝ) +
        2 * C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) :=
  costFN_le_potential S hS k hC hdisp E₀.card P E₀

/-- **§4 的线性时间（潜函数版，无 `hnP`）**：display + 无孤立点（`n ≤ 2m`，逐实例）⟹
`∃ c' = (8k/7)(1 + 2√2·C), ∀ P E₀, treeCost ≤ c'·|E₀|`。 -/
theorem treeCost_linear (S : Strategy G) (hS : Strategy.Wf S) (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E),
      ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)))
    (hnm : ∀ (P : Finset V) (E₀ : Finset E), (P.card : ℝ) ≤ 2 * (E₀.card : ℝ)) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost S k P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) := by
  refine ⟨8 * (k : ℝ) / 7 * (1 + 2 * Real.sqrt 2 * C), ?_, fun P E₀ => ?_⟩
  · have h1 : (0 : ℝ) ≤ 1 + 2 * Real.sqrt 2 * C := by
      have := Real.sqrt_nonneg (2 : ℝ)
      nlinarith
    positivity
  · refine le_trans (treeCost_le_potential S hS k hC hdisp P E₀) ?_
    have hm0 : (0 : ℝ) ≤ (E₀.card : ℝ) := Nat.cast_nonneg _
    have hn : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) := hnm P E₀
    have hsq : Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) ≤ Real.sqrt 2 * (E₀.card : ℝ) := by
      have h1 : (E₀.card : ℝ) * (P.card : ℝ) ≤
          2 * ((E₀.card : ℝ) * (E₀.card : ℝ)) := by nlinarith
      refine le_trans (Real.sqrt_le_sqrt h1) ?_
      rw [show (2 : ℝ) * ((E₀.card : ℝ) * (E₀.card : ℝ)) =
        2 * ((E₀.card : ℝ) ^ 2) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hm0]
    have hb : (0 : ℝ) ≤ 8 * (k : ℝ) / 7 := by positivity
    have hkey : (E₀.card : ℝ) + 2 * C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) ≤
        (1 + 2 * Real.sqrt 2 * C) * (E₀.card : ℝ) := by
      nlinarith [hsq, hm0, hC]
    calc (8 * (k : ℝ) / 7) * ((E₀.card : ℝ) +
          2 * C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)))
        ≤ (8 * (k : ℝ) / 7) * ((1 + 2 * Real.sqrt 2 * C) * (E₀.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hkey hb
      _ = 8 * (k : ℝ) / 7 * (1 + 2 * Real.sqrt 2 * C) * (E₀.card : ℝ) := by ring

end Strategy

end DLMST
