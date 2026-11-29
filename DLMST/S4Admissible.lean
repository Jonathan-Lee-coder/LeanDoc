import DLMST.S4LinearDriver
import DLMST.ForestCard

/-!
# 第四百七十九批：`n ≤ 2m` 表面的非空真替换——逐实例「无孤立点」＋孩子保留性

第四百七十七／四百七十八批的潜函数链（`treeCost_linear`／`theorem_4_1_driver_ownP_*_linear`）
以及第四百四十六／四百四十八批的 `hnP` 表面，都把「无孤立点」写成了**统一**前提：

  `hnm : ∀ P E₀, |P| ≤ 2|E₀|`（或 `hnP : ∀ P E₀, |P| ≤ 2|E₀|/2^{2j}`）。

本批机检两件事：

1. **统一前提不可满足**（`not_uniform_nm`）：取 `P = {v}`、`E₀ = ∅`，则 `1 ≤ 0`。因此以上
   定理**空真**——它们证明的不是任何合法实例上的界，而是「不存在这样的实例」。这是形式化
   层面的缺陷（`Strategy` 是全函数，`(P, E₀)` 不受算法可达性限制），不是数学错误。
2. **非空真替换**（`Adm`＋保留性）：
   * `Adm G P E₀`（「`P` 中每个顶点在 `E₀` 中有关联边」，即论文 Algorithm 2 每次调用开头删去
     孤立点的后条件）；
   * `adm_card_le_two_mul`：`Adm ⟹ |P| ≤ 2|E₀|` 现在是**定理**（`ForestCard` 的端点并界），
     `n ≤ 2m` 不再出现在表面；
   * `Strategy.costFN_le_potential_adm`／`treeCost_le_potential_adm`／`treeCost_linear_adm`：
     潜函数闭包改为「在 `Adm` 实例上」成立，表面 = 逐 `Adm` 实例的 display ＋ **孩子保留性**
     `hpres : Adm (P,E₀) → ∀ i, Adm (kidV i, kidE i)`（论文预处理在每个调用处再生效；本模型
     的 `kidV`／`kidE` 是自由数据，故列为输入——这是唯一剩下的「无孤立点」建模缺口，
     **逐实例且可满足**）；
   * `theorem_4_1_driver_ownP_badFor_linearAdm` 与
     `theorem_4_1_driver_ownP_blockSplitCum_sched_linearAdm`（`[Nonempty E]`）：驱动收尾链的
     非空真版，结论也只宣称为 `Adm` 实例（即算法真正调用到的实例）。

**与旧表面的关系**：旧定理（`_linear`／`_sched_linear`／`_128` 等）保留为条件定理，但它们的
`hnm`／`hnP` 前提为空真；引用时应改用本文件的 `_linearAdm` 版本。`hlost`／`hbad`／`KB`／
`htOf`／`htd`／`kn`／子调用数据与 `[Nonempty E]` 照旧；义务 4 不动。

**第四百八十七批修正（空真警示）**：本文件三个 `_linearAdm` 收尾表面的 `htd` 前提是**全局无界**
的（`∀ P E₀ d, …`）；`S4HtdVerdict.global_htd_false`／`blockSplitCum_htd_false` 已机检该前提
**不可满足**（`E` 非空时），故这三个表面**在陈述层仍空真**。它们的证明只消费**逐根** `htd P E₀`；
逐根诚实读数是 `Theorem41.display_of_roundDataLeaf_nat`。把 `t` 从 `tOf` 移入调用数据的端到端
重述未写，约 400–800 行。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **无孤立点（逐实例）**：`P` 的每个顶点在 `E₀` 中有关联边。这是论文 Algorithm 2 每次调用
开头删去孤立点后的后条件——比统一形式的 `n ≤ 2m` 弱得多，且**可满足**。 -/
def Adm (G : WGraph V E) (P : Finset V) (E₀ : Finset E) : Prop :=
  ∀ v ∈ P, ∃ e ∈ E₀, G.src e = v ∨ G.dst e = v

/-- **`Adm` 可满足**：一条边 `e` 的两端点对其单点集无孤立点。 -/
theorem adm_pair_singleton (e : E) :
    Adm G ({G.src e, G.dst e} : Finset V) {e} := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨e, Finset.mem_singleton_self e, Or.inl rfl⟩
  · exact ⟨e, Finset.mem_singleton_self e, Or.inr rfl⟩

/-- **`n ≤ 2m` 从无孤立点推出**（`ForestCard.card_le_two_mul_card_of_subset_ends` 的实数形式）：
`P` 落在 `E₀` 的 `≤ 2|E₀|` 个端点里。 -/
theorem adm_card_le_two_mul {P : Finset V} {E₀ : Finset E} (h : Adm G P E₀) :
    (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) := by
  exact_mod_cast card_le_two_mul_card_of_subset_ends (G := G) h

/-- **统一形式的 `n ≤ 2m` 不可满足**：`P = {v}`、`E₀ = ∅` 时 `1 ≤ 0`。因此以它为前提的定理
（`treeCost_linear` 及各 `_linear`／`_sched_linear` 驱动表面）是空真的；非空真版本见
`treeCost_linear_adm` 与 `theorem_4_1_driver_ownP_*_linearAdm`。 -/
theorem not_uniform_nm [Nonempty V] :
    ¬ ∀ (P : Finset V) (E₀ : Finset E), (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) := by
  intro h
  have h1 := h {Classical.arbitrary V} ∅
  simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero,
    mul_zero] at h1
  exact absurd h1 (by norm_num)

/-- **统一形式的 `hnP` 同样不可满足**（`E₀ = ∅` 时右端为 `0`，与 `j` 无关）。 -/
theorem not_uniform_nP [Nonempty V] (j : ℕ) :
    ¬ ∀ (P : Finset V) (E₀ : Finset E),
        (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j) := by
  intro h
  have h1 := h {Classical.arbitrary V} ∅
  simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero,
    mul_zero, zero_div] at h1
  exact absurd h1 (by norm_num)

/-- **Cauchy–Schwarz 的 `√` 收缩**（纯算术，独立于 `S4Linear` 的私有副本）。 -/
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

/-- **潜函数的一步递推**（纯算术，独立于 `S4Linear` 的私有副本）。 -/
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

/-- **潜函数在 `Adm` 实例上不增**：display 与孩子保留性都只在无孤立点实例上要求。 -/
theorem costFN_le_potential_adm (S : Strategy G) (hS : Strategy.Wf S) (k : ℕ) {C : ℝ}
    (hC : 0 ≤ C)
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)))
    (hpres : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ∀ i, Adm G ((S P E₀).2.kidV i) ((S P E₀).2.kidE i)) :
    ∀ (D : ℕ) (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((costFN S k D P E₀ : ℕ) : ℝ) ≤
        (8 * (k : ℝ) / 7) * ((E₀.card : ℝ) +
          2 * C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) := by
  intro D
  induction D with
  | zero =>
    intro P E₀ _
    rw [costFN_zero, Nat.cast_zero]
    positivity
  | succ D ih =>
    intro P E₀ hAdm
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
    · exact hdisp P E₀ hAdm
    · exact fun i => ih ((S P E₀).2.kidV i) ((S P E₀).2.kidE i) (hpres P E₀ hAdm i)

/-- **潜函数在无燃料损失处（`Adm` 版）**。 -/
theorem treeCost_le_potential_adm (S : Strategy G) (hS : Strategy.Wf S) (k : ℕ) {C : ℝ}
    (hC : 0 ≤ C)
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)))
    (hpres : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ∀ i, Adm G ((S P E₀).2.kidV i) ((S P E₀).2.kidE i))
    (P : Finset V) (E₀ : Finset E) (hAdm : Adm G P E₀) :
    ((treeCost S k P E₀ : ℕ) : ℝ) ≤
      (8 * (k : ℝ) / 7) * ((E₀.card : ℝ) +
        2 * C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) :=
  costFN_le_potential_adm S hS k hC hdisp hpres E₀.card P E₀ hAdm

/-- **§4 的线性时间（潜函数版，非空真）**：逐 `Adm` 实例的 display ＋ 孩子保留性 ⟹
`∃ c' = (8k/7)(1 + 2√2·C), ∀ P E₀, Adm P E₀ → treeCost ≤ c'·|E₀|`。
根的 `n ≤ 2m` 由 `adm_card_le_two_mul` 证明，不再是假设；`hnm`／`hnP` 不出现在表面。 -/
theorem treeCost_linear_adm (S : Strategy G) (hS : Strategy.Wf S) (k : ℕ) {C : ℝ}
    (hC : 0 ≤ C)
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)))
    (hpres : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ∀ i, Adm G ((S P E₀).2.kidV i) ((S P E₀).2.kidE i)) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((treeCost S k P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) := by
  refine ⟨8 * (k : ℝ) / 7 * (1 + 2 * Real.sqrt 2 * C), ?_, fun P E₀ hAdm => ?_⟩
  · have h1 : (0 : ℝ) ≤ 1 + 2 * Real.sqrt 2 * C := by
      have := Real.sqrt_nonneg (2 : ℝ)
      nlinarith
    positivity
  · refine le_trans (treeCost_le_potential_adm S hS k hC hdisp hpres P E₀ hAdm) ?_
    have hm0 : (0 : ℝ) ≤ (E₀.card : ℝ) := Nat.cast_nonneg _
    have hn : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) := adm_card_le_two_mul hAdm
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

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（`badFor` 表面，非空真版）**：表面 = `hlost`／`hbad`／`KB`／`htOf`／
`hγ128`／**`hAdmPres`**（无孤立点沿孩子保留）／`htd`／`kn`；根的 `n ≤ 2m` 是定理；结论只对
`Adm` 实例成立。没有 `hnm`／`hnP`。
**487 批**：`htd` 全局无界，已机检不可满足（`S4HtdVerdict.global_htd_false`），此表面空真；
证明只用逐根 `htd P E₀`，逐根读数见 `Theorem41.display_of_roundDataLeaf_nat`。 -/
theorem theorem_4_1_driver_ownP_badFor_linearAdm
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((DL P E₀).historyOpt.lostOn E₀ (DL P E₀).schedOpt : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (hbad : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ¬ supported G (DL P E₀).roundData.F e →
      (DL P E₀).historyOpt.badFor e ((DL P E₀).schedOpt e))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ)
    (hAdmPres : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ∀ i : Fin ((driverLeaf DL P E₀).1),
        Adm G ((driverLeaf DL P E₀).2.kidV i) ((driverLeaf DL P E₀).2.kidE i))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL DL) (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((treeCost (driverLeaf DL) kn P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  Strategy.treeCost_linear_adm (driverLeaf DL) (driverLeaf_wf DL) kn
    (displayC_nonneg (by linarith))
    (fun P E₀ hAdm => display_driverLeaf_ownP DL
      (fun P E₀ => evidenceOpt_of_badFor (DL P E₀) (hlost P E₀) (hbad P E₀))
      htOf
      (fun P E₀ => agree_truthOpt (DL P E₀) (htOf P E₀))
      KB P E₀ hγ128 (adm_card_le_two_mul hAdm) (htd P E₀))
    hAdmPres

/-! ## `_sched` 表面（`hlost` 换成「调度取 ρ*」） -/

/-- **Theorem 4.1（`hsched` 表面，非空真版）**：`hlost` 换成 `hsched`（474 的定理化），
display 用 `display_driverLeaf_ownP_sched`；其余同 `_badFor_linearAdm`。
**487 批**：`htd` 全局前提不可满足，此表面空真（同 `_badFor_linearAdm` 的警示）。 -/
theorem theorem_4_1_driver_ownP_sched_linearAdm
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hB : ∀ (P : Finset V) (E₀ : Finset E) (b i : Fin (tOf P E₀)), (DL P E₀).B b i ⊆ E₀)
    (hbad : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ¬ supported G (DL P E₀).roundData.F e →
      (DL P E₀).historyOpt.badFor e ((DL P E₀).schedOpt e))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (hsched : ∀ (P : Finset V) (E₀ : Finset E),
      (DL P E₀).schedOpt = goodSchedOf (DL P E₀) (htOf P E₀))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ)
    (hAdmPres : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ∀ i : Fin ((driverLeaf DL P E₀).1),
        Adm G ((driverLeaf DL P E₀).2.kidV i) ((driverLeaf DL P E₀).2.kidE i))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL DL) (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((treeCost (driverLeaf DL) kn P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  Strategy.treeCost_linear_adm (driverLeaf DL) (driverLeaf_wf DL) kn
    (displayC_nonneg (by linarith))
    (fun P E₀ hAdm => display_driverLeaf_ownP_sched DL hB hbad htOf hsched KB P E₀ hγ128
      (adm_card_le_two_mul hAdm) (htd P E₀))
    hAdmPres

/-! ## 合流表面（`[Nonempty E]`）：`hbad` 与 `hlost` 都由块批次构造兑现 -/


/-- **Theorem 4.1（合流表面，非空真版）**：`hlost` 由 `hlost_blockBatch_sched`、
`hbad` 由 `blockBatch_badFor_SB_splitCum` 兑现；表面 = `DL`／`hw`／`hmono`／子调用数据／
`htOf`／`hsched`／`KB`／`hγ128`／`hAdmPres`／`htd`／`kn`；结论对 `Adm` 实例成立。
**487 批**：`htd` 全局前提不可满足（`S4HtdVerdict.blockSplitCum_htd_false`），此表面空真；
证明只用逐根 `htd P E₀`。 -/
theorem theorem_4_1_driver_ownP_blockSplitCum_sched_linearAdm
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hw : OrderedByWeight G)
    (hmono : ∀ (P : Finset V) (E₀ : Finset E) (e f : E), G.weight e < G.weight f →
      (DL P E₀).slot e ≤ (DL P E₀).slot f)
    (F₁ : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (hnext : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      F₁ P E₀ e ⊆ nextForestL (blockBatch (DL P E₀)) e)
    (S : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (es : ∀ (P : Finset V) (E₀ : Finset E), E → List E)
    (hmsf : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      IsMSFOf G (S P E₀ e) (F₁ P E₀ e))
    (hSB : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ∀ p : Fin (tOf P E₀) × Fin (tOf P E₀), p.1 ≤ ((blockBatch (DL P E₀)).schedOpt e).1 →
        (blockBatch (DL P E₀)).B p.1 p.2 ⊆ S P E₀ e)
    (hlift : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      Path G (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
        ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2)
        (G.src e)) (es P E₀ e)
        (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
          ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2)
          (G.dst e)))
    (hliftmem : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ g ∈ es P E₀ e,
      g ∈ S P E₀ e ∧ G.weight g ≤ G.weight e)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (hsched : ∀ (P : Finset V) (E₀ : Finset E),
      (DL P E₀).schedOpt = goodSchedOf (DL P E₀) (htOf P E₀))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (blockBatch (DL P E₀)))
    {γ : ℝ} (hγ128 : 128 ≤ γ)
    (hAdmPres : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ∀ i : Fin ((driverLeaf (fun P E₀ => blockBatch (DL P E₀)) P E₀).1),
        Adm G ((driverLeaf (fun P E₀ => blockBatch (DL P E₀)) P E₀).2.kidV i)
          ((driverLeaf (fun P E₀ => blockBatch (DL P E₀)) P E₀).2.kidE i))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL (fun P E₀ => blockBatch (DL P E₀)))
      (driverStrategyL_wf_opt (fun P E₀ => blockBatch (DL P E₀))) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((treeCost (driverLeaf (fun P E₀ => blockBatch (DL P E₀))) kn P E₀ : ℕ) : ℝ) ≤
        c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_badFor_linearAdm (fun P E₀ => blockBatch (DL P E₀))
    (fun P E₀ => hlost_blockBatch_sched (DL P E₀) (htOf P E₀) (hsched P E₀))
    (fun P E₀ => blockBatch_badFor_SB_splitCum (DL P E₀)
      (lt_of_lt_of_le (by norm_num) (htOf P E₀)) hw (hmono P E₀) (F₁ P E₀)
      (hnext P E₀) (S P E₀) (es P E₀) (hmsf P E₀) (hSB P E₀) (hlift P E₀) (hliftmem P E₀))
    htOf KB hγ128 hAdmPres htd kn

end LeafDriver

end DriverLite

end DLMST
