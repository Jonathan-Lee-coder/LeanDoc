import DLMST.S4Driver
import DLMST.CostLinear

/-!
# 第四百四十六批：§4 收尾链按论文原样（display 在调用自身顶点数 `n_c = |P|`）

第四百三十八–四百四十五批把 §4 的 display 重建在**收缩点数** `n′ = |⋃ᵢ kidVᵢ|` 上
（`KidsDisplay`／`S4Driver`）。第四百四十五批在收尾时由机检发现一个方向性事实：`n′ ≤ |P|` 使
`n′` 处的界更**强**，论文 §3.5 在调用自身 `n` 处的亏损界不能下传给 `n′`；当时以 `hlostKids`
（Lemma 3.11 在 `G′` 上）单列为主线前提。

核 `final.pdf` 第 25 页：display 是
`|F| + |U(F)| + Σ|Eᵢ| ≤ (1/8)m + C_{1/8}√(m n′)`，其中 **`n′` 是 `G′` 的（非孤立）顶点数**，
而 `G′` 正是 `Certificate` 这次调用的**自身顶点集**——Lemma 3.1 作用在 `Certificate` 收到的图上。
所以「display 的顶点数」= 调用的自身 `|P|`（与 §3.6 原账本 `Level.errors_le_coef` 一致），
`n′ ≤ n/2^k` 是**上一层** Borůvka 预处理（Algorithm 2 第 1 行）在此调用处的端点事实。按这一读法：

* display 在 `|P|` 处是 §3.6 的**原样**，`std` 账本的减半 `verts d · 4^d ≤ |P|` 是**定理**
  （`Procedure.LevelChain.verts`），不需要 `hnK`（`levelKids` 减半序列——它在 `⋃` 读数下
  一般**不**由 `hshrink` 推出）；
* `|F| ≤ |P|` 是 `CallOut.hFcard`（**定理**），不需要 `hFkids`；
* §3.5 的 `U` 界就在 `|P|` 处（`EvidenceOpt.card_U_le_number_bound`），不需要 `hlostKids`。

本文件把 §4 收尾链按这一读法落到叶化驱动上：

* `display_driverLeaf_ownP`——叶化驱动的每实例 §4 display（`√(|E₀|·|P|)`），非空实例由
  `display_of_driver_opt`（§3.5＋§3.6 的 `⊥` 忠实主线）兑现，空实例是空调用；
* `shrink_driverLeaf_ownP`——`Strategy.children_shrink`（`Bookkeeping.closure`）给出
  `Σ|Eᵢ| ≤ m/8 + C√(m·2m/2^{2j}) ≤ m/2`；
* `theorem_4_1_driver_ownP`——Theorem 4.1：`∃ c' = 2kn, ∀ P E₀, treeCost ≤ c'·|E₀|`。
  前提只剩论文自己的输入：`EvOn`／`agree`（§3.5 证据与采样协议）、`KB`（p. 24 输入计数）、
  `htd`（`t_d = γ(d+1)³` 的层级时间戳，B2 约定）、`hj`（常数条件）与
  **`hnP : |P| ≤ 2|E₀|/2^{2j}`（Algorithm 2 第 1 行的 `k = 2j` 次 Borůvka 预处理；
  `n ≤ 2m` 由它蕴含，不再单列前提）**。

与第四百四十五批的 `theorem_4_1_driver_opt` 相比，这条链**不需要** `hlostKids`／`hFkids`／`hnK`：
`n′` 版 display 是比论文更强（故需要更强前提）的重参数化，保留为可选加强；论文原样链以本文件为准。
义务 4（[PR02] 比较树→墙钟）与自建并查集层的收紧不变。

机检结果：`lake env lean` 通过，无 `sorry`。

**更正（第 479 批）**：`hnP` 此处是**统一**前提，在 `P ≠ ∅, E₀ = ∅` 上机检可反驳
（`S4Admissible.not_uniform_nP`），故 `theorem_4_1_driver_ownP` 空真。非空真替换见
`S4Admissible`（`Adm` ＋ 孩子保留性）。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **§4 的 display 在论文原样的顶点数（调用自身 `|P|`）处。** 非空实例由
`display_of_driver_opt`（`√(|E₀|·|P|)`，§3.5 的 `U` 界在 `|P|` 处）兑现；空实例是空调用
（arity 为 0，孩子求和为 0，右端 `√(0·|P|) = 0`）。 -/
theorem display_driverLeaf_ownP
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), EvidenceOpt (DL P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).schedOpt e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).schedOpt
        (geomFamilyOnOpt (G := G) (DL P E₀).historyOpt (DL P E₀).schedOpt E₀ (DL P E₀).eNOpt) r →
      (EvOn P E₀).c ((DL P E₀).schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).historyOpt.pref x.1 r.1 r.2)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    (P : Finset V) (E₀ : Finset E) {γ : ℝ} (hγ128 : 128 ≤ γ)
    (hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ((∑ i, ((driverLeaf DL P E₀).2.kidE i).card : ℕ) : ℝ) ≤
      (1 / 8 : ℝ) * (E₀.card : ℝ) +
        displayC γ * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
  by_cases h : E₀ = ∅
  · subst h
    rw [arity_zero_sum (driverLeaf DL) (driverLeaf_leaf DL) P]
    simp
  · rw [driverLeaf_eq_of_ne DL h]
    have hγ1 : (1 : ℝ) ≤ γ := by linarith
    have hε : (0 : ℝ) < 1 / 8 := by norm_num
    have hγε : 16 ≤ (1 / 8 : ℝ) * γ := by linarith
    have hmain := display_of_driver_opt DL EvOn htOf agree KB P E₀
      (γ := γ) (ε := 1 / 8) hγ1 hε hγε hnm htd
    have hC : Real.sqrt 2 + γ ^ 2 * 800000 +
        Real.sqrt 2 * ((2 * γ ^ 2 + γ + 64 * γ ^ 7) * ((202 : ℝ) ^ 21 * 2)) =
        displayC γ := rfl
    rw [hC] at hmain
    have hF0 : (0 : ℝ) ≤ ((driverStrategyL DL P E₀).2.F.card : ℝ) := Nat.cast_nonneg _
    have hU0 : (0 : ℝ) ≤ (((driverStrategyL DL P E₀).2.U).card : ℝ) := Nat.cast_nonneg _
    linarith

/-- **§4 的 `m/2` 收缩，论文原样读法**：自身 `|P|` 处的 display、
`|P| ≤ 2|E₀|/2^{2j}`（第 1 行的 Borůvka 预处理）与常数条件给出 `Σ|Eᵢ| ≤ |E₀|/2`。 -/
theorem shrink_driverLeaf_ownP
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), EvidenceOpt (DL P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).schedOpt e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).schedOpt
        (geomFamilyOnOpt (G := G) (DL P E₀).historyOpt (DL P E₀).schedOpt E₀ (DL P E₀).eNOpt) r →
      (EvOn P E₀).c ((DL P E₀).schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).historyOpt.pref x.1 r.1 r.2)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ) {j : ℕ}
    (hj : displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8)
    (hnm : ∀ (P : Finset V) (E₀ : Finset E), (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (hnP : ∀ (P : Finset V) (E₀ : Finset E),
      (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL DL) (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ∀ (P : Finset V) (E₀ : Finset E),
      ((∑ i, ((driverLeaf DL P E₀).2.kidE i).card : ℕ) : ℝ) ≤ (E₀.card : ℝ) / 2 := by
  intro P E₀
  have hγ0 : (0 : ℝ) ≤ γ := by linarith
  have hP : (driverLeaf DL P E₀).2.P.card = P.card := by
    rw [(driverLeaf_wf DL P E₀).1]
  refine Strategy.children_shrink (driverLeaf DL) P E₀ (C := displayC γ) (j := j)
    (ε := 1 / 8) (displayC_nonneg hγ0) (le_refl _) hj ?_ ?_
  · rw [hP]
    exact display_driverLeaf_ownP DL EvOn htOf agree KB P E₀ hγ128 (hnm P E₀) (htd P E₀)
  · rw [hP]
    exact hnP P E₀

/-- **Theorem 4.1（论文原样读法，端到端）**：在 §3.5 证据 `EvOn` 与采样协议 `agree`、p. 24 输入
计数 `KB`、层级时间戳 `htd`、常数条件 `hj` 与**Borůvka 预处理的顶点界** `hnP`
（`|P| ≤ 2|E₀|/2^{2j}`；`n ≤ 2m` 由它蕴含）下，叶化驱动的可执行代价在每个实例上
`≤ c'·|E₀|`（`c' = 2kn`）。全程没有 `hne`／`hadm`／`[Nonempty E]`，也**没有** `hlostKids`／
`hFkids`／`hnK`——这三条只在更强（收缩点数）读法下出现。 -/
theorem theorem_4_1_driver_ownP
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), EvidenceOpt (DL P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).schedOpt e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).schedOpt
        (geomFamilyOnOpt (G := G) (DL P E₀).historyOpt (DL P E₀).schedOpt E₀ (DL P E₀).eNOpt) r →
      (EvOn P E₀).c ((DL P E₀).schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).historyOpt.pref x.1 r.1 r.2)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ) {j : ℕ}
    (hj : displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8)
    (hnP : ∀ (P : Finset V) (E₀ : Finset E),
      (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL DL) (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost (driverLeaf DL) kn P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) := by
  have hnm : ∀ (P : Finset V) (E₀ : Finset E), (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) := by
    intro P E₀
    refine le_trans (hnP P E₀) (div_le_self (by positivity) ?_)
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hshrink := shrink_driverLeaf_ownP DL EvOn htOf agree KB hγ128 hj hnm hnP htd
  have hstr : Strategy.Strict (driverLeaf DL) := Strategy.strict_of_shrink _ hshrink
  have hleaf : Strategy.Leaf (driverLeaf DL) := driverLeaf_leaf DL
  have hP : ∀ (P : Finset V) (E₀ : Finset E), (driverLeaf DL P E₀).2.P.card = P.card :=
    fun P E₀ => by rw [(driverLeaf_wf DL P E₀).1]
  have hγ0 : (0 : ℝ) ≤ γ := by linarith
  have key := Strategy.cost_linear_of_display (driverLeaf DL) hstr hleaf
    (C := displayC γ) (ε := 1 / 8) (j := j) (displayC_nonneg hγ0) (le_refl _) hj
    (fun P E₀ => by
      rw [hP]
      exact display_driverLeaf_ownP DL EvOn htOf agree KB P E₀ hγ128 (hnm P E₀) (htd P E₀))
    (fun P E₀ => by
      rw [hP]
      exact hnP P E₀)
    (fun P E₀ => ((treeCost (driverLeaf DL) kn P E₀ : ℕ) : ℝ)) (kn : ℝ) (Nat.cast_nonneg _)
    (treeCost_rec (driverLeaf DL) hstr hleaf kn)
  exact ⟨2 * (kn : ℝ), by positivity, fun P E₀ => key P E₀⟩

end LeafDriver

end DriverLite

end DLMST
