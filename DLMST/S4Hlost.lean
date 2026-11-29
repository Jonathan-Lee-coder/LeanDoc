import DLMST.S4BadFor
import DLMST.DriverHlost

/-!
# 第四百七十五批：§4 收尾表面去 `EvOn`／`agree`／`hlost`

第四百七十四批把 `hlost` 变成定理（`hlost_blockBatch_sched`，调度取 Lemma 3.11 的 ρ*）。本批把这条
定理接到 §4 的 `ownP` 收尾链上，于是终定理的表面从
「`EvOn`（每调用证据）＋ `agree`（采样协议）＋ `hlost`」降到
「`hB`（批次 ⊆ `E₀`，块批次的构造事实）＋ `hsched`（调度取 ρ*，算法选择）＋ `hbad`（Lemma 3.7 原命题）」。

* `hlost_of_sched` —— 任意驱动，`B ⊆ E₀` 且 `schedOpt = ρ*` ⟹ §3.6 数值不等式（`P.card = 0` 分支
  `E₀ = ∅` 平凡）；这是 474 的 `blockBatch` 版对任意驱动的推广；
* `evidenceOpt_of_sched` / `card_U_le_number_bound_of_sched` —— 证据整体由
  `truthCandOpt` + `hbad` + 导出的 `hlost` 构造（`hc`、`edge_ok`、`agree` 全为定理）；
* `display_driverLeaf_ownP_sched` / `shrink_driverLeaf_ownP_sched` /
  `theorem_4_1_driver_ownP_sched` —— §4 三条收尾定理的 `_sched` 版：表面不再有 `EvOn`／`agree`／
  `hlost`。

**边界（诚实）**：`hbad`（Lemma 3.7 的 find 支）仍由子调用数据（`hlift` 族）在 `blockSplitCum`
表面兑现（474 的 `_sched`）；`hmono`／`hB` 属建模层，`KB`／`hnP`／`htd`／`htOf` 属论文输入，
义务 4 不动。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **§3.6 数值不等式，任意驱动版**：批次 ⊆ `E₀` 且调度取 ρ* 时成定理。 -/
theorem hlost_of_sched (R : DriverLite G P E₀ t) (hB : ∀ b i, R.B b i ⊆ E₀) (ht : 2 ≤ t)
    (hρ : R.schedOpt = goodSchedOf R ht) :
    (R.historyOpt.lostOn E₀ R.schedOpt : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ) := by
  rcases Nat.eq_zero_or_pos P.card with hP | hP0
  · have hPempty : P = ∅ := Finset.card_eq_zero.mp hP
    have hE₀ : E₀ = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr (fun e he => ?_)
      have h := (R.hends e he).1
      rw [hPempty] at h
      exact Finset.notMem_empty _ h
    have hlost : R.historyOpt.lostOn E₀ R.schedOpt = 0 := by
      simp [HistoryOpt.lostOn, hE₀]
    rw [hlost, Nat.cast_zero, zero_mul]
    have hs : ((E₀.card : ℝ) * (P.card : ℝ)) = 0 := by
      rw [hE₀, hPempty]
      simp
    have h1 : (0 : ℝ) ≤ (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
        Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
      rw [hs, Real.sqrt_zero, mul_zero]
    have h2 : (0 : ℝ) ≤ 2 * (E₀.card : ℝ) / (t : ℝ) := by
      rw [hE₀]
      simp
    linarith
  · have hleg := historyOpt_legalOpt R hB hP0
    have hspec := goodSchedOf_spec R ht R.historyOpt hleg
    simpa only [hρ] using hspec

/-- **证据（`hsched` 版）**：真值候选 + Lemma 3.7 原命题 + 导出的 `hlost`，无需任何证据输入。 -/
noncomputable def evidenceOpt_of_sched (R : DriverLite G P E₀ t) (hB : ∀ b i, R.B b i ⊆ E₀)
    (ht : 2 ≤ t) (hρ : R.schedOpt = goodSchedOf R ht)
    (hbad : ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.historyOpt.badFor e (R.schedOpt e)) :
    EvidenceOpt R :=
  evidenceOpt_of_badFor R (hlost_of_sched R hB ht hρ) hbad

/-- **§3.5 的每调用 `U` 计数（`hsched` 版）**：表面 = `hB` + `hsched` + `hbad`。 -/
theorem card_U_le_number_bound_of_sched (R : DriverLite G P E₀ t)
    (hB : ∀ b i, R.B b i ⊆ E₀) (ht : 2 ≤ t) (hρ : R.schedOpt = goodSchedOf R ht)
    (hbad : ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.historyOpt.badFor e (R.schedOpt e)) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_badFor R (hlost_of_sched R hB ht hρ) hbad ht

end DriverLite

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **§4 的 display（`hsched` 版）**：顶点数在调用自身 `|P|` 处，证据由 `hB`／`hsched`／`hbad`
整体构造（`EvOn`／`agree` 不在表面）。 -/
theorem display_driverLeaf_ownP_sched
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hB : ∀ (P : Finset V) (E₀ : Finset E) (b i : Fin (tOf P E₀)), (DL P E₀).B b i ⊆ E₀)
    (hbad : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ¬ supported G (DL P E₀).roundData.F e →
      (DL P E₀).historyOpt.badFor e ((DL P E₀).schedOpt e))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (hsched : ∀ (P : Finset V) (E₀ : Finset E),
      (DL P E₀).schedOpt = goodSchedOf (DL P E₀) (htOf P E₀))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    (P : Finset V) (E₀ : Finset E) {γ : ℝ} (hγ128 : 128 ≤ γ)
    (hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ((∑ i, ((driverLeaf DL P E₀).2.kidE i).card : ℕ) : ℝ) ≤
      (1 / 8 : ℝ) * (E₀.card : ℝ) +
        displayC γ * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) :=
  display_driverLeaf_ownP DL
    (fun P E₀ => evidenceOpt_of_sched (DL P E₀) (hB P E₀) (htOf P E₀) (hsched P E₀) (hbad P E₀))
    htOf
    (fun P E₀ r x hx => agree_truthOpt (DL P E₀) (htOf P E₀) r x hx)
    KB P E₀ hγ128 hnm htd

/-- **§4 的 `m/2` 收缩（`hsched` 版）**。 -/
theorem shrink_driverLeaf_ownP_sched
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hB : ∀ (P : Finset V) (E₀ : Finset E) (b i : Fin (tOf P E₀)), (DL P E₀).B b i ⊆ E₀)
    (hbad : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ¬ supported G (DL P E₀).roundData.F e →
      (DL P E₀).historyOpt.badFor e ((DL P E₀).schedOpt e))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (hsched : ∀ (P : Finset V) (E₀ : Finset E),
      (DL P E₀).schedOpt = goodSchedOf (DL P E₀) (htOf P E₀))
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
    exact display_driverLeaf_ownP_sched DL hB hbad htOf hsched KB P E₀ hγ128 (hnm P E₀)
      (htd P E₀)
  · rw [hP]
    exact hnP P E₀

/-- **Theorem 4.1（`hsched` 版，端到端）**：表面 = `DL` + `hB`（块批次构造）＋ `hsched`（调度取 ρ*）
＋ `hbad`（Lemma 3.7 原命题）＋ `KB`／`htOf`／`hnP`／`htd`／常数条件；`EvOn`／`agree`／`hlost`
全部出厂。结论：`∃ c' = 2kn, treeCost ≤ c'·|E₀|`。 -/
theorem theorem_4_1_driver_ownP_sched
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hB : ∀ (P : Finset V) (E₀ : Finset E) (b i : Fin (tOf P E₀)), (DL P E₀).B b i ⊆ E₀)
    (hbad : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ¬ supported G (DL P E₀).roundData.F e →
      (DL P E₀).historyOpt.badFor e ((DL P E₀).schedOpt e))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (hsched : ∀ (P : Finset V) (E₀ : Finset E),
      (DL P E₀).schedOpt = goodSchedOf (DL P E₀) (htOf P E₀))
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
      ((treeCost (driverLeaf DL) kn P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP DL
    (fun P E₀ => evidenceOpt_of_sched (DL P E₀) (hB P E₀) (htOf P E₀) (hsched P E₀) (hbad P E₀))
    htOf
    (fun P E₀ r x hx => agree_truthOpt (DL P E₀) (htOf P E₀) r x hx)
    KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
