import DLMST.DriverLiteDerived
import DLMST.OptCount

/-!
# 第四百四十四批：§3.6 主线落到 `⊥` 编码——`hne` 从主线消失

`DriverLiteDerived` 的 §3.6 推导（`herrU_strategyL` → `display_of_driver_lite` →
`work_linear_of_driver_lite`）唯一消费 `hne` 的地方是 §3.5 的逐点选择非空；文件头记下的边界正是
「把主线搬到 `⊥` 编码上尚未完成」。第四百四十二批给了 `Option` 几何，第四百四十三批给了
`⊥` 忠实的计数（`EvidenceOpt.card_U_le_number_bound`，**无条件** `hFsp`）。本批重跑 §3.6：

* `herrU_strategyOpt`／`herrU_chainOpt`——§3.5 的每调用界改由 `EvidenceOpt` 提供，**假设里没有 `hne`**；
* 策略层不动：`driverStrategyL` 只依赖 `roundData`（`Strategy.ofRoundDataT tOf (fun P E₀ => (DL P E₀).roundData)`）；
  `hrnd` 的核心（`KidBound.hrnd`、`CallOut.reindex_*`、`sum_kidE_reindex`）不读史；旧文件里
  `driverStrategyL_wf`／`_U`／`sum_kidE_*`／`hrnd_*` 因所在节带 `[Nonempty E]` 而携带了该实例，
  本批以 `_opt` 副本重建（证明逐字，实例内核本就无关），于是 §3.6 结论也**不带** `[Nonempty E]`；
* 重新合成 `display_of_driver_opt`／`work_linear_of_driver_opt`／`driver_display_and_work_opt`，
  常数与论文一致，`agree` 的形状换成 `Option` 族（`geomFamilyOnOpt`／`historyOpt`／`schedOpt`）；
* 全程**没有** `[Nonempty E]`、**没有** `hne`、**没有** `hadm`。

这是「缺失辐条一等化」主线的收口：论文允许 `σ = ⊥` 且 §3.5 估计在该情形照旧成立，现在 §3.6 的
两条结论（显示式与线性工时）也只以论文自己的输入为假设。

**边界（诚实）**：`hconn`／`hlift`／`hspokeW` 几何产出、`hproj` 一般分支、`hBfroz`／`hret`／`hsub`、
B6 一般调度、排序代价、均摊与义务 4 不变；`hlost` 与 `agree` 仍是论文 §3.5 的输入（Lemma 3.11 的
计数有 `lemma311_onOpt` 可兑现，采样协议是算法自己的行为）。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

open Classical

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

section Scheme

variable {tOf : Finset V → Finset E → ℕ}

/-! ### Transport lemmas, rebuilt without `[Nonempty E]`

`DriverLiteDerived`'s `driverStrategyL_wf`／`_U`／`sum_kidE_*`／`hrnd_*` were proved inside a
`[Nonempty E]` section, so they carry the instance even though their statements do not need it.
These copies are the same proofs with the section variable absent; the underlying core lemmas
(`CallOut.reindex_U`, `sum_kidE_reindex`, `KidBound.hrnd`) are already instance-free. -/

theorem driverStrategyL_wf_opt
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) :
    (driverStrategyL DL).Wf :=
  Strategy.ofRoundDataT_wf tOf (driverRoundDataL DL)

theorem driverStrategyL_U_opt
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (P : Finset V) (E₀ : Finset E) :
    (((driverStrategyL DL P E₀).2).U) = ((driverRoundDataL DL P E₀).toCall).U :=
  CallOut.reindex_U finProdFinEquiv _

theorem sum_kidE_driverStrategyL_opt
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (P : Finset V) (E₀ : Finset E) :
    (∑ i, ((driverStrategyL DL P E₀).2.kidE i).card) =
      ∑ i : Fin (tOf P E₀ ^ 2) × Fin 1,
        ((driverRoundDataL DL P E₀).toCall.kidE i).card := by
  show (∑ i : Fin (tOf P E₀ ^ 2 * 1),
      ((CallOut.reindex finProdFinEquiv (driverRoundDataL DL P E₀).toCall).kidE i).card) = _
  exact CallOut.sum_kidE_reindex finProdFinEquiv _

theorem hrnd_strategyL_opt
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    (P : Finset V) (E₀ : Finset E) :
    (∑ i, ((driverStrategyL DL P E₀).2.kidE i).card) ≤
      ((driverStrategyL DL P E₀).2.U).card +
        2 * (tOf P E₀) ^ 2 * (P.card - 1) +
          (tOf P E₀) * ((P.card - 1) + (8 * tOf P E₀ ^ 3) ^ 2 * P.card) := by
  have h := (KB P E₀).hrnd (DL P E₀)
  rw [sum_kidE_driverStrategyL_opt DL P E₀, driverStrategyL_U_opt DL P E₀]
  exact h

theorem hrnd_strategyL_cast_opt
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    (P : Finset V) (E₀ : Finset E) :
    (((∑ i, ((driverStrategyL DL P E₀).2.kidE i).card) : ℕ) : ℝ) ≤
      (((driverStrategyL DL P E₀).2.U).card : ℝ) +
        2 * (tOf P E₀ : ℝ) ^ 2 * ((P.card - 1 : ℕ) : ℝ) +
          (tOf P E₀ : ℝ) * (((P.card - 1 : ℕ) : ℝ) +
            (8 * (tOf P E₀ : ℝ) ^ 3) ^ 2 * (P.card : ℝ)) := by
  exact_mod_cast hrnd_strategyL_opt DL KB P E₀

/-- **`hrnd` along the chain**, `[Nonempty E]`-free. -/
theorem hrnd_chainOpt
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    (P : Finset V) (E₀ : Finset E) {γ : ℝ}
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf_opt DL) d).insts,
      ((∑ i, ((driverStrategyL DL a.1 a.2).2.kidE i).card : ℕ) : ℝ) ≤
        (((driverStrategyL DL a.1 a.2).2.U).card : ℝ) +
          2 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 * (((a.1.card - 1 : ℕ) : ℝ))) +
            (γ * ((d : ℝ) + 1) ^ 3) *
              ((((a.1.card - 1 : ℕ) : ℝ)) +
                (8 * (γ * ((d : ℝ) + 1) ^ 3) ^ 3) ^ 2 * (a.1.card : ℝ)) := by
  intro d a ha
  have h := hrnd_strategyL_cast_opt DL KB a.1 a.2
  have htd' := htd d a ha
  rw [htd'] at h
  simpa only [mul_assoc] using h

/-- **`hU` for the ⊥-faithful strategy**, at the instance's own `m = |E₀|` — §3.5's estimate from
`EvidenceOpt` and query agreement. No `hne`, no `hadm`, no `[Nonempty E]`. -/
theorem herrU_strategyOpt
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), EvidenceOpt (DL P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).schedOpt e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).schedOpt
        (geomFamilyOnOpt (G := G) (DL P E₀).historyOpt (DL P E₀).schedOpt E₀ (DL P E₀).eNOpt) r →
      (EvOn P E₀).c ((DL P E₀).schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).historyOpt.pref x.1 r.1 r.2)
    (P : Finset V) (E₀ : Finset E) :
    (((driverStrategyL DL P E₀).2.U).card : ℝ) ≤
      10 * ((tOf P E₀ : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) +
        4 * (E₀.card : ℝ) / (tOf P E₀ : ℝ) := by
  have h := (EvOn P E₀).card_U_le_number_bound (htOf P E₀) (agree P E₀)
  rw [driverStrategyL_U_opt]
  simpa only [mul_assoc, driverRoundDataL] using h

/-- **`hU` along the chain**, with the level's `t_d = γ(d+1)³`. -/
theorem herrU_chainOpt
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), EvidenceOpt (DL P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).schedOpt e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).schedOpt
        (geomFamilyOnOpt (G := G) (DL P E₀).historyOpt (DL P E₀).schedOpt E₀ (DL P E₀).eNOpt) r →
      (EvOn P E₀).c ((DL P E₀).schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).historyOpt.pref x.1 r.1 r.2)
    (P : Finset V) (E₀ : Finset E) {γ : ℝ}
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf_opt DL) d).insts,
      (((driverStrategyL DL a.1 a.2).2.U).card : ℝ) ≤
        10 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 *
            Real.sqrt ((a.2.card : ℝ) * (a.1.card : ℝ))) +
          4 * (a.2.card : ℝ) / (γ * ((d : ℝ) + 1) ^ 3) := by
  intro d a ha
  have h := herrU_strategyOpt DL EvOn htOf agree a.1 a.2
  have htd' := htd d a ha
  simpa only [← htd'] using h

/-- **§3.6's display for the ⊥-faithful strategy.**  `herrU` comes from `EvidenceOpt`,
`hrnd` from the p. 24 input data (`KidBound`, history-free); only the per-call level identification
`htd` remains. -/
theorem display_of_driver_opt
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
    (P : Finset V) (E₀ : Finset E) {γ ε : ℝ}
    (hγ1 : 1 ≤ γ) (hε : 0 < ε) (hγε : 16 ≤ ε * γ)
    (hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ((driverStrategyL DL P E₀).2.F.card : ℝ) +
        (((driverStrategyL DL P E₀).2.U).card : ℝ) +
        (((∑ i, ((driverStrategyL DL P E₀).2.kidE i).card) : ℕ) : ℝ) ≤
      ε * (E₀.card : ℝ) +
        (Real.sqrt 2 + γ ^ 2 * 800000 +
            Real.sqrt 2 * ((2 * γ ^ 2 + γ + 64 * γ ^ 7) * ((202 : ℝ) ^ 21 * 2))) *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
  refine display_of_strategy_of_nat_counts P E₀ (driverStrategyL DL)
    (driverStrategyL_wf_opt DL)
    hγ1 hε hγε ?_ ?_ ?_
  · show (P.card : ℝ) ≤ 2 * (E₀.card : ℝ)
    exact hnm
  · exact fun d _ => herrU_chainOpt DL EvOn htOf agree P E₀ htd d
  · exact fun d _ => hrnd_chainOpt DL KB P E₀ htd d

/-- **§3.6's total work for the ⊥-faithful strategy.** -/
theorem work_linear_of_driver_opt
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
    (P : Finset V) (E₀ : Finset E) {γ : ℝ} (hγ16 : 16 ≤ γ)
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ∀ D : ℕ, (∑ d ∈ Finset.range D,
        (((Level.chain P E₀ (driverStrategyL DL) (driverStrategyL_wf_opt DL) d).verts : ℝ) +
          ((Level.chain P E₀ (driverStrategyL DL) (driverStrategyL_wf_opt DL) d).edges : ℝ))) ≤
      4 / 3 * (P.card : ℝ) + 4 / 3 * ((E₀.card : ℝ) +
        (10 * (γ ^ 2 * 40000 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) +
          (64 * γ ^ 7 * ((202 : ℝ) ^ 21 * 2) + 2 * (40000 * γ ^ 2) + 40000 * γ) *
            (P.card : ℝ))) :=
  chain_work_linear_counts P E₀ (driverStrategyL DL) (driverStrategyL_wf_opt DL) hγ16
    (herrU_chainOpt DL EvOn htOf agree P E₀ htd)
    (hrnd_chainOpt DL KB P E₀ htd)

/-- **Both §3.6 conclusions for the ⊥-faithful strategy**, with both per-call numbers derived from the
driver's own data, `hne` eliminated. -/
theorem driver_display_and_work_opt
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
    (P : Finset V) (E₀ : Finset E) {γ ε : ℝ}
    (hγ1 : 1 ≤ γ) (hγ16 : 16 ≤ γ) (hε : 0 < ε) (hγε : 16 ≤ ε * γ)
    (hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    (((driverStrategyL DL P E₀).2.F.card : ℝ) +
        (((driverStrategyL DL P E₀).2.U).card : ℝ) +
        (((∑ i, ((driverStrategyL DL P E₀).2.kidE i).card) : ℕ) : ℝ) ≤
      ε * (E₀.card : ℝ) +
        (Real.sqrt 2 + γ ^ 2 * 800000 +
            Real.sqrt 2 * ((2 * γ ^ 2 + γ + 64 * γ ^ 7) * ((202 : ℝ) ^ 21 * 2))) *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) ∧
      ∀ D : ℕ, (∑ d ∈ Finset.range D,
        (((Level.chain P E₀ (driverStrategyL DL) (driverStrategyL_wf_opt DL) d).verts : ℝ) +
          ((Level.chain P E₀ (driverStrategyL DL) (driverStrategyL_wf_opt DL) d).edges : ℝ))) ≤
        4 / 3 * (P.card : ℝ) + 4 / 3 * ((E₀.card : ℝ) +
          (10 * (γ ^ 2 * 40000 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) +
            (64 * γ ^ 7 * ((202 : ℝ) ^ 21 * 2) + 2 * (40000 * γ ^ 2) + 40000 * γ) *
              (P.card : ℝ))) :=
  ⟨display_of_driver_opt DL EvOn htOf agree KB P E₀ hγ1 hε hγε hnm htd,
    work_linear_of_driver_opt DL EvOn htOf agree KB P E₀ hγ16 htd⟩

end Scheme

end DriverLite

end DLMST
