import DLMST.ChildCallObj
import DLMST.StepChild
import DLMST.InstanceCount
import DLMST.PerCallCount

/-!
# 第 316 批：B1(i) 的消费侧——孩子合同直接供出 §3.5 计数与 §3.6 显示

第 315 批把子调用的返回打包成 `KidAnswer`（`S`、`F₁`、`IsMSFOf` 见证、逐辐条界），并由它
装出 `ChildCerts`。本批证明：**这些合同本身就是 §3.5 计数所需的全部输入**，采样证据
`EvidenceOn` 和「算法与自身查询一致」（`agree`）都不再是前提。

* `DriverCall.card_U_le_lostOn_of_kidAnswers`：逐边坏轮 ⟹ 保留集 ≤ `lostOn`
  （`RoundData.card_U_le_pred` 的 `KidAnswer` 版，`§3.3 ↔ §3.5` 的接缝）；
* `DriverCall.evidenceOn_of_kidAnswers`／`DriverCall.card_U_le_number_bound_of_kidAnswers`：
  由孩子合同直接得到 `EvidenceOn` 与 §3.5 的逐调用计数
  `|U(F)| ≤ 10 t² √(|E₀||P|) + 4|E₀|/t`（`EvidenceOn` 也是副产品）；
* `DriverCall.herrU_strategy_of_kidAnswers`／`DriverCall.herrU_chain_of_kidAnswers`：
  策略层与层级链的保留集计数；
* **`DriverCall.display_of_driver_of_kidAnswers`**／**`DriverCall.work_linear_of_driver_of_kidAnswers`**：
  §3.6 的显示与线性工作量，前提里**没有** `EvOn`／`agree`——采样证据被孩子合同取代，
  只剩 p. 24 的输入计数 `KB` 与逐调用层级识别 `htd`。

**边界（诚实）**：
- 本批的产物定理都建立在「每个边都拿到了 `KidAnswer`」之上；**产出**这些合同仍需要子调用
  的递归运行（`hproj` 属 B8 的投影接口，增广历史约 300–500 行未写）。
- `hgood`（Lemma 3.11 的逐调用输入）与 `KB`（p. 24 输入计数）仍是前提；它们各自已有
  已机检的产出路线，本批不重复。
- **空真更正（第 484 批）**：上文四条收尾定理（`herrU_strategy_of_kidAnswers`、
  `herrU_chain_of_kidAnswers`、`display_of_driver_of_kidAnswers`、
  `work_linear_of_driver_of_kidAnswers`）的表面前提 `hP0 : ∀ P E₀, 0 < P.card`
  **不可满足**（取 `P = ∅`；判决 `not_uniform_pos_card_pair`，见文件末尾），故它们在
  陈述层空真——与 436 批核对的 `hnpos : ∀ P', 1 ≤ P'.card` 同类。逐实例的
  `card_U_le_number_bound_of_kidAnswers`（前提 `0 < P.card`）不受影响；非空真读数走
  nat-减法，见 `Theorem41.display_of_roundDataLeaf_nat` 与 `S4Admissible` 的 `_linearAdm`
  主线。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **保留集对 `lostOn` 的界，直接消费孩子合同。** 这是 `RoundData.card_U_le_lost` 的
`KidAnswer` 版：不需要 `EvidenceOn`，逐边坏轮由 `badFor_of_kidAnswers` 提供。 -/
theorem card_U_le_lostOn_of_kidAnswers (R : DriverCall G P E₀ t)
    (K : ∀ e : E, KidAnswer G R.history e (R.sched e))
    (hproj : ∀ e, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hfroz : ∀ e i, R.history.spoke (R.sched e).1 i =
      R.history.spoke (R.sched e).1 (R.sched e).2)
    (hret : ∀ e i, ((R.sched e).2.val + 1 : ℕ) ≤ i.val →
      (K e).F₁ ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e, (K e).F₁ ⊆ R.roundData.F) :
    R.roundData.U.card ≤ R.history.lostOn E₀ R.sched := by
  classical
  show R.roundData.U.card ≤ (E₀.filter fun e => R.history.badFor e (R.sched e)).card
  exact R.roundData.card_U_le_pred (fun e => R.history.badFor e (R.sched e))
    (fun e he hne => R.badFor_of_kidAnswers K hproj hfroz hret hsub e he hne)

/-- **`EvidenceOn` from the children's contracts**（`evidenceOn_of_childCerts` 的 `KidAnswer` 直连）。 -/
noncomputable def evidenceOn_of_kidAnswers (R : DriverCall G P E₀ t)
    (K : ∀ e : E, KidAnswer G R.history e (R.sched e))
    (hproj : ∀ e, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hfroz : ∀ e i, R.history.spoke (R.sched e).1 i =
      R.history.spoke (R.sched e).1 (R.sched e).2)
    (hret : ∀ e i, ((R.sched e).2.val + 1 : ℕ) ≤ i.val →
      (K e).F₁ ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e, (K e).F₁ ⊆ R.roundData.F)
    (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card)
    (hgood : ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    EvidenceOn R :=
  evidenceOn_of_childCerts R (R.childCertsOfAnswers K hproj hfroz hret hsub) e₀ hB hP0 hgood

/-- **§3.5's per-call bound from the children's contracts.** -/
theorem card_U_le_number_bound_of_kidAnswers (R : DriverCall G P E₀ t)
    (K : ∀ e : E, KidAnswer G R.history e (R.sched e))
    (hproj : ∀ e, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hfroz : ∀ e i, R.history.spoke (R.sched e).1 i =
      R.history.spoke (R.sched e).1 (R.sched e).2)
    (hret : ∀ e i, ((R.sched e).2.val + 1 : ℕ) ≤ i.val →
      (K e).F₁ ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e, (K e).F₁ ⊆ R.roundData.F)
    (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card) (ht : 2 ≤ t)
    (hgood : ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_childCerts R (R.childCertsOfAnswers K hproj hfroz hret hsub)
    e₀ hB hP0 ht hgood

end DriverCall

/-! ## 策略层的同一计数 -/

namespace DriverCall

variable [Nonempty E] {tOf : Finset V → Finset E → ℕ}

/-- **策略层的 §3.5 计数，由每实例的孩子合同供数**（`herrU_strategy` 的 `KidAnswer` 版：
前提里没有 `EvOn`／`agree`）。
**空真警示（第 484 批）**：一致前提 `hP0 : ∀ P E₀, 0 < P.card` 不可满足
（`not_uniform_pos_card_pair`），此陈述在 `P = ∅` 处空真；逐实例读数见
`card_U_le_number_bound_of_kidAnswers`。 -/
theorem herrU_strategy_of_kidAnswers
    (DR : ∀ (P : Finset V) (E₀ : Finset E), DriverCall G P E₀ (tOf P E₀))
    (KA : ∀ (P : Finset V) (E₀ : Finset E) (e : E),
      KidAnswer G (DR P E₀).history e ((DR P E₀).sched e))
    (hproj : ∀ (P : Finset V) (E₀ : Finset E) (e : E),
      (DR P E₀).history.pref e ((DR P E₀).sched e).1 ((DR P E₀).sched e).2 = Pref.project)
    (hfroz : ∀ (P : Finset V) (E₀ : Finset E) (e : E) (i : Fin (tOf P E₀)),
      (DR P E₀).history.spoke ((DR P E₀).sched e).1 i =
        (DR P E₀).history.spoke ((DR P E₀).sched e).1 ((DR P E₀).sched e).2)
    (hret : ∀ (P : Finset V) (E₀ : Finset E) (e : E) (i : Fin (tOf P E₀)),
      (((DR P E₀).sched e).2.val + 1 : ℕ) ≤ i.val →
        (KA P E₀ e).F₁ ⊆ (DR P E₀).history.forest ((DR P E₀).sched e).1 i)
    (hsub : ∀ (P : Finset V) (E₀ : Finset E) (e : E),
      (KA P E₀ e).F₁ ⊆ (DR P E₀).roundData.F)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (e₀ : E)
    (hB : ∀ (P : Finset V) (E₀ : Finset E) (i j : Fin (tOf P E₀)),
      (DR P E₀).B i j ⊆ E₀)
    (hP0 : ∀ (P : Finset V) (E₀ : Finset E), 0 < P.card)
    (hgood : ∀ (P : Finset V) (E₀ : Finset E) (H : History V E (tOf P E₀)),
      LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ (DR P E₀).sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
          2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (P : Finset V) (E₀ : Finset E) :
    (((driverStrategy DR P E₀).2.U).card : ℝ) ≤
      10 * ((tOf P E₀ : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) +
        4 * (E₀.card : ℝ) / (tOf P E₀ : ℝ) := by
  have h := card_U_le_number_bound_of_kidAnswers (R := DR P E₀) (K := KA P E₀)
    (hproj P E₀) (hfroz P E₀) (hret P E₀) (hsub P E₀) e₀ (hB P E₀) (hP0 P E₀)
    (htOf P E₀) (hgood P E₀)
  rw [driverStrategy_U]
  simpa [driverRoundData, mul_assoc] using h

/-- **沿层级链的保留集计数**（`herrU_chain` 的 `KidAnswer` 版）。
**空真警示（第 484 批）**：同 `hP0 : ∀ P E₀, 0 < P.card` 不可满足。 -/
theorem herrU_chain_of_kidAnswers
    (DR : ∀ (P : Finset V) (E₀ : Finset E), DriverCall G P E₀ (tOf P E₀))
    (KA : ∀ (P : Finset V) (E₀ : Finset E) (e : E),
      KidAnswer G (DR P E₀).history e ((DR P E₀).sched e))
    (hproj : ∀ (P : Finset V) (E₀ : Finset E) (e : E),
      (DR P E₀).history.pref e ((DR P E₀).sched e).1 ((DR P E₀).sched e).2 = Pref.project)
    (hfroz : ∀ (P : Finset V) (E₀ : Finset E) (e : E) (i : Fin (tOf P E₀)),
      (DR P E₀).history.spoke ((DR P E₀).sched e).1 i =
        (DR P E₀).history.spoke ((DR P E₀).sched e).1 ((DR P E₀).sched e).2)
    (hret : ∀ (P : Finset V) (E₀ : Finset E) (e : E) (i : Fin (tOf P E₀)),
      (((DR P E₀).sched e).2.val + 1 : ℕ) ≤ i.val →
        (KA P E₀ e).F₁ ⊆ (DR P E₀).history.forest ((DR P E₀).sched e).1 i)
    (hsub : ∀ (P : Finset V) (E₀ : Finset E) (e : E),
      (KA P E₀ e).F₁ ⊆ (DR P E₀).roundData.F)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (e₀ : E)
    (hB : ∀ (P : Finset V) (E₀ : Finset E) (i j : Fin (tOf P E₀)),
      (DR P E₀).B i j ⊆ E₀)
    (hP0 : ∀ (P : Finset V) (E₀ : Finset E), 0 < P.card)
    (hgood : ∀ (P : Finset V) (E₀ : Finset E) (H : History V E (tOf P E₀)),
      LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ (DR P E₀).sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
          2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (P : Finset V) (E₀ : Finset E) {γ : ℝ}
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategy DR)
      (driverStrategy_wf DR) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategy DR)
      (driverStrategy_wf DR) d).insts,
      (((driverStrategy DR a.1 a.2).2.U).card : ℝ) ≤
        10 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 *
            Real.sqrt ((a.2.card : ℝ) * (a.1.card : ℝ))) +
          4 * (a.2.card : ℝ) / (γ * ((d : ℝ) + 1) ^ 3) := by
  intro d a ha
  have h := herrU_strategy_of_kidAnswers DR KA hproj hfroz hret hsub htOf e₀ hB hP0
    hgood a.1 a.2
  have htd' := htd d a ha
  simpa only [← htd'] using h

/-! ## §3.6 的显示与工作量 -/

/-- **§3.6's display with the sampling evidence replaced by the children's contracts.**
`display_of_driver_derived` 的 `EvOn`／`agree` 前提在此消失：保留集计数由 `KA` 直接供出；
p. 24 的输入计数 `KB` 与层级识别 `htd` 仍是前提。
**空真警示（第 484 批）**：`hP0` 不可满足，此陈述空真；非空真显示走
`Theorem41.display_of_roundDataLeaf_nat`。 -/
theorem display_of_driver_of_kidAnswers
    (DR : ∀ (P : Finset V) (E₀ : Finset E), DriverCall G P E₀ (tOf P E₀))
    (KA : ∀ (P : Finset V) (E₀ : Finset E) (e : E),
      KidAnswer G (DR P E₀).history e ((DR P E₀).sched e))
    (hproj : ∀ (P : Finset V) (E₀ : Finset E) (e : E),
      (DR P E₀).history.pref e ((DR P E₀).sched e).1 ((DR P E₀).sched e).2 = Pref.project)
    (hfroz : ∀ (P : Finset V) (E₀ : Finset E) (e : E) (i : Fin (tOf P E₀)),
      (DR P E₀).history.spoke ((DR P E₀).sched e).1 i =
        (DR P E₀).history.spoke ((DR P E₀).sched e).1 ((DR P E₀).sched e).2)
    (hret : ∀ (P : Finset V) (E₀ : Finset E) (e : E) (i : Fin (tOf P E₀)),
      (((DR P E₀).sched e).2.val + 1 : ℕ) ≤ i.val →
        (KA P E₀ e).F₁ ⊆ (DR P E₀).history.forest ((DR P E₀).sched e).1 i)
    (hsub : ∀ (P : Finset V) (E₀ : Finset E) (e : E),
      (KA P E₀ e).F₁ ⊆ (DR P E₀).roundData.F)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (e₀ : E)
    (hB : ∀ (P : Finset V) (E₀ : Finset E) (i j : Fin (tOf P E₀)),
      (DR P E₀).B i j ⊆ E₀)
    (hP0 : ∀ (P : Finset V) (E₀ : Finset E), 0 < P.card)
    (hgood : ∀ (P : Finset V) (E₀ : Finset E) (H : History V E (tOf P E₀)),
      LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ (DR P E₀).sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
          2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound DR P E₀)
    (P : Finset V) (E₀ : Finset E) {γ ε : ℝ}
    (hγ1 : 1 ≤ γ) (hε : 0 < ε) (hγε : 16 ≤ ε * γ)
    (hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategy DR)
      (driverStrategy_wf DR) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ((driverStrategy DR P E₀).2.F.card : ℝ) +
        (((driverStrategy DR P E₀).2.U).card : ℝ) +
        (((∑ i, ((driverStrategy DR P E₀).2.kidE i).card) : ℕ) : ℝ) ≤
      ε * (E₀.card : ℝ) +
        (Real.sqrt 2 + γ ^ 2 * 800000 +
            Real.sqrt 2 * ((2 * γ ^ 2 + γ + 64 * γ ^ 7) * ((202 : ℝ) ^ 21 * 2))) *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
  refine display_of_strategy_of_nat_counts P E₀ (driverStrategy DR) (driverStrategy_wf DR)
    hγ1 hε hγε ?_ ?_ ?_
  · show (P.card : ℝ) ≤ 2 * (E₀.card : ℝ)
    exact hnm
  · exact fun d _ => herrU_chain_of_kidAnswers DR KA hproj hfroz hret hsub htOf e₀ hB hP0
      hgood P E₀ htd d
  · exact fun d _ => hrnd_chain DR KB P E₀ htd d

/-- **§3.6's total work, likewise from the children's contracts.**
**空真警示（第 484 批）**：`hP0` 不可满足，此陈述空真。 -/
theorem work_linear_of_driver_of_kidAnswers
    (DR : ∀ (P : Finset V) (E₀ : Finset E), DriverCall G P E₀ (tOf P E₀))
    (KA : ∀ (P : Finset V) (E₀ : Finset E) (e : E),
      KidAnswer G (DR P E₀).history e ((DR P E₀).sched e))
    (hproj : ∀ (P : Finset V) (E₀ : Finset E) (e : E),
      (DR P E₀).history.pref e ((DR P E₀).sched e).1 ((DR P E₀).sched e).2 = Pref.project)
    (hfroz : ∀ (P : Finset V) (E₀ : Finset E) (e : E) (i : Fin (tOf P E₀)),
      (DR P E₀).history.spoke ((DR P E₀).sched e).1 i =
        (DR P E₀).history.spoke ((DR P E₀).sched e).1 ((DR P E₀).sched e).2)
    (hret : ∀ (P : Finset V) (E₀ : Finset E) (e : E) (i : Fin (tOf P E₀)),
      (((DR P E₀).sched e).2.val + 1 : ℕ) ≤ i.val →
        (KA P E₀ e).F₁ ⊆ (DR P E₀).history.forest ((DR P E₀).sched e).1 i)
    (hsub : ∀ (P : Finset V) (E₀ : Finset E) (e : E),
      (KA P E₀ e).F₁ ⊆ (DR P E₀).roundData.F)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (e₀ : E)
    (hB : ∀ (P : Finset V) (E₀ : Finset E) (i j : Fin (tOf P E₀)),
      (DR P E₀).B i j ⊆ E₀)
    (hP0 : ∀ (P : Finset V) (E₀ : Finset E), 0 < P.card)
    (hgood : ∀ (P : Finset V) (E₀ : Finset E) (H : History V E (tOf P E₀)),
      LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ (DR P E₀).sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
          2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound DR P E₀)
    (P : Finset V) (E₀ : Finset E) {γ : ℝ} (hγ16 : 16 ≤ γ)
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategy DR)
      (driverStrategy_wf DR) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ∀ D : ℕ, (∑ d ∈ Finset.range D,
        (((Level.chain P E₀ (driverStrategy DR) (driverStrategy_wf DR) d).verts : ℝ) +
          ((Level.chain P E₀ (driverStrategy DR) (driverStrategy_wf DR) d).edges : ℝ))) ≤
      4 / 3 * (P.card : ℝ) + 4 / 3 * ((E₀.card : ℝ) +
        (10 * (γ ^ 2 * 40000 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) +
          (64 * γ ^ 7 * ((202 : ℝ) ^ 21 * 2) + 2 * (40000 * γ ^ 2) + 40000 * γ) *
            (P.card : ℝ))) :=
  chain_work_linear_counts P E₀ (driverStrategy DR) (driverStrategy_wf DR) hγ16
    (herrU_chain_of_kidAnswers DR KA hproj hfroz hret hsub htOf e₀ hB hP0 hgood P E₀ htd)
    (hrnd_chain DR KB P E₀ htd)

end DriverCall

/-! ## 第 484 批：`hP0` 一致前提的机检判决 -/

/-- **一致形式的「顶点集非空」前提不可满足。** `P = ∅` 给出 `0 < 0`，故
`∀ P : Finset V, 0 < P.card` 无实例。 -/
theorem not_uniform_pos_card (V' : Type*) [Fintype V'] :
    ¬ ∀ P : Finset V', 0 < P.card := by
  intro h
  have h0 := h ∅
  simp at h0

/-- **`KidAnswerCount` 四定理所带的 `hP0` 不可满足**（`P = ∅`，与 `E₀` 无关）。
故 `herrU_strategy_of_kidAnswers`／`herrU_chain_of_kidAnswers`／
`display_of_driver_of_kidAnswers`／`work_linear_of_driver_of_kidAnswers` 在陈述层空真；
逐实例的 `card_U_le_number_bound_of_kidAnswers`（前提 `0 < P.card`）不受影响。 -/
theorem not_uniform_pos_card_pair (V' E' : Type*) [Fintype V'] :
    ¬ ∀ (P : Finset V') (E₀ : Finset E'), 0 < P.card := by
  intro h
  have h0 := h ∅ ∅
  simp at h0

end DLMST