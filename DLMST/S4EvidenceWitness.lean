import DLMST.S4ChildDataNontrivial
import DLMST.OptCount

/-!
# 第五百零二批：§3.5 采样证据 `EvidenceOpt` 的**具体见证**——`probeLite` 上真偏好即证据

第五百零一批把 494/498 报告里的边界 ①③ 收口之后，剩余边界清单里 `hEv`（即
`DriverLite.EvidenceOpt` 结构）一直只有表面、没有具体居住者。本批在 493 的两顶点单真边实例
`probeLite`（`G2e`，`P = E₀ = univ`，`t = 2`，`roundData.F = {0}`）上把 `EvidenceOpt` **造出来**：

* `c := truthChoice R`（真偏好 `pref e r.1 r.2`）——`hc` 由 `truth_of_historyOptOn` 无条件给出
  （输入恰是 `historyOpt_consistent`/`historyOpt_isForest`/`historyOpt_hFsp`，全部机检）；
* `edge_ok`：本实例每条边都在 `F` 里（`supported_probeLite` 经 `supported_of_mem`），故
  `¬ supported` 假、结论空真；一般形式的封装 `evidenceOptOfSupports` 把该前提显式化；
* `hlost`：`lostOn ≤ |E₀| = 1`（`card_filter_le`）且 `log 2 ≤ 1`（`log_le_sub_one_of_pos`），
  而右侧在 `t = 2` 时 `= 4(2√2+4) + 1 = 8√2 + 17 ≥ 1`；
* `agree`：真偏好与自身一致，**对样本族里的每个点都成立**（不需要样本成员性假设）。

并实例化 `EvidenceOpt.card_U_le_number_bound`（`ht := 2 ≤ 2`），确认 §3.5 计数管线在本见证上
可运行；`U = unsupp ∩ E₀ = ∅`（`U_probeLite_eq_empty`），故计数平凡地为真而非空谈。

**边界（诚实）**：这不是**推导** §3.5 的采样——真实算法选择 `c` 时查询样本族、`agree` 需要
「算法回答自己的查询」这类语义假设，那是算法的执行正确性，不是本见证的数学内容。本见证证明的是：
`EvidenceOpt` 的四个字段在真实实例上**同时可满足**（不是空结构的伪见证），且 `agree` 前提在
该见证下对**所有**纤维点成立（比要求的强）。「构造算法实际产生的 `c`」仍未写，约 100–300 行，
且它属于算法语义层而非论文数学定理层；`hKB` 已在 491 见证、`hendsPres` 已在 499 判定、
逐子树 display 已在 501 推导。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-! ## 1. 一般形式：真偏好即证据（`supported` 全覆盖时） -/

/-- 真偏好作为采样选择：`c r e := pref e r.1 r.2`。 -/
noncomputable def truthChoice (R : DriverLite G P E₀ t) :
    (r : Fin t × Fin t) → {e : E // e ∈ E₀ ∧ R.schedOpt e = r} → Pref :=
  fun r x => R.historyOpt.pref x.1 r.1 r.2

/-- **`htruth`（`Option` 版）的直接应用**：真偏好在每个纤维上都在几何族中。 -/
theorem truthChoice_mem (R : DriverLite G P E₀ t) :
    ∀ r, truthChoice R r ∈ geomFamilyOnOpt (G := G) R.historyOpt R.schedOpt E₀ R.eNOpt r := by
  intro r
  exact truth_of_historyOptOn (G := G) R.historyOpt E₀ R.historyOpt_consistent
    R.historyOpt_isForest R.historyOpt_hFsp R.schedOpt R.eNOpt r

/-- **`edge_ok` 的路由**：`F` 覆盖 `E₀` 时 `¬ supported` 不可达。 -/
theorem truthChoice_edge_ok (R : DriverLite G P E₀ t)
    (hall : ∀ e ∈ E₀, supported G R.roundData.F e) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e →
      R.historyOpt.errOf (estOfOn E₀ R.schedOpt (truthChoice R)) e (R.schedOpt e) :=
  fun e he hns => absurd (hall e he) hns

/-- **`agree` 的一般形式**：真偏好与自身逐点一致，样本成员性假设不被用到。 -/
theorem truthChoice_agree (R : DriverLite G P E₀ t) (ht : 2 ≤ t)
    (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ R.schedOpt e = r})
    (hx : x ∈ sampleSetsOn E₀ ht R.schedOpt
      (geomFamilyOnOpt (G := G) R.historyOpt R.schedOpt E₀ R.eNOpt) r) :
    truthChoice R (R.schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ = R.historyOpt.pref x.1 r.1 r.2 := by
  obtain ⟨e, he, hs⟩ := x
  cases hs
  rfl

/-- **证据封包**：`F` 覆盖 `E₀` 且 `lostOn` 界成立时，真偏好就是一个 `EvidenceOpt`。 -/
noncomputable def evidenceOptOfSupports (R : DriverLite G P E₀ t)
    (hall : ∀ e ∈ E₀, supported G R.roundData.F e)
    (hlost : (R.historyOpt.lostOn E₀ R.schedOpt : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ)) :
    DriverLite.EvidenceOpt R where
  c := truthChoice R
  hc := truthChoice_mem R
  edge_ok := truthChoice_edge_ok R hall
  hlost := hlost

/-! ## 2. `probeLite` 上的具体见证 -/

/-- `probeLite` 的唯一边在 `F` 中（`F = {0}`），故被支持。 -/
theorem supported_probeLite (e : Fin 1) : supported G2e probeLite.roundData.F e := by
  apply supported_of_mem
  rw [F_probeLite]
  fin_cases e
  exact Finset.mem_singleton_self 0

/-- 因此 `probeLite` 的 `F` 支持全部边：`unsupp = ∅`。 -/
theorem unsupp_probeLite_eq_empty : unsupp G2e probeLite.roundData.F = ∅ := by
  refine Finset.not_nonempty_iff_eq_empty.mp ?_
  rintro ⟨e, he⟩
  rw [mem_unsupp] at he
  exact he (supported_probeLite e)

/-- `toCall` 的森林就是 `roundData.F`（`ofClass` 结构字面量，判定性相等）。 -/
theorem toCall_F_probeLite : probeLite.roundData.toCall.F = probeLite.roundData.F := rfl

/-- **`probeLite` 的不支持集为空**：`U = unsupp ∩ E₀ = ∅`。 -/
theorem U_probeLite_eq_empty : probeLite.roundData.toCall.U = ∅ := by
  unfold CallOut.U
  rw [toCall_F_probeLite, unsupp_probeLite_eq_empty, Finset.empty_inter]

/-- `lostOn` 不超过实例边数 `|E₀| = 1`。 -/
theorem lostOn_probeLite_le :
    probeLite.historyOpt.lostOn (Finset.univ : Finset (Fin 1)) probeLite.schedOpt ≤ 1 := by
  have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin 1)))
    (p := fun e => probeLite.historyOpt.badFor e (probeLite.schedOpt e))
  simpa [HistoryOpt.lostOn] using h

/-- **`hlost` 在 `probeLite` 上成立**：左边 `≤ 1`，右边 `= 8√2 + 17 ≥ 1`。 -/
theorem hlost_probeLite :
    (probeLite.historyOpt.lostOn (Finset.univ : Finset (Fin 1)) probeLite.schedOpt : ℝ) *
        Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (2 : ℝ) ^ 2 *
          Real.sqrt (((Finset.univ : Finset (Fin 1)).card : ℝ) *
            ((Finset.univ : Finset (Fin 2)).card : ℝ)) +
        2 * ((Finset.univ : Finset (Fin 1)).card : ℝ) / (2 : ℝ) := by
  have hcard : ((Finset.univ : Finset (Fin 1)).card : ℝ) = 1 := by norm_num
  have hcardP : ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2 := by norm_num
  rw [hcard, hcardP]
  have hlost1 :
      (probeLite.historyOpt.lostOn (Finset.univ : Finset (Fin 1)) probeLite.schedOpt : ℝ) ≤ 1 := by
    exact_mod_cast lostOn_probeLite_le
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hstep :
      (probeLite.historyOpt.lostOn (Finset.univ : Finset (Fin 1)) probeLite.schedOpt : ℝ) *
          Real.log 2 ≤ 1 * 1 :=
    mul_le_mul hlost1 hlog hlog0 (by norm_num)
  have hrhs : (1 : ℝ) ≤ (2 * Real.sqrt 2 + 4) * (2 : ℝ) ^ 2 * Real.sqrt (1 * 2) + 2 * 1 / 2 := by
    have hs2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show (1 : ℝ) * 2 = 2 by norm_num]
    nlinarith
  linarith

/-- **`EvidenceOpt` 在 `probeLite` 上有具体居住者**：真偏好即证据。 -/
noncomputable def evidence_probeLite : DriverLite.EvidenceOpt probeLite :=
  evidenceOptOfSupports (R := probeLite) (fun _ _ => supported_probeLite _) hlost_probeLite

/-- **§3.5 计数管线可运行**：`EvidenceOpt.card_U_le_number_bound` 在本见证上实例化。 -/
theorem evidence_probeLite_card_U :
    ((probeLite.roundData.toCall.U).card : ℝ) ≤
      10 * (2 : ℝ) ^ 2 *
          Real.sqrt (((Finset.univ : Finset (Fin 1)).card : ℝ) *
            ((Finset.univ : Finset (Fin 2)).card : ℝ)) +
        4 * ((Finset.univ : Finset (Fin 1)).card : ℝ) / (2 : ℝ) :=
  DriverLite.EvidenceOpt.card_U_le_number_bound (R := probeLite)
    (Ev := evidence_probeLite) (ht := by norm_num)
    (truthChoice_agree probeLite (by norm_num))

/-- 计数结论在本见证上是 `0 ≤ 4` 这一真命题（不是空谈）。 -/
theorem card_U_probeLite_zero : ((probeLite.roundData.toCall.U).card : ℝ) = 0 := by
  rw [U_probeLite_eq_empty]
  simp

end DLMST
