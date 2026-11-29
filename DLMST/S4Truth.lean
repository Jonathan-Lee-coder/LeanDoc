import DLMST.S4OwnP

/-!
# 第四百四十七批：证据用真值候选构造（`hc`／`agree` 从 §4 表面消失）

`DriverEvidence.lean`（第 115 批，`DriverCall` 层）证明：取真值候选
`truthCand r x = H.pref x.1` 时，`EvidenceOn` 的 `hc` 是 `truth_of_historyOn`、`agree` 按定义为真，
`hlost` 是「好调度」假设（由 `exists_schedule_lostOn_paper` 对一个合法调度兑现），只剩 Lemma 3.7 的
逐边步 `edge_ok`。本批把同一构造搬到 `⊥` 主线上（`DriverLite`／`HistoryOpt`），并收尾到
第四百四十六批的论文原样 §4 链：

* `truthCandOpt` —— 每轮把边的历史偏好作为候选（`Option` 史）；
* `truthCandOpt_hc` —— 候选在几何族中（`truth_of_historyOpt_slotOn`；一致性／森林性／`hFsp`
  由 `DriverLite.historyOpt_*` 无条件给出——`⊥` 忠实层的额外便利）；
* `agree_truthOpt` —— 「算法与自己查询一致」对真值候选**按定义成立**（只剩 `slot x.1 = r` 的改写）；
* `evidenceOpt_of_truth` —— 证据整体构造：表面输入只剩 `hlost`（论文 Lemma 3.11 在调用自身
  `n = |P|` 处的亏损界，论文按存在性取好调度后固定）与 `hedge`（Lemma 3.7 的逐边步）；
* `card_U_le_number_bound_of_truthOpt` —— §3.5 的每调用 `U` 计数，**没有** `agree` 前提；
* `theorem_4_1_driver_ownP_truth` —— Theorem 4.1 的这一收尾：`EvOn`／`agree` 从表面消失，
  余下 `hlost`／`hedge`／`htOf`／`KB`／`hnP`／`htd`／常数条件，与论文自己的输入一一对应。

义务 4、`hnP`（Algorithm 2 第 1 行的 Borůvka 预处理）与自建并查集层的收紧不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-! ## 1. 真值候选与一致性 -/

/-- **真值候选（`Option` 史）**：每轮把边的历史偏好作为候选。 `r` 参数只为形状对齐——
成员所在的纤维已把轮次固定为 `schedOpt x.1`。 -/
noncomputable def truthCandOpt (R : DriverLite G P E₀ t) :
    (r : Fin t × Fin t) → {e : E // e ∈ E₀ ∧ R.schedOpt e = r} → Pref :=
  fun _ x => R.historyOpt.pref x.1 (R.schedOpt x.1).1 (R.schedOpt x.1).2

/-- 真值候选在每轮的几何族中：`truth_of_historyOpt_slotOn`（一致性／森林性／`hFsp` 无条件）。 -/
theorem truthCandOpt_hc (R : DriverLite G P E₀ t) :
    ∀ r : Fin t × Fin t,
      truthCandOpt R r ∈ geomFamilyOnOpt (G := G) R.historyOpt R.schedOpt E₀ R.eNOpt r :=
  truth_of_historyOpt_slotOn (G := G) R.historyOpt E₀ R.historyOpt_consistent
    R.historyOpt_isForest R.historyOpt_hFsp R.schedOpt R.eNOpt

/-- **采样协议对真值候选按定义成立**：`agree` 只剩 `schedOpt x.1 = r` 的改写。 -/
theorem agree_truthOpt (R : DriverLite G P E₀ t) (ht : 2 ≤ t) :
    ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ R.schedOpt e = r}),
      x ∈ sampleSetsOn E₀ ht R.schedOpt
        (geomFamilyOnOpt (G := G) R.historyOpt R.schedOpt E₀ R.eNOpt) r →
      truthCandOpt R (R.schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ = R.historyOpt.pref x.1 r.1 r.2 := by
  intro r x _
  show R.historyOpt.pref x.1 (R.schedOpt x.1).1 (R.schedOpt x.1).2 =
    R.historyOpt.pref x.1 r.1 r.2
  rw [x.2.2]

/-! ## 2. 证据与 §3.5 计数 -/

/-- **证据用真值候选构造**：`hc` 由 `truthCandOpt_hc`，`hlost` 与 `edge_ok` 是输入
（论文 Lemma 3.11 的好调度断言与 Lemma 3.7 的逐边步）。 -/
noncomputable def evidenceOpt_of_truth (R : DriverLite G P E₀ t)
    (hlost : (R.historyOpt.lostOn E₀ R.schedOpt : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ))
    (hedge : ∀ e ∈ E₀, ¬ supported G R.roundData.F e →
      R.historyOpt.errOf (estOfOn E₀ R.schedOpt (truthCandOpt R)) e (R.schedOpt e)) :
    EvidenceOpt R :=
  { c := truthCandOpt R
    hc := truthCandOpt_hc R
    edge_ok := hedge
    hlost := hlost }

/-- **§3.5 的每调用 `U` 计数，真值证据版**：没有 `agree` 前提；表面输入是 `hlost` 与 `hedge`。 -/
theorem card_U_le_number_bound_of_truthOpt (R : DriverLite G P E₀ t)
    (hlost : (R.historyOpt.lostOn E₀ R.schedOpt : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ))
    (hedge : ∀ e ∈ E₀, ¬ supported G R.roundData.F e →
      R.historyOpt.errOf (estOfOn E₀ R.schedOpt (truthCandOpt R)) e (R.schedOpt e))
    (ht : 2 ≤ t) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  EvidenceOpt.card_U_le_number_bound (evidenceOpt_of_truth R hlost hedge) ht
    (agree_truthOpt R ht)

end DriverLite

/-! ## 3. Theorem 4.1：证据与采样协议从表面消失 -/

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（论文原样读法，真值证据版）**：第四百四十六批的定理之表面输入
`EvOn`／`agree` 改为 `hlost`（Lemma 3.11 在调用自身 `n = |P|` 处）与 `hedge`（Lemma 3.7 的
逐边步），其余不变（`htOf`／`KB`／`hnP`／`htd`／`γ, j`），结论同：`treeCost ≤ 2kn·|E₀|`。 -/
theorem theorem_4_1_driver_ownP_truth
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((DL P E₀).historyOpt.lostOn E₀ (DL P E₀).schedOpt : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (hedge : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ¬ supported G (DL P E₀).roundData.F e →
      (DL P E₀).historyOpt.errOf
        (estOfOn E₀ (DL P E₀).schedOpt (truthCandOpt (DL P E₀))) e ((DL P E₀).schedOpt e))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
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
    (fun P E₀ => evidenceOpt_of_truth (DL P E₀) (hlost P E₀) (hedge P E₀))
    htOf
    (fun P E₀ => agree_truthOpt (DL P E₀) (htOf P E₀))
    KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
