import DLMST.S4Truth

/-!
# 第四百四十八批：证据用 `badFor` 形（Lemma 3.7 的原命题）构造

第四百四十七批把证据的 `hc`／`agree` 换成真值候选后，`edge_ok` 仍是带估计的 `errOf` 形：
`badFor e (sched e) ∨ est e ≠ pref e (sched e)`。第二百三十批（`DriverCall` 层）的
`badFor_of_unsupp_one`／`badFor_of_procChains` 表明论文 Lemma 3.7 的原命题只是**前件**：

  e 不被 `F` 支持 ⟹ 轮次 `ρ(e)` 是坏轮（`H.badFor e (ρ e)`）——**没有**估计项。

本批把 `⊥` 主线的证据与 §4 表面改成这一形（`est` 项根本不出现在表面），对齐论文原文：

* `evidenceOpt_of_badFor` —— `edge_ok := fun e he hns => Or.inl (hbad e he hns)`；
* `card_U_le_number_bound_of_badFor` —— §3.5 每调用 `U` 计数，表面 = `hlost` + `hbad`；
* `theorem_4_1_driver_ownP_badFor` —— Theorem 4.1 收尾：表面 = `hlost`（Lemma 3.11 于调用自身
  `|P|`）／`hbad`（Lemma 3.7 原命题）／`KB`（p. 24 计数数据）／`htOf`／`hnP`／`htd`／常数条件。

机检结果：`lake env lean` 通过，无 `sorry`。

**更正（第 479 批）**：`hnP` 是**统一**前提，在 `P ≠ ∅, E₀ = ∅` 上机检可反驳
（`S4Admissible.not_uniform_nP`），故本文件的 `theorem_4_1_driver_ownP_badFor` 空真。非空真
替换见 `S4Admissible.theorem_4_1_driver_ownP_badFor_linearAdm`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **证据用 Lemma 3.7 原命题构造**：不被 `F` 支持的边，其轮次是坏轮；估计项不出现在表面。 -/
noncomputable def evidenceOpt_of_badFor (R : DriverLite G P E₀ t)
    (hlost : (R.historyOpt.lostOn E₀ R.schedOpt : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ))
    (hbad : ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.historyOpt.badFor e (R.schedOpt e)) :
    EvidenceOpt R :=
  { c := truthCandOpt R
    hc := truthCandOpt_hc R
    edge_ok := fun e he hns => Or.inl (hbad e he hns)
    hlost := hlost }

/-- **§3.5 的每调用 `U` 计数，`badFor` 表面**：前提只有 `hlost` 与 `hbad`。 -/
theorem card_U_le_number_bound_of_badFor (R : DriverLite G P E₀ t)
    (hlost : (R.historyOpt.lostOn E₀ R.schedOpt : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ))
    (hbad : ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.historyOpt.badFor e (R.schedOpt e))
    (ht : 2 ≤ t) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  EvidenceOpt.card_U_le_number_bound (evidenceOpt_of_badFor R hlost hbad) ht
    (agree_truthOpt R ht)

end DriverLite

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（`badFor` 表面）**：表面输入 = `hlost`（Lemma 3.11 于 `|P|`）／`hbad`（Lemma 3.7
原命题）／`KB`（p. 24）／`htOf`／`hnP`／`htd`／常数条件；结论同 `treeCost ≤ 2kn·|E₀|`。 -/
theorem theorem_4_1_driver_ownP_badFor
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
    (fun P E₀ => evidenceOpt_of_badFor (DL P E₀) (hlost P E₀) (hbad P E₀))
    htOf
    (fun P E₀ => agree_truthOpt (DL P E₀) (htOf P E₀))
    KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
