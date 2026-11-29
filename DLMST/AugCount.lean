import DLMST.AugDriver

/-!
# 第 252 批：统一增广史上的 §3.5 计数——B1 的最后一环（在数据层）

第 251 批让**同一个**统一增广史 `R.augHist Ret` 对所有不支持边 `badFor`。本批把它喂给
`CallOut.RoundData.card_U_le_number_bound_of_all_misOn`——该引理对**任意**历史 `H` 成立，于是：

* `aug_truth_misOn`：把估计取成增广史自己的真值向量 `est e := (augHist Ret).pref e (sched e)`，
  则「误估边」过滤集为空（同一个表达式与自身相等不成立），`hmis` 由 0 给出；
* `card_U_le_number_bound_of_augSteps`：在统一增广史上重跑 §3.5——
  `|U| ≤ 10t²√(|E₀||P|) + 4|E₀|/t`，其中**逐边前提只剩**：`PortalStep`（第 247 批接口）、
  对增广史的投影陈述 `hproj`、`F₁ ⊆ Ret (e 的轮)`、`0 < t`，以及 **Lemma 3.11 在增广史上的
  `lostOn` 界（`hlost`，解析性前提）**。

**边界（这是本批最重要的一句）**：`U` 与 `roundData` 是调用的输出，与历史选择无关，所以
这条定理把「返回进入后续森林」的统一模型与 §3.5 的计数**真正接上了**；但仍不是论文算法的
端到端证明——(i) `hproj` 是对增广史的算法义务（B8），不是从模型推出的；(ii) `hlost` 是
Lemma 3.11 在增广史上的解析界，本库未证；(iii) 返回仅块内传播；并集不保森林性，故
`geomFamily` 的 `htruth`／采样协议没有在增广史上重述（本批走的是 `all_misOn` 的 `est` 口径，
不需要族成员资格）。结论仍为：**可信，未确认**。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **增广史的真值估计没有误估边**：`est e := pref e (sched e)` 时 `est e ≠ pref e (sched e)`
对每个 `e` 都不成立，故误估过滤集为空。 -/
theorem aug_truth_misOn (R : DriverCall G P E₀ t) (Ret : Fin t → Finset E) :
    (E₀.filter fun e =>
      (R.augHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2 ≠
        (R.augHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2) = ∅ := by
  ext e
  simp

/-- **§3.5 的逐调用计数，落在统一增广史上。** `U` 是调用输出，与历史无关；逐边前提为
`PortalStep` 接口、增广史上的投影陈述 `hproj`、返回包含 `F₁`，外加 Lemma 3.11 在增广史上的
`lostOn` 界 `hlost`。 -/
theorem card_U_le_number_bound_of_augSteps (R : DriverCall G P E₀ t)
    (Ret : Fin t → Finset E)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hproj : ∀ e : E, (R.augHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2
      = Pref.project)
    (hRetF : ∀ e : E, (D e).F₁ ⊆ Ret (R.sched e).2)
    (ht : 0 < t)
    (hlost : ((R.augHist (G := G) Ret).lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) := by
  refine CallOut.RoundData.card_U_le_number_bound_of_all_misOn (D := R.roundData)
    (H := R.augHist (G := G) Ret)
    (est := fun e => (R.augHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2)
    (slot := R.sched) (m := (E₀.card : ℝ)) (n := (P.card : ℝ)) ht
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl ?_ hlost ?_
  · intro e he hnot
    exact Or.inl (R.badFor_of_augSteps Ret D hproj hRetF e he hnot)
  · rw [R.aug_truth_misOn Ret]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)

end DriverCall

end DLMST