import DLMST.RoundsOpt
import DLMST.S4BadFor

/-!
# 第四百五十一批：`⊥` 世界的单层数据 `StepDataOpt`——由逐边单层数据得 `hbad`

第四百四十九批在 `Option` 辐条世界推出了投影规则（`pref_project_of_unsuppOpt`），第四百五十批
推出了 `Option` 版 Claim 3.6（`claim_3_6Opt`）与 Lemma 3.7（`lemma37_project_stepOpt`／
`lemma37_project_errorOpt`）。本批把它们打包成 `HistoryOpt` 上的**单层数据**，逐字对应
`OneStep.StepData`，并把驱动的 `hbad` 从「每边的坏轮结论」降为「每边的一层算法数据」：

* `StepDataOpt` —— 边 `e` 在其被指派的轮 `(b, r)` 上的单层数据：一致性、投影动作（与
  `StepData.hproj` 同形；其推导见 `pref_project_of_unsuppOpt`）、块内辐条冻结、返回包含、子森林
  子集、子实例 `S`、升举路径 `es`（`Option` portal）、`hspoke`／`hσS` 的 `some` 形；
* `StepDataOpt.hpref`／`haction`／`conn`／`step_error`／`badFor` —— 与 `StepData` 逐条对应；
* `DriverLite.badFor_of_stepsOnOpt` —— 每边一层数据 ⟹ Lemma 3.7 原命题（`hbad`）；
* `LeafDriver.theorem_4_1_driver_ownP_steps` —— Theorem 4.1 收尾：表面 = 逐边单层数据
  + `hlost` + `KB` + `htOf` + `hnP` + `htd` + 常数条件。

**边界（诚实）**：`hproj` 仍是字段（论文 Lemma 3.7 的前提「该边在此轮被投影」）；在
「两端都有辐条且 portal 互异、辐条不重于 `e`」时它由第四百四十九批的规则推出，其余情形算法取
`find`，不在 Lemma 3.7 的适用范围内——这与全 `E` 值世界的 `StepData` 完全同形。`hfroz` 仍是
前提（块内辐条冻结），驱动记录本身不保证它。`hret`／`hsub`／`hmsf`／`hlift`／`hliftmem` 是递归
子调用的算法数据。义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **`⊥` 世界的单层数据**：`StepData` 的 `Option` 辐条版。辐条为 `none` 时不入射、不入 `S`，
所以 `hspoke`／`hσS` 只在 `some` 上陈述。 -/
structure StepDataOpt (G : WGraph V E) (H : HistoryOpt V E t) (e : E) (F F₁ : Finset E)
    (b : Fin t) (r : Fin t) where
  hcons : H.Consistent (G := G)
  hproj : H.pref e b r = Pref.project
  hfroz : ∀ i, H.spoke b i = H.spoke b r
  hret : ∀ i, ((r.val + 1 : ℕ) ≤ i.val) → F₁ ⊆ H.forest b i
  hsub : F₁ ⊆ F
  S : Finset E
  es : List E
  hmsf : IsMSFOf G S F₁
  hspoke : ∀ x a, H.spoke b r x = some a → incident G x a
  hσS : ∀ x a, H.spoke b r x = some a → a ∈ S
  hlift : Path G (portalOpt G (H.spoke b r) (G.src e)) es (portalOpt G (H.spoke b r) (G.dst e))
  hliftmem : ∀ g ∈ es, g ∈ S ∧ G.weight g ≤ G.weight e

namespace StepDataOpt

variable {t : ℕ} {H : HistoryOpt V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-- 记录的动作是投影 ⟹ 该轮状态不取 `find`。 -/
theorem hpref (D : StepDataOpt (G := G) H e F F₁ b r) :
    ¬ prefFindOpt G (H.spoke b r) (H.forest b r) e := by
  have h : actOfOpt G (H.spoke b r) (H.forest b r) e = Pref.project :=
    (D.hcons e b r).symm.trans D.hproj
  intro hf
  rw [actOfOpt_find hf] at h
  exact Pref.noConfusion h

/-- 块内整行动作 = 冻结辐条向量的 `actOfOpt`。 -/
theorem haction (D : StepDataOpt (G := G) H e F F₁ b r) :
    ∀ i, H.pref e b i = actOfOpt G (H.spoke b r) (H.forest b i) e := by
  intro i
  rw [D.hcons e b i, D.hfroz i]

/-- Claim 3.6（`Option` 版）在单层内：子调用的数据给出返回连接。 -/
theorem conn (D : StepDataOpt (G := G) H e F F₁ b r) :
    Conn G (belowLe G F₁ (max (G.weight e) (pEOpt G (H.spoke b r) e))) (G.src e) (G.dst e) :=
  claim_3_6Opt D.hmsf D.hspoke D.hσS D.hlift D.hliftmem

/-- 单层的逐轮识别：返回森林不支持 `e` ⟹ 被指派的槽位是错误。 -/
theorem step_error (D : StepDataOpt (G := G) H e F F₁ b r) (est : E → Pref)
    (hnot : ¬ supported G F e) :
    error (H.pref e) (fun _ => est e) (b, r) :=
  lemma37_project_errorOpt (F₁ := F) (Fre := F₁) (σ := H.spoke b r) (F := H.forest b)
    (e := e) (b := b) (r := r) (H.pref e) (fun _ => est e)
    D.haction D.hpref D.hret D.hsub D.conn hnot

/-- 槽位是坏轮：真估计下错误只剩坏轮一支。 -/
theorem badFor (D : StepDataOpt (G := G) H e F F₁ b r) (hnot : ¬ supported G F e) :
    H.badFor e (b, r) := by
  rcases D.step_error (fun e' => H.pref e' b r) hnot with h | h
  · exact h
  · exact absurd rfl h

end StepDataOpt

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **逐边单层数据 ⟹ `hbad`**（`⊥` 主线）。 -/
theorem badFor_of_stepsOnOpt (R : DriverLite G P E₀ t) (F₁ : E → Finset E)
    (D : ∀ (e : E), e ∈ E₀ →
      StepDataOpt (G := G) R.historyOpt e R.roundData.F (F₁ e)
        (R.schedOpt e).1 (R.schedOpt e).2) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.historyOpt.badFor e (R.schedOpt e) :=
  fun e he hnot => (D e he).badFor hnot

end DriverLite

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（逐边单层数据表面）**：`hbad` 由 `StepDataOpt` 的每边一层数据给出；其余表面
不变（`hlost`／`KB`／`htOf`／`hnP`／`htd`／常数条件）。 -/
theorem theorem_4_1_driver_ownP_steps
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((DL P E₀).historyOpt.lostOn E₀ (DL P E₀).schedOpt : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (F₁ : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (D : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      StepDataOpt (G := G) (DL P E₀).historyOpt e (DL P E₀).roundData.F (F₁ P E₀ e)
        ((DL P E₀).schedOpt e).1 ((DL P E₀).schedOpt e).2)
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
  theorem_4_1_driver_ownP_badFor DL hlost
    (fun P E₀ => badFor_of_stepsOnOpt (DL P E₀) (F₁ P E₀) (D P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
