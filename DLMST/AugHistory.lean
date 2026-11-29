import DLMST.StepReturnMSF

/-!
# 第 248 批：增广史——子返回进入后续轮次的森林

第 130 批的反例说明：纯表历史从不吸收子返回，投影边永远 `project`，`badFor` 不出现；
第 131 批在具体实例上做了最小修复（把返回插入下一轮森林）。本批把该修复**一般化**：

* `History.aug`：从轮次 `r + 1` 起，所有森林并入子返回 `F₁`；辐条不变，动作按增广状态重算。
* `History.aug_consistent`：增广史一致（动作就是 `actOf`，按定义成立）。
* `aug_forest_le`／`aug_hret`：原森林仍被包含；`i ≥ r + 1` 的增广森林含 `F₁`。
* `StepData.ofPortalMSFAug`：在**增广史**里产出 `StepData`——`hcons` 与 `hret` 由增广导出，
  `hproj` 从原史转来（`e` 自己的轮次森林未变），其余仍需 `hmsf`／`hsub`／门户连通等。
* `DriverCall.PortalStep.toStepDataAug`：把第 247 批的每边打包接到增广史。
* `DriverCall.badFor_aug`：不支持边在增广史里出现坏轮——返回由此**确实**进入坏轮的产生，
  而不是像第 130 批那样无返回可依。

**边界**：这是「历史层」的接线：增广只发生在数据层，模型仍无真正的递归调用；`hproj`
（B8）、B2、一般 Lemma 3.7 不变。增广史与原史在第 `r` 轮之前的行相同，所以这不改变
`e` 自己轮次的 `project` 判定。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace History

variable {t : ℕ}

/-- **增广史**：轮 `r` 之后（严格大于）的森林并入子返回 `F₁`；辐条不变，动作按增广状态重算。 -/
noncomputable def aug (H : History V E t) (r : Fin t) (F₁ : Finset E) : History V E t where
  spoke := H.spoke
  forest b i := if r < i then H.forest b i ∪ F₁ else H.forest b i
  pref e b i :=
    actOf G (H.spoke b i) (if r < i then H.forest b i ∪ F₁ else H.forest b i) e

/-- 增广史一致：动作按构造就是增广状态的 `actOf`。 -/
theorem aug_consistent (H : History V E t) (r : Fin t) (F₁ : Finset E) :
    (H.aug (G := G) r F₁).Consistent (G := G) :=
  fun _ _ _ => rfl

/-- 原森林被增广森林包含。 -/
theorem aug_forest_le (H : History V E t) (r : Fin t) (F₁ : Finset E) (b i : Fin t) :
    H.forest b i ⊆ (H.aug (G := G) r F₁).forest b i := by
  by_cases h : r < i
  · simp [aug, h]
  · simp [aug, h]

/-- `r` 之后所有轮次的增广森林都含 `F₁`（`hret` 的形状）。 -/
theorem aug_hret (H : History V E t) (r : Fin t) (F₁ : Finset E) (b : Fin t) :
    ∀ i : Fin t, (r.val + 1 : ℕ) ≤ i.val →
      F₁ ⊆ (H.aug (G := G) r F₁).forest b i := by
  intro i hi
  have h : r < i := Fin.lt_def.mpr hi
  simp [aug, h]

/-- `r` 轮自身的森林未被增广。 -/
theorem aug_forest_own (H : History V E t) (r : Fin t) (F₁ : Finset E) (b : Fin t) :
    (H.aug (G := G) r F₁).forest b r = H.forest b r := by
  simp [aug]

/-- 增广史在 `e` 自己轮次上的动作与原史一致（该轮森林未变）。 -/
theorem aug_pref_own (H : History V E t) (hc : H.Consistent (G := G)) (r : Fin t)
    (F₁ : Finset E) (e : E) (b : Fin t) :
    (H.aug (G := G) r F₁).pref e b r = H.pref e b r := by
  show actOf G (H.spoke b r) (if r < r then H.forest b r ∪ F₁ else H.forest b r) e
    = H.pref e b r
  rw [ite_eq_right (lt_irrefl r), ← hc e b r]

/-- 辐条不动。 -/
theorem aug_spoke (H : History V E t) (r : Fin t) (F₁ : Finset E) (b i : Fin t) :
    (H.aug (G := G) r F₁).spoke b i = H.spoke b i := rfl

end History

namespace StepData

variable {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-- **增广史里的 `StepData`**：`hcons` 由 `aug_consistent`，`hret` 由 `aug_hret`，
`hproj` 从原史转到 `aug_pref_own`（`e` 自己的轮次森林未变），`hsub`／`hspoke`／`hmsf`／
门户连通／辐条界照给；辐条与「辐条 ∈ `S`」在增广史中不变量直接转用。 -/
noncomputable def ofPortalMSFAug (S : Finset E)
    (hcons : H.Consistent (G := G)) (hproj : H.pref e b r = Pref.project)
    (hfroz : ∀ i, H.spoke b i = H.spoke b r)
    (hsub : F₁ ⊆ F)
    (hspoke : ∀ x, incident G x (H.spoke b r x))
    (hmsf : IsMSFOf G S F₁)
    (hσS : ∀ x, H.spoke b r x ∈ S)
    (hconn : Conn (portalGraph G (H.spoke b r)) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e)))
    (hspokeW : ∀ f ∈ S, G.weight (H.spoke b r (G.src f)) ≤ G.weight e ∧
      G.weight (H.spoke b r (G.dst f)) ≤ G.weight e) :
    StepData (G := G) (H.aug (G := G) r F₁) e F F₁ b r :=
  StepData.ofPortalMSF (H := H.aug (G := G) r F₁) (G := G) (F₁ := F₁) S
    (History.aug_consistent H r F₁)
    (by rw [History.aug_pref_own H hcons]; exact hproj)
    (fun i => hfroz i)
    (H.aug_hret r F₁ b) hsub hspoke hmsf hσS hconn hspokeW

end StepData

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **每边打包接到增广史**：第 247 批的 `PortalStep` 在 `R.history` 的增广版上产出 `StepData`。 -/
noncomputable def PortalStep.toStepDataAug {e : E} (D : PortalStep (G := G) R e) :
    StepData (G := G) (R.history.aug (G := G) (R.sched e).2 D.F₁) e
      R.roundData.F D.F₁ (R.sched e).1 (R.sched e).2 :=
  StepData.ofPortalMSFAug (G := G) (F₁ := D.F₁) D.S
    R.history_consistent D.proj D.froz D.sub
    (fun x => R.history_spoke_incident (R.sched e).1 (R.sched e).2 x)
    D.msf D.σS D.conn D.spokeW

/-- **增广史上的坏轮**：不支持边在「返回进入后续森林」的历史里确实出现坏轮。 -/
theorem badFor_aug {e : E} (D : PortalStep (G := G) R e)
    (hnot : ¬ supported G R.roundData.F e) :
    (R.history.aug (G := G) (R.sched e).2 D.F₁).badFor e (R.sched e) :=
  D.toStepDataAug.badFor hnot

end DriverCall

end DLMST