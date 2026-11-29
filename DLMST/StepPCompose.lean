/-
StepPCompose.lean —— 第 223 批：门户接口的合成法则（`¬supported` ⟹ `pE > w`；槽位森林包含 ⟹ 空真）

前四批把 `StepDataP` 的两侧都立了起来：第 220 批（`pE ≤ w` ⟹ 支持）、第 221 批（子森林在槽位森林
内 ⟹ `pE < w`）、第 222 批（`pE > w` 侧的非空真见证 `demoQ`）。本批给出三条合成命题：

* `StepDataP.pE_gt_of_unsupp`：`StepDataP` + `¬ supported` ⟹ `w(e) < pE`——第 220 批 `supported`
  的逆否；一层数据下，不被支持的唯一方式是投影无效；
* `StepDataP.unsupp_false_of_hFs`：`StepDataP` + 子森林在槽位森林内 + `¬ supported` ⟹ False——
  第 221 批的 `pE < w` 与本批的 `pE > w` 相抵：`hFs` 把 `badFor` 分支从 `StepDataP` 里完全排除；
* `DriverCall.pE_gt_of_stepsP`／`DriverCall.unsupp_false_of_stepsP_hFs`：驱动层逐边版。

实例层面：第 222 批 `demoQ` 恰好落在「`hFs` 失效」的一侧（槽位 `(0,0)` 森林为空，机检
`demoQ_not_hFs`），与 `demoQ_unsupp`／`demoQ_threshold` 一致；`demoQ_pE_gt_by_interface` 用本批
接口复证 `5 < 10`。B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPWitness

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

namespace StepDataP

/-- **不被支持迫使投影无效**：`StepDataP` + `¬ supported` ⟹ `w(e) < pE`
（第 220 批 `supported` 的逆否）。 -/
theorem pE_gt_of_unsupp (D : StepDataP (G := G) H e F F₁ b r)
    (hnot : ¬ DLMST.supported G F e) :
    G.weight e < pE G (H.spoke b r) e := by
  by_contra h
  exact hnot (D.supported (not_lt.mp h))

/-- **槽位森林包含下的空真排除**：`StepDataP` + 子森林在槽位森林内 + `¬ supported` ⟹ False。
`pE < w`（第 221 批）与 `pE > w`（本批）不可兼得。 -/
theorem unsupp_false_of_hFs (D : StepDataP (G := G) H e F F₁ b r)
    (hFs : F₁ ⊆ H.forest b r) (hnot : ¬ DLMST.supported G F e) : False :=
  absurd (D.pE_lt_weight hFs)
    (not_lt.mpr (le_of_lt (D.pE_gt_of_unsupp hnot)))

end StepDataP

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} [Nonempty E]

/-- **驱动层「不支持 ⟹ 投影无效」**：逐边 `StepDataP` + 逐边 `¬ supported` ⟹ 逐边 `pE > w`。 -/
theorem pE_gt_of_stepsP (R : DriverCall G P E₀ t) (F₁ : E → Finset E)
    (D : ∀ (e : E), e ∈ E₀ →
      StepDataP (G := G) R.history e R.roundData.F (F₁ e) (R.sched e).1 (R.sched e).2)
    (hnot : ∀ e ∈ E₀, ¬ supported G R.roundData.F e) :
    ∀ e ∈ E₀, G.weight e < pE G (R.history.spoke (R.sched e).1 (R.sched e).2) e :=
  fun e he => (D e he).pE_gt_of_unsupp (hnot e he)

/-- **驱动层空真排除**：逐边 `StepDataP` + 逐边子森林包含 + 某条实例边不被支持 ⟹ False。 -/
theorem unsupp_false_of_stepsP_hFs (R : DriverCall G P E₀ t) (F₁ : E → Finset E)
    (D : ∀ (e : E), e ∈ E₀ →
      StepDataP (G := G) R.history e R.roundData.F (F₁ e) (R.sched e).1 (R.sched e).2)
    (hFs : ∀ e ∈ E₀, F₁ e ⊆ R.history.forest (R.sched e).1 (R.sched e).2)
    (e : E) (he : e ∈ E₀) (hnot : ¬ supported G R.roundData.F e) : False :=
  (D e he).unsupp_false_of_hFs (hFs e he) hnot

end DriverCall

namespace StepPDemo

/-- `demoQ` 的投影无效，经本批接口复证：`w(e0) = 5 < pE = 10`。 -/
theorem demoQ_pE_gt_by_interface : GQ.weight (0 : Fin 4) < pE GQ σQ 0 :=
  demoQ.pE_gt_of_unsupp demoQ_unsupp

/-- 与一般命题对照：`demoQ` 恰好落在 `hFs` **失效**的一侧（槽位 `(0,0)` 森林为空）。 -/
theorem demoQ_not_hFs : ¬ ({1, 2, 3} : Finset (Fin 4)) ⊆ QH.forest 0 0 := by
  rw [QH_forest_00]
  decide

end StepPDemo

end

end DLMST