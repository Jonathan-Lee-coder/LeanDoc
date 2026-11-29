/-
StepPSynthesis.lean —— 第 224 批：门户接口的最终合成（`hFs` ⟹ 支持；边界两见证打包）

第 220–223 批把 `StepDataP` 的图景分段立起。本批做两件事：

* **合成**：`pE < w`（第 221 批）⟹ `pE ≤ w`（第 220 批前提）⟹ `supported`——`StepDataP` +
  `hFs` 下**每条**被跟踪边都被支持（`StepDataP.supported_of_hFs`／驱动层逐边版）；配合第 223 批
  的 `unsupp_false_of_hFs`，`hFs` 下 `badFor` 分支既不可达、`¬supported` 也不可能；
* **打包**：把两侧见证收进单条存在命题——`StepPBoundary.exists_supported`（`GC`：存在
  `StepDataP` 且边被支持）、`exists_unsupp`（`GQ`：存在 `StepDataP` 且边不被支持）、
  `exists_badFor`（`GQ`：历史级 `badFor` 可触发）、`boundary_sharp`（两者并存）。

边界不变：一般实例 `StepDataP` 存在性（B1／B7）、B2、一般 Lemma 3.7、义务 4。
-/
import DLMST.StepPCompose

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

/-- **`hFs` 把接口压回有效投影侧**：子森林在槽位森林内 ⟹ `supported`（第 221 批的 `pE < w`
推 `pE ≤ w`，接第 220 批）。 -/
theorem supported_of_hFs (D : StepDataP (G := G) H e F F₁ b r)
    (hFs : F₁ ⊆ H.forest b r) : DLMST.supported G F e :=
  D.supported (le_of_lt (D.pE_lt_weight hFs))

end StepDataP

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} [Nonempty E]

/-- **驱动层合成**：逐边 `StepDataP` + 逐边子森林包含 ⟹ 每条实例边被支持。 -/
theorem supported_of_stepsP_hFs (R : DriverCall G P E₀ t) (F₁ : E → Finset E)
    (D : ∀ (e : E), e ∈ E₀ →
      StepDataP (G := G) R.history e R.roundData.F (F₁ e) (R.sched e).1 (R.sched e).2)
    (hFs : ∀ e ∈ E₀, F₁ e ⊆ R.history.forest (R.sched e).1 (R.sched e).2) :
    ∀ e ∈ E₀, supported G R.roundData.F e :=
  fun e he => (D e he).supported_of_hFs (hFs e he)

end DriverCall

/-! ## 边界见证打包 -/

namespace StepPBoundary

/-- 有效投影侧：`GC` 上存在 `StepDataP`，且被跟踪边 `e2` 被支持（第 218 批 `demoP`）。 -/
theorem exists_supported :
    ∃ (H : History (Fin 4) (Fin 4) 1)
      (_D : StepDataP (G := PortalChildDemo.GC) H 2 {0, 1, 3} {0, 1, 3} 0 0),
      supported PortalChildDemo.GC {0, 1, 3} 2 :=
  ⟨PortalChildDemo.HC, PortalChildDemo.demoP, PortalChildDemo.demoP_supported⟩

/-- 投影无效侧：`GQ` 上存在 `StepDataP`，且被跟踪边 `e0` 不被支持（第 222 批 `demoQ`）。 -/
theorem exists_unsupp :
    ∃ (H : History (Fin 4) (Fin 4) 2)
      (_D : StepDataP (G := StepPDemo.GQ) H 0 {1, 2, 3} {1, 2, 3} 0 0),
      ¬ supported StepPDemo.GQ {1, 2, 3} 0 :=
  ⟨StepPDemo.QH, StepPDemo.demoQ, StepPDemo.demoQ_unsupp⟩

/-- `GQ` 上历史级 `badFor` 可经接口触发（第 222 批 `demoQ_badFor`）。 -/
theorem exists_badFor :
    ∃ (H : History (Fin 4) (Fin 4) 2)
      (_D : StepDataP (G := StepPDemo.GQ) H 0 {1, 2, 3} {1, 2, 3} 0 0),
      H.badFor (0 : Fin 4) ((0 : Fin 2), (0 : Fin 2)) :=
  ⟨StepPDemo.QH, StepPDemo.demoQ, StepPDemo.demoQ_badFor⟩

/-- **边界是尖锐的**：`StepDataP` 的支持与不支持两侧同时有机检见证。 -/
theorem boundary_sharp :
    (∃ (H : History (Fin 4) (Fin 4) 1)
      (_D : StepDataP (G := PortalChildDemo.GC) H 2 {0, 1, 3} {0, 1, 3} 0 0),
      supported PortalChildDemo.GC {0, 1, 3} 2) ∧
    (∃ (H : History (Fin 4) (Fin 4) 2)
      (_D : StepDataP (G := StepPDemo.GQ) H 0 {1, 2, 3} {1, 2, 3} 0 0),
      ¬ supported StepPDemo.GQ {1, 2, 3} 0) :=
  ⟨exists_supported, exists_unsupp⟩

end StepPBoundary

end

end DLMST