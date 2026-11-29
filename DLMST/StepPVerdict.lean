/-
StepPVerdict.lean —— 第 239 批：见证图上的判决不变性（返回集放开，判决不变）

227–238 批把 `StepDataP` 的返回集 `C` 在两幅见证图上从 1 种放到 15 种。本批显示：这整条自由度对
**判决**没有任何影响——两张图都被 `pE ≤ w(e)` 钉在「支持」一侧：

* `Y_supported_of_step`／`Z_supported_of_step`：`pE = 1 ≤ 5 = w(e0)`（`pE_Y`／`pE_Z`），
  故任意槽位、任意 `F`、`F₁` 的 `StepDataP` 都推出 `supported G F 0`（第 220 批 `StepDataP.supported`）；
* `Y_no_unsupp`／`Z_no_unsupp`：`¬supported` 在见证图上与 `StepDataP` 不可共存；
* `Y_anyC_still_supported`／`Z_lastslot_still_supported`：232／237 批的「任意非空 `C` 都可行」不改变
  判决——正是第 220–223 批「接口在 `pE ≤ w` 时只产支持、在 `pE > w` 时才有非空内容」的实例落点，
  非空一侧的见证是第 222 批 `demoQ`（`pE = 10 > 5`）。

结论：`C` 的自由度是门户图结构与 `hret` 的副产物，`StepDataP` 的效力完全由 `pE` 与 `w(e)` 的比较
决定。B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPLastSlot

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

namespace StepPVerdict

open StepPHFs StepPFlex StepPZFree StepPAnyC

/-- **GY 的判决不变**：任意槽位、任意森林的 `StepDataP` 都使 `e0` 被支持（`pE = 1 ≤ 5`）。 -/
theorem Y_supported_of_step {F F₁ : Finset (Fin 4)} {b r : Fin 2}
    (D : StepDataP (G := GY) HY (0 : Fin 4) F F₁ b r) :
    supported GY F (0 : Fin 4) := by
  refine D.supported ?_
  rw [show HY.spoke b r = StepPHFs.σZ from rfl, pE_Y, GY_w0]
  norm_num

/-- **GZ 的判决不变**：同理（`pE = 1 ≤ 5`）。 -/
theorem Z_supported_of_step {F F₁ : Finset (Fin 4)} {b r : Fin 2}
    (D : StepDataP (G := GZ) HZ (0 : Fin 4) F F₁ b r) :
    supported GZ F (0 : Fin 4) := by
  refine D.supported ?_
  rw [show HZ.spoke b r = StepPHFs.σZ from rfl, pE_Z, GZ_w0]
  norm_num

/-- GY 上「不支持」与 `StepDataP` 不可共存。 -/
theorem Y_no_unsupp {F F₁ : Finset (Fin 4)} {b r : Fin 2}
    (D : StepDataP (G := GY) HY (0 : Fin 4) F F₁ b r)
    (hnot : ¬ supported GY F (0 : Fin 4)) : False :=
  hnot (Y_supported_of_step D)

/-- GZ 上「不支持」与 `StepDataP` 不可共存。 -/
theorem Z_no_unsupp {F F₁ : Finset (Fin 4)} {b r : Fin 2}
    (D : StepDataP (G := GZ) HZ (0 : Fin 4) F F₁ b r)
    (hnot : ¬ supported GZ F (0 : Fin 4)) : False :=
  hnot (Z_supported_of_step D)

/-- 232 批的全部 15 种返回集都不改变 GY 的判决。 -/
theorem Y_anyC_still_supported (C : Finset (Fin 4)) (hne : C.Nonempty) :
    supported GY FY (0 : Fin 4) :=
  Y_supported_of_step (StepPAnyC.demoYC C hne)

/-- 237 批末槽的全部 15 种返回集都不改变 GZ 的判决。 -/
theorem Z_lastslot_still_supported (C : Finset (Fin 4)) (hne : C.Nonempty) :
    supported GZ Finset.univ (0 : Fin 4) :=
  Z_supported_of_step (demoZC C hne)

/-- 收口：两张见证图的接口都只产支持（任意槽位、任意森林）。 -/
theorem witness_verdict_invariant :
    (∀ {F F₁ : Finset (Fin 4)} {b r : Fin 2}
      (D : StepDataP (G := GY) HY (0 : Fin 4) F F₁ b r), supported GY F (0 : Fin 4)) ∧
    (∀ {F F₁ : Finset (Fin 4)} {b r : Fin 2}
      (D : StepDataP (G := GZ) HZ (0 : Fin 4) F F₁ b r), supported GZ F (0 : Fin 4)) :=
  ⟨fun D => Y_supported_of_step D, fun D => Z_supported_of_step D⟩

end StepPVerdict

end

end DLMST