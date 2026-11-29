/-
DriverPortalAll.lean —— 第 219 批：`StepDataP` 在 `callGG` 上处处为空

第 217 批机检 `StepDataP` 在 `callGG`、`e = 2`、批次 `(0,2)` 处不成立。本批说明那不是该位的
偶然，而是驱动辐条向量与轮末森林的结构性错位：

* `σGG_not_mem_F`：辐条值全在 `{4,5,6}`（`σGG 0 = 5`、`1 = 6`、`2 = σGG 3 = 4`），
  与 `roundData.F = {0,1,3}` 不交；
* `no_StepDataP_all`：对**任意**被跟踪边 `e`、任意 `F₁`、任意轮 `(b, r)`，
  `StepDataP` 都不存在——`heσ` 把 `σ(src e)` 放进 `F₁`，`hsub` 把 `F₁` 压回
  `roundData.F`，而辐条值从不落在 `{0,1,3}` 内；
* 对照：父方口径 `stepGGT`（第 214 批）仍居留，且第 218 批在 `GC` 上给出 `StepDataP`
  的正居留者——故 217/219 的空性**专属于该驱动的轮末森林与冻结辐条**。

诚实边界：这是单驱动（`callGG`）上的全称空性定理，不是「`StepDataP` 一般不可满足」；B1／B7、
B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.DriverSatisfy

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open Classical
open DriverGeneral

noncomputable section

namespace DriverGeneral

/-- 辐条值全在 `{4,5,6}`：没有一个落在 `roundData.F = {0,1,3}` 里。 -/
theorem σGG_not_mem_F : ∀ x : Fin 4, σGG x ∉ ({0, 1, 3} : Finset (Fin 7)) := by
  intro x
  fin_cases x
  · change σGG (0 : Fin 4) ∉ ({0, 1, 3} : Finset (Fin 7))
    rw [σGG_0]
    decide
  · change σGG (1 : Fin 4) ∉ ({0, 1, 3} : Finset (Fin 7))
    rw [σGG_1]
    decide
  · change σGG (2 : Fin 4) ∉ ({0, 1, 3} : Finset (Fin 7))
    rw [σGG_2]
    decide
  · change σGG (3 : Fin 4) ∉ ({0, 1, 3} : Finset (Fin 7))
    rw [σGG_3]
    decide

/-- **`StepDataP` 在 `callGG` 上处处为空**：任意边、任意 `F₁`、任意轮。 -/
theorem no_StepDataP_all (e : Fin 7) (F₁ : Finset (Fin 7)) (b r : Fin 4) :
    (StepDataP (G := GG) callGG.history e callGG.roundData.F F₁ b r) → False := by
  intro D
  have hmem : callGG.history.spoke b r (GG.src e) ∈ ({0, 1, 3} : Finset (Fin 7)) := by
    have h := D.hsub D.heσ.1
    rwa [DriverCall.roundData_F, callGG_sc, show (4 : ℕ) ^ 2 = 16 from rfl,
      preF_sixteen] at h
  rw [callGG_spoke_eq] at hmem
  exact σGG_not_mem_F _ hmem

end DriverGeneral

end

end DLMST