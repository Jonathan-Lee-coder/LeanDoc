/-
DriverSatisfy.lean —— 第 218 批：`StepDataP` 的首个居留者（`PortalChildDemo.GC` 上构造）

第 217 批机检 `callGG` 上 `StepDataP` 不可存在；但那只是该见证该位置的性质，接口本身要
成立就需要一个**居留者**。本批在第 153 批的见证图 `GC`（4 顶点 4 边）上补出驱动历史对象
并组装出 `StepDataP` 的实例：

* `HC : History (Fin 4) (Fin 4) 1`：单轮，辐条 `σC`、森林 `∅`、每边动作 `project`；
* `HC_consistent`：`∅` 上 `prefFind` 为假（`not_prefFindC`：辐条关联成立、门户 `0 ≠ 3`、
  空森林无连通），故 `actOf = project`；
* `demoP : StepDataP GC HC 2 {0,1,3} {0,1,3} 0 0`：`C = {3}`（子返回的平行轻边），
  `hCσ`／`heσ`／`hconn` 直接复用第 153 批的计算（`GC_hCσ`／`GC_heσ`／`GC_hconn`），
  `hret` 在 `t = 1` 上空洞、`hsub` 为 `{0,1,3} ⊆ {0,1,3}`；
* `demoP_conn`：接口推出的父方连通（与 `demo_childReturn` 同一命题，经 `StepDataP.conn`）；
* `demoP_supported`：该见证上 `e = 2` 其实**被支持**（`F₁≤5` 内 `1 —e3→ 2`），故 `demoP`
  的 `badFor` 触发条件在此不成立——接口可居留与触发非空是两件事，本批把前者机检下来。

诚实边界：这只说明 `StepDataP`（Type 结构）**可满足**；一般实例上的居留性仍未证（B1／B7），
`badFor` 触发在本见证为假，B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.DriverPortal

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

namespace PortalChildDemo

/-! ## 空森林上无首选 `find` -/

/-- 空森林的阈值边集为空。 -/
theorem belowLe_GC_empty (θ : ℝ) :
    belowLe GC (∅ : Finset (Fin 4)) θ = ∅ := by
  show (∅ : Finset (Fin 4)).filter (fun e => GC.weight e ≤ θ) = ∅
  simp

/-- `e = 2` 在空森林上没有首选 `find`：辐条关联成立、门户 `0 ≠ 3`、空森林无连通。 -/
theorem not_prefFindC : ¬ prefFind GC σC (∅ : Finset (Fin 4)) (2 : Fin 4) := by
  intro h
  rcases h with h | h | h | h
  · rw [GC_src2] at h
    exact h (incC 1)
  · rw [GC_dst2] at h
    exact h (incC 2)
  · exact absurd h (by decide)
  · rw [belowLe_GC_empty] at h
    exact absurd (conn_empty_eq h) (by decide)

/-- 空森林上**每条**边都没有首选 `find`（逐边查验）。 -/
theorem not_prefFindC_all (e : Fin 4) : ¬ prefFind GC σC (∅ : Finset (Fin 4)) e := by
  fin_cases e
  · change ¬ prefFind GC σC (∅ : Finset (Fin 4)) (0 : Fin 4)
    intro h
    rcases h with h | h | h | h
    · rw [GC_src0] at h
      exact h (incC 0)
    · rw [GC_dst0] at h
      exact h (incC 1)
    · exact absurd h (by decide)
    · rw [belowLe_GC_empty] at h
      exact absurd (conn_empty_eq h) (by decide)
  · change ¬ prefFind GC σC (∅ : Finset (Fin 4)) (1 : Fin 4)
    intro h
    rcases h with h | h | h | h
    · rw [GC_src1] at h
      exact h (incC 2)
    · rw [GC_dst1] at h
      exact h (incC 3)
    · exact absurd h (by decide)
    · rw [belowLe_GC_empty] at h
      exact absurd (conn_empty_eq h) (by decide)
  · change ¬ prefFind GC σC (∅ : Finset (Fin 4)) (2 : Fin 4)
    intro h
    rcases h with h | h | h | h
    · rw [GC_src2] at h
      exact h (incC 1)
    · rw [GC_dst2] at h
      exact h (incC 2)
    · exact absurd h (by decide)
    · rw [belowLe_GC_empty] at h
      exact absurd (conn_empty_eq h) (by decide)
  · change ¬ prefFind GC σC (∅ : Finset (Fin 4)) (3 : Fin 4)
    intro h
    rcases h with h | h | h | h
    · rw [GC_src3] at h
      exact h (incC 1)
    · rw [GC_dst3] at h
      exact h (incC 2)
    · exact absurd h (by decide)
    · rw [belowLe_GC_empty] at h
      exact absurd (conn_empty_eq h) (by decide)

/-! ## 单轮历史 -/

/-- 单轮历史：辐条 `σC`、森林 `∅`、动作全 `project`。 -/
def HC : History (Fin 4) (Fin 4) 1 where
  spoke := fun _ _ => σC
  forest := fun _ _ => ∅
  pref := fun _ _ _ => Pref.project

/-- 它是一致的：`∅` 上每边的动作就是 `project`。 -/
theorem HC_consistent : HC.Consistent (G := GC) := by
  intro e b i
  show Pref.project = actOf GC σC (∅ : Finset (Fin 4)) e
  exact (actOf_project (not_prefFindC_all e)).symm

/-! ## `StepDataP` 的居留者 -/

/-- **`StepDataP` 在 `GC`、`e = 2`、`C = {3}` 上的实例**：接口（Type 结构）可满足。 -/
noncomputable def demoP : StepDataP (G := GC) HC (2 : Fin 4)
    ({0, 1, 3} : Finset (Fin 4)) ({0, 1, 3} : Finset (Fin 4))
    (0 : Fin 1) (0 : Fin 1) where
  hcons := HC_consistent
  hproj := rfl
  hfroz := fun _ => rfl
  hret := fun i hi => by
    exfalso
    have := i.isLt
    omega
  hsub := by decide
  C := {3}
  hinc := fun x => incC x
  hCF := by decide
  hCσ := GC_hCσ
  heσ := GC_heσ
  hconn := GC_hconn

/-- 接口推出的父方连通（与 `demo_childReturn` 同一命题）。 -/
theorem demoP_conn : Conn GC
    (belowLe GC ({0, 1, 3} : Finset (Fin 4)) (max (GC.weight 2) (pE GC σC 2)))
    (GC.src 2) (GC.dst 2) :=
  StepDataP.conn demoP

/-- 该见证上 `e = 2` 其实被支持（`F₁≤5` 内 `1 —e3→ 2`），故 `badFor` 触发条件不成立。 -/
theorem demoP_supported : supported GC ({0, 1, 3} : Finset (Fin 4)) (2 : Fin 4) := by
  show Conn GC (belowLe GC ({0, 1, 3} : Finset (Fin 4)) (GC.weight 2))
    (GC.src 2) (GC.dst 2)
  have he3 : (3 : Fin 4) ∈ belowLe GC ({0, 1, 3} : Finset (Fin 4)) (GC.weight 2) :=
    belowLe_mem.mpr ⟨by decide, by rw [GC_w3, GC_w2]; norm_num⟩
  have hstep := Conn.step (G := GC) (3 : Fin 4) he3
  rw [GC_src3, GC_dst3] at hstep
  rw [GC_src2, GC_dst2]
  exact hstep

end PortalChildDemo

end

end DLMST