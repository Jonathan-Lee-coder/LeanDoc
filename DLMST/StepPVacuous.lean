/-
StepPVacuous.lean —— 第 220 批：`StepDataP` 的空真边界（`pE ≤ w(e)` 时不可能触发）

第 129 批在父方口径上机检过「轻辐条 + 孩子支持 + 不支持」互斥。本批给出**门户侧接口**的
同族边界：`StepDataP` 的 `hconn` 加上主引理 `conn_of_childReturn` 已经推出
`Conn G F₁≤max(w,pE)` 上 `e` 两端连通；若投影有效（`pE ≤ w(e)`），阈值塌到 `w(e)`，
再经 `hsub` 抬到父森林 `F`，就得到 `supported G F e`。于是：

* `StepDataP.supported`：`pE ≤ w(e)` ⟹ `supported G F e`；
* `DriverCall.supported_of_stepsP`：驱动层逐边版——一组 `StepDataP` + 逐边投影有效 ⟹
  每条实例边都被支持，`¬supported` 分支不可达（`badFor` 触发在此前提组下为空）；
* 见证一致性：`GC` 上 `pE GC σC 2 = max 1 1 = 1 ≤ 5`（`pE_GC_two`），故 `demoP`
  也能经接口推出 `supported`（`demoP_supported_by_interface`），与第 218 批的直接走道证明吻合。

诚实边界：这只说明门户接口在投影有效时对 `badFor` 义务**不可用**；真实触发只可能发生在
`pE > w(e)`（无效投影，第 129 批同一现象）。一般实例上 `StepDataP` 的存在性与 `pE > w(e)`
分支的非空真均未证（B1／B7）；B2、一般 Lemma 3.7、义务 4 不变。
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

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

namespace StepDataP

/-- **空真边界**：投影有效（`pE ≤ w(e)`）时，`StepDataP` 自身推出父边被支持。 -/
theorem supported (D : StepDataP (G := G) H e F F₁ b r)
    (hlight : pE G (H.spoke b r) e ≤ G.weight e) :
    supported G F e := by
  have h := D.conn
  have hmax : max (G.weight e) (pE G (H.spoke b r) e) = G.weight e :=
    max_eq_left hlight
  rw [hmax] at h
  exact Conn.mono (belowLe_subset D.hsub (G.weight e)) h

end StepDataP

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} [Nonempty E]

/-- **驱动层空真边界**：一组 `StepDataP` 加逐边投影有效，推出每条实例边被支持。 -/
theorem supported_of_stepsP (R : DriverCall G P E₀ t) (F₁ : E → Finset E)
    (D : ∀ (e : E), e ∈ E₀ →
      StepDataP (G := G) R.history e R.roundData.F (F₁ e) (R.sched e).1 (R.sched e).2)
    (hlight : ∀ e ∈ E₀,
      pE G (R.history.spoke (R.sched e).1 (R.sched e).2) e ≤ G.weight e) :
    ∀ e ∈ E₀, supported G R.roundData.F e :=
  fun e he => (D e he).supported (hlight e he)

end DriverCall

namespace PortalChildDemo

/-- `GC` 上投影有效：`pE GC σC 2 = max 1 1 = 1 ≤ 5 = w(2)`。 -/
theorem pE_GC_two : pE GC σC (2 : Fin 4) = 1 := by
  unfold pE pmax
  rw [GC_src2, GC_dst2, σC_1, σC_2, GC_w0, GC_w1]
  norm_num

/-- `demoP` 经接口推出 `supported`——与第 218 批的直接走道证明吻合。 -/
theorem demoP_supported_by_interface :
    supported GC ({0, 1, 3} : Finset (Fin 4)) (2 : Fin 4) :=
  StepDataP.supported demoP (by
    show pE GC σC (2 : Fin 4) ≤ GC.weight 2
    rw [pE_GC_two, GC_w2]
    norm_num)

end PortalChildDemo

end

end DLMST