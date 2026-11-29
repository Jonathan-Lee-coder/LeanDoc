/-
StepPSharp.lean —— 第 221 批：门户接口的尖锐临界（`StepDataP` 迫使 `pE < w(e)`）

第 220 批机检：投影有效（`pE ≤ w(e)`）时 `StepDataP` 自身推出 `supported`。本批把临界推到底：
`StepDataP` 带着「槽位动作为 `project`」与「子森林落在槽位森林内」两条，则**恒有** `pE < w(e)`——
`pE = w(e)` 都不可能。

推理链：若 `w(e) ≤ pE`，`D.conn` 的阈值 `max (w e) (pE)` 塌到 `pE`；子森林 `F₁` 落在槽位森林
`H.forest b r` 内，故 `Conn G (belowLe G (H.forest b r) (pE)) (src e) (dst e)`——正是 `prefFind`
的第四条析取，与 `D.hpref`（一致性 + `project` 反推「无首选 find」）矛盾。

* `StepDataP.pE_lt_weight`：一般定理（假设子森林在槽位森林内）；
* `DriverCall.pE_lt_of_stepsP`：驱动层逐边版；
* `demoP_pE_lt`：第 218 批 `demoP` 的参数满足该必要条件（`pE GC σC 2 = 1 < 5 = w(2)`）。

诚实边界：「子森林在槽位森林内」在真实进程里是**子返回合入槽位森林之后**成立；模型未强制
`F₁ ⊆ H.forest b r`（`hret` 只覆盖后续轮），故本批把它作为显式假设。一般实例上 `StepDataP`
的存在性仍未证（B1／B7）；非空的 `pE > w(e)` 分支见证留待下批。B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPVacuous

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

/-- **尖锐临界**：`StepDataP`（`project` 槽位 + 子森林在槽位森林内）⟹ `pE < w(e)`。 -/
theorem pE_lt_weight (D : StepDataP (G := G) H e F F₁ b r)
    (hFs : F₁ ⊆ H.forest b r) :
    pE G (H.spoke b r) e < G.weight e := by
  by_contra h
  have hle : G.weight e ≤ pE G (H.spoke b r) e := not_lt.mp h
  have hmax : max (G.weight e) (pE G (H.spoke b r) e) = pE G (H.spoke b r) e :=
    max_eq_right hle
  have hconn : Conn G (belowLe G (H.forest b r) (pE G (H.spoke b r) e))
      (G.src e) (G.dst e) := by
    have h := D.conn
    rw [hmax] at h
    exact Conn.mono (belowLe_subset hFs _) h
  exact D.hpref (Or.inr (Or.inr (Or.inr hconn)))

end StepDataP

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} [Nonempty E]

/-- **驱动层尖锐临界**：逐边 `StepDataP` + 子森林落在槽位森林内 ⟹ 逐边 `pE < w(e)`。 -/
theorem pE_lt_of_stepsP (R : DriverCall G P E₀ t) (F₁ : E → Finset E)
    (D : ∀ (e : E), e ∈ E₀ →
      StepDataP (G := G) R.history e R.roundData.F (F₁ e) (R.sched e).1 (R.sched e).2)
    (hFs : ∀ e ∈ E₀, F₁ e ⊆ R.history.forest (R.sched e).1 (R.sched e).2) :
    ∀ e ∈ E₀, pE G (R.history.spoke (R.sched e).1 (R.sched e).2) e < G.weight e :=
  fun e he => (D e he).pE_lt_weight (hFs e he)

end DriverCall

namespace PortalChildDemo

/-- `demoP` 的参数满足尖锐临界的必要条件：`1 < 5`。 -/
theorem demoP_pE_lt : pE GC σC (2 : Fin 4) < GC.weight 2 := by
  rw [pE_GC_two, GC_w2]
  norm_num

end PortalChildDemo

end

end DLMST