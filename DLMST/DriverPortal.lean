/-
DriverPortal.lean —— 第 217 批：门户侧接口在真实驱动上的求值与不真

第 153 批的 `StepDataP` 把 `StepData` 的父方 `hmsf`／`hlift`／`hσS` 换成「子返回边集 `C`
在门户图上连通 `e` 的两门户」；其主引理 `conn_of_childReturn` 与 `claim_3_6` 同形。本批在
第 134 批真实驱动 `callGG`（`e = 2`，`w = 50`，`pE = 200`）上给出两件事：

* **主引理成真**（`connReturnGG`）：取 `C = {0}`（孩子最轻门户边，权 `1`）、
  `F₁ = S = {0,1,3,4,5,6}`，`conn_of_childReturn` 求值给出
  `Conn GG (belowLe GG S (max 50 200)) (src 2) (dst 2)`，即 `0–1` 在 `S≤200` 上的连通——
  用的正是「子返回是连接」这一论文口径（`C` 与 `F₁` 全由计算供给）。
* **`StepDataP` 在 `e = 2` 处不可存在**（`no_StepDataP_GG`）：结构里的 `heσ` 要求
  `e` 两端的辐条（`σ 0 = 5`、`σ 1 = 6`）落在 `F₁`，而 `hsub`／`hret` 把 `F₁` 限制在
  `roundData.F = {0,1,3}` 内（阈值 `w(2) = 50` 上孩子森林就是 `{0,1,3}`），`5 ∉ {0,1,3}`
  矛盾。对照项 `stepGGT_parent_exists`：同一位置**父方口径**的 `StepData` 确有实例（第 214 批）——
  两种接口在同一驱动上真值分离，与第 138 批「父/门户 MSF 互不可推」同向。

诚实边界：`connReturnGG` 是主引理在一个见证上的求值；`no_StepDataP_GG` 是该见证上
（`e = 2`、批次 `(0,2)`）的**否定**结果，不是「`StepDataP` 一般不可满足」的定理——它在
`PortalChildDemo.GC` 的直观意义下本可满足，只是那里没有驱动历史对象；B1／B7、B2、
一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.DriverConn
import DLMST.PortalChild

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

/-! ## 辐条口径的 `pE` 与阈值 -/

/-- 驱动辐条口径下 `pE GG σ' 2 = 200`。 -/
theorem pE_spoke_two : pE GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
    (callGG.sched (2 : Fin 7)).2) (2 : Fin 7) = 200 := by
  rw [callGG_sched_two, callGG_spoke_eq]
  exact pE_two

/-- 阈值 `max (w 2) (pE 2) = 200`。 -/
theorem maxW_GG : max (GG.weight (2 : Fin 7))
    (pE GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2) (2 : Fin 7)) = 200 := by
  rw [pE_spoke_two, w_two]
  norm_num

/-- 每条辐条都真的接在自己的顶点上（驱动接口）。 -/
theorem hinc_GG : ∀ x, incident GG x
    (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2 x) :=
  fun x => callGG.history_spoke_incident (callGG.sched (2 : Fin 7)).1
    (callGG.sched (2 : Fin 7)).2 x

/-- 门户图边 `0` 的起点门户（驱动口径）：`3`。 -/
theorem portalGG_zero_src : portal GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
    (callGG.sched (2 : Fin 7)).2) (GG.src (0 : Fin 7)) = (3 : Fin 4) := by
  rw [callGG_sched_two, callGG_spoke_eq, src_zero, portal_2]

/-- 门户图边 `0` 的终点门户（驱动口径）：`2`。 -/
theorem portalGG_zero_dst : portal GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
    (callGG.sched (2 : Fin 7)).2) (GG.dst (0 : Fin 7)) = (2 : Fin 4) := by
  rw [callGG_sched_two, callGG_spoke_eq, dst_zero, portal_3]

/-! ## 主引理在驱动上求值 -/

/-- 门户侧主引理在 `callGG`、`e = 2`、`C = {0}`、`F₁ = S` 上求值：父图在 `S≤200` 上连
`e` 的两端 `0`、`1`。 -/
theorem connReturnGG : Conn GG
    (belowLe GG ({0, 1, 3, 4, 5, 6} : Finset (Fin 7))
      (max (GG.weight (2 : Fin 7))
        (pE GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
          (callGG.sched (2 : Fin 7)).2) (2 : Fin 7))))
    (GG.src (2 : Fin 7)) (GG.dst (2 : Fin 7)) := by
  refine conn_of_childReturn (C := {0}) (F₁ := ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)))
    (e := (2 : Fin 7)) (σ := callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2) (by decide) hinc_GG ?_ ?_ ?_
  · intro f hf
    have hf0 : f = (0 : Fin 7) := Finset.mem_singleton.mp hf
    subst hf0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [callGG_sched_two, callGG_spoke_eq, src_zero, σGG_2]
      decide
    · rw [maxW_GG, callGG_sched_two, callGG_spoke_eq, src_zero, σGG_2, w_four]
      norm_num
    · rw [callGG_sched_two, callGG_spoke_eq, dst_zero, σGG_3]
      decide
    · rw [maxW_GG, callGG_sched_two, callGG_spoke_eq, dst_zero, σGG_3, w_four]
      norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [callGG_sched_two, callGG_spoke_eq, src_two, σGG_0]
      decide
    · rw [maxW_GG, callGG_sched_two, callGG_spoke_eq, src_two, σGG_0, w_five]
    · rw [callGG_sched_two, callGG_spoke_eq, dst_two, σGG_1]
      decide
    · rw [maxW_GG, callGG_sched_two, callGG_spoke_eq, dst_two, σGG_1, w_six]
  · rw [portalGG_src2, portalGG_dst2]
    have hmem : (0 : Fin 7) ∈ belowLe GG ({0} : Finset (Fin 7)) (GG.weight (2 : Fin 7)) :=
      belowLe_mem.mpr ⟨by decide, by rw [w_zero, w_two]; norm_num⟩
    have h := Conn.step (G := portalGraph GG (callGG.history.spoke
      (callGG.sched (2 : Fin 7)).1 (callGG.sched (2 : Fin 7)).2)) (0 : Fin 7) hmem
    rw [src_portalGraph, dst_portalGraph, portalGG_zero_src, portalGG_zero_dst] at h
    exact h.symm

/-- 求值结论按 `pE` 数值化简：`S≤200` 上 `0–1` 连通。 -/
theorem connReturnGG_200 : Conn GG
    (belowLe GG ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)) 200) (0 : Fin 4) (1 : Fin 4) := by
  have h := connReturnGG
  rw [maxW_GG, src_two, dst_two] at h
  exact h

/-! ## `StepDataP` 在该位置不可存在 -/

/-- **`StepDataP` 在 `callGG` 的 `e = 2`、批次 `(0,2)` 处不成立**：`heσ` 把辐条 `5` 放进
`F₁`，而 `hsub`／`hret` 把 `F₁` 限制在 `{0,1,3}` 内。 -/
theorem no_StepDataP_GG (F₁ : Finset (Fin 7)) :
    (StepDataP (G := GG) callGG.history (2 : Fin 7) callGG.roundData.F F₁
      (0 : Fin 4) (2 : Fin 4)) → False := by
  intro D
  have h5 : (5 : Fin 7) ∈ F₁ := by
    have h := D.heσ
    rw [callGG_spoke_eq, src_two, σGG_0] at h
    exact h.1
  have hsub : F₁ ⊆ ({0, 1, 3} : Finset (Fin 7)) := by
    intro x hx
    have hxF := D.hsub hx
    rw [DriverCall.roundData_F, callGG_sc, show (4 : ℕ) ^ 2 = 16 from rfl,
      preF_sixteen] at hxF
    exact hxF
  exact absurd (hsub h5) (by decide)

/-- 对照项：同一位置**父方口径**的 `StepData` 确有实例（第 214 批 `stepGGT`）。 -/
theorem stepGGT_parent_exists :
    Nonempty (StepData (G := GG) callGG.history (2 : Fin 7) callGG.roundData.F
      ({0, 1, 3} : Finset (Fin 7)) (0 : Fin 4) (2 : Fin 4)) :=
  ⟨stepGGT⟩

end DriverGeneral

end

end DLMST