/-
DriverConn.lean —— 第 216 批：返回证书的语义落地——两条链都给出父图阈值连通

第 215 批给出了 `callGG` 上返回链的形状（选择链非空且边全为 `0`，另附明式链 `[0]`）。
本批把第 135 批的 `LiftsLe.conn`（提升链 ⇒ 阈值集合上的走道）作用到这两条链上：

* `S_filter_GG`：孩子实例阈值 `w(2) = 50` 上的边集是 `{0, 4}`（`w = 1, 10`）；
* `liftsLeGG_conn`：明式链 `[0]` 给出父图 `GG` 在 `{0,4}` 上端口 `2–3` 的连通；
* `stepGGT_lift_conn`：第 214 批经经典选择取出的 `stepGGT.hlift` 给出**同一**连通命题——
  即证书的语义与明式链一致。

辐条关联由驱动接口 `history_spoke_incident` 供给（每个顶点与自己的辐条关联）。
边界不变：这是单见证上的语义核对（Claim 3.6 的走道在这条返回链上成真），不是「返回连接
必存在」的一般定理（B1 其余）；B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.DriverReturn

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

/-! ## 阈值边集 -/

/-- 孩子实例阈值 `w(2) = 50` 上的边集是 `{0, 4}`。 -/
theorem S_filter_GG :
    (({0, 1, 3, 4, 5, 6} : Finset (Fin 7)).filter
      fun f => GG.weight f ≤ GG.weight (2 : Fin 7)) = ({0, 4} : Finset (Fin 7)) := by
  apply Finset.Subset.antisymm
  · intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨hfS, hw⟩ := hf
    fin_cases f
    · decide
    · exfalso
      change GG.weight (1 : Fin 7) ≤ GG.weight (2 : Fin 7) at hw
      rw [w_one, w_two] at hw
      norm_num at hw
    · exact absurd hfS (by decide)
    · exfalso
      change GG.weight (3 : Fin 7) ≤ GG.weight (2 : Fin 7) at hw
      rw [w_three, w_two] at hw
      norm_num at hw
    · decide
    · exfalso
      change GG.weight (5 : Fin 7) ≤ GG.weight (2 : Fin 7) at hw
      rw [w_five, w_two] at hw
      norm_num at hw
    · exfalso
      change GG.weight (6 : Fin 7) ≤ GG.weight (2 : Fin 7) at hw
      rw [w_six, w_two] at hw
      norm_num at hw
  · intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · rw [Finset.mem_filter]
      exact ⟨by decide, by rw [w_zero, w_two]; norm_num⟩
    · rw [Finset.mem_filter]
      exact ⟨by decide, by rw [w_four, w_two]; norm_num⟩

/-! ## 两条链的走道 -/

/-- 明式返回链 `[0]` 给出父图 `GG` 在阈值边集上端口 `2–3` 的连通。 -/
theorem liftsLeGG_conn : Conn GG
    (({0, 1, 3, 4, 5, 6} : Finset (Fin 7)).filter
      fun f => GG.weight f ≤ GG.weight (2 : Fin 7))
    (portal GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2) (GG.src (2 : Fin 7)))
    (portal GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2) (GG.dst (2 : Fin 7))) :=
  LiftsLe.conn liftsLeGG_explicit
    (fun x => callGG.history_spoke_incident (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2 x)

/-- 第 214 批选择出的 `stepGGT.hlift` 给出**同一**连通命题。 -/
theorem stepGGT_lift_conn : Conn GG
    (({0, 1, 3, 4, 5, 6} : Finset (Fin 7)).filter
      fun f => GG.weight f ≤ GG.weight (2 : Fin 7))
    (portal GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2) (GG.src (2 : Fin 7)))
    (portal GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2) (GG.dst (2 : Fin 7))) :=
  LiftsLe.conn stepGGT.hlift
    (fun x => callGG.history_spoke_incident (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2 x)

/-- 两条链的走道落在阈值边集 `{0,4}` 上：端口 `2–3` 经边 `0`。 -/
theorem liftsLeGG_conn' : Conn GG ({0, 4} : Finset (Fin 7)) (2 : Fin 4) (3 : Fin 4) := by
  have h := liftsLeGG_conn
  rw [S_filter_GG, portalGG_src2, portalGG_dst2] at h
  exact h

end DriverGeneral

end

end DLMST