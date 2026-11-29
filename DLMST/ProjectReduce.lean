import DLMST.ForestMono
import DLMST.ProcDriver
import DLMST.OneStep

/-!
# 第三百三十二批：`hproj`（B8）在门户阈值分支上的归约

`hproj`（「派发轮上该边的偏好是 `project`」）一直被记为 B8 的算法义务。本批把它归约为
**可检查的历史事实**，并说明它在哪一支上不再是义务：

* `History.pref_project_iff`：一致史里「记 `project`」⟺「`prefFind` 不成立」（`actOf` 的定义）；
* `History.prefFind_def'`：`prefFind` 的四项展开（缺辐条／同辐条／门户相同／低于 `pE` 已连通）；
* **`History.pref_project_of_unsupp_le`**：若
  (i) 两张辐条在各个顶点都关联、且 `e` 的两端门户**不同**（`hsep`），
  (ii) 该轮森林 ⊆ 最终森林 `F`，
  (iii) `pE ≤ w(e)`（门户阈值分支），
  (iv) `e` 不被最终森林支持（`¬ supported G F e`），
  则派发轮的偏好**必为** `project`——四项逐一被否：前两项由辐条关联、第三项由 `hsep`、
  第四项由「第 (iv) 项在阈值 `w(e)` 上的不连通」沿 `belowLe` 的单调性上推。
* `DriverCall.pref_project_of_unsupp_le`：驱动层实例化——历史一致性、辐条关联、森林包含
  都由 `DriverCall` 的结构导出（`history_consistent`／`history_spoke_incident`／
  `history_forest_sub_F`），只余 `hsep`、`hp`、`¬ supported`。

因此在**门户阈值分支**（`pE ≤ w(e)`）里，B8 不是额外算法义务；一般分支（`pE > w(e)`）里
`pE_gt_of_unsupp`（第 132 批）已表明任何 `StepData` 都落在此分支，`hproj` 在那里仍按义务记账。

**诚实边界**：`hsep`（两端门户不同）是派发侧的拓扑事实，本批不产出；一般分支的 `hproj`
不变；无 RAM 模型。义务 4 按用户指示排除；B3 维持废除/驳斥。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace History

variable {t : ℕ} {H : History V E t} {e : E} {F : Finset E} {b r : Fin t}

/-- **一致史里「记 `project`」⟺「`prefFind` 不成立」**。 -/
theorem pref_project_iff (hcons : H.Consistent (G := G)) :
    H.pref e b r = Pref.project ↔ ¬ prefFind G (H.spoke b r) (H.forest b r) e := by
  rw [hcons e b r]
  constructor
  · intro h hp
    rw [actOf_find hp] at h
    exact absurd h (by decide)
  · intro h
    exact actOf_project h

/-- **`prefFind` 的四项展开**（定义即此，便于逐项否证）。 -/
theorem prefFind_def' :
    prefFind G (H.spoke b r) (H.forest b r) e ↔
      ¬ incident G (G.src e) (H.spoke b r (G.src e)) ∨
      ¬ incident G (G.dst e) (H.spoke b r (G.dst e)) ∨
      portal G (H.spoke b r) (G.src e) = portal G (H.spoke b r) (G.dst e) ∨
      Conn G (belowLe G (H.forest b r) (pE G (H.spoke b r) e)) (G.src e) (G.dst e) :=
  Iff.rfl

/-- **门户阈值分支下 `hproj` 的归约**：辐条关联 + 门户不同 + 该轮森林 ⊆ `F` +
`pE ≤ w(e)` + 不被 `F` 支持 ⟹ 派发轮偏好为 `project`。 -/
theorem pref_project_of_unsupp_le (hcons : H.Consistent (G := G))
    (hspoke : ∀ x, incident G x (H.spoke b r x))
    (hsep : portal G (H.spoke b r) (G.src e) ≠ portal G (H.spoke b r) (G.dst e))
    (hsubF : H.forest b r ⊆ F)
    (hp : pE G (H.spoke b r) e ≤ G.weight e)
    (hnot : ¬ supported G F e) :
    H.pref e b r = Pref.project := by
  refine (pref_project_iff hcons).mpr ?_
  intro hf
  rcases hf with h1 | h2 | h3 | h4
  · exact h1 (hspoke _)
  · exact h2 (hspoke _)
  · exact hsep h3
  · refine hnot (h4.mono ?_)
    intro f hmem
    obtain ⟨hforest, hw⟩ := Finset.mem_filter.mp hmem
    exact Finset.mem_filter.mpr ⟨hsubF hforest, le_trans hw hp⟩

end History

namespace DriverCall

variable [Nonempty E] {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverCall G P E₀ t) {e : E}

/-- **驱动层 `hproj` 归约**：历史事实全部来自 `DriverCall` 的结构，只余 `hsep`、`hp`、
`¬ supported`。 -/
theorem pref_project_of_unsupp_le
    (hsep : portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) ≠
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))
    (hp : pE G (R.history.spoke (R.sched e).1 (R.sched e).2) e ≤ G.weight e)
    (hnot : ¬ supported G R.roundData.F e) :
    R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project :=
  History.pref_project_of_unsupp_le R.history_consistent
    (R.history_spoke_incident (R.sched e).1 (R.sched e).2) hsep
    (R.history_forest_sub_F (R.sched e).1 (R.sched e).2) hp hnot

end DriverCall

end DLMST