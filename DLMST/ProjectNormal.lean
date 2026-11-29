import DLMST.SepReduce

/-!
# 第三百三十六批：`hproj` 的三句式范式——B8 = 「派发轮开始时返回尚未到达」

第三百三十二批在门户阈值分支把 `hproj` 归约为 `hsep`；第三百三十四批证明 `hsep` 是必要且
（在该分支）充分的。本批给出**全分支统一**的范式，不再依赖任何阈值假设：

* **`History.pref_project_iff_conn`**：一致史里，`project` ⟺
  「两端门户不同」**且**「本轮开始时的森林在阈值 `pE` 上还未连通 `e` 的两端」。
  第一项是辐条几何（已由第 334 批证明与 `hproj` 等价），第二项正是论文 project 情形的
  语义：**子调用返回的 `pE` 连接在本轮开始时尚未到达**；
* `History.pref_find_of_conn`：若本轮开始时已 `pE`-连通，动作必为 `find`；
* `History.not_badProject_of_conn`：于是这样的轮不可能是 `badProject` 轮；
* 驱动层版本（`hspoke` 由驱动结构导出）：`DriverCall.pref_project_iff_conn`、
  `pref_find_of_conn`、`not_badProject_of_conn`、`badFor_imp_badFind_of_conn`。

与既有结果的关系：
* 第三百三十二批的 `pref_project_of_unsupp_le` 是该范式的一个**可判定充分条件**——
  `pE ≤ w(e)` 时「`w(e)` 上不连通」沿 `belowLe` 单调性给出「`pE` 上不连通」；
* 第三百三十四批的 `project_iff_portal_ne` 是「第二项已知」时的投影；
* 一般分支（`pE > w(e)`）里第二项不再由 `¬ supported` 推出——本批把它写成 B8 的**单一
  算法义务**：派发轮确实在返回之前。

**边界（诚实）**：`pref_project_iff_conn` 是等价改写，**不**产出义务本身；「返回尚未到达」
仍需由增广史（`hproj` 的 B8 口径）或调度不变式给出，本批未解决。`σS`／`conn`／`spokeW`、
`hret`／`hsub`、`hBfroz` 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace History

variable {t : ℕ} {H : History V E t} {e : E} {b r : Fin t}

/-- **`hproj` 的三句式范式**：`project` ⟺ 门户相异 ∧ `pE` 阈值上本轮开始时不连通。 -/
theorem pref_project_iff_conn (hcons : H.Consistent (G := G))
    (hspoke : ∀ x, incident G x (H.spoke b r x)) :
    H.pref e b r = Pref.project ↔
      portal G (H.spoke b r) (G.src e) ≠ portal G (H.spoke b r) (G.dst e) ∧
      ¬ Conn G (belowLe G (H.forest b r) (pE G (H.spoke b r) e)) (G.src e) (G.dst e) := by
  rw [pref_project_iff hcons]
  simp [prefFind, hspoke]

/-- 本轮开始时已 `pE`-连通 ⟹ 动作是 `find`。 -/
theorem pref_find_of_conn (hcons : H.Consistent (G := G))
    (h : Conn G (belowLe G (H.forest b r) (pE G (H.spoke b r) e)) (G.src e) (G.dst e)) :
    H.pref e b r = Pref.find := by
  rw [hcons e b r]
  exact actOf_find (Or.inr (Or.inr (Or.inr h)))

/-- 本轮开始时已 `pE`-连通 ⟹ 不可能是 `badProject` 轮。 -/
theorem not_badProject_of_conn (hcons : H.Consistent (G := G))
    (h : Conn G (belowLe G (H.forest b r) (pE G (H.spoke b r) e)) (G.src e) (G.dst e)) :
    ¬ badProject (H.pref e) b r := by
  intro hb
  have hfind := pref_find_of_conn (H := H) (e := e) (b := b) (r := r) hcons h
  have hp1 : H.pref e b r = Pref.project := hb.1
  rw [hfind] at hp1
  exact absurd hp1 (by decide)

end History

namespace DriverCall

variable [Nonempty E] {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverCall G P E₀ t)

/-- 驱动层三句式范式。 -/
theorem pref_project_iff_conn (e : E) :
    R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project ↔
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) ≠
        portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e) ∧
      ¬ Conn G
        (belowLe G (R.history.forest (R.sched e).1 (R.sched e).2)
          (pE G (R.history.spoke (R.sched e).1 (R.sched e).2) e))
        (G.src e) (G.dst e) :=
  History.pref_project_iff_conn R.history_consistent
    (R.history_spoke_incident (R.sched e).1 (R.sched e).2)

/-- 驱动层：派发轮开始时已 `pE`-连通 ⟹ 动作 `find`。 -/
theorem pref_find_of_conn (e : E)
    (h : Conn G
      (belowLe G (R.history.forest (R.sched e).1 (R.sched e).2)
        (pE G (R.history.spoke (R.sched e).1 (R.sched e).2) e))
      (G.src e) (G.dst e)) :
    R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.find :=
  History.pref_find_of_conn R.history_consistent h

/-- 驱动层：派发轮开始时已 `pE`-连通 ⟹ 不是 `badProject` 轮。 -/
theorem not_badProject_of_conn (e : E)
    (h : Conn G
      (belowLe G (R.history.forest (R.sched e).1 (R.sched e).2)
        (pE G (R.history.spoke (R.sched e).1 (R.sched e).2) e))
      (G.src e) (G.dst e)) :
    ¬ badProject (R.history.pref e) (R.sched e).1 (R.sched e).2 :=
  History.not_badProject_of_conn R.history_consistent h

/-- 驱动层：已 `pE`-连通的边，坏轮只剩 `badFind` 型。 -/
theorem badFor_imp_badFind_of_conn (e : E)
    (h : Conn G
      (belowLe G (R.history.forest (R.sched e).1 (R.sched e).2)
        (pE G (R.history.spoke (R.sched e).1 (R.sched e).2) e))
      (G.src e) (G.dst e)) :
    R.history.badFor e ((R.sched e).1, (R.sched e).2) →
      badFind (R.history.pref e) (R.sched e).1 (R.sched e).2 := by
  intro hb
  rcases hb with hpj | hfi
  · exact absurd hpj (R.not_badProject_of_conn e h)
  · exact hfi

end DriverCall

end DLMST