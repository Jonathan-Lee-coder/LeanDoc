import DLMST.DriverKruskal
import DLMST.Schedule

/-!
# 第三百三十四批：`hproj` ⟺ 门户相异——B8 在该分支上恰是一个几何局部位形

第三百三十三批的装配定理以 `hsep`（两端门户不同）为输入，第三百三十二批证明在门户阈值分支
（`pE ≤ w(e)`、`¬ supported`）里 `hsep` 加上历史事实就能推出 `hproj`。本批证明**反方向也成立，
且无需任何阈值前提**：

* `History.prefFind_of_portal_eq`：门户相同即命中 `prefFind` 的第三项；
* `History.pref_find_of_portal_eq`：一致史里门户相同 ⟹ 该轮动作是 `find`；
* `History.portal_ne_of_project`：动作是 `project` ⟹ 两端门户不同；
* `History.project_iff_portal_ne`：在门户阈值分支里，`project` ⟺ 门户相异——
  即第三百三十二批的归约是**紧的**，B8 在该分支上不丢失任何信息；
* `History.not_badProject_of_portal_eq`：门户相同的轮不可能是 `badProject` 轮。

驱动层：

* `DriverCall.pref_find_of_portal_eq`／`portal_ne_of_hproj`／`project_iff_sep`；
* `DriverCall.badFor_imp_badFind_of_portal_eq`：门户相同的边，坏轮只剩 `badFind` 型；
* `DriverCall.childCertsOfKruskal_of_hproj`：第三百三十三批的装配换成输入 `hproj` 本身，
  `hsep` 由 `portal_ne_of_hproj` 导出——两种形状（`hproj` 与 `hsep`）在本分支**可互换**。

**边界（诚实）**：本批不产出 `hsep`／`hproj`——它们等价地是同一个几何/算法义务（端点辐条的
门户不相撞），仍需由辐条选择规则（`spokeOf`）的分支性给出；一般分支（`pE > w(e)`）里
`hsep` 不是 `hproj` 的充要刻画（第四项阈值连通不再被 `¬ supported` 否定），该分支的 `hproj`
仍按义务记账。`σS`／`conn`／`spokeW`、`hret`／`hsub`、`hBfroz` 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace History

variable {t : ℕ} {H : History V E t} {e : E} {F : Finset E} {b r : Fin t}

/-- 门户相同即命中 `prefFind` 的第三项。 -/
theorem prefFind_of_portal_eq
    (h : portal G (H.spoke b r) (G.src e) = portal G (H.spoke b r) (G.dst e)) :
    prefFind G (H.spoke b r) (H.forest b r) e :=
  Or.inr (Or.inr (Or.inl h))

/-- 一致史里门户相同 ⟹ 该轮动作是 `find`。 -/
theorem pref_find_of_portal_eq (hcons : H.Consistent (G := G))
    (h : portal G (H.spoke b r) (G.src e) = portal G (H.spoke b r) (G.dst e)) :
    H.pref e b r = Pref.find := by
  rw [hcons e b r]
  exact actOf_find (prefFind_of_portal_eq h)

/-- 动作是 `project` ⟹ 两端门户不同（无需阈值前提）。 -/
theorem portal_ne_of_project (hcons : H.Consistent (G := G))
    (h : H.pref e b r = Pref.project) :
    portal G (H.spoke b r) (G.src e) ≠ portal G (H.spoke b r) (G.dst e) := by
  intro hpe
  have hfind := pref_find_of_portal_eq (H := H) (e := e) (b := b) (r := r) hcons hpe
  rw [hfind] at h
  exact absurd h (by decide)

/-- **门户阈值分支里 `project` ⟺ 门户相异**（第三百三十二批的归约是紧的）。 -/
theorem project_iff_portal_ne (hcons : H.Consistent (G := G))
    (hspoke : ∀ x, incident G x (H.spoke b r x))
    (hsubF : H.forest b r ⊆ F)
    (hp : pE G (H.spoke b r) e ≤ G.weight e)
    (hnot : ¬ supported G F e) :
    H.pref e b r = Pref.project ↔
      portal G (H.spoke b r) (G.src e) ≠ portal G (H.spoke b r) (G.dst e) :=
  ⟨portal_ne_of_project hcons,
    fun hsep => pref_project_of_unsupp_le hcons hspoke hsep hsubF hp hnot⟩

/-- 门户相同的轮不可能是 `badProject` 轮（该轮动作必为 `find`）。 -/
theorem not_badProject_of_portal_eq (hcons : H.Consistent (G := G))
    (h : portal G (H.spoke b r) (G.src e) = portal G (H.spoke b r) (G.dst e)) :
    ¬ badProject (H.pref e) b r := by
  intro hb
  have hfind := pref_find_of_portal_eq (H := H) (e := e) (b := b) (r := r) hcons h
  have hp1 : H.pref e b r = Pref.project := hb.1
  rw [hfind] at hp1
  exact absurd hp1 (by decide)

end History

namespace DriverCall

variable [Nonempty E] {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverCall G P E₀ t)

/-- 驱动调用上：门户相同 ⟹ 派发轮动作是 `find`。 -/
theorem pref_find_of_portal_eq (e : E)
    (h : portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) =
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)) :
    R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.find :=
  History.pref_find_of_portal_eq R.history_consistent h

/-- 驱动调用上：`hproj` ⟹ `hsep`（第三百三十三批的 `hsep` 输入是 `hproj` 的推论）。 -/
theorem portal_ne_of_hproj
    (hproj : ∀ e, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project) (e : E) :
    portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) ≠
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e) :=
  History.portal_ne_of_project R.history_consistent (hproj e)

/-- 驱动调用、门户阈值分支：`project` ⟺ 门户相异。 -/
theorem project_iff_sep
    (hp : ∀ e, pE G (R.history.spoke (R.sched e).1 (R.sched e).2) e ≤ G.weight e)
    (hnot : ∀ e, ¬ supported G R.roundData.F e) (e : E) :
    R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project ↔
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) ≠
        portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e) :=
  History.project_iff_portal_ne R.history_consistent
    (R.history_spoke_incident (R.sched e).1 (R.sched e).2)
    (R.history_forest_sub_F (R.sched e).1 (R.sched e).2) (hp e) (hnot e)

/-- 门户相同的边：坏轮只剩 `badFind` 型。 -/
theorem badFor_imp_badFind_of_portal_eq (e : E)
    (h : portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) =
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)) :
    R.history.badFor e ((R.sched e).1, (R.sched e).2) →
      badFind (R.history.pref e) (R.sched e).1 (R.sched e).2 := by
  intro hb
  rcases hb with hpj | hfi
  · exact absurd hpj (History.not_badProject_of_portal_eq R.history_consistent h)
  · exact hfi

/-- **第三百三十三批装配的 `hproj` 形状**：直接以 `hproj` 为输入（不经 `hsep`），与 `hsep` 输入可互换。 -/
noncomputable def childCertsOfKruskal_of_hproj
    (S : E → Finset E) (l : ∀ e : E, List (SubE (S e)))
    (hsorted : ∀ e, Sorted (subgraph G (S e)) (l e))
    (hfull : ∀ e x, x ∈ l e)
    (hσS : ∀ e x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S e)
    (hconn : ∀ e, Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      ((S e).filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hspokeW : ∀ e, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (hproj : ∀ e, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hBfroz : ∀ (b : Fin t) (i j : Fin t), R.B b i = R.B b j)
    (hret : ∀ e i, ((R.sched e).2.val + 1 : ℕ) ≤ i.val →
      (kidKruskal G R S l hsorted hfull hσS hconn hspokeW e).F₁ ⊆
        R.history.forest (R.sched e).1 i)
    (hsub : ∀ e, (kidKruskal G R S l hsorted hfull hσS hconn hspokeW e).F₁ ⊆
      R.roundData.F) :
    ChildCerts G R.history R.roundData.F
      (fun e => (kidKruskal G R S l hsorted hfull hσS hconn hspokeW e).F₁) E₀
      R.sched :=
  ChildCerts.ofKidAnswers (kidKruskal G R S l hsorted hfull hσS hconn hspokeW)
    R.history_consistent
    hproj
    (fun e i => R.history_spoke_frozen hBfroz (R.sched e).1 i (R.sched e).2)
    hret hsub
    (fun e x => R.history_spoke_incident (R.sched e).1 (R.sched e).2 x)

end DriverCall

end DLMST