import DLMST.KidLifts
import DLMST.ProjectNormal

/-!
# 第三百四十二批：门户重合分支——几何义务为空、投影必不发生

第 337／339／340 批的装配仍以 `hlift`（或 `hconn`）与 `hspokeW` 为输入，把它们记作「子实例构造
的几何义务」。本批给出**门户重合**（`portal (src e) = portal (dst e)`，即门已被闭合）分支的
完整结论：

* `exists_liftsLe_of_portal_eq`：门户重合时提升链取**空链**——`hlift` 不需要任何子实例几何；
* `KidAnswer.ofPortalEq`：于是合同由 `hBS`（批次 ⊆ 子实例）＋ `hspokeW` ＋ 门户重合装配，
  `hconn`／`hlift` 全免；
* 驱动层 `kidKruskalOfPortalEq`：逐边合同的新装配形状（`hBS`＋门户重合＋`hspokeW`）；
* 第 336 批三句式范式的直接推论：`not_project_of_portal_eq`（门户重合 ⟹ 不记 `project`）
  ——即门户重合的边**不可能**落进 `hproj` 所指的「project 情形」（更早的 SepReduce 批已有
  `pref_find_of_portal_eq`／`badFor_imp_badFind_of_portal_eq` 的驱动层形态，本批只补这一条锋利形式）。

**边界（诚实）**：本批处理的是门户**重合**分支；论文的门户分支是门户**相异**（门边被收缩进
门户），那里的 `hlift` 连通性是真几何，本批不产出。另记范围说明：`conn_of_door_mem`／
`kidKruskalOf_doorMem` 表明若子实例含门边本身则 `hconn` 由单边连通直接成立——这不是论文的
构造（论文把门边收缩出子实例），仅作「几何何时为空」的边界刻画，**不作替代方案**。
`hspokeW`（子实例各边端点辐条不重）、`hproj`、`hBfroz`、`hret`／`hsub`、B6、排序代价、
均摊、义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- 门户重合时提升链取空链——子实例几何为空。 -/
theorem exists_liftsLe_of_portal_eq {t : ℕ} {H : History V E t} {e : E} {p : Fin t × Fin t}
    {S : Finset E}
    (hpe : portal G (H.spoke p.1 p.2) (G.src e) = portal G (H.spoke p.1 p.2) (G.dst e)) :
    ∃ es : List E, LiftsLe G (H.spoke p.1 p.2) S (G.weight e)
      (portal G (H.spoke p.1 p.2) (G.src e)) es
      (portal G (H.spoke p.1 p.2) (G.dst e)) := by
  rw [hpe]
  exact ⟨[], LiftsLe.nil⟩

/-- 合同装配：门户重合时 `hconn`／`hlift` 全免，只剩 `σS`（由 `hBS` 出）与 `spokeW`。 -/
noncomputable def KidAnswer.ofPortalEq {t : ℕ} {H : History V E t} {e : E} {p : Fin t × Fin t}
    (S : Finset E) (F₁ : Finset E) (msf : IsMSFOf G S F₁)
    (σS : ∀ x, H.spoke p.1 p.2 x ∈ S)
    (hpe : portal G (H.spoke p.1 p.2) (G.src e) = portal G (H.spoke p.1 p.2) (G.dst e))
    (spokeW : ∀ f ∈ S, G.weight (H.spoke p.1 p.2 (G.src f)) ≤ G.weight e ∧
      G.weight (H.spoke p.1 p.2 (G.dst f)) ≤ G.weight e) :
    KidAnswer G H e p :=
  KidAnswer.ofLifts S F₁ msf σS (exists_liftsLe_of_portal_eq hpe) spokeW

namespace DriverCall

variable [Nonempty E] {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverCall G P E₀ t)

/-- 逐边合同：门户重合分支的装配（`hBS`＋门户重合＋`hspokeW`，无几何连通输入）。 -/
noncomputable def kidKruskalOfPortalEq (S : E → Finset E)
    (hBS : ∀ e, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (hpe : ∀ e, portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) =
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))
    (hspokeW : ∀ e, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e) :
    ∀ e : E, KidAnswer G R.history e (R.sched e) :=
  fun e => KidAnswer.ofPortalEq (S e) (kidForest G S e) (kidForest_isMSFOf S e)
    (fun x => hBS e (R.history_spoke_mem_B (R.sched e).1 (R.sched e).2 x)) (hpe e) (hspokeW e)

/-- 门户重合 ⟹ 该边不记 `project`（三句式范式的第一合取被否定）。 -/
theorem not_project_of_portal_eq (e : E)
    (hpe : portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) =
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)) :
    R.history.pref e (R.sched e).1 (R.sched e).2 ≠ Pref.project := by
  intro hp
  exact ((R.pref_project_iff_conn e).mp hp).1 hpe

/-- 范围说明：**若**子实例含门边本身，则 `hconn` 由单边连通成立（门边自身的阈值连通）。
这不是论文的构造（论文把门收缩进门户、门边不在子实例中），故仅作「几何何时为空」的
边界刻画，不作替代方案。 -/
theorem conn_of_door_mem (S : E → Finset E) (heS : ∀ e, e ∈ S e) (e : E) :
    Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      ((S e).filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)) :=
  Conn.step e (Finset.mem_filter.mpr ⟨heS e, le_rfl⟩)

/-- 范围说明（续）：门边含于子实例时的逐边合同装配（`hconn` 由 `conn_of_door_mem`）。同上，
只作边界刻画。 -/
noncomputable def kidKruskalOf_doorMem (S : E → Finset E) (heS : ∀ e, e ∈ S e)
    (hBS : ∀ e, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (hspokeW : ∀ e, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e) :
    ∀ e : E, KidAnswer G R.history e (R.sched e) :=
  kidKruskalOf R S hBS (fun e => conn_of_door_mem R S heS e) hspokeW

end DriverCall

end DLMST