import DLMST.ProjectNormal
import DLMST.SpokeInst

/-!
# 第三百三十七批：接口再削——有序全表由存在性选取、`σS` 由「批次 ⊆ 子实例」导出

第三百三十三批的装配以 `σS`（辐条在子实例里）、每边有序全表 `hsorted`／`hfull`、
以及 `hsep` 为输入。本批把它们全部从数据里导出：

* `listingOf`：子实例 `S` 的完整有序边表，由 `Greedy.exists_listing` **选取**（不是输入）；
  `listingOf_sorted`／`listingOf_mem` 是其两条性质；
* `kidForest`：子方返回森林（`S` 上跑第 328 批可执行 `kruskal` 并映回 `G`），
  `kidForest_eq_K`：它等于 `K G (l.map val) ∅`；
* `DriverCall.kidKruskalOf`：逐边 `KidAnswer` 只依赖 `hBS`（本轮的批次 ⊆ 子实例）、
  门户阈值连通 `hconn` 与辐条权界 `hspokeW`——`σS` 由 `history_spoke_mem_B` 与 `hBS`
  导出，排序与全表由选取导出；
* **`DriverCall.childCertsOfKruskalOf`**：`ChildCerts` 装配的最终形状，剩余输入只有
  `hBS`／`hconn`／`hspokeW`／`hproj`／`hBfroz`／`hret`／`hsub`；
* `kidKruskalOf_F₁`：返回森林就是 `kidForest`。

与第 334／336 批结合：`hproj` 可换成「门户相异 ∧ `pE` 上不连通」的三句式，故本批的
`childCertsOfKruskalOf` 与那两个形状互换。

**边界（诚实）**：`hconn`（子实例在 `w(e)` 阈值上连通两端门户）与 `hspokeW`（子实例的
辐条不重于 `w(e)`）仍是 §3.6 的几何义务——它们需要由子实例的**构造**（哪些边进 `S`）
给出，本批不产出；`hproj`（返回尚未到达）、`hBfroz`、`hret`／`hsub`（返回森林的保持与
包含）亦不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- 子实例 `S` 的完整有序边表（存在性选取，非输入）。 -/
noncomputable def listingOf (G : WGraph V E) (S : Finset E) : List (SubE S) :=
  Classical.choose (exists_listing (G := subgraph G S) (Finset.univ : Finset (SubE S)))

theorem listingOf_sorted (S : Finset E) : Sorted (subgraph G S) (listingOf G S) :=
  (Classical.choose_spec
    (exists_listing (G := subgraph G S) (Finset.univ : Finset (SubE S)))).1

theorem listingOf_mem (S : Finset E) (x : SubE S) : x ∈ listingOf G S :=
  ((Classical.choose_spec
    (exists_listing (G := subgraph G S) (Finset.univ : Finset (SubE S)))).2 x).mpr
    (Finset.mem_univ x)

/-- 子方返回森林：`S` 上的可执行 Kruskal 输出映回 `G`。 -/
noncomputable def kidForest (G : WGraph V E) (S : E → Finset E) (e : E) : Finset E :=
  (kruskal (subgraph G (S e)) (listingOf G (S e))).2.image Subtype.val

/-- 返回森林即 `K` 的值。 -/
theorem kidForest_eq_K (S : E → Finset E) (e : E) :
    kidForest G S e = K G ((listingOf G (S e)).map Subtype.val) ∅ :=
  kruskal_image_eq_K (G := G) (S e) (listingOf G (S e))

namespace DriverCall

variable [Nonempty E] {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverCall G P E₀ t)

/-- 逐边 `KidAnswer`：只剩批次的包含、门户阈值连通与辐条权界三个输入。 -/
noncomputable def kidKruskalOf
    (S : E → Finset E)
    (hBS : ∀ e, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (hconn : ∀ e, Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      ((S e).filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hspokeW : ∀ e, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e) :
    ∀ e : E, KidAnswer G R.history e (R.sched e) :=
  fun e => KidAnswer.ofKruskal (S e) (listingOf G (S e)) (listingOf_sorted (G := G) (S e))
    (fun x => listingOf_mem (G := G) (S e) x)
    (fun x => hBS e (R.history_spoke_mem_B (R.sched e).1 (R.sched e).2 x))
    (hconn e) (hspokeW e)

theorem kidKruskalOf_F₁
    (S : E → Finset E)
    (hBS : ∀ e, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (hconn : ∀ e, Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      ((S e).filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hspokeW : ∀ e, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (e : E) :
    (kidKruskalOf R S hBS hconn hspokeW e).F₁ = kidForest G S e := rfl

/-- **`ChildCerts` 装配（最终形状）**：`σS`、有序全表、`hsep` 都已导出，
只余 `hBS`／`hconn`／`hspokeW`／`hproj`／`hBfroz`／`hret`／`hsub`。 -/
noncomputable def childCertsOfKruskalOf
    (S : E → Finset E)
    (hBS : ∀ e, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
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
      kidForest G S e ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e, kidForest G S e ⊆ R.roundData.F) :
    ChildCerts G R.history R.roundData.F (kidForest G S) E₀ R.sched :=
  ChildCerts.ofKidAnswers (kidKruskalOf R S hBS hconn hspokeW)
    R.history_consistent hproj
    (fun e i => R.history_spoke_frozen hBfroz (R.sched e).1 i (R.sched e).2)
    (fun e i hi => hret e i hi) (fun e => hsub e)
    (fun e x => R.history_spoke_incident (R.sched e).1 (R.sched e).2 x)

end DriverCall

end DLMST