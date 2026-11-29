import DLMST.ChildListing
import DLMST.StepReturnPortal

/-!
# 第三百三十九批：`KidAnswer` 与 `LiftsLe` 接口合一 + `kidForest` 的 MSF 性

`KidAnswer`（第 315／331 批）的门户连通字段 `conn` 是门户图阈值连通；链式驱动（`ProcChain`／
`StepData`）的几何字段 `hlift` 是**提升链** `LiftsLe`（第 245 批 `liftsLe_iff_conn_portal`
证明两者在 `σS`＋`spokeW` 下等价）。本批把两个接口在驱动层焊死：

* `kidForest_isMSFOf`：第 337 批的子方返回森林 `kidForest G S e` 自身就是 `G[S e]` 的 MSF
  （第 330 批 `isMSFOf_kruskal_image` 的输出），不再经由 `KidAnswer` 隐式携带；
* **`KidAnswer.exists_liftsLe`**：合同的 `conn` 给出提升链（`liftsLe_iff_conn_portal` 反向）——
  于是 `ProcChain.hlift` 是孩子合同的**推论**；
* **`KidAnswer.ofLifts`**：反之，提升链＋`σS`＋`spokeW` 直接构造合同（`conn` 由正向装配）——
  于是 `ChildCerts` 的 `hconn` 可换成 `ChainDriver` 形状的 `hlift`；
* `KidAnswer.conn_mono`：阈值只升不降（`w(e) ≤ θ'` ⟹ 阈值 `θ'` 上仍连通）；
* 驱动层：`kidKruskalOfLifts`／`kidKruskalOfLifts_F₁`／**`childCertsOfKruskalOfLifts`**
  （第 337 批最终装配的 `hconn` 换成 `hlift`），以及 `kidKruskalOf_exists_liftsLe`
  （第 337 批装配的每个孩子合同都产出 `hlift`）——两套接口可互换。

**边界（诚实）**：本批是接口对齐，不产出几何义务本身：`hlift`／`hspokeW`（以及它们的
`hconn` 形态）仍需由子实例的**构造**给出；`hproj`（返回尚未到达）、`hBfroz`、`hret`／
`hsub` 不变；B6 一般调度、排序代价、均摊、义务 4（按指示不做）不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- 第 337 批的子方返回森林本身就是 `G[S e]` 的 MSF（第 330 批的代码产物）。 -/
theorem kidForest_isMSFOf (S : E → Finset E) (e : E) :
    IsMSFOf G (S e) (kidForest G S e) :=
  isMSFOf_kruskal_image (G := G) (S e) (listingOf G (S e))
    (listingOf_sorted (G := G) (S e)) (fun x => listingOf_mem (G := G) (S e) x)

/-- **合同 ⟹ 提升链**：`conn` 经第 245 批等价在 `σS`／`spokeW` 下就是 `LiftsLe`。 -/
theorem KidAnswer.exists_liftsLe {t : ℕ} {H : History V E t} {e : E} {p : Fin t × Fin t}
    (K : KidAnswer G H e p) :
    ∃ es : List E, LiftsLe G (H.spoke p.1 p.2) K.S (G.weight e)
      (portal G (H.spoke p.1 p.2) (G.src e)) es
      (portal G (H.spoke p.1 p.2) (G.dst e)) :=
  (liftsLe_iff_conn_portal K.σS K.spokeW).2 K.conn

/-- **提升链 ⟹ 合同**：`conn` 由 `LiftsLe` 正向装配，其余字段照给。 -/
noncomputable def KidAnswer.ofLifts {t : ℕ} {H : History V E t} {e : E} {p : Fin t × Fin t}
    (S : Finset E) (F₁ : Finset E) (msf : IsMSFOf G S F₁)
    (σS : ∀ x, H.spoke p.1 p.2 x ∈ S)
    (hlift : ∃ es : List E, LiftsLe G (H.spoke p.1 p.2) S (G.weight e)
      (portal G (H.spoke p.1 p.2) (G.src e)) es
      (portal G (H.spoke p.1 p.2) (G.dst e)))
    (spokeW : ∀ f ∈ S, G.weight (H.spoke p.1 p.2 (G.src f)) ≤ G.weight e ∧
      G.weight (H.spoke p.1 p.2 (G.dst f)) ≤ G.weight e) :
    KidAnswer G H e p where
  S := S
  F₁ := F₁
  msf := msf
  σS := σS
  conn := (liftsLe_iff_conn_portal σS spokeW).1 hlift
  spokeW := spokeW

/-- **阈值单调**：合同的门户连通在更高阈值上仍成立。 -/
theorem KidAnswer.conn_mono {t : ℕ} {H : History V E t} {e : E} {p : Fin t × Fin t}
    (K : KidAnswer G H e p) {θ' : ℝ} (hθ : G.weight e ≤ θ') :
    Conn (portalGraph G (H.spoke p.1 p.2)) (K.S.filter fun f => G.weight f ≤ θ')
      (portal G (H.spoke p.1 p.2) (G.src e)) (portal G (H.spoke p.1 p.2) (G.dst e)) :=
  Conn.mono (fun f hf => by
    obtain ⟨hfS, hfw⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨hfS, le_trans hfw hθ⟩) K.conn

namespace DriverCall

variable [Nonempty E] {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverCall G P E₀ t)

/-- 第 337 批装配的**每个**孩子合同都产出提升链——`ProcChain.hlift` 由合同导出。 -/
theorem kidKruskalOf_exists_liftsLe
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
    ∃ es : List E,
      LiftsLe G (R.history.spoke (R.sched e).1 (R.sched e).2) (S e) (G.weight e)
        (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e)) es
        (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)) :=
  (kidKruskalOf R S hBS hconn hspokeW e).exists_liftsLe

/-- 逐边 `KidAnswer`：第 337 批的 `hconn` 换成提升链 `hlift`（链式驱动形状）。 -/
noncomputable def kidKruskalOfLifts
    (S : E → Finset E)
    (hBS : ∀ e, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (hlift : ∀ e, ∃ es : List E,
      LiftsLe G (R.history.spoke (R.sched e).1 (R.sched e).2) (S e) (G.weight e)
        (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e)) es
        (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hspokeW : ∀ e, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e) :
    ∀ e : E, KidAnswer G R.history e (R.sched e) :=
  fun e => KidAnswer.ofLifts (S e) (kidForest G S e) (kidForest_isMSFOf S e)
    (fun x => hBS e (R.history_spoke_mem_B (R.sched e).1 (R.sched e).2 x))
    (hlift e) (hspokeW e)

theorem kidKruskalOfLifts_F₁
    (S : E → Finset E)
    (hBS : ∀ e, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (hlift : ∀ e, ∃ es : List E,
      LiftsLe G (R.history.spoke (R.sched e).1 (R.sched e).2) (S e) (G.weight e)
        (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e)) es
        (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hspokeW : ∀ e, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (e : E) :
    (kidKruskalOfLifts R S hBS hlift hspokeW e).F₁ = kidForest G S e := rfl

/-- **`ChildCerts` 装配（提升链形状）**：与第 337 批同形，`hconn` 换成 `hlift`。 -/
noncomputable def childCertsOfKruskalOfLifts
    (S : E → Finset E)
    (hBS : ∀ e, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (hlift : ∀ e, ∃ es : List E,
      LiftsLe G (R.history.spoke (R.sched e).1 (R.sched e).2) (S e) (G.weight e)
        (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e)) es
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
  ChildCerts.ofKidAnswers (kidKruskalOfLifts R S hBS hlift hspokeW)
    R.history_consistent hproj
    (fun e i => R.history_spoke_frozen hBfroz (R.sched e).1 i (R.sched e).2)
    (fun e i hi => hret e i hi) (fun e => hsub e)
    (fun e x => R.history_spoke_incident (R.sched e).1 (R.sched e).2 x)

end DriverCall

end DLMST