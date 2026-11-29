import DLMST.ProjectReduce
import DLMST.KruskalSubgraphBridge
import DLMST.ChainDriver

/-!
# 第三百三十三批：驱动层装配——`ChildCerts` 由可执行 Kruskal 产出

第三百三十一批让 `KidAnswer` 的 `msf` 成为可执行 Kruskal 的产物（`KidAnswer.ofKruskal`），
第三百三十二批把驱动层的 `hproj` 归约为可检查事实（`DriverCall.pref_project_of_unsupp_le`）。
本批把两者接进 `ChildCerts.ofKidAnswers`，得到**驱动调用层的装配定理**：

* `DriverCall.kidKruskal`：对驱动调用 `R` 的每条边 `e`，在子图上跑可执行 Kruskal
  （`KidAnswer.ofKruskal`），得到该边的 `KidAnswer`；
* `DriverCall.kidKruskal_F₁`：该 `KidAnswer` 的返回森林就是 `K G ((l e).map val) ∅`
  （直接复述第三百三十一批的 `ofKruskal_F₁`）；
* `DriverCall.childCertsOfKruskal`：于是 `ChildCerts` 成立——其中
  `hcons` 由 `history_consistent` 导出，`hspoke` 由 `history_spoke_incident` 导出，
  `hproj` 由 `pref_project_of_unsupp_le`（第三百三十二批）导出，
  `hfroz` 由 `history_spoke_frozen`（块内批次冻结）导出；
  `msf` 一项已由可执行代码产出，不再是输入。

**剩余义务（诚实）**：`hσS`／`hconn`／`hspokeW`（子实例几何：辐条落在 `S` 里、门户阈值
连通、辐条权不超过 `w(e)`）、`hsep`（两侧门户不同）、`hp`（`pE ≤ w(e)`，即本分支为门户阈值
分支；由 `pE_gt_of_unsupp`，只有这一支可能有 `StepData`）、`¬ supported`（该边在最终森林里
不受支撑）、`hret`（返回森林被后续轮保持）、`hsub`（返回森林落在最终 `F` 里）、`hBfroz`
（块内批次冻结）仍是输入。它们分别属于子调用递归/几何产出、驱动调度与增广史义务，
未在本批内解决；`hproj` 在一般分支（`pE > w(e)`）上仍是义务（B8）。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  (G : WGraph V E)

namespace DriverCall

variable [Nonempty E] {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverCall G P E₀ t)

/-- 驱动调用上逐边的 `KidAnswer`：子图可执行 Kruskal 的产物。 -/
noncomputable def kidKruskal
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
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e) :
    ∀ e : E, KidAnswer G R.history e (R.sched e) :=
  fun e => KidAnswer.ofKruskal (S e) (l e) (hsorted e) (hfull e) (hσS e) (hconn e)
    (hspokeW e)

/-- 子方返回森林即 `K` 的值（逐边）。 -/
theorem kidKruskal_F₁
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
    (e : E) :
    (kidKruskal G R S l hsorted hfull hσS hconn hspokeW e).F₁ =
      K G ((l e).map Subtype.val) ∅ :=
  KidAnswer.ofKruskal_F₁ (G := G) (H := R.history) (e := e)
    (b := (R.sched e).1) (r := (R.sched e).2)
    (S e) (l e) (hsorted e) (hfull e) (hσS e) (hconn e) (hspokeW e)

/-- **驱动层装配**：`ChildCerts` 由可执行 Kruskal 的 `KidAnswer` 家族产出。 -/
noncomputable def childCertsOfKruskal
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
    (hsep : ∀ e, portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) ≠
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))
    (hp : ∀ e, pE G (R.history.spoke (R.sched e).1 (R.sched e).2) e ≤ G.weight e)
    (hnot : ∀ e, ¬ supported G R.roundData.F e)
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
    (fun e => R.pref_project_of_unsupp_le (hsep e) (hp e) (hnot e))
    (fun e i => R.history_spoke_frozen hBfroz (R.sched e).1 i (R.sched e).2)
    hret hsub
    (fun e x => R.history_spoke_incident (R.sched e).1 (R.sched e).2 x)

end DriverCall

end DLMST