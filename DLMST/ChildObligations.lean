/-
ChildObligations.lean —— 第 209 批：孩子证书 + 几何三条的端到端义务（组合 125/126/127/207/208）

第 207 批把提升链 `es ⊆ T` 从子证书构造出来，第 208 批把它装进 `StepData`／`ChildCerts`。
本批做**组合**：把 `StepData` 里所有「由驱动状态/接口决定」的字段全部导出，只余
孩子证书与几何三条：

* `hcons`／`hfroz`／`hspoke`：驱动接口（`R.history_consistent`、`history_spoke_frozen`、
  `history_spoke_incident`，第 125 批 `StepData.ofDriver` 的同一组）；
* `hproj`：投影判据（第 125 批 `pref_project_of_unsupp`：不支持 + 门户相异 + 辐条不重于边
  ⟹ `project`）；
* `hσS`：辐条取自批次、批次 ⊆ 子实例（第 126 批 `history_spoke_mem_B` + `hBS`）；
* `hret`／`hsub`：前缀森林单调（第 127 批 `hret_nextForest`、`nextForest_sub`，取
  `F₁ = nextForest R e`）；
* `es`／`hlift`：第 207 批 `liftsLe_of_childConnW`（子方 MSF `T` + 门户阈值连通 + 逐 `S`
  辐条界，`es` 经经典选择取出）。

于是 `badFor_of_childObligations_geom` 的前提只剩：块内批次冻结（`hBfroz`）、几何三条
（`hne`／`hwu`／`hwv`）、子实例 `S` 与 `hBS`、孩子森林 `hmsf`（关于 `nextForest`）、
孩子证书（`T`／`hT`／`hconn`／`hspokeW`）。§3.5 的 `EvidenceOn` 与数值界随之落地。

诚实边界：`hconn`（子实例在阈值上连通）与 `hmsf`（父方孩子森林是 MSF）仍是前提；
本模型没有「子调用返回」的产出过程（B1 其余），`hspokeW` 的几何来源（论文 Claim 3.5 的
可行性与辐条界）未接；B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepChild
import DLMST.ForestMono
import DLMST.ProjectRule
import DLMST.SpokeInst

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **一层数据的孩子证书版**：与第 125 批 `StepData.ofDriver` 相同，但 `es`／`hlift`
换成孩子证书（子方 MSF `T` + 门户阈值连通 + 逐 `S` 辐条界）。 -/
noncomputable def StepData.ofChildObligations (R : DriverCall G P E₀ t) {e : E} {F F₁ : Finset E}
    (hBfroz : ∀ b i j, R.B b i = R.B b j)
    (hproj : R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hret : ∀ i, (((R.sched e).2).val + 1 : ℕ) ≤ i.val →
      F₁ ⊆ R.history.forest (R.sched e).1 i)
    (hsub : F₁ ⊆ F) (S : Finset E) (hmsf : IsMSFOf G S F₁)
    (T : Finset E)
    (hT : IsMSFOf (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2)) S T)
    (hconn : Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hspokeW : ∀ f ∈ S,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (hσS : ∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S) :
    StepData (G := G) R.history e F F₁ (R.sched e).1 (R.sched e).2 :=
  let hex := liftsLe_of_childConnW (θ := G.weight e) hT hconn hσS hspokeW
  { hcons := R.history_consistent
    hproj := hproj
    hfroz := fun i => R.history_spoke_frozen hBfroz (R.sched e).1 i (R.sched e).2
    hret := hret
    hsub := hsub
    S := S
    es := Classical.choose hex
    hmsf := hmsf
    hspoke := fun x => R.history_spoke_incident (R.sched e).1 (R.sched e).2 x
    hlift := (Classical.choose_spec hex).2
    hσS := hσS }

/-- **逐边义务（孩子证书版）**：`hproj`／`hret`／`hsub`／`hσS` 照给的中间接口。 -/
theorem badFor_of_childObligations (R : DriverCall G P E₀ t)
    (hBfroz : ∀ b i j, R.B b i = R.B b j) (F₁ : E → Finset E)
    (hproj : ∀ e ∈ E₀, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hret : ∀ e ∈ E₀, ∀ i, (((R.sched e).2).val + 1 : ℕ) ≤ i.val →
      F₁ e ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e ∈ E₀, F₁ e ⊆ R.roundData.F)
    (S : E → Finset E) (T : E → Finset E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hT : ∀ e ∈ E₀,
      IsMSFOf (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2)) (S e) (T e))
    (hconn : ∀ e ∈ E₀, Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      ((S e).filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hspokeW : ∀ e ∈ E₀, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (hσS : ∀ e ∈ E₀, ∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S e) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.history.badFor e (R.sched e) :=
  fun e he hnot =>
    (StepData.ofChildObligations R hBfroz (hproj e he) (hret e he) (hsub e he) (S e) (hmsf e he)
      (T e) (hT e he) (hconn e he) (hspokeW e he) (hσS e he)).badFor hnot

/-- **端到端每边义务（组合版）**：几何三条 + `hBS` + 孩子森林 `hmsf`（关于 `nextForest`）+
孩子证书。父方一切都已导出。 -/
theorem badFor_of_childObligations_geom (R : DriverCall G P E₀ t)
    (hBfroz : ∀ b i j, R.B b i = R.B b j)
    (hne : ∀ e ∈ E₀,
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) ≠
        portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))
    (hwu : ∀ e ∈ E₀,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src e)) ≤ G.weight e)
    (hwv : ∀ e ∈ E₀,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst e)) ≤ G.weight e)
    (S : E → Finset E)
    (hBS : ∀ e ∈ E₀, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (T : E → Finset E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (nextForest R e))
    (hT : ∀ e ∈ E₀,
      IsMSFOf (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2)) (S e) (T e))
    (hconn : ∀ e ∈ E₀, Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      ((S e).filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hspokeW : ∀ e ∈ E₀, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.history.badFor e (R.sched e) :=
  fun e he hnot =>
    (StepData.ofChildObligations R hBfroz
      (R.pref_project_of_unsupp
        (fun x => R.history_spoke_incident (R.sched e).1 (R.sched e).2 x)
        (hne e he) (hwu e he) (hwv e he) hnot)
      (R.hret_nextForest e) (R.nextForest_sub e) (S e) (hmsf e he) (T e) (hT e he)
      (hconn e he) (hspokeW e he)
      (fun x => hBS e he (R.history_spoke_mem_B (R.sched e).1 (R.sched e).2 x))).badFor hnot

/-- **`EvidenceOn` from per-edge child certificates + geometry.** -/
noncomputable def evidenceOn_of_childObligations_geom (R : DriverCall G P E₀ t)
    (hBfroz : ∀ b i j, R.B b i = R.B b j)
    (hne : ∀ e ∈ E₀,
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) ≠
        portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))
    (hwu : ∀ e ∈ E₀,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src e)) ≤ G.weight e)
    (hwv : ∀ e ∈ E₀,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst e)) ≤ G.weight e)
    (S : E → Finset E)
    (hBS : ∀ e ∈ E₀, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (T : E → Finset E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (nextForest R e))
    (hT : ∀ e ∈ E₀,
      IsMSFOf (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2)) (S e) (T e))
    (hconn : ∀ e ∈ E₀, Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      ((S e).filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hspokeW : ∀ e ∈ E₀, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card)
    (hgood : ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    EvidenceOn R :=
  evidenceOn_of_good_schedule_badFor R e₀ hB hP0 hgood
    (badFor_of_childObligations_geom R hBfroz hne hwu hwv S hBS T hmsf hT hconn hspokeW)

/-- **§3.5's per-call bound from per-edge child certificates + geometry.** -/
theorem card_U_le_number_bound_of_childObligations_geom (R : DriverCall G P E₀ t)
    (hBfroz : ∀ b i j, R.B b i = R.B b j)
    (hne : ∀ e ∈ E₀,
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) ≠
        portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))
    (hwu : ∀ e ∈ E₀,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src e)) ≤ G.weight e)
    (hwv : ∀ e ∈ E₀,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst e)) ≤ G.weight e)
    (S : E → Finset E)
    (hBS : ∀ e ∈ E₀, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (T : E → Finset E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (nextForest R e))
    (hT : ∀ e ∈ E₀,
      IsMSFOf (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2)) (S e) (T e))
    (hconn : ∀ e ∈ E₀, Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      ((S e).filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hspokeW : ∀ e ∈ E₀, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card) (ht : 2 ≤ t)
    (hgood : ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_badFor R e₀ hB hP0 ht hgood
    (badFor_of_childObligations_geom R hBfroz hne hwu hwv S hBS T hmsf hT hconn hspokeW)

end DriverCall

end

end DLMST