/-
ChildRouteT.lean —— 第 213 批：驱动级逐 `T` 孩子证书（第 212 批的削弱接到驱动上）

第 211 批的 `badFor_of_childObligations_next` 已把父方字段全部导出，只余 `hproj` 与孩子
证书（其中辐条界 `hspokeW` 是全 `S` 的）。第 212 批在 `StepData` 层把该界收紧到子方 MSF
`T` 的边（`ChildConnT.liftsLe_of_childConnT` / `StepData.ofChildConnT`），并在一般分支见证
`ChildConnTDemo` 上证明全 `S` 界不可满足而逐 `T` 界可满足。本批把这份收紧接到 `DriverCall`
层：

* `StepData.ofChildObligationsT`：与第 209 批 `ofChildObligations` 同，`es`／`hlift` 改由
  `liftsLe_of_childConnT` 取出（`hspT` 只压在 `T` 上；辐条的 `S` 归属仍由 `hσS` 供给）；
* `badFor_of_childObligationsT`：逐边版；
* `badFor_of_childObligationsT_next`：`hret`／`hsub` 取 `nextForest`、`hσS` 取批次归属，
  只余 `hproj`（算法义务）与 `hBfroz`／`hBS`／`hmsf`（关于 `nextForest`）与孩子证书
  （`T`／`hT`／`hconn`／`hspT`）——即第 211 批同一结论、孩子证书前提更弱；
* `evidenceOn_of_childObligationsT_next`／`card_U_le_number_bound_of_childObligationsT_next`：
  §3.5 的 `EvidenceOn` 与数值界落在同一组前提上；
* `hspT_of_hspokeW`：`T ⊆ S` 时全 `S` 界推出逐 `T` 界——第 211 批正是本批在 `T = S`
  口径下的特例。

诚实边界同第 211/212 批：`hconn`（子实例阈值连通）与 `hmsf`（父方孩子森林是 MSF）仍是
前提，子调用返回的产出过程未建模（B1 其余）；`hproj` 是算法义务（`¬supported` 分支可达，
非空真由 `callGG`／`stepWT` 型见证载着）；B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.ChildObligations
import DLMST.ChildConnT
import DLMST.ChildRoute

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

/-- `T ⊆ S` 时，全 `S` 辐条界推出逐 `T` 辐条界（第 211 批前提是本批 `T = S` 的特例）。 -/
theorem hspT_of_hspokeW {S T : Finset E} {σ : V → E} {e : E} (hTS : T ⊆ S)
    (hspokeW : ∀ f ∈ S,
      G.weight (σ (G.src f)) ≤ G.weight e ∧ G.weight (σ (G.dst f)) ≤ G.weight e) :
    ∀ f ∈ T, G.weight (σ (G.src f)) ≤ G.weight e ∧ G.weight (σ (G.dst f)) ≤ G.weight e :=
  fun f hf => hspokeW f (hTS hf)

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **一层数据的逐 `T` 孩子证书版**：`hcons`／`hfroz`／`hspoke` 取自驱动接口，`es`／`hlift`
由第 212 批 `liftsLe_of_childConnT` 经经典选择从子方 MSF `T` 的证书取出；辐条界只压在 `T`
的边上，`S` 归属由 `hσS` 供给。 -/
noncomputable def StepData.ofChildObligationsT (R : DriverCall G P E₀ t) {e : E}
    {F F₁ : Finset E}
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
    (hspT : ∀ f ∈ T,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (hσS : ∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S) :
    StepData (G := G) R.history e F F₁ (R.sched e).1 (R.sched e).2 :=
  let hex := liftsLe_of_childConnT (θ := G.weight e) hT hconn
    (fun f hf =>
      ⟨hσS _, (hspT f hf).1, hσS _, (hspT f hf).2⟩)
  { hcons := R.history_consistent
    hproj := hproj
    hfroz := fun i => R.history_spoke_frozen hBfroz (R.sched e).1 i (R.sched e).2
    hret := hret
    hsub := hsub
    S := S
    es := Classical.choose hex
    hmsf := hmsf
    hspoke := fun x =>
      R.history_spoke_incident (R.sched e).1 (R.sched e).2 x
    hlift := (Classical.choose_spec hex).2
    hσS := hσS }

/-- **逐边 `badFor`，孩子证书按 `T` 收紧。** -/
theorem badFor_of_childObligationsT (R : DriverCall G P E₀ t)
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
    (hspT : ∀ e ∈ E₀, ∀ f ∈ T e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (hσS : ∀ e ∈ E₀, ∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S e) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.history.badFor e (R.sched e) :=
  fun e he hnot =>
    (StepData.ofChildObligationsT R hBfroz (hproj e he) (hret e he) (hsub e he) (S e)
      (hmsf e he) (T e) (hT e he) (hconn e he) (hspT e he) (hσS e he)).badFor hnot

/-- **非空路线的逐 `T` 版**：父方字段全部导出（`hproj` 为算法义务），孩子证书只压在 `T` 上。 -/
theorem badFor_of_childObligationsT_next (R : DriverCall G P E₀ t)
    (hBfroz : ∀ b i j, R.B b i = R.B b j)
    (hproj : ∀ e ∈ E₀, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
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
    (hspT : ∀ e ∈ E₀, ∀ f ∈ T e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.history.badFor e (R.sched e) :=
  fun e he hnot =>
    (StepData.ofChildObligationsT R hBfroz (hproj e he) (R.hret_nextForest e)
      (R.nextForest_sub e) (S e) (hmsf e he) (T e) (hT e he) (hconn e he) (hspT e he)
      (fun x => hBS e he (R.history_spoke_mem_B (R.sched e).1 (R.sched e).2 x))).badFor hnot

/-- **`EvidenceOn` from per-edge `T`-restricted child certificates.** -/
noncomputable def evidenceOn_of_childObligationsT_next (R : DriverCall G P E₀ t)
    (hBfroz : ∀ b i j, R.B b i = R.B b j)
    (hproj : ∀ e ∈ E₀, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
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
    (hspT : ∀ e ∈ E₀, ∀ f ∈ T e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card)
    (hgood : ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    EvidenceOn R :=
  evidenceOn_of_good_schedule_badFor R e₀ hB hP0 hgood
    (badFor_of_childObligationsT_next R hBfroz hproj S hBS T hmsf hT hconn hspT)

/-- **§3.5's per-call bound from per-edge `T`-restricted child certificates.** -/
theorem card_U_le_number_bound_of_childObligationsT_next (R : DriverCall G P E₀ t)
    (hBfroz : ∀ b i j, R.B b i = R.B b j)
    (hproj : ∀ e ∈ E₀, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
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
    (hspT : ∀ e ∈ E₀, ∀ f ∈ T e,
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
    (badFor_of_childObligationsT_next R hBfroz hproj S hBS T hmsf hT hconn hspT)

end DriverCall

end

end DLMST