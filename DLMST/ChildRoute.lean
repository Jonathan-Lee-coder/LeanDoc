/-
ChildRoute.lean —— 第 211 批：非空路线的端到端封装（`hproj` 照给，其余全导出）

第 209 批有两条端到端封装：
* `badFor_of_childObligations_geom`：几何三条 + 孩子证书（第 210 批审计为**前提语言内空真**，
  `hwu`/`hwv` 推出全边 `supported`）；
* `badFor_of_childObligations`：`hproj` 照给的中间接口——**非空**，但没有 `nextForest` 版的
  `hret`/`hsub` 导出，也没有配套的 `EvidenceOn`／数值界。

本批把非空路线补齐：

* `badFor_of_childObligations_next`：`F₁ := nextForest R e`，`hret`/`hsub` 由第 127 批
  `hret_nextForest`/`nextForest_sub` 导出，`hσS` 由 `history_spoke_mem_B` + `hBS` 导出，
  `es`/`hlift` 由 `liftsLe_of_childConnW` 从孩子证书取出；`hproj` 作为算法义务照给
  （第 129 批结论：轻分支已支持，故 `¬supported` 分支上 `hproj` 不可由几何推出）。
* `evidenceOn_of_childObligations_next`、`card_U_le_number_bound_of_childObligations_next`：
  §3.5 的 `EvidenceOn` 与 `|U| ≤ 10t²√(|E₀||P|) + 4|E₀|/t` 落在同一组前提上。

与 `_geom` 的差别只有一处：去掉 `hne`/`hwu`/`hwv`、加上 `hproj`。`_geom` 的空真源于
`p(e) ≤ w(e)`；本批不假设它，故 `¬supported` 分支（无效投影、`p(e) > w(e)`）可达。
诚实边界：`hconn`、`hmsf` 仍是前提（B1 其余）；`hproj` 是算法义务（第 129 批）；
B2、一般 Lemma 3.7 的过程、义务 4 不变。
-/
import DLMST.ChildObligations
import DLMST.ChildAudit

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **非空路线的逐边义务**：`hproj` 照给；`hret`/`hsub`/`hσS`/`es`/`hlift` 全导出。 -/
theorem badFor_of_childObligations_next (R : DriverCall G P E₀ t)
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
    (hspokeW : ∀ e ∈ E₀, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.history.badFor e (R.sched e) :=
  fun e he hnot =>
    (StepData.ofChildObligations R hBfroz (hproj e he) (R.hret_nextForest e)
      (R.nextForest_sub e) (S e) (hmsf e he) (T e) (hT e he) (hconn e he) (hspokeW e he)
      (fun x => hBS e he (R.history_spoke_mem_B (R.sched e).1 (R.sched e).2 x))).badFor hnot

/-- **`EvidenceOn` from the non-vacuous child route.** -/
noncomputable def evidenceOn_of_childObligations_next (R : DriverCall G P E₀ t)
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
    (badFor_of_childObligations_next R hBfroz hproj S hBS T hmsf hT hconn hspokeW)

/-- **§3.5's per-call bound from the non-vacuous child route.** -/
theorem card_U_le_number_bound_of_childObligations_next (R : DriverCall G P E₀ t)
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
    (badFor_of_childObligations_next R hBfroz hproj S hBS T hmsf hT hconn hspokeW)

end DriverCall

end

end DLMST