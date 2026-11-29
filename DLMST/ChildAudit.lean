/-
ChildAudit.lean —— 第 210 批：审计第 209 批 `_geom` 前提组（更正：`¬supported` 分支不可满足）

第 209 批的 `badFor_of_childObligations_geom` 前提含 `hwu`／`hwv`（辐条不重于 `e`）与孩子证书。
但第 207 批 `supported_of_childConnW` 表明：`hmsf` + 孩子证书 + 逐 `S` 辐条界 + `p(e) ≤ w(e)`
已经推出 `supported`——而 `hwu ∧ hwv` 恰好给出 `p(e) ≤ w(e)`。于是该前提组下**每条实例边都被支持**，
`¬supported` 无法成立、`U = ∅`：这正是第 129/132 批识别过的「在自身前提语言里空真」族。

本批机检：

* `supported_of_childCert`：一般图论版蕴含（`hsub` + `hmsf` + 孩子证书 + `hwu`／`hwv` ⟹ `supported G F e`）；
* `DriverCall.childObligations_geom_supported`：驱动级逐边版（父方一切照第 209 批导出）；
* `DriverCall.childObligations_geom_all_supported`：`∀ e ∈ E₀`；
* `DriverCall.childObligations_geom_U_eq_empty`：`U = ∅`。

诚实的修正路线（与第 129 批结论一致）：非空真的端到端封装是第 209 批的
`badFor_of_childObligations`——`hproj` 作为算法义务照给、不加几何三条；`_geom` 版只作
「轻分支已支持」的记录。B1 其余、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.ChildObligations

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

/-- **轻辐条 + 孩子证书 ⟹ 支持**：与第 129 批 `supported_of_light_and_child` 同一现象，
但用第 207 批的门户证书代替 `hlift` 数据。 -/
theorem supported_of_childCert {S F F₁ T : Finset E} {σ : V → E} {e : E}
    (hsub : F₁ ⊆ F) (hmsf : IsMSFOf G S F₁)
    (hT : IsMSFOf (portalGraph G σ) S T)
    (hconn : Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G σ (G.src e)) (portal G σ (G.dst e)))
    (hsp : ∀ x, incident G x (σ x)) (hσS : ∀ x, σ x ∈ S)
    (hspokeW : ∀ f ∈ S, G.weight (σ (G.src f)) ≤ G.weight e ∧
      G.weight (σ (G.dst f)) ≤ G.weight e)
    (hwu : G.weight (σ (G.src e)) ≤ G.weight e)
    (hwv : G.weight (σ (G.dst e)) ≤ G.weight e) :
    supported G F e := by
  have hp : pE G σ e ≤ G.weight e := by
    unfold pE pmax
    exact max_le hwu hwv
  have hspan : SpansBelow G S F₁ := fun θ u v h => IsMSFOf.below_span hmsf h
  have hsup := supported_of_childConnW (S := S) (F₁ := F₁) (T := T)
    hspan hT hconn hsp hσS hspokeW hp
  have hsuble : belowLe G F₁ (G.weight e) ⊆ belowLe G F (G.weight e) := by
    intro f hf
    obtain ⟨hf1, hfw⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨hsub hf1, hfw⟩
  exact Conn.mono hsuble hsup

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- 驱动级逐边：第 209 批 `_geom` 的前提组推出 `supported`。 -/
theorem childObligations_geom_supported (R : DriverCall G P E₀ t)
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
    {e : E} (he : e ∈ E₀) :
    supported G R.roundData.F e :=
  supported_of_childCert (R.nextForest_sub e) (hmsf e he) (hT e he) (hconn e he)
    (fun x => R.history_spoke_incident (R.sched e).1 (R.sched e).2 x)
    (fun x => hBS e he (R.history_spoke_mem_B (R.sched e).1 (R.sched e).2 x))
    (hspokeW e he) (hwu e he) (hwv e he)

/-- 该前提组下实例的每条边都被支持。 -/
theorem childObligations_geom_all_supported (R : DriverCall G P E₀ t)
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
    ∀ e ∈ E₀, supported G R.roundData.F e :=
  fun e he => childObligations_geom_supported R hwu hwv S hBS T hmsf hT hconn hspokeW he

/-- **`_geom` 前提组的审计结论**：保留集为空（定理在该分支上没有内容）。 -/
theorem childObligations_geom_U_eq_empty (R : DriverCall G P E₀ t)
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
    R.roundData.toCall.U = ∅ := by
  have hall := childObligations_geom_all_supported R hwu hwv S hBS T hmsf hT hconn hspokeW
  have hU : R.roundData.toCall.U = R.roundData.U := rfl
  rw [hU]
  ext x
  constructor
  · intro hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    exact absurd (hall x hx2) ((mem_unsupp).mp hx1)
  · intro hx
    exact absurd hx (Finset.notMem_empty x)

end DriverCall

end

end DLMST