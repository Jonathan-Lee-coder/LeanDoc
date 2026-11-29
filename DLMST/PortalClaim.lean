/-
# 第二百批：`hmsf` 的用点隔离与门户侧重述（PortalClaim）

第 136 批把子实例对象落到门户图 `portalGraph G σ`，但 `StepData.hmsf` 仍是**父方口径**
`IsMSFOf G S T`。本批把「`hmsf` 在下游到底被用了哪一条性质」机检清楚：

* **`SpansBelow G S T`**（新谓词）——「`T` 在每个阈值上重放 `S` 的连通」：
  `∀ θ u v, Conn G (belowLe G S θ) u v → Conn G (belowLe G T θ) u v`；
* **`IsMSFOf.spansBelow`** —— 父方 MSF ⟹ `SpansBelow`（就是 `below_span` 的打包）；
* **`conn_of_lift_spans`** / `claim_3_6_spans` —— Claim 3.6 的证明**只用** `SpansBelow`，
  不用 `IsMSFOf` 整体（`hmsf` 的其余成分——森林性、包含、最小性——在 3.6 里未用）；
* **`claim_3_6_of_portalConn`** —— **门户侧前提版**：把 `hlift` 换成门户图上的阈值连通
  （`Conn (portalGraph G σ) (S.filter (· ≤ w e)) π(src e) π(dst e)`），经第 136 批的
  `LiftsLe.exists_of_portalConn` 拿回提升路径，再走 3.6；
* 见证非空性（`GeneralWitness.stepW`）：`demo_portal_premise`（门户侧前提在该实例上由
  `hlift.conn_portal` 直接给出）与 `demo_claim_spans`（`SpansBelow` 前提版给出与 `StepData.conn`
  同一结论）。

**边界（记账）**：`SpansBelow` 是关于**父图 `G`** 的连通性质；门户图上的 `IsMSFOf
(portalGraph G σ) S T`（第 136 批 `childMSF_exists`）**不能**直接替换它——门户图把边收缩到门户，
收缩可造出父图中不存在的环，两口径的 MSF 不是同一命题——第 138 批 `PortalMSF.lean` 已在见证
`GT` 上给出两方向的机检反例 `portal_msf_not_parent`／`parent_msf_not_portal`）。
因此 `StepData.hmsf` 保留父方口径是**正确的**：它正是 3.6 经 `below_span` 需要的那个对象；
子调用一侧需要的输出（返回路径）已由 136 批的等价刻画完全以门户图连通性表述。
B1 的其余部分、B2、一般 Lemma 3.7 不变。
-/
import DLMST.PortalGraph
import DLMST.GeneralBranch

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : WGraph V E}
  [LinearOrder E]

/-- **`T` 在每个阈值上重放 `S` 的连通**：`below_span` 的打包（`IsMSFOf` 下游唯一被用的性质）。 -/
def SpansBelow (G : WGraph V E) (S T : Finset E) : Prop :=
  ∀ (θ : ℝ) {u v : V}, Conn G (belowLe G S θ) u v → Conn G (belowLe G T θ) u v

/-- 父方 MSF ⟹ `SpansBelow`。 -/
theorem IsMSFOf.spansBelow {S T : Finset E} (hT : IsMSFOf G S T) : SpansBelow G S T :=
  fun _θ _ _ h => IsMSFOf.below_span hT h

/-- **Claim 3.6，前提弱化为 `SpansBelow`**：证明逐行复用 3.6 的走道构造，只把最后的
`below_span` 换成 `hspan`。 -/
theorem conn_of_lift_spans {S F₁ : Finset E} {σ : V → E} {e : E} {es : List E}
    (hspan : SpansBelow G S F₁) (hsp : ∀ x, incident G x (σ x))
    (hchain : LiftsLe G σ S (G.weight e) (portal G σ (G.src e)) es (portal G σ (G.dst e)))
    (hσS : ∀ x, σ x ∈ S) :
    Conn G (belowLe G F₁ (max (G.weight e) (pE G σ e))) (G.src e) (G.dst e) := by
  obtain ⟨gs, hpath, hmem⟩ := hchain.walk hsp
  have hfull : Path G (G.src e) (σ (G.src e) :: gs ++ [σ (G.dst e)]) (G.dst e) := by
    have h1 : Path G (G.src e) [σ (G.src e)] (portal G σ (G.src e)) :=
      Path.of_joins (joins_portal (hsp (G.src e)))
    have h3 : Path G (portal G σ (G.dst e)) [σ (G.dst e)] (G.dst e) :=
      Path.of_joins (joins_portal (hsp (G.dst e))).symm
    have hcat : ([σ (G.src e)] ++ gs) ++ [σ (G.dst e)] = σ (G.src e) :: gs ++ [σ (G.dst e)] := by
      simp
    exact hcat ▸ ((h1.append gs _ hpath).append _ _ h3)
  have hmem2 : ∀ g ∈ σ (G.src e) :: gs ++ [σ (G.dst e)],
      g ∈ S ∧ G.weight g ≤ max (G.weight e) (pE G σ e) := by
    intro g hg
    simp only [List.mem_cons, List.mem_append] at hg
    rcases hg with (rfl | hg) | (rfl | hg)
    · exact ⟨hσS _, le_trans le_pE_left (le_max_right _ _)⟩
    · exact ⟨(hmem g hg).1, (hmem g hg).2.trans (le_max_left _ _)⟩
    · exact ⟨hσS _, le_trans le_pE_right (le_max_right _ _)⟩
    · exact absurd hg (by simp)
  exact hspan (max (G.weight e) (pE G σ e))
    (conn_of_path hfull (fun g hg => belowLe_mem.mpr (hmem2 g hg)))

/-- Claim 3.6 的 `SpansBelow` 版本（命名对齐）。 -/
theorem claim_3_6_spans {S F₁ : Finset E} {σ : V → E} {e : E} {es : List E}
    (hspan : SpansBelow G S F₁) (hsp : ∀ x, incident G x (σ x))
    (hchain : LiftsLe G σ S (G.weight e) (portal G σ (G.src e)) es (portal G σ (G.dst e)))
    (hσS : ∀ x, σ x ∈ S) :
    Conn G (belowLe G F₁ (max (G.weight e) (pE G σ e))) (G.src e) (G.dst e) :=
  conn_of_lift_spans hspan hsp hchain hσS

/-- **Claim 3.6，门户侧前提版**：`hlift` 换成门户图上的阈值连通，经第 136 批的
`LiftsLe.exists_of_portalConn` 拿回提升路径。辐条权界 `hspokeW` 是门户侧连通升回父侧的代价。 -/
theorem claim_3_6_of_portalConn {S F₁ : Finset E} {σ : V → E} {e : E}
    (hT : IsMSFOf G S F₁) (hsp : ∀ x, incident G x (σ x))
    (hpc : Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G σ (G.src e)) (portal G σ (G.dst e)))
    (hσS : ∀ x, σ x ∈ S)
    (hspokeW : ∀ f ∈ S, G.weight (σ (G.src f)) ≤ G.weight e ∧
      G.weight (σ (G.dst f)) ≤ G.weight e) :
    Conn G (belowLe G F₁ (max (G.weight e) (pE G σ e))) (G.src e) (G.dst e) := by
  obtain ⟨es, hl⟩ := LiftsLe.exists_of_portalConn hpc (fun f hf =>
    ⟨hσS _, (hspokeW f hf).1, hσS _, (hspokeW f hf).2⟩)
  exact claim_3_6 hT hsp hl hσS

/-! ## 见证非空性 -/

namespace PortalClaimDemo

open GeneralWitness

/-- 门户侧前提在见证上可满足：它恰是 `hlift` 经第 136 批 `conn_portal` 的像。 -/
theorem demo_portal_premise :
    Conn (portalGraph GW σW) (({1, 2, 3} : Finset (Fin 4)).filter fun f => GW.weight f ≤ GW.weight 0)
      (portal GW σW (GW.src (0 : Fin 4))) (portal GW σW (GW.dst (0 : Fin 4))) :=
  stepW.hlift.conn_portal

/-- `SpansBelow` 前提版给出与 `StepData.conn` 同一结论：`F₁` 在 `max{w(e), p(e)}` 上连通 `e` 两端。 -/
theorem demo_claim_spans :
    Conn GW (belowLe GW ({1, 2, 3} : Finset (Fin 4)) (max (GW.weight (0 : Fin 4)) (pE GW σW 0)))
      (GW.src (0 : Fin 4)) (GW.dst (0 : Fin 4)) :=
  claim_3_6_spans isMSFOf_W.spansBelow stepW.hspoke stepW.hlift stepW.hσS

end PortalClaimDemo

end

end DLMST