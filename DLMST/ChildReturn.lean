/-
# 第二百零二批：返回路径取自子森林（子方 MSF ⇒ 提升）（ChildReturn）

论文 §3.4 的子调用不是「随便给一条连通路径」，而是**返回子实例的 MSF**，父方从中读回走道。
第 136/200/201 批的 `hlift` 允许任意 `S` 内边；本批把它钉到子森林内部，并直接由门户侧 MSF
推出 Claim 3.6：

* **`liftsLe_of_childMSF`** —— 子实例 MSF `T = MSF(portalGraph G σ)[S]` + 门户图阈值连通
  ⟹ 存在提升路径，且 **`es ⊆ T`**（路径边全部取自子森林），阈值 `max θ B`（`B` 是辐条权界）；
* **`conn_of_walk_portals`** —— 从「门户间行走 + 逐边 `S` 内、`≤ θ`」+ 全辐条 `≤ θ` 回到父图
  连通（`SpansBelow` 搬运），即 Claim 3.6 的内核；
* **`claim_3_6_childMSF`** —— **子方 MSF 版 Claim 3.6**：不需要 `hlift` 数据，子森林 + 门户连通
  直接给出 `Conn G (belowLe F₁ (max{w(e), B})) (src e) (dst e)`；
* 见证：`demo_lift_from_child`（`GW` 上子森林返回路径存在且 `es ⊆ T`）与 `demo_claim_childMSF`
  （`stepW` 数据上 `claim_3_6_childMSF` 非空洞，`B = 5`）。

边界（记账）：`T` 仍是**门户图口径**的 MSF，`F₁`（父方森林）仍是 `SpansBelow` 前提；
父方 MSF 与子方 MSF 不可互换（第 138 批反例）。B1 的「子调用确实返回这样的 `T`」仍靠递归
（未写），B2、一般 Lemma 3.7 不变。
-/
import DLMST.SpanTransport
import DLMST.GeneralBranch

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : WGraph V E} [LinearOrder E]

/-- **返回路径取自子森林**：子方 MSF + 门户图阈值连通 ⟹ `∃ es ⊆ T` 的提升路径（阈值 `max θ B`）。 -/
theorem liftsLe_of_childMSF {S T : Finset E} {σ : V → E} {θ B : ℝ} {u v : V}
    (hT : IsMSFOf (portalGraph G σ) S T)
    (hconn : Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ θ) u v)
    (hσS : ∀ x, σ x ∈ S) (hσB : ∀ x, G.weight (σ x) ≤ B) :
    ∃ es : List E, (∀ f ∈ es, f ∈ T) ∧ LiftsLe G σ S (max θ B) u es v := by
  have hTS : T ⊆ S := hT.1.2.1
  obtain ⟨fes, pth, hmem⟩ := path_of_conn (IsMSFOf.below_span hT hconn)
  refine ⟨fes, ?_, ?_⟩
  · intro f hf
    exact (Finset.mem_filter.mp (hmem f hf)).1
  · refine LiftsLe.of_portalPath pth ?_ ?_
    · intro f hf
      have h1 := Finset.mem_filter.mp (hmem f hf)
      exact Finset.mem_filter.mpr
        ⟨hTS h1.1, le_trans (show G.weight f ≤ θ from h1.2) (le_max_left _ _)⟩
    · intro f _
      exact ⟨hσS _, le_trans (hσB _) (le_max_right _ _),
        hσS _, le_trans (hσB _) (le_max_right _ _)⟩

/-- **Claim 3.6 的内核**：门户间行走（逐边 `S` 内、`≤ θ`）+ 全辐条 `≤ θ` ⟹ 父图连通。 -/
theorem conn_of_walk_portals {S F₁ : Finset E} {σ : V → E} {e : E} {θ : ℝ} {gs : List E}
    (hspan : SpansBelow G S F₁) (hsp : ∀ x, incident G x (σ x))
    (hpath : Path G (portal G σ (G.src e)) gs (portal G σ (G.dst e)))
    (hmem : ∀ g ∈ gs, g ∈ S ∧ G.weight g ≤ θ)
    (hσS : ∀ x, σ x ∈ S) (hσB : ∀ x, G.weight (σ x) ≤ θ) :
    Conn G (belowLe G F₁ θ) (G.src e) (G.dst e) := by
  have h1 : Path G (G.src e) [σ (G.src e)] (portal G σ (G.src e)) :=
    Path.of_joins (joins_portal (hsp (G.src e)))
  have h3 : Path G (portal G σ (G.dst e)) [σ (G.dst e)] (G.dst e) :=
    Path.of_joins (joins_portal (hsp (G.dst e))).symm
  have hcat : ([σ (G.src e)] ++ gs) ++ [σ (G.dst e)] = σ (G.src e) :: gs ++ [σ (G.dst e)] := by
    simp
  have hfull : Path G (G.src e) (σ (G.src e) :: gs ++ [σ (G.dst e)]) (G.dst e) :=
    hcat ▸ ((h1.append gs _ hpath).append _ _ h3)
  refine hspan θ (conn_of_path hfull ?_)
  intro g hg
  simp only [List.mem_cons, List.mem_append] at hg
  rcases hg with (rfl | hg) | (rfl | hg)
  · exact belowLe_mem.mpr ⟨hσS _, hσB _⟩
  · exact belowLe_mem.mpr (hmem g hg)
  · exact belowLe_mem.mpr ⟨hσS _, hσB _⟩
  · exact absurd hg (by simp)

/-- **子方 MSF 版 Claim 3.6**：子森林 + 门户连通 + 辐条界 `B` ⟹
`Conn G (belowLe F₁ (max{w(e), B}))`。 -/
theorem claim_3_6_childMSF {S F₁ T : Finset E} {σ : V → E} {e : E} {B : ℝ}
    (hspan : SpansBelow G S F₁) (hT : IsMSFOf (portalGraph G σ) S T)
    (hconn : Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G σ (G.src e)) (portal G σ (G.dst e)))
    (hsp : ∀ x, incident G x (σ x)) (hσS : ∀ x, σ x ∈ S)
    (hσB : ∀ x, G.weight (σ x) ≤ B) :
    Conn G (belowLe G F₁ (max (G.weight e) B)) (G.src e) (G.dst e) := by
  obtain ⟨es, -, hl⟩ := liftsLe_of_childMSF (θ := G.weight e) hT hconn hσS hσB
  obtain ⟨gs, hpath, hmem⟩ := hl.walk hsp
  exact conn_of_walk_portals hspan hsp hpath hmem hσS
    (fun x => le_trans (hσB x) (le_max_right _ _))

/-! ## 见证 -/

namespace ChildReturnDemo

open GeneralWitness

/-- `GW` 的辐条全部 `≤ 5`（`σW` 的像为 `2,3,1,1`，权重 `5,5,1,1`）。 -/
theorem hB5 : ∀ x : Fin 4, GW.weight (σW x) ≤ 5 := by
  intro x
  fin_cases x <;> simp [σW_0, σW_1, σW_2, σW_3, GW_w1, GW_w2, GW_w3]

/-- **子森林返回路径存在且取自子森林**：`GW` 上取任意子方 MSF `T`，门户连通
（`PortalClaimDemo.demo_portal_premise`）给出 `es ⊆ T` 的提升路径，阈值 `max{1, 5} = 5`。 -/
theorem demo_lift_from_child :
    ∃ T : Finset (Fin 4), IsMSFOf (portalGraph GW σW) ({1, 2, 3} : Finset (Fin 4)) T ∧
      ∃ es : List (Fin 4), (∀ f ∈ es, f ∈ T) ∧
        LiftsLe GW σW ({1, 2, 3} : Finset (Fin 4)) (max (GW.weight (0 : Fin 4)) 5)
          (portal GW σW (GW.src (0 : Fin 4))) es (portal GW σW (GW.dst (0 : Fin 4))) := by
  obtain ⟨T, hT⟩ := childMSF_exists (G := GW) (σ := σW) ({1, 2, 3} : Finset (Fin 4))
  obtain ⟨es, hsub, hl⟩ :=
    liftsLe_of_childMSF (θ := GW.weight (0 : Fin 4)) hT
      PortalClaimDemo.demo_portal_premise stepW.hσS hB5
  exact ⟨T, hT, es, hsub, hl⟩

/-- **子方 MSF 版 Claim 3.6 在 `stepW` 上非空洞**：`F₁ = {1,2,3}` 在阈值 `max{1,5} = 5` 上连通 `0,1`。 -/
theorem demo_claim_childMSF :
    ∃ T : Finset (Fin 4), IsMSFOf (portalGraph GW σW) ({1, 2, 3} : Finset (Fin 4)) T ∧
      Conn GW (belowLe GW ({1, 2, 3} : Finset (Fin 4)) (max (GW.weight (0 : Fin 4)) 5))
        (GW.src (0 : Fin 4)) (GW.dst (0 : Fin 4)) := by
  obtain ⟨T, hT⟩ := childMSF_exists (G := GW) (σ := σW) ({1, 2, 3} : Finset (Fin 4))
  exact ⟨T, hT,
    claim_3_6_childMSF isMSFOf_W.spansBelow hT PortalClaimDemo.demo_portal_premise
      stepW.hspoke stepW.hσS hB5⟩

end ChildReturnDemo

end

end DLMST