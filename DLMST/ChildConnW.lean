/-
ChildConnW.lean —— 第 207 批：从子证书构造提升链（`StepData.hlift` 不再是原生数据）

第 205 批把子证书读成两条接口（`supported_of_childConn` / `not_childConn_of_unsupp`），
但它们有两个代价：

1. `supported_of_childConn` 用**全局**辐条界 `∀ x, w(σ x) ≤ w(e)`（来自 `claim_3_6_childMSF`
   的 `max{w(e), B}`），而论文只需要「路径上的辐条不重于 `e`」（Claim 3.5）；
2. 两条接口只给出「存在提升路径」，没有指出这条链落在**子方 MSF** 内；而
   `StepData.hlift` 是 `LiftsLe G σ S (w e) … es …` 的**具体列表** `es`，Lemma 3.7
   的证明要的正是「返回的子森林边都可行」（`es ⊆ T`）。

本批补上：

* `liftsLe_of_childConnW`：子方 MSF `T` + 门户图在阈值 `θ` 上连通 + 逐 `S` 辐条界
  `hspokeW` ⟹ `∃ es ⊆ T, LiftsLe G σ S θ … es …`。取 `θ = w(e)` 时，这条 `es`
  就是 `StepData.hlift` 的候选——**提升链由子证书构造出来，不再是原生假设**。
* `claim_3_6_childConnW`：Claim 3.6 的 `SpansBelow` 版本（父方只要求「阈值跨度」，
  不要求父方 `IsMSFOf`），链条从上面的子证书导出。
* `supported_of_childConnW`：投影有效（`p(e) ≤ w(e)`）+ 子证书 ⟹ 父边被支持；
  与第 205 批的区别只在辐条界：逐 `S` 取代全局。
* `not_childConn_of_unsuppW`：逆否，与第 205 批 `not_childConn_of_unsupp_pE` 同结论，
  但前提换成 `SpansBelow`，且子方 MSF 显式出现。

诚实边界：这仍是**接口**层面的推进——「子实例在阈值上连通/不连通」本身在这些定理里
是前提；真实递归（子调用实际返回什么、如何接到父方 `StepData` 的其余字段）未写，
B1 其余、B2、一般 Lemma 3.7 不变。演示见 `ChildConnWDemo.lean`（正例：门户连通 ⟹
父边支持；反例：不支持 ⟹ 门户不连通，复用第 206 批 `GLoop`）。
-/
import DLMST.ChildTrigger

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

/-! ### 1. 提升链落在子方 MSF 内 -/

/-- **子证书 ⟹ `∃ es ⊆ T, LiftsLe`（阈值 `θ`，逐 `S` 辐条界）**：
`T` 是门户图 `G[S]` 的 MSF，门户在阈值 `θ` 上连通（`S.filter (· ≤ θ)`），
且 `S` 内每条边的两端辐条都不重于 `θ`。则存在一条提升链 `es`，其边全部落在
`T` 内——取 `θ = w(e)` 时它就是 `StepData.hlift` 的具体列表。 -/
theorem liftsLe_of_childConnW {S T : Finset E} {σ : V → E} {θ : ℝ} {u v : V}
    (hT : IsMSFOf (portalGraph G σ) S T)
    (hconn : Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ θ) u v)
    (hσS : ∀ x, σ x ∈ S)
    (hspokeW : ∀ f ∈ S, G.weight (σ (G.src f)) ≤ θ ∧ G.weight (σ (G.dst f)) ≤ θ) :
    ∃ es : List E, (∀ f ∈ es, f ∈ T) ∧ LiftsLe G σ S θ u es v := by
  have hTS : T ⊆ S := hT.1.2.1
  obtain ⟨fes, pth, hmem⟩ := path_of_conn (IsMSFOf.below_span hT hconn)
  refine ⟨fes, ?_, ?_⟩
  · intro f hf
    exact (Finset.mem_filter.mp (hmem f hf)).1
  · refine LiftsLe.of_portalPath pth ?_ ?_
    · intro f hf
      have h1 := Finset.mem_filter.mp (hmem f hf)
      exact Finset.mem_filter.mpr ⟨hTS h1.1, h1.2⟩
    · intro f hf
      obtain ⟨h1, h2⟩ := hspokeW f hf
      exact ⟨hσS _, h1, hσS _, h2⟩

/-! ### 2. Claim 3.6 的 `SpansBelow` 版（父方 MSF 放宽为阈值跨度） -/

/-- **子证书 ⟹ 父方连通（阈值 `max{w(e), p(e)}`）**：父方只需 `SpansBelow G S F₁`
（第 205 批要求父方 `IsMSFOf G S F₁`；`IsMSFOf.spansBelow` 仍是它的来源之一，
但 `F₁ = S` 这样的平凡见证也够用）。 -/
theorem claim_3_6_childConnW {S F₁ T : Finset E} {σ : V → E} {e : E}
    (hspan : SpansBelow G S F₁) (hT : IsMSFOf (portalGraph G σ) S T)
    (hconn : Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G σ (G.src e)) (portal G σ (G.dst e)))
    (hsp : ∀ x, incident G x (σ x)) (hσS : ∀ x, σ x ∈ S)
    (hspokeW : ∀ f ∈ S, G.weight (σ (G.src f)) ≤ G.weight e ∧
      G.weight (σ (G.dst f)) ≤ G.weight e) :
    Conn G (belowLe G F₁ (max (G.weight e) (pE G σ e))) (G.src e) (G.dst e) := by
  obtain ⟨es, -, hchain⟩ :=
    liftsLe_of_childConnW (θ := G.weight e) hT hconn hσS hspokeW
  exact conn_of_lift_spans hspan hsp hchain hσS

/-! ### 3. 投影有效时的两个方向 -/

/-- **子证书闭合父边（逐 `S` 辐条界版）**：投影有效（`p(e) ≤ w(e)`）+ 子方 MSF +
门户阈值连通 ⟹ 父边被支持。辐条界只要求对 `S` 内的边成立（第 205 批 `supported_of_childConn`
要求全局 `∀ x, w(σ x) ≤ w(e)`）。 -/
theorem supported_of_childConnW {S F₁ T : Finset E} {σ : V → E} {e : E}
    (hspan : SpansBelow G S F₁) (hT : IsMSFOf (portalGraph G σ) S T)
    (hconn : Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G σ (G.src e)) (portal G σ (G.dst e)))
    (hsp : ∀ x, incident G x (σ x)) (hσS : ∀ x, σ x ∈ S)
    (hspokeW : ∀ f ∈ S, G.weight (σ (G.src f)) ≤ G.weight e ∧
      G.weight (σ (G.dst f)) ≤ G.weight e)
    (hp : pE G σ e ≤ G.weight e) :
    supported G F₁ e := by
  show Conn G (belowLe G F₁ (G.weight e)) (G.src e) (G.dst e)
  have h := claim_3_6_childConnW hspan hT hconn hsp hσS hspokeW
  rwa [max_eq_left hp] at h

/-- **递归触发（`SpansBelow` 版）**：父边不被支持 + 投影有效 ⟹ 子实例在阈值 `w(e)`
上不连通它的两个门户。 -/
theorem not_childConn_of_unsuppW {S F₁ T : Finset E} {σ : V → E} {e : E}
    (hspan : SpansBelow G S F₁) (hT : IsMSFOf (portalGraph G σ) S T)
    (hsp : ∀ x, incident G x (σ x)) (hσS : ∀ x, σ x ∈ S)
    (hspokeW : ∀ f ∈ S, G.weight (σ (G.src f)) ≤ G.weight e ∧
      G.weight (σ (G.dst f)) ≤ G.weight e)
    (hp : pE G σ e ≤ G.weight e) (hnot : ¬ supported G F₁ e) :
    ¬ Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G σ (G.src e)) (portal G σ (G.dst e)) :=
  fun hconn => hnot (supported_of_childConnW hspan hT hconn hsp hσS hspokeW hp)

end

end DLMST