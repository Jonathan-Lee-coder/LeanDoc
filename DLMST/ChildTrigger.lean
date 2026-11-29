/-
ChildTrigger.lean —— 第 205 批：子证书闭合父边 / 不支持推回子实例

第 202 批把返回路径钉到子森林（`claim_3_6_childMSF`：子方 MSF + 门户图阈值连通
⟹ 父方 `belowLe F₁ (max{w(e), B})` 连通）。本批把这条接口读成论文实际要用的
两个方向：

1. `supported_of_childConn`：若子实例（门户图）在其 MSF 口径下、于阈值 `w(e)`
   上连通 `e` 的两个门户，且**所有辐条都不重于 `e`**（`∀ x, w(σ x) ≤ w(e)`），
   则父边 `e` 就被支持——子证书直接闭合父边（`max{w(e), w(e)} = w(e)`）。

2. `not_childConn_of_unsupp`：其逆否——若父边 `e` 不被支持，则子实例在阈值
   `w(e)` 上**不能**连通它的两个门户。这正是递归的触发条件：父边不支持 ⟹
   子调用必须往下走。

3. `pE_gt_of_unsupp_of_childConn`／`not_childConn_of_unsupp_pE`：把 (1)(2) 换成
   第 200 批 `claim_3_6_of_portalConn` 的前提组合（逐 `S` 辐条界 `hspokeW` 而非
   全局界）：不支持 ⟹ `w(e) < p(e)`；于是「投影有效」（`p(e) ≤ w(e)`）时子实例
   必然不连通——与第 201 批 `pE_gt_of_unsupp_spans` 同一结论，但前提是**门户图
   阈值连通**（论文的「子返回连接」）而不是手工的提升路径 `hlift`。

诚实边界：这三个都是**接口**定理。真实递归里「子证书在阈值上不连通」仍要由
子调用的实际返回证明（未写）；B1 其余、B2、一般 Lemma 3.7 不变。
-/
import DLMST.ChildReturn
import DLMST.PortalClaim
import DLMST.SpanTransport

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

/-! ### 1. 子证书闭合父边 -/

/-- 子方 MSF + 门户图在阈值 `w(e)` 上连通 + 全局辐条界 `w(e)` ⟹ 父边被支持。 -/
theorem supported_of_childConn {S F₁ T : Finset E} {σ : V → E} {e : E}
    (hspan : SpansBelow G S F₁) (hT : IsMSFOf (portalGraph G σ) S T)
    (hconn : Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G σ (G.src e)) (portal G σ (G.dst e)))
    (hsp : ∀ x, incident G x (σ x)) (hσS : ∀ x, σ x ∈ S)
    (hσB : ∀ x, G.weight (σ x) ≤ G.weight e) :
    supported G F₁ e := by
  have h := claim_3_6_childMSF hspan hT hconn hsp hσS hσB
  rwa [max_self] at h

/-- **递归触发**：父边不被支持 ⟹ 子实例在阈值 `w(e)` 上不连通它的两个门户。 -/
theorem not_childConn_of_unsupp {S F₁ T : Finset E} {σ : V → E} {e : E}
    (hspan : SpansBelow G S F₁) (hT : IsMSFOf (portalGraph G σ) S T)
    (hsp : ∀ x, incident G x (σ x)) (hσS : ∀ x, σ x ∈ S)
    (hσB : ∀ x, G.weight (σ x) ≤ G.weight e)
    (hnot : ¬ supported G F₁ e) :
    ¬ Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G σ (G.src e)) (portal G σ (G.dst e)) :=
  fun hconn => hnot (supported_of_childConn hspan hT hconn hsp hσS hσB)

/-! ### 2. 逐 `S` 辐条界的版本 -/

/-- 门户图阈值连通 + 逐 `S` 辐条界 + 不支持 ⟹ `w(e) < p(e)`（投影必然无效）。 -/
theorem pE_gt_of_unsupp_of_childConn {S F₁ : Finset E} {σ : V → E} {e : E}
    (hT : IsMSFOf G S F₁) (hsp : ∀ x, incident G x (σ x))
    (hconn : Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G σ (G.src e)) (portal G σ (G.dst e)))
    (hσS : ∀ x, σ x ∈ S)
    (hspokeW : ∀ f ∈ S, G.weight (σ (G.src f)) ≤ G.weight e ∧
      G.weight (σ (G.dst f)) ≤ G.weight e)
    (hnot : ¬ supported G F₁ e) :
    G.weight e < pE G σ e := by
  refine lt_of_not_ge fun hp => hnot ?_
  have h := claim_3_6_of_portalConn hT hsp hconn hσS hspokeW
  rwa [max_eq_left hp] at h

/-- 投影有效（`p(e) ≤ w(e)`）+ 不支持 ⟹ 子实例在阈值 `w(e)` 上不连通两个门户。 -/
theorem not_childConn_of_unsupp_pE {S F₁ : Finset E} {σ : V → E} {e : E}
    (hT : IsMSFOf G S F₁) (hsp : ∀ x, incident G x (σ x))
    (hσS : ∀ x, σ x ∈ S)
    (hspokeW : ∀ f ∈ S, G.weight (σ (G.src f)) ≤ G.weight e ∧
      G.weight (σ (G.dst f)) ≤ G.weight e)
    (hp : pE G σ e ≤ G.weight e) (hnot : ¬ supported G F₁ e) :
    ¬ Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G σ (G.src e)) (portal G σ (G.dst e)) :=
  fun hconn =>
    (pE_gt_of_unsupp_of_childConn hT hsp hconn hσS hspokeW hnot).not_ge hp

end

end DLMST