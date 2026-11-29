/-
# 第二百零一批：`SpansBelow` 的传递与「不支持 ⟹ `w(e) < p(e)`」的弱前提版（SpanTransport）

第 200 批把 Claim 3.6 的前提缩到 `SpansBelow`。本批补两件事：

* **`SpansBelow` 的代数**：`refl`、`trans`、`spansBelow_iff_of_subset`（`T ⊆ S` 时
  `SpansBelow G S T` ⟺ 每个阈值上两侧连通完全一致——反向由 `belowLe` 的单调性给出）；
* **驱动级结论的前提弱化**：`supported_of_pE_le_spans`（轻投影 `p(e) ≤ w(e)` + 门户侧数据 ⟹
  `e` 被支持）与 **`pE_gt_of_unsupp_spans`**（不支持 ⟹ `w(e) < p(e)`，第 133 批
  `StepData.pE_gt_of_unsupp` 的 `SpansBelow` 版本）——即一般分支的必要条件不需要 `hmsf` 的
  森林性／最小性，只需「逐阈值重放连通」。
* 见证：`demo_pE_gt` 在 `GeneralWitness.stepW` 上非空洞地给出 `w(0) = 1 < pE = 5`。

**更正（记账）**：第 200 批的边界注写「门户图 MSF 不能替换 `SpansBelow`……反例未机检」，
实为第 138 批 `PortalMSF.lean` 已机检两方向反例（`portal_msf_not_parent`／
`parent_msf_not_portal`）；本批在 `PortalClaim.lean` 的文档注与项目记录中一并订正。
B1 其余部分、B2、一般 Lemma 3.7 不变。
-/
import DLMST.PortalClaim
import DLMST.KruskalBelow

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : WGraph V E} [LinearOrder E]

/-- `SpansBelow` 自反。 -/
theorem SpansBelow.refl (S : Finset E) : SpansBelow G S S :=
  fun _ _ _ h => h

/-- `SpansBelow` 传递。 -/
theorem SpansBelow.trans {S T U : Finset E} (h1 : SpansBelow G S T) (h2 : SpansBelow G T U) :
    SpansBelow G S U :=
  fun θ _ _ h => h2 θ (h1 θ h)

/-- **子集情形的等价形态**：`T ⊆ S` 时，`SpansBelow G S T` 等价于「每个阈值上 `belowLe` 的
连通关系相同」——反向（`S` 侧回到 `T` 侧不需要，`T` 侧到 `S` 侧）由 `belowLe` 单调性给出。 -/
theorem spansBelow_iff_of_subset {S T : Finset E} (hTS : T ⊆ S) :
    SpansBelow G S T ↔
      ∀ (θ : ℝ) (u v : V), Conn G (belowLe G S θ) u v ↔ Conn G (belowLe G T θ) u v := by
  constructor
  · intro h θ u v
    exact ⟨h θ, fun hT => belowLe_conn_mono hTS hT⟩
  · intro h θ u v hS
    exact (h θ u v).1 hS

/-- **轻投影的直接支持，前提只到 `SpansBelow`**：`p(e) ≤ w(e)` 时 Claim 3.6 的
`max{w(e), p(e)}` 化为 `w(e)`，`hspan` 把父图的阈值连通搬进 `F₁`。 -/
theorem supported_of_pE_le_spans {S F₁ : Finset E} {σ : V → E} {e : E} {es : List E}
    (hspan : SpansBelow G S F₁) (hsp : ∀ x, incident G x (σ x))
    (hchain : LiftsLe G σ S (G.weight e) (portal G σ (G.src e)) es (portal G σ (G.dst e)))
    (hσS : ∀ x, σ x ∈ S) (hp : pE G σ e ≤ G.weight e) :
    supported G F₁ e := by
  have hconn := claim_3_6_spans hspan hsp hchain hσS
  rw [max_eq_left hp] at hconn
  exact hconn

/-- **不支持的边被迫进入一般分支，前提只到 `SpansBelow`**：`w(e) < p(e)`。 -/
theorem pE_gt_of_unsupp_spans {S F₁ : Finset E} {σ : V → E} {e : E} {es : List E}
    (hspan : SpansBelow G S F₁) (hsp : ∀ x, incident G x (σ x))
    (hchain : LiftsLe G σ S (G.weight e) (portal G σ (G.src e)) es (portal G σ (G.dst e)))
    (hσS : ∀ x, σ x ∈ S) (hnot : ¬ supported G F₁ e) :
    G.weight e < pE G σ e :=
  lt_of_not_ge fun hp => hnot (supported_of_pE_le_spans hspan hsp hchain hσS hp)

/-! ## 见证 -/

namespace SpanTransportDemo

open GeneralWitness

/-- `stepW` 的 `hmsf` 打包成 `SpansBelow`。 -/
theorem demo_stepW_spans :
    SpansBelow GW ({1, 2, 3} : Finset (Fin 4)) ({1, 2, 3} : Finset (Fin 4)) :=
  isMSFOf_W.spansBelow

/-- **弱前提链在见证上非空洞**：边 `0` 不被支持（第 133 批 `stepW_not_supported`），于是
`w(0) = 1 < pE = 5`。 -/
theorem demo_pE_gt : GW.weight (0 : Fin 4) < pE GW σW 0 :=
  pE_gt_of_unsupp_spans isMSFOf_W.spansBelow stepW.hspoke stepW.hlift stepW.hσS
    stepW_not_supported

end SpanTransportDemo

end

end DLMST