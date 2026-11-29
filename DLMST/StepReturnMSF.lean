import DLMST.StepReturnPortal
import DLMST.DriverReturnAudit

/-!
# 第 247 批：修正后的返回接口——只把**返回的 MSF** 放进 `F`

第 246 批证明：驱动层打包不能要求「子实例 `S ⊆ F`」，因为辐条属于 `S` 却必逃逸 `F`。
本批给出可满足的替代接口，回到 `StepData` 原本的分工：

* `S` 只负责装辐条（`hσS`）与门户连通（`hconn`），**不**要求落在 `F`；
* 进入 `F` 与后续森林的是子调用返回的 MSF `F₁`（`hmsf : IsMSFOf G S F₁`），
  只需要 `F₁ ⊆ F`（`hsub`）与 `F₁ ⊆` 后续森林（`hret`）。

在 `StepData` 层：`StepData.ofPortalMSF`——`hmsf` 直接给出，`es`／`hlift` 仍由
`liftsLe_of_childConnW` 从门户阈值连通构造。它严格强于第 244 批（不要求 `S` 是森林）
与第 245 批（不要求 `S ⊆ F`）的构造器在**前提形式**上的限制，但不与之重复：
`ofPortalReturn`／`ofForestReturn` 从 `S` 的 `ret`／`sub` 出发，本批从 `F₁` 的 `ret`／`sub` 出发。

在驱动层：`DriverCall.PortalStep` 是修正后的每边打包（`S`／`F₁`／`hmsf`／`F₁` 的
`ret`／`sub`／`σS`／`conn`／`spokeW`／`proj`，其余历史字段导出），并证明它**不会**重现
第 246 批的矛盾：`F₁ ⊆ F` 与辐条逃逸 `F` 相容——`F₁` 里根本没有本轮辐条
（`spoke_not_mem_of_sub`）。`badFor_of_portalSteps`／
`card_U_le_number_bound_of_portalSteps` 为与第 244／245 批同形的收尾。

**边界**：`F₁` 进入「后续森林」在纯表历史里仍不成立（第 130／131 批），真实接线属于
B1 的增广史；本批把前提放回到 `F₁` 上，使打包**可满足**，增广史本身仍未写。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace StepData

variable {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-- **修正后的构造器**：`hmsf` 直接给出（不要求 `S` 是森林），`F₁` 的 `hret`／`hsub`
直接给出（不要求 `S ⊆ F`）；`es`／`hlift` 由门户阈值连通 + 逐 `S` 辐条界构造。 -/
noncomputable def ofPortalMSF (S : Finset E)
    (hcons : H.Consistent (G := G)) (hproj : H.pref e b r = Pref.project)
    (hfroz : ∀ i, H.spoke b i = H.spoke b r)
    (hret : ∀ i, ((r.val + 1 : ℕ) ≤ i.val) → F₁ ⊆ H.forest b i)
    (hsub : F₁ ⊆ F)
    (hspoke : ∀ x, incident G x (H.spoke b r x))
    (hmsf : IsMSFOf G S F₁)
    (hσS : ∀ x, H.spoke b r x ∈ S)
    (hconn : Conn (portalGraph G (H.spoke b r)) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e)))
    (hspokeW : ∀ f ∈ S, G.weight (H.spoke b r (G.src f)) ≤ G.weight e ∧
      G.weight (H.spoke b r (G.dst f)) ≤ G.weight e) :
    StepData (G := G) H e F F₁ b r := by
  classical
  let T := Classical.choose (exists_isMSFOf (G := portalGraph G (H.spoke b r)) S)
  have hT : IsMSFOf (portalGraph G (H.spoke b r)) S T :=
    Classical.choose_spec (exists_isMSFOf (G := portalGraph G (H.spoke b r)) S)
  let es := Classical.choose (liftsLe_of_childConnW (T := T) (θ := G.weight e) hT hconn hσS hspokeW)
  have hlift : LiftsLe G (H.spoke b r) S (G.weight e) (portal G (H.spoke b r) (G.src e)) es
      (portal G (H.spoke b r) (G.dst e)) :=
    (Classical.choose_spec
      (liftsLe_of_childConnW (T := T) (θ := G.weight e) hT hconn hσS hspokeW)).2
  exact
    { hcons := hcons
      hproj := hproj
      hfroz := hfroz
      hret := hret
      hsub := hsub
      S := S
      es := es
      hmsf := hmsf
      hspoke := hspoke
      hlift := hlift
      hσS := hσS }

end StepData

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **修正后的每边返回打包**：子实例 `S` 装辐条并提供门户连通；返回的 MSF `F₁` 是进入
调用森林与后续轮次的那个集合（`F₁ ⊆ F` 与 `S` 无关）。 -/
structure PortalStep (R : DriverCall G P E₀ t) (e : E) where
  S : Finset E
  F₁ : Finset E
  proj : R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project
  froz : ∀ i, R.history.spoke (R.sched e).1 i =
    R.history.spoke (R.sched e).1 (R.sched e).2
  ret : ∀ i, (((R.sched e).2).val + 1 : ℕ) ≤ i.val →
    F₁ ⊆ R.history.forest (R.sched e).1 i
  sub : F₁ ⊆ R.roundData.F
  σS : ∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S
  msf : IsMSFOf G S F₁
  conn : Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
    (S.filter fun f => G.weight f ≤ G.weight e)
    (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
    (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))
  spokeW : ∀ f ∈ S,
    G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e

/-- 修正后的打包不重现第 246 批的矛盾：`F₁ ⊆ F` 里没有本轮的辐条。 -/
theorem spoke_not_mem_of_sub (R : DriverCall G P E₀ t) (b i : Fin t) (v : V)
    {F₁ : Finset E} (h : F₁ ⊆ R.roundData.F) :
    R.history.spoke b i v ∉ F₁ :=
  fun hmem => history_spoke_adm R b i v (h hmem)

/-- 每边修正打包产出 `StepData`（`hcons`／`hfroz`／`hspoke` 由驱动层导出）。 -/
noncomputable def PortalStep.toStepData {e : E} (D : PortalStep (G := G) R e) :
    StepData (G := G) R.history e R.roundData.F D.F₁ (R.sched e).1 (R.sched e).2 :=
  StepData.ofPortalMSF (G := G) (F₁ := D.F₁) D.S
    R.history_consistent D.proj D.froz
    D.ret D.sub
    (fun x => R.history_spoke_incident (R.sched e).1 (R.sched e).2 x)
    D.msf D.σS D.conn D.spokeW

/-- **每边修正打包 ⟹ 每边句子。** -/
theorem badFor_of_portalSteps (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.history.badFor e (R.sched e) :=
  badFor_of_stepsOn R (fun e => (D e).F₁) (fun e _ => (D e).toStepData)

/-- **§3.5 的逐调用界，修正接口版**：前提里不再出现「子实例 ⊆ 调用森林」。 -/
theorem card_U_le_number_bound_of_portalSteps (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card) (ht : 2 ≤ t)
    (hgood : ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_steps R (fun e => (D e).F₁) (fun e _ => (D e).toStepData)
    e₀ hB hP0 ht hgood

end DriverCall

end DLMST