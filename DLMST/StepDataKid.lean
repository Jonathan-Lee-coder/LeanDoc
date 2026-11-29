import DLMST.ChildCallObj
import DLMST.StepReturnPortal

/-!
# 第三百二十九批：`KidAnswer` ⟷ `StepData` 的双向对接（消费子方**实际**返回的 `F₁`）

第三百一十五批的 `KidAnswer` 是子调用的返回合同（`S`／`F₁`／`msf`／`σS`／`conn`／`spokeW`），
第 245 批的 `StepData.ofPortalReturn` 却用 `exists_isMSFOf` **重新挑选**一个 `F₁`——对父方要传播的
`hret`／`hsub` 而言，必须是子方**实际返回**的 `F₁`，不能另选。本批补上两侧的精确对接：

* **`StepData.ofKidAnswer`**：以子合同 `K` 为数据的 `StepData`，`F₁ := K.F₁`、`hmsf := K.msf`、
  `σS := K.σS`；`es`／`hlift` 由 `K.conn`（门户阈值连通）经 `liftsLe_of_childConnW` 构造
  （门户图 `S` 的 MSF 仍由 `exists_isMSFOf` 存在性导出，不是数据）。槽位/历史事实
  （`hcons`／`hproj`／`hfroz`）与父方检查（`hret`／`hsub`，现在是对**子方返回**的 `K.F₁`）仍是前提。
* **`KidAnswer.ofStepData`**：反向——任何 `StepData`（加逐 `S` 辐条界）都给出同一 `F₁` 上的
  `KidAnswer`：`conn` 由第 245 批 `StepData.portal_conn` 从 `hlift` 读出。
* 两个方向都不再挑选森林，故 `KidAnswer` 与 `StepData` 在「同一条返回边集」上**互相编码**。

**诚实边界**：本批只做接口对接。子合同的**产出**（递归运行并返回满足合同的对象）仍是 B1(i) 的
剩余缺口；`hproj` 仍是 B8 的算法义务；`hcons`／`hfroz`／`hret`／`hsub` 是历史/时序事实。
义务 4 按用户指示排除；B3 维持废除/驳斥。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace StepData

variable {t : ℕ} {H : History V E t} {e : E} {F : Finset E} {b r : Fin t}

/-- **父步消费子方实际返回**：`KidAnswer` 的 `F₁`／`msf`／`σS` 原样装进 `StepData`；`es`／`hlift`
由子合同的 `conn`（门户阈值连通）与 `spokeW` 经 `liftsLe_of_childConnW` 构造。 -/
noncomputable def ofKidAnswer (K : KidAnswer G H e (b, r))
    (hcons : H.Consistent (G := G)) (hproj : H.pref e b r = Pref.project)
    (hfroz : ∀ i, H.spoke b i = H.spoke b r)
    (hret : ∀ i, ((r.val + 1 : ℕ) ≤ i.val) → K.F₁ ⊆ H.forest b i)
    (hsub : K.F₁ ⊆ F)
    (hspoke : ∀ x, incident G x (H.spoke b r x)) :
    StepData (G := G) H e F K.F₁ b r := by
  classical
  let T := Classical.choose (exists_isMSFOf (G := portalGraph G (H.spoke b r)) K.S)
  have hT : IsMSFOf (portalGraph G (H.spoke b r)) K.S T :=
    Classical.choose_spec (exists_isMSFOf (G := portalGraph G (H.spoke b r)) K.S)
  let es := Classical.choose (liftsLe_of_childConnW (θ := G.weight e) hT K.conn K.σS K.spokeW)
  have hlift : LiftsLe G (H.spoke b r) K.S (G.weight e)
      (portal G (H.spoke b r) (G.src e)) es (portal G (H.spoke b r) (G.dst e)) :=
    (Classical.choose_spec
      (liftsLe_of_childConnW (θ := G.weight e) hT K.conn K.σS K.spokeW)).2
  exact
    { hcons := hcons
      hproj := hproj
      hfroz := hfroz
      hret := hret
      hsub := hsub
      S := K.S
      es := es
      hmsf := K.msf
      hspoke := hspoke
      hlift := hlift
      hσS := K.σS }

end StepData

namespace KidAnswer

variable {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-- **反向提取**：`StepData`（加逐 `S` 辐条界）给出同一 `F₁` 上的 `KidAnswer`；门户阈值连通
由 `StepData.portal_conn` 从 `hlift` 读出。 -/
noncomputable def ofStepData (D : StepData (G := G) H e F F₁ b r)
    (hspokeW : ∀ f ∈ D.S, G.weight (H.spoke b r (G.src f)) ≤ G.weight e ∧
      G.weight (H.spoke b r (G.dst f)) ≤ G.weight e) :
    KidAnswer G H e (b, r) where
  S := D.S
  F₁ := F₁
  msf := D.hmsf
  σS := D.hσS
  conn := D.portal_conn hspokeW
  spokeW := hspokeW

/-- **双向对接的耦合检查**：从 `KidAnswer` 出发经 `ofKidAnswer`／`ofStepData` 回来，`S`／`F₁`／`msf`
全部保持（`es` 可能不同——它是重新选择的见证，不在合同里）。 -/
theorem ofStepData_ofKidAnswer_S (K : KidAnswer G H e (b, r))
    (hcons : H.Consistent (G := G)) (hproj : H.pref e b r = Pref.project)
    (hfroz : ∀ i, H.spoke b i = H.spoke b r)
    (hret : ∀ i, ((r.val + 1 : ℕ) ≤ i.val) → K.F₁ ⊆ H.forest b i)
    (hsub : K.F₁ ⊆ F) (hspoke : ∀ x, incident G x (H.spoke b r x)) :
    (KidAnswer.ofStepData (StepData.ofKidAnswer K hcons hproj hfroz hret hsub hspoke)
      K.spokeW).F₁ = K.F₁ := rfl

theorem ofStepData_ofKidAnswer_msf (K : KidAnswer G H e (b, r))
    (hcons : H.Consistent (G := G)) (hproj : H.pref e b r = Pref.project)
    (hfroz : ∀ i, H.spoke b i = H.spoke b r)
    (hret : ∀ i, ((r.val + 1 : ℕ) ≤ i.val) → K.F₁ ⊆ H.forest b i)
    (hsub : K.F₁ ⊆ F) (hspoke : ∀ x, incident G x (H.spoke b r x)) :
    (KidAnswer.ofStepData (StepData.ofKidAnswer K hcons hproj hfroz hret hsub hspoke)
      K.spokeW).msf = K.msf := rfl

end KidAnswer

end DLMST