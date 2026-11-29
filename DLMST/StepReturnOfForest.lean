import DLMST.OneStep
import DLMST.StepPReturn
import DLMST.ChildConnW

/-!
# 第 244 批：森林子实例下的返回对（`hmsf`／`hlift`）由已证引理构造

第 243 批整肃后，过程侧非空真路线只剩第 124 批的 `StepData`（每边一层数据）。它的字段分两类：
槽位/历史事实（`hcons`／`hproj`／`hfroz`／`hret`／`hsub`）与**子调用返回**
（`S`／`es`／`hmsf`／`hlift`／`hspoke`／`hσS`）。后者在一般实例中的存在性即 B1 的历史层缺口。

本批把「子返回」中的 `hmsf`／`es`／`hlift` 从**原生数据**降为**导出数据**，在一个可判定的家族里
（子实例是森林）：若 `S` 是森林，则 `S` 是它自己的 MSF（第 233 批 `IsMSFOf.self_of_forest`），
于是 `hmsf` 免费；`hlift` 由第 207 批 `liftsLe_of_childConnW` 从「门户图在阈值 `w(e)` 上连通」
+「`S` 内每条边两端的辐条不重于 `w(e)`」构造，`es` 落在门户图 `S` 的某个 MSF 里
（`exists_isMSFOf` 保证该 MSF 存在）。辐条关联 `hspoke` 与「辐条 ∈ `S`」`hσS` 仍是数据。

即：`StepData.ofForestReturn` 只需槽位事实 + 几何三条（森林性、门户阈值连通、逐 `S` 辐条界）
即可产出完整 `StepData`。

**第 246 批更正**：本批初版另有 `DriverCall` 层的 `ForestReturn` 打包与两条收尾定理
（`badFor_of_forestReturns`／`card_U_le_number_bound_of_forestReturns`）。第 246 批审计发现该
打包的前提集为假：表历史的辐条必属本轮批次、且按 `adm := (· ∉ F)` 选择（`IsRep` 的第二项），
所以辐条必逃逸调用森林 `F`；而打包同时要求「辐条 ∈ `S`」与「`S ⊆ F`」。该结构因此不可实现，
其上的定理删除，反驳见 `DriverReturnAudit.lean`（`history_spoke_adm`／`no_returnSet`）。

**边界（记账）**：`hproj`（本层动作是 `project`）仍是算法义务（B8：模型的森林是分段 Kruskal，
动作另有定义），`hcons`／`hfroz`／`hret`／`hsub` 是历史/时序事实；森林性 + 门户连通本身在真实
递归里要由子调用保证，这里只是把它与 `StepData` 的接口对接上。一般（非森林）子实例的返回
存在性已在第 245 批给出（`StepData.ofPortalReturn`）。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace StepData

/-- **森林子实例 ⟹ `StepData` 的返回对可构造。** 需要：槽位/历史事实（`hcons`／`hproj`／
`hfroz`／`hret`／`hsub`）、辐条关联与辐条落点（`hspoke`／`hσS`）、以及几何三条——
子实例 `S` 是森林、门户图 `G[S≤w(e)]` 连通 `e` 的两个门户、`S` 内每条边两端的辐条不重于 `w(e)`。
`hmsf` 取 `IsMSFOf.self_of_forest`；`hlift` 的链 `es` 由 `liftsLe_of_childConnW` 给出。 -/
noncomputable def ofForestReturn {t : ℕ} {H : History V E t} {e : E} {F : Finset E}
    {b r : Fin t} (S : Finset E)
    (hcons : H.Consistent (G := G)) (hproj : H.pref e b r = Pref.project)
    (hfroz : ∀ i, H.spoke b i = H.spoke b r)
    (hret : ∀ i, ((r.val + 1 : ℕ) ≤ i.val) → S ⊆ H.forest b i)
    (hsub : S ⊆ F)
    (hspoke : ∀ x, incident G x (H.spoke b r x))
    (hσS : ∀ x, H.spoke b r x ∈ S)
    (hS : IsForest G S)
    (hconn : Conn (portalGraph G (H.spoke b r)) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e)))
    (hspokeW : ∀ f ∈ S, G.weight (H.spoke b r (G.src f)) ≤ G.weight e ∧
      G.weight (H.spoke b r (G.dst f)) ≤ G.weight e) :
    StepData (G := G) H e F S b r := by
  classical
  let T := Classical.choose (exists_isMSFOf (G := portalGraph G (H.spoke b r)) S)
  have hT : IsMSFOf (portalGraph G (H.spoke b r)) S T :=
    Classical.choose_spec (exists_isMSFOf (G := portalGraph G (H.spoke b r)) S)
  let es := Classical.choose (liftsLe_of_childConnW (θ := G.weight e) hT hconn hσS hspokeW)
  have hlift : LiftsLe G (H.spoke b r) S (G.weight e) (portal G (H.spoke b r) (G.src e)) es
      (portal G (H.spoke b r) (G.dst e)) :=
    (Classical.choose_spec (liftsLe_of_childConnW (θ := G.weight e) hT hconn hσS hspokeW)).2
  exact
    { hcons := hcons
      hproj := hproj
      hfroz := hfroz
      hret := hret
      hsub := hsub
      S := S
      es := es
      hmsf := IsMSFOf.self_of_forest hS
      hspoke := hspoke
      hlift := hlift
      hσS := hσS }

end StepData

end DLMST