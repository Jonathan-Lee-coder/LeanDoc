import DLMST.StepReturnOfForest

/-!
# 第 245 批：`hlift` ⟺ 门户图阈值连通；任意子实例下的返回对

第 244 批在「子实例是森林」的家族里把 `StepData` 的 `hmsf`／`es`／`hlift` 降为导出数据。本批把
其中真正的几何内容**精确化**，并去掉森林性：

* `liftsLe_iff_conn_portal`：在「辐条 ∈ `S`」与「`S` 内每条边两端辐条不重于 `θ`」下，
  **存在提升链 ⟺ 门户图 `G[S≤θ]` 连通两门户**。正向是第 207 批的 `LiftsLe.conn_portal`，
  反向是 `liftsLe_of_childConnW`（门户图 `S` 上 MSF 由 `exists_isMSFOf` 提供）。
  于是 `hlift` 不是额外数据：它等价于「子实例在阈值上连通投影」——正是论文 Claim 3.6 的
  前提。
* `StepData.portal_conn`：任何 `StepData`（加上逐 `S` 辐条界）都迫使门户图在 `w(e)` 上连通。
* `StepData.ofPortalReturn`：**任意**子实例 `S`（不再要求森林）：`hmsf` 取 `G[S]` 的某个 MSF
  （`exists_isMSFOf`；子集性 `F₁ ⊆ S` 把 `hret`／`hsub` 传递过去），`es`／`hlift` 由门户阈值
  连通构造。返回带 `F₁` 的 sigma 包，便于逐边使用。

**第 246 批更正**：本批初版另有 `DriverCall` 层的 `PortalReturn` 打包与两条收尾定理
（`badFor_of_portalReturns`／`card_U_le_number_bound_of_portalReturns`）。第 246 批审计发现该
打包的前提集为假（辐条 ∈ 批次且按 `adm := (· ∉ F)` 选择必逃逸 `F`，与「`S ⊆ F`」冲突；详见
`StepReturnOfForest.lean` 头部与 `DriverReturnAudit.lean`），故已删除。

**边界**：`hproj` 仍是算法义务（B8），`hcons`／`hfroz`／`hret`／`hsub` 是历史/时序事实；门户阈值
连通在真实递归里须由子调用给出（B1 的剩余接线），本批只把接口间的等价写成定理。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **提升链存在 ⟺ 门户图阈值连通。** 两边的辐条/权重条件相同（`hσS`、`hspokeW`）；
正向是 `LiftsLe.conn_portal`，反向在门户图 `S` 的某个 MSF 上应用 `liftsLe_of_childConnW`。 -/
theorem liftsLe_iff_conn_portal {S : Finset E} {σ : V → E} {θ : ℝ} {u v : V}
    (hσS : ∀ x, σ x ∈ S)
    (hspokeW : ∀ f ∈ S, G.weight (σ (G.src f)) ≤ θ ∧ G.weight (σ (G.dst f)) ≤ θ) :
    (∃ es : List E, LiftsLe G σ S θ u es v) ↔
      Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ θ) u v := by
  constructor
  · rintro ⟨es, h⟩
    exact h.conn_portal
  · intro h
    let T := Classical.choose (exists_isMSFOf (G := portalGraph G σ) S)
    have hT : IsMSFOf (portalGraph G σ) S T :=
      Classical.choose_spec (exists_isMSFOf (G := portalGraph G σ) S)
    obtain ⟨es, -, hchain⟩ :=
      liftsLe_of_childConnW (T := T) (θ := θ) hT h hσS hspokeW
    exact ⟨es, hchain⟩

namespace StepData

variable {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-- **返回数据迫使门户连通**：`StepData`（加逐 `S` 辐条界）的 `hlift` 经
`liftsLe_iff_conn_portal` 读成门户图 `G[S≤w(e)]` 上的连通。 -/
theorem portal_conn (D : StepData (G := G) H e F F₁ b r)
    (hspokeW : ∀ f ∈ D.S, G.weight (H.spoke b r (G.src f)) ≤ G.weight e ∧
      G.weight (H.spoke b r (G.dst f)) ≤ G.weight e) :
    Conn (portalGraph G (H.spoke b r)) (D.S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e)) :=
  (liftsLe_iff_conn_portal D.hσS hspokeW).1 ⟨D.es, D.hlift⟩

/-- **任意子实例下的返回对可构造。** 与第 244 批的 `ofForestReturn` 相比去掉森林性：
`hmsf` 取 `G[S]` 的某个 MSF，`es`／`hlift` 由门户阈值连通构造；`F₁ ⊆ S` 把
`hret`／`hsub` 从 `S` 传递到 `F₁`。返回 `⟨F₁, StepData⟩` 的 sigma 包。 -/
noncomputable def ofPortalReturn {t : ℕ} {H : History V E t} {e : E} {F : Finset E}
    {b r : Fin t} (S : Finset E)
    (hcons : H.Consistent (G := G)) (hproj : H.pref e b r = Pref.project)
    (hfroz : ∀ i, H.spoke b i = H.spoke b r)
    (hret : ∀ i, ((r.val + 1 : ℕ) ≤ i.val) → S ⊆ H.forest b i)
    (hsub : S ⊆ F)
    (hspoke : ∀ x, incident G x (H.spoke b r x))
    (hσS : ∀ x, H.spoke b r x ∈ S)
    (hconn : Conn (portalGraph G (H.spoke b r)) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e)))
    (hspokeW : ∀ f ∈ S, G.weight (H.spoke b r (G.src f)) ≤ G.weight e ∧
      G.weight (H.spoke b r (G.dst f)) ≤ G.weight e) :
    Σ F₁ : Finset E, StepData (G := G) H e F F₁ b r := by
  classical
  let F₁ := Classical.choose (exists_isMSFOf (G := G) S)
  have hmsf : IsMSFOf G S F₁ :=
    Classical.choose_spec (exists_isMSFOf (G := G) S)
  have hF₁S : F₁ ⊆ S := hmsf.1.2.1
  let T := Classical.choose (exists_isMSFOf (G := portalGraph G (H.spoke b r)) S)
  have hT : IsMSFOf (portalGraph G (H.spoke b r)) S T :=
    Classical.choose_spec (exists_isMSFOf (G := portalGraph G (H.spoke b r)) S)
  let es := Classical.choose (liftsLe_of_childConnW (T := T) (θ := G.weight e) hT hconn hσS hspokeW)
  have hlift : LiftsLe G (H.spoke b r) S (G.weight e) (portal G (H.spoke b r) (G.src e)) es
      (portal G (H.spoke b r) (G.dst e)) :=
    (Classical.choose_spec
      (liftsLe_of_childConnW (T := T) (θ := G.weight e) hT hconn hσS hspokeW)).2
  exact ⟨F₁,
    { hcons := hcons
      hproj := hproj
      hfroz := hfroz
      hret := fun i hi => hF₁S.trans (hret i hi)
      hsub := hF₁S.trans hsub
      S := S
      es := es
      hmsf := hmsf
      hspoke := hspoke
      hlift := hlift
      hσS := hσS }⟩

end StepData

end DLMST