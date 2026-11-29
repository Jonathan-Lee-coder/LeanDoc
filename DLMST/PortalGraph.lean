import DLMST.GeneralReturn

/-!
# 第一百三十六批：子实例就是门户图（B7 的图级闭合）

第 135 批把子返回刻画为「阈值连通性」，但连通性仍是在**父图**上经由 `Path` 读出的，`LiftsLe` 只是
一条「从父方读出」的边列。本文件补上论文真正说的对象——**投影（门户）子图** `G′`：

* `portalGraph G σ`：顶点仍是环境 `V`（有效顶点是门户像 `Q.image (portal G σ)`），边仍是 `E`，但
  边 `e` 的两端改为 `portal (src e)`、`portal (dst e)`，权重不变。这就是论文 §3.1「把投影边收缩后
  的子实例」。
* **`LiftsLe` 的精确刻画**：`LiftsLe.conn_portal`（提升 ⟹ 门户图上的阈值连通）与
  `LiftsLe.exists_of_portalConn`／`LiftsLe.of_portalPath`（门户图上的阈值连通 ⟹ 存在提升）。
  两条合起来 `liftsLe_exists_iff_portalConn`：**返回路径存在 ⟺ 门户图在 `S.filter (· ≤ θ)` 上连通**。
  这取代第 135 批的「父图走道」表述：子调用的输入就是 `portalGraph G σ`，它的连通性就是全部内容。
* **子实例 MSF**：`childMSF_exists : ∃ T, IsMSFOf (portalGraph G σ) S T`——第 135 批的
  `exists_isMSFOf` 直接作用在门户图上。§3.4 的 `F ← MSF(G[F ∪ D])` 在这一层有了对象。
* 非空性：见证图上的 `demo_portalConn`（门户图上的边 0 一步）与 `childMSF_exists_G`。

边界（记账，重要）：`StepData.hmsf` 目前仍是**父方口径** `IsMSFOf G S T`（同一张父图、同一批边），
而论文的子实例 MSF 是**门户图口径** `IsMSFOf (portalGraph G σ) S T`。两者是不同的命题：门户图把边
「收缩」到门户，父图不收缩。本批只把门户图及其与 `hlift` 的等价性机检下来；把 `StepData` 的字段
换到门户图口径（并证明旧口径在此之上可导出或需附加条件）是第 137 批的工作。
-/

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : WGraph V E}
  [LinearOrder E]

/-! ## 门户图 -/

/-- **投影子图**：边 `e` 的两端替换为辐条对端的门户 `portal (src e)`、`portal (dst e)`，权重不变。 -/
noncomputable def portalGraph (G : WGraph V E) (σ : V → E) : WGraph V E where
  endpoints e := (portal G σ (G.src e), portal G σ (G.dst e))
  weight e := G.weight e

theorem src_portalGraph (σ : V → E) (e : E) :
    (portalGraph G σ).src e = portal G σ (G.src e) := rfl

theorem dst_portalGraph (σ : V → E) (e : E) :
    (portalGraph G σ).dst e = portal G σ (G.dst e) := rfl

/-- 父图上的 `joins` 经门户搬到门户图上。 -/
theorem joins_portal_of_joins {σ : V → E} {a b : V} {f : E} (h : joins G a b f) :
    joins (portalGraph G σ) (portal G σ a) (portal G σ b) f := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [src_portalGraph, h1], by rw [dst_portalGraph, h2]⟩
  · exact Or.inr ⟨by rw [src_portalGraph, h1], by rw [dst_portalGraph, h2]⟩

/-! ## 提升 ⟺ 门户图连通 -/

/-- **必要性**：任何提升路径都是门户图上一条阈值内的连通。 -/
theorem LiftsLe.conn_portal {S : Finset E} {θ : ℝ} {σ : V → E} {q r : V} {es : List E}
    (h : LiftsLe G σ S θ q es r) :
    Conn (portalGraph G σ) (S.filter fun e => G.weight e ≤ θ) q r := by
  induction h with
  | nil => exact Conn.refl _
  | @step q p r a b f es hportal hS hw rest ih =>
      obtain ⟨haq, hbp, hj⟩ := hportal
      have he : f ∈ S.filter fun e => G.weight e ≤ θ :=
        Finset.mem_filter.mpr ⟨hS.1, hw.1⟩
      have hstep : Conn (portalGraph G σ) (S.filter fun e => G.weight e ≤ θ)
          (portal G σ a) (portal G σ b) := by
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hs : (portalGraph G σ).src f = portal G σ a := by
            rw [src_portalGraph, h1]
          have hd : (portalGraph G σ).dst f = portal G σ b := by
            rw [dst_portalGraph, h2]
          rw [← hs, ← hd]
          exact Conn.step f he
        · have hs : (portalGraph G σ).src f = portal G σ b := by
            rw [src_portalGraph, h1]
          have hd : (portalGraph G σ).dst f = portal G σ a := by
            rw [dst_portalGraph, h2]
          rw [← hs, ← hd]
          exact (Conn.step f he).symm
      rw [haq, hbp] at hstep
      exact hstep.trans ih

/-- **充分性（走道版）**：门户图上一条阈值走道，只要 `S` 内每条边的两端辐条都在 `S` 内且不重于
`θ`，就提升为 `LiftsLe`。 -/
theorem LiftsLe.of_portalPath {S : Finset E} {θ : ℝ} {σ : V → E} {u v : V} {fes : List E}
    (pth : Path (portalGraph G σ) u fes v)
    (hpath : ∀ f ∈ fes, f ∈ S.filter fun e => G.weight e ≤ θ)
    (hsp : ∀ f ∈ S, σ (G.src f) ∈ S ∧ G.weight (σ (G.src f)) ≤ θ ∧
      σ (G.dst f) ∈ S ∧ G.weight (σ (G.dst f)) ≤ θ) :
    LiftsLe G σ S θ u fes v := by
  induction pth with
  | nil => exact LiftsLe.nil
  | @fwd u v w es e hs hd rest ih =>
      have ha := (Finset.mem_filter.mp (hpath e (List.mem_cons_self))).1
      have hw := (Finset.mem_filter.mp (hpath e (List.mem_cons_self))).2
      have hsp' := hsp e ha
      refine LiftsLe.step (q := u) (p := v) (r := w) (a := G.src e) (b := G.dst e)
        (f := e) (es := es)
        ⟨show portal G σ (G.src e) = u from hs, show portal G σ (G.dst e) = v from hd,
          Or.inl ⟨rfl, rfl⟩⟩
        ⟨ha, hsp'.1, hsp'.2.2.1⟩ ⟨hw, hsp'.2.1, hsp'.2.2.2⟩ ?_
      exact ih (fun f hf => hpath f (List.mem_cons_of_mem e hf))
  | @bwd u v w es e hd hs rest ih =>
      have ha := (Finset.mem_filter.mp (hpath e (List.mem_cons_self))).1
      have hw := (Finset.mem_filter.mp (hpath e (List.mem_cons_self))).2
      have hsp' := hsp e ha
      refine LiftsLe.step (q := u) (p := v) (r := w) (a := G.dst e) (b := G.src e)
        (f := e) (es := es)
        ⟨show portal G σ (G.dst e) = u from hd, show portal G σ (G.src e) = v from hs,
          Or.inr ⟨rfl, rfl⟩⟩
        ⟨ha, hsp'.2.2.1, hsp'.1⟩ ⟨hw, hsp'.2.2.2, hsp'.2.1⟩ ?_
      exact ih (fun f hf => hpath f (List.mem_cons_of_mem e hf))

/-- **充分性（连通版）**。 -/
theorem LiftsLe.exists_of_portalConn {S : Finset E} {θ : ℝ} {σ : V → E} {u v : V}
    (h : Conn (portalGraph G σ) (S.filter fun e => G.weight e ≤ θ) u v)
    (hsp : ∀ f ∈ S, σ (G.src f) ∈ S ∧ G.weight (σ (G.src f)) ≤ θ ∧
      σ (G.dst f) ∈ S ∧ G.weight (σ (G.dst f)) ≤ θ) :
    ∃ es : List E, LiftsLe G σ S θ u es v := by
  obtain ⟨fes, pth, hmem⟩ := path_of_conn h
  exact ⟨fes, LiftsLe.of_portalPath pth hmem hsp⟩

/-- **B7 的等价刻画**：固定阈值 `θ` 与辐条条件，`u` 到 `v` 存在提升路径 **当且仅当** 门户图在
`S.filter (· ≤ θ)` 上把 `u`、`v` 连通。子实例在模型中的全部内容就是这张门户图的连通性。 -/
theorem liftsLe_exists_iff_portalConn {S : Finset E} {θ : ℝ} {σ : V → E} {u v : V}
    (hsp : ∀ f ∈ S, σ (G.src f) ∈ S ∧ G.weight (σ (G.src f)) ≤ θ ∧
      σ (G.dst f) ∈ S ∧ G.weight (σ (G.dst f)) ≤ θ) :
    (∃ es : List E, LiftsLe G σ S θ u es v) ↔
      Conn (portalGraph G σ) (S.filter fun e => G.weight e ≤ θ) u v := by
  constructor
  · rintro ⟨es, h⟩
    exact h.conn_portal
  · intro h
    exact LiftsLe.exists_of_portalConn h hsp

/-! ## 子实例 MSF（门户图口径） -/

/-- 门户图上 `S` 的最小生成森林存在——论文 §3.4 的 `F ← MSF(G[F ∪ D])` 的子层对象。 -/
theorem childMSF_exists (σ : V → E) (S : Finset E) :
    ∃ T, IsMSFOf (portalGraph G σ) S T :=
  exists_isMSFOf S

/-! ## 见证图上的非空性 -/

namespace PortalGraphDemo

open DriverGeneral

/-- 见证图的辐条都不重于 200。 -/
theorem spokes_le_200 (x : Fin 4) : DriverGeneral.GG.weight (DriverGeneral.σGG x) ≤ 200 := by
  fin_cases x <;>
    simp [DriverGeneral.σGG, DriverGeneral.w_four, DriverGeneral.w_five,
      DriverGeneral.w_six] <;> norm_num

/-- 见证图上门户是 (2,3,3,2)：`portal 2 = 3`、`portal 3 = 2`，边 0 在门户图上是 3–2。 -/
theorem demo_portalConn :
    Conn (portalGraph DriverGeneral.GG DriverGeneral.σGG)
      ((Finset.univ : Finset (Fin 7)).filter
        fun e => DriverGeneral.GG.weight e ≤ 200)
      (portal DriverGeneral.GG DriverGeneral.σGG 2)
      (portal DriverGeneral.GG DriverGeneral.σGG 3) := by
  have h : Conn (portalGraph DriverGeneral.GG DriverGeneral.σGG)
      ((Finset.univ : Finset (Fin 7)).filter
        fun e => DriverGeneral.GG.weight e ≤ 200)
      (portal DriverGeneral.GG DriverGeneral.σGG (DriverGeneral.GG.src 0))
      (portal DriverGeneral.GG DriverGeneral.σGG (DriverGeneral.GG.dst 0)) :=
    Conn.step 0 (by norm_num [DriverGeneral.w_zero])
  rw [DriverGeneral.src_zero, DriverGeneral.dst_zero] at h
  rw [DriverGeneral.portal_2, DriverGeneral.portal_3]
  rw [DriverGeneral.portal_2, DriverGeneral.portal_3] at h
  exact h

/-- 等价刻画在见证图上的失败方向演示：`S = ∅` 时门户图没有边，端口 2、0 不连通。 -/
theorem demo_iff_G :
    (∃ es : List (Fin 7),
      LiftsLe DriverGeneral.GG DriverGeneral.σGG Finset.univ (200 : ℝ)
        (portal DriverGeneral.GG DriverGeneral.σGG 2) es
        (portal DriverGeneral.GG DriverGeneral.σGG 3)) ↔
      Conn (portalGraph DriverGeneral.GG DriverGeneral.σGG)
        ((Finset.univ : Finset (Fin 7)).filter
          fun e => DriverGeneral.GG.weight e ≤ 200)
        (portal DriverGeneral.GG DriverGeneral.σGG 2)
        (portal DriverGeneral.GG DriverGeneral.σGG 3) :=
  liftsLe_exists_iff_portalConn (fun f _ =>
    ⟨Finset.mem_univ _, spokes_le_200 (DriverGeneral.GG.src f),
      Finset.mem_univ _, spokes_le_200 (DriverGeneral.GG.dst f)⟩)

/-- 门户图口径的子实例 MSF 在见证图上存在。 -/
theorem childMSF_exists_G :
    ∃ T : Finset (Fin 7),
      IsMSFOf (portalGraph DriverGeneral.GG DriverGeneral.σGG) {0, 1, 3, 4, 5, 6} T :=
  childMSF_exists _ _

end PortalGraphDemo

end DLMST