import DLMST.ChildCallObj

/-!
# 第三百一十九批：B1(i) 合同的**非空性**与叶子构造（KidAnswerWitness）

第 315 批引入 `KidAnswer`（子调用返回合同）后，缺的第一件事是**见证**：合同若不可满足，
后续的 `badFor_of_kidAnswers` 一路都是空真。本批补上两件：

1. **`KidAnswer.ofForest`**——**叶子构造**：若子实例 `S` 本身是森林，则子方不必递归，
   直接返回 `F₁ = S`（`IsMSFOf.self_of_forest`）；只需再给门户阈值连通与逐 `S` 辐条界
   （这两条正是子方自己的 Claim 3.6 义务）。这是递归产出的基例。
2. **具体见证**（`GparW`：两点两条平行边，权 `0,1`）：取 `e = 1`（权 `1`）、辐条 `σW ≡ 0`
   （权 `0`）、`S = F₁ = {0}`，历史 `HW` 为单轮、辐条常 `0`。机检
   **`kidAnswer_demo : KidAnswer GparW HW 1 (0,0)`**；并证其**非平凡**：
   `demo_portal_ne_W : portal σW 0 ≠ portal σW 1`（门户图上的连接是「`1` 与 `0` 之间的一步」，
   不是 `refl`）。

诚实边界：这只说明合同**可满足**且给出叶子产出的形状。**一般产出**（每个子实例都递归运行、
返回 MSF 并满足门户连通）仍需要真正的递归过程对象（约 300–500 行）；`hproj` 属 B8 的
增广历史问题。B2 其余、义务 4 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false
-- `WGraph.dst` is needed to reduce `other`'s `dst` branch even though the linter
-- only inspects the `src` one.
set_option linter.unusedSimpArgs false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [LinearOrder E] {G : WGraph V E}

namespace KidAnswer

/-- **叶子构造**：森林子实例直接返回自身。`hσ` 把历史在该轮的辐条识别为 `σ`。 -/
def ofForest {t : ℕ} {H : History V E t} {e : E} {p : Fin t × Fin t}
    {S : Finset E} {σ : V → E} (hσ : H.spoke p.1 p.2 = σ)
    (hforest : IsForest G S)
    (hσS : ∀ x, σ x ∈ S)
    (hconn : Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G σ (G.src e)) (portal G σ (G.dst e)))
    (hspokeW : ∀ f ∈ S, G.weight (σ (G.src f)) ≤ G.weight e ∧
      G.weight (σ (G.dst f)) ≤ G.weight e) :
    KidAnswer G H e p where
  S := S
  F₁ := S
  msf := IsMSFOf.self_of_forest hforest
  σS := by
    intro x
    rw [hσ]
    exact hσS x
  conn := by
    rw [hσ]
    exact hconn
  spokeW := by
    intro f hf
    rw [hσ]
    exact hspokeW f hf

end KidAnswer

/-! ## 见证：两点两条平行边 -/

/-- 两点图，两条平行边 `0: 0—1`（权 `0`）、`1: 0—1`（权 `1`）。 -/
def GparW : WGraph (Fin 2) (Fin 2) where
  endpoints _ := (0, 1)
  weight e := if e = 0 then 0 else 1

@[simp] theorem GparW_src (e : Fin 2) : GparW.src e = 0 := by
  simp [WGraph.src, GparW]

@[simp] theorem GparW_dst (e : Fin 2) : GparW.dst e = 1 := by
  simp [WGraph.dst, GparW]

@[simp] theorem GparW_w0 : GparW.weight (0 : Fin 2) = 0 := by simp [GparW]
@[simp] theorem GparW_w1 : GparW.weight (1 : Fin 2) = 1 := by simp [GparW]

/-- 辐条：每个顶点都指边 `0`（权 `0`）。 -/
def σW : Fin 2 → Fin 2 := fun _ => 0

@[simp] theorem portal_W_0 : portal GparW σW (0 : Fin 2) = 1 := by
  simp [portal, other, σW, GparW, WGraph.src, WGraph.dst]

@[simp] theorem portal_W_1 : portal GparW σW (1 : Fin 2) = 0 := by
  simp [portal, other, σW, GparW, WGraph.src, WGraph.dst]

/-- 单点森林 `{0}`。 -/
theorem GparW_forest_single : IsForest GparW ({(0 : Fin 2)} : Finset (Fin 2)) := by
  refine IsForest.add IsForest.empty ?_ ?_
  · rw [GparW_src, GparW_dst]
    decide
  · intro h
    have h01 := conn_empty_eq h
    rw [GparW_src, GparW_dst] at h01
    exact absurd h01 (by decide)

/-- 门户图在阈值 `1` 上连接 `portal 0 = 1` 与 `portal 1 = 0`（边 `0` 一步）。 -/
theorem conn_demo_W :
    Conn (portalGraph GparW σW)
      (({(0 : Fin 2)} : Finset (Fin 2)).filter fun f => GparW.weight f ≤ GparW.weight 1)
      (portal GparW σW (GparW.src 1)) (portal GparW σW (GparW.dst 1)) := by
  have hmem : (0 : Fin 2) ∈
      ({(0 : Fin 2)} : Finset (Fin 2)).filter fun f => GparW.weight f ≤ GparW.weight 1 := by
    simp
  have h := Conn.step (G := portalGraph GparW σW) (0 : Fin 2) hmem
  rwa [src_portalGraph, dst_portalGraph, GparW_src, GparW_dst, portal_W_0,
    portal_W_1] at h

theorem spokeW_demo_W : ∀ f ∈ ({(0 : Fin 2)} : Finset (Fin 2)),
    GparW.weight (σW (GparW.src f)) ≤ GparW.weight 1 ∧
      GparW.weight (σW (GparW.dst f)) ≤ GparW.weight 1 := by
  intro f hf
  rw [Finset.mem_singleton.mp hf]
  simp [σW, GparW]

/-- 单轮历史：辐条常 `σW`、森林全空、动作全 `project`。 -/
def HW : History (Fin 2) (Fin 2) 1 where
  spoke := fun _ _ _ => 0
  forest := fun _ _ => ∅
  pref := fun _ _ _ => Pref.project

/-- **`KidAnswer` 可满足**（`e = 1`、`S = F₁ = {0}`、辐条 `σW`）。 -/
def kidAnswer_demo : KidAnswer GparW HW (1 : Fin 2) ((0, 0) : Fin 1 × Fin 1) :=
  KidAnswer.ofForest (G := GparW) (H := HW) (e := 1) (p := ((0, 0) : Fin 1 × Fin 1))
    (S := ({(0 : Fin 2)} : Finset (Fin 2))) (σ := σW) rfl
    GparW_forest_single (fun _ => Finset.mem_singleton.mpr rfl) conn_demo_W spokeW_demo_W

/-- 见证的实例是单边森林 `{0}`。 -/
theorem kidAnswer_demo_S : (kidAnswer_demo).S = ({(0 : Fin 2)} : Finset (Fin 2)) := rfl

/-- 见证的返回森林就是该森林（叶子不递归）。 -/
theorem kidAnswer_demo_F : (kidAnswer_demo).F₁ = ({(0 : Fin 2)} : Finset (Fin 2)) := rfl

/-- 见证的 MSF 断言就是「森林即自身 MSF」。 -/
theorem kidAnswer_demo_msf : (kidAnswer_demo).msf =
    IsMSFOf.self_of_forest GparW_forest_single := rfl

/-- **非平凡性**：两个门户不同（`1 ≠ 0`），故 `conn_demo_W` 不是 `refl`。 -/
theorem demo_portal_ne_W : portal GparW σW (0 : Fin 2) ≠ portal GparW σW (1 : Fin 2) := by
  simp

end

end DLMST