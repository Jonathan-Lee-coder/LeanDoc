/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# 第 139 批：不动点条件在无自环图上不可满足

第 138 批（`PortalMSF.lean`）给出门户图口径与父图口径 MSF 互相迁移的**充分条件**：`S` 内每条边
两端的门户都是其自身（`agreeOn_portal_of_fixed` → `msfOf_portal_iff_of_fixed`），并给出两个反例
说明一般情形两个方向都不可迁移。

本批把这个充分条件本身钉死：**在无自环图上它永远不成立**。原因是一行定义：门户
`portal G σ v = other G v (σ v) = if src(σ v) = v then dst(σ v) else src(σ v)`。若
`portal G σ v = v`，则要么 `src(σ v) = v` 且 `dst(σ v) = v`（`σ v` 是 `v` 上的自环），要么
`src(σ v) ≠ v` 且 `src(σ v) = v`（矛盾）。于是：

* `portal_ne_self` — 无自环 ⟹ `portal G σ v ≠ v`；
* `fixed_condition_imp_empty` — 无自环且不动点条件成立 ⟹ `S = ∅`；
* `not_fixed_of_loopfree` — 无自环且 `S` 非空 ⟹ 不动点条件不成立；

由此第 138 批的迁移定理在论文设定（无自环实例）里只能以 `S = ∅` 退化形式出现，不能作为把
`StepData.hmsf` 换到门户图口径的手段——正确做法仍是保留父方口径，或另找一致条件。

* `StepData.not_fixed` — 对 `OneStep.StepData` 直接作用：`hσS` 保证 `S ∋ σ(x)` 非空，
  故任何 `StepData` 的 `S` 上都不可能有不动点条件；第 138 批演示图 `GT` 的
  `not_fixed_endpoints` 由此重证（`PortalFixed.not_fixed_endpoints'`），说明它不是见证偶然。

* **非空边界（不是全空）**：循环图（含自环）上条件可满足——`LoopG`（单顶点单自环）上
  `loop_demo_hfix` 成立，`msfOf_portal_iff_of_fixed` 在该图上真正可实例化（`loop_demo_iff`）。
  所以本批的结论精确是「无自环 ⟹ 条件空」，而非「条件永远空」。

结论仍为「可信，未确认」；本批是空真审计的一个补充，不改变 Lemma 3.7 与 B1 的开放状态。
-/

import DLMST.OneStep
import DLMST.PortalMSF

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 门户不是自身（无自环时） -/

/-- **门户只能是自环**：`portal G σ v = v` 迫使辐条 `σ v` 是 `v` 上的自环。 -/
theorem portal_self_of_eq {σ : V → E} {v : V} (h : portal G σ v = v) :
    G.src (σ v) = G.dst (σ v) := by
  by_cases hsrc : G.src (σ v) = v
  · have hd : G.dst (σ v) = v := by
      have h' : portal G σ v = G.dst (σ v) := by
        simp [portal, other, hsrc]
      rw [h'] at h
      exact h
    rw [hsrc, hd]
  · have h' : portal G σ v = G.src (σ v) := by
      simp [portal, other, hsrc]
    rw [h'] at h
    exact absurd h hsrc

/-- **无自环图上门户不是自身。** -/
theorem portal_ne_self {σ : V → E} {v : V} (hloop : ∀ f : E, G.src f ≠ G.dst f) :
    portal G σ v ≠ v :=
  fun h => hloop (σ v) (portal_self_of_eq h)

/-- **无自环图上不动点条件只能以 `S = ∅` 成立。** -/
theorem fixed_condition_imp_empty (hloop : ∀ f : E, G.src f ≠ G.dst f) {σ : V → E}
    {S : Finset E}
    (hfix : ∀ f ∈ S, portal G σ (G.src f) = G.src f ∧ portal G σ (G.dst f) = G.dst f) :
    S = ∅ := by
  by_contra h
  obtain ⟨f, hf⟩ := Finset.ne_empty_iff_nonempty.mp h
  exact portal_ne_self (G := G) (σ := σ) hloop (hfix f hf).1

/-- **无自环且 `S` 非空时，第 138 批迁移定理的前提不成立。** -/
theorem not_fixed_of_loopfree (hloop : ∀ f : E, G.src f ≠ G.dst f) {σ : V → E}
    {S : Finset E} (hS : S.Nonempty) :
    ¬ (∀ f ∈ S, portal G σ (G.src f) = G.src f ∧ portal G σ (G.dst f) = G.dst f) :=
  fun hfix => hS.ne_empty (fixed_condition_imp_empty (G := G) hloop hfix)

/-! ## 对 `StepData` 的直接作用 -/

/-- **任何 `StepData` 的子实例 `S` 上都不可能有不动点条件**（`hσS` 使 `S` 非空）。 -/
theorem StepData.not_fixed {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E}
    {b r : Fin t} (D : StepData (G := G) H e F F₁ b r)
    (hloop : ∀ f : E, G.src f ≠ G.dst f) [Nonempty V] :
    ¬ (∀ f ∈ D.S, portal G (H.spoke b r) (G.src f) = G.src f ∧
        portal G (H.spoke b r) (G.dst f) = G.dst f) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  exact not_fixed_of_loopfree (G := G) (σ := H.spoke b r) hloop ⟨H.spoke b r x, D.hσS x⟩

/-! ## 作用到第 138 批的见证图 -/

namespace PortalFixedDemo

/-- 第 138 批见证图 `GT` 无自环。 -/
theorem GT_loopfree : ∀ f : Fin 4, PortalMSFDemo.GT.src f ≠ PortalMSFDemo.GT.dst f := by
  intro f
  rcases PortalMSFDemo.fin4_cases f with rfl | rfl | rfl | rfl
  · rw [PortalMSFDemo.src0, PortalMSFDemo.dst0]
    decide
  · rw [PortalMSFDemo.src1, PortalMSFDemo.dst1]
    decide
  · rw [PortalMSFDemo.src2, PortalMSFDemo.dst2]
    decide
  · rw [PortalMSFDemo.src3, PortalMSFDemo.dst3]
    decide

/-- `GT` 的每个顶点的门户都不是自身（`σT = (e3,e1,e1)`，门户 `(2,2,1)`）。 -/
theorem GT_portal_ne_self : ∀ v : Fin 3, portal PortalMSFDemo.GT PortalMSFDemo.σT v ≠ v := by
  intro v
  exact portal_ne_self (G := PortalMSFDemo.GT) (σ := PortalMSFDemo.σT) GT_loopfree

/-- 第 138 批的 `not_fixed_endpoints` 由一般阻碍重证：不是见证偶然。 -/
theorem not_fixed_endpoints' :
    ¬ ∀ e ∈ (Finset.univ : Finset (Fin 4)),
        portal PortalMSFDemo.GT PortalMSFDemo.σT (PortalMSFDemo.GT.src e) =
          PortalMSFDemo.GT.src e ∧
        portal PortalMSFDemo.GT PortalMSFDemo.σT (PortalMSFDemo.GT.dst e) =
          PortalMSFDemo.GT.dst e :=
  not_fixed_of_loopfree (G := PortalMSFDemo.GT) GT_loopfree ⟨1, Finset.mem_univ 1⟩

end PortalFixedDemo

/-! ## 边界：允许自环时条件真的可满足 -/

/-- 单顶点单自环的图。 -/
def LoopG : WGraph (Fin 1) (Fin 1) where
  endpoints _ := (0, 0)
  weight _ := 0

theorem loop_hfix :
    ∀ f ∈ (Finset.univ : Finset (Fin 1)),
      portal LoopG (fun _ => (0 : Fin 1)) (LoopG.src f) = LoopG.src f ∧
      portal LoopG (fun _ => (0 : Fin 1)) (LoopG.dst f) = LoopG.dst f := by
  intro f _
  have hf : f = 0 := Subsingleton.elim f 0
  subst hf
  have : portal LoopG (fun _ => (0 : Fin 1)) (0 : Fin 1) = 0 := by
    decide
  exact ⟨this, this⟩

/-- 允许自环时，第 138 批的迁移定理可以真正实例化（`S = univ` 非空）。 -/
theorem loop_demo_iff (T : Finset (Fin 1)) :
    IsMSFOf (portalGraph LoopG (fun _ => (0 : Fin 1))) (Finset.univ : Finset (Fin 1)) T ↔
      IsMSFOf LoopG (Finset.univ : Finset (Fin 1)) T :=
  msfOf_portal_iff_of_fixed (G := LoopG) (σ := fun _ => (0 : Fin 1)) loop_hfix

end DLMST