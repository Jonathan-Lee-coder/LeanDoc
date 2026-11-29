/-
StepPPin.lean —— 第 235 批：返回集钉死的一般判据（StepPPin）

230 批在 GZ 上手工机检了「满足 `hFs` 的 `StepDataP` 必 `C = {e0}`」。本批把这一现象提炼成
与实例无关的判据：

* `StepDataP.portals_eq_of_C_eq_empty`：`C = ∅` 时 `hconn` 在空森林上只剩自反，门户相撞；
* `StepDataP.C_nonempty_of_portals_ne`：门户相异 ⟹ 返回集非空；
* **`StepDataP.C_eq_singleton_of_unique`**：若辐条可行集是单点（每个 `StepSpokeOK` 的边都等于
  `f₀`）且门户相异，则 `D.C = {f₀}`——返回集被辐条数据钉死；
* GZ：`GZ_spoke_unique`（`∈ FZ` 的辐条只对应 `e0`），`demoZ_C_eq_of_spoke_unique` 用一般判据
  重证 230 批的钉死；
* GY：`GY_spoke_not_unique`（`e1`、`e2` 同时辐条合格）——钉死不成立；
* `pin_sharp`：两图对照——GZ 上任何 `hFs` 见证都被钉死，GY 上辐条集不是单点。

结论：230 批的「钉死」不是 GZ 的偶然，而是「辐条可行集唯一」这一结构条件；GY 只把 `e3`
权重调整就让可行集包含 `e1`/`e2`，钉死随之失效。B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPCatalog

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-- 辐条合格：`f` 的两端辐条都在 `F₁` 内且不重于 `max (w e) (pE e)`。 -/
def StepSpokeOK (f : E) : Prop :=
  H.spoke b r (G.src f) ∈ F₁ ∧
  G.weight (H.spoke b r (G.src f)) ≤ max (G.weight e) (pE G (H.spoke b r) e) ∧
  H.spoke b r (G.dst f) ∈ F₁ ∧
  G.weight (H.spoke b r (G.dst f)) ≤ max (G.weight e) (pE G (H.spoke b r) e)

namespace StepDataP

/-- 返回集成员的辐条一定合格（`hCσ` 的逐字重述）。 -/
theorem stepSpokeOK_of_mem_C (D : StepDataP (G := G) H e F F₁ b r) {f : E}
    (hf : f ∈ D.C) : StepSpokeOK (G := G) (H := H) (e := e) (F₁ := F₁) (b := b) (r := r) f :=
  D.hCσ f hf

/-- **空返回集 ⟹ 门户相撞**：`hconn` 在空森林上只剩自反。 -/
theorem portals_eq_of_C_eq_empty (D : StepDataP (G := G) H e F F₁ b r) (h0 : D.C = ∅) :
    portal G (H.spoke b r) (G.src e) = portal G (H.spoke b r) (G.dst e) := by
  have hconn := D.hconn
  rw [h0, belowLe_empty_gen] at hconn
  exact conn_empty_iff.mp hconn

/-- **门户相异 ⟹ 返回集非空**。 -/
theorem C_nonempty_of_portals_ne (D : StepDataP (G := G) H e F F₁ b r)
    (hne : portal G (H.spoke b r) (G.src e) ≠ portal G (H.spoke b r) (G.dst e)) :
    D.C.Nonempty := by
  by_contra h
  exact hne (D.portals_eq_of_C_eq_empty (Finset.not_nonempty_iff_eq_empty.mp h))

/-- **辐条可行集唯一 ⟹ 返回集被钉死**：若每条辐条合格的边都是 `f₀`，且门户相异，则 `D.C = {f₀}`。 -/
theorem C_eq_singleton_of_unique (D : StepDataP (G := G) H e F F₁ b r)
    (hne : portal G (H.spoke b r) (G.src e) ≠ portal G (H.spoke b r) (G.dst e))
    {f₀ : E}
    (huniq : ∀ f : E, StepSpokeOK (G := G) (H := H) (e := e) (F₁ := F₁) (b := b) (r := r) f → f = f₀) :
    D.C = {f₀} := by
  have hsub : D.C ⊆ {f₀} := by
    intro f hf
    rw [Finset.mem_singleton]
    exact huniq f (D.stepSpokeOK_of_mem_C hf)
  obtain ⟨f, hf⟩ := D.C_nonempty_of_portals_ne hne
  have hff : f = f₀ := huniq f (D.stepSpokeOK_of_mem_C hf)
  rw [hff] at hf
  exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hf)

end StepDataP

/-! ## 两图上的分界 -/

namespace PinDemo

open StepPFlex StepPAnyC StepPCSharp StepPHFs

/-- GZ 上辐条合格（`∈ FZ` 的强形式）的边只能是 `e0`。 -/
theorem GZ_spoke_unique (f : Fin 4)
    (h : σZ (GZ.src f) ∈ FZ ∧
      GZ.weight (σZ (GZ.src f)) ≤ max (GZ.weight (0 : Fin 4)) (pE GZ σZ 0) ∧
      σZ (GZ.dst f) ∈ FZ ∧
      GZ.weight (σZ (GZ.dst f)) ≤ max (GZ.weight (0 : Fin 4)) (pE GZ σZ 0)) : f = 0 := by
  obtain ⟨h1, -, h3, -⟩ := h
  fin_cases f
  · rfl
  · change σZ (GZ.dst (1 : Fin 4)) ∈ FZ at h3
    rw [StepPHFs.GZ_dst1, StepPHFs.σZ_2] at h3
    exact absurd h3 (by decide)
  · change σZ (GZ.dst (2 : Fin 4)) ∈ FZ at h3
    rw [StepPHFs.GZ_dst2, StepPHFs.σZ_3] at h3
    exact absurd h3 (by decide)
  · change σZ (GZ.dst (3 : Fin 4)) ∈ FZ at h3
    rw [StepPHFs.GZ_dst3, StepPHFs.σZ_3] at h3
    exact absurd h3 (by decide)

/-- **230 批的钉死作为一般判据的推论**：`hFs` 把辐条压进 `FZ`，再由 `GZ_spoke_unique` 与门户
相异（`2 ≠ 3`）得 `D.C = {e0}`。 -/
theorem demoZ_C_eq_of_spoke_unique {F F₁ : Finset (Fin 4)}
    (D : StepDataP (G := GZ) HZ (0 : Fin 4) F F₁ (0 : Fin 2) (0 : Fin 2))
    (hFs : F₁ ⊆ HZ.forest (0 : Fin 2) 0) : D.C = ({0} : Finset (Fin 4)) := by
  have hFsZ : F₁ ⊆ FZ := hFs
  refine StepDataP.C_eq_singleton_of_unique (G := GZ) (H := HZ) (e := (0 : Fin 4))
    (F := F) (F₁ := F₁) (b := (0 : Fin 2)) (r := (0 : Fin 2)) D ?_ ?_
  · change portal GZ σZ (GZ.src (0 : Fin 4)) ≠ portal GZ σZ (GZ.dst (0 : Fin 4))
    rw [GZ_src0, GZ_dst0, portalZ_0, portalZ_1]
    decide
  · intro f hf
    obtain ⟨h1, h2, h3, h4⟩ := hf
    exact GZ_spoke_unique f ⟨hFsZ h1, h2, hFsZ h3, h4⟩

/-- GY 上辐条合格集不是单点：`e1` 与 `e2` 都合格。 -/
theorem GY_spoke_not_unique :
    ¬ ∃ f₀ : Fin 4,
      ∀ f : Fin 4, StepSpokeOK (G := GY) (H := HY) (e := (0 : Fin 4)) (F₁ := FY)
        (b := (0 : Fin 2)) (r := (0 : Fin 2)) f → f = f₀ := by
  rintro ⟨f₀, hf₀⟩
  have h1 : StepSpokeOK (G := GY) (H := HY) (e := (0 : Fin 4)) (F₁ := FY)
      (b := (0 : Fin 2)) (r := (0 : Fin 2)) (1 : Fin 4) := Y_hCσ_any 1
  have h2 : StepSpokeOK (G := GY) (H := HY) (e := (0 : Fin 4)) (F₁ := FY)
      (b := (0 : Fin 2)) (r := (0 : Fin 2)) (2 : Fin 4) := Y_hCσ_any 2
  have e1 : (1 : Fin 4) = f₀ := hf₀ 1 h1
  have e2 : (2 : Fin 4) = f₀ := hf₀ 2 h2
  exact absurd (e1.trans e2.symm) (by decide)

/-- 232 批 `Y_C_ne_empty` 的判据版：门户相异直接给非空。 -/
theorem Y_C_ne_empty_via_pin {F F₁ : Finset (Fin 4)}
    (D : StepDataP (G := GY) HY (0 : Fin 4) F F₁ (0 : Fin 2) (0 : Fin 2)) :
    D.C.Nonempty := by
  refine StepDataP.C_nonempty_of_portals_ne (G := GY) (H := HY) (e := (0 : Fin 4))
    (F := F) (F₁ := F₁) (b := (0 : Fin 2)) (r := (0 : Fin 2)) D ?_
  change portal GY σZ (GY.src (0 : Fin 4)) ≠ portal GY σZ (GY.dst (0 : Fin 4))
  rw [GY_src0, GY_dst0, portalY_0, portalY_1]
  decide

/-- **分界**：GZ 上任何 `hFs` 见证被钉死；GY 上辐条集不是单点（故判据不适用）。 -/
theorem pin_sharp :
    (∀ (F F₁ : Finset (Fin 4)) (D : StepDataP (G := GZ) HZ (0 : Fin 4) F F₁
        (0 : Fin 2) (0 : Fin 2)),
      F₁ ⊆ HZ.forest (0 : Fin 2) 0 → D.C = ({0} : Finset (Fin 4))) ∧
    ¬ ∃ f₀ : Fin 4,
      ∀ f : Fin 4, StepSpokeOK (G := GY) (H := HY) (e := (0 : Fin 4)) (F₁ := FY)
        (b := (0 : Fin 2)) (r := (0 : Fin 2)) f → f = f₀ :=
  ⟨fun _F _F₁ D hFs => demoZ_C_eq_of_spoke_unique D hFs, GY_spoke_not_unique⟩

end PinDemo

end

end DLMST