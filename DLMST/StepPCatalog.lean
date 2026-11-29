/-
StepPCatalog.lean —— 第 234 批：可实现返回集的清单（StepPCatalog）

227–233 批在 GZ/GY 上分头证明了返回集的各种性质；本批用一个统一谓词收口：

* `Feasible G H e F F₁ b r C := ∃ D : StepDataP …, D.C = C`——「返回集 `C` 可由某个
  一层数据实现」；
* `feasible_of_step`（单步即实现）与 `feasible_mono`（`mono_C` 的可实现性形式：在 `F₁`
  内向上封闭）；
* **`feasible_GY`**：GY 上可实现 ⟺ 非空（232 批两侧合拢）；
* **`feasible_GZ`**：GZ 上（`F₁ = FZ`，即满足 `hFs`）可实现 ⟺ `C = {e0}`（230 批钉死 + 227 批存在）；
* `feasible_GY_card = 15`、`feasible_GZ_card = 1`：可实现族的大小（机检）；
* `feasible_GY_mono`：用 `mono_C` 从 231 批的 `{e1}` 得 `{e1,e2}` 可实现。

结论一览：同一接口（同一 `History` 球、同一被跟踪边、同一 `hFs`）下，GZ 的实现族只有一个
元素，GY 的是全部 15 个非空子集；差别只在 `e3` 的权重。B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPReturn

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

/-! ## 1. 可实现返回集 -/

/-- **可实现**：存在一个 `StepDataP`，其返回集恰为 `C`。 -/
def Feasible (G : WGraph V E) (H : History V E t) (e : E) (F F₁ : Finset E)
    (b r : Fin t) (C : Finset E) : Prop :=
  ∃ D : StepDataP (G := G) H e F F₁ b r, D.C = C

/-- 一层数据直接给出可实现性。 -/
theorem feasible_of_step (D : StepDataP (G := G) H e F F₁ b r) :
    Feasible G H e F F₁ b r D.C :=
  ⟨D, rfl⟩

/-- **可实现性在 `F₁` 内向上封闭**：`mono_C` 的谓词形式。 -/
theorem feasible_mono {C C' : Finset E} (h : Feasible G H e F F₁ b r C)
    (hCC' : C ⊆ C') (hC'F : C' ⊆ F₁)
    (hC'σ : ∀ f ∈ C',
      H.spoke b r (G.src f) ∈ F₁ ∧
      G.weight (H.spoke b r (G.src f)) ≤ max (G.weight e) (pE G (H.spoke b r) e) ∧
      H.spoke b r (G.dst f) ∈ F₁ ∧
      G.weight (H.spoke b r (G.dst f)) ≤ max (G.weight e) (pE G (H.spoke b r) e)) :
    Feasible G H e F F₁ b r C' := by
  obtain ⟨D, hC⟩ := h
  refine ⟨D.mono_C ?_ hC'F hC'σ, ?_⟩
  · rw [hC]
    exact hCC'
  · unfold StepDataP.mono_C
    rfl

/-! ## 2. 两个见证图上的清单 -/

namespace CatalogDemo

open StepPFlex StepPAnyC StepPCSharp StepPHFs

/-- **GY 的清单**：可实现 ⟺ 非空（232 批的双向刻画）。 -/
theorem feasible_GY (C : Finset (Fin 4)) :
    Feasible GY HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2) C ↔ C.Nonempty := by
  constructor
  · intro ⟨D, hC⟩
    rw [← hC]
    exact Y_C_ne_empty D
  · intro hne
    exact ⟨demoYC C hne, rfl⟩

/-- **GZ 的清单**（`F₁ = FZ`）：可实现 ⟺ `C = {e0}`（230 批钉死 + 227 批存在）。 -/
theorem feasible_GZ (C : Finset (Fin 4)) :
    Feasible GZ HZ (0 : Fin 4) FZ FZ (0 : Fin 2) (0 : Fin 2) C ↔ C = ({0} : Finset (Fin 4)) := by
  constructor
  · intro ⟨D, hC⟩
    rw [← hC]
    exact demoZ_C_forced D (le_refl FZ)
  · intro hC
    refine ⟨demoZ, ?_⟩
    rw [hC]
    rfl

/-- GY 上可实现族恰 15 个（全部非空子集）。 -/
theorem feasible_GY_card :
    (Finset.univ.filter (fun C : Finset (Fin 4) =>
      Feasible GY HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2) C)).card = 15 := by
  have hset : (Finset.univ.filter (fun C : Finset (Fin 4) =>
      Feasible GY HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2) C))
      = Finset.univ.filter (fun C : Finset (Fin 4) => C.Nonempty) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact feasible_GY C
  rw [hset]
  exact fifteen_C

/-- GZ 上可实现族恰 1 个（`{e0}`）。 -/
theorem feasible_GZ_card :
    (Finset.univ.filter (fun C : Finset (Fin 4) =>
      Feasible GZ HZ (0 : Fin 4) FZ FZ (0 : Fin 2) (0 : Fin 2) C)).card = 1 := by
  have hset : (Finset.univ.filter (fun C : Finset (Fin 4) =>
      Feasible GZ HZ (0 : Fin 4) FZ FZ (0 : Fin 2) (0 : Fin 2) C))
      = ({({0} : Finset (Fin 4))} : Finset (Finset (Fin 4))) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact feasible_GZ C
  rw [hset, Finset.card_singleton]

/-- `mono_C` 的可实现性示例：231 批的 `{e1}` 扩到 `{e1,e2}`。 -/
theorem feasible_GY_mono :
    Feasible GY HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2) ({1, 2} : Finset (Fin 4)) :=
  feasible_mono (C := ({1} : Finset (Fin 4))) (feasible_of_step demoY1)
    (by decide) (fun _ _ => Finset.mem_univ _) (fun f _ => Y_hCσ_any f)

/-- 清单总览：GZ 恰 1 种、GY 恰 15 种。 -/
theorem catalog_summary :
    (Finset.univ.filter (fun C : Finset (Fin 4) =>
      Feasible GZ HZ (0 : Fin 4) FZ FZ (0 : Fin 2) (0 : Fin 2) C)).card = 1 ∧
    (Finset.univ.filter (fun C : Finset (Fin 4) =>
      Feasible GY HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2) C)).card = 15 :=
  ⟨feasible_GZ_card, feasible_GY_card⟩

end CatalogDemo

end

end DLMST