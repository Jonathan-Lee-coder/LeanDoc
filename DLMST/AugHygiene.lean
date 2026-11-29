import DLMST.AugHistory
import DLMST.ForestMono

/-!
# 第 249 批：增广史的几何卫生——`hFsp` 与森林不越界

第 248 批的增广史一致、且带上 `hret`，但 §3.5 的几何族 `A r`（`geomFamily` / `truth_of_history`）
还要求两件卫生条件：

* **`hFsp`**：森林里没有辐条；
* 森林落在调用的 `F` 内（`roundData.F`，`StepData.hsub` 所用的同一集合）。

本批证明增广**不破坏**这两条（在「子返回 `F₁ ⊆ F`」下）：

* `History.aug_forest_sub`：若原每轮森林 ⊆ `F` 且 `F₁ ⊆ F`，则增广森林仍 ⊆ `F`（逐轮并集）；
* `History.aug_hFsp`：若原史满足 `hFsp` 且 `F` 内无辐条，则增广史满足 `hFsp`——新并入的
  只有 `F₁ ⊆ F`，辐条不变；
* `History.aug_forest_eq_of_sub`／`aug_forest_isForest`：若 `F₁` 已在该轮森林里，则并集无变化，
  森林性（`IsForest`）逐轮保留；
* 驱动层：`DriverCall.history_avoids_F`（辐条必逃逸 `roundData.F`，第 246 批 `history_spoke_adm` 的
  逐点形式）、`DriverCall.aug_hFsp`、`DriverCall.aug_forest_sub_F`，以及 `PortalStep` 的
  `aug_hFsp`／`aug_forest_sub_F`——第 247 批的每边打包（`F₁ ⊆ F`）使增广史自动合法。

**边界**：并集一般**不**保持森林性（`F₁` 可在原森林的同一分量内成环），本批只给出
「`F₁` ⊆ 该轮森林」时的保留定理；`geomFamily` 在增广史上的 `htruth` 因此仍是逐轮条件，
完整移植未写。模型仍无真正递归调用（B1）。

本文件不改动任何既有定义，只新增引理。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace History

variable {t : ℕ} {H : History V E t} {r : Fin t} {F₁ F : Finset E}

/-- **增广森林不越界**：原每轮森林 ⊆ `F`、且 `F₁ ⊆ F` 时，增广森林仍 ⊆ `F`。 -/
theorem aug_forest_sub (hHF : ∀ b i, H.forest b i ⊆ F) (hF₁ : F₁ ⊆ F) (b i : Fin t) :
    (H.aug (G := G) r F₁).forest b i ⊆ F := by
  by_cases h : r < i
  · simp only [aug, h, ite_true]
    exact Finset.union_subset (hHF b i) hF₁
  · simp only [aug, h, ite_false]
    exact hHF b i

/-- **增广保持 `hFsp`**：原史森林内无辐条、且 `F` 内无辐条时，增广史森林内也无辐条
（新并入的只有 `F₁ ⊆ F`；辐条不变）。 -/
theorem aug_hFsp
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g)
    (hav : ∀ (b i : Fin t) (g : E), g ∈ F → ¬ IsSpoke (H.spoke b i) g)
    (hF₁ : F₁ ⊆ F) :
    ∀ (b i : Fin t) (g : E), g ∈ (H.aug (G := G) r F₁).forest b i →
      ¬ IsSpoke ((H.aug (G := G) r F₁).spoke b i) g := by
  intro b i g hg
  show ¬ IsSpoke (H.spoke b i) g
  by_cases h : r < i
  · have hg' : g ∈ H.forest b i ∪ F₁ := by simpa [aug, h] using hg
    rcases Finset.mem_union.mp hg' with h1 | h2
    · exact hFsp b i g h1
    · exact hav b i g (hF₁ h2)
  · exact hFsp b i g (by simpa [aug, h] using hg)

/-- **并集被吸收**：`F₁` 已在该轮森林内时，增广不改该轮森林。 -/
theorem aug_forest_eq_of_sub (hle : F₁ ⊆ H.forest b i) :
    (H.aug (G := G) r F₁).forest b i = H.forest b i := by
  by_cases h : r < i
  · simp only [aug, h, ite_true]
    exact Finset.union_eq_left.mpr hle
  · simp only [aug, h, ite_false]

/-- **森林性逐轮保留**：`F₁` 已在该轮森林内时，增广森林仍是森林。 -/
theorem aug_forest_isForest (hF : IsForest G (H.forest b i)) (hle : F₁ ⊆ H.forest b i) :
    IsForest G ((H.aug (G := G) r F₁).forest b i) := by
  rw [aug_forest_eq_of_sub (H := H) (r := r) (F₁ := F₁) (b := b) (i := i) hle]
  exact hF

end History

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **辐条逃逸调用森林**（逐点形式）：`g ∈ roundData.F` 则不可能是任何一轮的辐条。 -/
theorem history_avoids_F (R : DriverCall G P E₀ t) (b i : Fin t) {g : E}
    (hg : g ∈ R.roundData.F) : ¬ IsSpoke (R.history.spoke b i) g := by
  rintro ⟨u, rfl⟩
  exact history_spoke_adm R b i u hg

/-- **驱动级增广不越界**：`F₁ ⊆ roundData.F` 时增广森林仍在该调用森林内。 -/
theorem aug_forest_sub_F (R : DriverCall G P E₀ t) (r : Fin t) {F₁ : Finset E}
    (hF₁ : F₁ ⊆ R.roundData.F) (b i : Fin t) :
    (R.history.aug (G := G) r F₁).forest b i ⊆ R.roundData.F :=
  History.aug_forest_sub (hHF := fun b i => R.history_forest_sub_F b i) hF₁ b i

/-- **驱动级增广保持 `hFsp`**：由 `history_hFsp`（原史）与 `history_avoids_F`（调用森林内无辐条）。 -/
theorem aug_hFsp (R : DriverCall G P E₀ t) (r : Fin t) {F₁ : Finset E}
    (hF₁ : F₁ ⊆ R.roundData.F) :
    ∀ (b i : Fin t) (g : E), g ∈ (R.history.aug (G := G) r F₁).forest b i →
      ¬ IsSpoke ((R.history.aug (G := G) r F₁).spoke b i) g :=
  History.aug_hFsp (H := R.history) (F := R.roundData.F) (r := r) (F₁ := F₁)
    (hFsp := fun b i g hg => R.history_hFsp b i g hg)
    (hav := fun b i _ hg => R.history_avoids_F b i hg)
    (hF₁ := hF₁)

end DriverCall

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **每边打包 ⇒ 增广史合法**：第 247 批的 `PortalStep` 给 `F₁ ⊆ F`，故增广史满足 `hFsp`。 -/
theorem PortalStep.aug_hFsp {e : E} (D : PortalStep (G := G) R e) :
    ∀ (b i : Fin t) (g : E),
      g ∈ (R.history.aug (G := G) (R.sched e).2 D.F₁).forest b i →
        ¬ IsSpoke ((R.history.aug (G := G) (R.sched e).2 D.F₁).spoke b i) g :=
  R.aug_hFsp (R.sched e).2 D.sub

/-- **每边打包 ⇒ 增广森林在调用森林内**。 -/
theorem PortalStep.aug_forest_sub_F {e : E} (D : PortalStep (G := G) R e) (b i : Fin t) :
    (R.history.aug (G := G) (R.sched e).2 D.F₁).forest b i ⊆ R.roundData.F :=
  R.aug_forest_sub_F (R.sched e).2 D.sub b i

end DriverCall

end DLMST