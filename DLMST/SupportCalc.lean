/-
SupportCalc.lean —— 第 229 批：支持性的单调律与 `StepDataP` 层的割形式

第 228 批给出根级的割刻画（`supported_iff_no_cut`／`not_supported_of_cut`／
`exists_cut_of_not_supported`）。本批补上它作为「谓词」需要的演算规则，并把刻画接回门户接口：

* `supported_mono_forest`：支持的森林单调性——`F ⊆ F'` 时 `supported G F e → supported G F' e`；
* `supported_of_parallel`：同一对端点上轻边被支持 ⟹ 重边被支持（阈值抬高；注意一般边之间
  不可迁移——`supported` 的阈值与端点都随边走，故不给「按权重单调」的假命题）；
* `supported_empty_iff`：空森林只支持自反边（`src e = dst e`），经 `conn_empty_iff`；
* `not_supported_iff_exists_cut`：**不支持的割刻画**——`¬ supported G F e ↔ 存在分开两端的阈值割`；
  这是 228 批两个方向（`exists_cut_of_not_supported`／`not_supported_of_cut`）的合取包装；
* `StepDataP.hconn_mono`：子返回连通的**弱化**——`C ⊆ C'`、`w e ≤ θ` 时同一条门户连通在
  `belowLe G C' θ` 上仍成立（`conn_belowLe_subset` + `conn_belowLe_mono`）；
* `StepDataP.no_cut_of_hFs`：224 批「`hFs` ⟹ 被支持」与 228 批刻画的合成——`hFs` 下返回边
  不存在割证书。B1 组装时，「子返回合入槽位森林」之后的边因此可经割路线否证不支持。

见证一致性（`SupportCalcDemo`）：`demoZ` 的返回连通可弱化到 `C' = {0,1,2}`、`θ = 5`
（`demoZ_hconn_weakened`），且其不支持在 `hFs` 下不存在任何割证书（`demoZ_no_cut_by_interface`，
与 228 批 `demoZ_no_cut` 走不同的两条线互证）。

B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.CutCharacterization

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

/-- **支持的森林单调性**：在更大的森林里更易被支持。 -/
theorem supported_mono_forest {F F' : Finset E} (hF : F ⊆ F') {e : E}
    (h : supported G F e) : supported G F' e :=
  conn_belowLe_subset hF h

/-- **平行边的支持迁移**：同一对端点上的轻边被支持，则重边也被支持（阈值抬高）。 -/
theorem supported_of_parallel {e e' : E} (hs : G.src e' = G.src e) (hd : G.dst e' = G.dst e)
    (hle : G.weight e' ≤ G.weight e) {F : Finset E}
    (h : supported G F e') : supported G F e := by
  unfold supported at *
  rw [hs, hd] at h
  exact conn_belowLe_mono F (G.weight e') (G.weight e) hle h

/-- **空森林只支持自反边**。 -/
theorem supported_empty_iff {e : E} : supported G ∅ e ↔ G.src e = G.dst e := by
  unfold supported
  simp only [Finset.filter_empty]
  exact conn_empty_iff

/-- **不支持的割刻画**：`e` 不被 `F` 支持，当且仅当存在分开其两端、且在阈值子图上闭合的割。 -/
theorem not_supported_iff_exists_cut {F : Finset E} {e : E} :
    ¬ supported G F e ↔ ∃ S : Finset V,
      (∀ g ∈ belowLe G F (G.weight e), (G.src g ∈ S ↔ G.dst g ∈ S)) ∧
        G.src e ∈ S ∧ G.dst e ∉ S :=
  ⟨exists_cut_of_not_supported, fun ⟨_S, hcl, hs, hd⟩ => not_supported_of_cut hcl hs hd⟩

namespace StepDataP

/-- **子返回连通的弱化**：更大的返回边集与更高的阈值都保持门户连通。 -/
theorem hconn_mono (D : StepDataP (G := G) H e F F₁ b r) {C' : Finset E} (hC : D.C ⊆ C')
    {θ : ℝ} (hθ : G.weight e ≤ θ) :
    Conn (portalGraph G (H.spoke b r)) (belowLe G C' θ)
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e)) :=
  conn_belowLe_mono C' (G.weight e) θ hθ (conn_belowLe_subset hC D.hconn)

/-- **`hFs` 下返回边无割证书**：224 批的「`hFs` ⟹ 被支持」与 228 批刻画合成。 -/
theorem no_cut_of_hFs (D : StepDataP (G := G) H e F F₁ b r)
    (hFs : F₁ ⊆ H.forest b r) :
    ¬ ∃ S : Finset V,
      (∀ g ∈ belowLe G F (G.weight e), (G.src g ∈ S ↔ G.dst g ∈ S)) ∧
        G.src e ∈ S ∧ G.dst e ∉ S :=
  supported_iff_no_cut.mp (D.supported_of_hFs hFs)

end StepDataP

namespace SupportCalcDemo

open StepPHFs

/-- `demoZ` 的返回连通可弱化到 `C' = {0,1,2}`、阈值 `5`（即 `FZ` 全体）。 -/
theorem demoZ_hconn_weakened :
    Conn (portalGraph GZ σZ) (belowLe GZ ({0, 1, 2} : Finset (Fin 4)) (5 : ℝ))
      (portal GZ σZ (GZ.src (0 : Fin 4))) (portal GZ σZ (GZ.dst (0 : Fin 4))) :=
  demoZ.hconn_mono (by decide) (by rw [GZ_w0])

/-- `demoZ` 在 `hFs` 下不存在割证书——与 228 批 `demoZ_no_cut`（走 `supported`）互证。 -/
theorem demoZ_no_cut_by_interface :
    ¬ ∃ S : Finset (Fin 4),
      (∀ g ∈ belowLe GZ FZ (GZ.weight 0), (GZ.src g ∈ S ↔ GZ.dst g ∈ S)) ∧
        GZ.src (0 : Fin 4) ∈ S ∧ GZ.dst (0 : Fin 4) ∉ S :=
  demoZ.no_cut_of_hFs demoZ_hFs

end SupportCalcDemo

end

end DLMST