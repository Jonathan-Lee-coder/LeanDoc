import DLMST.KidAnswerCount

/-!
# 第 485 批：空真／否证前提的机检判决（统一注册表）

语料里所有「前提不可满足」的声明，各自都有 `¬` 形式的判决定理：

* `hP0 : ∀ P E₀, 0 < P.card`（`KidAnswerCount` 四条收尾定理的表面）——
  `not_uniform_pos_card(_pair)`（第 484 批，本文件导入）；
* `hnpos : ∀ P', 1 ≤ P'.card`（`Assembly`／`DriverCall`／`LevelSize`／`LevelWork`／
  `Theorem41` 的表述表面）—— **此前只有注释**；本批补上 `not_uniform_one_card(_pair)`（485）；
* 统一 `hnm : ∀ P E₀, |P| ≤ 2|E₀|` —— `S4Admissible.not_uniform_nm`（479）；
* 统一 `hnP : ∀ P E₀, |P| ≤ 2m/2^{2j}` —— `S4Admissible.not_uniform_nP`（479）；
* 边减半 `hshr` —— `LinearTime.hshr_refuted`／`hshr_refuted_stop`（G8，8 点 17 边）；
* 驱动供给 `hsupply` —— `DriverSupply.no_driverCall_Gtree2`（343）；
* 层级标记 `htd` 的全根一致形式 —— `LevelSize.htd_all_roots_impossible`（B2；
  逐根读数仍成立，主线按逐根使用）；
* 126–128 批的几何义务 —— `VacAudit.geomObligations_unsupp_false` 等（129／132）；
* find 支的隶属式证书 —— `DriverLite.spoke_in_F_conflict`（463，主线改为连通式）；
* 批次规模界 —— `KidData.cbatch_gt_two_mul_pred`（457）；
* 无界激活 —— `Main.towerInputs_false`（243 批删除使用方，保留反驳）。

本批把两条**一致「非空」**前提（`hP0`、`hnpos`）的否定都机检在案，并把「要求此类字段的
接口无实例」写成 `IsEmpty`：任何以这些字段为输入的结构在类型层即为空，从而携带它们的
定理表面不可能被实例化（空真性不再只是注释）。
-/

namespace DLMST

set_option linter.unusedVariables false

/-! ## 1. `hnpos`：一致「至少一个顶点」前提不可满足 -/

/-- **一致形式的 `1 ≤ |P|` 不可满足**：`P = ∅` 给出 `1 ≤ 0`。这就是
`Assembly`／`DriverCall`／`LevelSize`／`LevelWork`／`Theorem41` 表面上 `hnpos` 的判决。 -/
theorem not_uniform_one_card (V' : Type*) [Fintype V'] :
    ¬ ∀ P : Finset V', 1 ≤ P.card := by
  intro h
  have h0 := h ∅
  simp at h0

/-- 带实例边集的版本（与 `E₀` 无关）。 -/
theorem not_uniform_one_card_pair (V' E' : Type*) [Fintype V'] :
    ¬ ∀ (P : Finset V') (E₀ : Finset E'), 1 ≤ P.card := by
  intro h
  have h0 := h ∅ ∅
  simp at h0

/-! ## 2. 接口层：携带空真字段的结构无实例 -/

/-- 「所有实例顶点集非空」的输入包；`hP0` 见 `KidAnswerCount`（第 484 批）。 -/
structure UniformPosCard (V' E' : Type*) where
  hP0 : ∀ (P : Finset V') (E₀ : Finset E'), 0 < P.card

instance uniformPosCard_isEmpty (V' E' : Type*) [Fintype V'] :
    IsEmpty (UniformPosCard V' E') :=
  ⟨fun u => not_uniform_pos_card_pair V' E' u.hP0⟩

/-- 「所有实例顶点集至少一点」的输入包；`hnpos` 见上文。 -/
structure UniformOneCard (V' : Type*) where
  hnpos : ∀ P : Finset V', 1 ≤ P.card

instance uniformOneCard_isEmpty (V' : Type*) [Fintype V'] :
    IsEmpty (UniformOneCard V') :=
  ⟨fun u => not_uniform_one_card V' u.hnpos⟩

end DLMST
