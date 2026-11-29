/-
StepPFlex.lean —— 第 231 批：`C` 可换边的见证（GY：权重微调解耦辐条下标与门户）

第 230 批在 `GZ` 上证明了 `hFs` 把 `C` 钉死为 `{e0}`——原因是 `σZ 2 = σZ 3 = 3 ∉ FZ` 把含顶点
`2`、`3` 的边全挡在 `C` 外，而 `GZ` 中端点都在 `{0,1}` 的边只有 `e0`。一个自然的问题是：换边是否
**根本**不可能，还是只是 `GZ` 的权重巧合？

本批给出正面答案：只改 `e3` 的权重（`1 ↦ 3`），端点与 `σ` 完全不动，得到 `GY`：

* `pE (GY, σZ, e0) = max (w e1, w e2) = 1 < 5`（辐条仍轻），门户仍 `π(0) = 2 ≠ 3 = π(1)`；
* 槽位森林取 `FY = {e1, e2, e3}`：`pE` 阈值下 `belowLe GY FY 1 = {e1, e2}`（`e3` 权 3 被排除），
  `0`、`1` 仍不连通，动作仍是 `project`（`not_prefFindY`）；
* 三条边都通过 `hCσ`／`heσ`（`e3` 的辐条权 `3 ≤ max 5 1 = 5`）；
* 门户连通三条路都成立：`e0` 的两端门户 `(2,3)`（直连）、`e1` 的两端门户 `(π0, π2) = (2,3)`、
  `e2` 的两端门户 `(π1, π3) = (3,2)`。

于是同一历史 `HY`、同一条被跟踪边 `e0` 上，`C = {e0}`、`{e1}`、`{e2}` 三种返回集**都**给出满足
`hFs` 的 `StepDataP`（`demoY0`／`demoY1`／`demoY2`），三者两两不同（`three_C`）。230 批的「钉死」
因此是 `GZ` 的权重巧合而非接口必然——返回集有真实的自由度。

B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPCSharp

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

namespace StepPFlex

/-- 4 顶点 4 边：端点与 `GZ` 相同，`e3` 的权重抬到 3。 -/
def GY : WGraph (Fin 4) (Fin 4) where
  endpoints e :=
    if e = 0 then (0, 1) else if e = 1 then (0, 2) else if e = 2 then (1, 3) else (2, 3)
  weight e := if e = 0 then 5 else if e = 3 then 3 else 1

theorem GY_src0 : GY.src (0 : Fin 4) = 0 := by decide
theorem GY_dst0 : GY.dst (0 : Fin 4) = 1 := by decide
theorem GY_src1 : GY.src (1 : Fin 4) = 0 := by decide
theorem GY_dst1 : GY.dst (1 : Fin 4) = 2 := by decide
theorem GY_src2 : GY.src (2 : Fin 4) = 1 := by decide
theorem GY_dst2 : GY.dst (2 : Fin 4) = 3 := by decide
theorem GY_src3 : GY.src (3 : Fin 4) = 2 := by decide
theorem GY_dst3 : GY.dst (3 : Fin 4) = 3 := by decide

theorem GY_w0 : GY.weight (0 : Fin 4) = 5 := rfl
theorem GY_w1 : GY.weight (1 : Fin 4) = 1 := rfl
theorem GY_w2 : GY.weight (2 : Fin 4) = 1 := rfl
theorem GY_w3 : GY.weight (3 : Fin 4) = 3 := rfl

/- `σ` 沿用 `StepPHFs.σZ`：`0 ↦ 1`、`1 ↦ 2`、`2 ↦ 3`、`3 ↦ 3`。 -/

theorem incY (x : Fin 4) : incident GY x (StepPHFs.σZ x) := by
  fin_cases x
  · change incident GY (0 : Fin 4) (StepPHFs.σZ 0)
    rw [StepPHFs.σZ_0]
    exact Or.inl GY_src1
  · change incident GY (1 : Fin 4) (StepPHFs.σZ 1)
    rw [StepPHFs.σZ_1]
    exact Or.inl GY_src2
  · change incident GY (2 : Fin 4) (StepPHFs.σZ 2)
    rw [StepPHFs.σZ_2]
    exact Or.inl GY_src3
  · change incident GY (3 : Fin 4) (StepPHFs.σZ 3)
    rw [StepPHFs.σZ_3]
    exact Or.inr GY_dst3

theorem portalY_0 : portal GY StepPHFs.σZ (0 : Fin 4) = 2 := by
  rw [portal, other, StepPHFs.σZ_0, GY_src1]
  decide

theorem portalY_1 : portal GY StepPHFs.σZ (1 : Fin 4) = 3 := by
  rw [portal, other, StepPHFs.σZ_1, GY_src2]
  decide

theorem portalY_2 : portal GY StepPHFs.σZ (2 : Fin 4) = 3 := by
  rw [portal, other, StepPHFs.σZ_2, GY_src3]
  decide

theorem portalY_3 : portal GY StepPHFs.σZ (3 : Fin 4) = 2 := by
  rw [portal, other, StepPHFs.σZ_3, GY_src3]
  decide

theorem pE_Y : pE GY StepPHFs.σZ (0 : Fin 4) = 1 := by
  unfold pE pmax
  rw [GY_src0, GY_dst0, StepPHFs.σZ_0, StepPHFs.σZ_1, GY_w1, GY_w2]
  norm_num

theorem maxY : max (GY.weight (0 : Fin 4)) (pE GY StepPHFs.σZ 0) = 5 := by
  rw [pE_Y, GY_w0]
  norm_num

/-- 槽位森林取全集：`e3` 权重 3 已把它挡在 `pE = 1` 的阈值子图外，森林可以不受限。 -/
def FY : Finset (Fin 4) := Finset.univ

/-- `pE` 阈值下只剩 `{e1, e2}`：`e3` 权 3、`e0` 权 5 都被排除。 -/
theorem belowLeY : belowLe GY FY (1 : ℝ) = {1, 2} := by
  ext f
  constructor
  · intro hf
    obtain ⟨_, hw⟩ := belowLe_mem.mp hf
    fin_cases f
    · change GY.weight (0 : Fin 4) ≤ 1 at hw
      rw [GY_w0] at hw
      exact absurd hw (by norm_num)
    · decide
    · decide
    · change GY.weight (3 : Fin 4) ≤ 1 at hw
      rw [GY_w3] at hw
      exact absurd hw (by norm_num)
  · intro hf
    rw [belowLe_mem]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · rw [GY_w1]
    · rw [GY_w2]

theorem closedY2 : ∀ f ∈ ({1, 2} : Finset (Fin 4)),
    GY.src f ∈ ({0, 2} : Finset (Fin 4)) ↔ GY.dst f ∈ ({0, 2} : Finset (Fin 4)) := by
  intro f hf
  rw [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl
  · rw [GY_src1, GY_dst1]
    decide
  · rw [GY_src2, GY_dst2]
    decide

theorem not_prefFindY : ¬ prefFind GY StepPHFs.σZ FY (0 : Fin 4) := by
  unfold prefFind
  intro h
  rcases h with h | h | h | h
  · rw [GY_src0, StepPHFs.σZ_0] at h
    exact h (Or.inl GY_src1)
  · rw [GY_dst0, StepPHFs.σZ_1] at h
    exact h (Or.inl GY_src2)
  · rw [GY_src0, GY_dst0, portalY_0, portalY_1] at h
    exact absurd h (by decide)
  · rw [pE_Y, belowLeY] at h
    have hiff := conn_iff_mem_of_step_closed (G := GY) closedY2 h
    rw [GY_src0, GY_dst0] at hiff
    exact absurd hiff (by decide)

/-- 历史：辐条 `σZ`、森林恒为 `FY`、动作如实记录。 -/
def HY : History (Fin 4) (Fin 4) 2 where
  spoke := fun _ _ => StepPHFs.σZ
  forest := fun _ _ => FY
  pref := fun e _ _ => actOf GY StepPHFs.σZ FY e

theorem HY_consistent : HY.Consistent (G := GY) := fun e b i => rfl

theorem HY_pref_slot : HY.pref (0 : Fin 4) (0 : Fin 2) (0 : Fin 2) = Pref.project := by
  show actOf GY StepPHFs.σZ FY (0 : Fin 4) = Pref.project
  exact actOf_project not_prefFindY

theorem Y_heσ :
    StepPHFs.σZ (GY.src (0 : Fin 4)) ∈ FY ∧
    GY.weight (StepPHFs.σZ (GY.src (0 : Fin 4))) ≤ max (GY.weight 0) (pE GY StepPHFs.σZ 0) ∧
    StepPHFs.σZ (GY.dst (0 : Fin 4)) ∈ FY ∧
    GY.weight (StepPHFs.σZ (GY.dst (0 : Fin 4))) ≤ max (GY.weight 0) (pE GY StepPHFs.σZ 0) := by
  have h1 : StepPHFs.σZ (GY.src (0 : Fin 4)) ∈ FY := by
    rw [GY_src0, StepPHFs.σZ_0]
    decide
  have h2 : GY.weight (StepPHFs.σZ (GY.src (0 : Fin 4))) ≤ max (GY.weight 0) (pE GY StepPHFs.σZ 0) := by
    rw [GY_src0, StepPHFs.σZ_0, GY_w1, maxY]
    norm_num
  have h3 : StepPHFs.σZ (GY.dst (0 : Fin 4)) ∈ FY := by
    rw [GY_dst0, StepPHFs.σZ_1]
    decide
  have h4 : GY.weight (StepPHFs.σZ (GY.dst (0 : Fin 4))) ≤ max (GY.weight 0) (pE GY StepPHFs.σZ 0) := by
    rw [GY_dst0, StepPHFs.σZ_1, GY_w2, maxY]
    norm_num
  exact ⟨h1, h2, h3, h4⟩

theorem Y_hCσ0 : ∀ f ∈ ({0} : Finset (Fin 4)),
    StepPHFs.σZ (GY.src f) ∈ FY ∧
    GY.weight (StepPHFs.σZ (GY.src f)) ≤ max (GY.weight (0 : Fin 4)) (pE GY StepPHFs.σZ 0) ∧
    StepPHFs.σZ (GY.dst f) ∈ FY ∧
    GY.weight (StepPHFs.σZ (GY.dst f)) ≤ max (GY.weight 0) (pE GY StepPHFs.σZ 0) := by
  intro f hf
  rw [Finset.mem_singleton] at hf
  subst hf
  exact Y_heσ

theorem Y_hCσ1 : ∀ f ∈ ({1} : Finset (Fin 4)),
    StepPHFs.σZ (GY.src f) ∈ FY ∧
    GY.weight (StepPHFs.σZ (GY.src f)) ≤ max (GY.weight (0 : Fin 4)) (pE GY StepPHFs.σZ 0) ∧
    StepPHFs.σZ (GY.dst f) ∈ FY ∧
    GY.weight (StepPHFs.σZ (GY.dst f)) ≤ max (GY.weight 0) (pE GY StepPHFs.σZ 0) := by
  intro f hf
  rw [Finset.mem_singleton] at hf
  subst hf
  have h1 : StepPHFs.σZ (GY.src (1 : Fin 4)) ∈ FY := by
    rw [GY_src1, StepPHFs.σZ_0]
    decide
  have h2 : GY.weight (StepPHFs.σZ (GY.src (1 : Fin 4))) ≤ max (GY.weight 0) (pE GY StepPHFs.σZ 0) := by
    rw [GY_src1, StepPHFs.σZ_0, GY_w1, maxY]
    norm_num
  have h3 : StepPHFs.σZ (GY.dst (1 : Fin 4)) ∈ FY := by
    rw [GY_dst1, StepPHFs.σZ_2]
    decide
  have h4 : GY.weight (StepPHFs.σZ (GY.dst (1 : Fin 4))) ≤ max (GY.weight 0) (pE GY StepPHFs.σZ 0) := by
    rw [GY_dst1, StepPHFs.σZ_2, GY_w3, maxY]
    norm_num
  exact ⟨h1, h2, h3, h4⟩

theorem Y_hCσ2 : ∀ f ∈ ({2} : Finset (Fin 4)),
    StepPHFs.σZ (GY.src f) ∈ FY ∧
    GY.weight (StepPHFs.σZ (GY.src f)) ≤ max (GY.weight (0 : Fin 4)) (pE GY StepPHFs.σZ 0) ∧
    StepPHFs.σZ (GY.dst f) ∈ FY ∧
    GY.weight (StepPHFs.σZ (GY.dst f)) ≤ max (GY.weight 0) (pE GY StepPHFs.σZ 0) := by
  intro f hf
  rw [Finset.mem_singleton] at hf
  subst hf
  have h1 : StepPHFs.σZ (GY.src (2 : Fin 4)) ∈ FY := by
    rw [GY_src2, StepPHFs.σZ_1]
    decide
  have h2 : GY.weight (StepPHFs.σZ (GY.src (2 : Fin 4))) ≤ max (GY.weight 0) (pE GY StepPHFs.σZ 0) := by
    rw [GY_src2, StepPHFs.σZ_1, GY_w2, maxY]
    norm_num
  have h3 : StepPHFs.σZ (GY.dst (2 : Fin 4)) ∈ FY := by
    rw [GY_dst2, StepPHFs.σZ_3]
    decide
  have h4 : GY.weight (StepPHFs.σZ (GY.dst (2 : Fin 4))) ≤ max (GY.weight 0) (pE GY StepPHFs.σZ 0) := by
    rw [GY_dst2, StepPHFs.σZ_3, GY_w3, maxY]
    norm_num
  exact ⟨h1, h2, h3, h4⟩

/-- `C = {e0}` 的返回连通：`e0` 的门户像就是 `(π0, π1) = (2,3)`。 -/
theorem Y_hconn0 :
    Conn (portalGraph GY StepPHFs.σZ) (belowLe GY ({0} : Finset (Fin 4)) (GY.weight 0))
      (portal GY StepPHFs.σZ (GY.src (0 : Fin 4))) (portal GY StepPHFs.σZ (GY.dst (0 : Fin 4))) := by
  rw [GY_w0, GY_src0, GY_dst0, portalY_0, portalY_1]
  have hmem : (0 : Fin 4) ∈ belowLe GY ({0} : Finset (Fin 4)) (5 : ℝ) :=
    belowLe_mem.mpr ⟨Finset.mem_singleton_self 0, by rw [GY_w0]⟩
  have h := Conn.step (G := portalGraph GY StepPHFs.σZ) (0 : Fin 4) hmem
  rw [src_portalGraph, dst_portalGraph, GY_src0, portalY_0, GY_dst0, portalY_1] at h
  exact h

/-- `C = {e1}` 的返回连通：`e1` 的门户像 `(π0, π2) = (2,3)`。 -/
theorem Y_hconn1 :
    Conn (portalGraph GY StepPHFs.σZ) (belowLe GY ({1} : Finset (Fin 4)) (GY.weight 0))
      (portal GY StepPHFs.σZ (GY.src (0 : Fin 4))) (portal GY StepPHFs.σZ (GY.dst (0 : Fin 4))) := by
  rw [GY_w0, GY_src0, GY_dst0, portalY_0, portalY_1]
  have hmem : (1 : Fin 4) ∈ belowLe GY ({1} : Finset (Fin 4)) (5 : ℝ) :=
    belowLe_mem.mpr ⟨Finset.mem_singleton_self 1, by rw [GY_w1]; norm_num⟩
  have h := Conn.step (G := portalGraph GY StepPHFs.σZ) (1 : Fin 4) hmem
  rw [src_portalGraph, dst_portalGraph, GY_src1, portalY_0, GY_dst1, portalY_2] at h
  exact h

/-- `C = {e2}` 的返回连通：`e2` 的门户像 `(π1, π3) = (3,2)`，方向相反，取对称。 -/
theorem Y_hconn2 :
    Conn (portalGraph GY StepPHFs.σZ) (belowLe GY ({2} : Finset (Fin 4)) (GY.weight 0))
      (portal GY StepPHFs.σZ (GY.src (0 : Fin 4))) (portal GY StepPHFs.σZ (GY.dst (0 : Fin 4))) := by
  rw [GY_w0, GY_src0, GY_dst0, portalY_0, portalY_1]
  have hmem : (2 : Fin 4) ∈ belowLe GY ({2} : Finset (Fin 4)) (5 : ℝ) :=
    belowLe_mem.mpr ⟨Finset.mem_singleton_self 2, by rw [GY_w2]; norm_num⟩
  have h := Conn.step (G := portalGraph GY StepPHFs.σZ) (2 : Fin 4) hmem
  rw [src_portalGraph, dst_portalGraph, GY_src2, portalY_1, GY_dst2, portalY_3] at h
  exact Conn.symm h

noncomputable def demoY0 : StepDataP (G := GY) HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2) where
  hcons := HY_consistent
  hproj := HY_pref_slot
  hfroz := fun _ => rfl
  hret := fun _ _ => le_refl FY
  hsub := le_refl FY
  C := {0}
  hinc := incY
  hCF := by decide
  hCσ := Y_hCσ0
  heσ := Y_heσ
  hconn := Y_hconn0

noncomputable def demoY1 : StepDataP (G := GY) HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2) where
  hcons := HY_consistent
  hproj := HY_pref_slot
  hfroz := fun _ => rfl
  hret := fun _ _ => le_refl FY
  hsub := le_refl FY
  C := {1}
  hinc := incY
  hCF := by decide
  hCσ := Y_hCσ1
  heσ := Y_heσ
  hconn := Y_hconn1

noncomputable def demoY2 : StepDataP (G := GY) HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2) where
  hcons := HY_consistent
  hproj := HY_pref_slot
  hfroz := fun _ => rfl
  hret := fun _ _ => le_refl FY
  hsub := le_refl FY
  C := {2}
  hinc := incY
  hCF := by decide
  hCσ := Y_hCσ2
  heσ := Y_heσ
  hconn := Y_hconn2

theorem demoY1_supported : supported GY FY (0 : Fin 4) :=
  demoY1.supported_of_hFs (le_refl FY)

theorem demoY2_supported : supported GY FY (0 : Fin 4) :=
  demoY2.supported_of_hFs (le_refl FY)

/-- 三种返回集两两不同。 -/
theorem three_C : demoY0.C ≠ demoY1.C ∧ demoY0.C ≠ demoY2.C ∧ demoY1.C ≠ demoY2.C := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- 230 批的「钉死」不是接口必然：`GY` 上存在 `hFs` 成立而返回集不是 `{e0}` 的见证。 -/
theorem exists_hFs_C_ne_self :
    ∃ (H : History (Fin 4) (Fin 4) 2) (D : StepDataP (G := GY) H 0 FY FY 0 0),
      FY ⊆ H.forest 0 0 ∧ D.C ≠ ({0} : Finset (Fin 4)) :=
  ⟨HY, demoY1, le_refl FY, by decide⟩

/-- 与 230 批对照：`GZ`（`e3` 权 1）上 `C` 被钉死，`GY`（`e3` 权 3）上 `C` 有三个选择——
差异只在 `e3` 的权重，说明钉死的机制是「辐条下标 ⊆ 阈值内子图」的巧合。 -/
theorem weight_tuning_opens_C :
    (GY.weight 3 = 3) ∧ (demoY0.C = {0}) ∧ (demoY1.C = {1}) ∧ (demoY2.C = {2}) :=
  ⟨GY_w3, rfl, rfl, rfl⟩

end StepPFlex

end

end DLMST