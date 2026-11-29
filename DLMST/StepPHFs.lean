/-
StepPHFs.lean —— 第 227 批：第一个满足 `hFs` 的 `StepDataP` 见证（225 批开放问题的肯定答案）

第 225 批把开放问题收紧为「是否存在**满足 `hFs`** 的 `StepDataP`」；第 221 批说明这类见证必须
`pE < w(e)`。本批构造之——`GZ` 与第 222 批 `GQ` 端点相同（`e0 = 0–1` 权 5 被跟踪，`e1 = 0–2`、
`e2 = 1–3`、`e3 = 2–3`），但辐条边全部减轻为权 1，于是 `pE = 1 < 5 = w(e0)` 恰好落在第 221 批
允许的一侧；槽位森林直接取 `F₁ = {e0, e1, e2}`（`hFs` 成立），动作仍为 `project`：

* `not_prefFindZ`：四条析取逐一否证——辐条在端点上（前两条假）、门户 `π(0) = 2 ≠ 3 = π(1)`
  （第三条假）、阈值 `pE = 1` 下 `belowLe {e0,e1,e2} 1 = {e1,e2}` 只把 `0` 连到 `2`（第四条假，
  用割 `S = {0,2}`：`e2` 的两端都在 `S` 外，闭合条件真空成立）；
* `demoZ : StepDataP`：`C = {e0}`（孩子返回用被跟踪边自身），门户图上 `e0` 一步连 `π(0)` 与 `π(1)`；
* `demoZ_hFs : F₁ ⊆ HZ.forest 0 0`（`F₁` 即槽位森林）——第 225 批的存在问题至此为「是」；
* 由第 224 批的合成，`demoZ` 的边必被支持（本批也直接机检 `demoZ_supported`），与第 221 批
  的 `pE < w` 相互印证（`demoZ_pE_lt : 1 < 5`）。

另附一般引理 `conn_iff_mem_of_step_closed`：若 `F` 每条边两端关于 `S` 同进同出（双向闭合），
则 `Conn G F u v` 保持成员关系——`conn_of_endpoints_mem`（222 批）的严格推广（后者由「两端都在
`S` 内」推闭合，只用单向）。B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.ConnThreshold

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
  {G : WGraph V E}

/-- **双向闭合割**：若 `F` 每条边的两端关于 `S` 同进同出，则 `Conn G F u v` 保持成员关系。
（`conn_of_endpoints_mem` 的推广：后者只要求两端**都在** `S` 内，是单向闭合的特例。） -/
theorem conn_iff_mem_of_step_closed {F : Finset E} {S : Finset V}
    (hF : ∀ e ∈ F, (G.src e ∈ S ↔ G.dst e ∈ S)) {u v : V}
    (h : Conn G F u v) : u ∈ S ↔ v ∈ S := by
  induction h with
  | refl => exact Iff.rfl
  | step e he => exact hF e he
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

namespace StepPHFs

/-! ### 见证图（`GQ` 的端点，辐条全轻） -/

/-- 4 顶点 4 边：`e0 = 0–1` 权 5（被跟踪）、`e1 = 0–2`、`e2 = 1–3`、`e3 = 2–3` 权均 `1`。 -/
def GZ : WGraph (Fin 4) (Fin 4) where
  endpoints e :=
    if e = 0 then (0, 1) else if e = 1 then (0, 2) else if e = 2 then (1, 3) else (2, 3)
  weight e := if e = 0 then 5 else 1

theorem GZ_src0 : GZ.src (0 : Fin 4) = 0 := by decide
theorem GZ_dst0 : GZ.dst (0 : Fin 4) = 1 := by decide
theorem GZ_src1 : GZ.src (1 : Fin 4) = 0 := by decide
theorem GZ_dst1 : GZ.dst (1 : Fin 4) = 2 := by decide
theorem GZ_src2 : GZ.src (2 : Fin 4) = 1 := by decide
theorem GZ_dst2 : GZ.dst (2 : Fin 4) = 3 := by decide
theorem GZ_src3 : GZ.src (3 : Fin 4) = 2 := by decide
theorem GZ_dst3 : GZ.dst (3 : Fin 4) = 3 := by decide

theorem GZ_w0 : GZ.weight (0 : Fin 4) = 5 := rfl
theorem GZ_w1 : GZ.weight (1 : Fin 4) = 1 := rfl
theorem GZ_w2 : GZ.weight (2 : Fin 4) = 1 := rfl
theorem GZ_w3 : GZ.weight (3 : Fin 4) = 1 := rfl

/-- 辐条：`σZ(0) = e1`、`σZ(1) = e2`、`σZ(2) = σZ(3) = e3`（同 `GQ`）。 -/
def σZ : Fin 4 → Fin 4 := fun x => if x = 0 then 1 else if x = 1 then 2 else 3

theorem σZ_0 : σZ (0 : Fin 4) = 1 := by decide
theorem σZ_1 : σZ (1 : Fin 4) = 2 := by decide
theorem σZ_2 : σZ (2 : Fin 4) = 3 := by decide
theorem σZ_3 : σZ (3 : Fin 4) = 3 := by decide

/-- 每条辐条都接在自己的顶点上。 -/
theorem incZ (x : Fin 4) : incident GZ x (σZ x) := by
  fin_cases x
  · change incident GZ (0 : Fin 4) (σZ 0); rw [σZ_0]; exact Or.inl GZ_src1
  · change incident GZ (1 : Fin 4) (σZ 1); rw [σZ_1]; exact Or.inl GZ_src2
  · change incident GZ (2 : Fin 4) (σZ 2); rw [σZ_2]; exact Or.inl GZ_src3
  · change incident GZ (3 : Fin 4) (σZ 3); rw [σZ_3]; exact Or.inr GZ_dst3

/-- 门户：`π(0) = 2`、`π(1) = 3`。 -/
theorem portalZ_0 : portal GZ σZ (0 : Fin 4) = 2 := by
  rw [portal, other, σZ_0, GZ_src1]
  decide

theorem portalZ_1 : portal GZ σZ (1 : Fin 4) = 3 := by
  rw [portal, other, σZ_1, GZ_src2]
  decide

/-- 阈值投影：`pE GZ σZ 0 = max 1 1 = 1`。 -/
theorem pE_Z : pE GZ σZ (0 : Fin 4) = 1 := by
  unfold pE pmax
  rw [GZ_src0, GZ_dst0, σZ_0, σZ_1, GZ_w1, GZ_w2]
  norm_num

theorem maxZ : max (GZ.weight (0 : Fin 4)) (pE GZ σZ (0 : Fin 4)) = 5 := by
  rw [pE_Z, GZ_w0]
  norm_num

/-- 槽位森林：`F₁ = {e0, e1, e2}`。 -/
def FZ : Finset (Fin 4) := {0, 1, 2}

theorem belowLe_Z : belowLe GZ FZ (1 : ℝ) = {1, 2} := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro f hf
    rw [belowLe_mem] at hf
    have hw := hf.2
    rw [FZ, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hf
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hf.1 with rfl | rfl | rfl
    · rw [GZ_w0] at hw; norm_num at hw
    · left; rfl
    · right; rfl
  · intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact belowLe_mem.mpr ⟨by decide, by rw [GZ_w1]⟩
    · exact belowLe_mem.mpr ⟨by decide, by rw [GZ_w2]⟩

/-- 阈值 `5 = w(e0)` 下 `belowLe` 就是 `FZ` 本身。 -/
theorem belowLe_Z5 : belowLe GZ FZ (5 : ℝ) = FZ := by
  refine Finset.Subset.antisymm (fun f hf => (belowLe_mem.mp hf).1) ?_
  intro f hf
  rw [FZ, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · exact belowLe_mem.mpr ⟨by decide, by rw [GZ_w0]⟩
  · exact belowLe_mem.mpr ⟨by decide, by rw [GZ_w1]; norm_num⟩
  · exact belowLe_mem.mpr ⟨by decide, by rw [GZ_w2]; norm_num⟩

/-- `{1,2}` 闭合于割 `{0,2}`（每条边的两端同进同出）。 -/
theorem closed_Z : ∀ e ∈ ({1, 2} : Finset (Fin 4)),
    GZ.src e ∈ ({0, 2} : Finset (Fin 4)) ↔ GZ.dst e ∈ ({0, 2} : Finset (Fin 4)) := by
  intro e he
  rw [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · rw [GZ_src1, GZ_dst1]; decide
  · rw [GZ_src2, GZ_dst2]; decide

/-- 槽位动作是 `project`：`prefFind` 四条析取逐一否证。 -/
theorem not_prefFindZ : ¬ prefFind GZ σZ FZ (0 : Fin 4) := by
  rintro (h | h | h | h)
  · rw [GZ_src0, σZ_0] at h; exact h (Or.inl GZ_src1)
  · rw [GZ_dst0, σZ_1] at h; exact h (Or.inl GZ_src2)
  · rw [GZ_src0, GZ_dst0, portalZ_0, portalZ_1] at h; exact absurd h (by decide)
  · rw [pE_Z, belowLe_Z] at h
    have hiff := conn_iff_mem_of_step_closed (G := GZ) (S := {0, 2}) closed_Z h
    exact absurd hiff (by decide)

/-- 两轮历史：辐条恒 `σZ`，槽位森林恒 `FZ`，动作 `actOf`。 -/
def HZ : History (Fin 4) (Fin 4) 2 where
  spoke := fun _ _ => σZ
  forest := fun _ _ => FZ
  pref := fun e _ _ => actOf GZ σZ FZ e

theorem HZ_consistent : HZ.Consistent (G := GZ) := fun e b i => rfl

theorem HZ_pref_slot : HZ.pref (0 : Fin 4) 0 0 = Pref.project := by
  show actOf GZ σZ FZ (0 : Fin 4) = Pref.project
  exact actOf_project not_prefFindZ

/-- 孩子返回边集 `C = {e0}` 上两端辐条都在 `FZ` 且不重于 `max (w e0) (pE) = 5`。 -/
theorem Z_hCσ : ∀ f ∈ ({0} : Finset (Fin 4)),
    σZ (GZ.src f) ∈ FZ ∧
      GZ.weight (σZ (GZ.src f)) ≤ max (GZ.weight 0) (pE GZ σZ 0) ∧
      σZ (GZ.dst f) ∈ FZ ∧
      GZ.weight (σZ (GZ.dst f)) ≤ max (GZ.weight 0) (pE GZ σZ 0) := by
  intro f hf
  rw [Finset.mem_singleton] at hf
  subst hf
  have h1 : σZ (GZ.src 0) ∈ FZ := by rw [GZ_src0, σZ_0]; decide
  have h2 : GZ.weight (σZ (GZ.src 0)) ≤ max (GZ.weight 0) (pE GZ σZ 0) := by
    rw [GZ_src0, σZ_0, GZ_w1, maxZ]; norm_num
  have h3 : σZ (GZ.dst 0) ∈ FZ := by rw [GZ_dst0, σZ_1]; decide
  have h4 : GZ.weight (σZ (GZ.dst 0)) ≤ max (GZ.weight 0) (pE GZ σZ 0) := by
    rw [GZ_dst0, σZ_1, GZ_w2, maxZ]; norm_num
  exact ⟨h1, h2, h3, h4⟩

/-- `e0` 两端辐条的数据（`Z_hCσ` 在 `f = e0` 处）。 -/
theorem Z_heσ :
    σZ (GZ.src (0 : Fin 4)) ∈ FZ ∧
      GZ.weight (σZ (GZ.src 0)) ≤ max (GZ.weight 0) (pE GZ σZ 0) ∧
      σZ (GZ.dst (0 : Fin 4)) ∈ FZ ∧
      GZ.weight (σZ (GZ.dst 0)) ≤ max (GZ.weight 0) (pE GZ σZ 0) :=
  Z_hCσ 0 (Finset.mem_singleton_self 0)

/-- 子返回：门户图上 `e0` 一步把 `π(0) = 2` 与 `π(1) = 3` 连通（阈值 `w(e0) = 5`）。 -/
theorem Z_hconn : Conn (portalGraph GZ σZ) (belowLe GZ ({0} : Finset (Fin 4)) (GZ.weight 0))
    (portal GZ σZ (GZ.src 0)) (portal GZ σZ (GZ.dst 0)) := by
  rw [GZ_w0, GZ_src0, GZ_dst0, portalZ_0, portalZ_1]
  have hmem : (0 : Fin 4) ∈ belowLe GZ ({0} : Finset (Fin 4)) (5 : ℝ) :=
    belowLe_mem.mpr ⟨Finset.mem_singleton_self 0, by rw [GZ_w0]⟩
  have h := Conn.step (G := portalGraph GZ σZ) (0 : Fin 4) hmem
  rw [src_portalGraph, dst_portalGraph, GZ_src0, portalZ_0, GZ_dst0, portalZ_1] at h
  exact h

/-- **满足 `hFs` 的 `StepDataP` 见证**：`F₁ = F = FZ`，槽位森林即 `FZ`。 -/
noncomputable def demoZ : StepDataP (G := GZ) HZ (0 : Fin 4) FZ FZ (0 : Fin 2) (0 : Fin 2) where
  hcons := HZ_consistent
  hproj := HZ_pref_slot
  hfroz := fun _ => rfl
  hret := fun _ _ => le_refl FZ
  hsub := le_refl FZ
  C := {0}
  hinc := incZ
  hCF := by decide
  hCσ := Z_hCσ
  heσ := Z_heσ
  hconn := Z_hconn

/-- `hFs` 成立：`F₁ = FZ` 就是槽位 `(0,0)` 的森林。 -/
theorem demoZ_hFs : FZ ⊆ HZ.forest (0 : Fin 2) 0 := le_refl FZ

/-- `demoZ` 的边被支持（直接证明：`e0` 在阈值 `5` 下连通 `0–1`）。 -/
theorem demoZ_supported : supported GZ FZ (0 : Fin 4) := by
  show Conn GZ (belowLe GZ FZ (GZ.weight 0)) (GZ.src 0) (GZ.dst 0)
  rw [GZ_w0, belowLe_Z5, GZ_src0, GZ_dst0]
  have hmem : (0 : Fin 4) ∈ belowLe GZ FZ (5 : ℝ) :=
    belowLe_mem.mpr ⟨by decide, by rw [GZ_w0]⟩
  have h := Conn.step (G := GZ) (0 : Fin 4) hmem
  rw [belowLe_Z5, GZ_src0, GZ_dst0] at h
  exact h

/-- 同一结论经第 224 批接口得到（一致性核对）。 -/
theorem demoZ_supported_by_hFs : supported GZ FZ (0 : Fin 4) :=
  demoZ.supported_of_hFs demoZ_hFs

/-- 第 221 批的必要条件满足：`pE = 1 < 5 = w(e0)`。 -/
theorem demoZ_pE_lt : pE GZ σZ (0 : Fin 4) < GZ.weight 0 := by
  rw [pE_Z, GZ_w0]
  norm_num

/-- **第 225 批开放问题的答案**：存在满足 `hFs` 的 `StepDataP` 见证（其边被支持）。 -/
theorem exists_hFs :
    ∃ (H : History (Fin 4) (Fin 4) 2)
      (_D : StepDataP (G := GZ) H 0 FZ FZ 0 0),
      supported GZ FZ 0 ∧ FZ ⊆ H.forest 0 0 :=
  ⟨HZ, demoZ, demoZ_supported, demoZ_hFs⟩

end StepPHFs

end

end DLMST