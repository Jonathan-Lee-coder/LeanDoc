/-
StepPWitness.lean —— 第 222 批：门户接口非空真的见证（`¬supported` 与 `badFor` 同时成立）

第 220／221 批把门户接口的「有效投影」一侧封死：`pE ≤ w(e)` 时 `StepDataP` 自身推出
`supported`，且 `pE = w(e)` 亦不可能（子森林在槽位森林内时）。本批给出**另一侧**的第一个
非空真见证：`pE > w(e)`（无效投影）时，`StepDataP` 可以存在、`e` 可以不被支持、而
`StepDataP.badFor` 真的推出 `badFor`。

* 一般引理 `conn_of_endpoints_mem`：若 `F` 每条边的两端都在顶点集 `S` 内，则
  `Conn G F u v ⟹ (u ∈ S ↔ v ∈ S)`——单边集不连通跨割顶点的最小形式；
* `belowLe_empty_gen`：空森林的阈值边集为空（一般图版本，供本文件与后续复用）；
* 见证图 `GQ`（4 顶点 4 边）：`e0 = 0–1` 权 `5`（被跟踪）、`e1 = 0–2` 权 `10`、
  `e2 = 1–3` 权 `10`（两条重辐条）、`e3 = 2–3` 权 `1`（子返回的轻边）；辐条
  `σQ(0) = e1`、`σQ(1) = e2`、`σQ(2) = σQ(3) = e3`，门户 `0 ↦ 2`、`1 ↦ 3`；
* 单轮 `History QH`（`t = 2`）：辐条恒 `σQ`，槽位 `(0,0)` 森林 `∅`、其余轮森林
  `{1,2,3}`（`hret` 全靠后者），`pref := actOf`（一致性为 `rfl`）；
* `demoQ : StepDataP GQ QH 0 {1,2,3} {1,2,3} 0 0`：`C = {3}`、阈值 `max 5 10 = 10`；
* `demoQ_unsupp`：`e0` 在 `{1,2,3}≤5` 上不被支持（阈值内只剩 `e3`，它连的是 2–3），
  故 `demoQ_badFor : QH.badFor 0 (0,0)` 非空真——门户接口在无效投影分支上确实可用。

诚实边界：见证很小，只说明接口在该实例上可实现；论文递归本身不保证这样的实例与子返回
（B1／B7），B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPSharp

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

/-- 空森林的阈值边集为空（一般图版本；`NoReturn.belowLe_empty` 是 `Gpar` 专用）。 -/
theorem belowLe_empty_gen (θ : ℝ) :
    belowLe G (∅ : Finset E) θ = ∅ := by
  show (∅ : Finset E).filter (fun e => G.weight e ≤ θ) = ∅
  simp

/-- **跨割不连通**：若 `F` 每条边的两端都在 `S` 内，则 `Conn G F u v` 蕴含 `u ∈ S ↔ v ∈ S`。 -/
theorem conn_of_endpoints_mem {F : Finset E} {S : Finset V}
    (hS : ∀ e ∈ F, G.src e ∈ S ∧ G.dst e ∈ S) {u v : V}
    (h : Conn G F u v) : u ∈ S ↔ v ∈ S := by
  induction h with
  | refl => exact Iff.rfl
  | step e he => exact ⟨fun _ => (hS e he).2, fun _ => (hS e he).1⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

namespace StepPDemo

/-! ### 见证图 -/

/-- 4 顶点 4 边：`e0 = 0–1` 权 5（被跟踪）、`e1 = 0–2` 权 10、`e2 = 1–3` 权 10、
`e3 = 2–3` 权 1（子返回轻边）。 -/
def GQ : WGraph (Fin 4) (Fin 4) where
  endpoints e :=
    if e = 0 then (0, 1) else if e = 1 then (0, 2) else if e = 2 then (1, 3) else (2, 3)
  weight e := if e = 0 then 5 else if e = 3 then 1 else 10

theorem GQ_src0 : GQ.src (0 : Fin 4) = 0 := by decide
theorem GQ_dst0 : GQ.dst (0 : Fin 4) = 1 := by decide
theorem GQ_src1 : GQ.src (1 : Fin 4) = 0 := by decide
theorem GQ_dst1 : GQ.dst (1 : Fin 4) = 2 := by decide
theorem GQ_src2 : GQ.src (2 : Fin 4) = 1 := by decide
theorem GQ_dst2 : GQ.dst (2 : Fin 4) = 3 := by decide
theorem GQ_src3 : GQ.src (3 : Fin 4) = 2 := by decide
theorem GQ_dst3 : GQ.dst (3 : Fin 4) = 3 := by decide

theorem GQ_w0 : GQ.weight (0 : Fin 4) = 5 := rfl
theorem GQ_w1 : GQ.weight (1 : Fin 4) = 10 := rfl
theorem GQ_w2 : GQ.weight (2 : Fin 4) = 10 := rfl
theorem GQ_w3 : GQ.weight (3 : Fin 4) = 1 := rfl

/-- 辐条：`σQ(0) = e1`、`σQ(1) = e2`、`σQ(2) = σQ(3) = e3`。 -/
def σQ : Fin 4 → Fin 4 := fun x => if x = 0 then 1 else if x = 1 then 2 else 3

theorem σQ_0 : σQ (0 : Fin 4) = 1 := by decide
theorem σQ_1 : σQ (1 : Fin 4) = 2 := by decide
theorem σQ_2 : σQ (2 : Fin 4) = 3 := by decide
theorem σQ_3 : σQ (3 : Fin 4) = 3 := by decide

/-- 门户：`0 ↦ 2`、`1 ↦ 3`、`2 ↦ 3`、`3 ↦ 2`。 -/
theorem portalQ_0 : portal GQ σQ (0 : Fin 4) = 2 := by
  rw [portal, other, σQ_0, GQ_src1]
  decide

theorem portalQ_1 : portal GQ σQ (1 : Fin 4) = 3 := by
  rw [portal, other, σQ_1, GQ_src2]
  decide

theorem portalQ_2 : portal GQ σQ (2 : Fin 4) = 3 := by
  rw [portal, other, σQ_2, GQ_src3]
  decide

theorem portalQ_3 : portal GQ σQ (3 : Fin 4) = 2 := by
  rw [portal, other, σQ_3, GQ_src3]
  decide

/-- 每条辐条都接在自己的顶点上。 -/
theorem incQ : ∀ x : Fin 4, incident GQ x (σQ x) := by
  intro x
  fin_cases x
  · change incident GQ (0 : Fin 4) (σQ 0)
    rw [σQ_0]
    exact Or.inl GQ_src1
  · change incident GQ (1 : Fin 4) (σQ 1)
    rw [σQ_1]
    exact Or.inl GQ_src2
  · change incident GQ (2 : Fin 4) (σQ 2)
    rw [σQ_2]
    exact Or.inl GQ_src3
  · change incident GQ (3 : Fin 4) (σQ 3)
    rw [σQ_3]
    exact Or.inr GQ_dst3

/-- 阈值投影：`pE GQ σQ 0 = max 10 10 = 10`。 -/
theorem pE_Q_zero : pE GQ σQ (0 : Fin 4) = 10 := by
  unfold pE pmax
  rw [GQ_src0, GQ_dst0, σQ_0, σQ_1, GQ_w1, GQ_w2]
  norm_num

theorem maxW_Q : max (GQ.weight (0 : Fin 4)) (pE GQ σQ (0 : Fin 4)) = 10 := by
  rw [pE_Q_zero, GQ_w0]
  norm_num

/-! ### 单轮历史 -/

/-- 两轮历史：辐条恒 `σQ`；槽位 `(0,0)` 森林 `∅`，其余 `{1,2,3}`；动作 `actOf`。 -/
def QH : History (Fin 4) (Fin 4) 2 where
  spoke := fun _ _ => σQ
  forest := fun b i => if b.val + i.val = 0 then ∅ else {1, 2, 3}
  pref := fun e b i =>
    actOf GQ σQ (if b.val + i.val = 0 then ∅ else {1, 2, 3}) e

/-- 槽位森林 `(0,0)` 是空集。 -/
theorem QH_forest_00 : QH.forest 0 0 = ∅ := rfl

/-- 轮 `(0,1)` 的森林是 `{1,2,3}`（`b + i = 1 ≠ 0`）。 -/
theorem QH_forest_01 : QH.forest 0 1 = {1, 2, 3} := by
  show (if (0 : Fin 2).val + (1 : Fin 2).val = 0 then ∅ else ({1, 2, 3} : Finset (Fin 4))) = {1, 2, 3}
  rw [if_neg (by decide)]

/-- `hret` 用的一般形式：`i` 的序号 `≥ 1` 时森林为 `{1,2,3}`。 -/
theorem QH_forest_other (i : Fin 2) (hi : (1 : ℕ) ≤ i.val) :
    QH.forest 0 i = {1, 2, 3} := by
  show (if (0 : Fin 2).val + i.val = 0 then ∅ else ({1, 2, 3} : Finset (Fin 4))) = {1, 2, 3}
  rw [if_neg (by
    show ¬(((0 : Fin 2)).val + i.val = 0)
    rw [Fin.val_zero, Nat.zero_add]
    omega)]

/-- 历史一致：动作就是该轮状态的 `actOf`。 -/
theorem QH_consistent : QH.Consistent (G := GQ) := fun e b i => rfl

/-! ### 槽位无首选 `find` -/

/-- 空森林、门户 `2 ≠ 3`、辐条关联 ⟹ 槽位 `(0,0)` 无 `find`。 -/
theorem not_prefFindQ : ¬ prefFind GQ σQ (∅ : Finset (Fin 4)) (0 : Fin 4) := by
  intro h
  rcases h with h | h | h | h
  · rw [GQ_src0] at h
    exact h (incQ 0)
  · rw [GQ_dst0] at h
    exact h (incQ 1)
  · rw [GQ_src0, GQ_dst0, portalQ_0, portalQ_1] at h
    exact absurd h (by decide)
  · rw [belowLe_empty_gen] at h
    exact absurd (conn_empty_eq h) (by decide)

/-- 槽位动作为 `project`。 -/
theorem QH_pref_slot : QH.pref 0 0 0 = Pref.project := by
  show actOf GQ σQ (if (0 : Fin 2).val + (0 : Fin 2).val = 0 then ∅ else {1, 2, 3}) (0 : Fin 4) = Pref.project
  rw [if_pos (by decide)]
  exact actOf_project not_prefFindQ

/-! ### 接口各项条件 -/

/-- `C = {3}` 内边的两端辐条在 `F₁` 里且不重于 `max 5 10 = 10`。 -/
theorem demoQ_hCσ' : ∀ f ∈ ({3} : Finset (Fin 4)),
    σQ (GQ.src f) ∈ ({1, 2, 3} : Finset (Fin 4)) ∧
      GQ.weight (σQ (GQ.src f)) ≤ max (GQ.weight 0) (pE GQ σQ 0) ∧
      σQ (GQ.dst f) ∈ ({1, 2, 3} : Finset (Fin 4)) ∧
      GQ.weight (σQ (GQ.dst f)) ≤ max (GQ.weight 0) (pE GQ σQ 0) := by
  intro f hf
  simp only [Finset.mem_singleton] at hf
  subst hf
  refine ⟨by rw [GQ_src3, σQ_2]; decide, ?_, by rw [GQ_dst3, σQ_3]; decide, ?_⟩
  · rw [GQ_src3, σQ_2, GQ_w3, maxW_Q]
    norm_num
  · rw [GQ_dst3, σQ_3, GQ_w3, maxW_Q]
    norm_num

/-- `e0` 两端的辐条（`e1`、`e2`，权重 `10`）在 `F₁` 里且不重于 `10`。 -/
theorem demoQ_heσ' :
    σQ (GQ.src 0) ∈ ({1, 2, 3} : Finset (Fin 4)) ∧
      GQ.weight (σQ (GQ.src 0)) ≤ max (GQ.weight 0) (pE GQ σQ 0) ∧
      σQ (GQ.dst 0) ∈ ({1, 2, 3} : Finset (Fin 4)) ∧
      GQ.weight (σQ (GQ.dst 0)) ≤ max (GQ.weight 0) (pE GQ σQ 0) := by
  have h1 : σQ (GQ.src 0) ∈ ({1, 2, 3} : Finset (Fin 4)) := by
    rw [GQ_src0, σQ_0]; decide
  have h2 : GQ.weight (σQ (GQ.src 0)) ≤ max (GQ.weight 0) (pE GQ σQ 0) := by
    rw [GQ_src0, σQ_0, GQ_w1, maxW_Q]
  have h3 : σQ (GQ.dst 0) ∈ ({1, 2, 3} : Finset (Fin 4)) := by
    rw [GQ_dst0, σQ_1]; decide
  have h4 : GQ.weight (σQ (GQ.dst 0)) ≤ max (GQ.weight 0) (pE GQ σQ 0) := by
    rw [GQ_dst0, σQ_1, GQ_w2, maxW_Q]
  exact ⟨h1, h2, h3, h4⟩

/-- 子返回：门户图上 `e3` 一步把 `π(0) = 2` 与 `π(1) = 3` 连通（阈值 `w(e0) = 5`）。 -/
theorem demoQ_hconn' : Conn (portalGraph GQ σQ) (belowLe GQ ({3} : Finset (Fin 4)) (GQ.weight 0))
    (portal GQ σQ (GQ.src 0)) (portal GQ σQ (GQ.dst 0)) := by
  rw [GQ_w0, GQ_src0, GQ_dst0, portalQ_0, portalQ_1]
  have hmem : (3 : Fin 4) ∈ belowLe GQ ({3} : Finset (Fin 4)) (5 : ℝ) :=
    belowLe_mem.mpr ⟨by decide, by rw [GQ_w3]; norm_num⟩
  have h := Conn.step (G := portalGraph GQ σQ) (3 : Fin 4) hmem
  rw [src_portalGraph, dst_portalGraph, GQ_src3, portalQ_2, GQ_dst3, portalQ_3] at h
  exact h.symm

/-- **`StepDataP` 的非空真实例**：无效投影（`pE = 10 > 5 = w(e0)`）下接口可居留。 -/
noncomputable def demoQ : StepDataP (G := GQ) QH (0 : Fin 4)
    ({1, 2, 3} : Finset (Fin 4)) ({1, 2, 3} : Finset (Fin 4))
    (0 : Fin 2) (0 : Fin 2) where
  hcons := QH_consistent
  hproj := QH_pref_slot
  hfroz := fun _ => rfl
  hret := fun i hi => by
    show ({1, 2, 3} : Finset (Fin 4)) ⊆ QH.forest 0 i
    rw [QH_forest_other i hi]
  hsub := fun _ hx => hx
  C := {3}
  hinc := incQ
  hCF := by decide
  hCσ := demoQ_hCσ'
  heσ := demoQ_heσ'
  hconn := demoQ_hconn'

/-! ### 非支持与非空真 `badFor` -/

/-- 阈值 `5` 上子森林只剩 `{3}`（`e1`、`e2` 权 `10` 超阈）。 -/
theorem belowLe_Q : belowLe GQ ({1, 2, 3} : Finset (Fin 4)) (5 : ℝ) = {3} := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro f hf
    rw [belowLe_mem] at hf
    fin_cases f
    · simp at hf
    · exfalso
      have hw := hf.2
      change GQ.weight (1 : Fin 4) ≤ (5 : ℝ) at hw
      rw [GQ_w1] at hw
      norm_num at hw
    · exfalso
      have hw := hf.2
      change GQ.weight (2 : Fin 4) ≤ (5 : ℝ) at hw
      rw [GQ_w2] at hw
      norm_num at hw
    · exact Finset.mem_singleton.mpr (by decide)
  · intro f hf
    rw [Finset.mem_singleton] at hf
    subst hf
    rw [belowLe_mem]
    exact ⟨by decide, by rw [GQ_w3]; norm_num⟩

/-- **`e0` 不被支持**：阈值内只有 `e3 = 2–3`，跨不过 `{0,2,3}` 与 `1` 的割。 -/
theorem demoQ_unsupp : ¬ supported GQ ({1, 2, 3} : Finset (Fin 4)) (0 : Fin 4) := by
  show ¬ Conn GQ (belowLe GQ ({1, 2, 3} : Finset (Fin 4)) (GQ.weight 0))
    (GQ.src 0) (GQ.dst 0)
  rw [GQ_w0, belowLe_Q, GQ_src0, GQ_dst0]
  intro h
  have hmem : ∀ f ∈ ({3} : Finset (Fin 4)),
      GQ.src f ∈ ({0, 2, 3} : Finset (Fin 4)) ∧ GQ.dst f ∈ ({0, 2, 3} : Finset (Fin 4)) := by
    intro f hf
    rw [Finset.mem_singleton] at hf
    subst hf
    exact ⟨by rw [GQ_src3]; decide, by rw [GQ_dst3]; decide⟩
  have hiff := conn_of_endpoints_mem hmem h
  have h0 : (0 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) := by decide
  have h1 : (1 : Fin 4) ∉ ({0, 2, 3} : Finset (Fin 4)) := by decide
  exact h1 (hiff.mp h0)

/-- **非空真触发**：门户接口真的在该见证上推出 `badFor`。 -/
theorem demoQ_badFor : QH.badFor (0 : Fin 4) ((0 : Fin 2), (0 : Fin 2)) :=
  demoQ.badFor demoQ_unsupp

/-- 接口推出的父方连通（阈值 `10`）。 -/
theorem demoQ_conn : Conn GQ
    (belowLe GQ ({1, 2, 3} : Finset (Fin 4)) (max (GQ.weight 0) (pE GQ σQ 0)))
    (GQ.src 0) (GQ.dst 0) :=
  StepDataP.conn demoQ

/-- 阈值确实高于 `w(e0)`（与第 220／221 批的有效投影分支相反）。 -/
theorem demoQ_threshold : GQ.weight (0 : Fin 4) < max (GQ.weight 0) (pE GQ σQ 0) := by
  rw [maxW_Q, GQ_w0]
  norm_num

end StepPDemo

end

end DLMST