/-
ChildConnWDemo.lean —— 第 207 批的见证：`SpansBelow` 版子证书接口非空洞

两个见证：

1. **正例** `GPath`（`V = Fin 4`、`E = Fin 4`）：父边 3 = `(0,3)`，父森林 `F₁ = S = {0,1,2}`
   是三段路径 `0–1–2–3` 的前两段；辐条 `σ 0 = 0`（边 0）、`σ 1 = σ 2 = 1`（边 1）、
   `σ 3 = 2`（边 2）。门户 `π(0) = 1`、`π(3) = 2`，子实例上边 0 把 `1` 与 `2` 连起来，
   所以子证书连通；逐 `S` 辐条界都 `≤ w(3) = 2`；投影有效 `p(3) = 2 ≤ 2`。
   于是 `supported GP SPath 3`（边 3 不在父森林里，支持靠子证书 + 辐条链）由
   `supported_of_childConnW` 产出；`demo_liftW` 同时展示第 1 条定理给出的
   「`∃ es ⊆ T`」提升链——`StepData.hlift` 的候选不再是原生数据。

2. **反例** 复用第 206 批 `Gloop`：`S = {0,1}`（两条自环）时投影有效（`p = 0 ≤ 1`）、
   逐 `S` 辐条界成立，但父边 2 不被支持，故子实例不连通两门户——
   `not_childConn_of_unsuppW`（`SpansBelow` 版）在该见证上非空洞。

诚实边界：正例的 `SpansBelow` 见证取 `F₁ = S` 本身（极大平凡），它证明的是接口
组合的**可实现性**；父方 `F₁` 是 MSF 的一般情形仍由 `IsMSFOf.spansBelow` 供给、
但未在此演示。B1 其余、B2、一般 Lemma 3.7 不变。
-/
import DLMST.ChildConnW
import DLMST.ChildTriggerDemo

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

open Classical

noncomputable section

namespace ChildConnWDemo

/-! ### 1. 正例：门户连通 ⟹ 父边支持 -/

/-- 路径图：边 0 = (0,1)、1 = (1,2)、2 = (2,3)、3 = (0,3)；权重 1、1、2、2。 -/
def GP : WGraph (Fin 4) (Fin 4) where
  endpoints e :=
    if e = 0 then (0, 1) else if e = 1 then (1, 2) else if e = 2 then (2, 3) else (0, 3)
  weight e := if e = 0 then 1 else if e = 1 then 1 else 2

/-- 辐条：`0 ↦ 边 0`、`1, 2 ↦ 边 1`、`3 ↦ 边 2`。 -/
def σP : Fin 4 → Fin 4 := fun x => if x = 0 then 0 else if x = 3 then 2 else 1

/-- 实例边集（父边的支撑路径）。 -/
def SPath : Finset (Fin 4) := {0, 1, 2}

/-- 辐条都关联自己的顶点。 -/
theorem hspP : ∀ x : Fin 4, incident GP x (σP x) := by
  intro x
  fin_cases x <;> simp [σP, incident, GP, WGraph.src, WGraph.dst]

/-- 辐条都落在实例集 `SPath` 内。 -/
theorem hσSP : ∀ x : Fin 4, σP x ∈ SPath := by
  intro x
  fin_cases x <;> simp [σP, SPath]

/-- 逐 `S` 辐条界：`S` 内每条边的两端辐条都不重于 `w(3) = 2`。 -/
theorem hspokeWP : ∀ f ∈ SPath, GP.weight (σP (GP.src f)) ≤ GP.weight 3 ∧
    GP.weight (σP (GP.dst f)) ≤ GP.weight 3 := by
  intro f hf
  fin_cases f <;> simp_all [SPath, GP, σP, WGraph.src, WGraph.dst]

/-- 投影有效：`p(3) = max{w(σ 0), w(σ 3)} = max 1 2 = 2 = w(3)`。 -/
theorem hpP : pE GP σP (3 : Fin 4) ≤ GP.weight 3 := by
  unfold pE pmax
  simp [GP, σP, WGraph.src, WGraph.dst]

/-- 门户 `π(0) = 1`。 -/
theorem portalP_zero : portal GP σP (0 : Fin 4) = 1 := by
  simp [portal, other, GP, σP, WGraph.src, WGraph.dst]

/-- 门户 `π(1) = 2`。 -/
theorem portalP_one : portal GP σP (1 : Fin 4) = 2 := by
  simp [portal, other, GP, σP, WGraph.src, WGraph.dst]

/-- 门户 `π(3) = 2`。 -/
theorem portalP_three : portal GP σP (3 : Fin 4) = 2 := by
  simp [portal, other, GP, σP, WGraph.src, WGraph.dst]

/-- 子证书连通：门户图上边 0 把 `π(0) = 1` 与 `π(1) = 2 = π(3)` 连起来。 -/
theorem hconnP :
    Conn (portalGraph GP σP) (SPath.filter fun f => GP.weight f ≤ GP.weight 3)
      (portal GP σP (GP.src 3)) (portal GP σP (GP.dst 3)) := by
  have hmem : (0 : Fin 4) ∈ SPath.filter (fun f => GP.weight f ≤ GP.weight 3) := by
    simp [SPath, GP]
  have hstep : Conn (portalGraph GP σP) (SPath.filter fun f => GP.weight f ≤ GP.weight 3)
      ((portalGraph GP σP).src 0) ((portalGraph GP σP).dst 0) :=
    Conn.step 0 hmem
  rw [src_portalGraph, dst_portalGraph] at hstep
  rw [show GP.src (0 : Fin 4) = 0 from rfl, show GP.dst (0 : Fin 4) = 1 from rfl] at hstep
  rw [show GP.src (3 : Fin 4) = 0 from rfl, show GP.dst (3 : Fin 4) = 3 from rfl]
  rw [portalP_zero, portalP_one] at hstep
  rw [portalP_zero, portalP_three]
  exact hstep

/-- **正例主结论**：边 3 不在父森林 `SPath` 里，却由子证书（门户连通 + 逐 `S` 辐条界
+ 投影有效）被支持。 -/
theorem demo_supported_W : supported GP SPath 3 := by
  obtain ⟨T, hT⟩ := childMSF_exists (G := GP) (σ := σP) SPath
  exact supported_of_childConnW (SpansBelow.refl SPath) hT hconnP hspP hσSP hspokeWP hpP

/-- **提升链构造**：`liftsLe_of_childConnW` 给出落在子 MSF 内的链 `es ⊆ T`——
`StepData.hlift` 的具体列表由子证书产出。 -/
theorem demo_liftW :
    ∃ T, IsMSFOf (portalGraph GP σP) SPath T ∧
      ∃ es : List (Fin 4), (∀ f ∈ es, f ∈ T) ∧
        LiftsLe GP σP SPath (GP.weight 3)
          (portal GP σP (GP.src 3)) es (portal GP σP (GP.dst 3)) := by
  obtain ⟨T, hT⟩ := childMSF_exists (G := GP) (σ := σP) SPath
  obtain ⟨es, hsub, hl⟩ :=
    liftsLe_of_childConnW (θ := GP.weight 3) hT hconnP hσSP hspokeWP
  exact ⟨T, hT, es, hsub, hl⟩

/-! ### 2. 反例：不支持 ⟹ 门户不连通（复用第 206 批 `Gloop`） -/

open ChildTriggerDemo

/-- 自环见证上的逐 `S` 辐条界（`S = {0,1}`，辐条权重都是 0 ≤ 1）。 -/
theorem hspokeW_loop : ∀ f ∈ Sloop, Gloop.weight (σL (Gloop.src f)) ≤ Gloop.weight 2 ∧
    Gloop.weight (σL (Gloop.dst f)) ≤ Gloop.weight 2 := by
  intro f hf
  have hf' : f = 0 ∨ f = 1 := by
    simpa [Sloop] using hf
  rcases hf' with rfl | rfl <;> simp [Gloop, σL, WGraph.src, WGraph.dst]

/-- 自环见证上投影有效：`p(2) = 0 ≤ 1 = w(2)`。 -/
theorem hpP_loop : pE Gloop σL (2 : Fin 3) ≤ Gloop.weight 2 := by
  unfold pE pmax
  simp [Gloop, σL, WGraph.src, WGraph.dst]

/-- **反例主结论**：`SpansBelow` 版触发接口在 `Gloop` 上非空洞——投影有效、子 MST
存在、辐条界成立，而不支持推出子实例不连通。 -/
theorem demo_triggerW :
    ∃ T, IsMSFOf (portalGraph Gloop σL) Sloop T ∧ ¬ supported Gloop Sloop 2 ∧
      ¬ Conn (portalGraph Gloop σL) (Sloop.filter fun f => Gloop.weight f ≤ Gloop.weight 2)
        (portal Gloop σL (Gloop.src 2)) (portal Gloop σL (Gloop.dst 2)) := by
  obtain ⟨T, hT⟩ := childMSF_exists (G := Gloop) (σ := σL) Sloop
  exact ⟨T, hT, demo_unsupp,
    not_childConn_of_unsuppW (SpansBelow.refl Sloop) hT demo_hsp demo_hσS
      hspokeW_loop hpP_loop demo_unsupp⟩

end ChildConnWDemo

end

end DLMST