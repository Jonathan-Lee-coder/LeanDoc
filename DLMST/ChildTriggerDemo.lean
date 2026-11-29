/-
ChildTriggerDemo.lean —— 第 206 批：递归触发的机检见证

第 205 批的 `not_childConn_of_unsupp`（父边不支持 ⟹ 子实例在阈值上不连通两门户）
此前**无见证演示**。本批补上：

* 一般引理 **`conn_eq_of_loop_only`**：若边集里全是自环（`src e = dst e`），则
  `Conn G F u v ⟹ u = v`——自环不连通任何两个不同顶点。这是 B8 系列里"没有连接
  就等于不支持"的最小机检形式。
* 见证图 `Gloop`：`V = Fin 2`、`E = Fin 3`，边 0、1 是自环（权重 0），边 2 是真边
  `(0, 1)`（权重 1）；辐条 `σL 0 = 0`、`σL 1 = 1`（各取自环）。
* `demo_unsupp`：边 2 不被支持（`belowLe {0,1} 1` 只有两条自环）。
* **`demo_trigger`**：子实例（门户图）在阈值 `w(2) = 1` 上**不连通**两个门户
  （门户是 `0` 与 `1`，儿童边是两条自环）——由 `not_childConn_of_unsupp` 产出，
  于是第 205 批的触发接口在该见证上非空洞。

诚实边界：见证很小，只证明「接口在该实例上可实现且结论为真」；论文递归里
一般实例的"子证书不连通"仍待实际子调用证明（B1 其余）、B2、一般 Lemma 3.7 不变。
-/
import DLMST.ChildTrigger

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

open Classical

noncomputable section

/-! ### 1. 自环集不连通不同顶点 -/

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : WGraph V E)

/-- 若 `F` 里全是自环，则 `Conn G F u v ⟹ u = v`。 -/
theorem conn_eq_of_loop_only {F : Finset E} (hloop : ∀ e ∈ F, G.src e = G.dst e) {u v : V}
    (h : Conn G F u v) : u = v := by
  induction h with
  | refl => rfl
  | step e he => exact hloop e he
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### 2. 见证图 -/

namespace ChildTriggerDemo

/-- 两条自环（0、1）+ 一条真边（2：(0,1)）。 -/
def Gloop : WGraph (Fin 2) (Fin 3) where
  endpoints e := if e = 0 then (0, 0) else if e = 1 then (1, 1) else (0, 1)
  weight e := if e = 2 then 1 else 0

/-- 辐条：顶点 0 取自环 0，顶点 1 取自环 1。 -/
def σL : Fin 2 → Fin 3 := fun x => if x = 0 then 0 else 1

/-- 实例边集：两条自环。 -/
def Sloop : Finset (Fin 3) := {0, 1}

/-- 边 2 的两个门户是 `0` 与 `1`（不同）。 -/
theorem demo_portal_ne : portal Gloop σL (Gloop.src 2) ≠ portal Gloop σL (Gloop.dst 2) := by
  simp [portal, other, Gloop, σL, WGraph.src, WGraph.dst]

/-- 辐条都关联自己的顶点。 -/
theorem demo_hsp : ∀ x : Fin 2, incident Gloop x (σL x) := by
  intro x
  fin_cases x <;> simp [σL, incident, Gloop, WGraph.src, WGraph.dst]

/-- 辐条都落在实例集 `Sloop` 内。 -/
theorem demo_hσS : ∀ x : Fin 2, σL x ∈ Sloop := by
  intro x
  fin_cases x <;> simp [σL, Sloop]

/-- 辐条都不重于边 2（权重 0 ≤ 1）。 -/
theorem demo_hσB : ∀ x : Fin 2, Gloop.weight (σL x) ≤ Gloop.weight 2 := by
  intro x
  fin_cases x <;> simp [σL, Gloop]

/-- 边 2 不被支持：`belowLe Sloop 1` 里只有两条自环。 -/
theorem demo_unsupp : ¬ supported Gloop Sloop 2 := by
  intro h
  have hloop : ∀ e ∈ Sloop.filter (fun g => Gloop.weight g ≤ Gloop.weight 2),
      Gloop.src e = Gloop.dst e := by
    intro e he
    have h1 : e = 0 ∨ e = 1 := by
      have := (Finset.mem_filter.mp he).1
      simp [Sloop] at this
      exact this
    rcases h1 with rfl | rfl <;> simp [Gloop, WGraph.src, WGraph.dst]
  have huniq := conn_eq_of_loop_only (G := Gloop) hloop h
  simp [Gloop, WGraph.src, WGraph.dst] at huniq

/-- **触发见证**：不支持 + 子实例在阈值上不连通，二者同真。 -/
theorem demo_trigger :
    ∃ T, IsMSFOf (portalGraph Gloop σL) Sloop T ∧
      ¬ supported Gloop Sloop 2 ∧
      ¬ Conn (portalGraph Gloop σL) (Sloop.filter fun f => Gloop.weight f ≤ Gloop.weight 2)
        (portal Gloop σL (Gloop.src 2)) (portal Gloop σL (Gloop.dst 2)) := by
  obtain ⟨T, hT⟩ := childMSF_exists (G := Gloop) (σ := σL) Sloop
  exact ⟨T, hT, demo_unsupp,
    not_childConn_of_unsupp (SpansBelow.refl Sloop) hT demo_hsp demo_hσS demo_hσB demo_unsupp⟩

end ChildTriggerDemo

end

end DLMST