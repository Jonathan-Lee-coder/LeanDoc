/-
ConnThreshold.lean —— 第 226 批：`belowLe` 阈值连通的一般工具

门户系列（218–225）反复用到三类重写：把阈值抬高、把森林放大、把一条边插进阈值子图。
本批把它们收成具名定理，供后续 B1 组装使用：

* 阈值单调性复用既有 `conn_belowLe_mono`（Rounds.lean）；
* `conn_belowLe_subset`：森林的单调性（`Conn.mono` + `belowLe_subset`）；
* `belowLe_insert`：插入一条边的显式公式；`conn_belowLe_insert`／`conn_belowLe_insert_ends`；
* `supported_of_conn_belowLe`：低阈值连通 ⟹ 被支持（阈值抬到 `w(e)`）；
* `conn_belowLe_empty_iff`：空森林的阈值子图只连自反。

另有机检小例：`GQ` 上 `e3` 在阈值 `5` 下连通其端点、`belowLe GQ {3} 1 = {3}` 等直接由工具得到
（与第 222 批手写的 `demoQ_hconn'` 一致）。B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPNecessity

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

/-- **森林单调性**：`F` 下的阈值连通在 `F ⊆ F'` 下保持。 -/
theorem conn_belowLe_subset {F F' : Finset E} {θ : ℝ} (hF : F ⊆ F') {u v : V}
    (h : Conn G (belowLe G F θ) u v) : Conn G (belowLe G F' θ) u v :=
  Conn.mono (belowLe_subset hF θ) h

/-- 插入一条边的阈值子图公式。 -/
theorem belowLe_insert (e : E) (F : Finset E) (θ : ℝ) :
    belowLe G (insert e F) θ =
      if G.weight e ≤ θ then insert e (belowLe G F θ) else belowLe G F θ := by
  simp only [belowLe, Finset.filter_insert]

/-- 轻边插入不破坏阈值连通。 -/
theorem conn_belowLe_insert {F : Finset E} {θ : ℝ} (e : E) (he : G.weight e ≤ θ) {u v : V}
    (h : Conn G (belowLe G F θ) u v) : Conn G (belowLe G (insert e F) θ) u v :=
  conn_belowLe_subset (Finset.subset_insert e F) h

/-- 轻边的两端在插入后的阈值子图里一步连通。 -/
theorem conn_belowLe_insert_ends {F : Finset E} {θ : ℝ} (e : E) (he : G.weight e ≤ θ) :
    Conn G (belowLe G (insert e F) θ) (G.src e) (G.dst e) :=
  Conn.step e (belowLe_mem.mpr ⟨Finset.mem_insert_self e F, he⟩)

/-- **低阈值连通 ⟹ 被支持**：阈值抬到 `w(e)` 即得 `supported`。 -/
theorem supported_of_conn_belowLe {F : Finset E} {θ : ℝ} {e : E}
    (h : Conn G (belowLe G F θ) (G.src e) (G.dst e)) (hθ : θ ≤ G.weight e) :
    supported G F e :=
  show Conn G (belowLe G F (G.weight e)) (G.src e) (G.dst e) from
    conn_belowLe_mono F θ (G.weight e) hθ h

/-- 空森林的阈值子图只连自反。 -/
theorem conn_belowLe_empty_iff {θ : ℝ} {u v : V} :
    Conn G (belowLe G ∅ θ) u v ↔ u = v := by
  constructor
  · intro h
    rw [belowLe_empty_gen] at h
    exact conn_empty_eq h
  · rintro rfl
    exact Conn.refl u

end

end DLMST