/-
CutCharacterization.lean —— 第 228 批：支持性的割刻画（「支持 ⇔ 不存在割证书」）

第 227 批的 `conn_iff_mem_of_step_closed` 只给了一个方向：割闭合 ⇒ 连通保持。本批补全双向：

* `not_conn_of_step_closed`：割闭合且 `u ∈ S`、`v ∉ S` ⇒ 不连通（否定形式）；
* `not_supported_of_cut`：`belowLe G F (w e)` 上的割闭合把 `e` 的两端分开 ⇒ `e` 不被支持；
* `exists_cut_of_not_supported`：**逆向构造**——若 `e` 不被支持，则
  `S = {v | Conn G (belowLe …) (src e) v}`（源点在该阈值子图里的可达集）就是割证书：
  沿任意阈值内边的成员关系保持（正反两向都已证），源点在 `S` 内（自反），终点不在（否则被支持）；
* `supported_iff_no_cut`：把两者合成为完整刻画——`e` 被支持当且仅当不存在分开其两端的阈值割。

两个实例把刻画的两侧同时钉住：`demoZ`（227 批，被支持）**不存在**割证书（`demoZ_no_cut`）；
`demoQ`（222 批，不被支持）存在割证书（`demoQ_cut`，接口由不支持的否定直接给出），
其中具体割 `S = {0,1}` 与 `belowLe_Q = {3}` 逐点复核（`demoQ_cut_explicit`），并反推
`demoQ_unsupp_by_cut`——割证书与直接计算两条路线在同一见证上互证（`cut_sharp` 打包两侧）。

B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPHFs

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
  {G : WGraph V E} {F : Finset E} {e : E}

/-- **割闭合排斥连通（否定形式）**：若 `F` 的每条边两端关于 `S` 同进同出，而 `u` 在 `S` 内、
`v` 在 `S` 外，则 `u`、`v` 在 `F` 上不连通。 -/
theorem not_conn_of_step_closed {S : Finset V}
    (hF : ∀ g ∈ F, (G.src g ∈ S ↔ G.dst g ∈ S)) {u v : V}
    (h : Conn G F u v) (hu : u ∈ S) (hv : v ∉ S) : False :=
  hv ((conn_iff_mem_of_step_closed hF h).mp hu)

/-- **割证书 ⇒ 不被支持**：阈值子图 `belowLe G F (w e)` 的边都关于 `S` 闭合，且 `e` 的源点在 `S`
内、终点在 `S` 外，则 `e` 不被 `F` 支持。 -/
theorem not_supported_of_cut {S : Finset V}
    (hcl : ∀ g ∈ belowLe G F (G.weight e), (G.src g ∈ S ↔ G.dst g ∈ S))
    (hs : G.src e ∈ S) (hd : G.dst e ∉ S) : ¬ supported G F e :=
  fun hsupp => hd ((conn_iff_mem_of_step_closed hcl hsupp).mp hs)

/-- **不被支持 ⇒ 存在割证书**：取源点在阈值子图中的可达集作为 `S`。 -/
theorem exists_cut_of_not_supported (h : ¬ supported G F e) :
    ∃ S : Finset V,
      (∀ g ∈ belowLe G F (G.weight e), (G.src g ∈ S ↔ G.dst g ∈ S)) ∧
        G.src e ∈ S ∧ G.dst e ∉ S := by
  classical
  refine ⟨Finset.univ.filter (fun v => Conn G (belowLe G F (G.weight e)) (G.src e) v),
    ?_, ?_, ?_⟩
  · intro g hg
    constructor
    · intro hs
      obtain ⟨-, hconn⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconn.trans (Conn.step g hg)⟩
    · intro hd
      obtain ⟨-, hconn⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconn.trans (Conn.step g hg).symm⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Conn.refl (G.src e)⟩
  · intro hmem
    exact h (Finset.mem_filter.mp hmem).2

/-- **支持性的割刻画**：`e` 被 `F` 支持当且仅当不存在把 `e` 两端分开、且在阈值子图上闭合的割。 -/
theorem supported_iff_no_cut :
    supported G F e ↔ ¬ ∃ S : Finset V,
      (∀ g ∈ belowLe G F (G.weight e), (G.src g ∈ S ↔ G.dst g ∈ S)) ∧
        G.src e ∈ S ∧ G.dst e ∉ S := by
  constructor
  · rintro hsupp ⟨S, hcl, hs, hd⟩
    exact hd ((conn_iff_mem_of_step_closed hcl hsupp).mp hs)
  · intro hno
    by_contra hns
    exact hno (exists_cut_of_not_supported hns)

namespace CutDemo

open StepPHFs

/-- 227 批的 `demoZ`：其被跟踪边被支持，故**无**割证书。 -/
theorem demoZ_no_cut : ¬ ∃ S : Finset (Fin 4),
    (∀ g ∈ belowLe GZ FZ (GZ.weight 0), (GZ.src g ∈ S ↔ GZ.dst g ∈ S)) ∧
      GZ.src (0 : Fin 4) ∈ S ∧ GZ.dst (0 : Fin 4) ∉ S :=
  supported_iff_no_cut.mp demoZ_supported

/-- 222 批的 `demoQ`：其被跟踪边不被支持，割证书由逆向构造给出。 -/
theorem demoQ_cut : ∃ S : Finset (Fin 4),
    (∀ g ∈ belowLe StepPDemo.GQ ({1, 2, 3} : Finset (Fin 4)) (StepPDemo.GQ.weight 0),
      (StepPDemo.GQ.src g ∈ S ↔ StepPDemo.GQ.dst g ∈ S)) ∧
      StepPDemo.GQ.src (0 : Fin 4) ∈ S ∧ StepPDemo.GQ.dst (0 : Fin 4) ∉ S :=
  exists_cut_of_not_supported StepPDemo.demoQ_unsupp

/-- 具体割 `S = {0,1}`：阈值内只剩 `e3 = 2–3`，其两端都在 `S` 外（闭合真空成立），
而 `e0` 的源点 `0` 在 `S` 内、终点 `1` 在 `S` 外。 -/
theorem demoQ_cut_explicit :
    (∀ g ∈ belowLe StepPDemo.GQ ({1, 2, 3} : Finset (Fin 4)) (StepPDemo.GQ.weight 0),
      (StepPDemo.GQ.src g ∈ ({0, 2, 3} : Finset (Fin 4)) ↔
        StepPDemo.GQ.dst g ∈ ({0, 2, 3} : Finset (Fin 4)))) ∧
      StepPDemo.GQ.src (0 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) ∧
      StepPDemo.GQ.dst (0 : Fin 4) ∉ ({0, 2, 3} : Finset (Fin 4)) := by
  have hbl : belowLe StepPDemo.GQ ({1, 2, 3} : Finset (Fin 4)) (StepPDemo.GQ.weight 0)
      = {3} := by
    rw [StepPDemo.GQ_w0]
    exact StepPDemo.belowLe_Q
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rw [hbl, Finset.mem_singleton] at hg
    subst hg
    rw [StepPDemo.GQ_src3, StepPDemo.GQ_dst3]
    decide
  · rw [StepPDemo.GQ_src0]
    decide
  · rw [StepPDemo.GQ_dst0]
    decide

/-- 割证书路线与 222 批的直接计算互证：同一见证边经割证书重证不被支持。 -/
theorem demoQ_unsupp_by_cut :
    ¬ supported StepPDemo.GQ ({1, 2, 3} : Finset (Fin 4)) (0 : Fin 4) :=
  not_supported_of_cut demoQ_cut_explicit.1 demoQ_cut_explicit.2.1 demoQ_cut_explicit.2.2

/-- 刻画两侧的锐性：`demoZ` 无割（被支持），`demoQ` 有割（不被支持）。 -/
theorem cut_sharp :
    (¬ ∃ S : Finset (Fin 4),
      (∀ g ∈ belowLe GZ FZ (GZ.weight 0), (GZ.src g ∈ S ↔ GZ.dst g ∈ S)) ∧
        GZ.src (0 : Fin 4) ∈ S ∧ GZ.dst (0 : Fin 4) ∉ S) ∧
    (∃ S : Finset (Fin 4),
      (∀ g ∈ belowLe StepPDemo.GQ ({1, 2, 3} : Finset (Fin 4)) (StepPDemo.GQ.weight 0),
        (StepPDemo.GQ.src g ∈ S ↔ StepPDemo.GQ.dst g ∈ S)) ∧
        StepPDemo.GQ.src (0 : Fin 4) ∈ S ∧ StepPDemo.GQ.dst (0 : Fin 4) ∉ S) :=
  ⟨demoZ_no_cut, demoQ_cut⟩

end CutDemo

end

end DLMST