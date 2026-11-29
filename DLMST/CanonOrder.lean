/-
# 第一百九十五批：环境序前提 `hord` 的消除——整条扫描弧在规范权序下（CanonOrder）

第 193 批的 `scanOfSlot_sorted`／`scanOfSlot_process` 与第 192 批的 `answerMST_wsum_eq_scan` 都带
前提 `hord : ∀ e f, e ≤ f → w(e) ≤ w(f)`（「环境边序与权重相容」），并在第 166 批被指认为
**建模约定**（用户实例化 `WGraph` 时自选 `LinearOrder E`）。本批把整条弧搬进**规范权序**
`weightOrder G`（第 166 批：权重优先、同权按枚举下标破 tie）的作用域内，于是 `hord` 成为定理：

* `scanCanon`／`preFCanon` —— 在规范权序下求值的轮次表与前缀森林（序被钉进定义）；
* `canon_hord` —— 规范权序下 `hord` 成立（`weightOrder_weight_le`）；
* `canon_scanCanon_sorted` —— 每轮有序在此序下直接成立；
* `canon_rank_process` —— `rankSlot`（第 194 批）作槽时扫描过程的 MSF／`U = ∅`／逐轮三件全成立；
* `canon_answer_eq_scan` —— §4 的 `answerMST` 权重 = 任一单调槽的扫描终点森林权重；
* **`exists_answer_eq_scan`** —— 一份调度（按权排名）同时给出：扫描过程两项 + §4 答案与扫描终点同权；
* `demo_G4_answer_eq_scan` —— 运行例 `G4` 上把该存在式求值（槽空间 `Fin (2^2)`）。

诚实口径：本批删掉的是**建模者选序**这一前提（`hord`），办法是固定取算法本来就用的规范权序；
`t^2 > |E|`（`hcard`，排名槽的合法性）仍在，`hPE`／`hP`／`hconn`（实例规格）仍在。
B1（§3.6 与 §4 的过程不同构）、B2（无 RAM 模型）、一般 Lemma 3.7 的驱动联合产出不变。
-/
import DLMST.RankSlot
import DLMST.WeightOrder
import DLMST.AnswerScan
import DLMST.ActivationBd

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Nonempty E] {G : WGraph V E}

/-- 规范权序下的轮次表：`scanOfSlot` 在 `weightOrder G`（权重优先、同权按枚举下标）下求值。 -/
noncomputable def scanCanon {t : ℕ} (slot : E → Fin (t ^ 2)) :
    Finset V → Finset E → ℕ → List E :=
  fun P E₀ k =>
    letI := weightOrder G
    scanOfSlot slot P E₀ k

/-- 规范权序下的前缀森林。 -/
noncomputable def preFCanon (sc : ℕ → List E) : ℕ → Finset E :=
  letI := weightOrder G
  preF (G := G) sc

/-- 规范权序下的 §4 答案。 -/
noncomputable def answerCanon (P : Finset V)
    (hPE : ∀ e ∈ (Finset.univ : Finset E), G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G (Finset.univ : Finset E) u w) : Finset E :=
  letI := weightOrder G
  answerMST G P Finset.univ hPE hP hconn

/-- 规范权序下的排名槽（第 194 批 `rankSlot` 的规范求值）。 -/
noncomputable def rankSlotCanon {t : ℕ} (hcard : Fintype.card E < t ^ 2) : E → Fin (t ^ 2) :=
  letI := weightOrder G
  rankSlot (G := G) hcard

/-- **`hord` 在规范权序下是定理**。 -/
theorem canon_hord : ∀ e f : E, (letI := weightOrder G; e ≤ f) → G.weight e ≤ G.weight f :=
  fun _ _ h => weightOrder_weight_le G h

/-- 规范权序下每轮 `scanCanon` 有序。 -/
theorem canon_scanCanon_sorted {t : ℕ} (slot : E → Fin (t ^ 2))
    (P : Finset V) (E₀ : Finset E) :
    ∀ k, Sorted G (scanCanon (G := G) slot P E₀ k) := by
  intro k
  simp only [scanCanon]
  letI := weightOrder G
  exact scanOfSlot_sorted slot P E₀ canon_hord k

/-- **规范权序 + 排名槽的扫描过程**：MSF、`U = ∅`、逐轮更新三件（无选序前提）。 -/
theorem canon_rank_process {t : ℕ} (hcard : Fintype.card E < t ^ 2) (P : Finset V) :
    IsMSFOf G Finset.univ
        (preFCanon (G := G) (scanCanon (G := G) (rankSlot (G := G) hcard) P Finset.univ)
          (t ^ 2)) ∧
      unsupp G
          (preFCanon (G := G) (scanCanon (G := G) (rankSlot (G := G) hcard) P Finset.univ)
            (t ^ 2)) = ∅ ∧
      (∀ k, k < t ^ 2 →
        IsMSFOf G
          (preFCanon (G := G) (scanCanon (G := G) (rankSlot (G := G) hcard) P Finset.univ) k ∪
            (scanCanon (G := G) (rankSlot (G := G) hcard) P Finset.univ k).toFinset)
          (preFCanon (G := G) (scanCanon (G := G) (rankSlot (G := G) hcard) P Finset.univ)
            (k + 1))) := by
  simp only [preFCanon, scanCanon]
  letI := weightOrder G
  exact scanOfSlot_process (rankSlot (G := G) hcard) canon_hord
    (fun e f h => rankSlot_mono (G := G) hcard h) P

/-- **§4 答案与扫描终点同权**（规范权序，任一权重单调的槽）。 -/
theorem canon_answer_eq_scan {t : ℕ} (slot : E → Fin (t ^ 2))
    (hmono : ∀ e f : E, G.weight e < G.weight f → slot e ≤ slot f)
    (P : Finset V)
    (hPE : ∀ e ∈ (Finset.univ : Finset E), G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G (Finset.univ : Finset E) u w) :
    wsum G (answerCanon P hPE hP hconn)
      = wsum G (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (t ^ 2)) := by
  simp only [answerCanon, preFCanon, scanCanon]
  letI := weightOrder G
  exact answerMST_wsum_eq_scan (G := G) P hPE hP hconn
    (scanOfSlot slot P Finset.univ) (canon_scanCanon_sorted slot P Finset.univ)
    (hband_of_slot_mono slot P Finset.univ hmono)
    (scannedUpTo_scanOfSlot slot P Finset.univ)

/-- **一份调度兼作 §3 扫描与 §4 答案的桥**：存在槽，使扫描过程三项成立，且 §4 答案与扫描终点同权。 -/
theorem exists_answer_eq_scan {t : ℕ} (hcard : Fintype.card E < t ^ 2) (P : Finset V)
    (hPE : ∀ e ∈ (Finset.univ : Finset E), G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G (Finset.univ : Finset E) u w) :
    ∃ slot : E → Fin (t ^ 2),
      IsMSFOf G Finset.univ
          (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (t ^ 2)) ∧
        unsupp G (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (t ^ 2)) = ∅ ∧
        wsum G (answerCanon P hPE hP hconn)
          = wsum G (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (t ^ 2)) := by
  refine ⟨rankSlotCanon (G := G) hcard, (canon_rank_process hcard P).1,
    (canon_rank_process hcard P).2.1, ?_⟩
  letI := weightOrder G
  exact canon_answer_eq_scan _ (fun e f h => rankSlot_mono (G := G) hcard h) P hPE hP hconn

/-- 运行例 `G4`：存在槽使扫描过程成立且答案与扫描终点同权。 -/
theorem demo_G4_answer_eq_scan :
    ∃ slot : Fin 3 → Fin (2 ^ 2),
      IsMSFOf G4 Finset.univ
          (preFCanon (G := G4) (scanCanon (G := G4) slot Finset.univ Finset.univ) (2 ^ 2)) ∧
        wsum G4 (answerCanon (G := G4) Finset.univ stop_hPE stop_hP
            ActivationBdDemo.G4_conn_root)
          = wsum G4
              (preFCanon (G := G4) (scanCanon (G := G4) slot Finset.univ Finset.univ) (2 ^ 2)) := by
  have hcard : Fintype.card (Fin 3) < 2 ^ 2 := by decide
  obtain ⟨slot, h1, _, hw⟩ :=
    exists_answer_eq_scan (G := G4) hcard (Finset.univ : Finset (Fin 4)) stop_hPE
      (by decide) ActivationBdDemo.G4_conn_root
  exact ⟨slot, h1, hw⟩

end

end DLMST