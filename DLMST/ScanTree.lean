/-
# 第一百九十七批：窗口扫描的输出形状——连通实例上是生成树（ScanTree）

第 196 批给出了窗口调度使扫描过程三项成立；第 151 批给出「连通实例上 MSF 即生成树」。
本批把两者接上：**窗口扫描的终点森林在连通实例上恰有 `|P| − 1` 条边**，且与 §4 的答案同权。

* **`window_scan_full`** —— 存在窗口槽，使终点森林同时满足：`IsMSFOf G univ`、
  `card = |P| − 1`、`U = ∅`、`wsum(answerCanon)` = 终点权重（一次给出四件）；
* `demo_G4_window_tree` —— `G4` 上终点森林 3 条边（`|V| − 1`）。

诚实口径：这是 §3 扫描侧的**输出形状**，不是「算法整体已读出生成树」——§3.6 子接口（B1/B7）
与 B2 不变；一般 Lemma 3.7 不变。计数仍是图口径，不是 RAM 触碰计数。
-/
import DLMST.WindowSlot
import DLMST.SpanningTree

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Nonempty E] {G : WGraph V E}

/-- **窗口扫描在连通实例上的输出形状**：MSF、恰 `|P| − 1` 条边、`U = ∅`、与 §4 答案同权。 -/
theorem window_scan_full {t : ℕ} (ht : 1 ≤ t) (P : Finset V)
    (hPE : ∀ e ∈ (Finset.univ : Finset E), G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G (Finset.univ : Finset E) u w) :
    ∃ slot : E → Fin (t ^ 2),
      IsMSFOf G Finset.univ
          (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (t ^ 2)) ∧
        (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (t ^ 2)).card
          = P.card - 1 ∧
        unsupp G (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (t ^ 2)) = ∅ ∧
        wsum G (answerCanon (G := G) P hPE hP hconn)
          = wsum G (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (t ^ 2)) := by
  have ht2 : 0 < t ^ 2 := by nlinarith
  let hi : ℕ → ℝ := fun _ => Finset.sum (Finset.univ : Finset E) (fun f => |G.weight f|) + 1
  have hcov : ∀ e : E, ∃ k, k < t ^ 2 ∧ G.weight e < hi k :=
    fun e => ⟨0, ht2, weight_lt_sum_abs_add_one e⟩
  refine ⟨windowSlot (G := G) hi hcov, (window_process hi hcov P).1, ?_,
    (window_process hi hcov P).2.1, ?_⟩
  · letI := weightOrder G
    exact card_eq_card_sub_one_of_isMSFOf_conn hPE hP hconn (window_process hi hcov P).1
  · exact canon_answer_eq_scan _ (fun e f h => windowSlot_mono hi hcov h) P hPE hP hconn

/-- 运行例 `G4`：窗口扫描终点森林 3 条边（`|V| − 1`）。 -/
theorem demo_G4_window_tree :
    ∃ slot : Fin 3 → Fin (2 ^ 2),
      IsMSFOf G4 Finset.univ
          (preFCanon (G := G4) (scanCanon (G := G4) slot Finset.univ Finset.univ) (2 ^ 2)) ∧
        (preFCanon (G := G4) (scanCanon (G := G4) slot Finset.univ Finset.univ) (2 ^ 2)).card
          = 3 := by
  obtain ⟨slot, h1, h2, _, _⟩ :=
    window_scan_full (G := G4) (t := 2) (by norm_num) (Finset.univ : Finset (Fin 4)) stop_hPE
      (by decide) ActivationBdDemo.G4_conn_root
  refine ⟨slot, h1, ?_⟩
  simpa using h2

end

end DLMST