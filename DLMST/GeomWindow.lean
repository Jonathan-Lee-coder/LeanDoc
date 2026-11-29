/-
# 第一百九十九批：论文的 θ·2ᵏ 几何窗口（GeomWindow）

第 196 批的窗口上界 `hi` 是任意数据。论文里它是**几何序列** `θ, 2θ, 4θ, …`（阈值每轮翻倍／减半）。
本批把该特例机检，并把第 197 批的四件套搬过去：

* `geomHi θ k := θ * 2^k` —— 几何窗口上界；
* `geomHi_mono` —— `θ ≥ 0` 时 `k ≤ m ⟹ θ·2^k ≤ θ·2^m`（窗口随轮次增长）；
* `geomHi_cov` —— 若所有边权重 `< θ·2^(t²−1)`（`t ≥ 1`），则每条边都被某个 `< t²` 的窗口覆盖；
* **`scan_full_of_window`** —— 第 197 批四件套的**通用窗口版**（任意 `hi` + 覆盖）；
* **`geom_window_full`** —— 几何窗口 + 权重上界 ⟹ 四件套（MSF／恰 `|P|−1` 边／`U = ∅`／答案同权）；
* `demo_G4_geom_window` —— `G4` 上取 `θ = 1`（`2^(t²−1) = 8 > 2 = max w`）运行。

诚实口径：窗口与轮次的**对齐**仍是建模选择（论文的 `θ` 来自密度论证，未形式化）；
`hmax : ∀ e, w e < θ·2^(t²−1)` 是数据前提；B1/B7/B2、一般 Lemma 3.7 不变。
-/
import DLMST.ScanTree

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

/-- 几何窗口上界 `θ · 2^k`。 -/
noncomputable def geomHi (θ : ℝ) (k : ℕ) : ℝ := θ * 2 ^ k

/-- 几何窗口随轮次增长（`θ ≥ 0`）。 -/
theorem geomHi_mono {θ : ℝ} (hθ : 0 ≤ θ) {k m : ℕ} (h : k ≤ m) : geomHi θ k ≤ geomHi θ m := by
  unfold geomHi
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hθ

/-- **覆盖条件**：权重都低于最后一窗的上界 `θ·2^(t²−1)`（`t ≥ 1`）时，每条边都被覆盖。 -/
theorem geomHi_cov {t : ℕ} (ht : 1 ≤ t) (θ : ℝ)
    (hmax : ∀ e : E, G.weight e < θ * 2 ^ (t ^ 2 - 1)) :
    ∀ e : E, ∃ k, k < t ^ 2 ∧ G.weight e < geomHi θ k := by
  intro e
  refine ⟨t ^ 2 - 1, Nat.sub_one_lt (by positivity), ?_⟩
  exact hmax e

/-- **四件套的通用窗口版**（第 197 批 `window_scan_full` 去掉具体 `hi`）。 -/
theorem scan_full_of_window {t : ℕ} (hi : ℕ → ℝ)
    (hcov : ∀ e : E, ∃ k, k < t ^ 2 ∧ G.weight e < hi k) (P : Finset V)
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
  refine ⟨windowSlot (G := G) hi hcov, (window_process hi hcov P).1, ?_,
    (window_process hi hcov P).2.1, ?_⟩
  · letI := weightOrder G
    exact card_eq_card_sub_one_of_isMSFOf_conn hPE hP hconn (window_process hi hcov P).1
  · exact canon_answer_eq_scan _ (fun e f h => windowSlot_mono hi hcov h) P hPE hP hconn

/-- **几何窗口版四件套**：`θ·2ᵏ` 窗口 + 权重上界 ⟹ MSF／`|P|−1` 边／`U = ∅`／答案同权。 -/
theorem geom_window_full {t : ℕ} (ht : 1 ≤ t) (θ : ℝ)
    (hmax : ∀ e : E, G.weight e < θ * 2 ^ (t ^ 2 - 1)) (P : Finset V)
    (hPE : ∀ e ∈ (Finset.univ : Finset E), G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G (Finset.univ : Finset E) u w) :
    ∃ slot : E → Fin (t ^ 2),
      IsMSFOf G Finset.univ
          (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (t ^ 2)) ∧
        (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (t ^ 2)).card
          = P.card - 1 ∧
        unsupp G (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (t ^ 2)) = ∅ ∧
        wsum G (answerCanon (G := G) P hPE hP hconn)
          = wsum G (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (t ^ 2)) :=
  scan_full_of_window (geomHi θ) (geomHi_cov ht θ hmax) P hPE hP hconn

/-- 运行例 `G4`：`θ = 1`、`t = 2`（`2^3 = 8 > max w = 2`）。 -/
theorem demo_G4_geom_window :
    ∃ slot : Fin 3 → Fin (2 ^ 2),
      IsMSFOf G4 Finset.univ
          (preFCanon (G := G4) (scanCanon (G := G4) slot Finset.univ Finset.univ) (2 ^ 2)) ∧
        (preFCanon (G := G4) (scanCanon (G := G4) slot Finset.univ Finset.univ) (2 ^ 2)).card
          = 3 := by
  have hmax : ∀ e : Fin 3, G4.weight e < (1 : ℝ) * 2 ^ (2 ^ 2 - 1) := by
    intro e
    fin_cases e <;> norm_num [G4_w0, G4_w1, G4_w2]
  obtain ⟨slot, h1, h2, _, _⟩ :=
    geom_window_full (G := G4) (t := 2) (θ := 1) (by norm_num) hmax
      (Finset.univ : Finset (Fin 4)) stop_hPE (by decide) ActivationBdDemo.G4_conn_root
  exact ⟨slot, h1, h2⟩

end

end DLMST