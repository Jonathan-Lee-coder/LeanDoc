/-
# 第一百九十六批：论文形状的阈值窗口槽（WindowSlot）

第 194 批用「按权排名」造调度，代价是要求 `t² > |E|`（排名要落进 `Fin (t²)`）。论文的槽不是排名，
而是**阈值窗口**：给定一列窗口上界 `hi : ℕ → ℝ`，边 `e` 落在「首个满足 `w(e) < hi k` 的窗口 `k`」。
本批把这个规则机检：

* `windowSlot` —— 窗口槽（`Nat.find`，覆盖条件 `hcov : ∀ e, ∃ k < t², w(e) < hi k` 保证落界内）；
* `windowSlot_lt` —— 槽号给出的上界确实大于权重（`w e < hi (slot e)`）；
* `windowSlot_le_of_lt` —— **入窗判据**：`w e < hi k`、`k < t²` ⟹ `slot e ≤ k`；
* **`windowSlot_mono`** —— `w e < w f ⟹ slot e ≤ slot f`（**不需要** `hi` 单调：谓词随权重扩张）；
* **`window_process`** —— 任意覆盖窗口序列 ⟹ 规范权序下扫描过程三项成立（MSF／`U = ∅`／逐轮）；
* **`exists_window_process`** —— 取 `hi ≡ Σ|w|+1` 即得**存在**覆盖窗口，从而存在窗口调度（`t ≥ 1`），
  不再需要 `t² > |E|`；
* `demo_G4_window_process` —— `G4` 上取 `hi ≡ 3`（权重 1,1,2）运行。

诚实口径：窗口序列 `hi` 是**数据**（论文里它是 θ/2 的几何序列，还须与驱动的轮次数对齐，未写）；
本批只机检「给定窗口 ⟹ 槽合法且扫描过程成立」。`hord` 已在第 195 批由规范权序消去；
B1/B7/B2、一般 Lemma 3.7 不变。
-/
import DLMST.CanonOrder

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

/-- **阈值窗口槽**：`slot e` = 首个满足 `w(e) < hi k` 的窗口号（`hi` 为窗口上界序列）。 -/
noncomputable def windowSlot {t : ℕ} (hi : ℕ → ℝ)
    (hcov : ∀ e : E, ∃ k, k < t ^ 2 ∧ G.weight e < hi k) (e : E) : Fin (t ^ 2) :=
  ⟨Nat.find (hcov e), (Nat.find_spec (hcov e)).1⟩

/-- 槽号对应的窗口上界确实大于该边的权重。 -/
theorem windowSlot_lt {t : ℕ} (hi : ℕ → ℝ)
    (hcov : ∀ e : E, ∃ k, k < t ^ 2 ∧ G.weight e < hi k) (e : E) :
    G.weight e < hi (windowSlot (G := G) hi hcov e : ℕ) :=
  (Nat.find_spec (hcov e)).2

/-- **入窗判据**：若 `w(e)` 在第 `k` 个窗口之内（`k < t²`），则 `slot e ≤ k`。 -/
theorem windowSlot_le_of_lt {t : ℕ} (hi : ℕ → ℝ)
    (hcov : ∀ e : E, ∃ k, k < t ^ 2 ∧ G.weight e < hi k) {e : E} {k : ℕ}
    (hk : k < t ^ 2) (h : G.weight e < hi k) :
    (windowSlot (G := G) hi hcov e : ℕ) ≤ k :=
  Nat.find_min' (hcov e) ⟨hk, h⟩

/-- **窗口槽随权重单调**（无需 `hi` 单调）。 -/
theorem windowSlot_mono {t : ℕ} (hi : ℕ → ℝ)
    (hcov : ∀ e : E, ∃ k, k < t ^ 2 ∧ G.weight e < hi k) {e f : E}
    (h : G.weight e < G.weight f) :
    windowSlot (G := G) hi hcov e ≤ windowSlot (G := G) hi hcov f := by
  apply Fin.le_def.mpr
  exact Nat.find_min' (hcov e) ⟨(Nat.find_spec (hcov f)).1, lt_trans h (Nat.find_spec (hcov f)).2⟩

/-- **窗口调度的扫描过程**（规范权序，任意覆盖窗口序列）。 -/
theorem window_process {t : ℕ} (hi : ℕ → ℝ)
    (hcov : ∀ e : E, ∃ k, k < t ^ 2 ∧ G.weight e < hi k) (P : Finset V) :
    IsMSFOf G Finset.univ
        (preFCanon (G := G) (scanCanon (G := G) (windowSlot (G := G) hi hcov) P Finset.univ)
          (t ^ 2)) ∧
      unsupp G
          (preFCanon (G := G) (scanCanon (G := G) (windowSlot (G := G) hi hcov) P Finset.univ)
            (t ^ 2)) = ∅ ∧
      (∀ k, k < t ^ 2 →
        IsMSFOf G
          (preFCanon (G := G)
              (scanCanon (G := G) (windowSlot (G := G) hi hcov) P Finset.univ) k ∪
            (scanCanon (G := G) (windowSlot (G := G) hi hcov) P Finset.univ k).toFinset)
          (preFCanon (G := G)
            (scanCanon (G := G) (windowSlot (G := G) hi hcov) P Finset.univ) (k + 1))) := by
  simp only [preFCanon, scanCanon]
  letI := weightOrder G
  exact scanOfSlot_process (windowSlot (G := G) hi hcov) canon_hord
    (fun e f h => windowSlot_mono hi hcov h) P

/-- 全部权重的一个上升界：`Σ|w| + 1`。 -/
theorem weight_lt_sum_abs_add_one (e : E) :
    G.weight e < Finset.sum (Finset.univ : Finset E) (fun f => |G.weight f|) + 1 := by
  have h1 : G.weight e ≤ |G.weight e| := le_abs_self _
  have h2 : |G.weight e| ≤ Finset.sum (Finset.univ : Finset E) (fun f => |G.weight f|) :=
    Finset.single_le_sum (fun i _ => abs_nonneg (G.weight i)) (Finset.mem_univ e)
  linarith

/-- **存在窗口调度**：`hi ≡ Σ|w| + 1`（一个覆盖窗口），只需 `t ≥ 1`，不需要 `t² > |E|`。 -/
theorem exists_window_process {t : ℕ} (ht : 1 ≤ t) (P : Finset V) :
    ∃ slot : E → Fin (t ^ 2),
      IsMSFOf G Finset.univ
          (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (t ^ 2)) ∧
        unsupp G (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (t ^ 2)) = ∅ ∧
        (∀ k, k < t ^ 2 →
          IsMSFOf G
            (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) k ∪
              (scanCanon (G := G) slot P Finset.univ k).toFinset)
            (preFCanon (G := G) (scanCanon (G := G) slot P Finset.univ) (k + 1))) := by
  have ht2 : 0 < t ^ 2 := by nlinarith
  refine ⟨windowSlot (G := G) (fun _ => _) (fun e => ⟨0, ht2, weight_lt_sum_abs_add_one e⟩), ?_⟩
  exact (window_process (G := G) (fun _ => _) (fun e => ⟨0, ht2, weight_lt_sum_abs_add_one e⟩) P)

/-- 运行例 `G4`：窗口上界恒为 3 覆盖权重 1,1,2，扫描过程成立。 -/
theorem demo_G4_window_process (P : Finset (Fin 4)) :
    ∃ slot : Fin 3 → Fin (2 ^ 2),
      IsMSFOf G4 Finset.univ
          (preFCanon (G := G4) (scanCanon (G := G4) slot P Finset.univ) (2 ^ 2)) ∧
        unsupp G4 (preFCanon (G := G4) (scanCanon (G := G4) slot P Finset.univ) (2 ^ 2))
          = ∅ := by
  have hcov : ∀ e : Fin 3, ∃ k, k < 2 ^ 2 ∧ G4.weight e < (fun _ => (3 : ℝ)) k := by
    intro e
    refine ⟨0, by norm_num, ?_⟩
    fin_cases e <;> simp [G4_w0, G4_w1, G4_w2] <;> norm_num
  obtain ⟨h1, h2, _⟩ := window_process (G := G4) (fun _ => (3 : ℝ)) hcov P
  exact ⟨windowSlot (G := G4) (fun _ => (3 : ℝ)) hcov, h1, h2⟩

end

end DLMST