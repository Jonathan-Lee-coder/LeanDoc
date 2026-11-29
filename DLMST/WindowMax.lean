/-
WindowMax.lean —— 第 204 批：稠密窗口的两种成品形态

第 203 批的鸽笼引理是抽象计数。本批把它变成论文直接引用的两个形状：

1. `exists_dense_windowSlot`：槽位换成论文形状的**阈值窗口槽** `windowSlot`
   （第 196 批：`slot e` = 首个满足 `w(e) < hi k` 的窗口）。于是「存在一轮
   扫到至少 `|E| / t²` 条边」说的就是**扫描过程采用的那套窗口本身**，不是任意
   调度。

2. `card_le_sq_mul_sup`：**最大值形式**——记 `m_k` 为第 `k` 轮扫到的边数，
   则 `|E| ≤ t² · max_k m_k`，即论文的 `m_i ≥ m / t²`（某轮最忙）。这是 §3.1
   密度论证里被当作"显然"的那一步，现在可机检。

G4 上两个实例：`demo_G4_denseSlot`（θ = 1 的几何窗口，`2^3 = 8 > max w`）与
`demo_G4_sup`（`rankSlotCanon` 分两轮）。

诚实边界：这还是计数。论文的 θ 来源（密度论证本身）与轮次对齐仍是数据；
B1 其余、B2、一般 Lemma 3.7 不变。
-/
import DLMST.WindowCount
import DLMST.WindowSlot
import DLMST.GeomWindow

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  (G : WGraph V E)

/-! ### 1. 论文形状的窗口槽版本 -/

/-- 窗口槽由覆盖条件算出：`t ≥ 1` 时存在一轮 `k < t²`，该轮扫描边数至少 `|E| / t²`。 -/
theorem exists_dense_windowSlot {t : ℕ} (ht : 0 < t) (hi : ℕ → ℝ)
    (hcov : ∀ e : E, ∃ k, k < t ^ 2 ∧ G.weight e < hi k) (P : Finset V) :
    ∃ k < t ^ 2,
      (Finset.univ : Finset E).card ≤
        t ^ 2 * (scanOfSlot (windowSlot (G := G) hi hcov) P
          (Finset.univ : Finset E) k).length :=
  exists_dense_window (E := E) (t := t) ht _ P

/-! ### 2. 最大值形式：某轮最忙 -/

/-- 记 `m_k` = 第 `k` 轮扫描条数，则 `|E| ≤ t² · max_k m_k`。 -/
theorem card_le_sq_mul_sup {t : ℕ} (ht : 0 < t) (slot : E → Fin (t ^ 2))
    (P : Finset V) :
    (Finset.univ : Finset E).card ≤ t ^ 2 *
      (Finset.univ : Finset (Fin (t ^ 2))).sup
        (fun k => (scanOfSlot slot P (Finset.univ : Finset E) (k : ℕ)).length) := by
  obtain ⟨k, hk, hle⟩ := exists_dense_window (E := E) (t := t) ht slot P
  refine hle.trans (Nat.mul_le_mul_left _ ?_)
  exact Finset.le_sup (f := fun k : Fin (t ^ 2) =>
      (scanOfSlot slot P (Finset.univ : Finset E) (k : ℕ)).length)
    (Finset.mem_univ ⟨k, hk⟩)

/-! ### 3. G4 上的两个实例 -/

namespace WindowMaxDemo

/-- `G4` 在几何窗口 θ = 1（上界 `2^3 = 8 > max w = 2`）下的窗口槽：某轮够满。 -/
theorem hcovG4 : ∀ e : Fin 3, ∃ k, k < 2 ^ 2 ∧ G4.weight e < geomHi 1 k :=
  geomHi_cov (G := G4) (t := 2) (by norm_num) 1
    (by intro e; fin_cases e <;> norm_num [G4, geomHi])

theorem demo_G4_denseSlot :
    ∃ k < 2 ^ 2,
      (Finset.univ : Finset (Fin 3)).card ≤ 2 ^ 2 *
        (scanOfSlot (windowSlot (G := G4) (t := 2) (geomHi 1) hcovG4)
          (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) k).length :=
  exists_dense_windowSlot (G := G4) (t := 2) (by norm_num) (geomHi 1) hcovG4
    (Finset.univ : Finset (Fin 4))

/-- `G4` 按 `rankSlotCanon` 分两轮：`3 ≤ 4 · max_k m_k`。 -/
theorem demo_G4_sup :
    (Finset.univ : Finset (Fin 3)).card ≤ 2 ^ 2 *
      (Finset.univ : Finset (Fin (2 ^ 2))).sup
        (fun k => (scanOfSlot (rankSlotCanon (G := G4) (t := 2) (by simp))
          (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) (k : ℕ)).length) :=
  card_le_sq_mul_sup (t := 2) (by norm_num) _ _

end WindowMaxDemo

end

end DLMST