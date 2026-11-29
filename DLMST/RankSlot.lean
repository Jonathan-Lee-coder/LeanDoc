/-
# 第一百九十四批：调度存在性——按权排名作槽（RankSlot）

第 193 批把 `scanOfSlot_process` 的闸门留在「驱动如何选槽」：前提 `hmono : w e < w f → slot e ≤ slot f`
是数据假设。本批把它**构造出来**：给每条边一个「比它严格轻的边数」作槽号（`rankSlot`），
只要槽数 `t²` 严格多于一图的边数：

* `rankSlot` — `slot e = #{f | w f < w e}`（值 `< t²` 由 `|E| < t²` 保证）；
* `rankSlot_mono` — `w e < w f ⟹ rankSlot e ≤ rankSlot f`（严格轻集包含 + `card_le_card`）；
* **`exists_slot_mono`** — 存在槽号随权重单调的调度；
* **`exists_scanOfSlot_process`** — 于是存在调度使第 193 批的扫描过程三项成立：
  终点是全图 MSF、`U = ∅`、每轮 `F ← MSF(G[F ∪ D])`；
* `demo_G4_exists_schedule` — `G4`（`t = 2`，4 槽 > 3 边）上的存在性。

诚实口径：这只给出**一个**合法的调度（按权排名），不涉及论文如何用θ窗口/子返回挑槽；
`hord`（环境序保权）仍是建模前提；§3.6 子接口（B1/B7）与 B2 不变。
-/
import DLMST.ScanBridge

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **按权排名作槽**：`slot e` = 严格轻于 `e` 的边数（槽数 `t² > |E|` 时落界内）。 -/
noncomputable def rankSlot {t : ℕ} (hcard : Fintype.card E < t ^ 2) : E → Fin (t ^ 2) :=
  fun e =>
    ⟨(Finset.univ.filter (fun f => G.weight f < G.weight e)).card, by
      have h1 : (Finset.univ.filter (fun f => G.weight f < G.weight e)).card ≤ Fintype.card E :=
        Finset.card_le_univ _
      omega⟩

/-- **排名槽随权重单调。** -/
theorem rankSlot_mono {t : ℕ} (hcard : Fintype.card E < t ^ 2) {e f : E}
    (h : G.weight e < G.weight f) : rankSlot (G := G) hcard e ≤ rankSlot (G := G) hcard f := by
  show (Finset.univ.filter (fun g => G.weight g < G.weight e)).card
    ≤ (Finset.univ.filter (fun g => G.weight g < G.weight f)).card
  refine Finset.card_le_card ?_
  intro g hg
  rw [Finset.mem_filter] at hg ⊢
  exact ⟨hg.1, lt_trans hg.2 h⟩

/-- **存在槽号随权重单调的调度。** -/
theorem exists_slot_mono {t : ℕ} (hcard : Fintype.card E < t ^ 2) :
    ∃ slot : E → Fin (t ^ 2), ∀ e f : E, G.weight e < G.weight f → slot e ≤ slot f :=
  ⟨rankSlot (G := G) hcard, fun e f h => rankSlot_mono hcard h⟩

/-- **存在使整个扫描过程成立的调度**：终点 MSF、`U = ∅`、每轮 `F ← MSF(G[F ∪ D])`。 -/
theorem exists_scanOfSlot_process {t : ℕ} (hcard : Fintype.card E < t ^ 2)
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f) (P : Finset V) :
    ∃ slot : E → Fin (t ^ 2),
      IsMSFOf G (Finset.univ : Finset E)
          (preF (G := G) (scanOfSlot slot P (Finset.univ : Finset E)) (t ^ 2)) ∧
        unsupp G (preF (G := G) (scanOfSlot slot P (Finset.univ : Finset E)) (t ^ 2)) = ∅ ∧
        (∀ k, k < t ^ 2 → IsMSFOf G
          (preF (G := G) (scanOfSlot slot P (Finset.univ : Finset E)) k ∪
            (scanOfSlot slot P (Finset.univ : Finset E) k).toFinset)
          (preF (G := G) (scanOfSlot slot P (Finset.univ : Finset E)) (k + 1))) := by
  obtain ⟨slot, hmono⟩ := exists_slot_mono (G := G) hcard
  exact ⟨slot, scanOfSlot_process slot hord hmono P⟩

/-- **运行例 `G4`**：`t = 2`（4 槽 > 3 边）时存在调度使扫描过程三项成立。 -/
theorem demo_G4_exists_schedule :
    ∃ slot : Fin 3 → Fin (2 ^ 2),
      IsMSFOf G4 (Finset.univ : Finset (Fin 3))
          (preF (G := G4) (scanOfSlot slot (Finset.univ : Finset (Fin 4))
            (Finset.univ : Finset (Fin 3))) (2 ^ 2)) ∧
        unsupp G4 (preF (G := G4) (scanOfSlot slot (Finset.univ : Finset (Fin 4))
          (Finset.univ : Finset (Fin 3))) (2 ^ 2)) = ∅ := by
  have hcard : Fintype.card (Fin 3) < 2 ^ 2 := by decide
  obtain ⟨slot, h⟩ := exists_scanOfSlot_process (G := G4) hcard G4_hord
    (Finset.univ : Finset (Fin 4))
  exact ⟨slot, h.1, h.2.1⟩

end DLMST