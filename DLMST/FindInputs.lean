/-
# 第四百六十七批：§3.2 辐条动态接入 find 支——`hsome`／`hspokeW` 消去

第四百六十六批建好块累积辐条模型，第四百六十七批把驱动史 `DriverLite.historyOpt` 的辐条
换成 `cumSpoke`（`OptCount` §3b），于是 find 支表面上的两条「辐条动态」输入自动得到：

* `blockBatch_hsome_of_cum` —— **`hsome`**（后一块 find 轮两端辐条存在）：较早块的辐条
  在累积集里，累积集沿块序单调（`cumSpoke_exists_of_le`）；显式输入只剩 `spk`（本块辐条存在）；
* `blockBatch_hspokeW_of_cum` —— **`hspokeW`**（后一块 find 轮的辐条不重于 `p(e)`）：
  累积辐条跨块不增（`cumSpoke_weight_le`），而本块辐条权重 ≤ `p(e) = max` 的两端辐条之一。

由此叶化表面的 find 支共有输入减为：`spk`（本块辐条存在）、`hw`（权序）、`hmono`（§3.4 调度
相容）、`hnext`／子森林数据（`F₁`／`S`／`es`／`hmsf`／`hSB`／`hlift`／`hliftmem`，Lemma 3.11
产出）、论文的 `hlost`／`KB`／`hγ128`／`hj`／`hnP`／`htd` 与叶深 `kn`；`hsome`／`hspokeW`／
`hspokeConn`／`hWle` 都不再出现。

**边界（诚实）**：`hSB` 现在读作「**不晚于本块**各块的批次 ⊆ `S`」（块累积辐条可能来自更早
的块，这是 §3.2 语义的直接推论；旧版「本轮批次 ⊆ `S`」在累积模型下不再成立）。子调用 `[Nonempty E]`
与第 465 批相同（扫描支持链）。义务 4 不变。
-/
import DLMST.HistoryCum

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {P : Finset V} {E₀ : Finset E} {t : ℕ}

namespace DriverLite

/-- 驱动史在 `(c,j)` 的辐条就是 `cumSpoke`（rfl 级）。 -/
theorem historyOpt_spoke_eq_cum (R : DriverLite G P E₀ t) (c j : Fin t) (v : V) :
    R.historyOpt.spoke c j v =
      cumSpoke (G := G) R.B (fun x => x ∉ R.roundData.F) R.quota c v := by
  simpa using historyOpt_spoke (G := G) R c j v

/-- **`hsome` 的机制**：本块辐条存在 + 累积集沿块序单调 ⟹ 后一块的 find 轮两端辐条存在。 -/
theorem blockBatch_hsome_of_cum (R : DriverLite G P E₀ t)
    (spk : ∀ e ∈ E₀, ∃ a c : E,
      (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 (G.src e) = some a ∧
      (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 (G.dst e) = some c) :
    ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      (blockBatch R).historyOpt.spoke c j (G.src e) ≠ none ∧
        (blockBatch R).historyOpt.spoke c j (G.dst e) ≠ none := by
  intro e he c j hlt _
  obtain ⟨a, d, ha, hd⟩ := spk e he
  have hle : ((blockBatch R).schedOpt e).1 ≤ c := le_of_lt hlt
  have ha' : cumSpoke (G := G) (blockBatch R).B
      (fun x => x ∉ (blockBatch R).roundData.F) (blockBatch R).quota
      ((blockBatch R).schedOpt e).1 (G.src e) = some a := by simpa using ha
  have hd' : cumSpoke (G := G) (blockBatch R).B
      (fun x => x ∉ (blockBatch R).roundData.F) (blockBatch R).quota
      ((blockBatch R).schedOpt e).1 (G.dst e) = some d := by simpa using hd
  obtain ⟨h1, h2⟩ := cumSpoke_exists_of_le (G := G) hle ha'
  obtain ⟨h3, h4⟩ := cumSpoke_exists_of_le (G := G) hle hd'
  constructor
  · rw [historyOpt_spoke_eq_cum, h2]
    simp
  · rw [historyOpt_spoke_eq_cum, h4]
    simp

/-- **`hspokeW` 的机制**：累积辐条跨块不增 + 本块辐条 ≤ `p(e)`（`max` 的一支）。 -/
theorem blockBatch_hspokeW_of_cum (R : DriverLite G P E₀ t) (hw : OrderedByWeight G)
    (spk : ∀ e ∈ E₀, ∃ a c : E,
      (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 (G.src e) = some a ∧
      (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 (G.dst e) = some c) :
    ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      (∀ g : E, (blockBatch R).historyOpt.spoke c j (G.src e) = some g →
        G.weight g ≤ pEOpt G ((blockBatch R).historyOpt.spoke
          ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e) ∧
      (∀ g : E, (blockBatch R).historyOpt.spoke c j (G.dst e) = some g →
        G.weight g ≤ pEOpt G ((blockBatch R).historyOpt.spoke
          ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e) := by
  intro e he c j hlt _
  obtain ⟨a, d, ha, hd⟩ := spk e he
  have hle : ((blockBatch R).schedOpt e).1 ≤ c := le_of_lt hlt
  have ha' : cumSpoke (G := G) (blockBatch R).B
      (fun x => x ∉ (blockBatch R).roundData.F) (blockBatch R).quota
      ((blockBatch R).schedOpt e).1 (G.src e) = some a := by simpa using ha
  have hd' : cumSpoke (G := G) (blockBatch R).B
      (fun x => x ∉ (blockBatch R).roundData.F) (blockBatch R).quota
      ((blockBatch R).schedOpt e).1 (G.dst e) = some d := by simpa using hd
  have hp : pEOpt G ((blockBatch R).historyOpt.spoke
      ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e =
      max (G.weight a) (G.weight d) :=
    pEOpt_eq_max (G := G) ha hd
  constructor
  · intro g hg
    have hg' : cumSpoke (G := G) (blockBatch R).B
        (fun x => x ∉ (blockBatch R).roundData.F) (blockBatch R).quota c (G.src e) = some g := by
      simpa using hg
    have hw1 : G.weight g ≤ G.weight a := cumSpoke_weight_le (G := G) hw hle ha' hg'
    rw [hp]
    exact le_trans hw1 (le_max_left _ _)
  · intro g hg
    have hg' : cumSpoke (G := G) (blockBatch R).B
        (fun x => x ∉ (blockBatch R).roundData.F) (blockBatch R).quota c (G.dst e) = some g := by
      simpa using hg
    have hw1 : G.weight g ≤ G.weight d := cumSpoke_weight_le (G := G) hw hle hd' hg'
    rw [hp]
    exact le_trans hw1 (le_max_right _ _)

end DriverLite

/-! ## 叶化表面：`hsome`／`hspokeW` 消去 -/

namespace DriverLite

namespace LeafDriver

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（`hsome`／`hspokeW` 消去版）**：辐条动态由 §3.2 累积模型自动给出，
显式输入只剩 `spk`（本块辐条存在）。 -/
theorem theorem_4_1_driver_ownP_blockFindCum
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((blockBatch (DL P E₀)).historyOpt.lostOn E₀ (blockBatch (DL P E₀)).schedOpt : ℝ) *
          Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (hw : OrderedByWeight G)
    (hmono : ∀ (P : Finset V) (E₀ : Finset E) (e f : E), G.weight e < G.weight f →
      (DL P E₀).slot e ≤ (DL P E₀).slot f)
    (spk : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∃ a c : E,
      (blockBatch (DL P E₀)).historyOpt.spoke ((blockBatch (DL P E₀)).schedOpt e).1
        ((blockBatch (DL P E₀)).schedOpt e).2 (G.src e) = some a ∧
      (blockBatch (DL P E₀)).historyOpt.spoke ((blockBatch (DL P E₀)).schedOpt e).1
        ((blockBatch (DL P E₀)).schedOpt e).2 (G.dst e) = some c)
    (F₁ : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (hnext : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      F₁ P E₀ e ⊆ nextForestL (blockBatch (DL P E₀)) e)
    (S : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (es : ∀ (P : Finset V) (E₀ : Finset E), E → List E)
    (hmsf : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      IsMSFOf G (S P E₀ e) (F₁ P E₀ e))
    (hSB : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ∀ p : Fin (tOf P E₀) × Fin (tOf P E₀), p.1 ≤ ((blockBatch (DL P E₀)).schedOpt e).1 →
        (blockBatch (DL P E₀)).B p.1 p.2 ⊆ S P E₀ e)
    (hlift : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      Path G (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
        ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2)
        (G.src e)) (es P E₀ e)
        (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
          ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2)
          (G.dst e)))
    (hliftmem : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ g ∈ es P E₀ e,
      g ∈ S P E₀ e ∧ G.weight g ≤ G.weight e)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (blockBatch (DL P E₀)))
    {γ : ℝ} (hγ128 : 128 ≤ γ) {j : ℕ}
    (hj : displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8)
    (hnP : ∀ (P : Finset V) (E₀ : Finset E),
      (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL (fun P E₀ => blockBatch (DL P E₀)))
      (driverStrategyL_wf_opt (fun P E₀ => blockBatch (DL P E₀))) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost (driverLeaf (fun P E₀ => blockBatch (DL P E₀))) kn P E₀ : ℕ) : ℝ) ≤
        c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_blockFindConnDerived DL hlost hw hmono spk F₁ hnext S es hmsf hSB
    hlift hliftmem
    (fun P E₀ => blockBatch_hsome_of_cum (DL P E₀) (spk P E₀))
    (fun P E₀ => blockBatch_hspokeW_of_cum (DL P E₀) hw (spk P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
