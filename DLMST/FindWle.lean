/-
# 第四百六十四批：`hWle` 由批次权重界导出（FindWle）

FindBranch4 的 find 支表面上，`hWle`（`p(e) ≤ w(e)`，Lemma 3.2 第二支）此前是独立输入。
本批消去它：`p(e)` 是「指派轮辐条的权重较大者」，而指派轮正是 `e` 自己所在的批次
（`blockBatch_mem_B`），且 `¬supported ⟹ e ∉ roundData.F`（`supported_of_mem` 的逆否）——于是
辐条不重于 `e`（`historyOpt_spoke_weight_le_of_batch`，`spokeOfOpt` 的最小性）。前提只剩
「指派轮两端辐条都是 `some`」——这与工程支（`blockBatch_badFor` 的 `spk`）**同一件**事实。

* `blockBatch_supported_of_mem`：`e ∈ F ⟹ supported`（`Conn.step` + `belowLe_mem`）；
* `blockBatch_hWle_not`：辐条存在 + `¬supported` ⟹ `pEOpt ≤ w(e)`；
* `blockBatch_badFor_SB_findWle`／`LeafDriver.theorem_4_1_driver_ownP_blockFindWle`：
  `hWle` 从表面消失，换成 `spk`（辐条存在）。
-/
import DLMST.FindBranch4
import DLMST.BatchData
import DLMST.BlockBatch

namespace DLMST

/-! ## 1. 隶属即支持 -/

section Supported

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **边在森林里 ⟹ 被支持**（单边走步，权重 `w(e) ≤ w(e)`）。 -/
theorem supported_of_mem_self {F : Finset E} {e : E} (h : e ∈ F) : supported G F e :=
  Conn.step e (belowLe_mem.mpr ⟨h, le_rfl⟩)

end Supported

/-! ## 2. `hWle` 的导出 -/

namespace DriverLite

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **`hWle`（块批次版，条件式）**：指派轮两端辐条都是 `some` 且 `e` 不被支持 ⟹
`p(e) ≤ w(e)`。辐条来自 `e` 自己的批次（`blockBatch_mem_B`），且 `¬supported` 给出 `e ∉ F`。 -/
theorem blockBatch_hWle_not (R : DriverLite G P E₀ t) (hw : OrderedByWeight G) {e : E}
    (he : e ∈ E₀) {a c : E}
    (ha : (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
      ((blockBatch R).schedOpt e).2 (G.src e) = some a)
    (hb : (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
      ((blockBatch R).schedOpt e).2 (G.dst e) = some c)
    (hnot : ¬ supported G (blockBatch R).roundData.F e) :
    pEOpt G ((blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
      ((blockBatch R).schedOpt e).2) e ≤ G.weight e := by
  rw [pEOpt_eq_max ha hb]
  refine max_le ?_ ?_
  · exact historyOpt_spoke_weight_le_of_batch (blockBatch R) hw (blockBatch_mem_B R he)
      (Or.inl rfl) (fun h => hnot (supported_of_mem_self h)) a ha
  · exact historyOpt_spoke_weight_le_of_batch (blockBatch R) hw (blockBatch_mem_B R he)
      (Or.inr rfl) (fun h => hnot (supported_of_mem_self h)) c hb

/-- **`hbad` 的 find 支表面（`hWle` 消去版）**：`hWle` 换成 `spk`（指派轮辐条存在）。 -/
theorem blockBatch_badFor_SB_findWle (R : DriverLite G P E₀ t) (h0 : 0 < t)
    (hw : OrderedByWeight G)
    (spk : ∀ e ∈ E₀, ∃ a c : E,
      (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 (G.src e) = some a ∧
      (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 (G.dst e) = some c)
    (F₁ : E → Finset E)
    (hnext : ∀ e ∈ E₀, F₁ e ⊆ nextForestL (blockBatch R) e)
    (S : E → Finset E) (es : E → List E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hSB : ∀ e ∈ E₀,
      ∀ p : Fin t × Fin t, p.1 ≤ ((blockBatch R).schedOpt e).1 →
      (blockBatch R).B p.1 p.2 ⊆ S e)
    (hlift : ∀ e ∈ E₀, Path G (portalOpt G ((blockBatch R).historyOpt.spoke
      ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) (G.src e)) (es e)
      (portalOpt G ((blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2) (G.dst e)))
    (hliftmem : ∀ e ∈ E₀, ∀ g ∈ es e, g ∈ S e ∧ G.weight g ≤ G.weight e)
    (hsome : ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      (blockBatch R).historyOpt.spoke c j (G.src e) ≠ none ∧
        (blockBatch R).historyOpt.spoke c j (G.dst e) ≠ none)
    (hspokeW : ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      (∀ g : E, (blockBatch R).historyOpt.spoke c j (G.src e) = some g →
        G.weight g ≤ pEOpt G ((blockBatch R).historyOpt.spoke
          ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e) ∧
      (∀ g : E, (blockBatch R).historyOpt.spoke c j (G.dst e) = some g →
        G.weight g ≤ pEOpt G ((blockBatch R).historyOpt.spoke
          ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e))
    (hspokeConn : ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      Conn G (belowLe G (blockBatch R).roundData.F
          (pEOpt G ((blockBatch R).historyOpt.spoke
            ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e))
        (G.src e) (portalOpt G ((blockBatch R).historyOpt.spoke c j) (G.src e)) ∧
      Conn G (belowLe G (blockBatch R).roundData.F
          (pEOpt G ((blockBatch R).historyOpt.spoke
            ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e))
        (G.dst e) (portalOpt G ((blockBatch R).historyOpt.spoke c j) (G.dst e))) :
    ∀ e ∈ E₀, ¬ supported G (blockBatch R).roundData.F e →
      (blockBatch R).historyOpt.badFor e ((blockBatch R).schedOpt e) :=
  blockBatch_badFor_SB_findConn R h0 F₁ hnext S es hmsf hSB hlift hliftmem
    (fun e he hnot => by
      obtain ⟨a, c, ha, hb⟩ := spk e he
      exact blockBatch_hWle_not R hw he ha hb hnot)
    hsome hspokeW hspokeConn

end DriverLite

/-! ## 3. Theorem 4.1 的 find 支（`hWle` 消去） -/

namespace DriverLite

namespace LeafDriver

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（`hWle` 消去版）**：`hWle` 不再是前提——由 `spk` + 批次权重界在内部导出。 -/
theorem theorem_4_1_driver_ownP_blockFindWle
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((blockBatch (DL P E₀)).historyOpt.lostOn E₀ (blockBatch (DL P E₀)).schedOpt : ℝ) *
          Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (hw : OrderedByWeight G)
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
    (hsome : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ c j : Fin (tOf P E₀),
      ((blockBatch (DL P E₀)).schedOpt e).1 < c →
      (blockBatch (DL P E₀)).historyOpt.pref e c j = Pref.find →
      (blockBatch (DL P E₀)).historyOpt.spoke c j (G.src e) ≠ none ∧
        (blockBatch (DL P E₀)).historyOpt.spoke c j (G.dst e) ≠ none)
    (hspokeW : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ c j : Fin (tOf P E₀),
      ((blockBatch (DL P E₀)).schedOpt e).1 < c →
      (blockBatch (DL P E₀)).historyOpt.pref e c j = Pref.find →
      (∀ g : E, (blockBatch (DL P E₀)).historyOpt.spoke c j (G.src e) = some g →
        G.weight g ≤ pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
          ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e) ∧
      (∀ g : E, (blockBatch (DL P E₀)).historyOpt.spoke c j (G.dst e) = some g →
        G.weight g ≤ pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
          ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e))
    (hspokeConn : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ∀ c j : Fin (tOf P E₀), ((blockBatch (DL P E₀)).schedOpt e).1 < c →
      (blockBatch (DL P E₀)).historyOpt.pref e c j = Pref.find →
      Conn G (belowLe G (blockBatch (DL P E₀)).roundData.F
          (pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
            ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e))
        (G.src e) (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke c j) (G.src e)) ∧
      Conn G (belowLe G (blockBatch (DL P E₀)).roundData.F
          (pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
            ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e))
        (G.dst e) (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke c j) (G.dst e)))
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
  theorem_4_1_driver_ownP_badFor (fun P E₀ => blockBatch (DL P E₀)) hlost
    (fun P E₀ => blockBatch_badFor_SB_findWle (DL P E₀)
      (lt_of_lt_of_le (by norm_num) (htOf P E₀)) hw (spk P E₀) (F₁ P E₀) (hnext P E₀)
      (S P E₀) (es P E₀) (hmsf P E₀) (hSB P E₀) (hlift P E₀) (hliftmem P E₀)
      (hsome P E₀) (hspokeW P E₀) (hspokeConn P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
