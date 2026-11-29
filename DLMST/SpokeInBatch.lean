import DLMST.BlockBatch

/-!
# 第四百五十六批：辐条落在本轮批次里——`hσS` 降为批次包含

第四百五十三批的表面里 `hσS` 逐个辐条要求「辐条 ∈ 子实例 `S`」。本批先证辐条本身就在本轮批次里
（`spokeOfOpt` 是 `selAt` 的成员，`selAt ⊆ Bv ⊆ B`），于是子实例子前提降为**批次包含**
`B ⊆ S`（弱于逐辐条要求：批次一般大于辐条集）：

* `DriverLite.historyOpt_spoke_mem_B` —— `some` 辐条 ∈ `R.B b i`；
* `StepDataOpt.ofBatchDataSB` —— 用 `hSB : B ⊆ S` 代替 `hσS` 的逐边数据构造；
* `DriverLite.badFor_of_batchSB` —— 块批次驱动上的 `hbad`（表面无 `hfroz`／`hbB`／`hσS`）；
* `LeafDriver.theorem_4_1_driver_ownP_blockSB` —— Theorem 4.1 的最终块批次表面。

**边界（诚实）**：`hSB`（本轮批次 ⊆ 子实例）是论文「孩子实例装入该轮派发边」的算法数据；
`spk`（两端辐条 `some`、门户互异）是 Lemma 3.7 的几何适用条件；`hlost`（B6）、`KB`、`hnP`、
`htd` 与义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **`some` 辐条落在某个不晚于本块的批次里**：累积辐条来自 `≤ b` 各块 `selAt` 的成员，
`selAt ⊆ Bv ⊆ B`。 -/
theorem historyOpt_spoke_mem_B (R : DriverLite G P E₀ t) {b i : Fin t} {v : V} {g : E}
    (h : R.historyOpt.spoke b i v = some g) :
    ∃ p : Fin t × Fin t, p.1 ≤ b ∧ g ∈ R.B p.1 p.2 := by
  obtain ⟨p, hpb, hp⟩ := mem_cumSet.mp (cumSpoke_mem (by simpa using h))
  exact ⟨p, hpb, (mem_Bv.mp ((batchSpec_selAt G (R.B p.1 p.2)
    (fun x => x ∉ R.roundData.F) R.quota).sel_sub v (spokeOfOpt_mem hp))).1⟩

end DriverLite

namespace StepDataOpt

/-- **逐边单层数据的批次构造（`hSB` 版）**：子实例子前提降为「本轮批次 ⊆ `S`」。 -/
noncomputable def ofBatchDataSB {P : Finset V} {E₀ : Finset E} {t : ℕ}
    (R : DriverLite G P E₀ t) {e : E} {F₁ : Finset E} {a c : E}
    (hw : OrderedByWeight G)
    (ha : R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 (G.src e) = some a)
    (hb : R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 (G.dst e) = some c)
    (h3 : other G (G.src e) a ≠ other G (G.dst e) c)
    (heB : e ∈ R.B (R.schedOpt e).1 (R.schedOpt e).2)
    (hfroz : ∀ i, R.historyOpt.spoke (R.schedOpt e).1 i =
      R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
    (hret : ∀ i, (((R.schedOpt e).2).val + 1 : ℕ) ≤ i.val →
      F₁ ⊆ R.historyOpt.forest (R.schedOpt e).1 i)
    (hsub : F₁ ⊆ R.roundData.F)
    (S : Finset E) (es : List E)
    (hmsf : IsMSFOf G S F₁)
    (hSB : ∀ p : Fin t × Fin t, p.1 ≤ (R.schedOpt e).1 → R.B p.1 p.2 ⊆ S)
    (hlift : Path G (portalOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
      (G.src e)) es (portalOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) (G.dst e)))
    (hliftmem : ∀ g ∈ es, g ∈ S ∧ G.weight g ≤ G.weight e)
    (hnot : ¬ supported G R.roundData.F e) :
    StepDataOpt (G := G) R.historyOpt e R.roundData.F F₁ (R.schedOpt e).1 (R.schedOpt e).2 :=
  ofBatchData (G := G) R hw ha hb h3 heB hfroz hret hsub S es hmsf
    (fun x g h => by
      obtain ⟨p, hpb, hp⟩ := DriverLite.historyOpt_spoke_mem_B R h
      exact hSB p hpb hp) hlift hliftmem hnot

end StepDataOpt

namespace DriverLite

/-- **`hbad`（批次包含表面）**：`hσS` 降为 `B ⊆ S`。 -/
theorem badFor_of_batchSB (R : DriverLite G P E₀ t) (hw : OrderedByWeight G)
    (spk : ∀ e ∈ E₀, ∃ a c : E,
      R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 (G.src e) = some a ∧
      R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 (G.dst e) = some c ∧
      other G (G.src e) a ≠ other G (G.dst e) c)
    (hbB : ∀ e ∈ E₀, e ∈ R.B (R.schedOpt e).1 (R.schedOpt e).2)
    (F₁ : E → Finset E)
    (hfroz : ∀ e ∈ E₀, ∀ i, R.historyOpt.spoke (R.schedOpt e).1 i =
      R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
    (hret : ∀ e ∈ E₀, ∀ i, (((R.schedOpt e).2).val + 1 : ℕ) ≤ i.val →
      F₁ e ⊆ R.historyOpt.forest (R.schedOpt e).1 i)
    (hsub : ∀ e ∈ E₀, F₁ e ⊆ R.roundData.F)
    (S : E → Finset E) (es : E → List E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hSB : ∀ e ∈ E₀, ∀ p : Fin t × Fin t, p.1 ≤ (R.schedOpt e).1 → R.B p.1 p.2 ⊆ S e)
    (hlift : ∀ e ∈ E₀, Path G (portalOpt G (R.historyOpt.spoke (R.schedOpt e).1
      (R.schedOpt e).2) (G.src e)) (es e) (portalOpt G (R.historyOpt.spoke (R.schedOpt e).1
      (R.schedOpt e).2) (G.dst e)))
    (hliftmem : ∀ e ∈ E₀, ∀ g ∈ es e, g ∈ S e ∧ G.weight g ≤ G.weight e) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.historyOpt.badFor e (R.schedOpt e) := by
  intro e he hnot
  obtain ⟨a, c, ha, hb, h3⟩ := spk e he
  exact (StepDataOpt.ofBatchDataSB (G := G) R hw ha hb h3 (hbB e he) (hfroz e he)
    (hret e he) (hsub e he) (S e) (es e) (hmsf e he) (hSB e he) (hlift e he)
    (hliftmem e he) hnot).badFor hnot

/-- 块批次驱动上的 `hbad`：`hfroz`／`hbB`／`hσS` 都已消去。 -/
theorem blockBatch_badFor_SB (R : DriverLite G P E₀ t) (h0 : 0 < t)
    (hw : OrderedByWeight G)
    (spk : ∀ e ∈ E₀, ∃ a c : E,
      (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 (G.src e) = some a ∧
      (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 (G.dst e) = some c ∧
      other G (G.src e) a ≠ other G (G.dst e) c)
    (F₁ : E → Finset E)
    (hret : ∀ e ∈ E₀, ∀ i, (((blockBatch R).schedOpt e).2).val + 1 ≤ i.val →
      F₁ e ⊆ (blockBatch R).historyOpt.forest ((blockBatch R).schedOpt e).1 i)
    (hsub : ∀ e ∈ E₀, F₁ e ⊆ (blockBatch R).roundData.F)
    (S : E → Finset E) (es : E → List E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hSB : ∀ e ∈ E₀, ∀ p : Fin t × Fin t, p.1 ≤ ((blockBatch R).schedOpt e).1 →
      (blockBatch R).B p.1 p.2 ⊆ S e)
    (hlift : ∀ e ∈ E₀, Path G (portalOpt G ((blockBatch R).historyOpt.spoke
      ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) (G.src e)) (es e)
      (portalOpt G ((blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
      ((blockBatch R).schedOpt e).2) (G.dst e)))
    (hliftmem : ∀ e ∈ E₀, ∀ g ∈ es e, g ∈ S e ∧ G.weight g ≤ G.weight e) :
    ∀ e ∈ E₀, ¬ supported G (blockBatch R).roundData.F e →
      (blockBatch R).historyOpt.badFor e ((blockBatch R).schedOpt e) :=
  badFor_of_batchSB (blockBatch R) hw spk
    (fun e he => blockBatch_mem_B R he) F₁
    (fun e _ i => funext (fun v => frozen_spoke_eq (blockBatch R) h0 _ i _ v))
    hret hsub S es hmsf hSB hlift hliftmem

end DriverLite

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（块批次 + 批次包含表面）**。 -/
theorem theorem_4_1_driver_ownP_blockSB
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((blockBatch (DL P E₀)).historyOpt.lostOn E₀ (blockBatch (DL P E₀)).schedOpt : ℝ) *
        Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (hw : ∀ (P : Finset V) (E₀ : Finset E), OrderedByWeight G)
    (spk : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∃ a c : E,
      (blockBatch (DL P E₀)).historyOpt.spoke ((blockBatch (DL P E₀)).schedOpt e).1
        ((blockBatch (DL P E₀)).schedOpt e).2 (G.src e) = some a ∧
      (blockBatch (DL P E₀)).historyOpt.spoke ((blockBatch (DL P E₀)).schedOpt e).1
        ((blockBatch (DL P E₀)).schedOpt e).2 (G.dst e) = some c ∧
      other G (G.src e) a ≠ other G (G.dst e) c)
    (F₁ : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (hret : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ i,
      (((blockBatch (DL P E₀)).schedOpt e).2).val + 1 ≤ i.val →
        F₁ P E₀ e ⊆ (blockBatch (DL P E₀)).historyOpt.forest
          ((blockBatch (DL P E₀)).schedOpt e).1 i)
    (hsub : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      F₁ P E₀ e ⊆ (blockBatch (DL P E₀)).roundData.F)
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
        (G.src e)) (es P E₀ e) (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
        ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2)
        (G.dst e)))
    (hliftmem : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ g ∈ es P E₀ e,
      g ∈ S P E₀ e ∧ G.weight g ≤ G.weight e)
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
    (fun P E₀ =>
      blockBatch_badFor_SB (DL P E₀) (lt_of_lt_of_le (by norm_num) (htOf P E₀))
        (hw P E₀) (spk P E₀) (F₁ P E₀) (hret P E₀) (hsub P E₀) (S P E₀) (es P E₀)
        (hmsf P E₀) (hSB P E₀) (hlift P E₀) (hliftmem P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
