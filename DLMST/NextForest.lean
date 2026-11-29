import DLMST.ProjSplit

/-!
# 第四百五十九批：返回包含降为「下一轮」——`hret`／`hsub` 由单轮前提推出

第四百五十八批的分派表面仍需 `hret`（子森林在**所有**后续轮的森林里）与 `hsub`（子森林 ⊆ 调用森林）。
二者都是前缀森林单调性的产物：调用森林 `forest b i` 是 `⋃_{p < roundIdx (b,i)} Fr p`，所以只需
子森林落在**紧随其后的那一轮**的森林里：

* `DriverLite.hret_of_next`：`F₁ ⊆ forest b (r+1)`（一个轮次，`hnext`）⟹ `hret`（全部后续轮），
  由 `forestUpTo_mono` + `roundIdx_le_of_le`；
* `DriverLite.hsub_of_next`：同一 `hnext` ⟹ `hsub`（`forestUpTo_sub`）；
* `DriverLite.badFor_of_projOrFind_next`、`DriverLite.blockBatch_badFor_SB_next`、
  `LeafDriver.theorem_4_1_driver_ownP_blockNext`：表面以 `hnext` 取代 `hret` + `hsub`。

**边界（诚实）**：`hnext` 是论文 §3.3「子调用返回的森林在该轮经精确 MSF 并入 `F`」的直译
（`Algorithm 1` 行 19）；它严格弱于 `hret ∧ hsub`（后者要求全部后续轮 + 全体调用森林）。其余表面
（`hfind`、`F₁`、`S`／`es`／`hmsf`／`hSB`／`hlift`／`hliftmem`、`hlost`／`KB`／`htOf`／`hnP`／`htd`、
常数条件）不变。义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
**更正（第四百六十三批）**：本模块的 find 支证书要求「后一个 `find` 轮的辐条 ∈ `roundData.F`」；
但驱动的辐条按 `adm = (· ∉ D.F)` 选取，`spoke_notMem_F` 机检其反面，故此强读法对本驱动
**不可满足**（`spoke_in_F_conflict`）。论文原文要的是「辐条门户在 `F≤p` 中连通」（Fact 2.5）。
修正版见 `FindBranch4.lean`（`conn_of_cert_conn` 一族、`*_blockFindConn`），主线以修正版为准；
本模块的定理只在「后无 `find` 轮」的退化情形下可实例化（此时前提空真、结论由 `badFind` 给出）。

-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **「下一轮的森林」**：轮次之后还有一轮就取那一轮的前缀森林，否则（块末轮）取整个调用森林。 -/
noncomputable def nextForestL (R : DriverLite G P E₀ t) (e : E) : Finset E :=
  if h : (R.schedOpt e).2.val + 1 < t then
    R.historyOpt.forest (R.schedOpt e).1 ⟨(R.schedOpt e).2.val + 1, h⟩
  else R.roundData.F

/-- **`hret` 由下一轮推出**：子森林落在 `nextForestL` 里 ⟹ 它落在所有后续轮的森林里
（前缀森林单调）。 -/
theorem hret_of_next (R : DriverLite G P E₀ t) {e : E} {F₁ : Finset E}
    (hnext : F₁ ⊆ R.nextForestL e) :
    ∀ i, (((R.schedOpt e).2).val + 1 : ℕ) ≤ i.val →
      F₁ ⊆ R.historyOpt.forest (R.schedOpt e).1 i := by
  intro i hi
  have hlt : (R.schedOpt e).2.val + 1 < t := by
    have := i.isLt
    omega
  have h : R.nextForestL e =
      R.historyOpt.forest (R.schedOpt e).1 ⟨(R.schedOpt e).2.val + 1, hlt⟩ := by
    unfold nextForestL
    rw [dite_eq_left hlt]
  rw [h] at hnext
  refine subset_trans hnext ?_
  show forestUpTo R.roundData ((R.schedOpt e).1, ⟨(R.schedOpt e).2.val + 1, hlt⟩)
    ⊆ forestUpTo R.roundData ((R.schedOpt e).1, i)
  exact CallOut.forestUpTo_mono R.roundData (roundIdx_le_of_le (Fin.le_def.mpr hi))

/-- **`hsub` 由下一轮推出**：下一轮的森林是前缀森林（⊆ 调用森林）；块末轮则直接是调用森林。 -/
theorem hsub_of_next (R : DriverLite G P E₀ t) {e : E} {F₁ : Finset E}
    (hnext : F₁ ⊆ R.nextForestL e) : F₁ ⊆ R.roundData.F := by
  by_cases hlt : (R.schedOpt e).2.val + 1 < t
  · have h : R.nextForestL e =
        R.historyOpt.forest (R.schedOpt e).1 ⟨(R.schedOpt e).2.val + 1, hlt⟩ := by
      unfold nextForestL
      rw [dite_eq_left hlt]
    rw [h] at hnext
    refine subset_trans hnext ?_
    show forestUpTo R.roundData ((R.schedOpt e).1, ⟨(R.schedOpt e).2.val + 1, hlt⟩)
      ⊆ R.roundData.F
    exact forestUpTo_sub R.roundData _
  · have h : R.nextForestL e = R.roundData.F := by
      unfold nextForestL
      rw [dite_eq_right hlt]
    rwa [h] at hnext

/-- **分派表面（下一轮版）**：`hret`／`hsub` 由 `hnext` 取代。 -/
theorem badFor_of_projOrFind_next (R : DriverLite G P E₀ t) {e : E} {F₁ : Finset E}
    (hfroz : ∀ i, R.historyOpt.spoke (R.schedOpt e).1 i =
      R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
    (hnext : F₁ ⊆ R.nextForestL e)
    (S : Finset E) (es : List E) (hmsf : IsMSFOf G S F₁)
    (hσS : ∀ x g, R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 x = some g → g ∈ S)
    (hlift : Path G (portalOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
      (G.src e)) es (portalOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
      (G.dst e)))
    (hliftmem : ∀ g ∈ es, g ∈ S ∧ G.weight g ≤ G.weight e)
    (hnot : ¬ supported G R.roundData.F e)
    (hfind : R.historyOpt.pref e (R.schedOpt e).1 (R.schedOpt e).2 = Pref.find →
      R.historyOpt.badFor e (R.schedOpt e)) :
    R.historyOpt.badFor e (R.schedOpt e) :=
  R.badFor_of_projOrFind hfroz (hret_of_next R hnext) (hsub_of_next R hnext)
    S es hmsf hσS hlift hliftmem hnot hfind

/-- **`hbad` 的下一轮表面（块批次驱动）**：`hret`／`hsub` 被单轮前提 `hnext` 取代。 -/
theorem blockBatch_badFor_SB_next (R : DriverLite G P E₀ t) (h0 : 0 < t)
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
    (hfind : ∀ e ∈ E₀, ¬ supported G (blockBatch R).roundData.F e →
      (blockBatch R).historyOpt.pref e ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 = Pref.find →
      (blockBatch R).historyOpt.badFor e ((blockBatch R).schedOpt e)) :
    ∀ e ∈ E₀, ¬ supported G (blockBatch R).roundData.F e →
      (blockBatch R).historyOpt.badFor e ((blockBatch R).schedOpt e) := by
  intro e he hnot
  refine badFor_of_projOrFind_next (blockBatch R) (e := e) (F₁ := F₁ e)
    (fun i => funext (fun v => frozen_spoke_eq (blockBatch R) h0
      ((blockBatch R).schedOpt e).1 i ((blockBatch R).schedOpt e).2 v))
    (hnext e he) (S e) (es e) (hmsf e he) ?_ (hlift e he) (hliftmem e he) hnot ?_
  · intro x g h
    obtain ⟨p, hpb, hp⟩ := historyOpt_spoke_mem_B (blockBatch R) h
    exact hSB e he p hpb hp
  · intro hp
    exact hfind e he hnot hp

end DriverLite

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（下一轮表面）**：子森林只要求在下一轮的森林里（论文行 19 的直译）。 -/
theorem theorem_4_1_driver_ownP_blockNext
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((blockBatch (DL P E₀)).historyOpt.lostOn E₀ (blockBatch (DL P E₀)).schedOpt : ℝ) *
          Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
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
    (hfind : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ¬ supported G (blockBatch (DL P E₀)).roundData.F e →
      (blockBatch (DL P E₀)).historyOpt.pref e ((blockBatch (DL P E₀)).schedOpt e).1
        ((blockBatch (DL P E₀)).schedOpt e).2 = Pref.find →
      (blockBatch (DL P E₀)).historyOpt.badFor e ((blockBatch (DL P E₀)).schedOpt e))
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
    (fun P E₀ => blockBatch_badFor_SB_next (DL P E₀)
      (lt_of_lt_of_le (by norm_num) (htOf P E₀)) (F₁ P E₀) (hnext P E₀)
      (S P E₀) (es P E₀) (hmsf P E₀) (hSB P E₀) (hlift P E₀) (hliftmem P E₀) (hfind P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
