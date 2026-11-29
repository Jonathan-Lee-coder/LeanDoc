import DLMST.SpokeInBatch

/-!
# 第四百五十八批：`spk`／`hw`／`hproj` 从表面消去——Lemma 3.7 两支分派

第四百五十六批的表面仍需 `spk`（每条实例边在指派的轮两端都有辐条且门户互异），其用途只有
一处：推出该轮动作为投影（`hproj`）。但 `spk` 并非论文事实——有边缺辐条时算法取 `find`，
`spk` 对这类边不成立。本批改为**按动作分派**：

* `DriverLite.badFor_of_proj` —— Lemma 3.7 的**投影支**，单个边：给定「该轮动作 = 投影」
  （`hproj`），由 `lemma37_project_errorOpt` 得 `error`，真值估计杀掉「估计错」一支 ⟹ `badFor`。
  **不需要** `spk`、**不需要**辐条权重界、**不需要**权序 `hw`。
* `DriverLite.badFor_of_projOrFind` —— 两支合并：投影支如上；`find` 支由 `hfind` 给出
  （论文 Lemma 3.7 的 find 支：无错时 find 边最终被支持，故「不被支持 & find」⟹ 指派轮是坏轮
  ——这是论文自己的结论，比本层的 `hfind` 强）。
* `DriverLite.blockBatch_badFor_SB_split`／`LeafDriver.theorem_4_1_driver_ownP_blockSplit` ——
  块批次驱动上的最终表面：无 `spk`／`hw`／`hproj`／`hσS`，`find` 支是 `hfind`。

**边界（诚实）**：`hfind` 是论文 Lemma 3.7 find 支的**弱化**记录（论文证明的是：无错 ⟹ 支持，
即该支在本模型语义下「不被支持且 find」不应出现；本层没有辐条更新的逐轮动态，无法在
`HistoryOpt` 上自行推出，故作为已命名前提）。`F₁`／`hret`／`hsub`／`S`／`es`／`hmsf`／`hSB`／
`hlift`／`hliftmem`（子调用数据）与 `hlost`／`KB`／`htOf`／`hnP`／`htd`／常数条件不变。义务 4 不变。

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

/-- **Lemma 3.7 投影支（单边）**：该轮动作是投影，且边不被返回森林支持 ⟹ 该轮对它是坏轮。
真值估计让 `error` 只剩坏轮一支。 -/
theorem badFor_of_proj (R : DriverLite G P E₀ t) {e : E} {F₁ : Finset E}
    (hfroz : ∀ i, R.historyOpt.spoke (R.schedOpt e).1 i =
      R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
    (hproj : R.historyOpt.pref e (R.schedOpt e).1 (R.schedOpt e).2 = Pref.project)
    (hret : ∀ i, (((R.schedOpt e).2).val + 1 : ℕ) ≤ i.val →
      F₁ ⊆ R.historyOpt.forest (R.schedOpt e).1 i)
    (hsub : F₁ ⊆ R.roundData.F)
    (S : Finset E) (es : List E) (hmsf : IsMSFOf G S F₁)
    (hσS : ∀ x g, R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 x = some g → g ∈ S)
    (hlift : Path G (portalOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
      (G.src e)) es (portalOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
      (G.dst e)))
    (hliftmem : ∀ g ∈ es, g ∈ S ∧ G.weight g ≤ G.weight e)
    (hnot : ¬ supported G R.roundData.F e) :
    R.historyOpt.badFor e (R.schedOpt e) := by
  have hconn : Conn G (belowLe G F₁ (max (G.weight e) (pEOpt G (R.historyOpt.spoke
      (R.schedOpt e).1 (R.schedOpt e).2) e))) (G.src e) (G.dst e) :=
    claim_3_6Opt hmsf (fun x g h => DriverLite.historyOpt_spoke_incident R h) hσS hlift hliftmem
  have hact : ∀ j, R.historyOpt.pref e (R.schedOpt e).1 j =
      actOfOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
        (R.historyOpt.forest (R.schedOpt e).1 j) e := by
    intro j
    rw [R.historyOpt_consistent e (R.schedOpt e).1 j, hfroz j]
  have hpref : ¬ prefFindOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
      (R.historyOpt.forest (R.schedOpt e).1 (R.schedOpt e).2) e := by
    intro hf
    have h1 : actOfOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
        (R.historyOpt.forest (R.schedOpt e).1 (R.schedOpt e).2) e = Pref.project := by
      rw [← hact (R.schedOpt e).2]
      exact hproj
    rw [actOfOpt_find hf] at h1
    exact Pref.noConfusion h1
  rcases lemma37_project_errorOpt (F₁ := R.roundData.F) (Fre := F₁)
    (σ := R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
    (F := R.historyOpt.forest (R.schedOpt e).1) (e := e)
    (b := (R.schedOpt e).1) (r := (R.schedOpt e).2)
    (R.historyOpt.pref e) (fun _ => R.historyOpt.pref e (R.schedOpt e).1 (R.schedOpt e).2)
    hact hpref hret hsub hconn hnot with h | h
  · exact h
  · exact absurd rfl h

/-- **两支分派**：投影支由 `badFor_of_proj` 给出；find 支由 `hfind`（论文 Lemma 3.7 的 find 支）给出。 -/
theorem badFor_of_projOrFind (R : DriverLite G P E₀ t) {e : E} {F₁ : Finset E}
    (hfroz : ∀ i, R.historyOpt.spoke (R.schedOpt e).1 i =
      R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
    (hret : ∀ i, (((R.schedOpt e).2).val + 1 : ℕ) ≤ i.val →
      F₁ ⊆ R.historyOpt.forest (R.schedOpt e).1 i)
    (hsub : F₁ ⊆ R.roundData.F)
    (S : Finset E) (es : List E) (hmsf : IsMSFOf G S F₁)
    (hσS : ∀ x g, R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 x = some g → g ∈ S)
    (hlift : Path G (portalOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
      (G.src e)) es (portalOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
      (G.dst e)))
    (hliftmem : ∀ g ∈ es, g ∈ S ∧ G.weight g ≤ G.weight e)
    (hnot : ¬ supported G R.roundData.F e)
    (hfind : R.historyOpt.pref e (R.schedOpt e).1 (R.schedOpt e).2 = Pref.find →
      R.historyOpt.badFor e (R.schedOpt e)) :
    R.historyOpt.badFor e (R.schedOpt e) := by
  by_cases hpr : R.historyOpt.pref e (R.schedOpt e).1 (R.schedOpt e).2 = Pref.project
  · exact R.badFor_of_proj hfroz hpr hret hsub S es hmsf hσS hlift hliftmem hnot
  · have hfin : R.historyOpt.pref e (R.schedOpt e).1 (R.schedOpt e).2 = Pref.find := by
      cases h : R.historyOpt.pref e (R.schedOpt e).1 (R.schedOpt e).2 with
      | find => rfl
      | project => exact absurd h hpr
    exact hfind hfin

/-- **`hbad` 的分派表面（块批次驱动）**：无线序 `hw`、无 `spk`、无 `hproj`。 -/
theorem blockBatch_badFor_SB_split (R : DriverLite G P E₀ t) (h0 : 0 < t)
    (F₁ : E → Finset E)
    (hret : ∀ e ∈ E₀, ∀ i, ((((blockBatch R).schedOpt e).2).val + 1 : ℕ) ≤ i.val →
      F₁ e ⊆ (blockBatch R).historyOpt.forest ((blockBatch R).schedOpt e).1 i)
    (hsub : ∀ e ∈ E₀, F₁ e ⊆ (blockBatch R).roundData.F)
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
  refine badFor_of_projOrFind (blockBatch R) (e := e) (F₁ := F₁ e)
    (fun i => funext (fun v => frozen_spoke_eq (blockBatch R) h0
      ((blockBatch R).schedOpt e).1 i ((blockBatch R).schedOpt e).2 v))
    (hret e he) (hsub e he) (S e) (es e) (hmsf e he) ?_ (hlift e he) (hliftmem e he) hnot ?_
  · intro x g h
    obtain ⟨p, hpb, hp⟩ := historyOpt_spoke_mem_B (blockBatch R) h
    exact hSB e he p hpb hp
  · intro hp
    exact hfind e he hnot hp

end DriverLite

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（分派表面）**：`hbad` 由两支给出——投影支的子递归数据 + find 支的论文结论。
辐条存在性 `spk`、权序 `hw`、动作前提 `hproj` 全部从表面消去。 -/
theorem theorem_4_1_driver_ownP_blockSplit
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((blockBatch (DL P E₀)).historyOpt.lostOn E₀ (blockBatch (DL P E₀)).schedOpt : ℝ) *
          Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (F₁ : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (hret : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ i,
      ((((blockBatch (DL P E₀)).schedOpt e).2).val + 1 : ℕ) ≤ i.val →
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
    (fun P E₀ => blockBatch_badFor_SB_split (DL P E₀)
      (lt_of_lt_of_le (by norm_num) (htOf P E₀)) (F₁ P E₀) (hret P E₀) (hsub P E₀)
      (S P E₀) (es P E₀) (hmsf P E₀) (hSB P E₀) (hlift P E₀) (hliftmem P E₀) (hfind P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
