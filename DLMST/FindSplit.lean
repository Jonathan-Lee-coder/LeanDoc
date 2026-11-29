import DLMST.FindConn

/-!
# 第四百六十八批：两支合流——`spk` 从表面消去

第四百六十七批把 §3.2 的累积辐条接进主线后，find 支表面只剩 `spk`（指派轮两端辐条存在）
是几何输入。本批把它也消去：`¬supported` 给出 `e ∉ F`（`supported_of_mem_self` 的逆否），
故 `e` 在自己的批次 `B b i` 里**可采纳**、又是入射边——于是本块的选择集非空、本块候选存在，
累积辐条在本块即 `some`（`cumSet` 含本块 `spokeOfOpt`）：

* `blockBatch_cumSpoke_some_of_unsupp` —— `¬supported` ⟹ 指派轮两端累积辐条存在（非空 + `min'`）；
* `blockBatch_spoke_some_of_unsupp` —— `spk` 的条件版（`some` 形）；
* `blockBatch_hsome_cond`／`blockBatch_hspokeW_cond`／`blockBatch_hspokeConn_cond` ——
  第四百六十七批的 `hsome`／`hspokeW` 与第四百六十五批的 `hspokeConn` 在 `¬supported` 下的
  条件版（辐条存在改由 `cumSet_mono` 继续向更晚块传播；权重由 `cumSpoke_weight_le` 只降）；
* `blockBatch_hWle_cond` —— Lemma 3.2 第二支（`p(e) ≤ w(e)`）在 `¬supported` 下；
* `blockBatch_badFor_find_split` —— find 支（`pref = find` ⟹ `hbad`），无任何几何输入；
* `blockBatch_badFor_SB_splitCum`／`LeafDriver.theorem_4_1_driver_ownP_blockSplitCum` ——
  两支合流（`badFor_of_projOrFind_next`）：投影支由动作分派直接给出，find 支由本批导出。

**边界（诚实）**：表面 = `hw`（权序）+ `hmono`（§3.4 调度相容）+ `hnext`（行 19 时序）+ 子调用数据
（`F₁`／`S`／`es`／`hmsf`／`hSB`（前缀形）／`hlift`／`hliftmem`）+ 论文输入（`hlost`／`KB`／`htOf`／
`hnP`／`htd`）+ `[Nonempty E]`（扫描支持链的既有代价）。`hσS` 由前缀形 `hSB` +
`historyOpt_spoke_mem_B` 导出。义务 4 不变。

**更正（第 482 批）**：`[Nonempty E]` 已拆除——它是 Kruskal 支持链上**未被证明使用**的段变量残留
（`KruskalSpan` 去掉后即编译通过；`KruskalMsfOf`／`KruskalCertify`／`KruskalUnsupp`／`FindConn` 等
沿链同样只是残留），与本文件的定理内容无关。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace DriverLite

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **`¬supported` ⟹ 指派轮两端累积辐条存在**：`e` 在自己的批次里且可采纳，故本块选择集非空、
本块候选入选累积集。 -/
theorem blockBatch_cumSpoke_some_of_unsupp (R : DriverLite G P E₀ t) {e : E} (he : e ∈ E₀)
    (hnot : ¬ supported G (blockBatch R).roundData.F e) :
    ∀ v : V, incident G v e →
      ∃ a, cumSpoke (G := G) (blockBatch R).B
        (fun x => x ∉ (blockBatch R).roundData.F) (blockBatch R).quota
        ((blockBatch R).schedOpt e).1 v = some a := by
  intro v hv
  have hbv : e ∈ Bv G v ((blockBatch R).B ((blockBatch R).schedOpt e).1
      ((blockBatch R).schedOpt e).2) :=
    mem_Bv.mpr ⟨blockBatch_mem_B R he, hv⟩
  have hade : e ∉ (blockBatch R).roundData.F := fun h => hnot (supported_of_mem_self h)
  obtain ⟨r, hrep, -⟩ := exists_rep (grp := other G v)
    (adm := fun x => x ∉ (blockBatch R).roundData.F) hbv hade
  have hne : (repsAt G ((blockBatch R).B ((blockBatch R).schedOpt e).1
      ((blockBatch R).schedOpt e).2) (fun x => x ∉ (blockBatch R).roundData.F) v).Nonempty :=
    ⟨r, mem_repsAt.mpr ⟨hrep.1, hrep⟩⟩
  have hselne := selAt_nonempty (blockBatch R).hquota hne
  obtain ⟨a, ha⟩ : ∃ a, spokeOfOpt (G := G)
      ((blockBatch R).B ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2)
      (fun x => x ∉ (blockBatch R).roundData.F) (blockBatch R).quota v = some a := by
    unfold spokeOfOpt
    rw [dif_pos hselne]
    exact ⟨_, rfl⟩
  exact cumSpoke_some_of_nonempty
    ⟨a, mem_cumSet.mpr ⟨(((blockBatch R).schedOpt e).1, ((blockBatch R).schedOpt e).2),
      le_rfl, ha⟩⟩

/-- **`spk` 的条件版**：`¬supported` ⟹ 指派轮两端辐条都是 `some`。 -/
theorem blockBatch_spoke_some_of_unsupp (R : DriverLite G P E₀ t) {e : E} (he : e ∈ E₀)
    (hnot : ¬ supported G (blockBatch R).roundData.F e) :
    ∃ a c, (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 (G.src e) = some a ∧
      (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 (G.dst e) = some c := by
  obtain ⟨a, ha⟩ := blockBatch_cumSpoke_some_of_unsupp R he hnot (G.src e) (Or.inl rfl)
  obtain ⟨c, hc⟩ := blockBatch_cumSpoke_some_of_unsupp R he hnot (G.dst e) (Or.inr rfl)
  exact ⟨a, c, by simpa using ha, by simpa using hc⟩

/-- **`hsome` 的条件版**：`¬supported` + 本块辐条存在 + 累积单调 ⟹ 更晚块的辐条存在。 -/
theorem blockBatch_hsome_cond (R : DriverLite G P E₀ t) {e : E} (he : e ∈ E₀)
    (hnot : ¬ supported G (blockBatch R).roundData.F e) :
    ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      (blockBatch R).historyOpt.spoke c j (G.src e) ≠ none ∧
        (blockBatch R).historyOpt.spoke c j (G.dst e) ≠ none := by
  intro c j hlt _
  obtain ⟨a, ha⟩ := blockBatch_cumSpoke_some_of_unsupp R he hnot (G.src e) (Or.inl rfl)
  obtain ⟨b, hb⟩ := blockBatch_cumSpoke_some_of_unsupp R he hnot (G.dst e) (Or.inr rfl)
  constructor
  · obtain ⟨hh, hh'⟩ := cumSpoke_exists_of_le (G := G) (le_of_lt hlt) ha
    show cumSpoke (G := G) (blockBatch R).B
      (fun x => x ∉ (blockBatch R).roundData.F) (blockBatch R).quota c (G.src e) ≠ none
    rw [hh']
    simp
  · obtain ⟨hh, hh'⟩ := cumSpoke_exists_of_le (G := G) (le_of_lt hlt) hb
    show cumSpoke (G := G) (blockBatch R).B
      (fun x => x ∉ (blockBatch R).roundData.F) (blockBatch R).quota c (G.dst e) ≠ none
    rw [hh']
    simp

/-- **`hspokeW` 的条件版**：更晚块的辐条不重于 `p(e)`（累积权重只降）——`p(e)` 是指派轮两端
辐条权重的较大者。 -/
theorem blockBatch_hspokeW_cond (R : DriverLite G P E₀ t) (hw : OrderedByWeight G) {e : E}
    (he : e ∈ E₀) (hnot : ¬ supported G (blockBatch R).roundData.F e) :
    ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      (∀ g : E, (blockBatch R).historyOpt.spoke c j (G.src e) = some g →
        G.weight g ≤ pEOpt G ((blockBatch R).historyOpt.spoke
          ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e) ∧
      (∀ g : E, (blockBatch R).historyOpt.spoke c j (G.dst e) = some g →
        G.weight g ≤ pEOpt G ((blockBatch R).historyOpt.spoke
          ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e) := by
  intro c j hlt _
  obtain ⟨a, ha⟩ := blockBatch_cumSpoke_some_of_unsupp R he hnot (G.src e) (Or.inl rfl)
  obtain ⟨b, hb⟩ := blockBatch_cumSpoke_some_of_unsupp R he hnot (G.dst e) (Or.inr rfl)
  have ha' : (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
      ((blockBatch R).schedOpt e).2 (G.src e) = some a := by simpa using ha
  have hb' : (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
      ((blockBatch R).schedOpt e).2 (G.dst e) = some b := by simpa using hb
  have hp := pEOpt_eq_max (G := G) ha' hb'
  constructor
  · intro g hg
    have hg' : cumSpoke (G := G) (blockBatch R).B
        (fun x => x ∉ (blockBatch R).roundData.F) (blockBatch R).quota c (G.src e) = some g :=
      by simpa using hg
    have hw1 : G.weight g ≤ G.weight a := cumSpoke_weight_le (G := G) hw (le_of_lt hlt) ha hg'
    rw [hp]
    exact le_trans hw1 (le_max_left _ _)
  · intro g hg
    have hg' : cumSpoke (G := G) (blockBatch R).B
        (fun x => x ∉ (blockBatch R).roundData.F) (blockBatch R).quota c (G.dst e) = some g :=
      by simpa using hg
    have hw1 : G.weight g ≤ G.weight b := cumSpoke_weight_le (G := G) hw (le_of_lt hlt) hb hg'
    rw [hp]
    exact le_trans hw1 (le_max_right _ _)

/-- **`hspokeConn` 的条件版**：更晚 `find` 轮的辐条门户在 `F≤p(e)` 中连通——扫描支持 +
`hmono`（槽位相容），辐条取条件版 `hsome`／`hspokeW`。 -/
theorem blockBatch_hspokeConn_cond (R : DriverLite G P E₀ t) (hord : OrderedByWeight G)
    (hmono : ∀ e f : E, G.weight e < G.weight f → R.slot e ≤ R.slot f) {e : E} (he : e ∈ E₀)
    (hnot : ¬ supported G (blockBatch R).roundData.F e) :
    ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      Conn G (belowLe G (blockBatch R).roundData.F
          (pEOpt G ((blockBatch R).historyOpt.spoke
            ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e))
        (G.src e) (portalOpt G ((blockBatch R).historyOpt.spoke c j) (G.src e)) ∧
      Conn G (belowLe G (blockBatch R).roundData.F
          (pEOpt G ((blockBatch R).historyOpt.spoke
            ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e))
        (G.dst e) (portalOpt G ((blockBatch R).historyOpt.spoke c j) (G.dst e)) := by
  intro c j hlt hp
  obtain ⟨hWs, hWd⟩ := blockBatch_hspokeW_cond R hord he hnot c j hlt hp
  obtain ⟨hss, hsd⟩ := blockBatch_hsome_cond R he hnot c j hlt hp
  refine ⟨?_, ?_⟩
  · cases hg : (blockBatch R).historyOpt.spoke c j (G.src e) with
    | none => exact absurd hg hss
    | some g =>
      exact conn_portal_of_conn (cumSpoke_incident (G := G) (by simpa using hg))
        (blockBatch_supported_of_spoke R hord hmono hg) hg (hWs g hg)
  · cases hg : (blockBatch R).historyOpt.spoke c j (G.dst e) with
    | none => exact absurd hg hsd
    | some g =>
      exact conn_portal_of_conn (cumSpoke_incident (G := G) (by simpa using hg))
        (blockBatch_supported_of_spoke R hord hmono hg) hg (hWd g hg)

/-- **`hWle` 的条件版**：`¬supported` ⟹ `p(e) ≤ w(e)`（辐条不重于 `e`，`e` 在自己批次里）。 -/
theorem blockBatch_hWle_cond (R : DriverLite G P E₀ t) (hw : OrderedByWeight G) {e : E}
    (he : e ∈ E₀) (hnot : ¬ supported G (blockBatch R).roundData.F e) :
    pEOpt G ((blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
      ((blockBatch R).schedOpt e).2) e ≤ G.weight e := by
  obtain ⟨a, c, ha, hb⟩ := blockBatch_spoke_some_of_unsupp R he hnot
  exact blockBatch_hWle_not R hw he ha hb hnot

/-- **find 支（无几何输入）**：`¬supported` 且指派轮取 `find` ⟹ 该轮是坏轮。 -/
theorem blockBatch_badFor_find_split (R : DriverLite G P E₀ t) (hw : OrderedByWeight G)
    (hmono : ∀ e f : E, G.weight e < G.weight f → R.slot e ≤ R.slot f) {e : E} (he : e ∈ E₀)
    (hnot : ¬ supported G (blockBatch R).roundData.F e)
    (hfin : (blockBatch R).historyOpt.pref e ((blockBatch R).schedOpt e).1
      ((blockBatch R).schedOpt e).2 = Pref.find) :
    (blockBatch R).historyOpt.badFor e ((blockBatch R).schedOpt e) :=
  badFor_of_find_driver4 (blockBatch R) (blockBatch_hWle_cond R hw he hnot) hnot
    (fun c j hlt hp => blockBatch_hsome_cond R he hnot c j hlt hp)
    (fun c j hlt hp => blockBatch_hspokeW_cond R hw he hnot c j hlt hp)
    (fun c j hlt hp => blockBatch_hspokeConn_cond R hw hmono he hnot c j hlt hp)
    hfin

/-- **`hbad`（两支合流，无 `spk`）**：投影支由动作分派直接给出（`badFor_of_proj` 无需辐条假设），
find 支由本批从批次成员导出。 -/
theorem blockBatch_badFor_SB_splitCum (R : DriverLite G P E₀ t) (h0 : 0 < t)
    (hw : OrderedByWeight G)
    (hmono : ∀ e f : E, G.weight e < G.weight f → R.slot e ≤ R.slot f)
    (F₁ : E → Finset E)
    (hnext : ∀ e ∈ E₀, F₁ e ⊆ nextForestL (blockBatch R) e)
    (S : E → Finset E) (es : E → List E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hSB : ∀ e ∈ E₀, ∀ p : Fin t × Fin t,
      p.1 ≤ ((blockBatch R).schedOpt e).1 → (blockBatch R).B p.1 p.2 ⊆ S e)
    (hlift : ∀ e ∈ E₀, Path G (portalOpt G ((blockBatch R).historyOpt.spoke
      ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) (G.src e)) (es e)
      (portalOpt G ((blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
      ((blockBatch R).schedOpt e).2) (G.dst e)))
    (hliftmem : ∀ e ∈ E₀, ∀ g ∈ es e, g ∈ S e ∧ G.weight g ≤ G.weight e) :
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
    exact blockBatch_badFor_find_split (blockBatch R) hw hmono he hnot hp

end DriverLite

/-! ## 叶化表面：两支合流，无 `spk` -/

namespace DriverLite

namespace LeafDriver

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（两支合流表面）**：`spk`／`hsome`／`hspokeW`／`hspokeConn`／`hWle`／`hproj`
都不在表面上——投影支由动作分派给出，find 支由 §3.2 累积模型从批次成员导出。 -/
theorem theorem_4_1_driver_ownP_blockSplitCum
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((blockBatch (DL P E₀)).historyOpt.lostOn E₀ (blockBatch (DL P E₀)).schedOpt : ℝ) *
          Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (hw : OrderedByWeight G)
    (hmono : ∀ (P : Finset V) (E₀ : Finset E) (e f : E), G.weight e < G.weight f →
      (DL P E₀).slot e ≤ (DL P E₀).slot f)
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
  theorem_4_1_driver_ownP_badFor (fun P E₀ => blockBatch (DL P E₀)) hlost
    (fun P E₀ => blockBatch_badFor_SB_splitCum (DL P E₀)
      (lt_of_lt_of_le (by norm_num) (htOf P E₀)) hw (hmono P E₀) (F₁ P E₀)
      (hnext P E₀) (S P E₀) (es P E₀) (hmsf P E₀) (hSB P E₀) (hlift P E₀) (hliftmem P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
