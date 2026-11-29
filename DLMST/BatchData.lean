import DLMST.SlotData
import DLMST.SpokeMono

/-!
# 第四百五十三批：批次数据——`selAt` 成员条件降为「`e` 在本轮批次里」

第四百五十二批的表面上还留着 `sel : e ∈ selAt`（两端各一），它要求 `e` 落在本轮**按配额截断后的
选择集**里。本批只用 `e` 在**批次** `R.B b i` 里（外加 `e` 不被森林支持）就推出同样的权重界，
于是 `sel` 从表面上消失：

* `spokeOfOpt_eq_min'` —— `⊥` 辐条恰是最轻代表（第 128 批 `spokeOf_eq_min'` 的无 `[Nonempty E]`
  版本，配额截断对最小值无影响）；
* `repsAt_nonempty_of_spokeOfOpt_some` —— `some` 辐条 ⟹ 代表集非空（`selAt ⊆ repsAt`）；
* `spokeOfOpt_le_of_adm_edge` —— 辐条不重于**任何可采纳的批次入射边**（`exists_rep` 给出代表
  `r ≤ f`，辐条 `≤` 一切代表）；
* `DriverLite.historyOpt_spoke_weight_le_of_batch` —— 驱动侧：`f ∈ R.B b i`、`f` 在 `v` 处入射、
  `f ∉ F` ⟹ `some` 辐条不重于 `f`；
* `StepDataOpt.ofBatchData`／`DriverLite.badFor_of_batchData`／
  `LeafDriver.theorem_4_1_driver_ownP_batch` —— `hbad` 与 Theorem 4.1 的批次数据表面。

**为什么 `e ∉ F` 也不需要前提**：`¬ supported` 蕴含 `e ∉ F`（`supported_of_mem` 的逆否），
故「`e` 可采纳」直接由 `hnot` 给出。

**边界（诚实）**：`hbB`（`e` 在它自己那一轮的批次里）是驱动模型里「每边恰属一批」的结构条件——
论文里由轮扫分类直接给出（`schedOpt` 的来源 `clsOf`），但本驱动把批次 `B` 作为独立字段，故成员性
仍是前提。`spk`（两端辐条 `some`、门户互异）是 Lemma 3.7 的几何适用条件；`hfroz`／`hret`／`hsub`／
`hmsf`／`hσS`／`hlift`／`hliftmem` 是递归子调用的算法数据。`hlost`（B6）、`KB`、`hnP`、`htd` 与
义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **`⊥` 辐条恰是最轻代表**：配额截断（`1 ≤ k`）对最小值无影响。无 `[Nonempty E]`。 -/
theorem spokeOfOpt_eq_min' {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V}
    (hk : 1 ≤ k) (h : (repsAt G B adm v).Nonempty) :
    spokeOfOpt (G := G) B adm k v = some ((repsAt G B adm v).min' h) := by
  unfold spokeOfOpt
  have hne : (selAt G B adm k v).Nonempty := selAt_nonempty hk h
  rw [dif_pos hne]
  congr 1
  refine le_antisymm (Finset.min'_le _ _ (minRep_mem_selAt hk h)) ?_
  have hmem : (selAt G B adm k v).min' hne ∈ repsAt G B adm v := by
    have hrep : IsRep (other G v) adm (Bv G v B) ((selAt G B adm k v).min' hne) :=
      (batchSpec_selAt G B adm k).rep v _ (Finset.min'_mem _ _)
    exact mem_repsAt.mpr ⟨hrep.1, hrep⟩
  exact Finset.min'_le _ _ hmem

/-- `some` 辐条 ⟹ 代表集非空（`selAt ⊆ repsAt`）。 -/
theorem repsAt_nonempty_of_spokeOfOpt_some {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V}
    {g : E} (hg : spokeOfOpt (G := G) B adm k v = some g) :
    (repsAt G B adm v).Nonempty := by
  by_contra h
  have hsel : ¬ (selAt G B adm k v).Nonempty := by
    rintro ⟨f, hf⟩
    have hrep : IsRep (other G v) adm (Bv G v B) f := (batchSpec_selAt G B adm k).rep v f hf
    exact h ⟨f, mem_repsAt.mpr ⟨hrep.1, hrep⟩⟩
  rw [spokeOfOpt_none_iff.mpr hsel] at hg
  exact absurd hg (by simp)

/-- **辐条不重于任何可采纳的批次入射边**（`⊥` 版，无 `[Nonempty E]`）：可采纳边之上有其代表，
代表之上有辐条。 -/
theorem spokeOfOpt_le_of_adm_edge {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V}
    (hk : 1 ≤ k) (h : (repsAt G B adm v).Nonempty)
    {f : E} (hfB : f ∈ Bv G v B) (hfa : adm f) {g : E}
    (hg : spokeOfOpt (G := G) B adm k v = some g) : g ≤ f := by
  rw [spokeOfOpt_eq_min' hk h] at hg
  have hge : (repsAt G B adm v).min' h = g := Option.some.inj hg
  rw [← hge]
  obtain ⟨r, hrep, hgrp⟩ := exists_rep (grp := other G v) hfB hfa
  exact le_trans (Finset.min'_le _ _ (mem_repsAt.mpr ⟨hrep.1, hrep⟩))
    (hrep.2.2 f hfB hgrp.symm hfa)

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **驱动侧批次权重界**：`f ∈ R.B b i`、`f` 在 `v` 处入射、`f ∉ F` ⟹ `some` 辐条不重于 `f`。 -/
theorem historyOpt_spoke_le_of_batch (R : DriverLite G P E₀ t)
    {b i : Fin t} {v : V} {f : E} (hfB : f ∈ R.B b i) (hfi : incident G v f)
    (hfF : f ∉ R.roundData.F) {g : E}
    (hg : R.historyOpt.spoke b i v = some g) : g ≤ f := by
  have hg' : cumSpoke (G := G) R.B (fun x => x ∉ R.roundData.F) R.quota b v = some g := by
    simpa using hg
  have hbv : f ∈ Bv G v (R.B b i) := mem_Bv.mpr ⟨hfB, hfi⟩
  obtain ⟨r, hrep, -⟩ := exists_rep (grp := other G v) (adm := fun x => x ∉ R.roundData.F) hbv hfF
  have hne : (repsAt G (R.B b i) (fun x => x ∉ R.roundData.F) v).Nonempty :=
    ⟨r, mem_repsAt.mpr ⟨hrep.1, hrep⟩⟩
  have hselne : (selAt G (R.B b i) (fun x => x ∉ R.roundData.F) R.quota v).Nonempty :=
    selAt_nonempty R.hquota hne
  obtain ⟨a, ha⟩ : ∃ a,
      spokeOfOpt (G := G) (R.B b i) (fun x => x ∉ R.roundData.F) R.quota v = some a := by
    unfold spokeOfOpt
    rw [dif_pos hselne]
    exact ⟨_, rfl⟩
  have hamem : a ∈ cumSet (G := G) R.B (fun x => x ∉ R.roundData.F) R.quota b v :=
    mem_cumSet.mpr ⟨(b, i), le_rfl, ha⟩
  have haf : a ≤ f := spokeOfOpt_le_of_adm_edge (G := G) R.hquota hne hbv hfF ha
  have hga : g ≤ a := by
    unfold cumSpoke at hg'
    by_cases hcn : (cumSet (G := G) R.B (fun x => x ∉ R.roundData.F) R.quota b v).Nonempty
    · rw [dif_pos hcn] at hg'
      have hgg : g = (cumSet (G := G) R.B (fun x => x ∉ R.roundData.F) R.quota b v).min' hcn :=
        (Option.some.inj hg').symm
      rw [hgg]
      exact Finset.min'_le _ _ hamem
    · rw [dif_neg hcn] at hg'
      exact absurd hg' (by simp)
  exact le_trans hga haf

/-- 权重形式：同上，`OrderedByWeight` 转成权重比较。 -/
theorem historyOpt_spoke_weight_le_of_batch (R : DriverLite G P E₀ t)
    (hw : OrderedByWeight G) {b i : Fin t} {v : V} {f : E}
    (hfB : f ∈ R.B b i) (hfi : incident G v f) (hfF : f ∉ R.roundData.F) :
    ∀ g : E, R.historyOpt.spoke b i v = some g → G.weight g ≤ G.weight f :=
  fun g hg => hw g f (historyOpt_spoke_le_of_batch R hfB hfi hfF hg)

end DriverLite

namespace StepDataOpt

/-- **逐边单层数据的批次构造**：`hproj` 由投影规则推出（辐条权重来自批次成员 + `¬supported`
给出的 `e ∉ F`），`hspoke` 由 `spokeOfOpt` 入射性给出；其余为子递归数据与几何三条。 -/
noncomputable def ofBatchData {P : Finset V} {E₀ : Finset E} {t : ℕ}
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
    (hσS : ∀ x g, R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 x = some g → g ∈ S)
    (hlift : Path G (portalOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2)
      (G.src e)) es (portalOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) (G.dst e)))
    (hliftmem : ∀ g ∈ es, g ∈ S ∧ G.weight g ≤ G.weight e)
    (hnot : ¬ supported G R.roundData.F e) :
    StepDataOpt (G := G) R.historyOpt e R.roundData.F F₁ (R.schedOpt e).1 (R.schedOpt e).2 where
  hcons := R.historyOpt_consistent
  hproj :=
    R.pref_project_of_unsuppOpt ha hb h3
      (R.historyOpt_spoke_weight_le_of_batch hw heB (Or.inl rfl)
        (fun h => hnot (supported_of_mem h)) a ha)
      (R.historyOpt_spoke_weight_le_of_batch hw heB (Or.inr rfl)
        (fun h => hnot (supported_of_mem h)) c hb) hnot
  hfroz := hfroz
  hret := hret
  hsub := hsub
  S := S
  es := es
  hmsf := hmsf
  hspoke := fun x g h => R.historyOpt_spoke_incident h
  hσS := hσS
  hlift := hlift
  hliftmem := hliftmem

end StepDataOpt

namespace DriverLite

/-- **`hbad` 的批次数据表面**：每边一份子递归数据 + 几何三条 + 批次成员条件 + 权序。 -/
theorem badFor_of_batchData (R : DriverLite G P E₀ t) (hw : OrderedByWeight G)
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
    (hσS : ∀ e ∈ E₀, ∀ x g,
      R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 x = some g → g ∈ S e)
    (hlift : ∀ e ∈ E₀, Path G (portalOpt G (R.historyOpt.spoke (R.schedOpt e).1
      (R.schedOpt e).2) (G.src e)) (es e) (portalOpt G (R.historyOpt.spoke (R.schedOpt e).1
      (R.schedOpt e).2) (G.dst e)))
    (hliftmem : ∀ e ∈ E₀, ∀ g ∈ es e, g ∈ S e ∧ G.weight g ≤ G.weight e) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.historyOpt.badFor e (R.schedOpt e) := by
  intro e he hnot
  obtain ⟨a, c, ha, hb, h3⟩ := spk e he
  exact (StepDataOpt.ofBatchData (G := G) R hw ha hb h3 (hbB e he)
    (hfroz e he) (hret e he) (hsub e he) (S e) (es e) (hmsf e he) (hσS e he)
    (hlift e he) (hliftmem e he) hnot).badFor hnot

end DriverLite

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（批次数据表面）**：`sel`（`e ∈ selAt`）已被 `hbB`（`e` 在本轮批次里）取代，
`e ∉ F` 由 `¬supported` 自动给出。 -/
theorem theorem_4_1_driver_ownP_batch
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((DL P E₀).historyOpt.lostOn E₀ (DL P E₀).schedOpt : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (hw : ∀ (P : Finset V) (E₀ : Finset E), OrderedByWeight G)
    (spk : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∃ a c : E,
      (DL P E₀).historyOpt.spoke ((DL P E₀).schedOpt e).1 ((DL P E₀).schedOpt e).2 (G.src e) = some a ∧
      (DL P E₀).historyOpt.spoke ((DL P E₀).schedOpt e).1 ((DL P E₀).schedOpt e).2 (G.dst e) = some c ∧
      other G (G.src e) a ≠ other G (G.dst e) c)
    (hbB : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      e ∈ (DL P E₀).B ((DL P E₀).schedOpt e).1 ((DL P E₀).schedOpt e).2)
    (F₁ : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (hfroz : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ i,
      (DL P E₀).historyOpt.spoke ((DL P E₀).schedOpt e).1 i =
        (DL P E₀).historyOpt.spoke ((DL P E₀).schedOpt e).1 ((DL P E₀).schedOpt e).2)
    (hret : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ i,
      (((DL P E₀).schedOpt e).2).val + 1 ≤ i.val →
        F₁ P E₀ e ⊆ (DL P E₀).historyOpt.forest ((DL P E₀).schedOpt e).1 i)
    (hsub : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      F₁ P E₀ e ⊆ (DL P E₀).roundData.F)
    (S : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (es : ∀ (P : Finset V) (E₀ : Finset E), E → List E)
    (hmsf : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      IsMSFOf G (S P E₀ e) (F₁ P E₀ e))
    (hσS : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ x g,
      (DL P E₀).historyOpt.spoke ((DL P E₀).schedOpt e).1 ((DL P E₀).schedOpt e).2 x = some g →
        g ∈ S P E₀ e)
    (hlift : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      Path G (portalOpt G ((DL P E₀).historyOpt.spoke ((DL P E₀).schedOpt e).1
        ((DL P E₀).schedOpt e).2) (G.src e)) (es P E₀ e) (portalOpt G ((DL P E₀).historyOpt.spoke
        ((DL P E₀).schedOpt e).1 ((DL P E₀).schedOpt e).2) (G.dst e)))
    (hliftmem : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ g ∈ es P E₀ e,
      g ∈ S P E₀ e ∧ G.weight g ≤ G.weight e)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ) {j : ℕ}
    (hj : displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8)
    (hnP : ∀ (P : Finset V) (E₀ : Finset E),
      (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL DL) (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost (driverLeaf DL) kn P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_badFor DL hlost
    (fun P E₀ => badFor_of_batchData (DL P E₀) (hw P E₀) (spk P E₀) (hbB P E₀) (F₁ P E₀)
      (hfroz P E₀) (hret P E₀) (hsub P E₀) (S P E₀) (es P E₀) (hmsf P E₀) (hσS P E₀)
      (hlift P E₀) (hliftmem P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
