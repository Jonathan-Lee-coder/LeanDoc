import DLMST.StepDataOpt
import DLMST.ProjRuleOpt

/-!
# 第四百五十二批：驱动槽位数据——`hproj`／辐条权重从表面消去

第四百五十一批的 `StepDataOpt` 里 `hproj`（该轮动作是投影）与辐条权重界仍是字段。本批把它们
从**驱动表面**上消掉：

* `spokeOfOpt_weight_le_of_mem` —— `⊥` 辐条版的第 128 批引理：`e` 在本轮选择集 `selAt` 里，
  则辐条（`selAt` 的最小元，`Finset.min'_le` + 权序 `OrderedByWeight`）不重于 `e`；
* `DriverLite.historyOpt_spoke_eq`／`_weight_le_of_mem`／`_incident` —— 表史的辐条就是
  `spokeOfOpt`（定义相等），三条性质直接转移；
* `StepDataOpt.ofSlotData` —— 逐边构造单层数据：`hcons`（表史一致性）、`hspoke`（`spokeOfOpt_incident`）
  与 **`hproj`**（第四百四十九批的 `pref_project_of_unsuppOpt`，权重界由 `selAt` 成员提供）都由
  记录与槽位成员条件给出；表面只剩子递归数据（`hfroz`／`hret`／`hsub`／`S`／`es`／`hmsf`／`hσS`／
  `hlift`／`hliftmem`）与几何三条（两端辐条 `some`、门户互异）；
* `DriverLite.badFor_of_slotData`、`LeafDriver.theorem_4_1_driver_ownP_slot` —— `hbad` 与
  Theorem 4.1 的槽位数据表面。

**边界（诚实）**：`e ∈ selAt`（`sel`）是驱动模型里「本轮批次含有 `e` 且 `e` 可采纳」的成员条件
——论文里它由轮内按重量扫描的顺序给出，本驱动模型不记录轮内次序（第 128 批的口径，`SpokeLe` 文件头）；
`spk` 是「两端都有辐条且门户互异」的几何前提（缺辐条或门户重合时算法取 `find`，不在 Lemma 3.7
的适用范围内）；`hfroz`／`hret`／`hsub`／`hmsf`／`hσS`／`hlift`／`hliftmem` 是递归子调用的
算法数据。`hlost`（B6）、`KB`、`hnP`、`htd` 与义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **`selAt` 成员 ⟹ `⊥` 辐条不重于 `e`**：辐条是选择集的最小元，权序单调。 -/
theorem spokeOfOpt_weight_le_of_mem {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V}
    (hw : OrderedByWeight G) {g : E} (hg : spokeOfOpt (G := G) B adm k v = some g) {e : E}
    (he : e ∈ selAt G B adm k v) : G.weight g ≤ G.weight e := by
  unfold spokeOfOpt at hg
  by_cases h : (selAt G B adm k v).Nonempty
  · rw [dif_pos h] at hg
    have hge : (selAt G B adm k v).min' h = g := Option.some.inj hg
    rw [← hge]
    exact hw _ _ (Finset.min'_le _ _ he)
  · rw [dif_neg h] at hg
    exact absurd hg (by simp)

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **累积辐条不重于本块选择集里的边**：`selAt` 成员之上有其代表（即 `spokeOfOpt` 的
取值），累积最小值又取其轻。 -/
theorem cumSpoke_weight_le_of_selAt {B : Fin t → Fin t → Finset E} {adm : E → Prop} {k : ℕ}
    (hw : OrderedByWeight G) {b i : Fin t} {v : V} {e g : E}
    (he : e ∈ selAt G (B b i) adm k v)
    (hg : cumSpoke (G := G) B adm k b v = some g) : G.weight g ≤ G.weight e := by
  have hne : (selAt G (B b i) adm k v).Nonempty := ⟨e, he⟩
  obtain ⟨a, ha⟩ : ∃ a, spokeOfOpt (G := G) (B b i) adm k v = some a := by
    unfold spokeOfOpt
    rw [dif_pos hne]
    exact ⟨_, rfl⟩
  have hamem : a ∈ cumSet (G := G) B adm k b v :=
    mem_cumSet.mpr ⟨(b, i), le_rfl, ha⟩
  have hga : g ≤ a := by
    unfold cumSpoke at hg
    by_cases hcn : (cumSet (G := G) B adm k b v).Nonempty
    · rw [dif_pos hcn] at hg
      have hgg : g = (cumSet (G := G) B adm k b v).min' hcn := (Option.some.inj hg).symm
      rw [hgg]
      exact Finset.min'_le _ _ hamem
    · rw [dif_neg hcn] at hg
      exact absurd hg (by simp)
  exact le_trans (hw _ _ hga) (spokeOfOpt_weight_le_of_mem (G := G) hw ha he)

/-- 表史辐条的权重界：`e` 在本轮选择集里 ⟹ `some` 辐条不重于 `e`。 -/
theorem historyOpt_spoke_weight_le_of_mem (R : DriverLite G P E₀ t) (hw : OrderedByWeight G)
    {b i : Fin t} {v : V} {e : E}
    (he : e ∈ selAt G (R.B b i) (fun x => x ∉ R.roundData.F) R.quota v) :
    ∀ g : E, R.historyOpt.spoke b i v = some g → G.weight g ≤ G.weight e :=
  fun g hg => cumSpoke_weight_le_of_selAt (G := G) hw he (by simpa using hg)

/-- 表史的 `some` 辐条入射。 -/
theorem historyOpt_spoke_incident (R : DriverLite G P E₀ t) {b i : Fin t} {v : V} {g : E}
    (h : R.historyOpt.spoke b i v = some g) : incident G v g :=
  cumSpoke_incident (G := G) (by simpa using h)

end DriverLite

namespace StepDataOpt

/-- **逐边单层数据的槽位构造**：`hproj` 由投影规则推出（辐条权重来自 `selAt` 成员 + 权序），
`hspoke` 由 `spokeOfOpt` 入射性给出；其余为子递归数据与几何三条。 -/
noncomputable def ofSlotData {P : Finset V} {E₀ : Finset E} {t : ℕ}
    (R : DriverLite G P E₀ t) {e : E} {F₁ : Finset E} {a c : E}
    (hw : OrderedByWeight G)
    (ha : R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 (G.src e) = some a)
    (hb : R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 (G.dst e) = some c)
    (h3 : other G (G.src e) a ≠ other G (G.dst e) c)
    (hmem_s : e ∈ selAt G (R.B (R.schedOpt e).1 (R.schedOpt e).2)
      (fun x => x ∉ R.roundData.F) R.quota (G.src e))
    (hmem_t : e ∈ selAt G (R.B (R.schedOpt e).1 (R.schedOpt e).2)
      (fun x => x ∉ R.roundData.F) R.quota (G.dst e))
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
      (R.historyOpt_spoke_weight_le_of_mem hw hmem_s a ha)
      (R.historyOpt_spoke_weight_le_of_mem hw hmem_t c hb) hnot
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

/-- **`hbad` 的槽位数据表面**：每边一份子递归数据 + 几何三条 + 槽位成员条件 + 权序。 -/
theorem badFor_of_slotData (R : DriverLite G P E₀ t) (hw : OrderedByWeight G)
    (spk : ∀ e ∈ E₀, ∃ a c : E,
      R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 (G.src e) = some a ∧
      R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2 (G.dst e) = some c ∧
      other G (G.src e) a ≠ other G (G.dst e) c)
    (sel : ∀ e ∈ E₀,
      e ∈ selAt G (R.B (R.schedOpt e).1 (R.schedOpt e).2)
        (fun x => x ∉ R.roundData.F) R.quota (G.src e) ∧
      e ∈ selAt G (R.B (R.schedOpt e).1 (R.schedOpt e).2)
        (fun x => x ∉ R.roundData.F) R.quota (G.dst e))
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
  exact (StepDataOpt.ofSlotData (G := G) R hw ha hb h3 (sel e he).1 (sel e he).2
    (hfroz e he) (hret e he) (hsub e he) (S e) (es e) (hmsf e he) (hσS e he)
    (hlift e he) (hliftmem e he) hnot).badFor hnot

end DriverLite

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（槽位数据表面）**：`hbad` 由逐边槽位数据给出；辐条投影与权重界已从表面消去。 -/
theorem theorem_4_1_driver_ownP_slot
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
    (sel : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      e ∈ selAt G ((DL P E₀).B ((DL P E₀).schedOpt e).1 ((DL P E₀).schedOpt e).2)
        (fun x => x ∉ (DL P E₀).roundData.F) (DL P E₀).quota (G.src e) ∧
      e ∈ selAt G ((DL P E₀).B ((DL P E₀).schedOpt e).1 ((DL P E₀).schedOpt e).2)
        (fun x => x ∉ (DL P E₀).roundData.F) (DL P E₀).quota (G.dst e))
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
    (fun P E₀ => badFor_of_slotData (DL P E₀) (hw P E₀) (spk P E₀) (sel P E₀) (F₁ P E₀)
      (hfroz P E₀) (hret P E₀) (hsub P E₀) (S P E₀) (es P E₀) (hmsf P E₀) (hσS P E₀)
      (hlift P E₀) (hliftmem P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
