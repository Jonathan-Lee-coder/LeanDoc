import DLMST.OptGeom
import DLMST.InstanceCount
import DLMST.DriverGeneral

/-!
# 第四百四十三批：`⊥` 忠实的计数层——`spokeOfOpt`、自动 `hFsp`、无 `hne` 的 §3.5 计数

第三百四十四批把 `hFsp` 从总供给解耦，但主线的辐条仍是 `spokeOf`：选择为空时退回
`Classical.arbitrary E`，于是「辐条不进森林」必须作为假设（`hne` 或 `hadm`）**外加**——
这正是论文没有的东西（论文允许 `σ = ⊥`，且 §3.5 的估计在 `⊥` 情形照旧成立）。第四百四十二批
把 §3.5 几何 `Option` 化（`sSetOpt`、`geoPrefOpt`、`truth_mem_roundCandOpt`）。本批补上**计数层**：

* `HistoryOpt.badFor`／`lostOn`／`errOf`——只看 `pref` 的两个计数原语，与第十三批 `History` 版逐字同形；
* **Lemma 3.11 的搬运**：`lemma311_onOpt`，经默认边族 `H.encode d` 把 `Option` 史注入全 `E` 值史，
  再用 `log|image| ≤ log|Hs|`（安全方向）；`[Nonempty E]` 只是「环境边型有元」——与 `⊥` 正交，
  不回到 `hne`，且下游不计费链不需要它；
* **`spokeOfOpt`**：选择非空取 `some (min')`，空则 `none`——**没有** `Classical.arbitrary` 退路，
  也因此不需要 `[Nonempty E]`；`spokeOfOpt_notMem`（`some` 辐条 ∉ `F`）由 `selAt` 成员的
  可采纳性直接得到，**无需** `hadm`／`hne`；
* `spokeTableOpt`、`historyOptOfData`／`historyOptOfRoundData`／`historyOptOfTable` 与其一致性、
  森林性、以及**自动**的 `historyOptOfTable_hFsp`——`none` 不是辐条，`some` 必在 `selAt` 内，
  森林 ⊂ `D.F`，三句话即完成，这正是论文「`⊥ ∉ F`」的字面转写；
* 几何族 `geomFamilyOnOpt` 与 `truth_of_historyOpt_slotOn`／`est_of_choiceOnOpt`；
* §3.3 的 `U` 计数链，全部**直接**在 `HistoryOpt` 上：`card_U_le_lost_add_misOnOpt`（不借 `encode`，
  因为 `card_U_le_pred` 本来就与史无关）、`_all_misOnOpt`、`_queriesOnOpt`（采样引擎 `mis_count_of_sampleOn`
  与史无关）、以及 **`card_U_le_number_bound_of_tableOpt`**——假设里**没有** `[Nonempty E]`、
  **没有** `hne`、**没有** `hadm`、**没有** `hk`；
* 驱动侧 `DriverLite.historyOpt`／`schedOpt`（`sched` 曾因所在节带 `[Nonempty E]` 而被迫带上实例参数，
  `schedOpt` 只是去掉这个节）、`eNOpt`、`EvidenceOpt` 与 **`EvidenceOpt.card_U_le_number_bound`**；
* 非空性：`GG` 实例上 `spokeOfOpt` 取到 `some 5`（最小表示元）与 `none`（空批次）两个分支，
  以及 `historyOptOfTable_hFsp` 的无假设形态。

**边界（诚实）**：本批是 §3.5 层；§3.6 主线（`herrU_strategy*`、显示式、线性工时）的重跑见
第四百四十四批 `OptDriver`（`display_of_driver_opt`／`work_linear_of_driver_opt`），
策略层本身不变（`driverStrategyL` 只依赖 `roundData`，不读史）。`hconn`／`hlift`／`hspokeW` 几何产出、
`hproj` 一般分支、`hBfroz`／`hret`／`hsub`、B6、排序代价、均摊与义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 1. `HistoryOpt` 的 §3.3／§3.5 原语 -/

namespace HistoryOpt

variable {t : ℕ}

/-- **Definition 3.4 在 `Option` 史内**：`(b, i)` 对 `e` 是坏轮，只看 `e` 自己的动作行。 -/
def badFor (H : HistoryOpt V E t) (e : E) (p : Fin t × Fin t) : Prop := bad (H.pref e) p

theorem badFor_def (H : HistoryOpt V E t) (e : E) (p : Fin t × Fin t) :
    H.badFor e p ↔ bad (H.pref e) p := Iff.rfl

/-- **`X_H^{E₀}(ρ)`**：实例边上坏轮计数。 -/
noncomputable def lostOn (H : HistoryOpt V E t) (E₀ : Finset E) (ρ : Sched E t) : ℕ :=
  (E₀.filter fun e => H.badFor e (ρ e)).card

/-- 逐边错误：坏轮或估计错。 -/
def errOf (H : HistoryOpt V E t) (est : E → Pref) (e : E) (p : Fin t × Fin t) : Prop :=
  H.badFor e p ∨ est e ≠ H.pref e p.1 p.2

theorem errOf_def (H : HistoryOpt V E t) (est : E → Pref) (e : E) (p : Fin t × Fin t) :
    H.errOf est e p ↔ H.badFor e p ∨ est e ≠ H.pref e p.1 p.2 := Iff.rfl

/-! ## 2. Lemma 3.11 的搬运 -/

section Transfer

variable [Nonempty E]

/-- 编码史与 `Option` 史的 `lostOn` 相同：`encode` 只改动 `spoke`。 -/
theorem lostOn_encode (H : HistoryOpt V E t) (d : V → E) (E₀ : Finset E) (ρ : Sched E t) :
    (H.encode d).lostOn E₀ ρ = H.lostOn E₀ ρ := rfl

/-- **Lemma 3.11（`Option` 史版）**：`lostOn·log 2 ≤ log|Hs| + 2|E₀|/t`。
经默认边族把 `Hs` 注入全 `E` 值史，`log|image| ≤ log|Hs|` 是所需方向。 -/
theorem lemma311_onOpt {t : ℕ} (ht : 2 ≤ t) (Hs : Finset (HistoryOpt V E t)) (E₀ : Finset E) :
    ∃ ρ : Sched E t, ∀ H ∈ Hs, (H.lostOn E₀ ρ : ℝ) * Real.log 2 ≤
      Real.log (Hs.card : ℝ) + 2 * (E₀.card : ℝ) / (t : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos Hs.card with h0 | hpos
  · refine ⟨fun _ => (⟨0, by omega⟩, ⟨0, by omega⟩), fun H hH => ?_⟩
    rw [Finset.card_eq_zero.mp h0] at hH
    exact absurd hH (by simp)
  · let d : V → E := fun _ => Classical.arbitrary E
    let Hs' : Finset (History V E t) := Hs.image (fun H => H.encode d)
    obtain ⟨ρ, hρ⟩ := History.lemma311_on (V := V) (E := E) ht Hs' E₀
    refine ⟨ρ, fun H hH => ?_⟩
    have hmem : H.encode d ∈ Hs' := Finset.mem_image.mpr ⟨H, hH, rfl⟩
    have h1 := hρ (H.encode d) hmem
    rw [lostOn_encode] at h1
    have h3 : (Hs'.card : ℝ) ≤ (Hs.card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have hs'ne : Hs'.Nonempty := (Finset.card_pos.mp hpos).image (fun H => H.encode d)
    have h4 : Real.log (Hs'.card : ℝ) ≤ Real.log (Hs.card : ℝ) :=
      Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr hs'ne) h3
    linarith

end Transfer

end HistoryOpt

/-! ## 3. `⊥` 忠实的辐条：`spokeOfOpt` 与表 -/

/-- 初始辐条，`Option` 版：选择非空取最小值，空即 `none`（论文的 `⊥`）。无 `Classical.arbitrary` 退路，
也不需要 `[Nonempty E]`。 -/
noncomputable def spokeOfOpt (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V) : Option E :=
  if h : (selAt G B adm k v).Nonempty then some ((selAt G B adm k v).min' h) else none

theorem spokeOfOpt_none_iff {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V} :
    spokeOfOpt (G := G) B adm k v = none ↔ ¬ (selAt G B adm k v).Nonempty := by
  unfold spokeOfOpt
  by_cases h : (selAt G B adm k v).Nonempty
  · rw [dif_pos h]
    simp [h]
  · rw [dif_neg h]
    simp [h]

theorem spokeOfOpt_mem {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V} {x : E}
    (hx : spokeOfOpt (G := G) B adm k v = some x) : x ∈ selAt G B adm k v := by
  unfold spokeOfOpt at hx
  by_cases h : (selAt G B adm k v).Nonempty
  · rw [dif_pos h] at hx
    have hx' : (selAt G B adm k v).min' h = x := Option.some.inj hx
    rw [← hx']
    exact Finset.min'_mem _ _
  · rw [dif_neg h] at hx
    exact absurd hx (by simp)

/-- **`some` 辐条不在被排除的集合里**：它是 `selAt` 的成员，而成员按 `adm` 过滤。 -/
theorem spokeOfOpt_notMem {B : Finset E} {F : Finset E} {k : ℕ} {v : V} {g : E}
    (h : spokeOfOpt (G := G) B (fun x => x ∉ F) k v = some g) : g ∉ F :=
  ((batchSpec_selAt G B (fun x => x ∉ F) k).rep v g (spokeOfOpt_mem h)).2.1

/-- `some` 辐条在 `v` 处入射（合法性；论文 §3.2 的辐条性质）。 -/
theorem spokeOfOpt_incident {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V} {g : E}
    (h : spokeOfOpt (G := G) B adm k v = some g) : incident G v g :=
  (mem_Bv.mp ((batchSpec_selAt G B adm k).sel_sub v (spokeOfOpt_mem h))).2

/-- 辐条表 `Option` 版：`(σ_i)_{i ∈ [t²]}`，一处一条，缺则为 `none`。 -/
noncomputable def spokeTableOpt {t : ℕ} (B : Fin t → Fin t → Finset E) (adm : E → Prop)
    (k : ℕ) : Fin t → Fin t → V → Option E :=
  fun i j v => spokeOfOpt (G := G) (B i j) adm k v

theorem spokeTableOpt_eq_some {t : ℕ} (B : Fin t → Fin t → Finset E) (adm : E → Prop) (k : ℕ)
    (i j : Fin t) (v : V) {g : E}
    (h : spokeTableOpt (G := G) B adm k i j v = some g) : g ∈ selAt G (B i j) adm k v :=
  spokeOfOpt_mem h

theorem spokeTableOpt_notMem {t : ℕ} (B : Fin t → Fin t → Finset E) (F : Finset E) (k : ℕ)
    (i j : Fin t) (v : V) {g : E}
    (h : spokeTableOpt (G := G) B (fun x => x ∉ F) k i j v = some g) : g ∉ F :=
  spokeOfOpt_notMem h

theorem spokeTableOpt_incident {t : ℕ} (B : Fin t → Fin t → Finset E) (adm : E → Prop) (k : ℕ)
    (i j : Fin t) (v : V) {g : E}
    (h : spokeTableOpt (G := G) B adm k i j v = some g) : incident G v g :=
  spokeOfOpt_incident h

/-! ## 3b. §3.2 的辐条更新动态：块累积辐条

论文 §3.2 末段：块处理给出候选辐条，顶点「取候选与当前辐条中较轻者」——即
`σ ← min(σ, candidate)`。故块 `b` 各轮所见辐条 = 至多 `b` 各块候选的累积最小值；
这就是「辐条只换更轻的」（跨块权重不增）与「有则恒有」（存在性单调）的来源。 -/

/-- 截至块 `b`（含）各块批次候选辐条的收集集。 -/
noncomputable def cumSet {t : ℕ} (B : Fin t → Fin t → Finset E) (adm : E → Prop) (k : ℕ)
    (b : Fin t) (v : V) : Finset E :=
  (Finset.univ.filter (fun p : Fin t × Fin t => p.1 ≤ b)).biUnion
    (fun p => (spokeOfOpt (G := G) (B p.1 p.2) adm k v).toFinset)

/-- **累积辐条**（§3.2 的「当前辐条」）：至多 `b` 各块候选中较轻者；从未有过候选即 `⊥`。 -/
noncomputable def cumSpoke {t : ℕ} (B : Fin t → Fin t → Finset E) (adm : E → Prop) (k : ℕ)
    (b : Fin t) (v : V) : Option E :=
  if h : (cumSet (G := G) B adm k b v).Nonempty then
    some ((cumSet (G := G) B adm k b v).min' h)
  else none

theorem mem_cumSet {t : ℕ} {B : Fin t → Fin t → Finset E} {adm : E → Prop} {k : ℕ}
    {b : Fin t} {v : V} {g : E} :
    g ∈ cumSet (G := G) B adm k b v ↔
      ∃ p : Fin t × Fin t, p.1 ≤ b ∧
        spokeOfOpt (G := G) (B p.1 p.2) adm k v = some g := by
  unfold cumSet
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hg⟩
    rw [Finset.mem_filter] at hp
    rw [Option.mem_toFinset] at hg
    exact ⟨p, hp.2, hg⟩
  · rintro ⟨p, hpq, hg⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpq⟩,
      Option.mem_toFinset.mpr hg⟩

/-- 收集集沿块序单调。 -/
theorem cumSet_mono {t : ℕ} {B : Fin t → Fin t → Finset E} {adm : E → Prop} {k : ℕ}
    {b c : Fin t} (h : b ≤ c) (v : V) :
    cumSet (G := G) B adm k b v ⊆ cumSet (G := G) B adm k c v := by
  intro g hg
  rw [mem_cumSet] at hg ⊢
  obtain ⟨p, hpq, hp⟩ := hg
  exact ⟨p, le_trans hpq h, hp⟩

theorem cumSpoke_none_iff {t : ℕ} {B : Fin t → Fin t → Finset E} {adm : E → Prop} {k : ℕ}
    {b : Fin t} {v : V} :
    cumSpoke (G := G) B adm k b v = none ↔
      ¬ (cumSet (G := G) B adm k b v).Nonempty := by
  unfold cumSpoke
  by_cases h : (cumSet (G := G) B adm k b v).Nonempty
  · rw [dif_pos h]
    simp [h]
  · rw [dif_neg h]
    simp [h]

theorem cumSpoke_mem {t : ℕ} {B : Fin t → Fin t → Finset E} {adm : E → Prop} {k : ℕ}
    {b : Fin t} {v : V} {g : E}
    (h : cumSpoke (G := G) B adm k b v = some g) :
    g ∈ cumSet (G := G) B adm k b v := by
  unfold cumSpoke at h
  by_cases hne : (cumSet (G := G) B adm k b v).Nonempty
  · rw [dif_pos hne] at h
    have hg : g = (cumSet (G := G) B adm k b v).min' hne := (Option.some.inj h).symm
    rw [hg]
    exact Finset.min'_mem _ _
  · rw [dif_neg hne] at h
    exact absurd h (by simp)

/-- 候选集非空 ⟹ 辐条存在。 -/
theorem cumSpoke_some_of_nonempty {t : ℕ} {B : Fin t → Fin t → Finset E} {adm : E → Prop}
    {k : ℕ} {b : Fin t} {v : V} (h : (cumSet (G := G) B adm k b v).Nonempty) :
    ∃ g, cumSpoke (G := G) B adm k b v = some g := by
  unfold cumSpoke
  rw [dif_pos h]
  exact ⟨_, rfl⟩

/-- **辐条存在性沿块序单调**（`hsome` 的机制）：较早块有辐条 ⟹ 较晚块有辐条。 -/
theorem cumSpoke_exists_of_le {t : ℕ} {B : Fin t → Fin t → Finset E} {adm : E → Prop}
    {k : ℕ} {b c : Fin t} (h : b ≤ c) {v : V} {g : E}
    (hg : cumSpoke (G := G) B adm k b v = some g) :
    ∃ hh, cumSpoke (G := G) B adm k c v = some hh :=
  cumSpoke_some_of_nonempty ⟨g, cumSet_mono h v (cumSpoke_mem hg)⟩

/-- **辐条权重沿块序不增**（`hspokeW` 的机制）：更晚块的辐条不重于更早块的。 -/
theorem cumSpoke_weight_le {t : ℕ} {B : Fin t → Fin t → Finset E} {adm : E → Prop} {k : ℕ}
    (hw : OrderedByWeight G) {b c : Fin t} (h : b ≤ c) {v : V} {g h' : E}
    (hg : cumSpoke (G := G) B adm k b v = some g)
    (hc : cumSpoke (G := G) B adm k c v = some h') :
    G.weight h' ≤ G.weight g := by
  unfold cumSpoke at hc
  by_cases hne : (cumSet (G := G) B adm k c v).Nonempty
  · rw [dif_pos hne] at hc
    have hh : h' = (cumSet (G := G) B adm k c v).min' hne := (Option.some.inj hc).symm
    rw [hh]
    exact hw _ _ (Finset.min'_le _ g (cumSet_mono h v (cumSpoke_mem hg)))
  · rw [dif_neg hne] at hc
    exact absurd hc (by simp)

theorem cumSpoke_incident {t : ℕ} {B : Fin t → Fin t → Finset E} {adm : E → Prop} {k : ℕ}
    {b : Fin t} {v : V} {g : E}
    (h : cumSpoke (G := G) B adm k b v = some g) : incident G v g := by
  obtain ⟨p, -, hp⟩ := mem_cumSet.mp (cumSpoke_mem h)
  exact spokeOfOpt_incident hp

theorem cumSpoke_notMem {t : ℕ} {B : Fin t → Fin t → Finset E} {F : Finset E} {k : ℕ}
    {b : Fin t} {v : V} {g : E}
    (h : cumSpoke (G := G) B (fun x => x ∉ F) k b v = some g) : g ∉ F := by
  obtain ⟨p, -, hp⟩ := mem_cumSet.mp (cumSpoke_mem h)
  exact spokeOfOpt_notMem hp

/-! ## 4. 缺辐条的历史 -/

/-- 按辐条向量与森林族造 `Option` 史，动作是 `actOfOpt`。 -/
noncomputable def historyOptOfData {t : ℕ} (σ : Fin t → Fin t → V → Option E)
    (hfr : Fin t → Fin t → Finset E) : HistoryOpt V E t where
  spoke := σ
  forest := hfr
  pref := fun e b i => actOfOpt G (σ b i) (hfr b i) e

@[simp] theorem historyOptOfData_spoke {t : ℕ} (σ : Fin t → Fin t → V → Option E)
    (hfr : Fin t → Fin t → Finset E) :
    (historyOptOfData (G := G) σ hfr).spoke = σ := rfl

@[simp] theorem historyOptOfData_forest {t : ℕ} (σ : Fin t → Fin t → V → Option E)
    (hfr : Fin t → Fin t → Finset E) (b i : Fin t) :
    (historyOptOfData (G := G) σ hfr).forest b i = hfr b i := rfl

@[simp] theorem historyOptOfData_pref {t : ℕ} (σ : Fin t → Fin t → V → Option E)
    (hfr : Fin t → Fin t → Finset E) (e : E) (b i : Fin t) :
    (historyOptOfData (G := G) σ hfr).pref e b i = actOfOpt G (σ b i) (hfr b i) e := rfl

theorem historyOptOfData_consistent {t : ℕ} (σ : Fin t → Fin t → V → Option E)
    (hfr : Fin t → Fin t → Finset E) :
    (historyOptOfData (G := G) σ hfr).Consistent (G := G) := fun _ _ _ => rfl

/-- 调用的历史，`Option` 版：森林是轮的各个前缀，辐条由调用者给。 -/
noncomputable def historyOptOfRoundData {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : Finset V} {E₀ : Finset E} (D : CallOut.RoundData G P E₀ ι t)
    (σ : Fin t → Fin t → V → Option E) : HistoryOpt V E t :=
  historyOptOfData (G := G) σ (fun b i => forestUpTo D (b, i))

@[simp] theorem historyOptOfRoundData_spoke {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : Finset V} {E₀ : Finset E} (D : CallOut.RoundData G P E₀ ι t)
    (σ : Fin t → Fin t → V → Option E) :
    (historyOptOfRoundData (G := G) D σ).spoke = σ := rfl

@[simp] theorem historyOptOfRoundData_forest {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : Finset V} {E₀ : Finset E} (D : CallOut.RoundData G P E₀ ι t)
    (σ : Fin t → Fin t → V → Option E) (b i : Fin t) :
    (historyOptOfRoundData (G := G) D σ).forest b i = forestUpTo D (b, i) := rfl

@[simp] theorem historyOptOfRoundData_pref {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : Finset V} {E₀ : Finset E} (D : CallOut.RoundData G P E₀ ι t)
    (σ : Fin t → Fin t → V → Option E) (e : E) (b i : Fin t) :
    (historyOptOfRoundData (G := G) D σ).pref e b i =
      actOfOpt G (σ b i) (forestUpTo D (b, i)) e := rfl

theorem historyOptOfRoundData_consistent {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : Finset V} {E₀ : Finset E} (D : CallOut.RoundData G P E₀ ι t)
    (σ : Fin t → Fin t → V → Option E) :
    (historyOptOfRoundData (G := G) D σ).Consistent (G := G) := fun _ _ _ => rfl

theorem isForest_historyOptOfRoundData {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : Finset V} {E₀ : Finset E} (D : CallOut.RoundData G P E₀ ι t)
    (σ : Fin t → Fin t → V → Option E) :
    ∀ b i, IsForest G ((historyOptOfRoundData (G := G) D σ).forest b i) :=
  fun b i => isForest_forestUpTo D (b, i)

/-- 表驱动的 `Option` 史：辐条读自批次选择（`spokeTableOpt`），可采纳性是「不在 `D.F`」。 -/
noncomputable def historyOptOfTable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : Finset V} {E₀ : Finset E} (D : CallOut.RoundData G P E₀ ι t)
    (B : Fin t → Fin t → Finset E) (k : ℕ) : HistoryOpt V E t :=
  historyOptOfRoundData (G := G) D (spokeTableOpt (G := G) B (fun x => x ∉ D.F) k)

@[simp] theorem historyOptOfTable_spoke {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : Finset V} {E₀ : Finset E} (D : CallOut.RoundData G P E₀ ι t)
    (B : Fin t → Fin t → Finset E) (k : ℕ) :
    (historyOptOfTable D B k).spoke = spokeTableOpt (G := G) B (fun x => x ∉ D.F) k := rfl

@[simp] theorem historyOptOfTable_forest {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : Finset V} {E₀ : Finset E} (D : CallOut.RoundData G P E₀ ι t)
    (B : Fin t → Fin t → Finset E) (k : ℕ) (b i : Fin t) :
    (historyOptOfTable D B k).forest b i = forestUpTo D (b, i) := rfl

@[simp] theorem historyOptOfTable_pref {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : Finset V} {E₀ : Finset E} (D : CallOut.RoundData G P E₀ ι t)
    (B : Fin t → Fin t → Finset E) (k : ℕ) (e : E) (b i : Fin t) :
    (historyOptOfTable D B k).pref e b i =
      actOfOpt G (spokeTableOpt (G := G) B (fun x => x ∉ D.F) k b i) (forestUpTo D (b, i)) e := rfl

theorem historyOptOfTable_consistent {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : Finset V} {E₀ : Finset E} (D : CallOut.RoundData G P E₀ ι t)
    (B : Fin t → Fin t → Finset E) (k : ℕ) :
    (historyOptOfTable D B k).Consistent (G := G) :=
  historyOptOfRoundData_consistent D _

theorem isForest_historyOptOfTable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : Finset V} {E₀ : Finset E} (D : CallOut.RoundData G P E₀ ι t)
    (B : Fin t → Fin t → Finset E) (k : ℕ) :
    ∀ b i, IsForest G ((historyOptOfTable D B k).forest b i) :=
  isForest_historyOptOfRoundData D _

/-! ## 5. `hFsp` 自动成立 -/

/-- **「`⊥ ∉ F`」的逐字转写**：森林 ⊂ `F`，而每个 `some` 辐条 ∉ `F`，则没有辐条在森林里。
`none` 本就不是辐条（`IsSpokeOpt` 是存在 `some`）。 -/
theorem hFsp_of_spokesNotMemOpt {t : ℕ} (H : HistoryOpt V E t) (F : Finset E)
    (hforest : ∀ b i, H.forest b i ⊆ F)
    (hspoke : ∀ (b i : Fin t) (v : V) (g : E), H.spoke b i v = some g → g ∉ F) :
    H.hFsp := by
  intro b i g hg ⟨u, hu⟩
  exact hspoke b i u g hu (hforest b i hg)

/-- **表史的 `hFsp`——无条件**。旧的 `hFsp_historyOfTable` 需要 `hadm`（供给）或 `hne`（逐点选择非空），
因为 `spokeOf` 在空选择处返回一个任意边；`spokeOfOpt` 返回 `none`，于是 `hadm`／`hne` 都不再出现。 -/
theorem historyOptOfTable_hFsp {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {P : Finset V} {E₀ : Finset E} (D : CallOut.RoundData G P E₀ ι t)
    (B : Fin t → Fin t → Finset E) (k : ℕ) : (historyOptOfTable D B k).hFsp :=
  hFsp_of_spokesNotMemOpt (historyOptOfTable D B k) D.F
    (fun b i => forestUpTo_sub D (b, i))
    (fun b i v g hg => spokeOfOpt_notMem (B := B b i) (F := D.F) (k := k) hg)

/-! ## 6. 实例纤维上的几何族 -/

/-- **论文的族 `A`（`Option` 版）**：与 `geomFamilyOn` 同解码，地面集是全 `E`（`hlost` 是假设，
`|A|` 的界不被消费）。 -/
noncomputable def geomFamilyOnOpt {t : ℕ} (H : HistoryOpt V E t) (slot : E → Fin t × Fin t)
    (E₀ : Finset E) (eN : ∀ (b i : Fin t), E ≃ Fin (Fintype.card E))
    (r : Fin t × Fin t) : Finset ({e : E // e ∈ E₀ ∧ slot e = r} → Pref) :=
  roundCandOpt (G := G) (σ := H.spoke r.1 r.2) (F := H.forest r.1 r.2)
    (ιE := fun x : {e : E // e ∈ E₀ ∧ slot e = r} => x.1) (eN r.1 r.2)

/-- **`htruth`（`Option` 版）**：真偏好限制到实例纤维仍在族中。 -/
theorem truth_of_historyOptOn {t : ℕ} (H : HistoryOpt V E t) (E₀ : Finset E)
    (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : H.hFsp) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), E ≃ Fin (Fintype.card E)) :
    ∀ r : Fin t × Fin t,
      (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => H.pref x.1 r.1 r.2) ∈
        geomFamilyOnOpt (G := G) H slot E₀ eN r := by
  intro r
  have hmem := truth_mem_roundCandOpt (G := G) (σ := H.spoke r.1 r.2) (F := H.forest r.1 r.2)
    (hF r.1 r.2) (hFsp r.1 r.2)
    (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => x.1) (eN r.1 r.2)
  have hv : (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => H.pref x.1 r.1 r.2)
      = (fun x : {e : E // e ∈ E₀ ∧ slot e = r}
          => actOfOpt G (H.spoke r.1 r.2) (H.forest r.1 r.2) x.1) :=
    funext fun x => hcons x.1 r.1 r.2
  rw [hv]
  exact hmem

/-- 驱动用的形状：`H.pref · (slot ·)`。 -/
theorem truth_of_historyOpt_slotOn {t : ℕ} (H : HistoryOpt V E t) (E₀ : Finset E)
    (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : H.hFsp) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), E ≃ Fin (Fintype.card E)) :
    ∀ r : Fin t × Fin t,
      (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => H.pref x.1 (slot x.1).1 (slot x.1).2) ∈
        geomFamilyOnOpt (G := G) H slot E₀ eN r := by
  intro r
  have hmem := truth_of_historyOptOn (G := G) H E₀ hcons hF hFsp slot eN r
  have hv : (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => H.pref x.1 (slot x.1).1 (slot x.1).2)
      = (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => H.pref x.1 r.1 r.2) := by
    funext x
    obtain ⟨e', hE, he⟩ := x
    cases he
    rfl
  rw [hv]
  exact hmem

/-- **`hest`（`Option` 版）**：估计限制回该轮纤维就是被选中的候选。 -/
theorem est_of_choiceOnOpt {t : ℕ} (H : HistoryOpt V E t) (slot : E → Fin t × Fin t)
    (E₀ : Finset E) (eN : ∀ (b i : Fin t), E ≃ Fin (Fintype.card E))
    (c : ∀ r : Fin t × Fin t, {e : E // e ∈ E₀ ∧ slot e = r} → Pref)
    (hc : ∀ r, c r ∈ geomFamilyOnOpt (G := G) H slot E₀ eN r) :
    ∀ r : Fin t × Fin t,
      (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => estOfOn E₀ slot c x.1) ∈
        geomFamilyOnOpt (G := G) H slot E₀ eN r := by
  intro r
  have hv : (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => estOfOn E₀ slot c x.1) = c r := by
    funext x
    obtain ⟨e', hE, he⟩ := x
    rw [estOfOn_of_mem E₀ slot c hE]
    cases he
    rfl
  rw [hv]
  exact hc r

/-! ## 7. §3.3 的实例计数，直接在 `HistoryOpt` 上 -/

namespace CallOut

namespace RoundData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ} {P : Finset V} {E₀ : Finset E}

/-- **两半的直接形式**：`card_U_le_pred` 与史无关，所以不需要 `encode` 也不需要 `[Nonempty E]`。 -/
theorem card_U_le_lost_add_misOnOpt (D : RoundData G P E₀ ι t) {s : ℕ}
    (H : HistoryOpt V E s) (est : E → Pref) (slot : E → Fin s × Fin s)
    (h : ∀ e ∈ E₀, ¬ supported G D.F e → H.errOf est e (slot e)) :
    D.U.card ≤ H.lostOn E₀ slot +
      (E₀.filter fun e => est e ≠ H.pref e (slot e).1 (slot e).2).card := by
  refine le_trans (D.card_U_le_pred
    (fun e => H.badFor e (slot e) ∨ est e ≠ H.pref e (slot e).1 (slot e).2) ?_)
    (card_filter_or_le E₀ (fun e => H.badFor e (slot e))
      (fun e => est e ≠ H.pref e (slot e).1 (slot e).2))
  intro e he hns
  exact h e he hns

/-- **§3.3 的实例界，`m = |E₀|`**（`Option` 史版）。 -/
theorem card_U_le_number_bound_of_all_misOnOpt (D : RoundData G P E₀ ι t) {s : ℕ}
    (H : HistoryOpt V E s) (est : E → Pref) (slot : E → Fin s × Fin s) {m n : ℝ} (ht : 0 < t)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hmE : (E₀.card : ℝ) ≤ m)
    (h : ∀ e ∈ E₀, ¬ supported G D.F e → H.errOf est e (slot e))
    (hlost : (H.lostOn E₀ slot : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt (m * n) + 2 * m / (t : ℝ))
    (hmis : ((E₀.filter fun e => est e ≠ H.pref e (slot e).1 (slot e).2).card : ℝ) ≤
      (E₀.card : ℝ) / (t : ℝ)) :
    (D.U.card : ℝ) ≤ 10 * (t : ℝ) ^ 2 * Real.sqrt (m * n) + 4 * m / (t : ℝ) := by
  have ht' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hmis' : ((E₀.filter fun e => est e ≠ H.pref e (slot e).1 (slot e).2).card : ℝ) ≤
      m / (t : ℝ) :=
    le_trans hmis (div_le_div_of_nonneg_right hmE ht'.le)
  have hU : (D.U.card : ℝ) ≤ (H.lostOn E₀ slot : ℝ) +
      ((E₀.filter fun e => est e ≠ H.pref e (slot e).1 (slot e).2).card : ℝ) := by
    have hsplit := D.card_U_le_lost_add_misOnOpt H est slot h
    calc (D.U.card : ℝ) ≤ ((H.lostOn E₀ slot +
          (E₀.filter fun e => est e ≠ H.pref e (slot e).1 (slot e).2).card : ℕ) : ℝ) := by
          exact_mod_cast hsplit
      _ = (H.lostOn E₀ slot : ℝ) +
          ((E₀.filter fun e => est e ≠ H.pref e (slot e).1 (slot e).2).card : ℝ) := by
          push_cast; ring
  exact error_count_le_of_U_add (U := (D.U.card : ℝ)) (lost := (H.lostOn E₀ slot : ℝ))
    (err2 := ((E₀.filter fun e => est e ≠ H.pref e (slot e).1 (slot e).2).card : ℝ))
    (t := (t : ℝ)) ht' hm hn hU hlost hmis'

/-- **§3.3 的实例错误前提，采样已算**（`Option` 史版）：`mis_count_of_sampleOn` 与史无关。 -/
theorem card_U_le_number_bound_of_queriesOnOpt (D : RoundData G P E₀ ι t) {s : ℕ}
    (H : HistoryOpt V E s) (est : E → Pref) (slot : E → Fin s × Fin s) {m n : ℝ} (ht : 2 ≤ t)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hmE : (E₀.card : ℝ) ≤ m)
    (A : ∀ r : Fin s × Fin s, Finset ({e : E // e ∈ E₀ ∧ slot e = r} → Pref))
    (htruth : ∀ r : Fin s × Fin s,
      (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => H.pref x.1 (slot x.1).1 (slot x.1).2) ∈ A r)
    (hest : ∀ r : Fin s × Fin s, (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => est x.1) ∈ A r)
    (hagree : ∀ (r : Fin s × Fin s) (x : {e : E // e ∈ E₀ ∧ slot e = r}),
      x ∈ sampleSetsOn E₀ ht slot A r → est x.1 = H.pref x.1 (slot x.1).1 (slot x.1).2)
    (h : ∀ e ∈ E₀, ¬ supported G D.F e → H.errOf est e (slot e))
    (hlost : (H.lostOn E₀ slot : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt (m * n) + 2 * m / (t : ℝ)) :
    (D.U.card : ℝ) ≤ 10 * (t : ℝ) ^ 2 * Real.sqrt (m * n) + 4 * m / (t : ℝ) := by
  have hmis : ((E₀.filter fun e => est e ≠ H.pref e (slot e).1 (slot e).2).card : ℝ) ≤
      (E₀.card : ℝ) / (t : ℝ) :=
    mis_count_of_sampleOn E₀ ht slot A (fun e => H.pref e (slot e).1 (slot e).2) est
      htruth hest hagree
  exact D.card_U_le_number_bound_of_all_misOnOpt H est slot (by omega) hm hn hmE h hlost hmis

end RoundData

end CallOut

/-! ## 8. 表史的 §3.5 界——无 `[Nonempty E]`、无 `hne`、无 `hadm` -/

section HistoryOptOfTable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ} {P : Finset V} {E₀ : Finset E}

/-- **§3.5 的界（`Option` 史，通用层）**：一致性、森林性、`hFsp` 与几何前提作输入，
其余正是论文的：Lemma 3.7 的逐边前提、Lemma 3.11 的 `lostOn` 界、批次数据与数值。 -/
theorem card_U_le_number_bound_of_historyOpt (D : CallOut.RoundData G P E₀ ι t)
    (H : HistoryOpt V E t)
    (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), E ≃ Fin (Fintype.card E))
    (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : H.hFsp)
    (c : ∀ r : Fin t × Fin t, {e : E // e ∈ E₀ ∧ slot e = r} → Pref)
    (hc : ∀ r, c r ∈ geomFamilyOnOpt (G := G) H slot E₀ eN r)
    (ht : 2 ≤ t)
    (h : ∀ e ∈ E₀, ¬ supported G D.F e →
      H.errOf (estOfOn E₀ slot c) e (slot e))
    (hlost : (H.lostOn E₀ slot : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ))
    (hagree : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ slot e = r}),
      x ∈ sampleSetsOn E₀ ht slot
        (geomFamilyOnOpt (G := G) H slot E₀ eN) r →
      c (slot x.1) ⟨x.1, x.2.1, rfl⟩ =
        H.pref x.1 r.1 r.2) :
    ((D.toCall.U).card : ℝ) ≤ 10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
      4 * (E₀.card : ℝ) / (t : ℝ) := by
  set A := geomFamilyOnOpt (G := G) H slot E₀ eN with hA
  have htr : ∀ r : Fin t × Fin t,
      (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => H.pref x.1 (slot x.1).1 (slot x.1).2) ∈ A r :=
    truth_of_historyOpt_slotOn (G := G) H E₀ hcons hF hFsp slot eN
  have hest : ∀ r : Fin t × Fin t,
      (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => estOfOn E₀ slot c x.1) ∈ A r :=
    est_of_choiceOnOpt (G := G) H slot E₀ eN c hc
  have hagree' : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ slot e = r}),
      x ∈ sampleSetsOn E₀ ht slot A r →
        estOfOn E₀ slot c x.1 = H.pref x.1 (slot x.1).1 (slot x.1).2 := by
    intro r x hx
    obtain ⟨e', hE, he⟩ := x
    rw [estOfOn_of_mem E₀ slot c hE]
    cases he
    exact hagree (slot e') ⟨e', hE, rfl⟩ hx
  have hmain := CallOut.RoundData.card_U_le_number_bound_of_queriesOnOpt (D := D) H
    (estOfOn E₀ slot c) slot ht (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl A htr hest
    hagree' h hlost
  rw [congrArg Finset.card (CallOut.RoundData.toCall_U_eq D)]
  exact hmain

/-- **§3.5 的界（`Option` 表史）**。与 `card_U_le_number_bound_of_tableOn` 相比，
`hFsp` 由 `historyOptOfTable_hFsp` 自动给出，因此不需要 `hadm`（供给）也不需要 `hne`（选择非空）、
不需要 `hk`，也不需要 `[Nonempty E]`。余下假设正是论文的：一致性、Lemma 3.7 的逐边前提、
Lemma 3.11 的 `lostOn` 界、批次数据与数值。 -/
theorem card_U_le_number_bound_of_tableOpt (D : CallOut.RoundData G P E₀ ι t)
    (B : Fin t → Fin t → Finset E) (k : ℕ)
    (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), E ≃ Fin (Fintype.card E))
    (c : ∀ r : Fin t × Fin t, {e : E // e ∈ E₀ ∧ slot e = r} → Pref)
    (hc : ∀ r, c r ∈ geomFamilyOnOpt (G := G) (historyOptOfTable D B k) slot E₀ eN r)
    (ht : 2 ≤ t)
    (h : ∀ e ∈ E₀, ¬ supported G D.F e →
      (historyOptOfTable D B k).errOf (estOfOn E₀ slot c) e (slot e))
    (hlost : ((historyOptOfTable D B k).lostOn E₀ slot : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ))
    (hagree : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ slot e = r}),
      x ∈ sampleSetsOn E₀ ht slot
        (geomFamilyOnOpt (G := G) (historyOptOfTable D B k) slot E₀ eN) r →
      c (slot x.1) ⟨x.1, x.2.1, rfl⟩ =
        (historyOptOfTable D B k).pref x.1 r.1 r.2) :
    ((D.toCall.U).card : ℝ) ≤ 10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
      4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_historyOpt D (historyOptOfTable D B k) slot eN
    (historyOptOfRoundData_consistent D _)
    (isForest_historyOptOfRoundData D _)
    (historyOptOfTable_hFsp D B k)
    c hc ht h hlost hagree

end HistoryOptOfTable

/-! ## 9. 驱动侧：`Option` 史与证据 -/

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- 调用的调度，`Option` 层（`sched` 所在节带 `[Nonempty E]`，这里去掉）。 -/
noncomputable def schedOpt (R : DriverLite G P E₀ t) : E → Fin t × Fin t :=
  fun e => (roundIdx t).symm (R.slot e)

theorem schedOpt_eq_sched [Nonempty E] (R : DriverLite G P E₀ t) (e : E) :
    R.schedOpt e = R.sched e := rfl

/-- 调用的 `Option` 史：辐条是 §3.2 的**块累积辐条**（`cumSpoke`，块内各轮冻结、只换更轻的），
森林是轮前缀（`forestUpTo`），可采纳性是「不在 `D.F`」。 -/
noncomputable def historyOpt (R : DriverLite G P E₀ t) : HistoryOpt V E t :=
  historyOptOfRoundData (G := G) R.roundData
    (fun b _i v => cumSpoke (G := G) R.B (fun e => e ∉ R.roundData.F) R.quota b v)

@[simp] theorem historyOpt_spoke (R : DriverLite G P E₀ t) (b i : Fin t) (v : V) :
    R.historyOpt.spoke b i v =
      cumSpoke (G := G) R.B (fun e => e ∉ R.roundData.F) R.quota b v := rfl

/-- 块内各轮的辐条冻结（§3.2 的「块内辐条不变」）——由定义直接得到。 -/
@[simp] theorem historyOpt_spoke_frozen (R : DriverLite G P E₀ t) (b i j : Fin t) :
    R.historyOpt.spoke b i = R.historyOpt.spoke b j := rfl

theorem historyOpt_consistent (R : DriverLite G P E₀ t) : R.historyOpt.Consistent (G := G) :=
  historyOptOfRoundData_consistent (D := R.roundData) _

theorem historyOpt_isForest (R : DriverLite G P E₀ t) :
    ∀ b i, IsForest G (R.historyOpt.forest b i) :=
  isForest_historyOptOfRoundData (D := R.roundData) _

/-- **无条件的 `hFsp`**：累积辐条的每个 `some` 都来自某块的 `spokeOfOpt`，故不在 `F`。 -/
theorem historyOpt_hFsp (R : DriverLite G P E₀ t) : R.historyOpt.hFsp :=
  hFsp_of_spokesNotMemOpt (historyOptOfRoundData (G := G) R.roundData
    (fun b _i v => cumSpoke (G := G) R.B (fun e => e ∉ R.roundData.F) R.quota b v)) R.roundData.F
    (fun b i => forestUpTo_sub R.roundData (b, i))
    (fun b i v g hg => cumSpoke_notMem (by simpa using hg))

/-- 族解码所用的边枚举（`Option` 层的地面集是全 `E`）。 -/
noncomputable def eNOpt (R : DriverLite G P E₀ t) (b i : Fin t) :
    E ≃ Fin (Fintype.card E) :=
  Fintype.equivFin E

/-- **一个调用的采样证据（`Option` 版）**：与 `EvidenceOn` 同字段，但史是 `HistoryOpt`，
`hFsp` 不再需要。 -/
structure EvidenceOpt (R : DriverLite G P E₀ t) where
  c : (r : Fin t × Fin t) → {e : E // e ∈ E₀ ∧ R.schedOpt e = r} → Pref
  hc : ∀ r, c r ∈ geomFamilyOnOpt (G := G) R.historyOpt R.schedOpt E₀ R.eNOpt r
  edge_ok : ∀ e ∈ E₀, ¬ supported G R.roundData.F e →
    R.historyOpt.errOf (estOfOn E₀ R.schedOpt c) e (R.schedOpt e)
  hlost : (R.historyOpt.lostOn E₀ R.schedOpt : ℝ) * Real.log 2 ≤
    (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
      2 * (E₀.card : ℝ) / (t : ℝ)

/-- **§3.5 的每调用计数（`m = |E₀|`，`Option` 版）**：不再有任何 `hne`／`hadm`／`[Nonempty E]`；
真偏好成员、估计成员、`hFsp` 与采样全部由结构给出，余下是证据 `Ev` 与算法对自己查询的回答。 -/
theorem EvidenceOpt.card_U_le_number_bound {R : DriverLite G P E₀ t} (Ev : EvidenceOpt R)
    (ht : 2 ≤ t)
    (agree : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ R.schedOpt e = r}),
      x ∈ sampleSetsOn E₀ ht R.schedOpt
        (geomFamilyOnOpt (G := G) R.historyOpt R.schedOpt E₀ R.eNOpt) r →
      Ev.c (R.schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ = R.historyOpt.pref x.1 r.1 r.2) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_historyOpt R.roundData R.historyOpt R.schedOpt R.eNOpt
    R.historyOpt_consistent R.historyOpt_isForest R.historyOpt_hFsp Ev.c Ev.hc ht
    Ev.edge_ok Ev.hlost agree

end DriverLite

/-! ## 10. 非空性：`GG` 实例上 `some`／`none` 两个分支 -/

section Demo

theorem spokeOfOpt_eq_of_selAt {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V} {a : E}
    (hne : (selAt G B adm k v).Nonempty) (h : selAt G B adm k v = {a}) :
    spokeOfOpt (G := G) B adm k v = some a := by
  unfold spokeOfOpt
  rw [dif_pos hne]
  congr 1
  have hm := Finset.min'_mem (selAt G B adm k v) hne
  have hmin : (selAt G B adm k v).min' hne = a := by simpa [h] using hm
  exact hmin

/-- **`some` 分支不是空谈**：`GG` 的批次 `{4,5,6}`、配额 2 在顶点 0 只有代表元 `5`，辐条是 `some 5`。 -/
theorem demo_spokeOfOpt_some :
    spokeOfOpt (G := DriverGeneral.GG) ({4, 5, 6} : Finset (Fin 7)) DriverGeneral.admGG 2
      (0 : Fin 4) = some 5 :=
  spokeOfOpt_eq_of_selAt
    ⟨5, by
      rw [DriverGeneral.selAt_eq, DriverGeneral.repsAt_zero]
      exact Finset.mem_singleton_self 5⟩
    (by rw [DriverGeneral.selAt_eq, DriverGeneral.repsAt_zero])

/-- **`none` 分支不是空谈**：空批次没有代表元，辐条真的是 `⊥`（而不是一个任意的备用边）。 -/
theorem demo_spokeOfOpt_none :
    spokeOfOpt (G := DriverGeneral.GG) (∅ : Finset (Fin 7)) DriverGeneral.admGG 2
      (0 : Fin 4) = none := by
  rw [spokeOfOpt_none_iff]
  simp [selAt, sortReps, repsAt, Bv]

end Demo

end DLMST
