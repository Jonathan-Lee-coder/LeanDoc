import DLMST.S4ChildDataWitness
import DLMST.HistoryOfRounds

/-!
# 第四百九十三批：子调用数据包的**非退化**见证——两顶点单真边上的 `F₁ = MSF ≠ ∅`、门户不同、真实路径

第四百九十二批在 `Gloop`（单顶点自环）上机检了数据包可满足，但 `F₁ = ∅`（自环图的 MSF 必空）、
`es = []`（门户重合）。本批去掉这层退化：在**两顶点、一条真边** `0 : 0—1` 的图 `G2e` 上取

* `F₁ := {0}`——**非空**子森林，且 `isMSFOf_g2e_singleton` 机检它确是全边集的 MSF
  （经 `isMSFOf_KK`；`KK_g2e` 以 `decide` 验 Kruskal 在真边上保留该边）；
* `S := univ`、`es := [0]`——**真实路径** `Path G2e 0 [0] 1`（`Path.edge`），且 `hliftmem` 非空真
  （`0 ∈ S`、`0 ≤ 0`）；
* `hlift` 的门户**不同**（`0` 与 `1`）而不是重合：驱动 `probeLite` 槽 3（最后一个平铺轮）、
  批次 `B = ∅`，但 `blockBatch` 把批次换成块划分（含 `e` 自己），而 `e` 在调用森林
  `roundData.F = {0}` 里（`F_probeLite` 机检：`K` 在真边上保留）、故 `adm = (· ∉ F)` 全假、
  `repsAt` 空、`spokeOfOpt` 空、`cumSpoke` 空（`probeLite_spoke_none`），门户退回端点。

**边界（诚实）**：①`hlift` 的路径用的是 `e` 自身（`es = [0]`）——这是**无辐条时的合法退化**：
论文的 lift 路径在门户重合时为空、在辐条存在时经辐条边；本见证中门户就是 `e` 的两端，
路径即 `e`，`hliftmem`（路径边 ∈ `S` 且不重于 `e`）非空真地成立；②`spk` 形状（两门户不同且
辐条非空）仍未被本驱动见证（本驱动的辐条全空）——`ChildTriggerDemo.demo_portal_ne` 机检了
「两门户不同」的辐条选取，但那只在 `σ` 给定层，不在 `historyOpt` 层；③`hnext` 用
`nextForestL = roundData.F`（`schedOpt = (1,1)` 是块末轮），`{0} ⊆ F = {0}`；④义务 4 不动。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 1. 一般引理：批次内无可采纳边 ⟹ 辐条缺失 -/

/-- 批次内没有可采纳边 ⟹ 代表集为空。 -/
theorem repsAt_eq_empty {B : Finset E} {adm : E → Prop} {v : V}
    (h : ∀ e ∈ B, ¬ adm e) : repsAt G B adm v = ∅ := by
  refine Finset.not_nonempty_iff_eq_empty.mp ?_
  rintro ⟨e, he⟩
  obtain ⟨heBv, heRep⟩ := mem_repsAt.mp he
  exact h e (mem_Bv.mp heBv).1 heRep.2.1

/-- 代表集为空 ⟹ 选择集为空。 -/
theorem selAt_eq_empty_of_repsAt {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V}
    (h : repsAt G B adm v = ∅) : selAt G B adm k v = ∅ := by
  unfold selAt sortReps
  rw [h, Finset.sort_empty]
  simp

/-- 选择集为空 ⟹ 辐条缺失。 -/
theorem spokeOfOpt_eq_none_of_selAt {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V}
    (h : selAt G B adm k v = ∅) : spokeOfOpt (G := G) B adm k v = none := by
  rw [spokeOfOpt_none_iff]
  intro hne
  exact hne.ne_empty h

/-- 批次内无可采纳边 ⟹ 该批次的辐条缺失。 -/
theorem spokeOfOpt_eq_none_of_batch {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V}
    (h : ∀ e ∈ B, ¬ adm e) : spokeOfOpt (G := G) B adm k v = none :=
  spokeOfOpt_eq_none_of_selAt (selAt_eq_empty_of_repsAt (repsAt_eq_empty h))

/-- 各块候选全缺 ⟹ 累积辐条缺失。 -/
theorem cumSpoke_eq_none {t : ℕ} {B : Fin t → Fin t → Finset E} {adm : E → Prop} {k : ℕ}
    {b : Fin t} {v : V}
    (h : ∀ p : Fin t × Fin t, p.1 ≤ b → spokeOfOpt (G := G) (B p.1 p.2) adm k v = none) :
    cumSpoke (G := G) B adm k b v = none := by
  rw [cumSpoke_none_iff]
  intro hne
  obtain ⟨g, hg⟩ := hne
  rw [mem_cumSet] at hg
  obtain ⟨p, hpb, hp⟩ := hg
  rw [h p hpb] at hp
  exact absurd hp (by simp)

/-! ## 2. 两顶点单真边实例：`G2e` 与 `probeLite` -/

/-- 两顶点、一条真边 `0 : 0—1`、权重 `0`。 -/
def G2e : WGraph (Fin 2) (Fin 1) where
  endpoints _ := (0, 1)
  weight _ := 0

/-- 槽 3 的驱动：`t = 2`、全边、单轮批（槽 3 即最后一个平铺轮）、批次全空。 -/
noncomputable def probeLite : DriverLite G2e (Finset.univ) (Finset.univ) 2 where
  slot := fun _ => ⟨3, by decide⟩
  Pp := ∅
  hP' := Finset.empty_subset _
  hbudget := by simp
  hends := fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  B := fun _ _ => ∅
  quota := 1
  hquota := le_rfl

/-- `[0]` 有序：权重恒 `0`，结论是 `0 ≤ 0`。 -/
theorem sorted_g2e : Sorted G2e ([0] : List (Fin 1)) := by
  intro as a bs _ b _
  show G2e.weight a ≤ G2e.weight b
  simp [G2e]

/-- 真边被保留：`KK` 输出 `{0}`。 -/
theorem KK_g2e : KK G2e ([0] : List (Fin 1)) ∅ = ({0} : Finset (Fin 1)) := by
  decide

/-- **单真边图的 MSF 是该边自身**（非空）。 -/
theorem isMSFOf_g2e_singleton : IsMSFOf G2e (Finset.univ : Finset (Fin 1)) {0} := by
  have h := isMSFOf_KK (G := G2e) ([0] : List (Fin 1)) sorted_g2e
  rw [KK_g2e] at h
  have huniv : ([0] : List (Fin 1)).toFinset = (Finset.univ : Finset (Fin 1)) := by decide
  rwa [huniv] at h

/-- 槽 3 的调度是块末轮：`schedOpt = (1,1)`。 -/
theorem sched_probeLite : probeLite.schedOpt (0 : Fin 1) = (1, 1) := by
  show (roundIdx 2).symm (probeLite.slot 0) = (1, 1)
  have h : roundIdx 2 (1, 1) = (⟨3, by decide⟩ : Fin (2 ^ 2)) := by
    simp [roundIdx, finProdFinEquiv]
  exact (roundIdx 2).symm_apply_eq.mpr h.symm

/-- 各轮的批次表：只有第 3 轮扫 `[0]`，其余为空。 -/
theorem sc_probeLite_zero : probeLite.sc 0 = [] := by
  unfold DriverLite.sc scanOfSlot
  rw [dite_eq_left (by show 0 < 2 ^ 2; norm_num)]
  have hf : (Finset.univ.filter (fun e : Fin 1 =>
      probeLite.slot e = (⟨0, by norm_num⟩ : Fin (2 ^ 2)))) = ∅ := by
    refine Finset.filter_false_of_mem (fun e _ he => ?_)
    have hv : (3 : ℕ) = 0 := congrArg Fin.val he
    exact absurd hv (by norm_num)
  rw [hf, Finset.sort_empty]

theorem sc_probeLite_one : probeLite.sc 1 = [] := by
  unfold DriverLite.sc scanOfSlot
  rw [dite_eq_left (by show 1 < 2 ^ 2; norm_num)]
  have hf : (Finset.univ.filter (fun e : Fin 1 =>
      probeLite.slot e = (⟨1, by norm_num⟩ : Fin (2 ^ 2)))) = ∅ := by
    refine Finset.filter_false_of_mem (fun e _ he => ?_)
    have hv : (3 : ℕ) = 1 := congrArg Fin.val he
    exact absurd hv (by norm_num)
  rw [hf, Finset.sort_empty]

theorem sc_probeLite_two : probeLite.sc 2 = [] := by
  unfold DriverLite.sc scanOfSlot
  rw [dite_eq_left (by show 2 < 2 ^ 2; norm_num)]
  have hf : (Finset.univ.filter (fun e : Fin 1 =>
      probeLite.slot e = (⟨2, by norm_num⟩ : Fin (2 ^ 2)))) = ∅ := by
    refine Finset.filter_false_of_mem (fun e _ he => ?_)
    have hv : (3 : ℕ) = 2 := congrArg Fin.val he
    exact absurd hv (by norm_num)
  rw [hf, Finset.sort_empty]

theorem sc_probeLite_three : probeLite.sc 3 = [0] := by
  unfold DriverLite.sc scanOfSlot
  rw [dite_eq_left (by show 3 < 2 ^ 2; norm_num)]
  have hf : (Finset.univ.filter (fun e : Fin 1 =>
      probeLite.slot e = (⟨3, by norm_num⟩ : Fin (2 ^ 2)))) =
      (Finset.univ : Finset (Fin 1)) := by
    refine Finset.filter_true_of_mem (fun e _ => ?_)
    exact Fin.ext rfl
  rw [hf]
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  rw [huniv, Finset.sort_singleton]

/-- **调用森林恰是真边**：`roundData.F = {0}`（Kruskal 在真边上保留）。 -/
theorem F_probeLite : probeLite.roundData.F = ({0} : Finset (Fin 1)) := by
  rw [DriverLite.roundData_F]
  show preF (G := G2e) probeLite.sc 4 = {0}
  rw [preF_succ, preF_succ, preF_succ, preF_succ, preF_zero]
  rw [sc_probeLite_zero, sc_probeLite_one, sc_probeLite_two, sc_probeLite_three]
  rw [K_nil, K_nil, K_nil]
  rw [K_cons, K_nil]
  rw [step_accept (G := G2e) (∅ : Finset (Fin 1)) 0 (by
    intro h
    have h' : (0 : Fin 2) = 1 := conn_empty_eq h
    exact absurd h' (by decide))]
  rfl

/-- **该驱动的全部辐条缺失**：`F ∋ e` 使 `adm = (· ∉ F)` 在唯一边上为空，`blockBatch` 的块
批次（只含 `e` 自己）里没有可采纳边。 -/
theorem probeLite_spoke_none (b i : Fin 2) (v : Fin 2) :
    (DriverLite.blockBatch probeLite).historyOpt.spoke b i v = none := by
  rw [DriverLite.historyOpt_spoke]
  refine cumSpoke_eq_none (fun p _ => ?_)
  refine spokeOfOpt_eq_none_of_batch (fun e _ => ?_)
  rw [DriverLite.blockBatch_roundData, F_probeLite]
  intro hmem
  exact hmem (by simpa using (Subsingleton.elim e 0 : e = 0))

/-! ## 3. 非退化的子调用数据包 -/

namespace DriverLite

/-- **子调用数据包在 `G2e` 上非退化地可满足**：`F₁ = {0}`（非空 MSF）、`S = univ`、`es = [0]`
（真实路径 `0 —0→ 1`，门户不同）。 -/
theorem exists_childData_g2e :
    ∃ (F₁ : Fin 1 → Finset (Fin 1)) (S : Fin 1 → Finset (Fin 1))
      (es : Fin 1 → List (Fin 1)),
      (∀ e ∈ (Finset.univ : Finset (Fin 1)),
        F₁ e ⊆ nextForestL (blockBatch probeLite) e) ∧
      (∀ e ∈ (Finset.univ : Finset (Fin 1)), IsMSFOf G2e (S e) (F₁ e)) ∧
      (∀ e ∈ (Finset.univ : Finset (Fin 1)), ∀ p : Fin 2 × Fin 2,
        p.1 ≤ ((blockBatch probeLite).schedOpt e).1 →
          (blockBatch probeLite).B p.1 p.2 ⊆ S e) ∧
      (∀ e ∈ (Finset.univ : Finset (Fin 1)),
        Path G2e
          (portalOpt G2e ((blockBatch probeLite).historyOpt.spoke
            ((blockBatch probeLite).schedOpt e).1 ((blockBatch probeLite).schedOpt e).2)
            (G2e.src e))
          (es e)
          (portalOpt G2e ((blockBatch probeLite).historyOpt.spoke
            ((blockBatch probeLite).schedOpt e).1 ((blockBatch probeLite).schedOpt e).2)
            (G2e.dst e))) ∧
      (∀ e ∈ (Finset.univ : Finset (Fin 1)), ∀ g ∈ es e,
        g ∈ S e ∧ G2e.weight g ≤ G2e.weight e) := by
  refine ⟨fun _ => {0}, fun _ => Finset.univ, fun _ => [0], ?_, ?_, ?_, ?_, ?_⟩
  · intro e _
    fin_cases e
    show ({0} : Finset (Fin 1)) ⊆ nextForestL (blockBatch probeLite) 0
    unfold DriverLite.nextForestL
    rw [DriverLite.blockBatch_schedOpt]
    have hs : probeLite.schedOpt (0 : Fin 1) = (1, 1) := sched_probeLite
    rw [hs]
    rw [dite_eq_right (by decide)]
    show ({0} : Finset (Fin 1)) ⊆ (blockBatch probeLite).roundData.F
    rw [DriverLite.blockBatch_roundData, F_probeLite]
  · intro e _
    fin_cases e
    exact isMSFOf_g2e_singleton
  · intro e _ p _
    exact Finset.subset_univ _
  · intro e _
    have hs : (blockBatch probeLite).schedOpt (0 : Fin 1) = (1, 1) := by
      rw [DriverLite.blockBatch_schedOpt]
      exact sched_probeLite
    show Path G2e
      (portalOpt G2e ((blockBatch probeLite).historyOpt.spoke
        ((blockBatch probeLite).schedOpt (0 : Fin 1)).1
        ((blockBatch probeLite).schedOpt (0 : Fin 1)).2) (G2e.src (0 : Fin 1)))
      [0]
      (portalOpt G2e ((blockBatch probeLite).historyOpt.spoke
        ((blockBatch probeLite).schedOpt (0 : Fin 1)).1
        ((blockBatch probeLite).schedOpt (0 : Fin 1)).2) (G2e.dst (0 : Fin 1)))
    rw [hs]
    show Path G2e (portalOpt G2e (probeLite.blockBatch.historyOpt.spoke (1, 1).1 (1, 1).2) 0) [0]
      (portalOpt G2e (probeLite.blockBatch.historyOpt.spoke (1, 1).1 (1, 1).2) 1)
    rw [portalOpt_of_none (probeLite_spoke_none 1 1 0),
      portalOpt_of_none (probeLite_spoke_none 1 1 1)]
    exact Path.edge 0
  · intro e _
    fin_cases e
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact ⟨Finset.mem_univ _, le_rfl⟩

end DriverLite

end DLMST
