import DLMST.S4LevelCounts

/-!
# 第四百九十五批：`spk` 的 `historyOpt` 层见证——辐条非空、`other` 不同

第四百九十三批在 `G2e` 上机检了子调用数据包的非退化可满足，但记录了一条边界：
`spk`（`BatchData.badFor_of_batchData` 的前提：每边两端的 `historyOpt` 辐条都存在且
`other` 不同）在该驱动上全空，只在 `σ` 给定层（`ChildTriggerDemo.demo_portal_ne`）有见证。
本批补上 `historyOpt` 层：

* `G5`——四顶点五边：树边 `0:(0,1)`、`1:(1,2)`、`2:(2,3)`，非树边 `3:(0,2)`、`4:(1,3)`；
* `spkLite`——`t = 3`，槽 `e ↦ ⟨e⟩`（每条边独占一轮，故每轮扫描表是单元素表，`F` 的
  Kruskal 链逐轮可算），`B ≡ univ`，`quota = 1`；
* `F_spkLite : roundData.F = {0,1,2}`——三轮接受（`step_accept`，`¬Conn` 由闭集引理
  `conn_iff_mem_of_closed` 机检），两轮拒绝（`conn_of_joins` 的传递）；
* `repsAt`／`selAt`／`spokeOfOpt` 在每顶点是单元素——`F = {0,1,2}` 使每顶点恰有一条可采纳
  入射边（`0 ↦ 3`、`1 ↦ 4`、`2 ↦ 3`、`3 ↦ 4`），故辐条**强制**为该边；
* `spk_of_spkLite`——对**每条** `e ∈ E₀`（含树边！）两端的辐条都 `some`，且
  `other` 不同，连同 `hbB`（`B ≡ univ`）一起，正是 `badFor_of_batchData` 的
  `spk`／`hbB` 前提形状。

**诚实边界**：①本见证的辐条选取只用 `min'`（单元素选择集），未触及一般 `k ≥ 2` 的选择；
②`hfroz`／`hret`／`hsub`／`hlift` 等其余批次数据面不在本批（493 已给出退化与非退化见证）；
③`spk` 是 473／474 系 `hlost` 路线的输入面，本批只证明它**可满足**，不证明它对每个驱动成立；
④义务 4 不动。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 1. 一般引理：闭集上的连通性、单元素选择、常量累积辐条 -/

/-- **连通的两个端点同属任何「边封闭」的顶点集。** 这是判定 `¬Conn` 的工具：找到一条边对应的
两个端点一个在 `S` 内一个在 `S` 外，即可否定连通。 -/
theorem conn_iff_mem_of_closed {F : Finset E} {S : Finset V}
    (hF : ∀ e ∈ F, (G.src e ∈ S ↔ G.dst e ∈ S)) {a b : V}
    (h : Conn G F a b) : (a ∈ S ↔ b ∈ S) := by
  induction h with
  | refl v => exact Iff.rfl
  | step e he => exact hF e he
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- 代表集是单元素 ⟹ 选择集（任意正配额）是同一单元素。 -/
theorem selAt_of_repsAt_singleton {B : Finset E} {adm : E → Prop} {v : V} {x : E} {q : ℕ}
    (h : repsAt G B adm v = {x}) : selAt G B adm (q + 1) v = {x} := by
  unfold selAt sortReps
  rw [h, Finset.sort_singleton, List.take_of_length_le (by simp)]
  simp

/-- 选择集是单元素 ⟹ 辐条是该元素。 -/
theorem spokeOfOpt_of_selAt_singleton {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V} {x : E}
    (h : selAt G B adm k v = {x}) : spokeOfOpt (G := G) B adm k v = some x := by
  unfold spokeOfOpt
  rw [h, dite_eq_left (Finset.singleton_nonempty x)]
  rfl

/-- **各块候选恒为同一元素 ⟹ 累积辐条是该元素。** -/
theorem cumSpoke_eq_some_of_const {t : ℕ} {B : Fin t → Fin t → Finset E} {adm : E → Prop}
    {k : ℕ} {b : Fin t} {v : V} {x : E} (p₀ : Fin t × Fin t) (hp₀ : p₀.1 ≤ b)
    (h : ∀ p : Fin t × Fin t, p.1 ≤ b → spokeOfOpt (G := G) (B p.1 p.2) adm k v = some x) :
    cumSpoke (G := G) B adm k b v = some x := by
  have hcs : cumSet (G := G) B adm k b v = {x} := by
    ext g
    rw [mem_cumSet, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hpb, hp⟩
      rw [h p hpb] at hp
      exact (Option.some.inj hp).symm
    · intro hg
      subst hg
      exact ⟨p₀, hp₀, h p₀ hp₀⟩
  unfold cumSpoke
  rw [hcs, dite_eq_left (Finset.singleton_nonempty x)]
  rfl

/-! ## 2. 四顶点五边实例：`G5` 与 `spkLite` -/

/-- 四顶点五边：`0,1,2` 是路 `0—1—2—3`，`3` 是弦 `0—2`，`4` 是弦 `1—3`。 -/
def G5 : WGraph (Fin 4) (Fin 5) where
  endpoints : Fin 5 → Fin 4 × Fin 4
    | 0 => (0, 1)
    | 1 => (1, 2)
    | 2 => (2, 3)
    | 3 => (0, 2)
    | 4 => (1, 3)
  weight _ := 0

/-- 辐条的强制值：顶点 `v` 的唯一可采纳入射边（`0 ↦ 3`、`1 ↦ 4`、`2 ↦ 3`、`3 ↦ 4`）。 -/
def xOf : Fin 4 → Fin 5
  | 0 => 3
  | 1 => 4
  | 2 => 3
  | 3 => 4

/-- 槽 `e ↦ ⟨e⟩`、批次全边、配额 1 的驱动。 -/
noncomputable def spkLite : DriverLite G5 (Finset.univ) (Finset.univ) 3 where
  slot := fun e => ⟨e.val, by have := e.isLt; omega⟩
  Pp := ∅
  hP' := Finset.empty_subset _
  hbudget := by simp
  hends := fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  B := fun _ _ => Finset.univ
  quota := 1
  hquota := le_rfl

/-- 每轮的扫描表：边 `k < 5` 独占一轮，故是单元素表。 -/
theorem sc_spkLite_lt (k : ℕ) (hk : k < 5) (hk9 : k < 3 ^ 2) :
    spkLite.sc k = [(⟨k, hk⟩ : Fin 5)] := by
  unfold DriverLite.sc scanOfSlot
  rw [dite_eq_left hk9]
  have hf : (Finset.univ.filter (fun e : Fin 5 =>
      spkLite.slot e = (⟨k, hk9⟩ : Fin (3 ^ 2)))) = {(⟨k, hk⟩ : Fin 5)} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have hv : e.val = k := congrArg Fin.val h
      exact Fin.ext hv
    · intro h
      subst h
      exact Fin.ext rfl
  rw [hf, Finset.sort_singleton]

/-- 空闲槽的扫描表为空。 -/
theorem sc_spkLite_ge (k : ℕ) (hk5 : 5 ≤ k) (hk9 : k < 3 ^ 2) : spkLite.sc k = [] := by
  unfold DriverLite.sc scanOfSlot
  rw [dite_eq_left hk9]
  have hf : (Finset.univ.filter (fun e : Fin 5 =>
      spkLite.slot e = (⟨k, hk9⟩ : Fin (3 ^ 2)))) = ∅ := by
    refine Finset.filter_false_of_mem (fun e _ he => ?_)
    have hv : e.val = k := congrArg Fin.val he
    have := e.isLt
    omega
  rw [hf, Finset.sort_empty]

/-- `F = {0}` 时端点 `1,2` 不连通：`{0,1}` 是边封闭集，`2 ∉ {0,1}`。 -/
theorem not_conn_G5_zero_one :
    ¬ Conn G5 ({0} : Finset (Fin 5)) (G5.src 1) (G5.dst 1) := by
  intro h
  have hc := (conn_iff_mem_of_closed (G := G5) (F := ({0} : Finset (Fin 5)))
    (S := ({0,1} : Finset (Fin 4))) (by
      intro e he
      rw [Finset.mem_singleton] at he
      subst he
      decide) h).mp (by decide)
  exact absurd hc (by decide)

/-- `F = {0,1}` 时端点 `2,3` 不连通：`{0,1,2}` 是边封闭集，`3 ∉ {0,1,2}`。 -/
theorem not_conn_G5_two_three :
    ¬ Conn G5 (insert 1 ({0} : Finset (Fin 5))) (G5.src 2) (G5.dst 2) := by
  intro h
  have hc := (conn_iff_mem_of_closed (G := G5) (F := insert 1 ({0} : Finset (Fin 5)))
    (S := ({0,1,2} : Finset (Fin 4))) (by
      intro e he
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> decide) h).mp (by decide)
  exact absurd hc (by decide)

/-- **调用森林恰是三条树边**：`F = {0,1,2}`。 -/
theorem F_spkLite : spkLite.roundData.F = ({0,1,2} : Finset (Fin 5)) := by
  rw [DriverLite.roundData_F]
  show preF (G := G5) spkLite.sc 9 = {0,1,2}
  have h0 := sc_spkLite_lt 0 (by norm_num) (by norm_num)
  have h1 := sc_spkLite_lt 1 (by norm_num) (by norm_num)
  have h2 := sc_spkLite_lt 2 (by norm_num) (by norm_num)
  have h3 := sc_spkLite_lt 3 (by norm_num) (by norm_num)
  have h4 := sc_spkLite_lt 4 (by norm_num) (by norm_num)
  have h5 := sc_spkLite_ge 5 (by norm_num) (by norm_num)
  have h6 := sc_spkLite_ge 6 (by norm_num) (by norm_num)
  have h7 := sc_spkLite_ge 7 (by norm_num) (by norm_num)
  have h8 := sc_spkLite_ge 8 (by norm_num) (by norm_num)
  simp only [preF_succ, preF_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, K_nil, K_cons]
  rw [step_accept (G := G5) (∅ : Finset (Fin 5)) (⟨0, by norm_num⟩ : Fin 5) (by
    intro h
    have h' : (0 : Fin 4) = 1 := conn_empty_eq h
    exact absurd h' (by decide))]
  rw [step_accept (G := G5) (insert (⟨0, by norm_num⟩ : Fin 5) ∅)
    (⟨1, by norm_num⟩ : Fin 5) not_conn_G5_zero_one]
  rw [step_accept (G := G5) (insert (⟨1, by norm_num⟩ : Fin 5)
    (insert (⟨0, by norm_num⟩ : Fin 5) ∅)) (⟨2, by norm_num⟩ : Fin 5) not_conn_G5_two_three]
  rw [step_reject (G := G5) (insert (⟨2, by norm_num⟩ : Fin 5)
    (insert (⟨1, by norm_num⟩ : Fin 5)
      (insert (⟨0, by norm_num⟩ : Fin 5) ∅))) (⟨3, by norm_num⟩ : Fin 5)
    (Conn.trans
      (conn_of_joins (G := G5) (F := insert (⟨2, by norm_num⟩ : Fin 5)
        (insert (⟨1, by norm_num⟩ : Fin 5)
          (insert (⟨0, by norm_num⟩ : Fin 5) ∅)))
        (v := (0 : Fin 4)) (x := 1) (e := (⟨0, by norm_num⟩ : Fin 5))
        (by exact Or.inl ⟨rfl, rfl⟩) (by simp only [Finset.mem_insert]; decide))
      (conn_of_joins (G := G5) (F := insert (⟨2, by norm_num⟩ : Fin 5)
        (insert (⟨1, by norm_num⟩ : Fin 5)
          (insert (⟨0, by norm_num⟩ : Fin 5) ∅)))
        (v := (1 : Fin 4)) (x := 2) (e := (⟨1, by norm_num⟩ : Fin 5))
        (by exact Or.inl ⟨rfl, rfl⟩) (by simp only [Finset.mem_insert]; decide)))]
  rw [step_reject (G := G5) (insert (⟨2, by norm_num⟩ : Fin 5)
    (insert (⟨1, by norm_num⟩ : Fin 5)
      (insert (⟨0, by norm_num⟩ : Fin 5) ∅))) (⟨4, by norm_num⟩ : Fin 5)
    (Conn.trans
      (conn_of_joins (G := G5) (F := insert (⟨2, by norm_num⟩ : Fin 5)
        (insert (⟨1, by norm_num⟩ : Fin 5)
          (insert (⟨0, by norm_num⟩ : Fin 5) ∅)))
        (v := (1 : Fin 4)) (x := 2) (e := (⟨1, by norm_num⟩ : Fin 5))
        (by exact Or.inl ⟨rfl, rfl⟩) (by simp only [Finset.mem_insert]; decide))
      (conn_of_joins (G := G5) (F := insert (⟨2, by norm_num⟩ : Fin 5)
        (insert (⟨1, by norm_num⟩ : Fin 5)
          (insert (⟨0, by norm_num⟩ : Fin 5) ∅)))
        (v := (2 : Fin 4)) (x := 3) (e := (⟨2, by norm_num⟩ : Fin 5))
        (by exact Or.inl ⟨rfl, rfl⟩) (by simp only [Finset.mem_insert]; decide)))]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  fin_cases x <;> decide

/-! ## 3. 每顶点的选择集是单元素 -/

/-- 顶点 `0` 的批次入射边：`{0,3}`。 -/
theorem Bv_G5_zero : Bv G5 (0 : Fin 4) (Finset.univ) = ({0,3} : Finset (Fin 5)) := by
  ext e
  rw [mem_Bv]
  simp only [Finset.mem_univ, true_and, incident, Finset.mem_insert, Finset.mem_singleton]
  fin_cases e <;> decide

/-- 顶点 `1` 的批次入射边：`{0,1,4}`。 -/
theorem Bv_G5_one : Bv G5 (1 : Fin 4) (Finset.univ) = ({0,1,4} : Finset (Fin 5)) := by
  ext e
  rw [mem_Bv]
  simp only [Finset.mem_univ, true_and, incident, Finset.mem_insert, Finset.mem_singleton]
  fin_cases e <;> decide

/-- 顶点 `2` 的批次入射边：`{1,2,3}`。 -/
theorem Bv_G5_two : Bv G5 (2 : Fin 4) (Finset.univ) = ({1,2,3} : Finset (Fin 5)) := by
  ext e
  rw [mem_Bv]
  simp only [Finset.mem_univ, true_and, incident, Finset.mem_insert, Finset.mem_singleton]
  fin_cases e <;> decide

/-- 顶点 `3` 的批次入射边：`{2,4}`。 -/
theorem Bv_G5_three : Bv G5 (3 : Fin 4) (Finset.univ) = ({2,4} : Finset (Fin 5)) := by
  ext e
  rw [mem_Bv]
  simp only [Finset.mem_univ, true_and, incident, Finset.mem_insert, Finset.mem_singleton]
  fin_cases e <;> decide

/-- 顶点 `0` 的代表集：唯一可采纳入射边 `3`。 -/
theorem repsAt_G5_zero :
    repsAt G5 (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 5))) (0 : Fin 4) = {3} := by
  unfold repsAt
  rw [Bv_G5_zero]
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, IsRep]
  fin_cases e <;> decide

/-- 顶点 `1` 的代表集：唯一可采纳入射边 `4`。 -/
theorem repsAt_G5_one :
    repsAt G5 (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 5))) (1 : Fin 4) = {4} := by
  unfold repsAt
  rw [Bv_G5_one]
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, IsRep]
  fin_cases e <;> decide

/-- 顶点 `2` 的代表集：唯一可采纳入射边 `3`。 -/
theorem repsAt_G5_two :
    repsAt G5 (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 5))) (2 : Fin 4) = {3} := by
  unfold repsAt
  rw [Bv_G5_two]
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, IsRep]
  fin_cases e <;> decide

/-- 顶点 `3` 的代表集：唯一可采纳入射边 `4`。 -/
theorem repsAt_G5_three :
    repsAt G5 (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 5))) (3 : Fin 4) = {4} := by
  unfold repsAt
  rw [Bv_G5_three]
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, IsRep]
  fin_cases e <;> decide

/-- **辐条是强制值**：单元素选择集给出 `some (xOf v)`。 -/
theorem spokeOfOpt_G5 (v : Fin 4) :
    spokeOfOpt (G := G5) (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 5))) 1 v =
      some (xOf v) := by
  apply spokeOfOpt_of_selAt_singleton
  apply selAt_of_repsAt_singleton
  fin_cases v
  · exact repsAt_G5_zero
  · exact repsAt_G5_one
  · exact repsAt_G5_two
  · exact repsAt_G5_three

/-- **驱动的全部辐条是强制值**（与块、轮无关）。 -/
theorem spkLite_spoke (b i : Fin 3) (v : Fin 4) :
    spkLite.historyOpt.spoke b i v = some (xOf v) := by
  rw [DriverLite.historyOpt_spoke, F_spkLite]
  refine cumSpoke_eq_some_of_const (p₀ := (b, i)) le_rfl ?_
  intro p _
  exact spokeOfOpt_G5 v

/-! ## 4. `spk` 与 `hbB` 的见证 -/

/-- **`spk` 在 `historyOpt` 层非空真地可满足**：对每条边（含树边）两端辐条都非空，且 `other` 不同；
批次成员条件 `hbB` 同时成立（`B ≡ univ`）。这正是 `badFor_of_batchData` 的
`spk`／`hbB` 前提形状。 -/
theorem spk_of_spkLite :
    (∀ e ∈ (Finset.univ : Finset (Fin 5)), ∃ a c : Fin 5,
      spkLite.historyOpt.spoke (spkLite.schedOpt e).1 (spkLite.schedOpt e).2 (G5.src e) = some a ∧
      spkLite.historyOpt.spoke (spkLite.schedOpt e).1 (spkLite.schedOpt e).2 (G5.dst e) = some c ∧
      other G5 (G5.src e) a ≠ other G5 (G5.dst e) c) ∧
    (∀ e ∈ (Finset.univ : Finset (Fin 5)),
      e ∈ spkLite.B (spkLite.schedOpt e).1 (spkLite.schedOpt e).2) := by
  refine ⟨?_, fun e _ => Finset.mem_univ e⟩
  intro e _
  refine ⟨xOf (G5.src e), xOf (G5.dst e), spkLite_spoke _ _ _, spkLite_spoke _ _ _, ?_⟩
  fin_cases e <;> decide

end DLMST
