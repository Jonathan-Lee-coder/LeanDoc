import DLMST.S4SpokeSome

/-!
# 第五百批：`spk` 的 `k ≥ 2` 见证——选择集含两个候选、`min'` 取其轻者

第四百九十五批在 `historyOpt` 层见证了 `spk`，但记录了一条边界：辐条选取只用**单元素**
选择集（`min'` 无事可做）。本批把该边界消掉：给出一个选择集含**两个**代表、`min'` 在二者中
取轻者的见证，且 `spk`（每边两端辐条非空、`other` 不同）仍对**每条**边成立。

* `G6`——四顶点六边：`0:(0,1)`、`1:(1,2)`、`2:(2,3)`、`3:(0,2)`、`4:(1,3)`、`5:(0,3)`；
* `spkLiteG`——`t = 3`，槽 `e ↦ ⟨e⟩`（每边独占一轮），`B ≡ univ`，`quota = 1`；
* `F_spkLiteG : roundData.F = {0,1,2}`——三轮接受、三轮拒绝（`conn_of_joins` 的传递）；
* `repsAt_G6_zero = {3,5}`——顶点 `0` 有**两条**可采纳、`other` 不同的入射边（`other 0 3 = 2`、
  `other 0 5 = 3`）；顶点 `3` 同样 `{4,5}`；顶点 `1,2` 仍单元素；
* `selAt_G6_zero_two : selAt … 2 0 = {3,5}`——`k = 2` 时选择集**确实**有两个候选；
* `spokeOfOpt` 的 `min'` 在此取轻者 `3`（`Fin 6` 的序），故四顶点的辐条仍是被强制的
  `0 ↦ 3`、`1 ↦ 4`、`2 ↦ 3`、`3 ↦ 4`；
* `spk_of_spkLiteG`——`spk` 对每条 `e ∈ E₀`（含新增的弦 `5`）成立，`hbB` 同时成立。

**诚实边界**：①本见证仍是 `t = 3` 的小实例；`k ≥ 2` 的含义是选择集大小 `≥ 2`（此处恰 `2`），
不是一般配额；②`spk` 只被证**可满足**，不证对每个驱动成立；③其余批次数据面与义务 4 不动。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## 1. 四顶点六边实例 `G6` -/

/-- 四顶点六边：路 `0—1—2—3`（边 `0,1,2`）加弦 `3:(0,2)`、`4:(1,3)`、`5:(0,3)`，权重全 `0`。 -/
def G6 : WGraph (Fin 4) (Fin 6) where
  endpoints : Fin 6 → Fin 4 × Fin 4
    | 0 => (0, 1)
    | 1 => (1, 2)
    | 2 => (2, 3)
    | 3 => (0, 2)
    | 4 => (1, 3)
    | 5 => (0, 3)
  weight _ := 0

/-- 槽 `e ↦ ⟨e⟩`、批次全边、配额 1 的驱动。 -/
noncomputable def spkLiteG : DriverLite G6 (Finset.univ) (Finset.univ) 3 where
  slot := fun e => ⟨e.val, by have := e.isLt; omega⟩
  Pp := ∅
  hP' := Finset.empty_subset _
  hbudget := by simp
  hends := fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  B := fun _ _ => Finset.univ
  quota := 2
  hquota := by norm_num

/-- 辐条的强制值：顶点 `v` 的选择集的较轻者（`0 ↦ 3`、`1 ↦ 4`、`2 ↦ 3`、`3 ↦ 4`）。 -/
def xOfG : Fin 4 → Fin 6
  | 0 => 3
  | 1 => 4
  | 2 => 3
  | 3 => 4

/-! ## 2. 扫描表与调用森林 -/

theorem sc_spkLiteG_lt (k : ℕ) (hk : k < 6) (hk9 : k < 3 ^ 2) :
    spkLiteG.sc k = [(⟨k, hk⟩ : Fin 6)] := by
  unfold DriverLite.sc scanOfSlot
  rw [dite_eq_left hk9]
  have hf : (Finset.univ.filter (fun e : Fin 6 =>
      spkLiteG.slot e = (⟨k, hk9⟩ : Fin (3 ^ 2)))) = {(⟨k, hk⟩ : Fin 6)} := by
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

theorem sc_spkLiteG_ge (k : ℕ) (hk6 : 6 ≤ k) (hk9 : k < 3 ^ 2) : spkLiteG.sc k = [] := by
  unfold DriverLite.sc scanOfSlot
  rw [dite_eq_left hk9]
  have hf : (Finset.univ.filter (fun e : Fin 6 =>
      spkLiteG.slot e = (⟨k, hk9⟩ : Fin (3 ^ 2)))) = ∅ := by
    refine Finset.filter_false_of_mem (fun e _ he => ?_)
    have hv : e.val = k := congrArg Fin.val he
    have := e.isLt
    omega
  rw [hf, Finset.sort_empty]

theorem not_conn_G6_zero_one :
    ¬ Conn G6 ({0} : Finset (Fin 6)) (G6.src 1) (G6.dst 1) := by
  intro h
  have hc := (conn_iff_mem_of_closed (G := G6) (F := ({0} : Finset (Fin 6)))
    (S := ({0,1} : Finset (Fin 4))) (by
      intro e he
      rw [Finset.mem_singleton] at he
      subst he
      decide) h).mp (by decide)
  exact absurd hc (by decide)

theorem not_conn_G6_two_three :
    ¬ Conn G6 (insert 1 ({0} : Finset (Fin 6))) (G6.src 2) (G6.dst 2) := by
  intro h
  have hc := (conn_iff_mem_of_closed (G := G6) (F := insert 1 ({0} : Finset (Fin 6)))
    (S := ({0,1,2} : Finset (Fin 4))) (by
      intro e he
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> decide) h).mp (by decide)
  exact absurd hc (by decide)

/-- **调用森林恰是三条树边**：`F = {0,1,2}`（弦 `3,4,5` 均成环被拒）。 -/
theorem F_spkLiteG : spkLiteG.roundData.F = ({0,1,2} : Finset (Fin 6)) := by
  rw [DriverLite.roundData_F]
  show preF (G := G6) spkLiteG.sc 9 = {0,1,2}
  have h0 := sc_spkLiteG_lt 0 (by norm_num) (by norm_num)
  have h1 := sc_spkLiteG_lt 1 (by norm_num) (by norm_num)
  have h2 := sc_spkLiteG_lt 2 (by norm_num) (by norm_num)
  have h3 := sc_spkLiteG_lt 3 (by norm_num) (by norm_num)
  have h4 := sc_spkLiteG_lt 4 (by norm_num) (by norm_num)
  have h5 := sc_spkLiteG_lt 5 (by norm_num) (by norm_num)
  have h6 := sc_spkLiteG_ge 6 (by norm_num) (by norm_num)
  have h7 := sc_spkLiteG_ge 7 (by norm_num) (by norm_num)
  have h8 := sc_spkLiteG_ge 8 (by norm_num) (by norm_num)
  simp only [preF_succ, preF_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, K_nil, K_cons]
  rw [step_accept (G := G6) (∅ : Finset (Fin 6)) (⟨0, by norm_num⟩ : Fin 6) (by
    intro h
    have h' : (0 : Fin 4) = 1 := conn_empty_eq h
    exact absurd h' (by decide))]
  rw [step_accept (G := G6) (insert (⟨0, by norm_num⟩ : Fin 6) ∅)
    (⟨1, by norm_num⟩ : Fin 6) not_conn_G6_zero_one]
  rw [step_accept (G := G6) (insert (⟨1, by norm_num⟩ : Fin 6)
    (insert (⟨0, by norm_num⟩ : Fin 6) ∅)) (⟨2, by norm_num⟩ : Fin 6) not_conn_G6_two_three]
  rw [step_reject (G := G6) (insert (⟨2, by norm_num⟩ : Fin 6)
    (insert (⟨1, by norm_num⟩ : Fin 6)
      (insert (⟨0, by norm_num⟩ : Fin 6) ∅))) (⟨3, by norm_num⟩ : Fin 6)
    (Conn.trans
      (conn_of_joins (G := G6) (F := insert (⟨2, by norm_num⟩ : Fin 6)
        (insert (⟨1, by norm_num⟩ : Fin 6)
          (insert (⟨0, by norm_num⟩ : Fin 6) ∅)))
        (v := (0 : Fin 4)) (x := 1) (e := (⟨0, by norm_num⟩ : Fin 6))
        (by exact Or.inl ⟨rfl, rfl⟩) (by simp only [Finset.mem_insert]; decide))
      (conn_of_joins (G := G6) (F := insert (⟨2, by norm_num⟩ : Fin 6)
        (insert (⟨1, by norm_num⟩ : Fin 6)
          (insert (⟨0, by norm_num⟩ : Fin 6) ∅)))
        (v := (1 : Fin 4)) (x := 2) (e := (⟨1, by norm_num⟩ : Fin 6))
        (by exact Or.inl ⟨rfl, rfl⟩) (by simp only [Finset.mem_insert]; decide)))]
  rw [step_reject (G := G6) (insert (⟨2, by norm_num⟩ : Fin 6)
    (insert (⟨1, by norm_num⟩ : Fin 6)
      (insert (⟨0, by norm_num⟩ : Fin 6) ∅))) (⟨4, by norm_num⟩ : Fin 6)
    (Conn.trans
      (conn_of_joins (G := G6) (F := insert (⟨2, by norm_num⟩ : Fin 6)
        (insert (⟨1, by norm_num⟩ : Fin 6)
          (insert (⟨0, by norm_num⟩ : Fin 6) ∅)))
        (v := (1 : Fin 4)) (x := 2) (e := (⟨1, by norm_num⟩ : Fin 6))
        (by exact Or.inl ⟨rfl, rfl⟩) (by simp only [Finset.mem_insert]; decide))
      (conn_of_joins (G := G6) (F := insert (⟨2, by norm_num⟩ : Fin 6)
        (insert (⟨1, by norm_num⟩ : Fin 6)
          (insert (⟨0, by norm_num⟩ : Fin 6) ∅)))
        (v := (2 : Fin 4)) (x := 3) (e := (⟨2, by norm_num⟩ : Fin 6))
        (by exact Or.inl ⟨rfl, rfl⟩) (by simp only [Finset.mem_insert]; decide)))]
  rw [step_reject (G := G6) (insert (⟨2, by norm_num⟩ : Fin 6)
    (insert (⟨1, by norm_num⟩ : Fin 6)
      (insert (⟨0, by norm_num⟩ : Fin 6) ∅))) (⟨5, by norm_num⟩ : Fin 6)
    (Conn.trans
      (conn_of_joins (G := G6) (F := insert (⟨2, by norm_num⟩ : Fin 6)
        (insert (⟨1, by norm_num⟩ : Fin 6)
          (insert (⟨0, by norm_num⟩ : Fin 6) ∅)))
        (v := (0 : Fin 4)) (x := 1) (e := (⟨0, by norm_num⟩ : Fin 6))
        (by exact Or.inl ⟨rfl, rfl⟩) (by simp only [Finset.mem_insert]; decide))
      (Conn.trans
        (conn_of_joins (G := G6) (F := insert (⟨2, by norm_num⟩ : Fin 6)
          (insert (⟨1, by norm_num⟩ : Fin 6)
            (insert (⟨0, by norm_num⟩ : Fin 6) ∅)))
          (v := (1 : Fin 4)) (x := 2) (e := (⟨1, by norm_num⟩ : Fin 6))
          (by exact Or.inl ⟨rfl, rfl⟩) (by simp only [Finset.mem_insert]; decide))
        (conn_of_joins (G := G6) (F := insert (⟨2, by norm_num⟩ : Fin 6)
          (insert (⟨1, by norm_num⟩ : Fin 6)
            (insert (⟨0, by norm_num⟩ : Fin 6) ∅)))
          (v := (2 : Fin 4)) (x := 3) (e := (⟨2, by norm_num⟩ : Fin 6))
          (by exact Or.inl ⟨rfl, rfl⟩) (by simp only [Finset.mem_insert]; decide))))]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  fin_cases x <;> decide

/-! ## 3. 每顶点的代表集与选择集 -/

theorem Bv_G6_zero : Bv G6 (0 : Fin 4) (Finset.univ) = ({0,3,5} : Finset (Fin 6)) := by
  ext e
  rw [mem_Bv]
  simp only [Finset.mem_univ, true_and, incident, Finset.mem_insert, Finset.mem_singleton]
  fin_cases e <;> decide

theorem Bv_G6_one : Bv G6 (1 : Fin 4) (Finset.univ) = ({0,1,4} : Finset (Fin 6)) := by
  ext e
  rw [mem_Bv]
  simp only [Finset.mem_univ, true_and, incident, Finset.mem_insert, Finset.mem_singleton]
  fin_cases e <;> decide

theorem Bv_G6_two : Bv G6 (2 : Fin 4) (Finset.univ) = ({1,2,3} : Finset (Fin 6)) := by
  ext e
  rw [mem_Bv]
  simp only [Finset.mem_univ, true_and, incident, Finset.mem_insert, Finset.mem_singleton]
  fin_cases e <;> decide

theorem Bv_G6_three : Bv G6 (3 : Fin 4) (Finset.univ) = ({2,4,5} : Finset (Fin 6)) := by
  ext e
  rw [mem_Bv]
  simp only [Finset.mem_univ, true_and, incident, Finset.mem_insert, Finset.mem_singleton]
  fin_cases e <;> decide

/-- 顶点 `0` 的代表集：两条弦 `3:(0,2)`、`5:(0,3)`（`other` 不同，均为可采纳）。 -/
theorem repsAt_G6_zero :
    repsAt G6 (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 6))) (0 : Fin 4) = {3,5} := by
  unfold repsAt
  rw [Bv_G6_zero]
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, IsRep]
  fin_cases e <;> decide

/-- 顶点 `1` 的代表集：唯一可采纳入射边 `4`。 -/
theorem repsAt_G6_one :
    repsAt G6 (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 6))) (1 : Fin 4) = {4} := by
  unfold repsAt
  rw [Bv_G6_one]
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, IsRep]
  fin_cases e <;> decide

/-- 顶点 `2` 的代表集：唯一可采纳入射边 `3`。 -/
theorem repsAt_G6_two :
    repsAt G6 (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 6))) (2 : Fin 4) = {3} := by
  unfold repsAt
  rw [Bv_G6_two]
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, IsRep]
  fin_cases e <;> decide

/-- 顶点 `3` 的代表集：两条弦 `4:(1,3)`、`5:(0,3)`。 -/
theorem repsAt_G6_three :
    repsAt G6 (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 6))) (3 : Fin 4) = {4,5} := by
  unfold repsAt
  rw [Bv_G6_three]
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, IsRep]
  fin_cases e <;> decide

/-- 配额 `2` 不小于代表集大小时，选择集即代表集。 -/
theorem selAt_eq_of_card_le {B : Finset (Fin 6)} {adm : Fin 6 → Prop} {v : Fin 4} {n : ℕ}
    (h : (repsAt G6 B adm v).card ≤ n) : selAt G6 B adm n v = repsAt G6 B adm v := by
  unfold selAt sortReps
  rw [List.take_of_length_le (by simpa using h), Finset.sort_toFinset]

/-- **`k = 2` 时顶点 `0` 的选择集有两个候选**——本批要消掉的边界。 -/
theorem selAt_G6_zero_two :
    selAt G6 (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 6))) 2 (0 : Fin 4)
      = {3,5} := by
  rw [selAt_eq_of_card_le (by rw [repsAt_G6_zero]; simp)]
  exact repsAt_G6_zero

theorem selAt_G6_one_two :
    selAt G6 (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 6))) 2 (1 : Fin 4) = {4} := by
  rw [selAt_eq_of_card_le (by rw [repsAt_G6_one]; simp)]
  exact repsAt_G6_one

theorem selAt_G6_two_two :
    selAt G6 (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 6))) 2 (2 : Fin 4) = {3} := by
  rw [selAt_eq_of_card_le (by rw [repsAt_G6_two]; simp)]
  exact repsAt_G6_two

theorem selAt_G6_three_two :
    selAt G6 (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 6))) 2 (3 : Fin 4) = {4,5} := by
  rw [selAt_eq_of_card_le (by rw [repsAt_G6_three]; simp)]
  exact repsAt_G6_three

/-- 选择集大小恰为 `2`（顶点 `0`）——`k ≥ 2` 的选择被真正走到。 -/
theorem selAt_G6_zero_card :
    (selAt G6 (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 6))) 2 (0 : Fin 4)).card = 2 := by
  rw [selAt_G6_zero_two]
  simp

/-- **`min'` 在二元集 `{3,5}` 上取轻者 `3`。** -/
theorem min'_G6_pair : ∀ h : ({3,5} : Finset (Fin 6)).Nonempty,
    ({3,5} : Finset (Fin 6)).min' h = (3 : Fin 6) := by
  intro h
  refine le_antisymm (Finset.min'_le _ _ (by simp)) ?_
  refine Finset.le_min' _ _ _ (fun x hx => ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact le_rfl
  · decide

/-- **`min'` 在二元集 `{4,5}` 上取轻者 `4`。** -/
theorem min'_G6_pair45 : ∀ h : ({4,5} : Finset (Fin 6)).Nonempty,
    ({4,5} : Finset (Fin 6)).min' h = (4 : Fin 6) := by
  intro h
  refine le_antisymm (Finset.min'_le _ _ (by simp)) ?_
  refine Finset.le_min' _ _ _ (fun x hx => ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact le_rfl
  · decide

/-- **辐条是较轻者**：`spokeOfOpt` 在四个顶点上分别取 `xOfG v`。 -/
theorem spokeOfOpt_G6 (v : Fin 4) :
    spokeOfOpt (G := G6) (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 6))) 2 v =
      some (xOfG v) := by
  fin_cases v
  · show spokeOfOpt (G := G6) (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 6))) 2
      (0 : Fin 4) = some (xOfG 0)
    unfold spokeOfOpt
    rw [selAt_G6_zero_two, dite_eq_left (Finset.insert_nonempty _ _), min'_G6_pair]
    rfl
  · exact spokeOfOpt_of_selAt_singleton selAt_G6_one_two
  · exact spokeOfOpt_of_selAt_singleton selAt_G6_two_two
  · show spokeOfOpt (G := G6) (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 6))) 2
      (3 : Fin 4) = some (xOfG 3)
    unfold spokeOfOpt
    rw [selAt_G6_three_two, dite_eq_left (Finset.insert_nonempty _ _), min'_G6_pair45]
    rfl

/-- **驱动的全部辐条是强制值**（与块、轮无关）。 -/
theorem spkLiteG_spoke (b i : Fin 3) (v : Fin 4) :
    spkLiteG.historyOpt.spoke b i v = some (xOfG v) := by
  rw [DriverLite.historyOpt_spoke, F_spkLiteG]
  refine cumSpoke_eq_some_of_const (p₀ := (b, i)) le_rfl ?_
  intro p _
  exact spokeOfOpt_G6 v

/-! ## 4. `spk` 与 `hbB` 的见证（`k = 2`，含二元选择集） -/

/-- **`spk` 在 `historyOpt` 层非空真地可满足、且走到 `k = 2` 的二元选择**：顶点 `0` 的选择集
含两个候选（`3` 与 `5`），`min'` 取较轻的 `3`；对每条边（含新增弦 `5`）两端辐条都 `some`、
`other` 不同；`hbB` 同时成立。 -/
theorem spk_of_spkLiteG :
    (∃ v : Fin 4, (selAt G6 (Finset.univ) (fun e => e ∉ ({0,1,2} : Finset (Fin 6))) 2 v).card = 2) ∧
    (∀ e ∈ (Finset.univ : Finset (Fin 6)), ∃ a c : Fin 6,
      spkLiteG.historyOpt.spoke (spkLiteG.schedOpt e).1 (spkLiteG.schedOpt e).2 (G6.src e) = some a ∧
      spkLiteG.historyOpt.spoke (spkLiteG.schedOpt e).1 (spkLiteG.schedOpt e).2 (G6.dst e) = some c ∧
      other G6 (G6.src e) a ≠ other G6 (G6.dst e) c) ∧
    (∀ e ∈ (Finset.univ : Finset (Fin 6)),
      e ∈ spkLiteG.B (spkLiteG.schedOpt e).1 (spkLiteG.schedOpt e).2) := by
  refine ⟨⟨0, selAt_G6_zero_card⟩, ?_, fun e _ => Finset.mem_univ e⟩
  intro e _
  refine ⟨xOfG (G6.src e), xOfG (G6.dst e), spkLiteG_spoke _ _ _, spkLiteG_spoke _ _ _, ?_⟩
  fin_cases e <;> decide

end DLMST
