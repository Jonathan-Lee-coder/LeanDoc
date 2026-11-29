import DLMST.S4AdmPresGap
import DLMST.CallFromRounds

/-!
# 第四百九十九批：`hendsPres` 的边界——门户几何**推不出**孩子端点闭合，但可满足

第四百九十八批的层级计数面上留着一个几何输入 `hendsPres`：`EndsIn` 实例的每个孩子的
`(kidV, kidE)` 仍端点闭合。它对的是 `(SL d P E₀ hE).roundData.toCall`——而任何 `DriverLite`
的 `roundData` 都是一个 `CallOut.RoundData`（第四百九十八批的 `subchainL_endsIn` 里这正是
`roundData.toCall` 的形状），故本批直接在该层判定两侧：

* **不可推出**（`hendsPres_not_derivable`）：在 `RoundData` → `ofClass` 模型里 `kidV i ≡ P'`
  （各子调用**共享**门户集；`RoundData.toCall` 就是 `ofClass P E₀ F P' cls`），而派发边的端点
  完全不受 `P'` 约束——`ofClass` 对 `cls e = some i` 只要求 `e ∉ F` 且 `e ∉ U(F)`（`hmove`）。
  构造：同一 `Gadm8`（八顶点九边，路加两条弦），`F = {0,1}`、`E₀ = P = univ`、`P' = {0}`、
  每个孩子的输入全边集（`inp ≡ univ`，单子调用故互斥平凡）。于是根 `EndsIn univ univ` 成立，
  而弦 `7:(0,1)` 被派给唯一子调用，其 `kidV = {0}` 不含端点 `1`——孩子**不**端点闭合。
* **可满足**（`hendsPres_satisfiable`）：同一 `Gadm8`，`F = {0,1}`、`P' = {1,2}`、唯一子调用的
  输入只含弦 `8:(1,2)`（门户预算恰紧：`4·1·|P'| = 8 = |P|`）。根 `EndsIn` 成立，唯一子调用
  `EndsIn {1,2} {8}` 成立（`8` 的两端正是 `1,2`），且 `kidE` 非空（含 `8`）、每个孩子的边都在
  `{8}` 里——不存在「空边集空真」的漏洞。

**为什么推不出来（数学原因）**：`kidV` 是**共享**门户集（论文 §3.1 的 `2nt/r` 门户预算
`4·#ι·|P'| ≤ |P|`），子调用的输入是 `F` 支持（或干脆全部）输入边；一条派发边的端点是门户的
**某两个**，不保证落在 `P'` 里。把 `kidV` 改成逐子调用的端点在模型中不可行：`hshrink`
（`4·Σ|kidV| ≤ |P|`）依赖门户的四倍收缩。故 `hendsPres` 与 493 批的 `hlift` 同类，是**门户几何
输入**，只能逐实例假定，不能从模型导出。

**诚实边界**：①本批只判 `hendsPres` 的*可推出性*与*可满足性*，不改 `RoundData`／`ofClass` 模型；
②`hendsPres` 在逐实例层面仍是**输入**（调用者应保证派发边的两端在门户集里——论文 §3.4 的
压缩式递归正是保证这一点的那一步，该步本身未在此模型化）；③义务 4 不动。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 1. 分离集判据：`S` 对 `F` 闭合、`src ∈ S`、`dst ∉ S` ⟹ 不被支持 -/

/-- **分离集判据**：若 `S` 对 `F` 的每条边的两端同进同出（`conn_iff_mem_of_closed` 的闭合性），
且 `e` 的起点在 `S` 里、终点不在，则 `e` 不被 `F` 支持。 -/
theorem not_supported_of_sep {F : Finset E} {S : Finset V} {e : E}
    (hF : ∀ g ∈ F, (G.src g ∈ S ↔ G.dst g ∈ S))
    (hs : G.src e ∈ S) (hd : G.dst e ∉ S) :
    ¬ supported G F e := by
  intro h
  have hF' : ∀ g ∈ F.filter (fun g => G.weight g ≤ G.weight e),
      (G.src g ∈ S ↔ G.dst g ∈ S) :=
    fun g hg => hF g (Finset.mem_filter.mp hg).1
  exact hd ((conn_iff_mem_of_closed hF' h).mp hs)

/-! ## 2. `Gadm8` 上 `F = {0,1}` 的五条不支持事实 -/

/-- 边的两个端点（`Gadm8`）：`0:(0,1)`、`1:(1,2)`、`2:(2,3)`、`3:(3,4)`、`4:(4,5)`、
`5:(5,6)`、`6:(6,7)`、`7:(0,1)`、`8:(1,2)`。 -/
theorem unsupp_G8_two : (2 : Fin 9) ∈ unsupp Gadm8 ({0,1} : Finset (Fin 9)) := by
  rw [mem_unsupp]
  refine not_supported_of_sep (S := ({0,1,2} : Finset (Fin 8))) ?_ ?_ ?_
  · intro g hg
    fin_cases g <;> simp_all <;> decide
  · decide
  · decide

theorem unsupp_G8_three : (3 : Fin 9) ∈ unsupp Gadm8 ({0,1} : Finset (Fin 9)) := by
  rw [mem_unsupp]
  refine not_supported_of_sep (S := ({3} : Finset (Fin 8))) ?_ ?_ ?_
  · intro g hg
    fin_cases g <;> simp_all <;> decide
  · decide
  · decide

theorem unsupp_G8_four : (4 : Fin 9) ∈ unsupp Gadm8 ({0,1} : Finset (Fin 9)) := by
  rw [mem_unsupp]
  refine not_supported_of_sep (S := ({4} : Finset (Fin 8))) ?_ ?_ ?_
  · intro g hg
    fin_cases g <;> simp_all <;> decide
  · decide
  · decide

theorem unsupp_G8_five : (5 : Fin 9) ∈ unsupp Gadm8 ({0,1} : Finset (Fin 9)) := by
  rw [mem_unsupp]
  refine not_supported_of_sep (S := ({5} : Finset (Fin 8))) ?_ ?_ ?_
  · intro g hg
    fin_cases g <;> simp_all <;> decide
  · decide
  · decide

theorem unsupp_G8_six : (6 : Fin 9) ∈ unsupp Gadm8 ({0,1} : Finset (Fin 9)) := by
  rw [mem_unsupp]
  refine not_supported_of_sep (S := ({6} : Finset (Fin 8))) ?_ ?_ ?_
  · intro g hg
    fin_cases g <;> simp_all <;> decide
  · decide
  · decide

/-- `|{0,1}| = 2` 时的并式重写：单轮（`Fin (1^2)`）常量森林的并。 -/
theorem biUnion_G8 :
    (Finset.univ : Finset (Fin (1 ^ 2))).biUnion (fun _ => ({0,1} : Finset (Fin 9)))
      = ({0,1} : Finset (Fin 9)) := by
  ext e
  simp

/-! ## 3. 反例：门户集 `{0}`、全边输入——弦 `7` 的起点在门户、终点不在 -/

/-- **反例的轮数据**：一轮、单子调用，森林 `{0,1}`，门户集 `{0}`，子调用输入全边集。 -/
noncomputable def RD8 : CallOut.RoundData Gadm8 (Finset.univ : Finset (Fin 8))
    (Finset.univ : Finset (Fin 9)) (Fin 1) 1 where
  Fr := fun _ => ({0,1} : Finset (Fin 9))
  inp := fun _ _ => Finset.univ
  P' := {0}
  hsubF := by simp
  hforest := by
    rw [biUnion_G8]
    exact forest_G8_pair
  hFcard := by
    rw [biUnion_G8]
    simp
  hP' := by simp
  hbudget := by
    show 4 * (Fintype.card (Fin (1 ^ 2) × Fin 1) * ({0} : Finset (Fin 8)).card) ≤ 8
    simp
  hcover := by
    intro e _
    exact Or.inr (Or.inr (Or.inr ⟨⟨0, 0⟩, Finset.mem_univ _⟩))
  hdisj := by
    intro a _ b _ hab
    exact absurd (Prod.ext (Fin.ext (by have := a.1.2; have hb := b.1.2; omega))
      (Subsingleton.elim a.2 b.2)) hab

theorem RD8_F : RD8.F = ({0,1} : Finset (Fin 9)) := biUnion_G8

/-- **`hendsPres` 不可由根实例的端点闭合推出**：存在 `RoundData`，根 `EndsIn univ univ` 成立，
但唯一子调用的 `(kidV, kidE)` 不端点闭合（`kidV = {0}`、`kidE ∋ 7:(0,1)`，端点 `1` 在门户外）。 -/
theorem hendsPres_not_derivable :
    ∃ D : CallOut.RoundData Gadm8 (Finset.univ : Finset (Fin 8))
        (Finset.univ : Finset (Fin 9)) (Fin 1) 1,
      EndsIn Gadm8 D.toCall.P D.toCall.E₀ ∧
        ¬ ∀ i, EndsIn Gadm8 (D.toCall.kidV i) (D.toCall.kidE i) := by
  refine ⟨RD8, ?_, ?_⟩
  · intro e _
    exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · intro hall
    have hne : ∃ p : Fin (1 ^ 2) × Fin 1, (7 : Fin 9) ∈ RD8.inp' p :=
      ⟨⟨0, 0⟩, Finset.mem_univ _⟩
    let p0 := Classical.choose hne
    have hchild : RD8.childOf 7 = some p0 := by
      show (if h : ∃ p, (7 : Fin 9) ∈ RD8.inp' p then some (Classical.choose h) else none)
        = some p0
      rw [dite_eq_left hne]
    have h7F : (7 : Fin 9) ∉ RD8.F := by
      rw [RD8_F]
      simp
    have h7U : (7 : Fin 9) ∉ RD8.U := by
      intro h
      exact (mem_unsupp.mp (Finset.mem_inter.mp h).1) (by
        rw [RD8_F]
        exact supported_G8_seven)
    have hcls : RD8.cls 7 = some p0 := by
      show (if (7 : Fin 9) ∈ RD8.F ∨ (7 : Fin 9) ∈ RD8.U then none else RD8.childOf 7)
        = some p0
      rw [ite_eq_right (by rintro (h | h); exacts [h7F h, h7U h]), hchild]
    have h7kid : (7 : Fin 9) ∈ RD8.toCall.kidE p0 := by
      show (7 : Fin 9) ∈ (Finset.univ : Finset (Fin 9)).filter (fun e => RD8.cls e = some p0)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcls⟩
    have hbad := hall p0 7 h7kid
    have hkv : RD8.toCall.kidV p0 = ({0} : Finset (Fin 8)) := rfl
    rw [hkv] at hbad
    have hdst : Gadm8.dst 7 ∈ ({0} : Finset (Fin 8)) := hbad.2
    have h1 : (Gadm8.dst 7 : Fin 8) = 1 := rfl
    rw [h1] at hdst
    simp at hdst

/-! ## 4. 可满足：门户集 `{1,2}`、唯一输入弦 `8:(1,2)`——恰端点闭合 -/

/-- **满足的轮数据**：一轮、单子调用，森林 `{0,1}`，门户集 `{1,2}`（预算恰紧 `8 = 8`），
子调用输入只含弦 `8`。 -/
noncomputable def RD8b : CallOut.RoundData Gadm8 (Finset.univ : Finset (Fin 8))
    (Finset.univ : Finset (Fin 9)) (Fin 1) 1 where
  Fr := fun _ => ({0,1} : Finset (Fin 9))
  inp := fun _ _ => ({8} : Finset (Fin 9))
  P' := {1,2}
  hsubF := by simp
  hforest := by
    rw [biUnion_G8]
    exact forest_G8_pair
  hFcard := by
    rw [biUnion_G8]
    simp
  hP' := by simp
  hbudget := by
    show 4 * (Fintype.card (Fin (1 ^ 2) × Fin 1) * ({1,2} : Finset (Fin 8)).card) ≤ 8
    simp
  hcover := by
    intro e _
    fin_cases e
    · exact Or.inl (by rw [biUnion_G8]; simp)
    · exact Or.inl (by rw [biUnion_G8]; simp)
    · exact Or.inr (Or.inl (by rw [biUnion_G8]; exact unsupp_G8_two))
    · exact Or.inr (Or.inl (by rw [biUnion_G8]; exact unsupp_G8_three))
    · exact Or.inr (Or.inl (by rw [biUnion_G8]; exact unsupp_G8_four))
    · exact Or.inr (Or.inl (by rw [biUnion_G8]; exact unsupp_G8_five))
    · exact Or.inr (Or.inl (by rw [biUnion_G8]; exact unsupp_G8_six))
    · exact Or.inr (Or.inr (Or.inl (by rw [biUnion_G8]; exact supported_G8_seven)))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨0, 0⟩, by simp⟩))
  hdisj := by
    intro a _ b _ hab
    exact absurd (Prod.ext (Fin.ext (by have := a.1.2; have hb := b.1.2; omega))
      (Subsingleton.elim a.2 b.2)) hab

theorem RD8b_F : RD8b.F = ({0,1} : Finset (Fin 9)) := biUnion_G8

/-- `RD8b` 唯一子调用的边全在 `{8}` 里：任何被派发的边都是某个孩子的输入（`childOf_mem`），
而唯一输入是 `{8}`。 -/
theorem RD8b_kidE_sub : ∀ i, RD8b.toCall.kidE i ⊆ ({8} : Finset (Fin 9)) := by
  intro i e he
  have hcl : RD8b.cls e = some i := (Finset.mem_filter.mp he).2
  have hne : ¬(e ∈ RD8b.F ∨ e ∈ RD8b.U) := by
    intro h
    have hnone : RD8b.cls e = none := by
      show (if e ∈ RD8b.F ∨ e ∈ RD8b.U then none else RD8b.childOf e) = none
      rw [ite_eq_left h]
    rw [hnone] at hcl
    exact absurd hcl (by simp)
  have hch : RD8b.childOf e = some i := by
    have h := hcl
    unfold CallOut.RoundData.cls at h
    rw [ite_eq_right hne] at h
    exact h
  exact CallOut.RoundData.childOf_mem RD8b hch

/-- **`hendsPres` 可满足**：根 `EndsIn univ univ`、唯一子调用 `EndsIn {1,2} {8}`，且子边非空
（`kidE` 含弦 `8`）——不是空边集上的空真。 -/
theorem hendsPres_satisfiable :
    ∃ D : CallOut.RoundData Gadm8 (Finset.univ : Finset (Fin 8))
        (Finset.univ : Finset (Fin 9)) (Fin 1) 1,
      EndsIn Gadm8 D.toCall.P D.toCall.E₀ ∧
        (∀ i, EndsIn Gadm8 (D.toCall.kidV i) (D.toCall.kidE i)) ∧
          (∀ i, D.toCall.kidE i ⊆ ({8} : Finset (Fin 9))) ∧
            (∃ i, (8 : Fin 9) ∈ D.toCall.kidE i) := by
  refine ⟨RD8b, ?_, ?_, RD8b_kidE_sub, ?_⟩
  · intro e _
    exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · intro i e he
    have he8 : e ∈ ({8} : Finset (Fin 9)) := RD8b_kidE_sub i he
    have heq : e = 8 := Finset.mem_singleton.mp he8
    have hkv : RD8b.toCall.kidV i = ({1,2} : Finset (Fin 8)) := rfl
    rw [heq, hkv]
    exact ⟨by decide, by decide⟩
  · have hne : ∃ p : Fin (1 ^ 2) × Fin 1, (8 : Fin 9) ∈ RD8b.inp' p :=
      ⟨⟨0, 0⟩, by show (8 : Fin 9) ∈ ({8} : Finset (Fin 9)); simp⟩
    refine ⟨Classical.choose hne, ?_⟩
    have hchild : RD8b.childOf 8 = some (Classical.choose hne) := by
      show (if h : ∃ p, (8 : Fin 9) ∈ RD8b.inp' p then some (Classical.choose h) else none)
        = some (Classical.choose hne)
      rw [dite_eq_left hne]
    have h8F : (8 : Fin 9) ∉ RD8b.F := by
      rw [RD8b_F]
      simp
    have h8U : (8 : Fin 9) ∉ RD8b.U := by
      intro h
      exact (mem_unsupp.mp (Finset.mem_inter.mp h).1) (by
        rw [RD8b_F]
        exact supported_G8_eight)
    have hcls : RD8b.cls 8 = some (Classical.choose hne) := by
      show (if (8 : Fin 9) ∈ RD8b.F ∨ (8 : Fin 9) ∈ RD8b.U then none else RD8b.childOf 8)
        = some (Classical.choose hne)
      rw [ite_eq_right (by rintro (h | h); exacts [h8F h, h8U h]), hchild]
    show (8 : Fin 9) ∈ (Finset.univ : Finset (Fin 9)).filter
      (fun e => RD8b.cls e = some (Classical.choose hne))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcls⟩

end DLMST
