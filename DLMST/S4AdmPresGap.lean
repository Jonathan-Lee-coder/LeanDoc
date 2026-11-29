import DLMST.S4SpokeSome

/-!
# 第四百九十六批：`hAdmPres` 的边界——根无孤立点**推不出**子调用无孤立点，但可满足

第四百九十四批的 `theorem_4_1_driver_levelCounts` 面上留着最后一个「无孤立点」建模输入
`hAdmPres`：每个子调用的顶点集 `kidV i` 在其边集 `kidE i` 上没有孤立点。本批机检它的两侧：

* **不可推出**（`hAdmPres_not_derivable`）：在 `CallOut.ofClass` 模型里 `kidV i ≡ P'`（各子调用
  **共享**门户集，`Procedure.lean` 的 `kidV := fun _ => P'`），而 `kidE i = E₀.filter (cls · = some i)`
  可以全空。构造：八顶点九边图 `Gadm8`（路 `0—…—7` 加两条弦 `7:(0,1)`、`8:(1,2)`），取
  `F = {0,1}`、`E₀ = P = univ`、`P' = {0,2}`、`cls ≡ none`。于是根 `Adm univ univ` 成立，
  而每个子调用是 `Adm {0,2} ∅`——**假**。
* **可满足**（`hAdmPres_satisfiable`）：同一 `Gadm8`，`cls` 把两条**被 `F` 支持**的弦 `7, 8`
  分给唯一子调用，得 `kidE 0 = {7,8}`、`kidV 0 = {0,2}`，而 `Adm {0,2} {7,8}` 机检成立。

**为什么它推不出来（数学原因）**：`kidV` 是共享门户集（论文 §3.1 的 `2nt/r` 门户预算
`4·#ι·|P'| ≤ |P|`），子调用的输入是 `F` 支持但不在 `F` 里的边；一条弦的端点是门户的*某两个*，
不保证覆盖 `P'` 的**每个**顶点——`Gadm8` 的反例正是 `P' = {0,2}` 里没有子边可覆盖的顶点。
把 `kidV` 改成逐子调用的端点在模型中不可行：`hshrink`（`4·Σ|kidV| ≤ |P|`）依赖门户的
四倍收缩，顶点衰减是门户给的。

**诚实边界**：①本批只判 `hAdmPres` 的*可推出性*与*可满足性*，不改 `ofClass` 模型；②
`hAdmPres` 在逐实例层面仍是**输入**（调用者应保证子调用无孤立点，论文 Algorithm 2 每次调用
都先删孤立点；删孤立点这一步本身未在此模型化）；③义务 4 不动。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## 1. 八顶点九边实例 `Gadm8` -/

/-- 路 `0—1—…—7`（边 `0..6`）加两条弦 `7:(0,1)`、`8:(1,2)`，权重全 `0`。 -/
def Gadm8 : WGraph (Fin 8) (Fin 9) where
  endpoints : Fin 9 → Fin 8 × Fin 8
    | 0 => (0, 1)
    | 1 => (1, 2)
    | 2 => (2, 3)
    | 3 => (3, 4)
    | 4 => (4, 5)
    | 5 => (5, 6)
    | 6 => (6, 7)
    | 7 => (0, 1)
    | 8 => (1, 2)
  weight _ := 0

/-! ## 2. `Adm` 的三个具体事实 -/

/-- **根无孤立点**：`univ` 上的全顶点集在全边集上无孤立点。 -/
theorem Adm_G8_univ : Adm Gadm8 (Finset.univ) (Finset.univ) := by
  intro v _
  fin_cases v
  · exact ⟨⟨0, by norm_num⟩, Finset.mem_univ _, by decide⟩
  · exact ⟨⟨0, by norm_num⟩, Finset.mem_univ _, by decide⟩
  · exact ⟨⟨1, by norm_num⟩, Finset.mem_univ _, by decide⟩
  · exact ⟨⟨2, by norm_num⟩, Finset.mem_univ _, by decide⟩
  · exact ⟨⟨3, by norm_num⟩, Finset.mem_univ _, by decide⟩
  · exact ⟨⟨4, by norm_num⟩, Finset.mem_univ _, by decide⟩
  · exact ⟨⟨5, by norm_num⟩, Finset.mem_univ _, by decide⟩
  · exact ⟨⟨6, by norm_num⟩, Finset.mem_univ _, by decide⟩

/-- **空边集上无孤立点必假**（只要 `P` 非空）：`∃ e ∈ ∅` 不可能。 -/
theorem not_Adm_G8_empty : ¬ Adm Gadm8 ({0,2} : Finset (Fin 8)) ∅ := by
  intro h
  obtain ⟨e, he, -⟩ := h 0 (by simp)
  exact Finset.notMem_empty e he

/-- **两条弦覆盖门户集**：`Adm {0,2} {7,8}`——`0` 由弦 `7` 覆盖、`2` 由弦 `8` 覆盖。 -/
theorem Adm_G8_pair : Adm Gadm8 ({0,2} : Finset (Fin 8)) ({7,8} : Finset (Fin 9)) := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨7, by simp, by decide⟩
  · exact ⟨8, by simp, by decide⟩

/-! ## 3. `F = {0,1}` 是森林，两条弦被它支持 -/

/-- **两条路前缀边构成森林**：`{0,1}`（边 `0:(0,1)`、`1:(1,2)`）。 -/
theorem forest_G8_pair : IsForest Gadm8 ({0,1} : Finset (Fin 9)) := by
  have h0 : IsForest Gadm8 (insert (0 : Fin 9) ∅) := by
    refine IsForest.insert IsForest.empty ?_ ?_
    · decide
    · intro hc
      have h' : (0 : Fin 8) = 1 := conn_empty_eq hc
      exact absurd h' (by decide)
  have h1 : IsForest Gadm8 (insert (1 : Fin 9) (insert (0 : Fin 9) ∅)) := by
    refine IsForest.insert h0 ?_ ?_
    · decide
    · intro hc
      have hc' := (conn_iff_mem_of_closed (G := Gadm8) (F := insert (0 : Fin 9) ∅)
        (S := ({0,1} : Finset (Fin 8))) (by
          intro e he
          rw [Finset.mem_insert] at he
          rcases he with he | he
          · subst he
            simp only [Finset.mem_insert, Finset.mem_singleton]
            decide
          · exact absurd he (Finset.notMem_empty e)) hc)
      have hs : Gadm8.src (1 : Fin 9) ∈ ({0,1} : Finset (Fin 8)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        decide
      have hd : Gadm8.dst (1 : Fin 9) ∉ ({0,1} : Finset (Fin 8)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        decide
      exact hd (hc'.mp hs)
  have hEq : ({0,1} : Finset (Fin 9)) = insert (1 : Fin 9) (insert (0 : Fin 9) ∅) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hEq]
  exact h1

/-- 弦 `7:(0,1)` 被 `{0,1}` 支持（`0` 与 `1` 由边 `0` 连通）。 -/
theorem supported_G8_seven : supported Gadm8 ({0,1} : Finset (Fin 9)) 7 := by
  have hf : ({0,1} : Finset (Fin 9)).filter (fun g => Gadm8.weight g ≤ Gadm8.weight (7 : Fin 9)) =
      ({0,1} : Finset (Fin 9)) := by
    refine Finset.filter_true_of_mem (fun g _ => ?_)
    show Gadm8.weight g ≤ Gadm8.weight (7 : Fin 9)
    simp [Gadm8]
  rw [supported, hf]
  exact Conn.step (0 : Fin 9) (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    decide)

/-- 弦 `8:(1,2)` 被 `{0,1}` 支持（`1` 与 `2` 由边 `1` 连通）。 -/
theorem supported_G8_eight : supported Gadm8 ({0,1} : Finset (Fin 9)) 8 := by
  have hf : ({0,1} : Finset (Fin 9)).filter (fun g => Gadm8.weight g ≤ Gadm8.weight (8 : Fin 9)) =
      ({0,1} : Finset (Fin 9)) := by
    refine Finset.filter_true_of_mem (fun g _ => ?_)
    show Gadm8.weight g ≤ Gadm8.weight (8 : Fin 9)
    simp [Gadm8]
  rw [supported, hf]
  exact Conn.step (1 : Fin 9) (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    decide)

/-! ## 4. 反例：根无孤立点，子调用却无覆盖 -/

/-- **`hAdmPres` 不可由根的无孤立点推出**：存在 `CallOut`，其根无孤立点，但有子调用
`Adm (kidV i) (kidE i)` 为假（其 `kidE ≡ ∅` 而 `kidV ≡ {0,2}`）。 -/
theorem hAdmPres_not_derivable :
    ∃ O : CallOut Gadm8 (Fin 1),
      Adm Gadm8 O.P O.E₀ ∧ ¬ ∀ i, Adm Gadm8 (O.kidV i) (O.kidE i) := by
  let O : CallOut Gadm8 (Fin 1) :=
    CallOut.ofClass (P := (Finset.univ : Finset (Fin 8))) (E₀ := (Finset.univ : Finset (Fin 9)))
      (F := ({0,1} : Finset (Fin 9))) (P' := ({0,2} : Finset (Fin 8)))
      (cls := fun _ => none) (Finset.subset_univ _) forest_G8_pair (by simp)
      (Finset.subset_univ _) (by simp)
      (fun e _ i hcls => absurd hcls (by simp))
  have hk : O.kidE (0 : Fin 1) = ∅ := by
    show (Finset.univ : Finset (Fin 9)).filter
      (fun e => (none : Option (Fin 1)) = some 0) = ∅
    exact Finset.filter_false_of_mem (fun e _ h => by simp at h)
  refine ⟨O, Adm_G8_univ, ?_⟩
  intro h
  refine not_Adm_G8_empty ?_
  have h0 := h 0
  rwa [hk] at h0

/-! ## 5. 可满足：子调用共享门户集且恰被两条弦覆盖 -/

/-- 分类：两条弦 `7,8` 进唯一子调用，其余边不进（`none`）。 -/
def clsW : Fin 9 → Option (Fin 1) := fun e => if e = 7 ∨ e = 8 then some 0 else none

/-- `clsW` 的过滤恰是两条弦。 -/
theorem kidE_clsW :
    (Finset.univ : Finset (Fin 9)).filter (fun e => clsW e = some (0 : Fin 1)) =
      ({7,8} : Finset (Fin 9)) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  fin_cases e <;> simp [clsW]

/-- **`hAdmPres` 可满足**：`kidE 0 = {7,8}`、`kidV 0 = {0,2}`，且 `Adm {0,2} {7,8}` 成立——
根与子调用同时无孤立点。 -/
theorem hAdmPres_satisfiable :
    ∃ O : CallOut Gadm8 (Fin 1),
      Adm Gadm8 O.P O.E₀ ∧ (∀ i, Adm Gadm8 (O.kidV i) (O.kidE i)) ∧
        O.kidE 0 = ({7,8} : Finset (Fin 9)) := by
  let O : CallOut Gadm8 (Fin 1) :=
    CallOut.ofClass (P := (Finset.univ : Finset (Fin 8))) (E₀ := (Finset.univ : Finset (Fin 9)))
      (F := ({0,1} : Finset (Fin 9))) (P' := ({0,2} : Finset (Fin 8)))
      (cls := clsW) (Finset.subset_univ _) forest_G8_pair (by simp)
      (Finset.subset_univ _) (by simp)
      (fun e _ i hcls => by
        fin_cases i
        by_cases h78 : e = 7 ∨ e = 8
        · rcases h78 with rfl | rfl
          · exact ⟨by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              decide,
              fun hm => (mem_unsupp.mp hm) supported_G8_seven⟩
          · exact ⟨by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              decide,
              fun hm => (mem_unsupp.mp hm) supported_G8_eight⟩
        · exfalso
          have hnone : clsW e = (none : Option (Fin 1)) := by
            simp [clsW, h78]
          rw [hnone] at hcls
          exact absurd hcls (by simp))
  have hk : O.kidE (0 : Fin 1) = ({7,8} : Finset (Fin 9)) := by
    show (Finset.univ : Finset (Fin 9)).filter (fun e => clsW e = some (0 : Fin 1)) = {7,8}
    exact kidE_clsW
  refine ⟨O, Adm_G8_univ, ?_, hk⟩
  intro i
  fin_cases i
  show Adm Gadm8 (O.kidV (0 : Fin 1)) (O.kidE (0 : Fin 1))
  rw [hk]
  exact Adm_G8_pair

end DLMST
