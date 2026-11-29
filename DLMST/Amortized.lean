import DLMST.FindSeq

/-!
# 第三百七十二批：B2 的势能函数分摊（Amortized）

第 371 批只沿列表求和（每点一次）。本批做**真正的势能论证**（`Φ(U) = Σ_v 查找代价(v)`）：

* `findCW_work_of_root`：根的一次查询恰 1 次测试；
* **`compress_work_le`**：压缩**不增加任何点**的查询代价（`(U.compress x).findCW y).2 ≤
  `(U.findCW y).2`——路径要么绕开 `x`，要么提前落在根）；
* `totalWork U := Σ_v (findCW v).2`；
* **`findCW_work_add_totalWork_compress`**：`work(x) + Φ(compress x) ≤ Φ(U) + 2`
  （势能一次压缩至多「少花 `work − 2`」）；证明用 `Finset.add_sum_erase` 分拆单点；
* `costFold U l`：按列表逐步压缩、每步计当时代价的**真实序列代价**；
* **`costFold_le`**：`costFold U l ≤ 2|`l`| + Φ(U)`（`l` 归纳 + 势能不等式）——
  这就是「每次压缩分摊 ≤ 2、初始势能一次性付清」的抽象层形式；
* **`totalWork_UFofTree_le`**：树产生状态 `Φ ≤ |V|·(log₂ sz + 1)`；
  **`costFold_UFofTree_le`**：序列总代价 `≤ 2|`l`| + |V|·(log₂ sz + 1)`；
* 实例：`U3` 的 `costFold [0,0,0] = 7`、`Φ = 6`；`demoTree` 的 `[0,0,0,0] = 9`。

**边界（诚实）**：这是**压缩操作**的分摊（每次 ≤ 2 + 一次性 `Φ₀`），`Φ₀` 在树状态上 `O(n log n)`；
**普通（不压缩）查询的重复查询**仍按单次 `log₂` 计（没有压缩势能可借）；逆 Ackermann 的
`union`＋`find` 混合序列仍未写；无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

set_option linter.unusedSectionVars false

namespace UF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `min a ·` 对第二个参数的单调性（Nat）。 -/
theorem min_le_min_same_left {a b c : ℕ} (h : b ≤ c) : min a b ≤ min a c := by
  rcases Nat.le_total a b with hab | hba
  · have hac : a ≤ c := le_trans hab h
    rw [min_eq_left hab, min_eq_left hac]
  · rw [min_eq_right hba]
    rcases Nat.le_total a c with hac | hca
    · rw [min_eq_left hac]
      exact hba
    · rw [min_eq_right hca]
      exact h

/-- 根的一次查询恰 1 次测试。 -/
theorem findCW_work_of_root (U : UF V) {x : V} (hx : U.par x = x) :
    (U.findCW x).2 = 1 := by
  show (U.findNatW (Fintype.card V) x).2 = 1
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  cases h : Fintype.card V with
  | zero => omega
  | succ m => simp [UF.findNatW, hx]

/-- **压缩不增加任何点的查询代价**（无环时）。 -/
theorem compress_work_le (U : UF V) (hac : U.Acyclic) (x y : V) :
    ((U.compress x).findCW y).2 ≤ (U.findCW y).2 := by
  by_cases hx : U.par x = x
  · have hc : U.compress x = U := compress_of_root U hx
    rw [hc]
  · -- 时间账：`U` 侧首个不动点在第 `k` 步
    obtain ⟨k, hk, hval, hfirst, -⟩ := findNat_eq_anc_first U (Fintype.card V) y
    have hfixk : U.par (U.anc k y) = U.anc k y := by
      rw [← hval]
      exact U.findC_fix hac y
    have hworkU : (U.findCW y).2 = min (Fintype.card V) (k + 1) := by
      show (U.findNatW (Fintype.card V) y).2 = _
      rw [UF.findNatW_eq U k y hfirst hfixk (Fintype.card V)]
    rw [hworkU]
    have hrootfix : U.par (U.findC x) = U.findC x := U.findC_fix hac x
    have hrne : U.findC x ≠ x := findC_ne_self U hac x hx
    have hrootfix' : (U.compress x).par (U.findC x) = U.findC x := by
      rw [compress_par_of_ne U x hrne]
      exact hrootfix
    by_cases hhit : ∃ i, U.anc i y = x
    · -- 路径命中 `x`：`U'` 的首个不动点在第 `i₀ + 1` 步
      let P : ℕ → Prop := fun i => U.anc i y = x
      have hexP : ∃ i, P i := hhit
      have hi₀ : U.anc (Nat.find hexP) y = x := Nat.find_spec hexP
      have hmin : ∀ j < Nat.find hexP, U.anc j y ≠ x := fun j hj => Nat.find_min hexP hj
      have hik : Nat.find hexP < k := by
        by_contra hle
        push Not at hle
        have hanc : U.anc (Nat.find hexP) y = U.anc k y := by
          conv_lhs => rw [← Nat.add_sub_of_le hle]
          rw [anc_add]
          exact anc_of_fix U hfixk (Nat.find hexP - k)
        apply hx
        rw [← hi₀, hanc]
        exact hfixk
      -- 命中之前两条路径重合
      have hshadow : ∀ j, j ≤ Nat.find hexP → (U.compress x).anc j y = U.anc j y := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hne : U.anc j y ≠ x := hmin j (by omega)
          rw [anc_succ, hprev, compress_par_of_ne U x hne]
          rfl
      have hU'i₀ : (U.compress x).anc (Nat.find hexP) y = x := by
        rw [hshadow (Nat.find hexP) le_rfl]
        exact hi₀
      have hU'1 : (U.compress x).anc (Nat.find hexP + 1) y = U.findC x := by
        show (U.compress x).par ((U.compress x).anc (Nat.find hexP) y) = U.findC x
        rw [hU'i₀, compress_par_self U x hx]
      have hfix' : (U.compress x).par ((U.compress x).anc (Nat.find hexP + 1) y)
          = (U.compress x).anc (Nat.find hexP + 1) y := by
        rw [hU'1]
        exact hrootfix'
      have hfirst' : ∀ j, j < Nat.find hexP + 1 →
          (U.compress x).par ((U.compress x).anc j y) ≠ (U.compress x).anc j y := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · rw [hshadow j (by omega), compress_par_of_ne U x (hmin j hlt)]
          exact hfirst j (by omega)
        · subst heq
          rw [hU'i₀, compress_par_self U x hx]
          exact hrne
      have hworkU' : ((U.compress x).findCW y).2
          = min (Fintype.card V) (Nat.find hexP + 2) := by
        show ((U.compress x).findNatW (Fintype.card V) y).2 = _
        rw [UF.findNatW_eq (U.compress x) (Nat.find hexP + 1) y hfirst' hfix' (Fintype.card V)]
      rw [hworkU']
      exact min_le_min_same_left (by omega)
    · -- 路径不命中 `x`：两条路径全程重合
      have hno : ∀ j, U.anc j y ≠ x := fun j he => hhit ⟨j, he⟩
      have hshadow : ∀ j, j ≤ k → (U.compress x).anc j y = U.anc j y := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          rw [anc_succ, hprev, compress_par_of_ne U x (hno j)]
          rfl
      have hfix' : (U.compress x).par ((U.compress x).anc k y)
          = (U.compress x).anc k y := by
        rw [hshadow k le_rfl, compress_par_of_ne U x (hno k)]
        exact hfixk
      have hfirst' : ∀ j, j < k →
          (U.compress x).par ((U.compress x).anc j y) ≠ (U.compress x).anc j y := by
        intro j hj
        rw [hshadow j (by omega), compress_par_of_ne U x (hno j)]
        exact hfirst j hj
      have hworkU' : ((U.compress x).findCW y).2
          = min (Fintype.card V) (k + 1) := by
        show ((U.compress x).findNatW (Fintype.card V) y).2 = _
        rw [UF.findNatW_eq (U.compress x) k y hfirst' hfix' (Fintype.card V)]
      rw [hworkU']

/-- 总势能：所有顶点单次查询代价之和。 -/
noncomputable def totalWork (U : UF V) : ℕ :=
  Finset.univ.sum (fun v => (U.findCW v).2)

/-- **势能不等式**：一次压缩的代价 + 压缩后势能 ≤ 原势能 + 2。 -/
theorem findCW_work_add_totalWork_compress (U : UF V) (hac : U.Acyclic) (x : V) :
    (U.findCW x).2 + (U.compress x).totalWork ≤ U.totalWork + 2 := by
  have hmem : x ∈ (Finset.univ : Finset V) := Finset.mem_univ x
  have hsplit : (U.compress x).totalWork
      = ((U.compress x).findCW x).2
        + (Finset.univ.erase x).sum (fun v => ((U.compress x).findCW v).2) := by
    unfold totalWork
    rw [Finset.add_sum_erase (Finset.univ : Finset V) (fun v => ((U.compress x).findCW v).2) hmem]
  have hsplitU : U.totalWork
      = (U.findCW x).2 + (Finset.univ.erase x).sum (fun v => (U.findCW v).2) := by
    unfold totalWork
    rw [Finset.add_sum_erase (Finset.univ : Finset V) (fun v => (U.findCW v).2) hmem]
  have herase : (Finset.univ.erase x).sum (fun v => ((U.compress x).findCW v).2)
      ≤ (Finset.univ.erase x).sum (fun v => (U.findCW v).2) :=
    Finset.sum_le_sum (fun v _ => compress_work_le U hac x v)
  have hx2 : ((U.compress x).findCW x).2 ≤ 2 := compress_find_work U hac x
  omega

/-- 按列表逐步压缩、每步以**当时**状态计价的真实序列代价。 -/
noncomputable def costFold (U : UF V) : List V → ℕ
  | [] => 0
  | v :: t => (U.findCW v).2 + costFold (U.compress v) t

/-- **序列总代价 ≤ 2|`l`| + Φ(U)**。 -/
theorem costFold_le (U : UF V) (hac : U.Acyclic) (l : List V) :
    U.costFold l ≤ 2 * l.length + U.totalWork := by
  induction l generalizing U with
  | nil => simp [costFold]
  | cons v t ih =>
    have hac' : (U.compress v).Acyclic := compress_acyclic U hac v
    have ih' := ih (U.compress v) hac'
    have hkey := findCW_work_add_totalWork_compress U hac v
    show (U.findCW v).2 + (U.compress v).costFold t ≤ 2 * (List.length (v :: t)) + U.totalWork
    simp only [List.length_cons]
    omega

end UF

namespace UBS

namespace T

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 树产生状态的势能 `≤ |V|·(log₂ sz + 1)`。 -/
theorem totalWork_UFofTree_le (t : T V) (hdis : disj t) (hb : Bal t) :
    (UFofTree t hdis).totalWork ≤ Fintype.card V * (Nat.log2 (sz t) + 1) := by
  have h : ∀ v ∈ (Finset.univ : Finset V),
      ((UFofTree t hdis).findCW v).2 ≤ Nat.log2 (sz t) + 1 := by
    intro v _
    by_cases hm : memT t v = true
    · exact findCW_work_le_log2 t hdis hb v hm
    · have hf : memT t v = false := by
        cases h' : memT t v with
        | true => exact absurd h' hm
        | false => rfl
      have hpar : (UFofTree t hdis).par v = v := parOf_notmem t v hf
      have hone := UF.findCW_work_of_root (UFofTree t hdis) hpar
      omega
  calc (UFofTree t hdis).totalWork
      ≤ (Finset.univ : Finset V).sum (fun _ => Nat.log2 (sz t) + 1) := by
        unfold UF.totalWork
        exact Finset.sum_le_sum h
    _ = Fintype.card V * (Nat.log2 (sz t) + 1) := by
        rw [Finset.sum_const, Finset.card_univ]
        simp

/-- **树状态上的序列总代价**：`≤ 2|`l`| + |V|·(log₂ sz + 1)`。 -/
theorem costFold_UFofTree_le (t : T V) (hdis : disj t) (hb : Bal t) (l : List V) :
    (UFofTree t hdis).costFold l
      ≤ 2 * l.length + Fintype.card V * (Nat.log2 (sz t) + 1) := by
  have h1 := UF.costFold_le (UFofTree t hdis) (UFofTree_acyclic t hdis) l
  have h2 := totalWork_UFofTree_le t hdis hb
  omega

end T

end UBS

/-! ## 实例 -/

/-- `U3` 全体单次代价 `3 + 2 + 1 = 6`。 -/
theorem U3_totalWork : U3.totalWork = 6 := by decide

/-- `U3` 上重复压缩查询 `0`：`3 + 2 + 2 = 7`。 -/
theorem U3_costFold : U3.costFold [0, 0, 0] = 7 := by decide

/-- 序列代价上界 `7 ≤ 2·3 + 6`。 -/
theorem U3_costFold_le : U3.costFold [0, 0, 0] ≤ 2 * 3 + 6 := by
  have h := UF.costFold_le U3 U3_acyclic [0, 0, 0]
  rw [U3_totalWork] at h
  omega

/-- `demoTree` 全体单次代价 `3 + 2 + 2 + 1 = 8`。 -/
theorem demo_totalWork : (UFofTree UBS.T.demoTree UBS.T.demo_disj).totalWork = 8 := by decide

/-- `demoTree` 上重复查 `0`：`3 + 2 + 2 + 2 = 9`。 -/
theorem demo_costFold :
    (UFofTree UBS.T.demoTree UBS.T.demo_disj).costFold [0, 0, 0, 0] = 9 := by decide

/-- 序列总代价 `≤ 2·4 + 4·(log₂ 4 + 1)`。 -/
theorem demo_costFold_le :
    (UFofTree UBS.T.demoTree UBS.T.demo_disj).costFold [0, 0, 0, 0]
      ≤ 2 * 4 + Fintype.card (Fin 4) * (Nat.log2 (UBS.T.sz UBS.T.demoTree) + 1) :=
  UBS.T.costFold_UFofTree_le UBS.T.demoTree UBS.T.demo_disj UBS.T.demo_bal [0, 0, 0, 0]

end DLMST