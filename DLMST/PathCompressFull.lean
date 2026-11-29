import DLMST.PathCompress

/-!
# 第三百六十七批：B2 的路径压缩（整条链）——全链节点都 ≤ 2 次查找（PathCompressFull）

第 366 批只压缩 `x` 一点。本批把 `x` 到根的**整条链**上的每个点都挂到根：

* `foldC U l`：按表逐个压缩；
* `foldC_findC`／`foldC_acyclic`：折叠保持全部查询结果与无环；
* `compress_par_eq_findC`／`foldC_par_fixed`／**`foldC_par_mem`**：表里任一点 `u`
  经折叠后父指针恰为 `U.findC u`（关键：压缩别的点不动它，压缩它自己把父指针设成
  当时的根，而根全程不变）；
* **`findC_anc`**：同一条链上任一点出发的 `findC` 都相同（两个根经 `fix_unique` 认同）；
* **`compressPath U x`**：把 `x` 的整条祖先链（含根）各点压缩到根；
* **`compressPath_findC`**（全图查询不变）、**`compressPath_acyclic`**、
  **`compressPath_par`**（链上任一点直指根）、**`compressPath_root`**、
  **`compressPath_find_work : ((compressPath U x).findCW (anc i x)).2 ≤ 2`**
  （链上**每个**点压缩后至多 2 次测试）；
* `U3` 实例：压缩后 `par 0 = par 1 = 2`，`findCW 0 = (2, 2)`、`findCW 1 = (2, 2)`、
  `findCW 2 = (2, 1)`。

**边界（诚实）**：整条链压缩（比第 366 批强），但**分摊分析（逆 Ackermann/近线性）仍未写**
（本批给的是压缩后的一次性上界，不是序列总代价）；仍是抽象 `UF` 模型（无 RAM 计时）；
义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

set_option linter.unusedSectionVars false

namespace UF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 已经是根时压缩是恒等。 -/
theorem compress_of_root (U : UF V) {x : V} (h : U.par x = x) : U.compress x = U := by
  unfold compress
  rw [dite_eq_left h]

/-- 压缩后 `x` 的父指针就是它自己的 `findC`。 -/
theorem compress_par_eq_findC (U : UF V) (hac : U.Acyclic) (x : V) :
    (U.compress x).par x = (U.compress x).findC x := by
  by_cases hx : U.par x = x
  · rw [compress_of_root U hx, hx, U.findC_of_root hx]
  · rw [compress_par_self U x hx, compress_findC_eq U hac x x]

/-- 按表逐个压缩。 -/
noncomputable def foldC (U : UF V) (l : List V) : UF V :=
  l.foldl (fun U' v => U'.compress v) U

@[simp] theorem foldC_nil (U : UF V) : U.foldC [] = U := rfl

theorem foldC_cons (U : UF V) (v : V) (t : List V) :
    U.foldC (v :: t) = (U.compress v).foldC t := rfl

/-- 折叠保持全部查询结果。 -/
theorem foldC_findC (U : UF V) (hac : U.Acyclic) (l : List V) (y : V) :
    (U.foldC l).findC y = U.findC y := by
  induction l generalizing U with
  | nil => rfl
  | cons v t ih =>
    rw [foldC_cons]
    rw [ih (U.compress v) (compress_acyclic U hac v)]
    exact compress_findC_eq U hac v y

/-- 折叠保持无环。 -/
theorem foldC_acyclic (U : UF V) (hac : U.Acyclic) (l : List V) : (U.foldC l).Acyclic := by
  induction l generalizing U with
  | nil => exact hac
  | cons v t ih =>
    rw [foldC_cons]
    exact ih (U.compress v) (compress_acyclic U hac v)

/-- 父指针已是根的 `v`，经任意折叠仍保持。 -/
theorem foldC_par_fixed (U : UF V) (hac : U.Acyclic) (l : List V) {v : V}
    (hv : U.par v = U.findC v) : (U.foldC l).par v = U.findC v := by
  induction l generalizing U with
  | nil => exact hv
  | cons w t ih =>
    rw [foldC_cons]
    have hac' : (U.compress w).Acyclic := compress_acyclic U hac w
    have hv' : (U.compress w).par v = (U.compress w).findC v := by
      by_cases hwv : w = v
      · subst w
        exact compress_par_eq_findC U hac v
      · rw [compress_par_of_ne U w (Ne.symm hwv), hv, compress_findC_eq U hac w v]
    rw [ih (U.compress w) hac' hv']
    exact compress_findC_eq U hac w v

/-- **表里任一点经折叠都直指它原来的根**。 -/
theorem foldC_par_mem (U : UF V) (hac : U.Acyclic) (l : List V) {u : V} (hu : u ∈ l) :
    (U.foldC l).par u = U.findC u := by
  induction l generalizing U with
  | nil => cases hu
  | cons v t ih =>
    rw [foldC_cons]
    have hac' : (U.compress v).Acyclic := compress_acyclic U hac v
    by_cases huv : u = v
    · subst u
      rw [foldC_par_fixed (U.compress v) hac' t (compress_par_eq_findC U hac v)]
      exact compress_findC_eq U hac v v
    · have hu' : u ∈ t := by
        rcases List.mem_cons.mp hu with h | h
        · exact absurd h huv
        · exact h
      rw [ih (U.compress v) hac' hu']
      exact compress_findC_eq U hac v u

/-- **同链 `findC` 一致**：`anc i x` 出发的根与 `x` 的根相同。 -/
theorem findC_anc (U : UF V) (hac : U.Acyclic) (x : V) (i : ℕ) :
    U.findC (U.anc i x) = U.findC x := by
  obtain ⟨k₁, -, hv₁, -, -⟩ := U.findNat_eq_anc_first (Fintype.card V) x
  obtain ⟨k₂, -, hv₂, -, -⟩ := U.findNat_eq_anc_first (Fintype.card V) (U.anc i x)
  have h₁ : U.anc k₁ x = U.findC x := hv₁.symm
  have h₂ : U.anc (i + k₂) x = U.findC (U.anc i x) := by
    rw [anc_add]
    exact hv₂.symm
  exact (U.fix_unique h₁ (U.findC_fix hac x) h₂ (U.findC_fix hac (U.anc i x))).symm

/-- 把 `x` 的整条祖先链（含根）各点压缩到根。 -/
noncomputable def compressPath (U : UF V) (x : V) : UF V :=
  U.foldC ((List.range (Fintype.card V + 1)).map (fun i => U.anc i x))

/-- 链上前 `|V| + 1` 代的任一代都在节点表里。 -/
theorem anc_mem_pathNodes (U : UF V) (x : V) {i : ℕ} (hi : i ≤ Fintype.card V) :
    U.anc i x ∈ (List.range (Fintype.card V + 1)).map (fun i => U.anc i x) :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩

/-- 整链压缩保持全部查询结果。 -/
theorem compressPath_findC (U : UF V) (hac : U.Acyclic) (x y : V) :
    (U.compressPath x).findC y = U.findC y := by
  unfold compressPath
  exact foldC_findC U hac _ y

/-- 整链压缩保持无环。 -/
theorem compressPath_acyclic (U : UF V) (hac : U.Acyclic) (x : V) :
    (U.compressPath x).Acyclic := by
  unfold compressPath
  exact foldC_acyclic U hac _

/-- 整链压缩后，链上任一点（`i ≤ |V|`）直指根。 -/
theorem compressPath_par (U : UF V) (hac : U.Acyclic) (x : V) {i : ℕ}
    (hi : i ≤ Fintype.card V) :
    (U.compressPath x).par (U.anc i x) = U.findC x := by
  unfold compressPath
  rw [foldC_par_mem U hac _ (anc_mem_pathNodes U x hi), findC_anc U hac x i]

/-- 整链压缩后根仍是根。 -/
theorem compressPath_root (U : UF V) (hac : U.Acyclic) (x : V) :
    (U.compressPath x).par (U.findC x) = U.findC x := by
  obtain ⟨k, hk, hv, -, -⟩ := U.findNat_eq_anc_first (Fintype.card V) x
  have hmem : U.findC x ∈ (List.range (Fintype.card V + 1)).map (fun i => U.anc i x) := by
    refine List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), ?_⟩
    exact hv.symm
  unfold compressPath
  rw [foldC_par_mem U hac _ hmem]
  exact U.findC_of_root (U.findC_fix hac x)

/-- 父指针已到根且不在根时，`≥ 2` 步燃料的查找恰为 `(根, 2)`。 -/
theorem findNatW_two (U : UF V) {v r : V} (h1 : U.par v = r) (h2 : U.par r = r)
    (hne : v ≠ r) : ∀ n, 2 ≤ n → U.findNatW n v = (r, 2) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hnv : U.par v ≠ v := by
    rw [h1]
    exact fun h => hne h.symm
  have hr : U.findNatW (m + 1) r = (r, 1) := by
    cases m with
    | zero => simp [UF.findNatW, h2]
    | succ m' => simp [UF.findNatW, h2]
  have hstep : U.findNatW (m + 2) v
      = ((U.findNatW (m + 1) r).1, 1 + (U.findNatW (m + 1) r).2) := by
    change (if U.par v = v then (v, 1)
      else ((U.findNatW (m + 1) (U.par v)).1, 1 + (U.findNatW (m + 1) (U.par v)).2))
      = ((U.findNatW (m + 1) r).1, 1 + (U.findNatW (m + 1) r).2)
    rw [ite_eq_right hnv, h1]
  rw [hstep, hr]
  simp

/-- **整链压缩后，链上每一点至多 2 次测试**。 -/
theorem compressPath_find_work (U : UF V) (hac : U.Acyclic) (x : V) {i : ℕ}
    (hi : i ≤ Fintype.card V) :
    ((U.compressPath x).findCW (U.anc i x)).2 ≤ 2 := by
  have hpar := compressPath_par U hac x hi
  have hroot := compressPath_root U hac x
  show ((U.compressPath x).findNatW (Fintype.card V) (U.anc i x)).2 ≤ 2
  by_cases hxr : U.anc i x = U.findC x
  · rw [hxr]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
    rw [hm]
    simp [UF.findNatW, hroot]
  · have h2 : 2 ≤ Fintype.card V := by
      have hinj : Function.Injective
          (fun b : Bool => if b then U.findC x else U.anc i x) := by
        intro a b hab
        cases a <;> cases b <;> simp_all
      have hle := Fintype.card_le_of_injective
        (fun b : Bool => if b then U.findC x else U.anc i x) hinj
      simpa using hle
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 2 := ⟨Fintype.card V - 2, by omega⟩
    have hval : (U.compressPath x).findNatW (Fintype.card V) (U.anc i x)
        = (U.findC x, 2) := by
      rw [hm]
      exact findNatW_two (U.compressPath x) hpar hroot hxr (m + 2) (by omega)
    rw [hval]

end UF

/-! ## `U3` 实例 -/

/-- 压缩后 `0` 直指根 `2`。 -/
theorem U3_path_par0 : (U3.compressPath 0).par 0 = 2 := by decide

/-- 压缩后 `1` 也直指根 `2`（整条链都压缩）。 -/
theorem U3_path_par1 : (U3.compressPath 0).par 1 = 2 := by decide

/-- 压缩后 `0` 的查询结果不变。 -/
theorem U3_path_find0 : (U3.compressPath 0).findC 0 = U3.findC 0 := by decide

/-- 压缩后查 `0` 需 2 次测试（原本 3 次）。 -/
theorem U3_path_work0 : ((U3.compressPath 0).findCW 0).2 = 2 := by decide

/-- 压缩后查 `1` 也只需 2 次（原本经 `0→1→2` 同行）。 -/
theorem U3_path_work1 : ((U3.compressPath 0).findCW 1).2 = 2 := by decide

/-- 根自己 1 次测试。 -/
theorem U3_path_work2 : ((U3.compressPath 0).findCW 2).2 = 1 := by decide

/-- 上界实例：`1` 的代价 `≤ 2`。 -/
theorem U3_path_work_le : ((U3.compressPath 0).findCW 1).2 ≤ 2 :=
  UF.compressPath_find_work U3 U3_acyclic 0 (i := 1) (by decide)

/-- 压缩保持 `U3` 无环。 -/
theorem U3_path_acyclic : (U3.compressPath 0).Acyclic :=
  UF.compressPath_acyclic U3 U3_acyclic 0

end DLMST