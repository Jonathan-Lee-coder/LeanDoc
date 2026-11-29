import DLMST.PathCompressFull

/-!
# 第三百六十八批：B2 查找的**精确**代价与压缩的持久性（FindExact）

第 322／366／367 批只给上界（`≤ 燃料`、`≤ |V|`、压缩后 `≤ 2`）。本批给**精确值**：

* **`findNatW_eq`**：若父链首个不动点在第 `d` 步，则对任意燃料 `n`，
  `findNatW n x = (anc (min n d) x, min n (d+1))`——查到哪、测几次，全是封闭式；
* `findNatW_exact`：燃料 `d+1` 时恰为 `(anc d x, d+1)`；
* **`findCW_work_eq`**：`d + 1 ≤ |V|` 时 `(findCW x).2 = d + 1`；
* **`findCW_work_eq_card`**：`d = |V|` 时 `(findCW x).2 = d`（燃料恰好用完，少一次根测试
  ——这是 `|V|` 燃料模型的边界，诚实记录）；
* `findCW_work_le_two`：`par v = r` 且 `par r = r` 时任意 `findCW v` 至多 2 次；
* **`compressPath_par_stable`／`compressPath_root_stable`／`compressPath_stable_work`**：
  整链压缩之后，**任何进一步压缩**都不会抬高链上各点的代价（仍 `≤ 2`）——持久性；
* `U3` 实例：`d = 2`、`(U3.findCW 0).2 = 3`（精确），再压缩后仍 `≤ 2`。

**边界（诚实）**：精确代价是**单次**的；压缩后的**序列总代价**（逆 Ackermann 分摊）仍未写；
抽象 `UF` 模型无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

set_option linter.unusedSectionVars false

namespace UF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Nat.min m e + 1 = min (m+1) (e+1)`。 -/
theorem min_add_one (m e : ℕ) : min m e + 1 = min (m + 1) (e + 1) := by
  rcases Nat.le_total m e with h | h
  · rw [min_eq_left h, min_eq_left (by omega)]
  · rw [min_eq_right h, min_eq_right (by omega)]

/-- `1 + min m (e+1) = min (m+1) ((e+1)+1)`。 -/
theorem one_add_min_succ (m e : ℕ) : 1 + min m (e + 1) = min (m + 1) ((e + 1) + 1) := by
  rcases Nat.le_total m (e + 1) with h | h
  · rw [min_eq_left h, min_eq_left (by omega)]
    omega
  · rw [min_eq_right h, min_eq_right (by omega)]
    omega

/-- **查找的精确取值与测试次数**：首个不动点在第 `d` 步时，
`findNatW n x = (anc (min n d) x, min n (d+1))`。 -/
theorem findNatW_eq (U : UF V) :
    ∀ (d : ℕ) (x : V), (∀ j, j < d → U.par (U.anc j x) ≠ U.anc j x) →
      U.par (U.anc d x) = U.anc d x →
        ∀ n, U.findNatW n x = (U.anc (min n d) x, min n (d + 1)) := by
  intro d
  induction d with
  | zero =>
    intro x _ hfix n
    have hfix0 : U.par x = x := by simpa using hfix
    cases n with
    | zero => rfl
    | succ m => simp [UF.findNatW, hfix0]
  | succ d ih =>
    intro x hno hfix n
    have h0 : U.par x ≠ x := by
      have h := hno 0 (Nat.zero_lt_succ d)
      simpa using h
    have hno' : ∀ j, j < d → U.par (U.anc j (U.par x)) ≠ U.anc j (U.par x) := by
      intro j hj
      have h := hno (j + 1) (by omega)
      rwa [anc_succ'_apply U j x] at h
    have hfix' : U.par (U.anc d (U.par x)) = U.anc d (U.par x) := by
      have h := hfix
      rw [anc_succ'_apply U d x] at h
      exact h
    cases n with
    | zero => rfl
    | succ m =>
      have hrec := ih (U.par x) hno' hfix' m
      have hstep : U.findNatW (m + 1) x
          = ((U.findNatW m (U.par x)).1, 1 + (U.findNatW m (U.par x)).2) := by
        change (if U.par x = x then (x, 1)
          else ((U.findNatW m (U.par x)).1, 1 + (U.findNatW m (U.par x)).2))
          = ((U.findNatW m (U.par x)).1, 1 + (U.findNatW m (U.par x)).2)
        rw [ite_eq_right h0]
      rw [hstep, hrec, ← anc_succ'_apply U (min m d) x, min_add_one m d,
        one_add_min_succ m d]

/-- 燃料 `d+1` 时恰为 `(anc d x, d+1)`。 -/
theorem findNatW_exact (U : UF V) (x : V) {d : ℕ}
    (hno : ∀ j, j < d → U.par (U.anc j x) ≠ U.anc j x)
    (hfix : U.par (U.anc d x) = U.anc d x) :
    U.findNatW (d + 1) x = (U.anc d x, d + 1) := by
  rw [U.findNatW_eq d x hno hfix (d + 1)]
  simp

/-- **`findCW` 的精确测试次数**（`d + 1 ≤ |V|`）：恰为 `d + 1`。 -/
theorem findCW_work_eq (U : UF V) (x : V) {d : ℕ} (hd : d + 1 ≤ Fintype.card V)
    (hno : ∀ j, j < d → U.par (U.anc j x) ≠ U.anc j x)
    (hfix : U.par (U.anc d x) = U.anc d x) :
    (U.findCW x).2 = d + 1 := by
  show (U.findNatW (Fintype.card V) x).2 = d + 1
  rw [U.findNatW_eq d x hno hfix (Fintype.card V)]
  simp
  omega

/-- **边界情形**（`d = |V|`）：燃料恰好用完，少一次根测试，`(findCW x).2 = d`。 -/
theorem findCW_work_eq_card (U : UF V) (x : V) {d : ℕ} (hd : Fintype.card V = d)
    (hno : ∀ j, j < d → U.par (U.anc j x) ≠ U.anc j x)
    (hfix : U.par (U.anc d x) = U.anc d x) :
    (U.findCW x).2 = d := by
  show (U.findNatW (Fintype.card V) x).2 = d
  rw [U.findNatW_eq d x hno hfix (Fintype.card V), ← hd]
  simp

/-- 父指针已到根（`par v = r`，`par r = r`）时，`findCW v` 至多 2 次测试。 -/
theorem findCW_work_le_two (U : UF V) {v r : V} (h1 : U.par v = r) (h2 : U.par r = r) :
    (U.findCW v).2 ≤ 2 := by
  by_cases hvr : v = r
  · show (U.findNatW (Fintype.card V) v).2 ≤ 2
    rw [hvr]
    have hne : Nonempty V := ⟨r⟩
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 :=
      ⟨Fintype.card V - 1, by have := Fintype.card_pos_iff.mpr hne; omega⟩
    rw [hm]
    simp [UF.findNatW, h2]
  · have h2c : 2 ≤ Fintype.card V := by
      have hinj : Function.Injective (fun b : Bool => if b then r else v) := by
        intro a b hab
        cases a <;> cases b <;> simp_all
      have hle := Fintype.card_le_of_injective (fun b : Bool => if b then r else v) hinj
      simpa using hle
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 2 := ⟨Fintype.card V - 2, by omega⟩
    show (U.findNatW (Fintype.card V) v).2 ≤ 2
    rw [hm, findNatW_two U h1 h2 hvr (m + 2) (by omega)]

/-- 整链压缩后**再加任意压缩**，链上任一点仍直指根。 -/
theorem compressPath_par_stable (U : UF V) (hac : U.Acyclic) (x : V) (l : List V) {i : ℕ}
    (hi : i ≤ Fintype.card V) :
    ((U.compressPath x).foldC l).par (U.anc i x) = U.findC x := by
  have hp : (U.compressPath x).par (U.anc i x)
      = (U.compressPath x).findC (U.anc i x) := by
    rw [compressPath_par U hac x hi, compressPath_findC U hac x (U.anc i x),
      findC_anc U hac x i]
  rw [foldC_par_fixed (U.compressPath x) (compressPath_acyclic U hac x) l hp,
    compressPath_findC U hac x (U.anc i x), findC_anc U hac x i]

/-- 整链压缩后**再加任意压缩**，根仍不动。 -/
theorem compressPath_root_stable (U : UF V) (hac : U.Acyclic) (x : V) (l : List V) :
    ((U.compressPath x).foldC l).par (U.findC x) = U.findC x := by
  have hp : (U.compressPath x).par (U.findC x) = (U.compressPath x).findC (U.findC x) := by
    rw [compressPath_root U hac x, compressPath_findC U hac x (U.findC x), U.findC_idem hac x]
  rw [foldC_par_fixed (U.compressPath x) (compressPath_acyclic U hac x) l hp,
    compressPath_findC U hac x (U.findC x), U.findC_idem hac x]

/-- **持久性**：整链压缩后，任何进一步压缩都使链上各点仍 `≤ 2` 次测试。 -/
theorem compressPath_stable_work (U : UF V) (hac : U.Acyclic) (x : V) (l : List V) {i : ℕ}
    (hi : i ≤ Fintype.card V) :
    (((U.compressPath x).foldC l).findCW (U.anc i x)).2 ≤ 2 :=
  findCW_work_le_two _ (compressPath_par_stable U hac x l hi)
    (compressPath_root_stable U hac x l)

end UF

/-! ## `U3` 实例 -/

theorem U3_no_fix_below_two : ∀ j, j < 2 → U3.par (U3.anc j 0) ≠ U3.anc j 0 := by
  intro j hj
  interval_cases j <;> decide

theorem U3_fix_two : U3.par (U3.anc 2 0) = U3.anc 2 0 := by decide

/-- 精确：`U3` 上查 `0` 恰 3 次测试（`d = 2`，`d+1 = 3 ≤ |V| = 3`）。 -/
theorem U3_findCW_work_eq : (U3.findCW 0).2 = 3 :=
  UF.findCW_work_eq U3 0 (d := 2) (by decide) U3_no_fix_below_two U3_fix_two

/-- 精确值公式在 `U3` 上的形状：`d = 2`。 -/
theorem U3_findCW_value : U3.findCW 0 = (U3.anc 2 0, 3) := by
  show U3.findNatW (Fintype.card (Fin 3)) 0 = (U3.anc 2 0, 3)
  rw [U3.findNatW_eq 2 0 U3_no_fix_below_two U3_fix_two (Fintype.card (Fin 3))]
  simp

/-- 压缩后对 `0` 再压缩一次，代价仍 `≤ 2`（持久性）。 -/
theorem U3_stable_work : (((U3.compressPath 0).foldC [0]).findCW 0).2 ≤ 2 :=
  UF.compressPath_stable_work U3 U3_acyclic 0 [0] (i := 0) (by decide)

end DLMST