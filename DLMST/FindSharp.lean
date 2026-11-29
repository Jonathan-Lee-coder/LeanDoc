import DLMST.GeneralDepth

/-!
# 第三百七十五批：首不动点下标的锐化与压缩联动（FindSharp）

第 373 批的 `fixIndex` 只知 `≤ |V|`，精确式带 `min |V|` 与燃料耗尽的情形。本批锐化：

* **`fixIndex_lt_card`**：任意无环状态、任意点，`fixIndex < |V|`
  （`Fin (fixIndex+1) → V` 单射：更小的位置两两不同，`anc_ne_of_no_fix` + `fixIndex_min`）；
* **`fixIndex_work_eq_exact`**：于是**没有**燃料耗尽情形——`(findCW x).2 = fixIndex + 1`
  （第 368 批的 `findCW_work_eq_card` 边界对无环状态不可达）；
* `fixIndex_eq_zero_iff`：下标为 0 **当且仅当**已是根；
* **`compress_fixIndex_le_one`**：单点压缩后 `x` 的首不动点下标 `≤ 1`（查它 ≤ 2 次）；
* **`compressPath_fixIndex_le_one`**：整链压缩后链上**每一点**（`i ≤ |V|`）首不动点下标 `≤ 1`；
* 实例：`U3` 上 `fixIndex 0 = 2 < 3`、测试数恰 `3 = 2 + 1`；整链压缩后点 `0` 与点 `U3.anc 2 0`
  的下标都 `≤ 1`；根 `2` 的下标为 0。

**边界（诚实）**：这是单次查找的锐化与压缩后的瞬时状态；混合 union+find 的逆 Ackermann
分摊仍未写；抽象 `UF` 无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

set_option linter.unusedSectionVars false

namespace UF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **下标严格小于 `|V|`**：父链上 `fixIndex + 1` 个点两两不同。 -/
theorem fixIndex_lt_card (U : UF V) (hac : U.Acyclic) (x : V) :
    U.fixIndex hac x < Fintype.card V := by
  have hinj : Function.Injective
      (fun i : Fin (U.fixIndex hac x + 1) => U.anc i.val x) := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hi_lt : i.val < U.fixIndex hac x := by
        have hj : j.val ≤ U.fixIndex hac x := by have := j.isLt; omega
        omega
      have hij' : U.anc i.val x = U.anc j.val x := hij
      have hcycle : U.anc (j.val - i.val) (U.anc i.val x) = U.anc i.val x := by
        rw [← anc_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
        exact hij'.symm
      have hpos : 0 < j.val - i.val := Nat.sub_pos_of_lt hlt
      exact U.fixIndex_min hac x i.val hi_lt
        (hac (U.anc i.val x) (j.val - i.val) hpos hcycle)
    · exact hne (Fin.ext heq)
    · have hj_lt : j.val < U.fixIndex hac x := by
        have hi : i.val ≤ U.fixIndex hac x := by have := i.isLt; omega
        omega
      have hij' : U.anc j.val x = U.anc i.val x := hij.symm
      have hcycle : U.anc (i.val - j.val) (U.anc j.val x) = U.anc j.val x := by
        rw [← anc_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
        exact hij'.symm
      have hpos : 0 < i.val - j.val := Nat.sub_pos_of_lt hgt
      exact U.fixIndex_min hac x j.val hj_lt
        (hac (U.anc j.val x) (i.val - j.val) hpos hcycle)
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

/-- **精确测试数（无 `min`、无边界例外）**：`(findCW x).2 = fixIndex + 1`。 -/
theorem fixIndex_work_eq_exact (U : UF V) (hac : U.Acyclic) (x : V) :
    (U.findCW x).2 = U.fixIndex hac x + 1 := by
  have h := U.fixIndex_lt_card hac x
  exact U.fixIndex_work_eq_succ hac x (by omega)

/-- 下标为 0 当且仅当已是根。 -/
theorem fixIndex_eq_zero_iff (U : UF V) (hac : U.Acyclic) (x : V) :
    U.fixIndex hac x = 0 ↔ U.par x = x := by
  constructor
  · intro h
    have hspec := U.fixIndex_spec hac x
    rw [h] at hspec
    simpa using hspec
  · intro hx
    exact U.fixIndex_of_root hac hx

/-- **单点压缩后下标 `≤ 1`**：压缩后的 `x` 至多两步到根。 -/
theorem compress_fixIndex_le_one (U : UF V) (hac : U.Acyclic) (x : V) :
    (U.compress x).fixIndex (compress_acyclic U hac x) x ≤ 1 := by
  have h := UF.fixIndex_work_eq_exact (U.compress x) (compress_acyclic U hac x) x
  have hw := compress_find_work U hac x
  omega

/-- **整链压缩后链上每点下标 `≤ 1`**（第 367 批 `≤ 2` 次测试的锐化）。 -/
theorem compressPath_fixIndex_le_one (U : UF V) (hac : U.Acyclic) (x : V) {i : ℕ}
    (hi : i ≤ Fintype.card V) :
    (U.compressPath x).fixIndex (compressPath_acyclic U hac x) (U.anc i x) ≤ 1 := by
  have h := UF.fixIndex_work_eq_exact (U.compressPath x) (compressPath_acyclic U hac x)
    (U.anc i x)
  have hw := compressPath_find_work U hac x hi
  omega

end UF

/-! ## 实例 -/

namespace UF

/-- `U3` 上 `fixIndex 0 = 2 < 3`。 -/
theorem U3_fixIndex_lt : U3.fixIndex U3_acyclic 0 < Fintype.card (Fin 3) :=
  UF.fixIndex_lt_card U3 U3_acyclic 0

/-- `U3` 上测试数恰为 `2 + 1`（无边界例外）。 -/
theorem U3_work_exact :
    (U3.findCW 0).2 = U3.fixIndex U3_acyclic 0 + 1 :=
  UF.fixIndex_work_eq_exact U3 U3_acyclic 0

/-- 根 `2` 的下标为 0。 -/
theorem U3_root_fixIndex : U3.fixIndex U3_acyclic 2 = 0 :=
  UF.fixIndex_of_root U3 U3_acyclic (by decide)

/-- 整链压缩后点 `0` 的下标 `≤ 1`。 -/
theorem U3_compressed_fix_zero :
    (U3.compressPath 0).fixIndex U3_path_acyclic 0 ≤ 1 :=
  UF.compressPath_fixIndex_le_one U3 U3_acyclic 0 (i := 0) (by decide)

/-- 整链压缩后链上点 `anc 2 0` 的下标也 `≤ 1`。 -/
theorem U3_compressed_fix_two :
    (U3.compressPath 0).fixIndex U3_path_acyclic (U3.anc 2 0) ≤ 1 :=
  UF.compressPath_fixIndex_le_one U3 U3_acyclic 0 (i := 2) (by decide)

end UF

end DLMST