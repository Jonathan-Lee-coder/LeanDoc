import DLMST.ChainTrace
import DLMST.RootCount

/-!
# 第四百二十批：轨迹层的联合账（JointBill）——合并侧与查找侧的账合到一处

第 415 批给了**合并侧**账 `LTrace.changes`（根变更次数 ≤ `log₂|V|`），第 416
批给了**查找侧**账 `PSS.effCount`、第 418 批把它并进轨迹层 `LTrace.effTotal`
（有效压缩次数 ≤ `log₂|V|`）。本批把两笔账**相加**（这是第 415/416/418 批文末
点名的联合式）：

* **`LTrace.bill T v := T.changes v + T.effTotal v`**：点 `v` 沿整条轨迹的总账单；
* **`LTrace.bill_le`**：**`bill v ≤ 2 · log₂ |V|`**——根变更与有效压缩各自封顶
  `log₂|V|`，相加即得（两笔账此前已分别机检）；
* **`LTrace.totalBill`**：全体顶点的账单之和；
* **`LTrace.totalBill_le`**：**`totalBill ≤ |V| · 2 log₂|V|`**（`Finset.sum_le_sum`
  ＋ `sum_const`）。

实例：`Fin 2` 平坦层的合并轨迹 `flatTrace` 上 `bill 1 = 1`（合并侧入账、查找侧为
零）、`bill 0 = 0`；`Fin 8` 链 `2→1→0` 的查找轨迹 `tD` 上 `bill 2 = 1`（查找侧
入账：`effTotal 2 = 1`、`changes 2 = 0`）、`bill 0 = 0`，以及两条 `≤` 定额
（`8 · 2·3 = 48` 与 `2 · 2·1 = 4`）。

**边界（诚实）**：这是**逐点**的 `O(log₂|V|)` 联合账、求和得 `O(|V| log₂|V|)`
——**不是** Tarjan 的 `O(m α)`：α 需要按 `lev` 层给每次操作做**分摊**（层势对
每次合并/查找的核算），那一步仍未写；本批也不含 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 点 `v` 沿整条轨迹的总账单：根变更次数 ＋ 有效压缩次数。 -/
noncomputable def LTrace.bill {L L' : LSS V} (T : LTrace L L') (v : V) : ℕ :=
  T.changes v + T.effTotal v

/-- **联合定额**：每个顶点沿整条轨迹 `bill v ≤ 2 log₂ |V|`。 -/
theorem LTrace.bill_le {L L' : LSS V} (T : LTrace L L') (v : V) :
    T.bill v ≤ 2 * Nat.log2 (Fintype.card V) := by
  have h1 := T.changes_le v
  have h2 := T.effTotal_le v
  show T.changes v + T.effTotal v ≤ 2 * Nat.log2 (Fintype.card V)
  omega

/-- 全体顶点的账单之和。 -/
noncomputable def LTrace.totalBill {L L' : LSS V} (T : LTrace L L') : ℕ :=
  Finset.univ.sum (fun v => T.bill v)

/-- **总账单定额**：`totalBill ≤ |V| · (2 log₂ |V|)`。 -/
theorem LTrace.totalBill_le {L L' : LSS V} (T : LTrace L L') :
    T.totalBill ≤ Fintype.card V * (2 * Nat.log2 (Fintype.card V)) := by
  have h := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => T.bill_le v)
  calc T.totalBill
      = Finset.univ.sum (fun v => T.bill v) := rfl
    _ ≤ Finset.univ.sum (fun _ : V => 2 * Nat.log2 (Fintype.card V)) := h
    _ = Fintype.card V * (2 * Nat.log2 (Fintype.card V)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end Session

/-! ## 非空实例：合并轨迹与查找轨迹各一条 -/

namespace JointBillDemo

open Session

/-- `Fin 2` 平坦层合并轨迹：合并侧入账一次。 -/
theorem demo_flat_bill : RootCountDemo.flatTrace.bill (1 : Fin 2) = 1 := by
  show RootCountDemo.flatTrace.changes 1 + RootCountDemo.flatTrace.effTotal 1 = 1
  rw [RootCountDemo.flat_link_changes]
  have he : RootCountDemo.flatTrace.effTotal (1 : Fin 2) = 0 := by
    simp [RootCountDemo.flatTrace, LTrace.effTotal]
  rw [he]

/-- 新根一侧两笔账都是零。 -/
theorem demo_flat_bill_root : RootCountDemo.flatTrace.bill (0 : Fin 2) = 0 := by
  show RootCountDemo.flatTrace.changes 0 + RootCountDemo.flatTrace.effTotal 0 = 0
  rw [RootCountDemo.flat_link_changes_root]
  have he : RootCountDemo.flatTrace.effTotal (0 : Fin 2) = 0 := by
    simp [RootCountDemo.flatTrace, LTrace.effTotal]
  rw [he]

/-- `Fin 8` 链上的查找轨迹：查找侧入账一次。 -/
theorem demo_tD_bill_two : ChainTraceDemo.tD.bill (2 : Fin 8) = 1 := by
  show ChainTraceDemo.tD.changes 2 + ChainTraceDemo.tD.effTotal 2 = 1
  have hc : ChainTraceDemo.tD.changes (2 : Fin 8) = 0 := by
    simp [ChainTraceDemo.tD, LTrace.changes]
  rw [hc, ChainTraceDemo.demo_effTotal_two]

/-- 链的根两笔账都是零。 -/
theorem demo_tD_bill_root : ChainTraceDemo.tD.bill (0 : Fin 8) = 0 := by
  show ChainTraceDemo.tD.changes 0 + ChainTraceDemo.tD.effTotal 0 = 0
  have hc : ChainTraceDemo.tD.changes (0 : Fin 8) = 0 := by
    simp [ChainTraceDemo.tD, LTrace.changes]
  rw [hc, ChainTraceDemo.demo_effTotal_root]

/-- 单点联合定额：`1 ≤ 2 log₂ 8 = 6`。 -/
theorem demo_tD_bill_le :
    ChainTraceDemo.tD.bill (2 : Fin 8) ≤ 2 * Nat.log2 (Fintype.card (Fin 8)) :=
  ChainTraceDemo.tD.bill_le 2

/-- 总账单定额（`Fin 8`）：`≤ 8 · 6`。 -/
theorem demo_tD_totalBill_le :
    ChainTraceDemo.tD.totalBill ≤ 8 * (2 * Nat.log2 (Fintype.card (Fin 8))) :=
  ChainTraceDemo.tD.totalBill_le

/-- 合并轨迹的总账单定额（`Fin 2`）：`≤ 2 · 2`。 -/
theorem demo_flat_totalBill_le :
    RootCountDemo.flatTrace.totalBill
      ≤ 2 * (2 * Nat.log2 (Fintype.card (Fin 2))) :=
  RootCountDemo.flatTrace.totalBill_le

end JointBillDemo

end DLMST
