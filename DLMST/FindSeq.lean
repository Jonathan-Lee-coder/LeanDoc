import DLMST.TreeFindBridge

/-!
# 第三百七十一批：B2 的序列代价记账（FindSeq）

单次查找的代价在第 366–370 批已闭合（压缩后 ≤ 2、树状态恰 `dep + 1`、`≤ log₂ sz + 1`）。
本批做**序列**层面的记账——不是逆 Ackermann 分摊，而是把已有单次界沿列表求和：

* `foldFindCost U l`：依次查询 `l` 中每个顶点的**总**测试数；
* `foldFindCost_const`：每个 ≤ `c` ⟹ 总 ≤ `|l| · c`（对 `l` 归纳，不用 mathlib 求和引理）；
* `foldFindCost_card`：任意状态 `≤ |l| · |V|`（`findCW_work`）；
* **`foldFindCost_chain`**：整链压缩后，链上点组成的任何列表总代价 `≤ 2|`l`|`
  （`compressPath_par` + `compressPath_root` + `findCW_work_le_two`）；
* **`UFTree_seq_le`**：树产生状态上的任何成员列表总代价 `≤ |l| · (log₂ sz + 1)`；
* 实例：`U3` 压缩前后 `[0,1,2]` 的总代价 `6 → 5`；`demoTree` 的 `[0,1,2,3]` ≤ `4·(2+1)`。

**边界（诚实）**：这是「每点一次的列表」求和，**不是**重复查询的势能分摊（逆 Ackermann／近线性
仍未写：重复压缩同一深层点的总代价仍未计）；仍是抽象 `UF` 模型（无 RAM 计时）；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

set_option linter.unusedSectionVars false

namespace UF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 依次查询列表中各顶点的总测试数。 -/
noncomputable def foldFindCost (U : UF V) (l : List V) : ℕ :=
  (l.map (fun v => (U.findCW v).2)).sum

@[simp] theorem foldFindCost_nil (U : UF V) : U.foldFindCost [] = 0 := rfl

theorem foldFindCost_cons (U : UF V) (v : V) (t : List V) :
    U.foldFindCost (v :: t) = (U.findCW v).2 + U.foldFindCost t := by
  simp [foldFindCost]

/-- 逐点界沿列表求和。 -/
theorem foldFindCost_const (U : UF V) (l : List V) {c : ℕ}
    (h : ∀ v ∈ l, (U.findCW v).2 ≤ c) : U.foldFindCost l ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 : (U.findCW a).2 ≤ c := h a (by simp)
    have ih' : U.foldFindCost t ≤ t.length * c := ih (fun v hv => h v (by simp [hv]))
    rw [foldFindCost_cons]
    simp only [List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- 任意状态：总代价 `≤ |l| · |V|`。 -/
theorem foldFindCost_card (U : UF V) (l : List V) :
    U.foldFindCost l ≤ l.length * Fintype.card V :=
  foldFindCost_const U l (fun v _ => U.findCW_work v)

/-- **整链压缩后，链上点列表的总代价 `≤ 2|`l`|`**。 -/
theorem foldFindCost_chain (U : UF V) (hac : U.Acyclic) (x : V) (l : List V)
    (h : ∀ v ∈ l, v ∈ (List.range (Fintype.card V + 1)).map (fun i => U.anc i x)) :
    (U.compressPath x).foldFindCost l ≤ 2 * l.length := by
  have h2 := foldFindCost_const (U.compressPath x) l (c := 2) (fun v hv => by
    obtain ⟨i, hi, hval⟩ := List.mem_map.mp (h v hv)
    subst hval
    have hi' : i ≤ Fintype.card V := by
      have hlt := List.mem_range.mp hi
      omega
    exact findCW_work_le_two (U.compressPath x)
      (compressPath_par U hac x hi')
      (compressPath_root U hac x))
  omega

end UF

namespace UBS

namespace T

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **树产生状态**：任何成员列表的总代价 `≤ |l| · (log₂ sz + 1)`。 -/
theorem UFTree_seq_le (t : T V) (hdis : disj t) (hb : Bal t) (l : List V)
    (h : ∀ v ∈ l, memT t v = true) :
    (UFofTree t hdis).foldFindCost l ≤ l.length * (Nat.log2 (sz t) + 1) :=
  UF.foldFindCost_const (UFofTree t hdis) l
    (fun v hv => findCW_work_le_log2 t hdis hb v (h v hv))

/-- `demoTree` 的 4 点全查总代价 `≤ 4·(log₂ 4 + 1)`。 -/
theorem demo_seq (l : List (Fin 4)) (h : ∀ v ∈ l, memT demoTree v = true) :
    (UFofTree demoTree demo_disj).foldFindCost l
      ≤ l.length * (Nat.log2 (sz demoTree) + 1) :=
  UFTree_seq_le demoTree demo_disj demo_bal l h

/-- 全 4 点实例。 -/
theorem demo_seq_four :
    (UFofTree demoTree demo_disj).foldFindCost [0, 1, 2, 3]
      ≤ 4 * (Nat.log2 (sz demoTree) + 1) :=
  demo_seq [0, 1, 2, 3] (by decide)

end T

end UBS

/-! ## `U3` 实例：压缩前后 `[0,1,2]` 的总代价 -/

/-- 压缩前总代价：`3 + 2 + 1 = 6`。 -/
theorem U3_seq_cost : U3.foldFindCost [0, 1, 2] = 6 := by decide

/-- 整链压缩后总代价：`2 + 2 + 1 = 5`。 -/
theorem U3_seq_cost_compressed : (U3.compressPath 0).foldFindCost [0, 1, 2] = 5 := by decide

/-- 压缩后的列表总代价上界 `≤ 2·3`。 -/
theorem U3_seq_cost_le : (U3.compressPath 0).foldFindCost [0, 1, 2] ≤ 2 * 3 :=
  UF.foldFindCost_chain U3 U3_acyclic 0 [0, 1, 2] (by
    intro v hv
    fin_cases hv <;> decide)

/-- 链前两点（`0`、`1` 都在链上）的上界实例。 -/
theorem U3_seq_chain_two : (U3.compressPath 0).foldFindCost [0, 1] ≤ 2 * 2 :=
  UF.foldFindCost_chain U3 U3_acyclic 0 [0, 1] (by
    intro v hv
    fin_cases hv <;> decide)

/-- 任意状态上的通用界实例：`6 ≤ 3·3`。 -/
theorem U3_seq_card : U3.foldFindCost [0, 1, 2] ≤ 3 * 3 :=
  UF.foldFindCost_card U3 [0, 1, 2]

end DLMST