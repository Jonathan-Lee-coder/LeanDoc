import DLMST.TreeUF

/-!
# 第三百七十批：合并树查询 ↔ `UF` 查询的代价桥（TreeFindBridge）

第 369 批把合并树装成 `UF`。本批把**查询代价**接上：

* `anc_memT`：祖先链不出成员集；
* **`no_fix_below`**：深度 `dep v` 之前没有不动点（`anc_dep` + `dep_eq_zero`）；
* **`fix_at_dep`**：第 `dep v` 代是根（不动点）；
* **`dep_lt_card`**：`dep v + 1 ≤ |V|`（不同代数深度互异 ⇒ 单射）；
* **`findCW_work_eq_dep`**：`(UFofTree t).findCW v` 的测试数**恰为** `dep t v + 1`；
* **`findCW_fst_root`**：查到的值就是根；`findNat_root`：燃料够时 `findNat` 落到根；
* **`findCW_work_le_log2`**：代价 `≤ log₂(sz t) + 1`——与树模型 `findT_steps_le_log2`
  同一个界，桥接通；
* `demoTree` 实例：`findCW 0` 的值为根、测试数 `3 = 2 + 1`、`≤ log₂ 4 + 1`。

**边界（诚实）**：这是单次查询的代价桥；逆 Ackermann 分摊仍不改；`dep ↔ find` 只对
**由树模型产生**的 `UF` 状态成立（反方向不真）。义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

set_option linter.unusedSectionVars false

namespace UBS

namespace T

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 祖先链不出成员集。 -/
theorem anc_memT (t : T V) (hdis : disj t) :
    ∀ (k : ℕ) (v : V), memT t v = true → memT t ((UFofTree t hdis).anc k v) = true := by
  intro k
  induction k with
  | zero =>
    intro v hm
    rw [UF.anc_zero]
    exact hm
  | succ k ih =>
    intro v hm
    rw [UF.anc_succ'_apply]
    rw [show (UFofTree t hdis).par v = parOf t v from rfl]
    exact ih (parOf t v) (parOf_memT t hdis v hm)

/-- **深度之前没有不动点**。 -/
theorem no_fix_below (t : T V) (hdis : disj t) (v : V) (hm : memT t v = true) :
    ∀ j, j < dep t v →
      (UFofTree t hdis).par ((UFofTree t hdis).anc j v) ≠ (UFofTree t hdis).anc j v := by
  intro j hj heq
  have hmem : memT t ((UFofTree t hdis).anc j v) = true := anc_memT t hdis j v hm
  have hdep := anc_dep t hdis j v hm (by omega)
  have hne : (UFofTree t hdis).anc j v ≠ rootT t := by
    intro h
    rw [h, dep_rootT t hdis] at hdep
    omega
  have hdp := dep_parOf t hdis ((UFofTree t hdis).anc j v) hmem hne
  have heq' : parOf t ((UFofTree t hdis).anc j v) = (UFofTree t hdis).anc j v := heq
  rw [heq'] at hdp
  omega

/-- **第 `dep v` 代是不动点**。 -/
theorem fix_at_dep (t : T V) (hdis : disj t) (v : V) (hm : memT t v = true) :
    (UFofTree t hdis).par ((UFofTree t hdis).anc (dep t v) v)
      = (UFofTree t hdis).anc (dep t v) v := by
  have hmem : memT t ((UFofTree t hdis).anc (dep t v) v) = true := anc_memT t hdis (dep t v) v hm
  have hdep := anc_dep t hdis (dep t v) v hm le_rfl
  have hd0 : dep t ((UFofTree t hdis).anc (dep t v) v) = 0 := by omega
  have hroot : (UFofTree t hdis).anc (dep t v) v = rootT t := dep_eq_zero t _ hd0 hmem
  rw [hroot]
  exact parOf_rootT t hdis

/-- **`dep v + 1 ≤ |V|`**（链上深度互异）。 -/
theorem dep_lt_card (t : T V) (hdis : disj t) (v : V) (hm : memT t v = true) :
    dep t v + 1 ≤ Fintype.card V := by
  have hinj : Function.Injective
      (fun i : Fin (dep t v + 1) => (UFofTree t hdis).anc i.val v) := by
    intro i j hij
    have hi := anc_dep t hdis i.val v hm (by omega)
    have hj := anc_dep t hdis j.val v hm (by omega)
    have hij' : (UFofTree t hdis).anc i.val v = (UFofTree t hdis).anc j.val v := hij
    rw [hij'] at hi
    have hle1 : i.val ≤ dep t v := by omega
    have hle2 : j.val ≤ dep t v := by omega
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective
    (fun i : Fin (dep t v + 1) => (UFofTree t hdis).anc i.val v) hinj

/-- **测试数恰为 `dep v + 1`**。 -/
theorem findCW_work_eq_dep (t : T V) (hdis : disj t) (v : V) (hm : memT t v = true) :
    ((UFofTree t hdis).findCW v).2 = dep t v + 1 :=
  UF.findCW_work_eq (UFofTree t hdis) v (dep_lt_card t hdis v hm)
    (no_fix_below t hdis v hm) (fix_at_dep t hdis v hm)

/-- 查到的值就是根。 -/
theorem findCW_fst_root (t : T V) (hdis : disj t) (v : V) (hm : memT t v = true) :
    ((UFofTree t hdis).findCW v).1 = rootT t := by
  have hno := no_fix_below t hdis v hm
  have hfix := fix_at_dep t hdis v hm
  have hpred := UF.findNatW_eq (UFofTree t hdis) (dep t v) v hno hfix (Fintype.card V)
  show ((UFofTree t hdis).findNatW (Fintype.card V) v).1 = rootT t
  rw [hpred]
  have hcard : dep t v ≤ Fintype.card V := by
    have := dep_lt_card t hdis v hm
    omega
  rw [show min (Fintype.card V) (dep t v) = dep t v from min_eq_right hcard]
  exact anc_root t hdis (dep t v) v hm le_rfl

/-- 燃料够时 `findNat` 落到根。 -/
theorem findNat_root (t : T V) (hdis : disj t) :
    ∀ (k : ℕ) (v : V), memT t v = true → dep t v ≤ k →
      (UFofTree t hdis).findNat k v = rootT t := by
  intro k v hm hk
  have hno := no_fix_below t hdis v hm
  have hfix := fix_at_dep t hdis v hm
  have hpred := UF.findNatW_eq (UFofTree t hdis) (dep t v) v hno hfix k
  have hfst := UF.findNatW_fst (UFofTree t hdis) k v
  rw [hpred] at hfst
  rw [show min k (dep t v) = dep t v from min_eq_right hk] at hfst
  rw [← hfst]
  exact anc_root t hdis (dep t v) v hm le_rfl

/-- **与树模型同界**：`UF` 侧查询代价 `≤ log₂(sz t) + 1`。 -/
theorem findCW_work_le_log2 (t : T V) (hdis : disj t) (hb : Bal t) (v : V)
    (hm : memT t v = true) :
    ((UFofTree t hdis).findCW v).2 ≤ Nat.log2 (sz t) + 1 := by
  rw [findCW_work_eq_dep t hdis v hm]
  have h := dep_le_log2 t hb v
  omega

/-! ## `demoTree`（4 叶平衡树）实例 -/

/-- 平衡树的叶子集互斥。 -/
theorem demo_disj : disj demoTree := by
  simp only [disj, demoTree, memT]
  decide

/-- `UF` 侧查 `0` 的测试数：`dep + 1 = 3`。 -/
theorem demo_uf_work : ((UFofTree demoTree demo_disj).findCW 0).2 = 3 := by
  rw [findCW_work_eq_dep demoTree demo_disj 0 (by decide), demo_dep]

/-- `UF` 侧查 `0` 的值就是根。 -/
theorem demo_uf_find : ((UFofTree demoTree demo_disj).findCW 0).1 = rootT demoTree :=
  findCW_fst_root demoTree demo_disj 0 (by decide)

/-- 与树模型同界：`3 ≤ log₂ 4 + 1`。 -/
theorem demo_uf_log : ((UFofTree demoTree demo_disj).findCW 0).2
    ≤ Nat.log2 (sz demoTree) + 1 :=
  findCW_work_le_log2 demoTree demo_disj demo_bal 0 (by decide)

/-- 装出的 `UF` 在具体树上无环。 -/
theorem demo_uf_acyclic : (UFofTree demoTree demo_disj).Acyclic :=
  UFofTree_acyclic demoTree demo_disj

/-- `findNat` 落根实例。 -/
theorem demo_uf_findNat : (UFofTree demoTree demo_disj).findNat 4 0 = rootT demoTree :=
  findNat_root demoTree demo_disj 4 0 (by decide) (by rw [demo_dep]; omega)

end T

end UBS

end DLMST