import DLMST.TreeFindBridge

/-!
# 第三百七十三批：任意无环 UF 的首不动点下标与深度桥（GeneralDepth）

第 370 批的 `findCW_work_eq_dep` 只对**合并树产生**的 UF 状态成立（`dep` 是树上的跳数）。
本批把「查找代价 = 首个不动点下标 + 1」推广到**任意无环 `UF`**：

* `fixIndex U hac x := Nat.find (exists_fix_anc_card …)`：父链上首个不动点（根）的最小下标；
* `fixIndex_spec`（该处父指针自指）、`fixIndex_le_card`（下标 `≤ |V|`）、
  **`fixIndex_min`**（更小的位置都不是不动点）；
* **`fixIndex_work_eq`**：`(findCW x).2 = min |V| (fixIndex + 1)`——任意状态的统一封闭式；
  `fixIndex_work_eq_succ`：`fixIndex + 1 ≤ |V|` 时恰为 `fixIndex + 1`；
* **`fixIndex_anc_findC`**：`findC x = anc fixIndex x`——查到第 `fixIndex` 代（根）；
* `fixIndex_of_root`：已是根时下标为 0；
* **`fixIndex_UFofTree_eq_dep`**：在树产生的状态上，`fixIndex` 恰等于 `dep t v`
  （统一式与第 370 批的 `findCW_work_eq_dep` 对接）；
* 实例：`U3`（**手工给出、非树产生**：`0 → 1 → 2`，秩 `2,1,0`）上 `fixIndex 0 = 2`、
  `(findCW 0).2 = 3`；`demoTree` 上 `fixIndex 0 = 2 = dep`。

**边界（诚实）**：这是**单次**查找的精确代价（任意无环状态）；逆 Ackermann 分摊
（混合 union+find 序列）仍未写；抽象 `UF` 无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

namespace UF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 父链上首个不动点（根）的最小下标；无环保证存在。 -/
noncomputable def fixIndex (U : UF V) (hac : U.Acyclic) (x : V) : ℕ :=
  Nat.find (U.exists_fix_anc_card hac x)

/-- 该下标处父指针自指。 -/
theorem fixIndex_spec (U : UF V) (hac : U.Acyclic) (x : V) :
    U.par (U.anc (U.fixIndex hac x) x) = U.anc (U.fixIndex hac x) x :=
  (Nat.find_spec (U.exists_fix_anc_card hac x)).2

/-- 该下标不超过 `|V|`。 -/
theorem fixIndex_le_card (U : UF V) (hac : U.Acyclic) (x : V) :
    U.fixIndex hac x ≤ Fintype.card V :=
  (Nat.find_spec (U.exists_fix_anc_card hac x)).1

/-- **最小性**：更小的位置都不是不动点。 -/
theorem fixIndex_min (U : UF V) (hac : U.Acyclic) (x : V) :
    ∀ j, j < U.fixIndex hac x → U.par (U.anc j x) ≠ U.anc j x := by
  intro j hj heq
  have hP : j ≤ Fintype.card V ∧ U.par (U.anc j x) = U.anc j x :=
    ⟨le_trans (Nat.le_of_lt hj) (U.fixIndex_le_card hac x), heq⟩
  have hle : U.fixIndex hac x ≤ j := Nat.find_min' (U.exists_fix_anc_card hac x) hP
  omega

/-- **任意无环状态的统一封闭式**：测试数 `= min |V| (fixIndex + 1)`。 -/
theorem fixIndex_work_eq (U : UF V) (hac : U.Acyclic) (x : V) :
    (U.findCW x).2 = min (Fintype.card V) (U.fixIndex hac x + 1) := by
  show (U.findNatW (Fintype.card V) x).2 = _
  rw [U.findNatW_eq (U.fixIndex hac x) x (U.fixIndex_min hac x)
    (U.fixIndex_spec hac x) (Fintype.card V)]

/-- 燃料足够（`fixIndex + 1 ≤ |V|`）时恰为 `fixIndex + 1`。 -/
theorem fixIndex_work_eq_succ (U : UF V) (hac : U.Acyclic) (x : V)
    (h : U.fixIndex hac x + 1 ≤ Fintype.card V) :
    (U.findCW x).2 = U.fixIndex hac x + 1 := by
  rw [U.fixIndex_work_eq hac x, min_eq_right h]

/-- **查到第 `fixIndex` 代**：`findC x = anc fixIndex x`。 -/
theorem fixIndex_anc_findC (U : UF V) (hac : U.Acyclic) (x : V) :
    U.findC x = U.anc (U.fixIndex hac x) x := by
  have h := U.findNatW_eq (U.fixIndex hac x) x (U.fixIndex_min hac x)
    (U.fixIndex_spec hac x) (Fintype.card V)
  have h1 : (U.findNatW (Fintype.card V) x).1
      = U.anc (min (Fintype.card V) (U.fixIndex hac x)) x := congrArg Prod.fst h
  show U.findNat (Fintype.card V) x = _
  rw [← UF.findNatW_fst, h1, min_eq_right (U.fixIndex_le_card hac x)]

/-- 已是根时首不动点下标为 0。 -/
theorem fixIndex_of_root (U : UF V) (hac : U.Acyclic) {x : V} (hx : U.par x = x) :
    U.fixIndex hac x = 0 := by
  have hP : 0 ≤ Fintype.card V ∧ U.par (U.anc 0 x) = U.anc 0 x := ⟨Nat.zero_le _, by simpa using hx⟩
  have hle : U.fixIndex hac x ≤ 0 := Nat.find_min' (U.exists_fix_anc_card hac x) hP
  omega

end UF

/-! ## `U3`：手工给出、**非树产生**的无环状态 -/

/-- `U3` 上查 `0` 的首不动点下标为 2。 -/
theorem U3_fixIndex : U3.fixIndex U3_acyclic 0 = 2 := by
  apply le_antisymm
  · exact Nat.find_min' (U3.exists_fix_anc_card U3_acyclic 0) ⟨by decide, by decide⟩
  · have hw := UF.fixIndex_work_eq U3 U3_acyclic 0
    rw [U3_findCW_work_eq] at hw
    simp only [Fintype.card_fin] at hw
    rcases Nat.le_total 3 (U3.fixIndex U3_acyclic 0 + 1) with hge | hle
    · omega
    · rw [min_eq_right hle] at hw
      omega

/-- 统一式给出 `3 = 2 + 1`。 -/
theorem U3_fixIndex_work :
    (U3.findCW 0).2 = U3.fixIndex U3_acyclic 0 + 1 := by
  have h : U3.fixIndex U3_acyclic 0 + 1 ≤ Fintype.card (Fin 3) := by
    have h2 : U3.fixIndex U3_acyclic 0 = 2 := U3_fixIndex
    simp only [Fintype.card_fin]
    omega
  exact UF.fixIndex_work_eq_succ U3 U3_acyclic 0 h

/-- 查到的就是我手指定的根 `2`。 -/
theorem U3_fixIndex_findC : U3.findC 0 = U3.anc 2 0 := by
  have h := UF.fixIndex_anc_findC U3 U3_acyclic 0
  have h2 : U3.fixIndex U3_acyclic 0 = 2 := U3_fixIndex
  rw [h2] at h
  exact h

/-! ## 与合并树模型对接 -/

namespace UBS

namespace T

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **树产生的状态上 `fixIndex = dep`**：统一式与第 370 批 `findCW_work_eq_dep` 对接。 -/
theorem fixIndex_UFofTree_eq_dep (t : T V) (hdis : disj t) {v : V}
    (hm : memT t v = true) :
    (UFofTree t hdis).fixIndex (UFofTree_acyclic t hdis) v = dep t v := by
  apply le_antisymm
  · exact Nat.find_min' ((UFofTree t hdis).exists_fix_anc_card (UFofTree_acyclic t hdis) v)
      ⟨by have := dep_lt_card t hdis v hm; omega, fix_at_dep t hdis v hm⟩
  · by_contra h
    push Not at h
    exact no_fix_below t hdis v hm _ h
      (UF.fixIndex_spec (UFofTree t hdis) (UFofTree_acyclic t hdis) v)

/-- `demoTree` 上查 `0` 的首不动点下标为 `dep = 2`。 -/
theorem demo_fixIndex :
    (UFofTree demoTree demo_disj).fixIndex (UFofTree_acyclic demoTree demo_disj) 0 = 2 := by
  rw [fixIndex_UFofTree_eq_dep demoTree demo_disj (by decide), demo_dep]

/-- 与第 370 批的树上代价一致：`3 = 2 + 1`。 -/
theorem demo_fixIndex_work :
    ((UFofTree demoTree demo_disj).findCW 0).2
      = (UFofTree demoTree demo_disj).fixIndex (UFofTree_acyclic demoTree demo_disj) 0 + 1 := by
  rw [demo_fixIndex]
  exact (findCW_work_eq_dep demoTree demo_disj 0 (by decide)).trans (by rw [demo_dep])

end T

end UBS

end DLMST