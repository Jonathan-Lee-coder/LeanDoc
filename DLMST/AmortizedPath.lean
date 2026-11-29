import DLMST.Amortized

/-!
# 第三百七十四批：整链压缩的分摊（AmortizedPath）

第 372 批的单步不等式用的是**单点压缩** `compress`。本批换成第 367 批的**整链压缩**
`compressPath`（把 `x` 的整条祖先链压平），代价账照样成立：

* `compress_totalWork_le`／**`foldC_totalWork_le`**：折叠压缩不抬高势能 `Φ`（逐点 `compress_work_le` 求和）；
* **`foldC_work_le`**（折叠压缩不抬高任何点的查找代价）与 **`compressPath_work_le`**；
* **`compressPath_totalWork_le`**：`Φ(compressPath x) ≤ Φ(compress x)`
  （`compressPath` 的链表以 `x` 开头：`List.range_succ_eq_map` + `foldC_cons`）；
* **`findCW_work_add_totalWork_compressPath`**：`work(x) + Φ(compressPath x) ≤ Φ + 2`；
* `costFoldPath U l`：**每步整链压缩**的真实序列代价；
* **`costFoldPath_le`**：`costFoldPath U l ≤ 2|l| + Φ(U)`；
* **`costFoldPath_UFofTree_le`**：树产生状态上 `≤ 2|l| + |V|(log₂ sz + 1)`；
* 实例：`U3` 上 `costFoldPath [0,0,0] = 7`（3+2+2，压缩后重复查询更便宜）；
  `demoTree` 上 `costFoldPath [0,0,0,0] = 9`。

**边界（诚实）**：仍是**列表序贯**的势能分摊（每条查询算一次、随即整链压平）；
混合 union+find 的逆 Ackermann `α` 阶仍未写；抽象 `UF` 无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

set_option linter.unusedSectionVars false

namespace UF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 单点压缩不抬高势能。 -/
theorem compress_totalWork_le (U : UF V) (hac : U.Acyclic) (x : V) :
    (U.compress x).totalWork ≤ U.totalWork := by
  unfold totalWork
  exact Finset.sum_le_sum (fun v _ => compress_work_le U hac x v)

/-- **折叠压缩不抬高势能**（对列表归纳，状态随压缩前进）。 -/
theorem foldC_totalWork_le :
    ∀ (l : List V) (U : UF V), U.Acyclic →
      (U.foldC l).totalWork ≤ U.totalWork
  | [], U, _ => by rw [foldC_nil]
  | v :: t, U, hac => by
    rw [foldC_cons]
    exact le_trans (foldC_totalWork_le t (U.compress v) (compress_acyclic U hac v))
      (compress_totalWork_le U hac v)

/-- **折叠压缩不抬高任何点的查找代价**。 -/
theorem foldC_work_le :
    ∀ (l : List V) (U : UF V), U.Acyclic → ∀ y : V,
      ((U.foldC l).findCW y).2 ≤ (U.findCW y).2
  | [], U, _, _ => by rw [foldC_nil]
  | v :: t, U, hac, y => by
    rw [foldC_cons]
    exact le_trans (foldC_work_le t (U.compress v) (compress_acyclic U hac v) y)
      (compress_work_le U hac v y)

/-- **整链压缩不抬高任何点的查找代价**。 -/
theorem compressPath_work_le (U : UF V) (hac : U.Acyclic) (x y : V) :
    ((U.compressPath x).findCW y).2 ≤ (U.findCW y).2 :=
  foldC_work_le _ U hac y

/-- **整链压缩的势能不高于单点压缩**：链表以 `x` 开头，其余各步只会再降低。 -/
theorem compressPath_totalWork_le (U : UF V) (hac : U.Acyclic) (x : V) :
    (U.compressPath x).totalWork ≤ (U.compress x).totalWork := by
  have hlist : (List.range (Fintype.card V + 1)).map (fun i => U.anc i x)
      = U.anc 0 x
        :: (List.range (Fintype.card V)).map (fun i => U.anc (Nat.succ i) x) := by
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    rfl
  unfold compressPath
  rw [hlist, foldC_cons]
  exact foldC_totalWork_le _ _ (compress_acyclic U hac (U.anc 0 x))

/-- **单步势能不等式（整链版）**：`work(x) + Φ(compressPath x) ≤ Φ + 2`。 -/
theorem findCW_work_add_totalWork_compressPath (U : UF V) (hac : U.Acyclic) (x : V) :
    (U.findCW x).2 + (U.compressPath x).totalWork ≤ U.totalWork + 2 := by
  have h1 := findCW_work_add_totalWork_compress U hac x
  have h2 := compressPath_totalWork_le U hac x
  omega

/-- 每步**整链压缩**的真实序列代价。 -/
noncomputable def costFoldPath (U : UF V) : List V → ℕ
  | [] => 0
  | v :: t => (U.findCW v).2 + costFoldPath (U.compressPath v) t

/-- **序贯分摊（整链版）**：`costFoldPath U l ≤ 2|l| + Φ(U)`。 -/
theorem costFoldPath_le :
    ∀ (l : List V) (U : UF V), U.Acyclic →
      costFoldPath U l ≤ 2 * l.length + U.totalWork
  | [], U, _ => by
    show 0 ≤ 2 * [].length + U.totalWork
    omega
  | v :: t, U, hac => by
    show (U.findCW v).2 + costFoldPath (U.compressPath v) t
      ≤ 2 * (t.length + 1) + U.totalWork
    have hac' : (U.compressPath v).Acyclic := compressPath_acyclic U hac v
    have ih' := costFoldPath_le t (U.compressPath v) hac'
    have hkey := findCW_work_add_totalWork_compressPath U hac v
    rw [Nat.mul_succ]
    omega

end UF

namespace UBS

namespace T

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **树产生状态的整链序贯界**：`≤ 2|l| + |V|(log₂ sz + 1)`。 -/
theorem costFoldPath_UFofTree_le (t : T V) (hdis : disj t) (hb : Bal t) (l : List V) :
    (UFofTree t hdis).costFoldPath l
      ≤ 2 * l.length + Fintype.card V * (Nat.log2 (sz t) + 1) := by
  have h1 := UF.costFoldPath_le l (UFofTree t hdis) (UFofTree_acyclic t hdis)
  have h2 := totalWork_UFofTree_le t hdis hb
  omega

end T

end UBS

/-! ## 实例 -/

namespace UF

/-- `U3` 上逐步整链压缩查三次 `0`：`3 + 2 + 2 = 7`。 -/
theorem U3_costFoldPath : U3.costFoldPath [0, 0, 0] = 7 := by decide

/-- 与势能界一致：`7 ≤ 2·3 + 6`。 -/
theorem U3_costFoldPath_le : U3.costFoldPath [0, 0, 0] ≤ 2 * 3 + 6 := by
  have h := costFoldPath_le [0, 0, 0] U3 U3_acyclic
  rw [U3_totalWork] at h
  simpa using h

end UF

namespace UBS

namespace T

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `demoTree` 上整链压缩查四次 `0`：`3 + 2 + 2 + 2 = 9`。 -/
theorem demo_costFoldPath :
    (UFofTree demoTree demo_disj).costFoldPath [0, 0, 0, 0] = 9 := by decide

/-- 与树界一致：`9 ≤ 2·4 + 4·(log₂ 4 + 1)`。 -/
theorem demo_costFoldPath_le :
    (UFofTree demoTree demo_disj).costFoldPath [0, 0, 0, 0]
      ≤ 2 * 4 + Fintype.card (Fin 4) * (Nat.log2 (sz demoTree) + 1) :=
  costFoldPath_UFofTree_le demoTree demo_disj demo_bal [0, 0, 0, 0]

end T

end UBS

end DLMST