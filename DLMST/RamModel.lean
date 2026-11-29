import DLMST.AmortizedPath

/-!
# 第三百七十六批：查找的**单位代价 RAM 计账**（RamModel）

第 320–375 批的代价都是「测试次数」。本批补一个**显式的单位代价运行模型**：

* `findRam U n x`：与 `findNatW` 逐步同步的运行器，**每访问一个结点记 3 个单位**
  （一次父指针读 + 一次相等测试 + 一次分支）；到根的那一步也计 3；
* `findRam_fst`：返回的根与 `findNat` 一致；
* **`findRam_snd_eq`**：`(findRam n x).2 = 3 · (findNatW n x).2`——计账与测试数严格同步；
* `findCWOps`／**`findCWOps_eq`**：`|V|` 燃料版恰为 `3 · (findCW x).2`；
* `costFoldRam U l`：列表序贯（每步整链压缩）的 RAM 总账；
* **`costFoldRam_eq`**：`costFoldRam U l = 3 · costFoldPath U l`；
* **`costFoldRam_le`**：`≤ 3 · (2|l| + Φ(U))`；**`costFoldRam_UFofTree_le`**：
  树状态 `≤ 3 · (2|l| + |V|(log₂ sz + 1))`；
* 实例：`U3` 上查 `0` 为 9 个单位（3 次测试）、`costFoldRam [0,0,0] = 21`；
  `demoTree` 上 `costFoldRam [0,0,0,0] = 27`。

**边界（诚实）**：「每测试 3 单位」是**显式的模型假设**（读/测/分支各 1 单位），
不是机器级指令账；混合 union+find 的逆 Ackermann 分摊仍未写；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

set_option linter.unusedSectionVars false

namespace UF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 单位代价运行：每访问一个结点（含根）记 3 个单位。 -/
def findRam (U : UF V) : ℕ → V → V × ℕ
  | 0, x => (x, 0)
  | n + 1, x =>
    if U.par x = x then (x, 3)
    else
      let r := U.findRam n (U.par x)
      (r.1, r.2 + 3)

/-- 运行器返回的根与 `findNat` 一致。 -/
theorem findRam_fst (U : UF V) :
    ∀ (n : ℕ) (x : V), (U.findRam n x).1 = U.findNat n x
  | 0, x => rfl
  | n + 1, x => by
    show (if U.par x = x then (x, 3)
      else let r := U.findRam n (U.par x); (r.1, r.2 + 3)).1 = U.findNat (n + 1) x
    by_cases h : U.par x = x
    · rw [ite_eq_left h]
      simp [UF.findNat, h]
    · rw [ite_eq_right h]
      show (U.findRam n (U.par x)).1 = U.findNat (n + 1) x
      rw [findRam_fst U n (U.par x)]
      simp [UF.findNat, h]

/-- **计账同步**：`(findRam n x).2 = 3 · (findNatW n x).2`。 -/
theorem findRam_snd_eq (U : UF V) :
    ∀ (n : ℕ) (x : V), (U.findRam n x).2 = 3 * (U.findNatW n x).2
  | 0, x => rfl
  | n + 1, x => by
    show (if U.par x = x then (x, 3)
      else let r := U.findRam n (U.par x); (r.1, r.2 + 3)).2 = 3 * (U.findNatW (n + 1) x).2
    by_cases h : U.par x = x
    · rw [ite_eq_left h]
      show 3 = 3 * (U.findNatW (n + 1) x).2
      simp [UF.findNatW, h]
    · rw [ite_eq_right h]
      show (U.findRam n (U.par x)).2 + 3 = 3 * (U.findNatW (n + 1) x).2
      rw [findRam_snd_eq U n (U.par x)]
      have hstep : (U.findNatW (n + 1) x).2 = 1 + (U.findNatW n (U.par x)).2 := by
        simp [UF.findNatW, h]
      rw [hstep, Nat.mul_add]
      omega

/-- `|V|` 燃料版的 RAM 计账。 -/
def findCWOps (U : UF V) (x : V) : ℕ := (U.findRam (Fintype.card V) x).2

/-- 恰为 `3 · (findCW x).2`。 -/
theorem findCWOps_eq (U : UF V) (x : V) :
    U.findCWOps x = 3 * (U.findCW x).2 :=
  findRam_snd_eq U (Fintype.card V) x

/-- 列表序贯（每步整链压缩）的 RAM 总账。 -/
noncomputable def costFoldRam (U : UF V) : List V → ℕ
  | [] => 0
  | v :: t => (U.findRam (Fintype.card V) v).2 + costFoldRam (U.compressPath v) t

/-- **RAM 总账 = 3 × 测试总账**。 -/
theorem costFoldRam_eq :
    ∀ (l : List V) (U : UF V), costFoldRam U l = 3 * costFoldPath U l
  | [], U => rfl
  | v :: t, U => by
    show (U.findRam (Fintype.card V) v).2 + costFoldRam (U.compressPath v) t
      = 3 * ((U.findCW v).2 + costFoldPath (U.compressPath v) t)
    have h1 : (U.findRam (Fintype.card V) v).2 = 3 * (U.findCW v).2 :=
      findRam_snd_eq U (Fintype.card V) v
    rw [h1, costFoldRam_eq t (U.compressPath v), Nat.mul_add]

/-- **RAM 序贯上界**：`≤ 3 · (2|l| + Φ(U))`。 -/
theorem costFoldRam_le (U : UF V) (hac : U.Acyclic) (l : List V) :
    costFoldRam U l ≤ 3 * (2 * l.length + U.totalWork) := by
  rw [costFoldRam_eq]
  exact Nat.mul_le_mul_left 3 (costFoldPath_le l U hac)

end UF

namespace UBS

namespace T

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **树产生状态的 RAM 序贯界**：`≤ 3 · (2|l| + |V|(log₂ sz + 1))`。 -/
theorem costFoldRam_UFofTree_le (t : T V) (hdis : disj t) (hb : Bal t) (l : List V) :
    (UFofTree t hdis).costFoldRam l
      ≤ 3 * (2 * l.length + Fintype.card V * (Nat.log2 (sz t) + 1)) := by
  have h1 := UF.costFoldRam_le (UFofTree t hdis) (UFofTree_acyclic t hdis) l
  have h2 := totalWork_UFofTree_le t hdis hb
  exact le_trans h1 (Nat.mul_le_mul_left 3 (by omega))

end T

end UBS

/-! ## 实例 -/

namespace UF

/-- `U3` 上查 `0`：3 次测试 = 9 个单位。 -/
theorem U3_ram : U3.findCWOps 0 = 9 := by decide

/-- 运行时返回的根就是 `2`。 -/
theorem U3_ram_fst : (U3.findRam (Fintype.card (Fin 3)) 0).1 = 2 := by decide

/-- 逐步整链压缩三次查询：`3 · 7 = 21`。 -/
theorem U3_costFoldRam : U3.costFoldRam [0, 0, 0] = 21 := by decide

/-- 与 RAM 界一致：`21 ≤ 3·(2·3 + 6)`。 -/
theorem U3_costFoldRam_le : U3.costFoldRam [0, 0, 0] ≤ 3 * (2 * 3 + 6) := by
  have h := costFoldRam_le U3 U3_acyclic [0, 0, 0]
  rw [U3_totalWork] at h
  simpa using h

end UF

namespace UBS

namespace T

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `demoTree` 上整链压缩查四次 `0`：`3 · 9 = 27`。 -/
theorem demo_costFoldRam :
    (UFofTree demoTree demo_disj).costFoldRam [0, 0, 0, 0] = 27 := by decide

/-- 与树界一致。 -/
theorem demo_costFoldRam_le :
    (UFofTree demoTree demo_disj).costFoldRam [0, 0, 0, 0]
      ≤ 3 * (2 * 4 + Fintype.card (Fin 4) * (Nat.log2 (sz demoTree) + 1)) :=
  costFoldRam_UFofTree_le demoTree demo_disj demo_bal [0, 0, 0, 0]

end T

end UBS

end DLMST