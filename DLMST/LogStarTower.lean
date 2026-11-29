import DLMST.LogStar

/-!
# 第三百七十八批：`log*` 的单调性与塔式取值（LogStarTower）

第 377 批给了 `log*` 的定义；本批补上它作为**界**所需的性质：

* **`lgStarAux_mono`／`lgStar_mono`**：`log*` 单调（`log₂` 的单调性 + 燃料无关性）；
* **`lgStar_two_pow`**：`n ≥ 1` 时 `log* (2^n) = log* n + 1`——每翻一层塔只多 1；
* **`lgStar_le_succ_of_le_pow`**：`a ≤ 2^n`（`n ≥ 1`）⟹ `log* a ≤ log* n + 1`；
* 塔式取值：`log* (2^65536) = 5`、`log* (2^(2^65536)) = 6`（逐层套 `lgStar_two_pow`）；
* **`UBS.T.findCW_work_le_of_sz_le_pow`**：合并树的查询代价按**塔高**计：
  `sz t ≤ 2^n` ⟹ 任意成员查询 `≤ n + 1`（接第 370 批 `≤ log₂ sz + 1`）；
  实例 `demo_work_le_three`（`sz = 4 ≤ 2^2` ⟹ `≤ 3`）。

**边界（诚实）**：这是 `log*` 的界工具与树侧应用；**不是**逆 Ackermann 分摊本体
（α 需要 Tarjan 的层势函数，仍未写）；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

/-- **燃料版单调性**：`a ≤ b` 时 `lgStarAux k a ≤ lgStarAux k b`（燃料够）。 -/
theorem lgStarAux_mono : ∀ k a b, a ≤ b → a ≤ k → b ≤ k →
    lgStarAux k a ≤ lgStarAux k b := by
  intro k
  induction k with
  | zero =>
    intro a b _ ha _
    have ha0 : a = 0 := by omega
    subst ha0
    simp [lgStarAux]
  | succ k ih =>
    intro a b hab ha hb
    show (if a ≤ 1 then 0 else 1 + lgStarAux k (Nat.log2 a))
      ≤ (if b ≤ 1 then 0 else 1 + lgStarAux k (Nat.log2 b))
    by_cases ha1 : a ≤ 1
    · rw [ite_eq_left ha1]
      split_ifs with hb1
      · exact le_rfl
      · omega
    · rw [ite_eq_right ha1]
      have hb1 : ¬ b ≤ 1 := by omega
      rw [ite_eq_right hb1]
      have hab' : 0 < a := by omega
      have hbb' : b ≠ 0 := by omega
      have hlog : Nat.log2 a ≤ Nat.log2 b := by
        have h1 : 2 ^ (Nat.log2 a) ≤ b :=
          le_trans (Nat.log2_self_le (by omega)) hab
        exact (Nat.le_log2 hbb').mpr h1
      have hla : Nat.log2 a < a := (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
      have hlb : Nat.log2 b < b := (Nat.log2_lt hbb').mpr Nat.lt_two_pow_self
      have := ih (Nat.log2 a) (Nat.log2 b) hlog (by omega) (by omega)
      omega

/-- `log*` 单调。 -/
theorem lgStar_mono {a b : ℕ} (h : a ≤ b) : lgStar a ≤ lgStar b := by
  have h1 : lgStarAux a a = lgStarAux b a := lgStarAux_fuel a b a h le_rfl
  have h2 : lgStarAux b a ≤ lgStarAux b b := lgStarAux_mono b a b h h le_rfl
  unfold lgStar
  rw [h1]
  exact h2

/-- **塔每层只加 1**：`n ≥ 1` 时 `log* (2^n) = log* n + 1`。 -/
theorem lgStar_two_pow {n : ℕ} (hn : 1 ≤ n) : lgStar (2 ^ n) = lgStar n + 1 := by
  have hgt : ¬ 2 ^ n ≤ 1 := by
    have h2 : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
    omega
  rw [lgStar_eq, ite_eq_right hgt, Nat.log2_two_pow]
  show 1 + lgStarAux n n = lgStar n + 1
  unfold lgStar
  omega

/-- **按塔高的界**：`a ≤ 2^n`（`n ≥ 1`）⟹ `log* a ≤ log* n + 1`。 -/
theorem lgStar_le_succ_of_le_pow {a n : ℕ} (h : a ≤ 2 ^ n) (hn : 1 ≤ n) :
    lgStar a ≤ lgStar n + 1 := by
  have h1 : lgStar a ≤ lgStar (2 ^ n) := lgStar_mono h
  rw [lgStar_two_pow hn] at h1
  exact h1

/-- `log* (2^65536) = 5`。 -/
theorem lgStar_2_pow_65536 : lgStar (2 ^ 65536) = 5 := by
  have h := lgStar_two_pow (n := 65536) (by decide)
  rw [lgStar_65536] at h
  exact h

/-- `log* (2^(2^65536)) = 6`。 -/
theorem lgStar_2_pow_2_pow_65536 : lgStar (2 ^ (2 ^ 65536)) = 6 := by
  have h1 : 1 ≤ 2 ^ 65536 := by
    have h2 : 1 < 2 ^ 65536 := Nat.one_lt_two_pow (by decide)
    omega
  have h := lgStar_two_pow (n := 2 ^ 65536) h1
  rw [lgStar_2_pow_65536] at h
  exact h

namespace UBS

namespace T

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **树查询按塔高计**：`sz t ≤ 2^n` ⟹ 成员查询 `≤ n + 1` 次测试。 -/
theorem findCW_work_le_of_sz_le_pow (t : T V) (hdis : disj t) (hb : Bal t) {n : ℕ}
    (hsz : sz t ≤ 2 ^ n) (v : V) (hm : memT t v = true) :
    ((UFofTree t hdis).findCW v).2 ≤ n + 1 := by
  have hwork := findCW_work_le_log2 t hdis hb v hm
  have hdep : dep t v ≤ Nat.log2 (sz t) := dep_le_log2 t hb v
  have hlog : Nat.log2 (sz t) ≤ n := by
    have hsz0 : sz t ≠ 0 := by have := sz_pos t; omega
    have hlt : Nat.log2 (sz t) < n + 1 := (Nat.log2_lt hsz0).mpr (by
      have hpow : (2 : ℕ) ^ n < 2 ^ (n + 1) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n)
      omega)
    omega
  omega

/-- `demoTree`（`sz = 4 ≤ 2^2`）上查询 `0` 至多 3 次。 -/
theorem demo_work_le_three :
    ((UFofTree demoTree demo_disj).findCW 0).2 ≤ 2 + 1 :=
  findCW_work_le_of_sz_le_pow demoTree demo_disj demo_bal (n := 2)
    (by decide) 0 (by decide)

end T

end UBS

end DLMST