import DLMST.LSSRun

/-!
# 第四百零七批：递推的迭代装配（TarjanIter；自建实现层）

**口径（2026-11-29 更正）**：论文没有并查集，也没有两参数递推 `T(m,r)`——论文的比较计数递推是
**单参数** `T(m) = T(m/2) + O(m)`（§1，经 [Kom85] 与 exact MSF 子调用）。`T(m,r)`（`m` 次操作、
`r` 个元素）是**自建实现层**（给连通性判定配具体数据结构）里的量。本批把该递推的迭代做成**抽象定理**：

* **`iter_logStar`**：若 `T : ℕ → ℕ → ℕ` 满足
  `∀ m r, 2 ≤ r → T m r ≤ T m (log₂ r) + c·m`，
  则 **`T m r ≤ T m 1 + c·m·log* r`**（`1 ≤ r`）——对 `r` 强归纳：
  `r = 1` 是 `log* 1 = 0` 的基底；`r ≥ 2` 时 `log₂ r < r`、`1 ≤ log₂ r`，
  归纳假设用于 `log₂ r`，并用递归式 `log* r = log* (log₂ r) + 1`（第 377 批
  `lgStar_eq`）收口；
* **`iter_premise_demo`**：递推前提确实**可满足**（取 `T m r := c·m·log* r`，
  第 377 批递归式直接给出 `log* r ≤ log* (log₂ r) + 1`），并
* **`iter_demo`**：该族经 `iter_logStar` 得到其 `log*` 界——前提与结论都非空。

**边界（诚实）**：本批只是自建实现层递推的**迭代装配**（`T(m,r)` 会合到 `log*`）。
逐层递推本身 `T(m,r) ≤ T(m, log₂ r) + O(m)` 对**具体并查集**的证明——即
Tarjan `idx` 沿层充电——**未写**（第 400 批已机检排除两条自然猜想；论文 PDF 中
无显式 `T(m,r)` 账目表述）；因此本批是「若递推成立，则 `log*` 界成立」的
**条件性装配**，不是递推本体的替代。无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

/-- **递推迭代**：`T(m,r) ≤ T(m, log₂ r) + c·m`（`r ≥ 2`）⟹ `T(m,r) ≤ T(m,1) + c·m·log* r`。 -/
theorem iter_logStar {T : ℕ → ℕ → ℕ} {c : ℕ}
    (hT : ∀ m r, 2 ≤ r → T m r ≤ T m (Nat.log2 r) + c * m) :
    ∀ m r, 1 ≤ r → T m r ≤ T m 1 + c * m * lgStar r := by
  intro m r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro h1
    rcases Nat.lt_or_ge r 2 with hlt | hge
    · have hr : r = 1 := by omega
      subst hr
      rw [lgStar_one, Nat.mul_zero, Nat.add_zero]
    · have hpos : 1 ≤ Nat.log2 r := log2_pos_of_two_le hge
      have hlt : Nat.log2 r < r := (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
      have ih' := ih (Nat.log2 r) hlt hpos
      have hstep := hT m r hge
      have hrec : lgStar r = lgStar (Nat.log2 r) + 1 := by
        rw [lgStar_eq r, if_neg (by omega)]
        show 1 + lgStar (Nat.log2 r) = lgStar (Nat.log2 r) + 1
        omega
      rw [hrec]
      have harith : c * m * (lgStar (Nat.log2 r) + 1) = c * m * lgStar (Nat.log2 r) + c * m := by
        ring
      omega

/-- 递推前提非空：取 `T m r := c·m·log* r` 时前提成立。 -/
theorem iter_premise_demo (c m : ℕ) {r : ℕ} (h : 2 ≤ r) :
    c * m * lgStar r ≤ c * m * lgStar (Nat.log2 r) + c * m := by
  have hrec : lgStar r = lgStar (Nat.log2 r) + 1 := by
    rw [lgStar_eq r, if_neg (by omega)]
    show 1 + lgStar (Nat.log2 r) = lgStar (Nat.log2 r) + 1
    omega
  rw [hrec, Nat.mul_add, Nat.mul_one]

/-- 迭代机制在该族上触发：`c·m·log* r ≤ c·m·log* 1 + c·m·log* r`。 -/
theorem iter_demo (c m r : ℕ) (h1 : 1 ≤ r) :
    c * m * lgStar r ≤ c * m * lgStar 1 + c * m * lgStar r :=
  iter_logStar (T := fun m r => c * m * lgStar r) (c := c)
    (fun m r h => iter_premise_demo c m h) m r h1

end Session

end DLMST
