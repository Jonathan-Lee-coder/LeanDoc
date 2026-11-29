import DLMST.ChargeSum

/-!
# 第四百二十九批：`log*` 收口的两个静态因子（WindowChain）

把第 428 批的逐查找账升级成 `O((m+n) log* n)`，只差**跨查找的同层步计数**。
本批先机检这条路线需要的**两个静态因子**（都是「常数 × 层」的具体数字）：

1. **窗口内翻倍链长 ≤ 窗口指数**（`doubling_chain_window`）：长度 `k` 的自然数序列
   若每步翻倍（`2·f i ≤ f (i+1)`）且全部落在窗口 `[a, 2^a)` 内（`a ≥ 1`），则
   `k ≤ a`。这是「同一顶点在同一层被反复压缩」的**计数核心**：
   父规模在窗口 `[tpow ℓ, 2^tpow ℓ) = [tpow ℓ, tpow (ℓ+1))` 内逐次翻倍，
   至多 `tpow ℓ` 次；
2. **第 ℓ 层同层容量**（`sameLevNodes`）：父非己、自身层与父层都等于 `ℓ` 的点集，
   是层类子集，故 `(sameLevNodes ℓ).card · tpow ℓ ≤ 2·|V|`（接第 426 批
   `levelClass_card_mul_le`）；逐层求和得
   **`Σ_{ℓ ≤ log* |V|} (sameLevNodes ℓ).card · tpow ℓ ≤ 2|V|·(log* |V| + 1)`**。

两项相乘的图景（本批只给出静态数字，**跨查找的轨迹计数**仍未写）：
同一顶点的同层步都发生在它**自身固定的层**（非根规模冻结），且父规模逐次翻倍 ⇒
每层 `ℓ` 的同层步总数 ≤ `#(层 ℓ 的点) · tpow ℓ`；对所有层求和 ⇒ **同层步总数
≤ 2|V|·(log*+1)**；再把每次查找内 `≤ log*` 的升层步（第 424 批）按查找数乘开，
即得 `O((m+n) log* n)` 的总账。

**边界（诚实）**：本批是静态计数（链长引理 + 逐层容量与求和），
**跨查找的事件计数本身**——沿 `LTrace` 逐次压缩记录「同一顶点的父规模序列是
翻倍链」并把每次同层步落到 `(顶点, 层)` 对——**仍未写**（~150–250 行，2 批）；
`MassInv` 为显式假设；无 RAM 计时；义务 4 不变；结论仍「可信，未确认」。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 窗口内翻倍链 -/

/-- **窗口内翻倍链长 ≤ 窗口指数**：`a ≤ f i < 2^a`、`2·f i ≤ f (i+1)`（`i < k`）
    ⇒ `k ≤ a`。 -/
theorem doubling_chain_window (a k : ℕ) (ha : 1 ≤ a) (f : ℕ → ℕ)
    (hstep : ∀ i < k, 2 * f i ≤ f (i + 1))
    (hlo : ∀ i < k, a ≤ f i)
    (hhi : ∀ i < k, f i < 2 ^ a) : k ≤ a := by
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0
    exact Nat.zero_le _
  · have hpow : ∀ i ≤ k, 2 ^ i * a ≤ f i := by
      intro i hi
      induction i with
      | zero =>
        show 2 ^ 0 * a ≤ f 0
        simpa using hlo 0 hk
      | succ i ih =>
        have hi' : i ≤ k := by omega
        have hik : i < k := by omega
        have h1 := ih hi'
        have h2 := hstep i hik
        calc 2 ^ (i + 1) * a = 2 * (2 ^ i * a) := by rw [Nat.pow_succ]; ring
          _ ≤ 2 * f i := by omega
          _ ≤ f (i + 1) := h2
    have hlast : 2 ^ (k - 1) * a ≤ f (k - 1) := hpow (k - 1) (by omega)
    have hlt : f (k - 1) < 2 ^ a := hhi (k - 1) (by omega)
    have hmul : 2 ^ (k - 1) * a < 2 ^ a := lt_of_le_of_lt hlast hlt
    have hle : 2 ^ (k - 1) ≤ 2 ^ (k - 1) * a := Nat.le_mul_of_pos_right _ (by omega)
    have hlt2 : 2 ^ (k - 1) < 2 ^ a := lt_of_le_of_lt hle hmul
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
    omega

/-! ## 逐层同层容量 -/

/-- **同层可压缩点集**：父非己、自身层与父层相同且都等于 `ℓ`。 -/
noncomputable def sameLevNodes (S : PSS V) (ℓ : ℕ) : Finset V :=
  Finset.univ.filter (fun v => S.p v ≠ v ∧ lev S.sz v = ℓ ∧ lev S.sz (S.p v) = ℓ)

/-- 同层点集的成员刻画。 -/
theorem mem_sameLevNodes {S : PSS V} {ℓ : ℕ} {v : V} :
    v ∈ sameLevNodes S ℓ ↔ (S.p v ≠ v ∧ lev S.sz v = ℓ ∧ lev S.sz (S.p v) = ℓ) := by
  unfold sameLevNodes
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- 同层点集是层类子集。 -/
theorem sameLevNodes_le_levelClass (S : PSS V) (ℓ : ℕ) :
    (sameLevNodes S ℓ).card ≤ (levelClass S.sz ℓ).card := by
  apply Finset.card_le_card
  intro v hv
  rw [mem_sameLevNodes] at hv
  rw [mem_levelClass]
  exact hv.2.1

/-- **第 ℓ 层同层容量**：`(sameLevNodes ℓ).card · tpow ℓ ≤ 2|V|`（接第 426 批）。 -/
theorem sameLevNodes_mul_le (S : PSS V) (hmass : MassInv S.p S.sz) (ℓ : ℕ) :
    (sameLevNodes S ℓ).card * tpow ℓ ≤ 2 * Fintype.card V :=
  calc (sameLevNodes S ℓ).card * tpow ℓ
      ≤ (levelClass S.sz ℓ).card * tpow ℓ :=
        Nat.mul_le_mul_right _ (sameLevNodes_le_levelClass S ℓ)
    _ ≤ 2 * Fintype.card V := levelClass_card_mul_le S.inv S.ac hmass ℓ

/-- **逐层容量之和**：`Σ_{ℓ ≤ log*} #(sameLevNodes ℓ)·tpow ℓ ≤ 2|V|·(log*+1)`。 -/
theorem sum_sameLevNodes_mul_le (S : PSS V) (hmass : MassInv S.p S.sz) :
    (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
        (sameLevNodes S ℓ).card * tpow ℓ)
      ≤ 2 * Fintype.card V * (lgStar (Fintype.card V) + 1) := by
  have h1 : (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
        (sameLevNodes S ℓ).card * tpow ℓ)
      ≤ ∑ _ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), 2 * Fintype.card V :=
    Finset.sum_le_sum (fun ℓ _ => sameLevNodes_mul_le S hmass ℓ)
  have h2 : (∑ _ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), 2 * Fintype.card V)
      = 2 * Fintype.card V * (lgStar (Fintype.card V) + 1) := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  omega

/-! ## `LSS` 版（容量由冻结森林一次供给） -/

/-- `LSS` 版：第 ℓ 层同层容量。 -/
theorem LSS.sameLevNodes_mul_le (L : LSS V) (ℓ : ℕ) :
    (sameLevNodes L.toPSS ℓ).card * tpow ℓ ≤ 2 * Fintype.card V :=
  calc (sameLevNodes L.toPSS ℓ).card * tpow ℓ
      ≤ (levelClass L.toPSS.sz ℓ).card * tpow ℓ :=
        Nat.mul_le_mul_right _ (sameLevNodes_le_levelClass L.toPSS ℓ)
    _ ≤ 2 * Fintype.card V := LSS.levelClass_card_mul_le L ℓ

/-- `LSS` 版：逐层容量之和。 -/
theorem LSS.sum_sameLevNodes_mul_le (L : LSS V) :
    (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
        (sameLevNodes L.toPSS ℓ).card * tpow ℓ)
      ≤ 2 * Fintype.card V * (lgStar (Fintype.card V) + 1) := by
  have h1 : (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
        (sameLevNodes L.toPSS ℓ).card * tpow ℓ)
      ≤ ∑ _ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), 2 * Fintype.card V :=
    Finset.sum_le_sum (fun ℓ _ => LSS.sameLevNodes_mul_le L ℓ)
  have h2 : (∑ _ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), 2 * Fintype.card V)
      = 2 * Fintype.card V * (lgStar (Fintype.card V) + 1) := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  omega

end Session

/-! ## 非空实例 -/

namespace WindowChainDemo

open Session

/-- 窗口 `[4, 16)` 内的翻倍链 `4, 8` 长 2，`2 ≤ 4`。 -/
theorem chain_demo : 2 ≤ 4 :=
  doubling_chain_window 4 2 (by norm_num) (fun i => 4 * 2 ^ i)
    (by intro i hi; interval_cases i <;> norm_num)
    (by intro i hi; interval_cases i <;> norm_num)
    (by intro i hi; interval_cases i <;> norm_num)

/-- `Fin 4` 常函数态：第 0 层容量（`MassInv` 实例来自第 396 批）。 -/
theorem s4_sameLevNodes_mul_le :
    (sameLevNodes ChargeInjDemo.S4 0).card * tpow 0 ≤ 2 * Fintype.card (Fin 4) :=
  sameLevNodes_mul_le ChargeInjDemo.S4 demo_mass 0

/-- `Fin 4` 常函数态上的逐层容量之和。 -/
theorem s4_sum_le :
    (∑ ℓ ∈ Finset.range (lgStar (Fintype.card (Fin 4)) + 1),
        (sameLevNodes ChargeInjDemo.S4 ℓ).card * tpow ℓ)
      ≤ 2 * Fintype.card (Fin 4) * (lgStar (Fintype.card (Fin 4)) + 1) :=
  sum_sameLevNodes_mul_le ChargeInjDemo.S4 demo_mass

/-- 平坦双层态上的逐层容量之和（`LSS` 版）。 -/
theorem flat_sum_le :
    (∑ ℓ ∈ Finset.range (lgStar (Fintype.card (Fin 2)) + 1),
        (sameLevNodes LSSDemo.flatLSS.toPSS ℓ).card * tpow ℓ)
      ≤ 2 * Fintype.card (Fin 2) * (lgStar (Fintype.card (Fin 2)) + 1) :=
  LSS.sum_sameLevNodes_mul_le LSSDemo.flatLSS

end WindowChainDemo

end DLMST
