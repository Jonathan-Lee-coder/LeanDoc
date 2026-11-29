import DLMST.ChargeInj
import DLMST.LSSRun

/-!
# 第四百二十八批：按层最小额度的轨迹求和（ChargeSum）

第 424–427 批把**一次查找**的代价拆到「同层步 + 升层步」并按层记账：
`dep ≤ Σ_ℓ min (tpow ℓ) (2|V| / tpow ℓ) + log* |V|`（第 427 批
`dep_le_sum_min_add_lgStar`）。本批把这条**逐查找**账推到**运行与轨迹**两层，
并补上塔的几何和与闭式：

* **状态级（不假 `MassInv S.p S.sz`）**：`dep ≤ minSum |V| + log* |V|`，
  其中层类计数以显式假设 `hcls : levelClass ℓ 的计数 ≤ 2|V| / tpow ℓ` 输入——
  这样它在**压缩后的状态**上也成立（`sz` 在压缩下不变，第 398 批已机检
  `MassInv S.p S.sz` **不被压缩保持**，所以这里刻意绕开它）；
* **串级**：`costRun ≤ |l| · minBound |V|`（`minBound N := minSum N + log* N + 1`），
  对查找串归纳，状态随 `PSS.compress` 推进（`sz` 不变，假设可搬运）；
* **`LSS` 级**：`LSS.costRun ≤ |l| · minBound |V|`——`hcls` 由冻结森林的
  `SizeInv f sz`／`OrbitAcyclic f`／`MassInv f sz`（`L.sinv`／`L.acf`／`L.mass`）
  经第 426 批 `levelClass_card_le` 一次供给，整个运行都有效（`f`/`sz` 不随查找变）；
* **轨迹级**：`LTrace.cost ≤ len · minBound |V|`（查找步用上一条，合并步用
  `1 ≤ minBound`）；
* **塔的几何和**：`2x ≤ 2^x`（`x ≥ 1`）、`2·tpow j ≤ tpow (j+1)`、
  `Σ_{j<m} tpow j ≤ 2·tpow (m-1)`；
* **闭式**：`minSum N ≤ 2N`（`N ≥ 1`，因为 `tpow ℓ ≤ |V|` 对所有
  `ℓ ≤ log* N` 成立，求和后由几何界收口），于是
  **`cost ≤ len · (2|V| + log* |V| + 1)`**——与第 405 批
  `cost ≤ 2·len + |V|·log₂|V|` **并列**（两界取小，`LTrace.cost_le_min`）。

**边界（诚实）**：按层额度是**逐查找**量，跨查找**不衰减**：本批给出的闭式
`len·(2|V| + log*|V| + 1)` 对 `len ≥ 1` 被第 405 批的摊销账 `2len + |V|log₂|V|`
支配，所以本批**不是** `O(m α)`。真正把 α 收口的**块融合记账**（每层同层步在
森林增长下至多引发「块规模翻倍」，跨查找求和 `Σ_ℓ #块 ≤ 4|V|`，再接第 395/407 批
的 `T(m,r)`／`iter_logStar`）**仍未写**（~250–400 行，3–4 批）。`MassInv` 仅在
冻结森林层显式使用；无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 塔的几何和 -/

/-- 初等指数界：`1 ≤ x ⟹ 2x ≤ 2^x`。 -/
theorem two_mul_le_pow : ∀ x : ℕ, 1 ≤ x → 2 * x ≤ 2 ^ x
  | 0, h => absurd h (by omega)
  | 1, _ => by norm_num
  | (x + 1) + 1, _ => by
    have ih : 2 * (x + 1) ≤ 2 ^ (x + 1) := two_mul_le_pow (x + 1) (by omega)
    have h2 : 2 ≤ 2 ^ (x + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (x + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * (x + 2) = 2 * (x + 1) + 2 := by ring
      _ ≤ 2 ^ (x + 1) + 2 ^ (x + 1) := by omega
      _ = 2 ^ (x + 2) := by rw [Nat.pow_succ]; ring

/-- 塔相邻两项翻倍：`2·tpow j ≤ tpow (j+1)`。 -/
theorem two_mul_tpow_le (j : ℕ) : 2 * tpow j ≤ tpow (j + 1) :=
  two_mul_le_pow (tpow j) (tpow_pos j)

/-- 塔的几何和：`Σ_{j<m} tpow j ≤ 2·tpow (m-1)`（`m = 0` 时右端为 `2·tpow 0`）。 -/
theorem geom_tpow_le_pred (m : ℕ) :
    (∑ j ∈ Finset.range m, tpow j) ≤ 2 * tpow (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    show (∑ j ∈ Finset.range m, tpow j) + tpow m ≤ 2 * tpow (m + 1 - 1)
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0
      simp [tpow]
    · rw [Nat.add_sub_cancel]
      have h2 : 2 * tpow (m - 1) ≤ tpow m := by
        rw [← Nat.succ_pred_eq_of_pos hm]
        exact two_mul_tpow_le (m - 1)
      omega

/-! ## 每层取小额度的总和 -/

/-- 每层取小额度的总和：`Σ_{ℓ ≤ log* N} min (tpow ℓ) (2N / tpow ℓ)`。 -/
def minSum (N : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range (lgStar N + 1), min (tpow ℓ) (2 * N / tpow ℓ)

/-- 单次查找的层口径总预算：`minSum N + log* N + 1`。 -/
def minBound (N : ℕ) : ℕ := minSum N + lgStar N + 1

/-- **闭式**：`minSum N ≤ 2N`（`N ≥ 1`）：层数封顶 `log* N`，`tpow ℓ ≤ N`，
几何和收口。 -/
theorem minSum_le_two_card {N : ℕ} (hN : 1 ≤ N) : minSum N ≤ 2 * N := by
  have h1 : minSum N ≤ ∑ ℓ ∈ Finset.range (lgStar N + 1), tpow ℓ := by
    show (∑ ℓ ∈ Finset.range (lgStar N + 1),
        min (tpow ℓ) (2 * N / tpow ℓ)) ≤ _
    exact Finset.sum_le_sum (fun ℓ _ => min_le_left _ _)
  have h2 : (∑ ℓ ∈ Finset.range (lgStar N + 1), tpow ℓ)
      ≤ 2 * tpow (lgStar N + 1 - 1) := geom_tpow_le_pred _
  rw [Nat.add_sub_cancel] at h2
  have h3 : tpow (lgStar N) ≤ N := tpow_le_of_lgStar_le (lgStar N) N hN le_rfl
  omega

/-- `minBound` 至少为 1。 -/
theorem one_le_minBound (N : ℕ) : 1 ≤ minBound N := by
  unfold minBound
  omega

/-! ## 状态级：按层最小额度的链长界 -/

/-- **状态级**：只经层类计数假设（不假 `MassInv S.p S.sz`），
    `dep ≤ minSum |V| + log* |V|`。 -/
theorem dep_le_minSum_of_levelClass (S : PSS V) (x : V)
    (hcls : ∀ ℓ, (levelClass S.sz ℓ).card ≤ 2 * Fintype.card V / tpow ℓ) :
    dep S.p S.ac x ≤ minSum (Fintype.card V) + lgStar (Fintype.card V) := by
  have h1 := dep_le_sameLev_add_lgStar S x
  have h2 : sameLevCount S x ≤ minSum (Fintype.card V) := by
    rw [sameLevCount_eq_sum]
    show (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), sameLevAt S x ℓ)
      ≤ ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
          min (tpow ℓ) (2 * Fintype.card V / tpow ℓ)
    exact Finset.sum_le_sum (fun ℓ _ =>
      le_min (sameLevAt_le_tpow S x ℓ)
        (le_trans (sameLevAt_le_levelClass S x ℓ) (hcls ℓ)))
  omega

/-! ## 串级 -/

/-- **串级**：`costRun ≤ |l| · minBound |V|`（状态随压缩推进，`sz` 不变）。 -/
theorem costRun_le_of_levelClass (S : PSS V) (l : List V)
    (hcls : ∀ ℓ, (levelClass S.sz ℓ).card ≤ 2 * Fintype.card V / tpow ℓ) :
    costRun S l ≤ l.length * minBound (Fintype.card V) := by
  induction l generalizing S with
  | nil => simp [costRun]
  | cons x xs ih =>
    have hcls' : ∀ ℓ, (levelClass (S.compress x).sz ℓ).card
        ≤ 2 * Fintype.card V / tpow ℓ := fun ℓ => hcls ℓ
    have hstep : costFind S x ≤ minBound (Fintype.card V) := by
      show dep S.p S.ac x + 1 ≤ minBound (Fintype.card V)
      have h := dep_le_minSum_of_levelClass S x hcls
      unfold minBound
      omega
    have hih : costRun (S.compress x) xs ≤ xs.length * minBound (Fintype.card V) :=
      ih (S.compress x) hcls'
    show costFind S x + costRun (S.compress x) xs
      ≤ (x :: xs).length * minBound (Fintype.card V)
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-! ## `LSS` 级 -/

/-- **`LSS` 级**：`LSS.costRun ≤ |l| · minBound |V|`——层类计数由冻结森林
    （`f`/`sz` 不随查找变）一次供给。 -/
theorem LSS.costRun_le (L : LSS V) (l : List V) :
    L.costRun l ≤ l.length * minBound (Fintype.card V) := by
  rw [LSS.costRun_eq L l]
  refine costRun_le_of_levelClass L.toPSS l (fun ℓ => ?_)
  show (levelClass L.toPSS.sz ℓ).card ≤ 2 * Fintype.card V / tpow ℓ
  exact levelClass_card_le L.sinv L.acf L.mass ℓ

/-- **`LSS` 级闭式**：`costRun ≤ |l| · (2|V| + log* |V| + 1)`。 -/
theorem LSS.costRun_le_two_card (L : LSS V) (l : List V) (hV : 1 ≤ Fintype.card V) :
    L.costRun l ≤ l.length * (2 * Fintype.card V + lgStar (Fintype.card V) + 1) := by
  have h := LSS.costRun_le L l
  have h2 := minSum_le_two_card hV
  unfold minBound at h
  calc L.costRun l ≤ l.length * (minSum (Fintype.card V) + lgStar (Fintype.card V) + 1) := h
    _ ≤ l.length * (2 * Fintype.card V + lgStar (Fintype.card V) + 1) :=
        Nat.mul_le_mul_left _ (by omega)

/-! ## 轨迹级 -/

/-- **轨迹级**：`cost ≤ len · minBound |V|`。 -/
theorem LTrace.cost_le_persplit {L L' : LSS V} (t : LTrace L L') :
    t.cost ≤ t.len * minBound (Fintype.card V) := by
  induction t with
  | nil => simp [LTrace.cost, LTrace.len]
  | finds L l rest ih =>
    simp only [LTrace.cost, LTrace.len]
    have h1 := LSS.costRun_le L l
    rw [Nat.add_mul]
    omega
  | links L a b ha hb hab hle hcard rest ih =>
    simp only [LTrace.cost, LTrace.len]
    have hB := one_le_minBound (Fintype.card V)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **轨迹级闭式**：`cost ≤ len · (2|V| + log* |V| + 1)`。 -/
theorem LTrace.cost_le_persplit_two_card {L L' : LSS V} (t : LTrace L L')
    (hV : 1 ≤ Fintype.card V) :
    t.cost ≤ t.len * (2 * Fintype.card V + lgStar (Fintype.card V) + 1) := by
  have h := LTrace.cost_le_persplit t
  have h2 := minSum_le_two_card hV
  unfold minBound at h
  calc t.cost ≤ t.len * (minSum (Fintype.card V) + lgStar (Fintype.card V) + 1) := h
    _ ≤ t.len * (2 * Fintype.card V + lgStar (Fintype.card V) + 1) :=
        Nat.mul_le_mul_left _ (by omega)

/-- **两界取小**：摊销秩账（第 405 批）与逐查找层账并列。 -/
theorem LTrace.cost_le_min {L L' : LSS V} (t : LTrace L L') :
    t.cost ≤ min (2 * t.len + Fintype.card V * Nat.log2 (Fintype.card V))
      (t.len * minBound (Fintype.card V)) :=
  le_min (LTrace.cost_le t) (LTrace.cost_le_persplit t)

end Session

/-! ## 非空实例 -/

namespace ChargeSumDemo

open Session

/-- `Fin 2` 上的额度：`1 + 2 = 3`。 -/
theorem minSum_two : minSum 2 = 3 := by decide

/-- `Fin 4` 上的额度：`1 + 2 + 2 = 5`。 -/
theorem minSum_four : minSum 4 = 5 := by decide

/-- `minBound 2 = 3 + 1 + 1 = 5`。 -/
theorem minBound_two : minBound 2 = 5 := by decide

/-- 闭式在该实例上触发：`3 ≤ 4`。 -/
theorem minSum_two_card : minSum 2 ≤ 2 * 2 := minSum_le_two_card (by norm_num)

/-- 平坦双层态上两连查找的串级账。 -/
theorem flat_run_bound :
    LSSDemo.flatLSS.costRun [0, 1] ≤ 2 * minBound (Fintype.card (Fin 2)) :=
  LSSDemo.flatLSS.costRun_le [0, 1]

/-- 示例轨迹（合并 → 查找）的轨迹级账。 -/
theorem demo_trace_bound :
    LSSRunDemo.demoTrace.cost ≤ LSSRunDemo.demoTrace.len * minBound (Fintype.card (Fin 2)) :=
  LTrace.cost_le_persplit LSSRunDemo.demoTrace

/-- 同一轨迹的两界取小。 -/
theorem demo_trace_min :
    LSSRunDemo.demoTrace.cost
      ≤ min (2 * LSSRunDemo.demoTrace.len + Fintype.card (Fin 2) * Nat.log2 (Fintype.card (Fin 2)))
          (LSSRunDemo.demoTrace.len * minBound (Fintype.card (Fin 2))) :=
  LTrace.cost_le_min LSSRunDemo.demoTrace

end ChargeSumDemo

end DLMST
