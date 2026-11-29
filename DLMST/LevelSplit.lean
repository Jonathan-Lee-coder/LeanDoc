import DLMST.IdxSplit

/-!
# 第四百二十五批：同层残量按层拆分（LevelSplit）

第 424 批把一次查找的链长拆成「同层步 + 升层步」，残量集中在 `sameLevCount`。
本批把这个残量**再按层拆开**，并给每一层的同层步数一个窗口上界：

* **`countP_eq_zero`**：逐点皆假 ⟹ 计数为零；
* **`countP_le_of_imp_lt`**：只在 `k < N` 上成立的逐点蕴涵也够（424 的
  `countP_le_of_imp` 是无界版本，窗口论证需要带界版本）；
* **`countP_eq_sum_range`**：若 `f k < B`（`k < N`），则 `countP Q N` 恰为
  按值 `f k = ℓ` 分类的计数之和（`ℓ ∈ range B`）——把一维计数拆成「层的直方图」；
* **`lev_window_from`**：**任意起点的同层窗口**——`a ≤ b ≤ dep` 且两层都等于 `ℓ`
  ⟹ `b - a < tpow ℓ`（410 批的 `orbit_same_window_lt` 只从查找起点起算；这里从
  任意轨道点 `a` 起算，靠 `orbit_add` 平移、靠 `dep_min` 在 `a + i < b ≤ dep`
  处取翻倍）；
* **`countP_window`**：区间指示计数恰为 `min N (a+L) - a`（窗口里至多 `L` 个点），
  配 `window_sub_le` 得 `≤ L`；
* **`sameLevAt`**：一次查找中**停在第 `ℓ` 层**的同层步数；
* **`sameLevAt_le_tpow`**：**第 `ℓ` 层的同层步数 `< tpow ℓ`**——同层步让规模在
  窗口 `[tpow ℓ, tpow (ℓ+1))` 里翻倍，最多翻 `tpow ℓ` 次（配 410 批的块大小界，
  这是 Tarjan 充电里「每层只收一个几何级数」的输入）；
* **`sameLevCount_eq_sum`**：`sameLevCount = Σ_{ℓ ≤ log* |V|} sameLevAt ℓ`；
* **`sameLevCount_le_sum_tpow`**：`sameLevCount ≤ Σ_{ℓ ≤ log* |V|} tpow ℓ`；
* **`dep_le_sum_tpow_add_lgStar`**：`dep ≤ Σ tpow + log* |V|`（424 的 `dep ≤
  sameLev + log*` 换到按层口径）；
* `LSS` 包装：`LSS.sameLevAt_le_tpow`／`LSS.sameLevCount_le_sum_tpow`。

实例（均非空洞）：`Fin 8` 链 `1→0` 的查找——`sameLevAt S8 1 2 = 1`（该查找唯一
的同层步落在层 `2`）且 `1 < tpow 2 = 4`；`sameLevAt S8 1 3 = 0`（层 3 上没有同层步）；
平坦态全零；`Fin 16` 的 `SE.compress 2`（升层，同层步为零）上按层界与总和界落位；
总和恒等式 `sameLevCount S8 1 = Σ sameLevAt` 落位。

**边界（诚实）**：本批是**单次查找内的按层分解**。「把 `Σ tpow` 换成跨查找的
`#块(ℓ) ≤ |V| / tpow ℓ` 记账」——即真正给出 `O(m α)` 的**轨迹求和／`T(m,r)`
递推——仍未写**（~200–400 行，3–4 批）；本批不含 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 计数工具：带界版本与按值拆分 -/

/-- 逐点皆假 ⟹ 计数为零。 -/
theorem countP_eq_zero {Q : ℕ → Prop} [DecidablePred Q] :
    ∀ {N : ℕ}, (∀ k < N, ¬ Q k) → countP Q N = 0
  | 0, _ => rfl
  | N + 1, h => by
    have ih := countP_eq_zero (Q := Q) (N := N) (fun k hk => h k (Nat.lt_succ_of_lt hk))
    rw [show countP Q (N + 1) = countP Q N + (if Q N then 1 else 0) from rfl, ih,
      if_neg (h N (Nat.lt_succ_self N))]

/-- **带界蕴涵单调**：只在 `k < N` 上成立的逐点蕴涵也够。 -/
theorem countP_le_of_imp_lt {Q Q' : ℕ → Prop} [DecidablePred Q] [DecidablePred Q'] :
    ∀ {N : ℕ}, (∀ k < N, Q k → Q' k) → countP Q N ≤ countP Q' N
  | 0, _ => le_rfl
  | N + 1, h => by
    have ih := countP_le_of_imp_lt (Q := Q) (Q' := Q') (N := N)
      (fun k hk => h k (Nat.lt_succ_of_lt hk))
    rw [show countP Q (N + 1) = countP Q N + (if Q N then 1 else 0) from rfl,
      show countP Q' (N + 1) = countP Q' N + (if Q' N then 1 else 0) from rfl]
    by_cases hq : Q N
    · rw [if_pos hq, if_pos (h N (Nat.lt_succ_self N) hq)]
      omega
    · rw [if_neg hq]
      split_ifs <;> omega

/-- **按值拆分**：`f k < B`（`k < N`）时，计数是按 `f` 值分类的计数之和。 -/
theorem countP_eq_sum_range {Q : ℕ → Prop} [DecidablePred Q] {f : ℕ → ℕ} {B : ℕ} :
    ∀ {N : ℕ}, (∀ k < N, f k < B) →
      countP Q N = ∑ ℓ ∈ Finset.range B, countP (fun k => Q k ∧ f k = ℓ) N
  | 0, _ => by
    show 0 = Finset.sum (Finset.range B) (fun _ => (0 : ℕ))
    rw [Finset.sum_const, smul_zero]
  | N + 1, hB => by
    have hB' : ∀ k < N, f k < B := fun k hk => hB k (Nat.lt_succ_of_lt hk)
    have ih := countP_eq_sum_range (Q := Q) (f := f) (B := B) (N := N) hB'
    rw [show countP Q (N + 1) = countP Q N + (if Q N then 1 else 0) from rfl, ih]
    rw [show (∑ ℓ ∈ Finset.range B, countP (fun k => Q k ∧ f k = ℓ) (N + 1))
        = ∑ ℓ ∈ Finset.range B, (countP (fun k => Q k ∧ f k = ℓ) N
            + (if Q N ∧ f N = ℓ then 1 else 0)) from
      Finset.sum_congr rfl (fun ℓ _ => rfl)]
    rw [Finset.sum_add_distrib]
    congr 1
    have hmem : f N ∈ Finset.range B := Finset.mem_range.mpr (hB N (Nat.lt_succ_self N))
    by_cases hq : Q N
    · rw [if_pos hq]
      have hsum : (∑ ℓ ∈ Finset.range B, (if Q N ∧ f N = ℓ then 1 else 0))
          = ∑ ℓ ∈ Finset.range B, (if f N = ℓ then 1 else 0) :=
        Finset.sum_congr rfl (fun ℓ _ => by simp [hq])
      rw [hsum, Finset.sum_ite_eq (Finset.range B) (f N) (fun _ => (1 : ℕ)), if_pos hmem]
    · rw [if_neg hq]
      symm
      refine Finset.sum_eq_zero (fun ℓ _ => ?_)
      simp [hq]

/-! ## 任意起点的同层窗口 -/

/-- **任意起点的同层窗口**：`a ≤ b ≤ dep`、两层都是 `ℓ` ⟹ `b - a < tpow ℓ`。 -/
theorem lev_window_from (S : PSS V) (x : V) {a b ℓ : ℕ} (hab : a ≤ b)
    (hb : b ≤ dep S.p S.ac x)
    (ha : lev S.sz (orbit S.p a x) = ℓ)
    (hbv : lev S.sz (orbit S.p b x) = ℓ) :
    b - a < tpow ℓ := by
  have hN : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  have hpos_b : 1 ≤ S.sz (orbit S.p b x) := S.inv.pos _
  have hpos_a : 1 ≤ S.sz (orbit S.p a x) := S.inv.pos _
  have hd : ∀ i < b - a, 2 * S.sz (orbit S.p (a + i) x) ≤ S.sz (orbit S.p (a + (i + 1)) x) := by
    intro i hi
    have hai : a + i < dep S.p S.ac x := by omega
    have hstep : 2 * S.sz (orbit S.p (a + i) x)
        ≤ S.sz (S.p (orbit S.p (a + i) x)) :=
      S.inv.doub _ (dep_min S.ac x hai)
    rw [show a + (i + 1) = a + i + 1 from by omega, orbit_succ]
    exact hstep
  have h0 : tpow ℓ ≤ S.sz (orbit S.p (a + 0) x) := by
    have h := lev_spec (sz := S.sz) (v := orbit S.p a x) hpos_a
    rw [ha] at h
    simpa using h
  have hgrowth : tpow ℓ * 2 ^ (b - a) ≤ S.sz (orbit S.p (a + (b - a)) x) :=
    two_pow_mul_le_of_double (f := fun i => S.sz (orbit S.p (a + i) x)) hd h0
  have hlt : S.sz (orbit S.p (a + (b - a)) x) < tpow (ℓ + 1) := by
    have h := lev_lt (sz := S.sz) (v := orbit S.p b x) hpos_b
    rw [hbv, hN] at h
    exact h
  rw [show tpow (ℓ + 1) = 2 ^ tpow ℓ from rfl] at hlt
  have h3 : tpow ℓ * 2 ^ (b - a) < 2 ^ tpow ℓ := lt_of_le_of_lt hgrowth hlt
  by_contra hge
  push Not at hge
  have hmono : 2 ^ tpow ℓ ≤ 2 ^ (b - a) := Nat.pow_le_pow_right (by norm_num) hge
  have hmul : 2 ^ (b - a) ≤ tpow ℓ * 2 ^ (b - a) := by
    have := Nat.mul_le_mul_right (2 ^ (b - a)) (tpow_pos ℓ)
    simpa using this
  omega

/-- 窗口指示计数：恰为 `min N (a+L) - a`。 -/
theorem countP_window (a L : ℕ) :
    ∀ {N : ℕ}, countP (fun k => a ≤ k ∧ k < a + L) N = min N (a + L) - a
  | 0 => by
    show 0 = min 0 (a + L) - a
    rw [Nat.min_eq_left (Nat.zero_le _)]
    omega
  | N + 1 => by
    have ih := countP_window a L (N := N)
    rw [show countP (fun k => a ≤ k ∧ k < a + L) (N + 1)
        = countP (fun k => a ≤ k ∧ k < a + L) N
          + (if a ≤ N ∧ N < a + L then 1 else 0) from rfl, ih]
    by_cases haN : a ≤ N
    · by_cases hNL : N < a + L
      · rw [if_pos ⟨haN, hNL⟩,
          Nat.min_eq_left (by omega : N ≤ a + L),
          Nat.min_eq_left (by omega : N + 1 ≤ a + L)]
        omega
      · rw [if_neg (by omega : ¬ (a ≤ N ∧ N < a + L)),
          Nat.min_eq_right (by omega : a + L ≤ N),
          Nat.min_eq_right (by omega : a + L ≤ N + 1)]
        omega
    · rw [if_neg (by omega : ¬ (a ≤ N ∧ N < a + L)),
        Nat.min_eq_left (by omega : N ≤ a + L),
        Nat.min_eq_left (by omega : N + 1 ≤ a + L)]
      omega

/-- 窗口长度界：`min N (a+L) - a ≤ L`。 -/
theorem window_sub_le (N a L : ℕ) : min N (a + L) - a ≤ L := by
  rcases le_total N (a + L) with h | h
  · rw [Nat.min_eq_left h]
    omega
  · rw [Nat.min_eq_right h]
    omega

/-! ## 按层的同层步计数 -/

/-- 一次查找中**停在第 `ℓ` 层**的同层步数（`lev k = lev (k+1) = ℓ`）。 -/
noncomputable def sameLevAt (S : PSS V) (x : V) (ℓ : ℕ) : ℕ :=
  countP (fun k => lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x)
    ∧ lev S.sz (orbit S.p k x) = ℓ) (dep S.p S.ac x)

/-- **每层窗口界**：第 `ℓ` 层上的同层步数 `< tpow ℓ`。 -/
theorem sameLevAt_le_tpow (S : PSS V) (x : V) (ℓ : ℕ) :
    sameLevAt S x ℓ ≤ tpow ℓ := by
  unfold sameLevAt
  by_cases hex : ∃ k, k < dep S.p S.ac x ∧ lev S.sz (orbit S.p k x) = ℓ
  · set a := Nat.find hex with ha
    have haP : a < dep S.p S.ac x ∧ lev S.sz (orbit S.p a x) = ℓ := by
      have h := Nat.find_spec hex
      rw [← ha] at h
      exact h
    have hb : countP (fun k => lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x)
        ∧ lev S.sz (orbit S.p k x) = ℓ) (dep S.p S.ac x)
        ≤ countP (fun k => a ≤ k ∧ k < a + tpow ℓ) (dep S.p S.ac x) := by
      refine countP_le_of_imp_lt (fun k hkdep hk => ?_)
      have hlevk : lev S.sz (orbit S.p k x) = ℓ := hk.2
      have hak : a ≤ k := by
        by_contra hlt
        push Not at hlt
        have hmin := Nat.find_min hex (m := k) (by rwa [ha] at hlt)
        exact hmin ⟨hkdep, hlevk⟩
      have hwin : k - a < tpow ℓ :=
        lev_window_from S x hak (Nat.le_of_lt hkdep) haP.2 hlevk
      omega
    calc countP (fun k => lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x)
          ∧ lev S.sz (orbit S.p k x) = ℓ) (dep S.p S.ac x)
        ≤ countP (fun k => a ≤ k ∧ k < a + tpow ℓ) (dep S.p S.ac x) := hb
      _ = min (dep S.p S.ac x) (a + tpow ℓ) - a := countP_window a (tpow ℓ)
      _ ≤ tpow ℓ := window_sub_le _ _ _
  · have hzero : countP (fun k => lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x)
        ∧ lev S.sz (orbit S.p k x) = ℓ) (dep S.p S.ac x) = 0 := by
      refine countP_eq_zero (fun k hk hq => ?_)
      exact hex ⟨k, hk, hq.2⟩
    rw [hzero]
    exact Nat.zero_le _

/-- **按层拆分恒等式**：`sameLevCount = Σ_{ℓ ≤ log* |V|} sameLevAt ℓ`。 -/
theorem sameLevCount_eq_sum (S : PSS V) (x : V) :
    sameLevCount S x
      = ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), sameLevAt S x ℓ := by
  unfold sameLevCount sameLevAt
  refine countP_eq_sum_range
    (Q := fun k => lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x))
    (f := fun k => lev S.sz (orbit S.p k x))
    (B := lgStar (Fintype.card V) + 1) (fun k hk => ?_)
  have h1 : lev S.sz (orbit S.p k x) ≤ lgStar (Fintype.card V) :=
    lev_chain_le_lgStar S x (Nat.le_of_lt hk)
  omega

/-- **总和界**：`sameLevCount ≤ Σ_{ℓ ≤ log* |V|} tpow ℓ`。 -/
theorem sameLevCount_le_sum_tpow (S : PSS V) (x : V) :
    sameLevCount S x ≤ ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), tpow ℓ := by
  rw [sameLevCount_eq_sum]
  exact Finset.sum_le_sum (fun ℓ _ => sameLevAt_le_tpow S x ℓ)

/-- **按层口径的链长界**：`dep ≤ Σ tpow + log* |V|`。 -/
theorem dep_le_sum_tpow_add_lgStar (S : PSS V) (x : V) :
    dep S.p S.ac x
      ≤ (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), tpow ℓ)
        + lgStar (Fintype.card V) := by
  have h1 := dep_le_sameLev_add_lgStar S x
  have h2 := sameLevCount_le_sum_tpow S x
  omega

/-- 双层态：每层窗口界（经 `toPSS`）。 -/
theorem LSS.sameLevAt_le_tpow (L : LSS V) (x : V) (ℓ : ℕ) :
    sameLevAt L.toPSS x ℓ ≤ tpow ℓ :=
  _root_.DLMST.Session.sameLevAt_le_tpow L.toPSS x ℓ

/-- 双层态：同层残量的总和界（经 `toPSS`）。 -/
theorem LSS.sameLevCount_le_sum_tpow (L : LSS V) (x : V) :
    sameLevCount L.toPSS x
      ≤ ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), tpow ℓ :=
  _root_.DLMST.Session.sameLevCount_le_sum_tpow L.toPSS x

end Session

/-! ## 实例：`Fin 8` 链 `1→0` 的同层步落在第 2 层 -/

namespace LevelSplitDemo

open Session

/-- `pB` 的 `PSS` 包装（与 424 批同一状态）。 -/
def S8 : PSS (Fin 8) :=
  ⟨IdxFailDemo.pB, IdxFailDemo.pBAcyclic, IdxFailDemo.szB, IdxFailDemo.pBInv⟩

theorem S8_p_one : S8.p (1 : Fin 8) = 0 := SameLevelDemo.pB_one

theorem S8_lev_one : lev S8.sz (1 : Fin 8) = 2 := IdxFailDemo.levB_one

theorem S8_lev_zero : lev S8.sz (0 : Fin 8) = 2 := IdxFailDemo.levB_zero

/-- 点 `1` 的首次不动点下标为 `1`。 -/
theorem depS8_one : dep S8.p S8.ac (1 : Fin 8) = 1 :=
  IdxSplitDemo.depS8_one

/-- **同层步落在第 2 层**：`sameLevAt S8 1 2 = 1`。 -/
theorem s8_level_two : sameLevAt S8 (1 : Fin 8) 2 = 1 := by
  unfold sameLevAt
  rw [depS8_one]
  refine countP_one_of ?_
  simp only [orbit_zero, orbit_one, Nat.zero_add]
  exact ⟨by rw [S8_lev_one, S8_p_one, S8_lev_zero], S8_lev_one⟩

/-- **第 3 层没有同层步**：`sameLevAt S8 1 3 = 0`。 -/
theorem s8_level_three : sameLevAt S8 (1 : Fin 8) 3 = 0 := by
  unfold sameLevAt
  rw [depS8_one]
  refine countP_one_of_not ?_
  simp only [orbit_zero, orbit_one, Nat.zero_add]
  intro h
  have h2 := h.2
  rw [S8_lev_one] at h2
  omega

/-- 该同层步数严格小于第 2 层的窗口 `tpow 2 = 4`。 -/
theorem s8_lt_tpow_two : sameLevAt S8 (1 : Fin 8) 2 < tpow 2 := by
  rw [s8_level_two, show tpow 2 = 4 from rfl]
  decide

/-- 总和恒等式在 `S8` 上落位。 -/
theorem s8_sum_eq : sameLevCount S8 (1 : Fin 8)
    = ∑ ℓ ∈ Finset.range (lgStar (Fintype.card (Fin 8)) + 1), sameLevAt S8 (1 : Fin 8) ℓ :=
  sameLevCount_eq_sum S8 1

/-- 总和界在 `S8` 上落位。 -/
theorem s8_sum_bound : sameLevCount S8 (1 : Fin 8)
    ≤ ∑ ℓ ∈ Finset.range (lgStar (Fintype.card (Fin 8)) + 1), tpow ℓ :=
  sameLevCount_le_sum_tpow S8 1

/-- 按层口径的链长界在 `S8` 上落位（`dep = 1`）。 -/
theorem s8_dep_bound :
    dep S8.p S8.ac (1 : Fin 8)
      ≤ (∑ ℓ ∈ Finset.range (lgStar (Fintype.card (Fin 8)) + 1), tpow ℓ)
        + lgStar (Fintype.card (Fin 8)) :=
  dep_le_sum_tpow_add_lgStar S8 1

/-! ## 平坦态：链长为零 ⟹ 每层计数为零 -/

/-- 平坦态每个层的同层步数为零。 -/
theorem flat_sameLevAt (ℓ : ℕ) : sameLevAt SizeLevDemo.flatPSS (0 : Fin 2) ℓ = 0 := by
  unfold sameLevAt
  rw [dep_eq_zero_of_fix SizeLevDemo.flatPSS.ac (x := (0 : Fin 2)) rfl]
  rfl

/-- 平坦态的总和界。 -/
theorem flat_sum_bound : sameLevCount SizeLevDemo.flatPSS (0 : Fin 2)
    ≤ ∑ ℓ ∈ Finset.range (lgStar (Fintype.card (Fin 2)) + 1), tpow ℓ :=
  sameLevCount_le_sum_tpow SizeLevDemo.flatPSS 0

/-! ## 升层态：`Fin 16` 的 `SE.compress 2` 上按层界与总和界 -/

/-- 升层态上每层窗口界（通用定理的落位）。 -/
theorem sev_level_bound (ℓ : ℕ) :
    sameLevAt (IdxTraceDemo.SE.compress 2) (2 : Fin 16) ℓ ≤ tpow ℓ :=
  sameLevAt_le_tpow (IdxTraceDemo.SE.compress 2) 2 ℓ

/-- 升层态的总和界。 -/
theorem sev_sum_bound : sameLevCount (IdxTraceDemo.SE.compress 2) (2 : Fin 16)
    ≤ ∑ ℓ ∈ Finset.range (lgStar (Fintype.card (Fin 16)) + 1), tpow ℓ :=
  sameLevCount_le_sum_tpow (IdxTraceDemo.SE.compress 2) 2

end LevelSplitDemo

end DLMST
