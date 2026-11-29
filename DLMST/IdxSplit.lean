import DLMST.SameLevel
import DLMST.LevelWindow

/-!
# 第四百二十四批：逐查找的两种二分记账（IdxSplit）

第 423 批给了「同层 ⟹ 索引为零」与「正索引点数 ≤ `log* |V|`」。本批把**一次查找的
链点**按两种互补方式各二分成两块，并机检两块之间的关系——Tarjan 分摊核计里
「逐次操作」这一层：

* **`idx_pos_imp_lev_lt_parent`**（423 判别式的强化）：非根点只要 `idx ≥ 1`，父的层就
  严格更大（423 只在顶格 `idx = lev` 时证过；这里放开顶格限制，同一算术）；
* **`countP_le_of_imp`**、**`countP_add_of_excl`**：计数的逐点单调与互补二分
  （互补谓词的计数和恰为长度）；
* **`zeroIdxCount`／`posIdxCount`**：一次查找中索引为零／为正的链点数，且
  **`zeroIdxCount_add_posIdxCount`**：`dep = zero + pos`；
* **`sameLevCount`／`riseStepCount`**：同层步／严格升层步的个数，且
  **`sameLev_add_rise`**：`dep = sameLev + rise`（互补性用到层沿轨道的单调）；
* **`sameLevCount_le_zeroIdxCount`**（同层步必索引为零）与
  **`posIdxCount_le_riseStepCount`**（正索引步必升层）——两把「尺子」互相夹住；
* **`riseStepCount_le_lgStar`**：逐查找升层步 ≤ `log* |V|`（接 409 批的 `lev_riseCount_le`）；
* **`dep_le_sameLev_add_lgStar`／`dep_le_zeroIdx_add_lgStar`**：一次查找的链长
  ≤ 同层步数 + `log* |V|`（= 零索引点数 + `log* |V|`）——**残量被单一量化量
  `sameLevCount`（⊆ `zeroIdxCount`）吞掉**，正是 Tarjan 充电要继续压的部分；
* **`lev_eq_of_sameLev_steps`**：连续同层步段上的层恒定（与 410 批的块大小界配套）。

实例（均非空洞）：`IdxFailDemo` 的 `Fin 8` 链 `1→0`（两层都 `2`）上一次长度 `1` 的
查找：`dep = 1 = sameLev + rise = 1 + 0`、`zero + pos = 1 + 0`（同层且零索引）；
`SE.compress 2`（`Fin 16`）上一次查找：`dep = 1 = 0 + 1`（升层且正索引）——两种极端
各自出现，二分真的在切分；平坦态全零；`winPSS` 上同层段层恒定。

**边界（诚实）**：本批是**逐次操作核计的二分量**。把这些量沿轨迹求和（或换成
`T(m,r)` 递推）以得 `O(m α)`／`O((m+n) log* n)` 的 **telescoping 仍未写**（~数百行，
需把残量 `sameLevCount` 跨查找压掉）。上界是 `log* |V|`（按层塔计），不是更细的
`α`；无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 正索引 ⟹ 父层严格升（423 判别式的强化） -/

/-- **正索引 ⟹ 父层严格升**：非根点只要 `idx ≥ 1`，父的层就更大。 -/
theorem idx_pos_imp_lev_lt_parent {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) {v : V}
    (hroot : p v ≠ v) (hidx : 1 ≤ idx sz p v) : lev sz v < lev sz (p v) := by
  have hdoub : 2 * sz v ≤ sz (p v) := hwf.doub v hroot
  have hpos : 1 ≤ sz v := hwf.pos v
  by_cases h0 : lev sz v = 0
  · have hlo : tpow 1 ≤ sz (p v) := by
      rw [show tpow 1 = 2 from tpow_one]
      omega
    have h1 : 1 ≤ lev sz (p v) :=
      Nat.le_findGreatest (n := sz (p v)) (m := 1) (by omega) hlo
    omega
  · have hspec : ack (idx sz p v) (sz v) ≤ sz (p v) := idx_spec hwf hroot
    have hmono : ack 1 (sz v) ≤ ack (idx sz p v) (sz v) := ack_mono_row hidx (sz v)
    have hpow : 2 ^ sz v ≤ ack 1 (sz v) := ack_one_ge_pow hpos
    have hlow : tpow (lev sz v) ≤ sz v := lev_spec hpos
    have hpw : 2 ^ tpow (lev sz v) ≤ 2 ^ sz v :=
      Nat.pow_le_pow_right (by norm_num) hlow
    have hge : tpow (lev sz v + 1) ≤ sz (p v) := by
      rw [show tpow (lev sz v + 1) = 2 ^ tpow (lev sz v) from rfl]
      exact le_trans hpw (le_trans hpow (le_trans hmono hspec))
    have hb : lev sz v + 1 ≤ sz (p v) := le_trans (lt_tpow (lev sz v + 1)) hge
    exact Nat.le_findGreatest (n := sz (p v)) (m := lev sz v + 1) hb hge

/-! ## 计数工具：逐点单调与互补二分 -/

/-- 计数对逐点蕴涵单调。 -/
theorem countP_le_of_imp {Q Q' : ℕ → Prop} [DecidablePred Q] [DecidablePred Q']
    (h : ∀ k, Q k → Q' k) :
    ∀ {N : ℕ}, countP Q N ≤ countP Q' N
  | 0 => le_rfl
  | N + 1 => by
    have ih := countP_le_of_imp h (N := N)
    rw [show countP Q (N + 1) = countP Q N + (if Q N then 1 else 0) from rfl,
      show countP Q' (N + 1) = countP Q' N + (if Q' N then 1 else 0) from rfl]
    by_cases hq : Q N
    · rw [if_pos hq, if_pos (h N hq)]
      omega
    · rw [if_neg hq]
      split_ifs <;> omega

/-- **互补二分**：两个互斥且覆盖的谓词，计数之和恰为长度。 -/
theorem countP_add_of_excl {Q Q' : ℕ → Prop} [DecidablePred Q] [DecidablePred Q']
    (hexcl : ∀ k, Q k → ¬ Q' k) (hcov : ∀ k, Q k ∨ Q' k) :
    ∀ {N : ℕ}, countP Q N + countP Q' N = N
  | 0 => rfl
  | N + 1 => by
    have ih := countP_add_of_excl hexcl hcov (N := N)
    rw [show countP Q (N + 1) = countP Q N + (if Q N then 1 else 0) from rfl,
      show countP Q' (N + 1) = countP Q' N + (if Q' N then 1 else 0) from rfl]
    by_cases hq : Q N
    · rw [if_pos hq, if_neg (hexcl N hq)]
      omega
    · have hq' : Q' N := (hcov N).resolve_left hq
      rw [if_neg hq, if_pos hq']
      omega

/-- 长度为 1 且首项满足 `Q` 的计数为 `1`。 -/
theorem countP_one_of {Q : ℕ → Prop} [DecidablePred Q] (h : Q 0) : countP Q 1 = 1 := by
  have h1 : countP Q 1 = 0 + (if Q 0 then 1 else 0) := rfl
  rw [h1, if_pos h]

/-- 长度为 1 且首项不满足 `Q` 的计数为 `0`。 -/
theorem countP_one_of_not {Q : ℕ → Prop} [DecidablePred Q] (h : ¬ Q 0) : countP Q 1 = 0 := by
  have h1 : countP Q 1 = 0 + (if Q 0 then 1 else 0) := rfl
  rw [h1, if_neg h]

/-! ## 二分（一）：零索引／正索引 -/

/-- 一次查找中**索引为零**的链点个数（含查找起点）。 -/
noncomputable def zeroIdxCount (S : PSS V) (x : V) : ℕ :=
  countP (fun k => S.idx (orbit S.p k x) = 0) (dep S.p S.ac x)

/-- **零／正索引二分**：一次查找的链长 = 零索引点数 + 正索引点数。 -/
theorem zeroIdxCount_add_posIdxCount (S : PSS V) (x : V) :
    zeroIdxCount S x + posIdxCount S x = dep S.p S.ac x := by
  have h := countP_add_of_excl
    (Q := fun k => S.idx (orbit S.p k x) = 0)
    (Q' := fun k => 1 ≤ S.idx (orbit S.p k x))
    (fun _ hz hp => by omega) (fun _ => by omega)
    (N := dep S.p S.ac x)
  exact h

/-- **查找级链长界（零索引口径）**：`dep ≤ 零索引点 + log* |V|`。 -/
theorem dep_le_zeroIdx_add_lgStar (S : PSS V) (x : V) :
    dep S.p S.ac x ≤ zeroIdxCount S x + lgStar (Fintype.card V) := by
  have h1 := zeroIdxCount_add_posIdxCount S x
  have h2 := posIdxCount_le S x
  omega

/-! ## 二分（二）：同层步／升层步 -/

/-- 一次查找中**同层步**（与父同层）的个数。 -/
noncomputable def sameLevCount (S : PSS V) (x : V) : ℕ :=
  countP (fun k => lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x))
    (dep S.p S.ac x)

/-- 一次查找中**严格升层步**的个数。 -/
noncomputable def riseStepCount (S : PSS V) (x : V) : ℕ :=
  countP (fun k => lev S.sz (orbit S.p k x) < lev S.sz (orbit S.p (k + 1) x))
    (dep S.p S.ac x)

/-- **同层／升层二分**：一次查找的链长 = 同层步数 + 升层步数。 -/
theorem sameLev_add_rise (S : PSS V) (x : V) :
    sameLevCount S x + riseStepCount S x = dep S.p S.ac x := by
  have h := countP_add_of_excl
    (Q := fun k => lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x))
    (Q' := fun k => lev S.sz (orbit S.p k x) < lev S.sz (orbit S.p (k + 1) x))
    (fun _ h1 h2 => by omega)
    (fun k => by
      rcases Nat.lt_trichotomy (lev S.sz (orbit S.p k x))
        (lev S.sz (orbit S.p (k + 1) x)) with hlt | heq | hgt
      · exact Or.inr hlt
      · exact Or.inl heq
      · exact absurd (lev_orbit_mono S x (i := k) (j := k + 1) (Nat.le_succ k)) (by omega))
    (N := dep S.p S.ac x)
  exact h

/-- 同层步必索引为零（两把尺子的第一道夹）。 -/
theorem sameLevCount_le_zeroIdxCount (S : PSS V) (x : V) :
    sameLevCount S x ≤ zeroIdxCount S x := by
  unfold sameLevCount zeroIdxCount
  refine countP_le_of_imp (fun k hk => ?_)
  have hsame : lev S.sz (S.p (orbit S.p k x)) = lev S.sz (orbit S.p k x) := by
    simpa [orbit_succ] using hk.symm
  exact idx_eq_zero_of_same_level S.inv hsame

/-- 正索引步必升层（两把尺子的第二道夹）。 -/
theorem posIdxCount_le_riseStepCount (S : PSS V) (x : V) :
    posIdxCount S x ≤ riseStepCount S x := by
  unfold posIdxCount riseStepCount
  refine countP_le_of_imp (fun k hidx => ?_)
  by_cases hk : k < dep S.p S.ac x
  · have hne : S.p (orbit S.p k x) ≠ orbit S.p k x := dep_min S.ac x hk
    have hlt := idx_pos_imp_lev_lt_parent S.inv hne hidx
    simpa [orbit_succ] using hlt
  · have hroot : S.p (orbit S.p k x) = orbit S.p k x := by
      have hge := Nat.le_of_not_gt hk
      have h1 := orbit_eq_rootO S.ac (x := x) hge
      rw [h1]
      exact rootO_fix S.ac x
    have hz : idx S.sz S.p (orbit S.p k x) = 0 := idx_root hroot
    omega

/-- **逐查找升层步 ≤ `log* |V|`**（换轨到 409 批的 `riseCount`）。 -/
theorem riseStepCount_le_lgStar (S : PSS V) (x : V) :
    riseStepCount S x ≤ lgStar (Fintype.card V) := by
  have hle : riseStepCount S x
      ≤ riseCount (fun i => lev S.sz (orbit S.p i x)) (dep S.p S.ac x) := by
    unfold riseStepCount
    exact countP_le_riseCount
      (fun k => lev S.sz (orbit S.p k x) < lev S.sz (orbit S.p (k + 1) x))
      (fun _ _ hk => hk)
  exact le_trans hle (lev_riseCount_le S x)

/-- **查找级链长界（同层口径）**：`dep ≤ 同层步 + log* |V|`。 -/
theorem dep_le_sameLev_add_lgStar (S : PSS V) (x : V) :
    dep S.p S.ac x ≤ sameLevCount S x + lgStar (Fintype.card V) := by
  have h1 := sameLev_add_rise S x
  have h2 := riseStepCount_le_lgStar S x
  omega

/-! ## 同层段的层恒定（配合 410 批的块大小界） -/

/-- **同层段上层的恒定**：连续同层步 ⟹ 首尾层相同。 -/
theorem lev_eq_of_sameLev_steps (S : PSS V) (x : V) :
    ∀ {k l : ℕ}, k ≤ l →
      (∀ j, k ≤ j → j < l →
        lev S.sz (orbit S.p j x) = lev S.sz (orbit S.p (j + 1) x)) →
      lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p l x)
  | _, 0, hkl, _ => by
    have hk0 : _ = 0 := Nat.le_zero.mp hkl
    rw [hk0]
  | k, l + 1, hkl, hrun => by
    rcases Nat.lt_or_eq_of_le hkl with hlt | heq
    · have hrec := lev_eq_of_sameLev_steps S x (k := k) (Nat.lt_succ_iff.mp hlt)
        (fun j hj hjl => hrun j hj (by omega))
      have hlast := hrun l (by omega) (Nat.lt_succ_self l)
      rw [hrec, hlast]
    · subst heq
      rfl

/-- 双层态的同型二分（经 `toPSS`）。 -/
theorem LSS.zeroIdx_add_posIdx (L : LSS V) (x : V) :
    zeroIdxCount L.toPSS x + posIdxCount L.toPSS x = dep L.toPSS.p L.toPSS.ac x :=
  _root_.DLMST.Session.zeroIdxCount_add_posIdxCount L.toPSS x

theorem LSS.sameLev_add_rise (L : LSS V) (x : V) :
    sameLevCount L.toPSS x + riseStepCount L.toPSS x = dep L.toPSS.p L.toPSS.ac x :=
  _root_.DLMST.Session.sameLev_add_rise L.toPSS x

end Session

/-! ## 实例：两种极端各一个（同层零索引 vs 升层正索引） -/

namespace IdxSplitDemo

open Session

/-- `pB` 的 `PSS` 包装（`Fin 8` 链 `3→2→1→0`）。 -/
def S8 : PSS (Fin 8) :=
  ⟨IdxFailDemo.pB, IdxFailDemo.pBAcyclic, IdxFailDemo.szB, IdxFailDemo.pBInv⟩

/-- 字段重写（`S8` 到 `pB`／`szB`）。 -/
theorem S8_p_one : S8.p (1 : Fin 8) = 0 := SameLevelDemo.pB_one

theorem S8_p_zero : S8.p (0 : Fin 8) = 0 := IdxFailDemo.pB_zero

theorem S8_lev_one : lev S8.sz (1 : Fin 8) = 2 := IdxFailDemo.levB_one

theorem S8_lev_zero : lev S8.sz (0 : Fin 8) = 2 := IdxFailDemo.levB_zero

theorem S8_idx_one : S8.idx (1 : Fin 8) = 0 := SameLevelDemo.same_level_demo

/-- 点 `1` 的首次不动点下标：`1 → 0`（`0` 是根）。 -/
theorem depS8_one : dep S8.p S8.ac (1 : Fin 8) = 1 := by
  apply le_antisymm
  · apply dep_le_of_fix S8.ac (x := (1 : Fin 8)) (k := 1)
    show S8.p (orbit S8.p 1 (1 : Fin 8)) = orbit S8.p 1 (1 : Fin 8)
    rw [orbit_one, S8_p_one, S8_p_zero]
  · have h0 : 0 < dep S8.p S8.ac (1 : Fin 8) := by
      apply lt_dep_of_nonfix S8.ac (1 : Fin 8) (i := 0)
      rw [orbit_zero, S8_p_one]
      decide
    omega

/-- **同层且零索引**的一面：该查找恰有 `1` 个同层步。 -/
theorem s8_sameLev : sameLevCount S8 (1 : Fin 8) = 1 := by
  unfold sameLevCount
  rw [depS8_one]
  exact countP_one_of (by
    show lev S8.sz (1 : Fin 8) = lev S8.sz (S8.p (1 : Fin 8))
    rw [S8_lev_one, S8_p_one, S8_lev_zero])

/-- **升层步为零**：该查找没有升层步。 -/
theorem s8_rise : riseStepCount S8 (1 : Fin 8) = 0 := by
  unfold riseStepCount
  rw [depS8_one]
  exact countP_one_of_not (by
    show ¬ (lev S8.sz (1 : Fin 8) < lev S8.sz (S8.p (1 : Fin 8)))
    rw [S8_lev_one, S8_p_one, S8_lev_zero]
    decide)

/-- **零索引一面**：该查找恰有 `1` 个零索引点。 -/
theorem s8_zeroIdx : zeroIdxCount S8 (1 : Fin 8) = 1 := by
  unfold zeroIdxCount
  rw [depS8_one]
  exact countP_one_of (by
    show S8.idx (1 : Fin 8) = 0
    exact S8_idx_one)

/-- **正索引为零**：该查找没有正索引点。 -/
theorem s8_posIdx : posIdxCount S8 (1 : Fin 8) = 0 := by
  unfold posIdxCount
  rw [depS8_one]
  exact countP_one_of_not (by
    show ¬ (1 ≤ idx S8.sz S8.p (1 : Fin 8))
    rw [show idx S8.sz S8.p (1 : Fin 8) = 0 from S8_idx_one]
    decide)

/-- 同层／升层二分在该查找上取号 `1 + 0 = 1`。 -/
theorem s8_split : sameLevCount S8 (1 : Fin 8) + riseStepCount S8 (1 : Fin 8) = 1 := by
  rw [s8_sameLev, s8_rise]

/-- 零／正索引二分在该查找上取号 `1 + 0 = 1`。 -/
theorem s8_zeroSplit : zeroIdxCount S8 (1 : Fin 8) + posIdxCount S8 (1 : Fin 8) = 1 := by
  rw [s8_zeroIdx, s8_posIdx]

/-- 查找级链长界（同层口径）在该查找上落位。 -/
theorem s8_dep_bound :
    dep S8.p S8.ac (1 : Fin 8) ≤ sameLevCount S8 (1 : Fin 8) + lgStar (Fintype.card (Fin 8)) :=
  dep_le_sameLev_add_lgStar S8 1

/-! ## 升层且正索引的一面（`Fin 16` 链 `SE.compress 2`） -/

/-- 压缩后点 `2` 的父层严格更大（正索引 ⟹ 升层）。 -/
theorem sev_rise :
    lev (IdxTraceDemo.SE.compress 2).sz (2 : Fin 16)
      < lev (IdxTraceDemo.SE.compress 2).sz ((IdxTraceDemo.SE.compress 2).p 2) := by
  apply idx_pos_imp_lev_lt_parent (p := (IdxTraceDemo.SE.compress 2).p)
    (sz := (IdxTraceDemo.SE.compress 2).sz) (IdxTraceDemo.SE.compress 2).inv
  · rw [SameLevelDemo.compress_p_two]
    decide
  · show 1 ≤ (IdxTraceDemo.SE.compress 2).idx (2 : Fin 16)
    rw [IdxTraceDemo.idxE_two_after]

/-- **升层步恰为 `1`**（与同层零索引的极端相反）。 -/
theorem sev_riseStep : riseStepCount (IdxTraceDemo.SE.compress 2) (2 : Fin 16) = 1 := by
  unfold riseStepCount
  rw [SameLevelDemo.dep_compress_two]
  exact countP_one_of (by
    show lev (IdxTraceDemo.SE.compress 2).sz (2 : Fin 16)
      < lev (IdxTraceDemo.SE.compress 2).sz ((IdxTraceDemo.SE.compress 2).p 2)
    exact sev_rise)

/-- **同层步为零**：该查找没有同层步。 -/
theorem sev_sameLev : sameLevCount (IdxTraceDemo.SE.compress 2) (2 : Fin 16) = 0 := by
  unfold sameLevCount
  rw [SameLevelDemo.dep_compress_two]
  exact countP_one_of_not (by
    show ¬ (lev (IdxTraceDemo.SE.compress 2).sz (2 : Fin 16)
      = lev (IdxTraceDemo.SE.compress 2).sz ((IdxTraceDemo.SE.compress 2).p 2))
    exact ne_of_lt sev_rise)

/-- 同层／升层二分在该查找上取号 `0 + 1 = 1`。 -/
theorem sev_split :
    sameLevCount (IdxTraceDemo.SE.compress 2) (2 : Fin 16)
      + riseStepCount (IdxTraceDemo.SE.compress 2) (2 : Fin 16) = 1 := by
  rw [sev_sameLev, sev_riseStep]

/-! ## `winPSS` 上同层段的层恒定 -/

/-- `winPSS` 链 `0→3` 是**同层段**（两层都 `2`），其上的层恒定。 -/
theorem win_const :
    lev LevelWindowDemo.winS (orbit LevelWindowDemo.winP 0 (0 : Fin 8))
      = lev LevelWindowDemo.winS (orbit LevelWindowDemo.winP 1 (0 : Fin 8)) := by
  refine lev_eq_of_sameLev_steps LevelWindowDemo.winPSS (0 : Fin 8)
    (k := 0) (l := 1) (Nat.zero_le 1) ?_
  intro j hj hj1
  have hj0 : j = 0 := by omega
  subst hj0
  show lev LevelWindowDemo.winS 0 = lev LevelWindowDemo.winS (LevelWindowDemo.winP 0)
  rw [show LevelWindowDemo.winP (0 : Fin 8) = 3 from rfl,
    LevelWindowDemo.win_lev0, LevelWindowDemo.win_lev3]

/-! ## 平坦态：两种二分都全零 -/

/-- 平坦态没有同层步。 -/
theorem flat_sameLev : sameLevCount SizeLevDemo.flatPSS (0 : Fin 2) = 0 := by
  unfold sameLevCount
  rw [dep_eq_zero_of_fix SizeLevDemo.flatPSS.ac (x := (0 : Fin 2)) rfl]
  rfl

/-- 平坦态没有零索引组合（链长为零）。 -/
theorem flat_zeroSplit : zeroIdxCount SizeLevDemo.flatPSS (0 : Fin 2)
    + posIdxCount SizeLevDemo.flatPSS (0 : Fin 2) = 0 := by
  have h := zeroIdxCount_add_posIdxCount SizeLevDemo.flatPSS (0 : Fin 2)
  rw [dep_eq_zero_of_fix SizeLevDemo.flatPSS.ac (x := (0 : Fin 2)) rfl] at h
  exact h

end IdxSplitDemo

end DLMST
