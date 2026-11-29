import DLMST.LevelTrace
import DLMST.LevelCount
import DLMST.IdxFail

/-!
# 第四百二十三批：同层扫描引理（SameLevel）

第 414 批机检反驳了两条「自然充电猜想」（压缩严格升索引／严格升父层）。本批给出
它们**真正成立的替代结构律**——Tarjan 充电里「同层 ⟹ 索引为零、不欠账」的对应物：

* **`idx_eq_zero_of_same_level`**：**与父同层的非根点索引必为 0**。证明纯算术：
  若 `idx ≥ 1`，则 `2 ^ sz v ≤ ack 1 (sz v) ≤ ack idx (sz v) ≤ sz (p v)`，而
  `sz (p v) < tpow (lev (p v) + 1) = 2 ^ tpow (lev v) ≤ 2 ^ sz v`（同层 + 层夹逼）——
  矛盾。这正是 414 反例 1（`sz = 1` 的点同层、索引恒 0）的**一般原因**；
* **`lev_parent_lt_of_idx_eq_lev`**：**索引顶格（`idx = lev`）的非根点，父的层严格更大**。
  `lev v = 0` 时父规模 ≥ 2（翻倍）故父层 ≥ 1；`lev v ≥ 1` 时顶格给
  `ack (lev) (sz v) ≤ sz (p v)`，而 `ack (lev) ≥ ack 1 ≥ 2 ^ sz v ≥ tpow (lev + 1)`，
  故父层 ≥ `lev + 1`。这正是 414 反例 2 补上的那半边（同层只在**非顶格**时发生）；
* **`idx_zero_or_lev_lt_parent`**：逐点二分——非根点要么**索引为零**，要么**父层严格上升**。
  这是同层扫描的核心判别式；
* **`dep_le_of_fix`**：首次不动点不晚于任何不动点（演示用，且只走 `dep` 的 API，
  不碰 `Nat.find` 的实现细节——`dep` 的定义在无 `DecidableEq` 处用了经典可判定性，
  直接引用 `Nat.find` 引理会撞上实例不匹配）；
* **`countP`**／**`countP_le_riseCount`**：与 `riseCount` 同型的计数，若「满足 `Q` 的位置
  必严格上升」则计数 ≤ 严格上升次数；
* **`posIdxCount`**／**`posIdxCount_le`**：**一次查找中索引为正的链点数 ≤
  `log* |V|`**（正索引 ⟹ 必在升层位置，再套第 409 批的 `lev_riseCount_le`）；
* **`LSS.posIdxCount_le`**：双层态的同一账（经 `toPSS`，`p`／`sz` 一致）。

实例（机检，均非空洞）：`IdxFailDemo` 的 `Fin 8` 链 `3→2→1→0` 上点 `1`（规模 `4`、
父 `0` 规模 `8`，**同层** `2`）索引为 `0`（`same_level_demo`）；点 `2`（层 `1`、父层 `2`）
给出严格升层的 `Or.inr` 一面（`demo_rise`／`demo_or`）；`IdxTraceDemo` 的 `Fin 16` 链
`SE.compress 2` 上一次长度 `1` 的查找恰有 `1` 个正索引点（`demo_pos_count`，上界
`log* 16`）；平坦态计数为 `0`（`flat_pos_count`）。

**边界（诚实）**：本批是「同层扫描」的**逐点结构律 + 逐查找计数**。把它们与合并侧
（`changes`／`prk_link_ge`）合流成 `O(m α)` 的**分摊 telescoping**（每次操作记账、
沿轨迹求和或 `T(m,r)` 递推）仍未写（~数百行）；本批不含 RAM 计时；义务 4 不变。
注意：上界是 `log* |V|`（按层/塔），不是更细的 `α`——索引 `idx` 与 `α` 的换算
（`alphaN ≤ log* (log₂) + 2`，第 388 批）要把层数换成规模对数后才用得上。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **同层 ⟹ 索引为零**：与父同层的非根点不可能「欠账」。 -/
theorem idx_eq_zero_of_same_level {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) {v : V}
    (hsame : lev sz (p v) = lev sz v) : idx sz p v = 0 := by
  by_cases hroot : p v = v
  · exact idx_root hroot
  · by_cases h0 : lev sz v = 0
    · exact idx_eq_zero_of_lev_zero sz h0
    · by_contra hne0
      have hpos : 1 ≤ sz v := hwf.pos v
      have hlevpos : 1 ≤ lev sz v := Nat.one_le_iff_ne_zero.mpr h0
      have hidx : 1 ≤ idx sz p v := Nat.one_le_iff_ne_zero.mpr hne0
      have hspec : ack (idx sz p v) (sz v) ≤ sz (p v) := idx_spec hwf hroot
      have hmono : ack 1 (sz v) ≤ ack (idx sz p v) (sz v) := ack_mono_row hidx (sz v)
      have hpow : 2 ^ sz v ≤ ack 1 (sz v) := ack_one_ge_pow hpos
      have hlow : tpow (lev sz v) ≤ sz v := lev_spec hpos
      have hpw : 2 ^ tpow (lev sz v) ≤ 2 ^ sz v :=
        Nat.pow_le_pow_right (by norm_num) hlow
      have hhigh : sz (p v) < tpow (lev sz v + 1) := by
        have h := lev_lt (sz := sz) (v := p v) (hwf.pos (p v))
        rwa [hsame] at h
      have hmain : 2 ^ tpow (lev sz v) ≤ sz (p v) :=
        le_trans hpw (le_trans hpow (le_trans hmono hspec))
      rw [show tpow (lev sz v + 1) = 2 ^ tpow (lev sz v) from rfl] at hhigh
      omega

/-- **顶格 ⟹ 父层严格上升**：`idx = lev` 的非根点，父的层必更大。 -/
theorem lev_parent_lt_of_idx_eq_lev {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) {v : V}
    (hroot : p v ≠ v) (hfull : idx sz p v = lev sz v) : lev sz v < lev sz (p v) := by
  have hdoub : 2 * sz v ≤ sz (p v) := hwf.doub v hroot
  have hpos : 1 ≤ sz v := hwf.pos v
  by_cases h0 : lev sz v = 0
  · have hlo : tpow 1 ≤ sz (p v) := by
      rw [show tpow 1 = 2 from tpow_one]
      omega
    have h1 : 1 ≤ lev sz (p v) :=
      Nat.le_findGreatest (n := sz (p v)) (m := 1) (by omega) hlo
    omega
  · have hlevpos : 1 ≤ lev sz v := Nat.one_le_iff_ne_zero.mpr h0
    have hspec : ack (lev sz v) (sz v) ≤ sz (p v) := by
      have h := idx_spec hwf hroot
      rwa [hfull] at h
    have hmono : ack 1 (sz v) ≤ ack (lev sz v) (sz v) := ack_mono_row hlevpos (sz v)
    have hpow : 2 ^ sz v ≤ ack 1 (sz v) := ack_one_ge_pow hpos
    have hlow : tpow (lev sz v) ≤ sz v := lev_spec hpos
    have hpw : 2 ^ tpow (lev sz v) ≤ 2 ^ sz v :=
      Nat.pow_le_pow_right (by norm_num) hlow
    have hge : tpow (lev sz v + 1) ≤ sz (p v) := by
      rw [show tpow (lev sz v + 1) = 2 ^ tpow (lev sz v) from rfl]
      exact le_trans hpw (le_trans hpow (le_trans hmono hspec))
    have hb : lev sz v + 1 ≤ sz (p v) := le_trans (lt_tpow (lev sz v + 1)) hge
    exact Nat.le_findGreatest (n := sz (p v)) (m := lev sz v + 1) hb hge

/-- **同层扫描的核心判别式**：非根点要么索引为零，要么父层严格上升。 -/
theorem idx_zero_or_lev_lt_parent {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) {v : V}
    (hroot : p v ≠ v) : idx sz p v = 0 ∨ lev sz v < lev sz (p v) := by
  by_cases h0 : lev sz v = 0
  · exact Or.inl (idx_eq_zero_of_lev_zero sz h0)
  · by_cases hsame : lev sz (p v) = lev sz v
    · exact Or.inl (idx_eq_zero_of_same_level hwf hsame)
    · exact Or.inr
        (lt_of_le_of_ne (lev_mono_parent hwf hroot) (fun h => hsame h.symm))

/-- **首次不动点不晚于任何不动点**（只走 `dep` 的 API）。 -/
theorem dep_le_of_fix {p : V → V} (hac : OrbitAcyclic p) {x : V} {k : ℕ}
    (hfix : p (orbit p k x) = orbit p k x) : dep p hac x ≤ k := by
  by_contra h
  exact dep_min hac x (by omega) hfix

/-- 计数：前 `N` 项中满足 `Q` 的项数（与 `riseCount` 同型）。 -/
def countP (Q : ℕ → Prop) [DecidablePred Q] : ℕ → ℕ
  | 0 => 0
  | k + 1 => countP Q k + (if Q k then 1 else 0)

/-- **计数核心**：满足 `Q` 的位置必严格上升 ⟹ `Q` 的次数 ≤ 严格上升次数。 -/
theorem countP_le_riseCount {f : ℕ → ℕ} (Q : ℕ → Prop) [DecidablePred Q] :
    ∀ {N : ℕ}, (∀ k < N, Q k → f k < f (k + 1)) → countP Q N ≤ riseCount f N
  | 0, _ => le_rfl
  | N + 1, hQ => by
    have hrec : countP Q N ≤ riseCount f N :=
      countP_le_riseCount Q (fun k hk => hQ k (Nat.lt_succ_of_lt hk))
    rw [show countP Q (N + 1) = countP Q N + (if Q N then 1 else 0) from rfl,
      show riseCount f (N + 1) = riseCount f N + (if f N < f (N + 1) then 1 else 0) from rfl]
    by_cases hq : Q N
    · rw [if_pos hq, if_pos (hQ N (Nat.lt_succ_self N) hq)]
      omega
    · rw [if_neg hq]
      split_ifs <;> omega

/-- 一次查找中**索引为正**的链点个数（含查找起点）。 -/
noncomputable def posIdxCount (S : PSS V) (x : V) : ℕ :=
  countP (fun k => 1 ≤ idx S.sz S.p (orbit S.p k x)) (dep S.p S.ac x)

/-- **同层扫描的查找级结论**：一次查找中正索引链点 ≤ `log* |V|`。 -/
theorem posIdxCount_le (S : PSS V) (x : V) :
    posIdxCount S x ≤ lgStar (Fintype.card V) := by
  have hQ : ∀ k < dep S.p S.ac x,
      1 ≤ idx S.sz S.p (orbit S.p k x) →
      lev S.sz (orbit S.p k x) < lev S.sz (orbit S.p (k + 1) x) := by
    intro k hk hidx
    have hne : S.p (orbit S.p k x) ≠ orbit S.p k x := dep_min S.ac x hk
    rcases idx_zero_or_lev_lt_parent S.inv hne with h0 | hlt
    · omega
    · simpa [orbit_succ] using hlt
  exact le_trans
    (countP_le_riseCount (f := fun i => lev S.sz (orbit S.p i x))
      (fun k => 1 ≤ idx S.sz S.p (orbit S.p k x)) hQ)
    (lev_riseCount_le S x)

/-- 双层态的同一账（经 `toPSS`；`p`／`sz` 逐点一致）。 -/
theorem LSS.posIdxCount_le (L : LSS V) (x : V) :
    posIdxCount L.toPSS x ≤ lgStar (Fintype.card V) :=
  _root_.DLMST.Session.posIdxCount_le L.toPSS x

end Session

/-! ## 实例（一）：同层点索引为零（`Fin 8` 链 `3→2→1→0` 上的点 `1`） -/

namespace SameLevelDemo

open Session

/-- 点 `1` 的父是 `0`（同层：两层都是 `2`）。 -/
theorem pB_one : IdxFailDemo.pB (1 : Fin 8) = 0 := by decide

/-- **同层 ⟹ 索引为零**的实例：点 `1`（规模 `4`）与父 `0`（规模 `8`）同层 `2`。 -/
theorem same_level_demo : idx IdxFailDemo.szB IdxFailDemo.pB (1 : Fin 8) = 0 := by
  apply idx_eq_zero_of_same_level IdxFailDemo.pBInv (v := 1)
  rw [pB_one, IdxFailDemo.levB_zero, IdxFailDemo.levB_one]

/-- 点 `2` 的层是 `1`（规模 `2`）。 -/
theorem pB_two_level : lev IdxFailDemo.szB (2 : Fin 8) = 1 :=
  lev_eq_of (sz := IdxFailDemo.szB) (v := 2) (k := 1) (by decide) (by decide)

/-- 点 `2` 的父 `1` 层为 `2`：**严格升层**的一面。 -/
theorem demo_rise :
    lev IdxFailDemo.szB (2 : Fin 8) < lev IdxFailDemo.szB (IdxFailDemo.pB 2) := by
  rw [show IdxFailDemo.pB (2 : Fin 8) = 1 from by decide, pB_two_level,
    IdxFailDemo.levB_one]
  omega

/-- 判别式的实例：点 `2` 走 `Or.inr`（升层）一面。 -/
theorem demo_or :
    idx IdxFailDemo.szB IdxFailDemo.pB (2 : Fin 8) = 0 ∨
      lev IdxFailDemo.szB (2 : Fin 8) < lev IdxFailDemo.szB (IdxFailDemo.pB 2) :=
  idx_zero_or_lev_lt_parent IdxFailDemo.pBInv (v := 2) (by decide)

/-! ## 实例（二）：压缩后一次查找恰有 1 个正索引点（`Fin 16` 链） -/

/-- `pE` 在点 `2` 上的首次不动点下标：`2 → 1 → 0`，故为 `2`。 -/
theorem depE_two : dep IdxTraceDemo.pE IdxTraceDemo.pE_acyclic (2 : Fin 16) = 2 := by
  apply le_antisymm
  · apply dep_le_of_fix
    show IdxTraceDemo.pE (orbit IdxTraceDemo.pE 2 (2 : Fin 16))
        = orbit IdxTraceDemo.pE 2 (2 : Fin 16)
    rw [IdxTraceDemo.orbit_pE_two 2,
      if_neg (by decide : ¬(2 : ℕ) = 0), if_neg (by decide : ¬(2 : ℕ) = 1)]
    decide
  · have h0 : 0 < dep IdxTraceDemo.pE IdxTraceDemo.pE_acyclic (2 : Fin 16) := by
      apply lt_dep_of_nonfix IdxTraceDemo.pE_acyclic (2 : Fin 16) (i := 0)
      rw [orbit_zero, IdxTraceDemo.pE_two]
      decide
    have h1 : 1 < dep IdxTraceDemo.pE IdxTraceDemo.pE_acyclic (2 : Fin 16) := by
      apply lt_dep_of_nonfix IdxTraceDemo.pE_acyclic (2 : Fin 16) (i := 1)
      rw [orbit_one, IdxTraceDemo.pE_two]
      decide
    omega

/-- 根 `0` 不在 `2` 的链上（链只含 `2`、`1`）。 -/
theorem not_mem_zeroE : (0 : Fin 16) ∉ chainSet IdxTraceDemo.pE IdxTraceDemo.pE_acyclic 2 := by
  have hmem : (0 : Fin 16) ∈ chainSet IdxTraceDemo.pE IdxTraceDemo.pE_acyclic (2 : Fin 16) ↔
      ∃ k, k < dep IdxTraceDemo.pE IdxTraceDemo.pE_acyclic (2 : Fin 16) ∧
        orbit IdxTraceDemo.pE k (2 : Fin 16) = 0 :=
    mem_chainSet IdxTraceDemo.pE_acyclic 2 0
  rw [hmem]
  rintro ⟨k, hk, hk0⟩
  rw [depE_two] at hk
  interval_cases k
  · rw [orbit_zero] at hk0
    exact absurd hk0 (by decide)
  · rw [orbit_one, IdxTraceDemo.pE_two] at hk0
    exact absurd hk0 (by decide)

/-- 压缩 `2` 后其父是根 `0`。 -/
theorem compress_p_two : (IdxTraceDemo.SE.compress 2).p (2 : Fin 16) = 0 := by
  rw [PSS.compress_p_mem IdxTraceDemo.SE IdxTraceDemo.mem_chain_twoE,
    show rootO IdxTraceDemo.SE.p IdxTraceDemo.SE.ac 2 = 0 from IdxTraceDemo.rootE_two]

/-- 压缩不动链外的根 `0`。 -/
theorem compress_p_zero : (IdxTraceDemo.SE.compress 2).p (0 : Fin 16) = 0 := by
  rw [PSS.compress_p_not_mem IdxTraceDemo.SE not_mem_zeroE]
  show IdxTraceDemo.pE 0 = 0
  decide

/-- 压缩后点 `2` 的深度为 `1`（父已是根）。 -/
theorem dep_compress_two :
    dep (IdxTraceDemo.SE.compress 2).p (IdxTraceDemo.SE.compress 2).ac (2 : Fin 16) = 1 := by
  apply le_antisymm
  · apply dep_le_of_fix
    show (IdxTraceDemo.SE.compress 2).p ((IdxTraceDemo.SE.compress 2).p (2 : Fin 16))
        = (IdxTraceDemo.SE.compress 2).p (2 : Fin 16)
    rw [compress_p_two, compress_p_zero]
  · have h0 : 0 < dep (IdxTraceDemo.SE.compress 2).p
        (IdxTraceDemo.SE.compress 2).ac (2 : Fin 16) := by
      apply lt_dep_of_nonfix (IdxTraceDemo.SE.compress 2).ac (2 : Fin 16) (i := 0)
      rw [orbit_zero, compress_p_two]
      decide
    omega

/-- **长度为 1 的查找恰有 1 个正索引点**（压缩后点 `2` 的索引是 `1`）。 -/
theorem demo_pos_count : posIdxCount (IdxTraceDemo.SE.compress 2) (2 : Fin 16) = 1 := by
  unfold posIdxCount
  rw [dep_compress_two]
  rw [show countP (fun k => 1 ≤ idx (IdxTraceDemo.SE.compress 2).sz
        (IdxTraceDemo.SE.compress 2).p
        (orbit (IdxTraceDemo.SE.compress 2).p k (2 : Fin 16))) 1
      = 0 + (if 1 ≤ (IdxTraceDemo.SE.compress 2).idx (2 : Fin 16) then 1 else 0)
      from rfl]
  rw [IdxTraceDemo.idxE_two_after]
  decide

/-- 上方计数落回上界 `log* 16`。 -/
theorem demo_pos_count_le :
    posIdxCount (IdxTraceDemo.SE.compress 2) (2 : Fin 16)
      ≤ lgStar (Fintype.card (Fin 16)) :=
  posIdxCount_le (IdxTraceDemo.SE.compress 2) 2

/-- 平坦态：无正索引点。 -/
theorem flat_pos_count : posIdxCount SizeLevDemo.flatPSS (0 : Fin 2) = 0 := by
  unfold posIdxCount
  rw [dep_eq_zero_of_fix SizeLevDemo.flatPSS.ac (x := (0 : Fin 2)) rfl]
  rfl

end SameLevelDemo

end DLMST
