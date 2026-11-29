import DLMST.JointBill
import DLMST.TarjanIdx
import DLMST.LSSRun

/-!
# 第四百二十一批：索引沿轨迹不减、以及「越过下一 ack 层 ⟹ 索引严格上升」（IdxTrace）

第 393 批给了 Tarjan 索引 `idx`（非根点父指针能承受的最大 Ackermann 层）及其
**单步**动力学（第 400/401 批与 `ChainCompress` 的 `PSS.idx_compress_mem`）。
本批把它推到**整条交错轨迹**，并给出 α 记账真正需要的**增长判据**：

* **`idx_mono_of_parent_le'`**：两函数版——若 `sz' v = sz v` 且
  `sz (p v) ≤ sz' (p' v)`，则 `idx sz p v ≤ idx sz' p' v`（`lev`/`ack` 只看
  `sz v` 一格，故只需同点规模一致）；
* **`PSS.idx_link_ge`**：按大小合并不降任何点的索引（新根 `a` 与点 `b` 原本是根、
  索引为 0；其余点父规模经 `sizeLink` 不减）；
* **`PSS.idx_compress_ge_all`**／**`PSS.idx_runCompress_ge`**：全链压缩、以及一串
  全链查找上的索引不减（列表归纳）；
* **`LSS.idx_find_ge`**／**`LSS.idx_runFind_ge`**：双层态的查找步（`L.find` 与
  `toPSS.compress` 的 `p`/`sz` 由 `find_toPSS_p/sz` 对齐）；
* **`LTrace.idx_nondec`**：**`idx L.sz L.p v ≤ idx L'.sz L'.p v`**——任意交错的
  查找/合并轨迹上，每个点的 Tarjan 索引不减；
* **`LTrace.idx_le_lgStar`**：末态索引 ≤ `log* |V|`（`PSS.idx_le_lgStar` 的轨迹版）；
* **`idx_grow`**：若 `ack (idx+1) (sz v) ≤ sz (p' v)` 且 `idx < lev`，则
  **`idx + 1 ≤ idx'`**——「父规模越过下一 ack 层」正是索引**严格**上升的判据；
* **`PSS.idx_compress_grow`**：全链压缩版（链上点的新父是根）。

实例（`Fin 16` 链 `2→1→0`，规模 `16, 4, 2`，`SE : PSS (Fin 16)`）：
`idx_{SE} 2 = 0`（旧父 `1` 规模 `4 < ack 1 2 = 16`）、`(SE.compress 2).idx 2 = 1`
（新父是根、规模 `16 = ack 1 2`）——**一次有效压缩使索引严格上升**；
`demo_idx_grow` 走 `PSS.idx_compress_grow` 的判据；另在 `Fin 8` 链的查找轨迹
`ChainTraceDemo.tD` 与 `Fin 2` 合并轨迹 `RootCountDemo.flatTrace` 上各给出
`idx_nondec` 与 `≤ log*` 的实例。

**边界（诚实）**：这是 α 记账的**运行级单调性 + 增长判据**；把「同层扫描的压缩
次数」逐次折算成 `O(m α)` 的**分摊 telescoping**（每次查找的代价 ≤ 1 + 索引势增量
的 α 折算）仍未写（~数百行）；本批不含 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 层只看 `sz v` 一格。 -/
theorem lev_congr {sz sz' : V → ℕ} {v : V} (h : sz' v = sz v) : lev sz' v = lev sz v := by
  unfold lev
  rw [h]

/-- **两函数版索引单调**：同点规模相同、父规模不减 ⟹ 索引不减。 -/
theorem idx_mono_of_parent_le' {p p' : V → V} {sz sz' : V → ℕ} (hwf : SizeInv p sz) {v : V}
    (hv : sz' v = sz v) (hle : sz (p v) ≤ sz' (p' v)) : idx sz p v ≤ idx sz' p' v := by
  by_cases hp : p v = v
  · rw [idx_root hp]
    exact Nat.zero_le _
  · by_cases hp' : p' v = v
    · exfalso
      rw [hp', hv] at hle
      have hd := hwf.doub v hp
      have hpv := hwf.pos v
      omega
    · rw [idx_nonroot hp, idx_nonroot hp']
      refine Nat.le_findGreatest (P := fun k => ack k (sz' v) ≤ sz' (p' v)) ?_ ?_
      · have hbound := Nat.findGreatest_le (P := fun k => ack k (sz v) ≤ sz (p v)) (lev sz v)
        exact le_trans hbound (le_of_eq (lev_congr (sz := sz) (sz' := sz') hv).symm)
      · have hspec := Session.idx_spec hwf hp
        rw [idx_nonroot hp] at hspec
        rw [hv]
        exact le_trans hspec hle

/-- **按大小合并不降索引**。 -/
theorem PSS.idx_link_ge (S : PSS V) (a b : V) (ha : S.p a = a) (hb : S.p b = b)
    (hab : a ≠ b) (hle : S.sz b ≤ S.sz a) (hcard : S.sz a + S.sz b ≤ Fintype.card V) (v : V) :
    S.idx v ≤ (S.link a b ha hb hab hle hcard).idx v := by
  by_cases hva : v = a
  · rw [hva]
    rw [show S.idx a = 0 from idx_root ha]
    exact Nat.zero_le _
  · by_cases hvb : v = b
    · rw [hvb]
      rw [show S.idx b = 0 from idx_root hb]
      exact Nat.zero_le _
    · refine idx_mono_of_parent_le' (sz := S.sz) (sz' := (S.link a b ha hb hab hle hcard).sz)
        S.inv (v := v) ?_ ?_
      · show sizeLink S.sz a b v = S.sz v
        exact sizeLink_of_ne hva
      · show S.sz (S.p v) ≤ sizeLink S.sz a b (linkP S.p a b v)
        rw [linkP_of_ne hvb]
        exact sizeLink_self_le S.sz a b (S.p v)

/-- **全链压缩不降索引**（链上与链外两支）。 -/
theorem PSS.idx_compress_ge_all (S : PSS V) (x v : V) : S.idx v ≤ (S.compress x).idx v := by
  by_cases hz : v ∈ chainSet S.p S.ac x
  · exact S.idx_compress_mem hz
  · rw [S.idx_compress_not_mem hz]

/-- **一串全链查找不降索引**。 -/
theorem PSS.idx_runCompress_ge (S : PSS V) (l : List V) (v : V) :
    S.idx v ≤ (runCompress S l).idx v := by
  induction l generalizing S with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (S.idx_compress_ge_all x v) (ih (S.compress x))

/-- **双层查找步不降索引**（经 `toPSS.compress` 对齐）。 -/
theorem LSS.idx_find_ge (L : LSS V) (x v : V) :
    idx L.sz L.p v ≤ idx (L.find x).sz (L.find x).p v := by
  have h := PSS.idx_compress_ge_all L.toPSS x v
  have hp := LSS.find_toPSS_p L x
  have hs := LSS.find_toPSS_sz L x
  rw [show (L.find x).p = (L.toPSS.compress x).p from hp,
    show (L.find x).sz = (L.toPSS.compress x).sz from hs]
  exact h

/-- **一串双层查找不降索引**。 -/
theorem LSS.idx_runFind_ge (L : LSS V) (l : List V) (v : V) :
    idx L.sz L.p v ≤ idx (L.runFind l).sz (L.runFind l).p v := by
  induction l generalizing L with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (LSS.idx_find_ge L x v) (ih (L.find x))

/-- **整条交错的查找/合并轨迹上，每点的 Tarjan 索引不减**。 -/
theorem LTrace.idx_nondec {L L' : LSS V} (T : LTrace L L') (v : V) :
    idx L.sz L.p v ≤ idx L'.sz L'.p v := by
  induction T generalizing v with
  | nil L => exact le_rfl
  | finds L l rest ih => exact le_trans (LSS.idx_runFind_ge L l v) (ih v)
  | links L a b ha hb hab hle hcard rest ih =>
    have hap : L.p a = a := LSS.p_fix_of_f_root L ha
    have hbp : L.p b = b := LSS.p_fix_of_f_root L hb
    have hstep : idx L.sz L.p v ≤ idx (L.link a b ha hb hab hle hcard).sz
        (L.link a b ha hb hab hle hcard).p v := by
      have h := PSS.idx_link_ge L.toPSS a b hap hbp hab hle hcard v
      rw [show (L.link a b ha hb hab hle hcard).p
            = (L.toPSS.link a b hap hbp hab hle hcard).p from rfl,
          show (L.link a b ha hb hab hle hcard).sz
            = (L.toPSS.link a b hap hbp hab hle hcard).sz from rfl]
      exact h
    exact le_trans hstep (ih v)

/-- **末态索引封顶 `log* |V|`**。 -/
theorem LTrace.idx_le_lgStar {L L' : LSS V} (_T : LTrace L L') (v : V) :
    idx L'.sz L'.p v ≤ lgStar (Fintype.card V) :=
  PSS.idx_le_lgStar L'.toPSS v

/-- **索引增长判据**：父规模越过下一 ack 层 ⟹ 索引严格上升（未封顶时）。 -/
theorem idx_grow {p p' : V → V} {sz : V → ℕ} {v : V} (hpos : 0 < sz v)
    (hle : ack (idx sz p v + 1) (sz v) ≤ sz (p' v))
    (hlt : idx sz p v < lev sz v) :
    idx sz p v + 1 ≤ idx sz p' v := by
  by_cases hp' : p' v = v
  · exfalso
    have h1 : sz v + 1 ≤ ack (idx sz p v + 1) (sz v) := ack_ge_succ _ (by omega)
    rw [hp'] at hle
    omega
  · rw [idx_nonroot hp']
    exact Nat.le_findGreatest (P := fun k => ack k (sz v) ≤ sz (p' v)) hlt hle

/-- **全链压缩的增长判据**：链上点的新父是根，越过下一 ack 层则索引严格上升。 -/
theorem PSS.idx_compress_grow (S : PSS V) {x v : V} (hv : v ∈ chainSet S.p S.ac x)
    (hle : ack (S.idx v + 1) (S.sz v) ≤ S.sz (rootO S.p S.ac x))
    (hlt : S.idx v < lev S.sz v) :
    S.idx v + 1 ≤ (S.compress x).idx v := by
  apply idx_grow (p := S.p) (p' := (S.compress x).p) (sz := S.sz) (S.inv.pos v) ?_ hlt
  show ack (S.idx v + 1) (S.sz v) ≤ S.sz ((S.compress x).p v)
  rw [S.compress_p_mem hv]
  exact hle

end Session

/-! ## 实例（一）：既有轨迹上的索引不减 -/

namespace IdxTraceDemo

open Session

/-- `Fin 8` 链查找轨迹上点 `2` 的索引不减。 -/
theorem demo_ld_idx_nondec :
    idx ChainTraceDemo.LD.sz ChainTraceDemo.LD.p (2 : Fin 8)
      ≤ idx (ChainTraceDemo.LD.runFind [2]).sz
          (ChainTraceDemo.LD.runFind [2]).p (2 : Fin 8) :=
  ChainTraceDemo.tD.idx_nondec 2

/-- 末态索引封顶 `log* 8`。 -/
theorem demo_ld_idx_le_lgStar :
    idx (ChainTraceDemo.LD.runFind [2]).sz
        (ChainTraceDemo.LD.runFind [2]).p (2 : Fin 8) ≤ lgStar (Fintype.card (Fin 8)) :=
  ChainTraceDemo.tD.idx_le_lgStar 2

/-- `Fin 2` 合并轨迹上被挂点 `1` 的索引不减。 -/
theorem demo_flat_idx_nondec :
    idx LSSDemo.flatLSS.sz LSSDemo.flatLSS.p (1 : Fin 2)
      ≤ idx (LSSDemo.flatLSS.link 0 1 rfl rfl (by decide) (by decide) (by decide)).sz
          (LSSDemo.flatLSS.link 0 1 rfl rfl (by decide) (by decide) (by decide)).p
          (1 : Fin 2) :=
  RootCountDemo.flatTrace.idx_nondec 1

end IdxTraceDemo

/-! ## 实例（二）：`Fin 16` 链 `2→1→0`——有效压缩使索引严格上升 -/

namespace IdxTraceDemo

open Session

/-- 父函数：`2→1→0`，其余自环。 -/
def pE : Fin 16 → Fin 16 := fun z => if z = 2 then 1 else if z = 1 then 0 else z

/-- 规模表：根 `0` 为 16、`1` 为 4、`2` 为 2，其余 1。 -/
def szE : Fin 16 → ℕ :=
  fun z => if z = 0 then 16 else if z = 1 then 4 else if z = 2 then 2 else 1

theorem pE_two : pE (2 : Fin 16) = 1 := by decide

theorem pE_one : pE (1 : Fin 16) = 0 := by decide

/-- 点的轨道（`1`）：`k = 0` 原地，之后恒 `0`。 -/
theorem orbit_pE_one : ∀ k : ℕ, orbit pE k (1 : Fin 16) = if k = 0 then 1 else 0
  | 0 => by rw [if_pos rfl]; rfl
  | k + 1 => by
    rw [orbit_succ, orbit_pE_one k]
    by_cases hk : k = 0
    · rw [if_pos hk, if_neg (show k + 1 ≠ 0 by omega)]
      exact pE_one
    · rw [if_neg hk, if_neg (show k + 1 ≠ 0 by omega)]
      show pE 0 = 0
      decide

/-- 点的轨道（`2`）：`0↦2`、`1↦1`、之后恒 `0`。 -/
theorem orbit_pE_two :
    ∀ k : ℕ, orbit pE k (2 : Fin 16) = if k = 0 then 2 else if k = 1 then 1 else 0
  | 0 => by rw [if_pos rfl]; rfl
  | k + 1 => by
    rw [orbit_succ, orbit_pE_two k]
    by_cases hk : k = 0
    · rw [if_pos hk, if_neg (show k + 1 ≠ 0 by omega), if_pos (show k + 1 = 1 by omega)]
      exact pE_two
    · rw [if_neg hk, if_neg (show k + 1 ≠ 0 by omega)]
      by_cases hk1 : k = 1
      · rw [if_pos hk1, if_neg (show k + 1 ≠ 1 by omega)]
        exact pE_one
      · rw [if_neg hk1, if_neg (show k + 1 ≠ 1 by omega)]
        show pE 0 = 0
        decide

/-- 其余点的轨道恒在原地。 -/
theorem orbit_pE_off (w : Fin 16) (hw1 : w ≠ 1) (hw2 : w ≠ 2) :
    ∀ k : ℕ, orbit pE k w = w := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orbit_succ, ih]
    show pE w = w
    simp [pE, hw1, hw2]

/-- 无环：`2→1→0` 与所有自环。 -/
theorem pE_acyclic : OrbitAcyclic pE := by
  intro x k hk heq
  by_cases h1 : x = 1
  · subst h1
    rw [orbit_pE_one k] at heq
    by_cases hk0 : k = 0
    · omega
    · rw [if_neg hk0] at heq
      exact absurd heq (by decide)
  · by_cases h2 : x = 2
    · subst h2
      rw [orbit_pE_two k] at heq
      by_cases hk0 : k = 0
      · omega
      · rw [if_neg hk0] at heq
        by_cases hk1 : k = 1
        · rw [if_pos hk1] at heq
          exact absurd heq (by decide)
        · rw [if_neg hk1] at heq
          exact absurd heq (by decide)
    · rw [orbit_pE_off x h1 h2 k] at heq
      simp [pE, h1, h2]

/-- 规模不变量（`16, 4, 2, 1` 全覆盖）。 -/
theorem szE_inv : SizeInv pE szE := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    fin_cases z <;> decide
  · intro z hz
    fin_cases z <;> simp [pE, szE] at hz ⊢
  · intro z hz
    fin_cases z <;> simp [pE, szE] at hz ⊢

/-- `Fin 16` 链的会话状态。 -/
def SE : PSS (Fin 16) := ⟨pE, pE_acyclic, szE, szE_inv⟩

/-- `2` 的根是 `0`。 -/
theorem rootE_two : rootO pE pE_acyclic (2 : Fin 16) = 0 := by
  have h1 : orbit pE 2 (2 : Fin 16) = 0 := by
    rw [orbit_pE_two 2]
    rw [if_neg (by decide : ¬(2 : ℕ) = 0), if_neg (by decide : ¬(2 : ℕ) = 1)]
  have hroot : orbit pE (dep pE pE_acyclic (2 : Fin 16)) (2 : Fin 16)
      = rootO pE pE_acyclic 2 := orbit_eq_rootO pE_acyclic (le_refl _)
  exact (fix_unique_orbit h1 (by decide : pE 0 = 0) hroot (rootO_fix pE_acyclic 2)).symm

/-- `2` 在自身的链上。 -/
theorem mem_chain_twoE : (2 : Fin 16) ∈ chainSet pE pE_acyclic 2 :=
  (mem_chainSet pE_acyclic 2 2).mpr
    ⟨0, lt_dep_of_nonfix pE_acyclic 2 (by rw [orbit_zero]; show pE 2 ≠ 2; decide), rfl⟩

/-- `szE 2 = 2` 的层是 1。 -/
theorem levE_two : lev szE (2 : Fin 16) = 1 :=
  lev_eq_of (sz := szE) (v := 2) (k := 1) (by decide) (by decide)

/-- 压缩前：旧父 `1` 规模 `4 < ack 1 2 = 16`，索引为 0。 -/
theorem idxE_two_before : SE.idx (2 : Fin 16) = 0 := by
  have hne : pE (2 : Fin 16) ≠ 2 := by decide
  rw [show SE.idx (2 : Fin 16) = idx szE pE 2 from rfl,
    idx_nonroot (sz := szE) (p := pE) (v := 2) hne, levE_two, Nat.findGreatest_eq_iff]
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · intro hne0
    exact absurd rfl hne0
  · intro j hj hj1
    have hj' : j = 1 := by omega
    rw [hj']
    show ¬ (ack 1 (szE 2) ≤ szE (pE 2))
    decide

/-- 压缩后：新父是根 `0`、规模 `16 = ack 1 2`，索引为 1。 -/
theorem idxE_two_after : (SE.compress 2).idx (2 : Fin 16) = 1 := by
  have hp : (SE.compress 2).p (2 : Fin 16) = 0 := by
    rw [PSS.compress_p_mem SE mem_chain_twoE, show rootO SE.p SE.ac 2 = 0 from rootE_two]
  show idx (SE.compress 2).sz ((SE.compress 2).p) (2 : Fin 16) = 1
  rw [show (SE.compress 2).sz = szE from rfl]
  rw [idx_nonroot (show (SE.compress 2).p (2 : Fin 16) ≠ 2 by rw [hp]; decide), levE_two,
    Nat.findGreatest_eq_iff]
  refine ⟨le_rfl, ?_, ?_⟩
  · intro _
    show ack 1 (szE (2 : Fin 16)) ≤ szE ((SE.compress 2).p (2 : Fin 16))
    rw [hp]
    decide
  · intro j hj _
    omega

/-- **有效压缩使索引严格上升**（走 `PSS.idx_compress_grow` 判据）。 -/
theorem demo_idx_grow :
    SE.idx (2 : Fin 16) + 1 ≤ (SE.compress 2).idx (2 : Fin 16) := by
  have hle : ack (SE.idx (2 : Fin 16) + 1) (SE.sz 2) ≤ SE.sz (rootO SE.p SE.ac 2) := by
    rw [show SE.idx (2 : Fin 16) = 0 from idxE_two_before,
      show rootO SE.p SE.ac 2 = 0 from rootE_two]
    show ack 1 (SE.sz 2) ≤ SE.sz 0
    decide
  have hlt : SE.idx (2 : Fin 16) < lev SE.sz 2 := by
    rw [show SE.idx (2 : Fin 16) = 0 from idxE_two_before, show lev SE.sz 2 = 1 from levE_two]
    omega
  exact SE.idx_compress_grow mem_chain_twoE hle hlt

/-- 同一事实的数值形态：`0 + 1 ≤ 1`。 -/
theorem demo_idx_grow_value :
    SE.idx (2 : Fin 16) = 0 ∧ (SE.compress 2).idx (2 : Fin 16) = 1 :=
  ⟨idxE_two_before, idxE_two_after⟩

end IdxTraceDemo

end DLMST
