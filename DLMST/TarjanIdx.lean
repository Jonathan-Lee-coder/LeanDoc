import DLMST.SizeLev
import DLMST.Ackermann

/-!
# 第三百九十三批：Tarjan 索引层——`idx` 与压缩下的单调性（TarjanIdx）

边界 (ii)（逆 Ackermann α 记账）的第一层。会话模型 `PSS` 已带规模不变量与层函数；
本批给出 Tarjan 的**索引** `idx`：非根点 `v` 的父指针能「承受」的最大 Ackermann 层
（受 `lev` 封顶），根取 0。

* **`idx`**：`if p v = v then 0 else max{k ≤ lev sz v : ack k (sz v) ≤ sz (p v)}`；
* `idx_le_lev`（索引 ≤ 层）、`idx_spec`（非根：`ack (idx) (sz v) ≤ sz (p v)`，
  由 `SizeInv.doub` 在 `k = 0` 处给出见证）；
* **`not_ack_succ_of_idx_lt_lev`**：索引未封顶时，**下一个** Ackermann 层严格超出
  父规模（`sz (p v) < ack (idx+1) (sz v)`）——`findGreatest` 极大性给出的「倍增窗口」；
* `idx_congr`（索引只看 `p v` 这一格）、`idx_mono_of_parent_le`（父规模变大 ⟹ 索引不减）；
* 会话状态：`PSS.idx`／`idxPot = Σ idx`，`PSS.idx_le_lgStar`（索引 ≤ `log* |V|`）、
  **`PSS.idxPot_le`**（`Σ idx ≤ |V| · log* |V|`）、**`PSS.idxPot_find_ge`**
  （单点查找后索引势不减）；
* 压缩动力学：`PSS.idx_find_self`（被压缩点索引不减——新父是根，规模不减）、
  `PSS.idx_find_other`（其余点索引不变）；
* 非空实例：`flatPSS` 上 `idx = 0`。

**边界（诚实）**：这是 α 记账的**静态 + 单点压缩**层。全集链压缩（并查集语义——自建实现层，
论文无并查集；等价于 UF 层 `compressPath`）在会话模型尚未定义，HU/Tarjan 的「同层扫描 ⟹ 索引严格上升」
引理与运行级 telescoping（得 `O(m α)`／`O((m+n) log* n)`）仍未写；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Tarjan 索引：根取 0；非根取父规模能承受的最大 Ackermann 层（受层封顶）。 -/
noncomputable def idx (sz : V → ℕ) (p : V → V) (v : V) : ℕ :=
  if p v = v then 0
  else Nat.findGreatest (fun k => ack k (sz v) ≤ sz (p v)) (lev sz v)

/-- 根点索引为 0。 -/
theorem idx_root {sz : V → ℕ} {p : V → V} {v : V} (h : p v = v) : idx sz p v = 0 := by
  unfold idx
  rw [if_pos h]

/-- 非根点索引展开为 `findGreatest`。 -/
theorem idx_nonroot {sz : V → ℕ} {p : V → V} {v : V} (h : p v ≠ v) :
    idx sz p v = Nat.findGreatest (fun k => ack k (sz v) ≤ sz (p v)) (lev sz v) := by
  unfold idx
  rw [if_neg h]

/-- 索引不超过层。 -/
theorem idx_le_lev (sz : V → ℕ) (p : V → V) (v : V) : idx sz p v ≤ lev sz v := by
  unfold idx
  by_cases h : p v = v
  · rw [if_pos h]
    exact Nat.zero_le _
  · rw [if_neg h]
    exact Nat.findGreatest_le (P := fun k => ack k (sz v) ≤ sz (p v)) (lev sz v)

/-- **索引的功能性**：非根点的父指针确实「承受」`ack (idx)` 大小的下一块。 -/
theorem idx_spec {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) {v : V} (h : p v ≠ v) :
    ack (idx sz p v) (sz v) ≤ sz (p v) := by
  rw [idx_nonroot h]
  exact Nat.findGreatest_spec (P := fun k => ack k (sz v) ≤ sz (p v))
    (m := 0) (n := lev sz v) (Nat.zero_le _) (by
      show ack 0 (sz v) ≤ sz (p v)
      rw [ack_zero]
      exact hwf.doub v h)

/-- **倍增窗口**：索引未封顶（`idx < lev`）时，下一个 Ackermann 层严格超出父规模。 -/
theorem not_ack_succ_of_idx_lt_lev {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) {v : V}
    (h : idx sz p v < lev sz v) :
    sz (p v) < ack (idx sz p v + 1) (sz v) := by
  by_cases hroot : p v = v
  · rw [idx_root hroot] at h ⊢
    rw [hroot]
    show sz v < ack 1 (sz v)
    have := ack_ge_succ 1 (hwf.pos v)
    omega
  · rw [idx_nonroot hroot] at h ⊢
    have hg := Nat.findGreatest_is_greatest
      (P := fun k => ack k (sz v) ≤ sz (p v))
      (n := lev sz v) (k := Nat.findGreatest (fun k => ack k (sz v) ≤ sz (p v)) (lev sz v) + 1)
      (Nat.lt_succ_self _) (by omega)
    exact Nat.lt_of_not_le hg

/-- 索引只看 `p v` 这一格。 -/
theorem idx_congr {sz : V → ℕ} {p p' : V → V} {v : V} (h : p v = p' v) :
    idx sz p v = idx sz p' v := by
  unfold idx
  rw [h]

/-- 父的规模不超过 `v` 自身规模时（如 `p' v = v`），索引为 0。 -/
theorem idx_eq_zero_of_parent_root {p p' : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) {v : V}
    (hle : sz (p v) ≤ sz (p' v)) (hroot : p' v = v) : idx sz p v = 0 := by
  by_cases hp : p v = v
  · exact idx_root hp
  · rw [idx_nonroot hp, Nat.findGreatest_eq_iff]
    refine ⟨Nat.zero_le _, ?_, ?_⟩
    · intro hne
      exact absurd rfl hne
    · intro n hn _ hP
      have hmono : ack 0 (sz v) ≤ ack n (sz v) := ack_mono_row (Nat.zero_le n) _
      rw [ack_zero] at hmono
      have hpv : sz (p' v) = sz v := by rw [hroot]
      have := hwf.pos v
      omega

/-- 父规模不减 ⟹ 索引不减。 -/
theorem idx_mono_of_parent_le {p p' : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) {v : V}
    (hle : sz (p v) ≤ sz (p' v)) : idx sz p v ≤ idx sz p' v := by
  by_cases hp : p v = v
  · rw [idx_root hp]
    exact Nat.zero_le _
  · rw [idx_nonroot hp]
    by_cases hp' : p' v = v
    · have hz := idx_eq_zero_of_parent_root hwf hle hp'
      rw [idx_nonroot hp] at hz
      rw [hz, idx_root hp']
    · rw [idx_nonroot hp']
      have hspec : ack (Nat.findGreatest (fun k => ack k (sz v) ≤ sz (p v)) (lev sz v)) (sz v)
          ≤ sz (p v) := by
        have := Session.idx_spec hwf hp
        rwa [idx_nonroot hp] at this
      exact Nat.le_findGreatest (P := fun k => ack k (sz v) ≤ sz (p' v)) (n := lev sz v)
        (Nat.findGreatest_le _) (le_trans hspec hle)

/-- 状态上的索引。 -/
noncomputable def PSS.idx (S : PSS V) (v : V) : ℕ := _root_.DLMST.Session.idx S.sz S.p v

/-- 索引势：Σ_v idx。 -/
noncomputable def PSS.idxPot (S : PSS V) : ℕ := ∑ v : V, S.idx v

/-- 索引 ≤ 层。 -/
theorem PSS.idx_le_lev (S : PSS V) (v : V) : S.idx v ≤ lev S.sz v :=
  Session.idx_le_lev S.sz S.p v

/-- 索引 ≤ `log* |V|`。 -/
theorem PSS.idx_le_lgStar (S : PSS V) (v : V) : S.idx v ≤ lgStar (Fintype.card V) :=
  le_trans (S.idx_le_lev v) (S.lev_le v)

/-- 非根点：父指针承受 `ack (idx)` 块。 -/
theorem PSS.idx_spec (S : PSS V) {v : V} (h : S.p v ≠ v) :
    ack (S.idx v) (S.sz v) ≤ S.sz (S.p v) :=
  Session.idx_spec S.inv h

/-- 索引未封顶 ⟹ 下一层越过父规模。 -/
theorem PSS.idx_lt_lev_bound (S : PSS V) {v : V} (h : S.idx v < lev S.sz v) :
    S.sz (S.p v) < ack (S.idx v + 1) (S.sz v) :=
  not_ack_succ_of_idx_lt_lev S.inv h

/-- 索引势 ≤ `|V| · log* |V|`。 -/
theorem PSS.idxPot_le (S : PSS V) :
    S.idxPot ≤ Fintype.card V * lgStar (Fintype.card V) := by
  unfold PSS.idxPot
  calc ∑ v : V, S.idx v ≤ ∑ _v : V, lgStar (Fintype.card V) :=
        Finset.sum_le_sum (fun v _ => S.idx_le_lgStar v)
    _ = Fintype.card V * lgStar (Fintype.card V) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **单点压缩动力学（自身）**：压缩 `x` 后 `x` 的索引不减（新父是根，规模不减）。 -/
theorem PSS.idx_find_self (S : PSS V) (x : V) : S.idx x ≤ (S.find x).idx x := by
  by_cases hx : S.p x = x
  · have hfix : (S.find x).p x = x := by
      show compressP S.p S.ac x x = x
      rw [compressP_eq_of_root S.ac hx]
      exact hx
    rw [show (S.find x).idx x = 0 from idx_root hfix]
    rw [show S.idx x = 0 from idx_root hx]
  · apply idx_mono_of_parent_le S.inv
    show S.sz (S.p x) ≤ S.sz ((S.find x).p x)
    have hp : (S.find x).p x = rootO S.p S.ac x := by
      show compressP S.p S.ac x x = rootO S.p S.ac x
      unfold compressP
      exact linkP_b _ _
    rw [hp]
    have hdep : 1 ≤ dep S.p S.ac x := by
      have := dep_ne_zero_of_nonfix S.ac hx
      omega
    have h := sz_orbit_le_root S.inv S.ac x (k := 1) hdep
    rwa [orbit_one] at h

/-- **单点压缩动力学（其余点）**：未被压缩的点索引不变。 -/
theorem PSS.idx_find_other (S : PSS V) {x y : V} (hy : y ≠ x) :
    (S.find x).idx y = S.idx y := by
  apply idx_congr
  show compressP S.p S.ac x y = S.p y
  unfold compressP
  exact linkP_of_ne hy

/-- **索引势在查找下不减**。 -/
theorem PSS.idxPot_find_ge (S : PSS V) (x : V) : S.idxPot ≤ (S.find x).idxPot := by
  unfold PSS.idxPot
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : y = x
  · rw [hy]
    exact S.idx_find_self x
  · rw [S.idx_find_other hy]

end Session

/-! ## 非空实例 -/

namespace SizeLevDemo

open Session

/-- 平坦状态下索引为 0（所有点都是根）。 -/
theorem flat_idx_zero (v : Fin 2) : flatPSS.idx v = 0 :=
  idx_root rfl

/-- 平坦状态索引势为 0。 -/
theorem flat_idxPot : flatPSS.idxPot = 0 := by
  unfold PSS.idxPot
  apply Finset.sum_eq_zero
  intro v _
  exact flat_idx_zero v

/-- 平坦状态上索引势 ≤ `|V| log* |V|`。 -/
theorem flat_idxPot_le : flatPSS.idxPot ≤ Fintype.card (Fin 2) * lgStar (Fintype.card (Fin 2)) :=
  flatPSS.idxPot_le

end SizeLevDemo

end DLMST
