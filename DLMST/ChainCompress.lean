import DLMST.SizeLev
import DLMST.TarjanIdx

/-!
# 第三百九十四批：会话层的全集链压缩（ChainCompress）

边界 (ii) 第二层。第 393 批的索引动力学只覆盖**单点压缩**（`compressP` 只改 `x`）；
并对齐**全集链压缩**（查找路径上所有点挂到根——**并查集语义，自建实现层**；论文无并查集）。
本批在会话模型 `PSS` 上定义它：

* `chainSet p ac x = {orbit k x : k < dep x}`（`x` 的父链**非根**点集；根不在内）；
* **`compressChain p ac x`**：链上点全部挂到 `rootO x`，链外不动；
* 结构引理：`mem_chainSet`、`rootO_not_mem_chainSet`（根 ∉ 链，用无环性排掉周期）、
  `self_mem_chainSet_iff`（`x` 在链上 ⟺ `x` 非根）、`orbit_mem_chainSet`、
  `rootO_orbit`（轨道上任一点的根 = 该轨道的根，`fix_unique_orbit`）；
* **`compressChain_acyclic`**（压缩保持无环：链上点直达根，链外沿原轨道——两种情形
  用 `orbit_compressChain_below` / `orbit_compressChain_mem` 刻画轨道）；
* **`SizeInv_compressChain`**（压缩保持翻倍不变量：链上点的唯一新边由
  `two_mul_sz_le_rootO` 满足）；
* `PSS.compress`（全集链查找后的状态）；
* **索引动力学**：`PSS.idx_compress_mem`（链上点索引不减——父规模经
  `sz_orbit_le_root` 增到根）、`PSS.idx_compress_not_mem`（链外点索引不变）、
  **`PSS.idxPot_compress_ge`**（一次全集链查找后索引势不减）；
* 实例：平坦状态上链为空（`flat_chainSet_empty`、`flat_compress_p`）。

**边界（诚实）**：仍缺 Tarjan 记账的组合引擎——「秩 ≥ r 的结点数 ≤ n/2^r」
（需要冻结分量的层叠性，约 150–250 行）、同层扫描的级数递推
`T(m,r) ≤ T(m, log r) + O(m)` 与迭代得 `O(m log* n)`／`O((m+n) log* n)`；
义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 父链点集 -/

/-- `x` 的父链（首次不动点之前的所有点，**不含根**）。 -/
noncomputable def chainSet (p : V → V) (ac : OrbitAcyclic p) (x : V) : Finset V :=
  (Finset.range (dep p ac x)).image (fun k => orbit p k x)

theorem mem_chainSet {p : V → V} (ac : OrbitAcyclic p) (x z : V) :
    z ∈ chainSet p ac x ↔ ∃ k, k < dep p ac x ∧ orbit p k x = z := by
  unfold chainSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, he⟩
    exact ⟨k, Finset.mem_range.mp hk, he⟩
  · rintro ⟨k, hk, he⟩
    exact ⟨k, Finset.mem_range.mpr hk, he⟩

/-- 根不在自己的父链上。 -/
theorem rootO_not_mem_chainSet {p : V → V} (ac : OrbitAcyclic p) (x : V) :
    rootO p ac x ∉ chainSet p ac x := by
  intro hmem
  obtain ⟨k, hk, he⟩ := (mem_chainSet ac x _).mp hmem
  have hy : orbit p (dep p ac x - k) (orbit p k x) = orbit p k x := by
    rw [← orbit_add]
    have hkl : k + (dep p ac x - k) = dep p ac x := Nat.add_sub_of_le (Nat.le_of_lt hk)
    rw [hkl]
    exact he.symm
  have hpos : 0 < dep p ac x - k := Nat.sub_pos_of_lt hk
  exact dep_min ac x hk (ac (orbit p k x) (dep p ac x - k) hpos hy)

/-- `x` 在链上 ⟺ `x` 非根。 -/
theorem self_mem_chainSet_iff {p : V → V} (ac : OrbitAcyclic p) (x : V) :
    x ∈ chainSet p ac x ↔ p x ≠ x := by
  rw [mem_chainSet]
  constructor
  · rintro ⟨k, hk, he⟩ hfix
    have h0 := dep_eq_zero_of_fix ac hfix
    omega
  · intro hne
    exact ⟨0, Nat.pos_of_ne_zero (dep_ne_zero_of_nonfix ac hne), rfl⟩

/-- 轨道上的点（首达根之前）都在链上。 -/
theorem orbit_mem_chainSet {p : V → V} (ac : OrbitAcyclic p) (x : V) {k : ℕ}
    (hk : k < dep p ac x) : orbit p k x ∈ chainSet p ac x :=
  (mem_chainSet ac x _).mpr ⟨k, hk, rfl⟩

/-- 轨道上任一点的根就是出发点的根。 -/
theorem rootO_orbit {p : V → V} (ac : OrbitAcyclic p) (x : V) (k : ℕ) :
    rootO p ac (orbit p k x) = rootO p ac x :=
  fix_unique_orbit
    (p := p) (y := x) (z₁ := rootO p ac (orbit p k x)) (z₂ := rootO p ac x)
    (k := k + dep p ac (orbit p k x)) (j := dep p ac x)
    (by rw [orbit_add]; rfl)
    (rootO_fix ac _)
    rfl
    (rootO_fix ac x)

/-! ## 全集链压缩 -/

/-- 全集链压缩：链上点直挂根，链外不动。 -/
noncomputable def compressChain (p : V → V) (ac : OrbitAcyclic p) (x : V) : V → V :=
  fun z => if z ∈ chainSet p ac x then rootO p ac x else p z

theorem compressChain_of_mem {p : V → V} (ac : OrbitAcyclic p) (x : V) {z : V}
    (hz : z ∈ chainSet p ac x) : compressChain p ac x z = rootO p ac x := by
  unfold compressChain
  exact if_pos hz

theorem compressChain_of_not_mem {p : V → V} (ac : OrbitAcyclic p) (x : V) {z : V}
    (hz : z ∉ chainSet p ac x) : compressChain p ac x z = p z := by
  unfold compressChain
  exact if_neg hz

/-- 根在压缩下不动。 -/
theorem compressChain_root {p : V → V} (ac : OrbitAcyclic p) (x : V) :
    compressChain p ac x (rootO p ac x) = rootO p ac x := by
  rw [compressChain_of_not_mem ac x (rootO_not_mem_chainSet ac x)]
  exact rootO_fix ac x

/-! ## 轨道刻画与无环保持 -/

/-- 首次进入链之前，压缩后的轨道与原轨道一致。 -/
theorem orbit_compressChain_below {p : V → V} (ac : OrbitAcyclic p) (x z : V) :
    ∀ t, (∀ j, j < t → orbit p j z ∉ chainSet p ac x) →
      orbit (compressChain p ac x) t z = orbit p t z := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [orbit_succ, orbit_succ]
    have hprev : orbit (compressChain p ac x) t z = orbit p t z :=
      ih (fun j hj => ht j (by omega))
    rw [hprev]
    rw [compressChain_of_not_mem ac x (ht t (by omega))]

/-- 一旦在链上，压缩后的轨道立刻停在根。 -/
theorem orbit_compressChain_mem {p : V → V} (ac : OrbitAcyclic p) {x z : V}
    (hz : z ∈ chainSet p ac x) :
    ∀ t, 0 < t → orbit (compressChain p ac x) t z = rootO p ac x := by
  intro t
  induction t with
  | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
  | succ t ih =>
    intro _
    rw [orbit_succ]
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0, orbit_zero]
      exact compressChain_of_mem ac x hz
    · rw [ih hpos]
      exact compressChain_root ac x

/-- **全集链压缩保持无环**。 -/
theorem compressChain_acyclic {p : V → V} (ac : OrbitAcyclic p) (x : V) :
    OrbitAcyclic (compressChain p ac x) := by
  intro z k hk hcyc
  by_cases hz : z ∈ chainSet p ac x
  · rw [compressChain_of_mem ac x hz]
    exfalso
    have hroot := orbit_compressChain_mem ac hz k hk
    rw [hcyc] at hroot
    rw [hroot] at hz
    exact rootO_not_mem_chainSet ac x hz
  · rw [compressChain_of_not_mem ac x hz]
    by_cases hex : ∃ t, orbit p t z ∈ chainSet p ac x
    · let P : ℕ → Prop := fun t => orbit p t z ∈ chainSet p ac x
      have hex' : ∃ t, P t := hex
      let m := Nat.find (p := P) hex'
      have hm : orbit p m z ∈ chainSet p ac x := Nat.find_spec (p := P) hex'
      have hmin : ∀ j, j < m → orbit p j z ∉ chainSet p ac x :=
        fun j hj => Nat.find_min (p := P) hex' hj
      by_cases hkm : k ≤ m
      · have hbelow := orbit_compressChain_below ac x z k (fun j hj => hmin j (by omega))
        rw [hbelow] at hcyc
        exact ac z k hk hcyc
      · have hmk : m < k := by omega
        have hbelow := orbit_compressChain_below ac x z m (fun j hj => hmin j hj)
        have hmem : orbit (compressChain p ac x) m z ∈ chainSet p ac x := by
          rw [hbelow]
          exact hm
        have hrootm : orbit (compressChain p ac x) (k - m)
            (orbit (compressChain p ac x) m z) = rootO p ac x :=
          orbit_compressChain_mem ac hmem (k - m) (by omega)
        have hadd : orbit (compressChain p ac x) k z
            = orbit (compressChain p ac x) (k - m) (orbit (compressChain p ac x) m z) := by
          have h := orbit_add (compressChain p ac x) m (k - m) z
          rw [Nat.add_sub_of_le (Nat.le_of_lt hmk)] at h
          exact h
        have hzr : z = rootO p ac x := by
          rw [← hcyc]
          exact hadd.trans hrootm
        rw [hzr]
        exact rootO_fix ac x
    · push Not at hex
      have hbelow := orbit_compressChain_below ac x z k (fun j hj => hex j)
      rw [hbelow] at hcyc
      exact ac z k hk hcyc

/-- **全集链压缩保持规模不变量**。 -/
theorem SizeInv_compressChain {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (ac : OrbitAcyclic p) (x : V) : SizeInv (compressChain p ac x) sz := by
  refine ⟨hwf.pos, ?_, ?_⟩
  · intro v hv
    by_cases hz : v ∈ chainSet p ac x
    · rw [compressChain_of_mem ac x hz] at hv
      rw [← hv] at hz
      exact absurd hz (rootO_not_mem_chainSet ac x)
    · rw [compressChain_of_not_mem ac x hz] at hv
      exact hwf.card_le v hv
  intro z hne
  by_cases hz : z ∈ chainSet p ac x
  · rw [compressChain_of_mem ac x hz] at hne ⊢
    obtain ⟨k, hk, rfl⟩ := (mem_chainSet ac x z).mp hz
    have hroot : rootO p ac (orbit p k x) = rootO p ac x := rootO_orbit ac x k
    have hne2 : p (orbit p k x) ≠ orbit p k x := by
      intro hfix
      apply hne
      rw [← hroot]
      exact rootO_of_fix ac hfix
    have := two_mul_sz_le_rootO hwf ac hne2
    rwa [hroot] at this
  · rw [compressChain_of_not_mem ac x hz] at hne ⊢
    exact hwf.doub z hne

/-! ## 会话状态与索引动力学 -/

/-- 全集链查找后的状态。 -/
noncomputable def PSS.compress (S : PSS V) (x : V) : PSS V :=
  ⟨compressChain S.p S.ac x, compressChain_acyclic S.ac x, S.sz,
    SizeInv_compressChain S.inv S.ac x⟩

theorem PSS.compress_p_mem (S : PSS V) {x z : V} (hz : z ∈ chainSet S.p S.ac x) :
    (S.compress x).p z = rootO S.p S.ac x :=
  compressChain_of_mem S.ac x hz

theorem PSS.compress_p_not_mem (S : PSS V) {x z : V} (hz : z ∉ chainSet S.p S.ac x) :
    (S.compress x).p z = S.p z :=
  compressChain_of_not_mem S.ac x hz

/-- 链上点的索引不减（父规模升到根）。 -/
theorem PSS.idx_compress_mem (S : PSS V) {x z : V} (hz : z ∈ chainSet S.p S.ac x) :
    S.idx z ≤ (S.compress x).idx z := by
  refine idx_mono_of_parent_le (sz := S.sz) (p := S.p) (p' := (S.compress x).p)
    (v := z) S.inv ?_
  rw [S.compress_p_mem hz]
  obtain ⟨k, hk, rfl⟩ := (mem_chainSet S.ac x z).mp hz
  have hp : S.p (orbit S.p k x) = orbit S.p (k + 1) x :=
    (orbit_succ S.p k x).symm
  rw [hp]
  exact sz_orbit_le_root S.inv S.ac x (k := k + 1) (by omega)

/-- 链外点的索引不变。 -/
theorem PSS.idx_compress_not_mem (S : PSS V) {x z : V} (hz : z ∉ chainSet S.p S.ac x) :
    (S.compress x).idx z = S.idx z :=
  idx_congr (p := (S.compress x).p) (p' := S.p) (v := z) (S.compress_p_not_mem hz)

/-- **一次全集链查找后索引势不减**。 -/
theorem PSS.idxPot_compress_ge (S : PSS V) (x : V) : S.idxPot ≤ (S.compress x).idxPot := by
  unfold PSS.idxPot
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : z ∈ chainSet S.p S.ac x
  · exact S.idx_compress_mem hz
  · rw [S.idx_compress_not_mem hz]

end Session

/-! ## 实例：平坦状态链为空 -/

namespace SizeLevDemo

open Session

theorem flat_chainSet_empty (x : Fin 2) : chainSet flatPSS.p flatPSS.ac x = ∅ := by
  unfold chainSet
  have h0 : dep flatPSS.p flatPSS.ac x = 0 := dep_eq_zero_of_fix flatPSS.ac rfl
  rw [h0]
  simp

theorem flat_compress_p : (flatPSS.compress 0).p = flatPSS.p := by
  funext z
  exact PSS.compress_p_not_mem flatPSS (by rw [flat_chainSet_empty]; simp)

end SizeLevDemo

end DLMST
