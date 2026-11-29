/-
# 非平凡链上的轨迹演示（第 419 批）

第 418 批在平坦层（无有效压缩）上测了 `LTrace.effTotal`；本批在**带 `MassInv` 的真链**
上把它跑出非零值：

- 状态：`Fin 8`，父函数 `pD`（`2→1→0`，其余 `→0`），规模 `szD`（`0↦8`、`1↦2`、其余 `1`）。
  冻结森林取 `f = pD`（`Shortcut.of_eq rfl`），于是 `MassInv`（`desc` 的基数）与
  精确规模一致：`desc 0 = univ`（8）、`desc 1 = {1,2}`（2）、`desc 2 = {2}`、其余 `{v}`。
- 结论：`LTrace.finds LD [2]` 上 **`effTotal 2 = 1`**（`2` 被有效压缩：旧父 `1` ≠ 根 `0`），
  且压缩后 **`(LD.find 2).p 2 = 0`**（真的跳到了根）；根 `0` 不计（链集排除根）；
  总界 `effTotal ≤ log₂ 8`。

**边界（诚实）**：这是单条查找轨迹；`changes` 与 `effTotal` 的联合式未写；Tarjan `idx`
层 α 核计（`O(m α)`）仍未写；无 RAM 计时；义务 4 不变。
-/

import DLMST.EffTrace
import DLMST.RankCount

namespace DLMST.ChainTraceDemo

open DLMST.Session

/-- `Fin 8` 上的真链：`2 → 1 → 0`，其余直接到 `0`。 -/
def pD : Fin 8 → Fin 8 := fun z => if z = 2 then 1 else if z = 1 then 0 else 0

/-- 与后代基数一致的规模表：`0` 为 8、`1` 为 2、其余 1。 -/
def szD : Fin 8 → ℕ := fun z => if z = 0 then 8 else if z = 1 then 2 else 1

theorem pD_zero : pD 0 = 0 := by decide

theorem pD_one : pD 1 = 0 := by decide

theorem pD_two : pD 2 = 1 := by decide

/-- `2` 以外一切点一步到 `0`（`pD` 只把 `2` 送到 `1`）。 -/
theorem pD_ne_two {z : Fin 8} (h : z ≠ 2) : pD z = 0 := by
  by_cases h1 : z = 1
  · subst h1; exact pD_one
  · simp [pD, h, h1]

/-- `w ≠ 2` 的轨道：`k = 0` 原地，之后恒为 `0`。 -/
theorem orbit_pD_off (w : Fin 8) (hw : w ≠ 2) :
    ∀ k : ℕ, orbit pD k w = if k = 0 then w else 0
  | 0 => by rw [if_pos rfl]; rfl
  | k + 1 => by
    rw [orbit_succ, orbit_pD_off w hw k]
    by_cases hk : k = 0
    · rw [if_pos hk, if_neg (show k + 1 ≠ 0 by omega)]
      exact pD_ne_two hw
    · rw [if_neg hk, if_neg (show k + 1 ≠ 0 by omega)]
      exact pD_zero

/-- 点 `2` 的轨道：`0↦2`、`1↦1`、之后恒为 `0`。 -/
theorem orbit_pD_two :
    ∀ k : ℕ, orbit pD k 2 = if k = 0 then 2 else if k = 1 then 1 else 0
  | 0 => by rw [if_pos rfl]; rfl
  | k + 1 => by
    rw [orbit_succ, orbit_pD_two k]
    by_cases hk : k = 0
    · rw [if_pos hk, pD_two, if_neg (show k + 1 ≠ 0 by omega),
        if_pos (show k + 1 = 1 by omega)]
    · rw [if_neg hk]
      by_cases hk1 : k = 1
      · rw [if_pos hk1, pD_one, if_neg (show k + 1 ≠ 0 by omega),
          if_neg (show k + 1 ≠ 1 by omega)]
      · rw [if_neg hk1, pD_zero, if_neg (show k + 1 ≠ 0 by omega),
          if_neg (show k + 1 ≠ 1 by omega)]

theorem pD_acyclic : OrbitAcyclic pD := by
  intro x k hk heq
  by_cases hx : x = 2
  · subst hx
    rcases k with _ | j
    · exact absurd hk (by omega)
    · rcases j with _ | j'
      · rw [orbit_pD_two 1] at heq
        rw [if_neg (show (1:ℕ) ≠ 0 by omega), if_pos rfl] at heq
        exact absurd heq (by decide)
      · rw [orbit_pD_two (j' + 2)] at heq
        rw [if_neg (show j' + 2 ≠ 0 by omega), if_neg (show j' + 2 ≠ 1 by omega)] at heq
        exact absurd heq (by decide)
  · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0; exact absurd hk (by omega)
    · by_cases hx0 : x = 0
      · subst hx0; exact pD_zero
      · rw [orbit_pD_off x hx k, if_neg (show k ≠ 0 by omega)] at heq
        exact absurd heq.symm hx0

/-! ## 后代集合与 `MassInv` -/

theorem desc_pD_zero : desc pD 0 = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro w
  rw [mem_desc]
  by_cases hw : w = 2
  · subst hw
    refine ⟨2, ?_⟩
    rw [orbit_pD_two 2, if_neg (show (2:ℕ) ≠ 0 by omega), if_neg (show (2:ℕ) ≠ 1 by omega)]
  · by_cases hw0 : w = 0
    · subst hw0; exact ⟨0, by rfl⟩
    · refine ⟨1, ?_⟩
      rw [orbit_pD_off w hw 1, if_neg (show (1:ℕ) ≠ 0 by omega)]

theorem desc_pD_one : desc pD 1 = {1, 2} := by
  ext w
  rw [mem_desc]
  constructor
  · intro ⟨k, hk⟩
    by_cases hw : w = 2
    · subst hw
      rcases k with _ | j
      · rw [orbit_pD_two 0, if_pos rfl] at hk
        exact absurd hk (by decide)
      · rcases j with _ | j'
        · simp
        · rw [orbit_pD_two (j' + 2),
            if_neg (show j' + 2 ≠ 0 by omega), if_neg (show j' + 2 ≠ 1 by omega)] at hk
          exact absurd hk (by decide)
    · rcases k with _ | j
      · rw [orbit_pD_off w hw 0, if_pos rfl] at hk
        subst hk
        simp
      · rw [orbit_pD_off w hw (j + 1), if_neg (show j + 1 ≠ 0 by omega)] at hk
        exact absurd hk (by decide)
  · intro hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ⟨0, by rfl⟩
    · refine ⟨1, ?_⟩
      rw [orbit_pD_two 1, if_neg (show (1:ℕ) ≠ 0 by omega), if_pos rfl]

theorem desc_pD_two : desc pD 2 = {2} := by
  ext w
  rw [mem_desc]
  constructor
  · intro ⟨k, hk⟩
    by_cases hw : w = 2
    · subst hw
      rcases k with _ | j
      · simp
      · rcases j with _ | j'
        · rw [orbit_pD_two 1, if_neg (show (1:ℕ) ≠ 0 by omega), if_pos rfl] at hk
          exact absurd hk (by decide)
        · rw [orbit_pD_two (j' + 2),
            if_neg (show j' + 2 ≠ 0 by omega), if_neg (show j' + 2 ≠ 1 by omega)] at hk
          exact absurd hk (by decide)
    · rcases k with _ | j
      · rw [orbit_pD_off w hw 0, if_pos rfl] at hk
        exact absurd hk hw
      · rw [orbit_pD_off w hw (j + 1), if_neg (show j + 1 ≠ 0 by omega)] at hk
        exact absurd hk (by decide)
  · intro hw
    rw [Finset.mem_singleton] at hw
    subst hw
    exact ⟨0, by rfl⟩

theorem desc_pD_other {v : Fin 8} (hv0 : v ≠ 0) (hv1 : v ≠ 1) (hv2 : v ≠ 2) :
    desc pD v = {v} := by
  ext w
  rw [mem_desc]
  constructor
  · intro ⟨k, hk⟩
    by_cases hw : w = 2
    · subst hw
      rcases k with _ | j
      · rw [orbit_pD_two 0, if_pos rfl] at hk
        exact absurd hk.symm hv2
      · rcases j with _ | j'
        · rw [orbit_pD_two 1, if_neg (show (1:ℕ) ≠ 0 by omega), if_pos rfl] at hk
          exact absurd hk.symm hv1
        · rw [orbit_pD_two (j' + 2),
            if_neg (show j' + 2 ≠ 0 by omega), if_neg (show j' + 2 ≠ 1 by omega)] at hk
          exact absurd hk.symm hv0
    · rcases k with _ | j
      · rw [orbit_pD_off w hw 0, if_pos rfl] at hk
        rw [hk]
        exact Finset.mem_singleton_self v
      · rw [orbit_pD_off w hw (j + 1), if_neg (show j + 1 ≠ 0 by omega)] at hk
        exact absurd hk.symm hv0
  · intro hw
    rw [Finset.mem_singleton] at hw
    subst hw
    exact ⟨0, by rfl⟩

theorem pD_mass : MassInv pD szD := by
  intro v
  show szD v = (desc pD v).card
  by_cases hv0 : v = 0
  · subst hv0
    rw [desc_pD_zero, Finset.card_univ, Fintype.card_fin]
    exact rfl
  · by_cases hv1 : v = 1
    · subst hv1
      rw [desc_pD_one]
      decide
    · by_cases hv2 : v = 2
      · subst hv2
        rw [desc_pD_two, Finset.card_singleton]
        exact rfl
      · rw [desc_pD_other hv0 hv1 hv2, Finset.card_singleton]
        simp [szD, hv0, hv1]

theorem pD_size : SizeInv pD szD := by
  refine ⟨?_, ?_, ?_⟩
  · intro z; fin_cases z <;> decide
  · intro z hz
    have h1 : z ≠ 1 := by
      intro h; subst h; rw [pD_one] at hz; exact absurd hz (by decide)
    have h2 : z ≠ 2 := by
      intro h; subst h; rw [pD_two] at hz; exact absurd hz (by decide)
    have h0 : z = 0 := by
      by_contra h0'
      rw [pD_ne_two h2] at hz
      exact h0' hz.symm
    subst h0
    show szD 0 ≤ Fintype.card (Fin 8)
    decide
  · intro z hz
    by_cases h0 : z = 0
    · subst h0; exact absurd pD_zero hz
    · by_cases h2 : z = 2
      · subst h2
        show 2 * szD 2 ≤ szD (pD 2)
        rw [pD_two]
        decide
      · have hp : pD z = 0 := pD_ne_two h2
        rw [hp]
        show 2 * szD z ≤ szD 0
        by_cases h1 : z = 1
        · subst h1; decide
        · have hsz : szD z = 1 := by simp [szD, h0, h1]
          rw [hsz]
          decide

/-! ## 双层态与轨迹 -/

/-- `Fin 8` 真链双层态（冻结森林 = 快捷指针）。 -/
noncomputable def LD : LSS (Fin 8) :=
  ⟨pD, pD_acyclic, szD, pD_size, pD_mass, pD, Shortcut.of_eq rfl⟩

/-- 对 `2` 查找一次的轨迹。 -/
noncomputable def tD : LTrace LD (LD.runFind [2]) :=
  LTrace.finds LD [2] (LTrace.nil _)

theorem pD_root_two : rootO pD LD.acp 2 = 0 := by
  have h1 : orbit pD 2 2 = 0 := by
    rw [orbit_pD_two 2, if_neg (show (2:ℕ) ≠ 0 by omega), if_neg (show (2:ℕ) ≠ 1 by omega)]
  have h2 : pD 0 = 0 := pD_zero
  have h3 : pD (rootO pD LD.acp 2) = rootO pD LD.acp 2 := rootO_fix LD.acp 2
  have h4 : orbit pD (dep pD LD.acp 2) 2 = rootO pD LD.acp 2 :=
    orbit_eq_rootO LD.acp (le_refl _)
  exact (fix_unique_orbit h1 h2 h4 h3).symm

/-- `2` 在压缩链上（`k = 0 < dep`，因为 `pD 2 ≠ 2`）。 -/
theorem mem_chain_two :
    2 ∈ chainSet LD.toPSS.p LD.toPSS.ac 2 :=
  (mem_chainSet LD.toPSS.ac 2 2).mpr
    ⟨0, lt_dep_of_nonfix LD.toPSS.ac 2 (by
      rw [orbit_zero]
      show LD.toPSS.p 2 ≠ 2
      decide), rfl⟩

/-- 有效压缩：`2` 的旧父 `1` 不是根 `0`。 -/
theorem eff_cond_two :
    2 ∈ chainSet LD.toPSS.p LD.toPSS.ac 2 ∧ LD.toPSS.p 2 ≠ rootO LD.toPSS.p LD.toPSS.ac 2 :=
  ⟨mem_chain_two, by
    rw [show rootO LD.toPSS.p LD.toPSS.ac 2 = 0 from pD_root_two]
    show LD.toPSS.p 2 ≠ 0
    decide⟩

/-- **轨迹上 `2` 被有效压缩一次**。 -/
theorem demo_effTotal_two : tD.effTotal 2 = 1 := by
  simp [tD, LTrace.effTotal, PSS.effCount, PSS.eff, eff_cond_two]

/-- 压缩真的把 `2` 挂到根 `0`。 -/
theorem demo_find_p_two : (LD.find 2).p 2 = 0 := by
  rw [LSS.find_p, compressChain_of_mem LD.acp 2 mem_chain_two]
  exact pD_root_two

theorem demo_effTotal_le : tD.effTotal 2 ≤ Nat.log2 (Fintype.card (Fin 8)) :=
  tD.effTotal_le 2

/-- 根 `0` 不计（链集排除根：`dep 0 = 0`）。 -/
theorem demo_effTotal_root : tD.effTotal 0 = 0 := by
  have hmem : 0 ∉ chainSet LD.toPSS.p LD.toPSS.ac 2 := by
    rw [show (0 : Fin 8) = rootO LD.toPSS.p LD.toPSS.ac 2 from pD_root_two.symm]
    exact rootO_not_mem_chainSet LD.toPSS.ac 2
  have heff : PSS.eff LD.toPSS 2 0 = 0 := by
    simp [PSS.eff, hmem]
  simp [tD, LTrace.effTotal, PSS.effCount, heff]

end DLMST.ChainTraceDemo
