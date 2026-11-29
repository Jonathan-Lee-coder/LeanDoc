import DLMST.LevelCount

/-!
# 第四百一十批：同层块的规模窗口（LevelWindow）

第 408/409 批给了「层只升」与「升层计数 ≤ `log*`」；Tarjan 记账的另一半是
**同层块的大小**：一条父链上相邻两点规模至少翻倍（`SizeInv.doub`），而第 `ℓ` 层的
点都落在窗口 `[tpow ℓ, tpow (ℓ+1))` 里——翻倍只能发生不到 `tpow ℓ` 次。
本批机检：

* **`two_pow_mul_le_of_double`**：逐步翻倍 ⟹ `a · 2^N ≤ f N`（从 `a ≤ f 0` 起算）；
* **`window_lt_of_double`**：再加 `f N < B` 得 `a · 2^N < B`；
* **`orbit_double_step`**：`k < dep` 时轨道相邻点规模翻倍（`dep_min` 排除不动点）；
* **`orbit_window_growth`**：`N ≤ dep` ⟹ `a · 2^N ≤ sz (orbit N)`（从 `a ≤ sz x` 起）；
* **`orbit_same_window_lt`**：起点 `≥ tpow ℓ`、终点 `< tpow (ℓ+1)` ⟹ **`N < tpow ℓ`**
  （同层窗口里走不到 `tpow ℓ` 步）；
* **`lev_run_lt_tpow`**：起点与终点**层相同**（`lev = ℓ`）⟹ **`N < tpow ℓ`**——
  「一次查找中，只要首尾层不变，步数就不到 `tpow ℓ`」（Tarjan 块大小界的会话形式）。

实例：`flat_window`（平坦态 `0 < tpow 0`）、`steep_growth`（陡态真实翻倍 `2 ≤ sz 1`）、
`steep_run`（陡态窗口 `1 < tpow 1`）。

**边界（诚实）**：本批是**块大小**这一记账输入，「层块沿整条链的总账」与
`idx`/索引的跨查找充电（`O(m α)`，Tarjan 递推本体）仍未写；第 400 批已机检排除
两条自然猜想；无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 逐步翻倍 ⟹ `a · 2^N ≤ f N`。 -/
theorem two_pow_mul_le_of_double {f : ℕ → ℕ} {a : ℕ} :
    ∀ {N : ℕ}, (∀ k < N, 2 * f k ≤ f (k + 1)) → a ≤ f 0 → a * 2 ^ N ≤ f N
  | 0, _, h0 => by simpa using h0
  | N + 1, hd, h0 => by
    have ih : a * 2 ^ N ≤ f N :=
      two_pow_mul_le_of_double (fun k hk => hd k (Nat.lt_succ_of_lt hk)) h0
    have hstep : 2 * f N ≤ f (N + 1) := hd N (Nat.lt_succ_self N)
    have hpow : a * 2 ^ (N + 1) = 2 * (a * 2 ^ N) := by ring
    omega

/-- 翻倍序列的上窗界。 -/
theorem window_lt_of_double {f : ℕ → ℕ} {a B N : ℕ}
    (hd : ∀ k < N, 2 * f k ≤ f (k + 1)) (h0 : a ≤ f 0) (hB : f N < B) :
    a * 2 ^ N < B :=
  lt_of_le_of_lt (two_pow_mul_le_of_double hd h0) hB

/-- `dep` 之前轨道相邻点规模翻倍。 -/
theorem orbit_double_step (S : PSS V) (x : V) {k : ℕ} (hk : k < dep S.p S.ac x) :
    2 * S.sz (orbit S.p k x) ≤ S.sz (orbit S.p (k + 1) x) := by
  have h := S.inv.doub (orbit S.p k x) (dep_min S.ac x hk)
  rwa [orbit_succ]

/-- 轨道上的规模增长：`a · 2^N ≤ sz (orbit N)`。 -/
theorem orbit_window_growth (S : PSS V) (x : V) {N : ℕ} (hN : N ≤ dep S.p S.ac x)
    {a : ℕ} (h0 : a ≤ S.sz x) :
    a * 2 ^ N ≤ S.sz (orbit S.p N x) := by
  have hd : ∀ k < N, 2 * S.sz (orbit S.p k x) ≤ S.sz (orbit S.p (k + 1) x) :=
    fun k hk => orbit_double_step S x (Nat.lt_of_lt_of_le hk hN)
  have h0' : a ≤ S.sz (orbit S.p 0 x) := h0
  exact two_pow_mul_le_of_double (f := fun i => S.sz (orbit S.p i x)) hd h0'

/-- **同层窗口**：起点 `≥ tpow ℓ`、终点 `< tpow (ℓ+1)` ⟹ 走不到 `tpow ℓ` 步。 -/
theorem orbit_same_window_lt (S : PSS V) (x : V) {N ℓ : ℕ}
    (hN : N ≤ dep S.p S.ac x)
    (hlo : tpow ℓ ≤ S.sz x)
    (hhi : S.sz (orbit S.p N x) < tpow (ℓ + 1)) :
    N < tpow ℓ := by
  have h1 : tpow ℓ * 2 ^ N ≤ S.sz (orbit S.p N x) := orbit_window_growth S x hN hlo
  have h3 : tpow ℓ * 2 ^ N < 2 ^ tpow ℓ := lt_of_le_of_lt h1 hhi
  by_contra hge
  push Not at hge
  have hmono : 2 ^ tpow ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hge
  have hmul : 2 ^ N ≤ tpow ℓ * 2 ^ N := by
    have := Nat.mul_le_mul_right (2 ^ N) (tpow_pos ℓ)
    simpa using this
  omega

/-- **同层块界**：首尾层相同 ⟹ 步数 `< tpow ℓ`。 -/
theorem lev_run_lt_tpow (S : PSS V) (x : V) {N ℓ : ℕ}
    (hN : N ≤ dep S.p S.ac x)
    (hlo : lev S.sz x = ℓ) (hhi : lev S.sz (orbit S.p N x) = ℓ)
    (h1x : 1 ≤ S.sz x) (h1N : 1 ≤ S.sz (orbit S.p N x)) :
    N < tpow ℓ :=
  orbit_same_window_lt S x hN
    (hlo ▸ lev_spec h1x)
    (hhi ▸ lev_lt h1N)

end Session

/-! ## 非空实例 -/

namespace LevelWindowDemo

open Session

/-- 平坦态：`dep = 0`。 -/
theorem flat_dep : dep SizeLevDemo.flatP SizeLevDemo.flatAcyclic (0 : Fin 2) = 0 :=
  dep_eq_zero_of_fix SizeLevDemo.flatAcyclic (by rfl)

/-- 平坦态的同层窗口实例：`0 < tpow 0`。 -/
theorem flat_window : (0 : ℕ) < tpow 0 :=
  orbit_same_window_lt SizeLevDemo.flatPSS (0 : Fin 2) (N := 0) (ℓ := 0)
    (Nat.zero_le _)
    (by decide) (by decide)

/-- 陡态一次真实翻倍：`2 ≤ sz 1`。 -/
theorem steep_growth :
    2 ≤ LevelCountDemo.steepS (orbit LevelCountDemo.steepP 1 (0 : Fin 2)) :=
  orbit_window_growth LevelCountDemo.steepPSS (0 : Fin 2) (N := 1) (a := 1)
    (Nat.one_le_iff_ne_zero.mpr
      (dep_ne_zero_of_nonfix LevelCountDemo.steepAcyclic
        (by decide : LevelCountDemo.steepP (0 : Fin 2) ≠ 0)))
    (by decide)

/-- 平坦态的块界实例（层 0 的同层链）：`0 < tpow 0`。 -/
theorem flat_run : (0 : ℕ) < tpow 0 :=
  lev_run_lt_tpow SizeLevDemo.flatPSS (0 : Fin 2) (N := 0) (ℓ := 0)
    (Nat.zero_le _)
    (LevelCountDemo.flat_lev_zero 0)
    (LevelCountDemo.flat_lev_zero (orbit SizeLevDemo.flatP 0 0))
    (by decide) (by decide)

/-- 同层两点的真实例：全体指向 `3`。 -/
def winP : Fin 8 → Fin 8 := fun _ => 3

/-- 规模：`sz 0 = 4`、`sz 3 = 8`，其余 1。 -/
def winS : Fin 8 → ℕ := fun x => if x = 0 then 4 else if x = 3 then 8 else 1

theorem winAcyclic : OrbitAcyclic winP := by
  intro x k hk heq
  rcases k with _ | k
  · omega
  · have h : orbit winP (k + 1) x = 3 := by simp [orbit_succ, winP]
    rw [h] at heq
    exact heq

theorem winInv : SizeInv winP winS := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> decide
  · intro v _
    fin_cases v <;> decide
  · intro v hv
    fin_cases v
    · decide
    · decide
    · decide
    · exact absurd rfl hv
    · decide
    · decide
    · decide
    · decide

/-- 同层窗口态。 -/
def winPSS : PSS (Fin 8) := ⟨winP, winAcyclic, winS, winInv⟩

/-- `dep 0 = 1` 的下界（`winP 0 ≠ 0`）。 -/
theorem win_dep_ne : dep winP winAcyclic (0 : Fin 8) ≠ 0 :=
  dep_ne_zero_of_nonfix winAcyclic (by decide)

theorem win_lev0 : lev winS (0 : Fin 8) = 2 :=
  lev_eq_of (v := (0 : Fin 8)) (k := 2) (by decide) (by decide)

theorem win_lev3 : lev winS (3 : Fin 8) = 2 :=
  lev_eq_of (v := (3 : Fin 8)) (k := 2) (by decide) (by decide)

/-- **同层块界的真实例**：层 2 的同层两点链，`1 < tpow 2 = 4`。 -/
theorem win_run : (1 : ℕ) < tpow 2 :=
  lev_run_lt_tpow winPSS (0 : Fin 8) (N := 1) (ℓ := 2)
    (Nat.one_le_iff_ne_zero.mpr win_dep_ne)
    win_lev0
    (by rw [orbit_one]; exact win_lev3)
    (by decide) (by decide)

end LevelWindowDemo

end DLMST
