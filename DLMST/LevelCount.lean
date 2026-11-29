import DLMST.LevelPath

/-!
# 第四百零九批：一次查找的严格升层次数（LevelCount）

第 408 批给了「层沿轨道只升不降」，本批把它**变成计数**——Tarjan 充电里
「一次查找最多 `log*` 次升层」的对应物：

* **`riseCount`**：前 `N` 步中 `f k < f (k+1)` 的次数（可计算）；
* **`riseCount_const`**：常数列计数为 0；
* **`riseCount_mono`**：`N ≤ M ⟹ riseCount N ≤ riseCount M`（前缀单调）；
* **`riseCount_le`**：**记账核心**——若每一步 `f k ≤ f (k+1)`，则
  `f 0 + riseCount f N ≤ f N`（每次严格升至少花 1 个规模单位，归纳 + `omega`）；
* **`lev_riseCount_le`**：**一次查找的严格升层 ≤ `log* |V|`**
  （`dep` 步轨道上，层单调 + 层顶 ≤ `log*`）；
* **`lev_riseCount_le_of_le`**：任意前缀同样 ≤ `log* |V|`（`riseCount_mono`）。

实例：平坦态（全层 0）计数为 0；**陡态**（`0 ↦ 1`、`sz 0 = 1`、`sz 1 = 2`）上
一次真升层，计数恰为 1（非空洞）。

**边界（诚实）**：本批是**充电骨架的计数半边**（升层次数），不是 `T(m,r)` 递推本体。
Tarjan 的索引充电（把未升层的步摊到 `idx`/层上，得 `O(m α)`）仍未写；第 400 批
已机检排除两条自然猜想；无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 前 `N` 步中严格上升（`f k < f (k+1)`）的次数。 -/
def riseCount (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => riseCount f k + (if f k < f (k + 1) then 1 else 0)

/-- 常数列的计数为 0。 -/
theorem riseCount_const (c N : ℕ) : riseCount (fun _ => c) N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [riseCount, ih]

/-- 计数对前缀单调。 -/
theorem riseCount_mono (f : ℕ → ℕ) {N M : ℕ} (h : N ≤ M) :
    riseCount f N ≤ riseCount f M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [riseCount]
    omega

/-- **记账核心**：逐步不降 ⟹ `f 0` 加严格上升次数不超过 `f N`。 -/
theorem riseCount_le {f : ℕ → ℕ} :
    ∀ {N : ℕ}, (∀ k < N, f k ≤ f (k + 1)) → f 0 + riseCount f N ≤ f N
  | 0, _ => by simp [riseCount]
  | N + 1, hmono => by
    have hrec : f 0 + riseCount f N ≤ f N :=
      riseCount_le (fun k hk => hmono k (Nat.lt_succ_of_lt hk))
    have hstep : f N ≤ f (N + 1) := hmono N (Nat.lt_succ_self N)
    have hnil : riseCount f (N + 1)
        = riseCount f N + (if f N < f (N + 1) then 1 else 0) := rfl
    rw [hnil]
    split_ifs with hlt <;> omega

/-- **一次查找的严格升层 ≤ `log* |V|`**。 -/
theorem lev_riseCount_le (S : PSS V) (x : V) :
    riseCount (fun i => lev S.sz (orbit S.p i x)) (dep S.p S.ac x)
      ≤ lgStar (Fintype.card V) := by
  have hmono : ∀ k < dep S.p S.ac x,
      lev S.sz (orbit S.p k x) ≤ lev S.sz (orbit S.p (k + 1) x) :=
    fun k _ => lev_orbit_mono S x (Nat.le_succ k)
  have hrec := riseCount_le hmono
  have htop : lev S.sz (orbit S.p (dep S.p S.ac x) x) ≤ lgStar (Fintype.card V) :=
    lev_chain_le_lgStar S x (le_refl _)
  omega

/-- 任意前缀的严格升层同样 ≤ `log* |V|`。 -/
theorem lev_riseCount_le_of_le (S : PSS V) (x : V) {N : ℕ} (hN : N ≤ dep S.p S.ac x) :
    riseCount (fun i => lev S.sz (orbit S.p i x)) N ≤ lgStar (Fintype.card V) :=
  le_trans (riseCount_mono _ hN) (lev_riseCount_le S x)

end Session

/-! ## 非空实例：平坦态与陡态 -/

namespace LevelCountDemo

open Session

/-- 平坦态任何点层为 0。 -/
theorem flat_lev_zero (v : Fin 2) : lev SizeLevDemo.flatS v = 0 := by
  fin_cases v
  · exact lev_eq_of (v := (0 : Fin 2)) (k := 0) (by decide) (by decide)
  · exact lev_eq_of (v := (1 : Fin 2)) (k := 0) (by decide) (by decide)

/-- 平坦态计数为 0。 -/
theorem flat_riseCount :
    riseCount (fun i => lev SizeLevDemo.flatS (orbit SizeLevDemo.flatP i 0)) 3 = 0 := by
  simp [riseCount, flat_lev_zero]

/-- 平坦态的升层账（`dep ≤ 3` 无所谓，账本总成立）。 -/
theorem flat_rise_ledger :
    riseCount (fun i => lev SizeLevDemo.flatS (orbit SizeLevDemo.flatP i 0))
        (dep SizeLevDemo.flatP SizeLevDemo.flatAcyclic 0)
      ≤ lgStar (Fintype.card (Fin 2)) :=
  lev_riseCount_le SizeLevDemo.flatPSS 0

/-- 陡父函数：全部指向 `1`。 -/
def steepP : Fin 2 → Fin 2 := fun _ => 1

/-- 陡规模表：`sz 0 = 1`、`sz 1 = 2`。 -/
def steepS : Fin 2 → ℕ := fun x => if x = 0 then 1 else 2

theorem steepAcyclic : OrbitAcyclic steepP := by
  intro x k hk heq
  rcases k with _ | k
  · omega
  · have h : orbit steepP (k + 1) x = 1 := by simp [orbit_succ, steepP]
    rw [h] at heq
    exact heq

theorem steepInv : SizeInv steepP steepS := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> decide
  · intro v _
    fin_cases v <;> decide
  · intro v hv
    fin_cases v
    · decide
    · exact absurd rfl hv

/-- 陡态。 -/
def steepPSS : PSS (Fin 2) := ⟨steepP, steepAcyclic, steepS, steepInv⟩

theorem steep_lev0 : lev steepS 0 = 0 :=
  lev_eq_of (v := (0 : Fin 2)) (k := 0) (by decide) (by decide)

theorem steep_lev1 : lev steepS 1 = 1 :=
  lev_eq_of (v := (1 : Fin 2)) (k := 1) (by decide) (by decide)

/-- 陡态上真实发生一次严格升层。 -/
theorem steep_rise : riseCount (fun i => lev steepS (orbit steepP i 0)) 1 = 1 := by
  have h0 : lev steepS (orbit steepP 0 0) = 0 := by
    rw [orbit_zero]
    exact steep_lev0
  have h1 : lev steepS (orbit steepP 1 0) = 1 := by
    simpa [orbit_one, steepP] using steep_lev1
  simp [riseCount, h0, h1]

/-- 陡态的升层账：1 ≤ `log* 2`。 -/
theorem steep_ledger :
    riseCount (fun i => lev steepS (orbit steepP i 0)) (dep steepP steepAcyclic 0)
      ≤ lgStar (Fintype.card (Fin 2)) :=
  lev_riseCount_le steepPSS 0

end LevelCountDemo

end DLMST
