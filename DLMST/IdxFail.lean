import DLMST.TarjanIdx

/-!
# 第四百一十四批：两条「自然充电猜想」的机检反驳（IdxFail）

此前若干批文末提到「两条自然的 `idx` 充电猜想已被排除」——那是**分析性**结论。
本批把它落成**机检定理**（用户方针：以不成立命题为前提者一律废除，反面要有机检见证）：

* **猜想 1（压缩严格升索引）**：链上每个被压缩的非根点，`idx` 在压缩后**严格**变大。
  反例（`Fin 4`：`sz = 4,2,1,1`，`p: 0↦0, 1↦0, 2↦1, 3↦0`）：点 `2` 的父从 `1` 改到根 `0`，
  但其层为 `0`（`sz 2 = 1`），`idx ≤ lev = 0` 两边都为 `0`——`¬ (idx 2 < idx' 2)`；
* **猜想 2（压缩严格升父层）**：链上非根点 `y` 的旧父不是根时，压缩后父的**层**严格变大。
  反例（`Fin 8`：`sz = 8,4,2,1,…`，`p: 1↦0, 2↦1, 3↦2`）：压缩 `3` 时点 `2` 的父从 `1`
  改到根 `0`，但 `lev 4 = lev 8 = 2`（都在 `[tpow 2, tpow 3)` 窗口里）——`¬ (lev 1 < lev 0)`。

两条都真的不成立（这正是第 400 批改用 `log₂` 秩毕业账的原因——那条路已全程机检，
`run_cost_le ≤ 2m + |V|·log₂|V|`）。顺带给出真命题 **`idx_eq_zero_of_lev_zero`**
（层 0 的点索引必 0——小点永远「不欠账」）。

**边界（诚实）**：本批是**反驳**，不是 α 记账。Tarjan 真正的 `idx` 充电需要另一种索引
定义（按父层／按同层路径计），其「同层扫描 ⟹ 索引上升」内核与运行级 telescoping
（`O(m α)`）**仍未写**；无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **真命题**：层为 0（规模 1 的窗口）的点索引必为 0——小点从不「欠账」。 -/
theorem idx_eq_zero_of_lev_zero (sz : V → ℕ) {p : V → V} {v : V} (h : lev sz v = 0) :
    idx sz p v = 0 := by
  have := idx_le_lev sz p v
  rw [h] at this
  omega

end Session

/-! ## 反例 1：压缩不严格升索引 -/

namespace IdxFailDemo

open Session

/-- `Fin 4` 上的父指针：`0↦0, 1↦0, 2↦1, 3↦0`。 -/
def pA : Fin 4 → Fin 4 := fun z => if z = 1 then 0 else if z = 2 then 1 else 0

/-- 规模表：`0↦4, 1↦2, 2↦1, 3↦1`。 -/
def szA : Fin 4 → ℕ := fun z => if z = 0 then 4 else if z = 1 then 2 else 1

theorem pA_zero : pA 0 = 0 := by decide

/-- 规模不变量（机检）。 -/
theorem pAInv : SizeInv pA szA := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> decide
  · intro v hv
    fin_cases v
    · decide
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
  · intro v hv
    fin_cases v
    · exact absurd rfl hv
    · decide
    · decide
    · decide

/-- `k ≥ 3` 步后轨道到达 `0`。 -/
theorem auxA (x : Fin 4) (j : ℕ) : orbit pA (j + 3) x = 0 := by
  have h3 : ∀ y : Fin 4, orbit pA 3 y = 0 := by
    intro y
    show pA (pA (pA y)) = 0
    fin_cases y <;> decide
  calc orbit pA (j + 3) x = orbit pA 3 (orbit pA j x) := orbit_add pA j 3 x
    _ = 0 := h3 _

/-- `pA` 无环（`2 → 1 → 0`，其余直达 `0`）。 -/
theorem pAAcyclic : OrbitAcyclic pA := by
  intro x k hk heq
  cases k with
  | zero => omega
  | succ k1 =>
    cases k1 with
    | zero => rw [orbit_one] at heq; exact heq
    | succ k2 =>
      cases k2 with
      | zero =>
        fin_cases x
        · decide
        · exact absurd heq (by decide)
        · exact absurd heq (by decide)
        · exact absurd heq (by decide)
      | succ j =>
        have h3 := auxA x j
        have heq' : orbit pA (j + 3) x = x := heq
        rw [h3] at heq'
        subst heq'
        decide

/-- 反例状态。 -/
def S4 : PSS (Fin 4) := ⟨pA, pAAcyclic, szA, pAInv⟩

/-- 点 `2` 的规模是 `1`，层为 `0`。 -/
theorem levA_two : lev szA (2 : Fin 4) = 0 :=
  lev_eq_of (sz := szA) (v := 2) (k := 0) (by decide) (by decide)

/-- 点 `2` 的索引为 `0`。 -/
theorem idxA_two : S4.idx 2 = 0 := by
  have h := S4.idx_le_lev 2
  rw [show S4.sz = szA from rfl, levA_two] at h
  omega

/-- 压缩 `2` 之后索引仍为 `0`。 -/
theorem findA_idx_two : (S4.find 2).idx 2 = 0 := by
  have h := (S4.find 2).idx_le_lev 2
  rw [show (S4.find 2).sz = szA from rfl, levA_two] at h
  omega

/-- **猜想 1 的反驳**：压缩并不严格升索引（点 `2` 的父从 `1` 改到根，索引仍 `0`）。 -/
theorem idx_strict_fails : ¬ (S4.idx 2 < (S4.find 2).idx 2) := by
  rw [idxA_two, findA_idx_two]
  omega

/-! ## 反例 2：压缩不严格升父层 -/

/-- `Fin 8` 上的父指针：`0↦0, 1↦0, 2↦1, 3↦2`，其余直达 `0`。 -/
def pB : Fin 8 → Fin 8 :=
  fun z => if z = 1 then 0 else if z = 2 then 1 else if z = 3 then 2 else 0

/-- 规模表：`0↦8, 1↦4, 2↦2, 3↦1`，其余 `1`。 -/
def szB : Fin 8 → ℕ :=
  fun z => if z = 0 then 8 else if z = 1 then 4 else if z = 2 then 2 else 1

theorem pB_zero : pB 0 = 0 := by decide

/-- 规模不变量（机检）。 -/
theorem pBInv : SizeInv pB szB := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> decide
  · intro v hv
    fin_cases v
    · decide
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
  · intro v hv
    fin_cases v
    · exact absurd rfl hv
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

/-- `k ≥ 3` 步后轨道到达 `0`。 -/
theorem auxB (x : Fin 8) (j : ℕ) : orbit pB (j + 3) x = 0 := by
  have h3 : ∀ y : Fin 8, orbit pB 3 y = 0 := by
    intro y
    show pB (pB (pB y)) = 0
    fin_cases y <;> decide
  calc orbit pB (j + 3) x = orbit pB 3 (orbit pB j x) := orbit_add pB j 3 x
    _ = 0 := h3 _

/-- `pB` 无环（`3 → 2 → 1 → 0`）。 -/
theorem pBAcyclic : OrbitAcyclic pB := by
  intro x k hk heq
  cases k with
  | zero => omega
  | succ k1 =>
    cases k1 with
    | zero => rw [orbit_one] at heq; exact heq
    | succ k2 =>
      cases k2 with
      | zero =>
        fin_cases x
        · decide
        · exact absurd heq (by decide)
        · exact absurd heq (by decide)
        · exact absurd heq (by decide)
        · exact absurd heq (by decide)
        · exact absurd heq (by decide)
        · exact absurd heq (by decide)
        · exact absurd heq (by decide)
      | succ k3 =>
        cases k3 with
        | zero =>
          have h3 : orbit pB (0 + 3) x = 0 := auxB x 0
          have heq' : orbit pB (0 + 3) x = x := heq
          rw [h3] at heq'
          subst heq'
          decide
        | succ j =>
          have h3 := auxB x (j + 1)
          have heq' : orbit pB ((j + 1) + 3) x = x := heq
          rw [h3] at heq'
          subst heq'
          decide

/-- 点 `1` 的规模是 `4`，层为 `2`。 -/
theorem levB_one : lev szB (1 : Fin 8) = 2 :=
  lev_eq_of (sz := szB) (v := 1) (k := 2) (by decide) (by decide)

/-- 点 `0` 的规模是 `8`，层也是 `2`。 -/
theorem levB_zero : lev szB (0 : Fin 8) = 2 :=
  lev_eq_of (sz := szB) (v := 0) (k := 2) (by decide) (by decide)

/-- 点 `2` 的根是 `0`。 -/
theorem rootB_two : rootO pB pBAcyclic (2 : Fin 8) = 0 := by
  have h := fix_unique_orbit (p := pB) (y := (2 : Fin 8))
    (k := 2) (j := dep pB pBAcyclic (2 : Fin 8))
    (by show pB (pB (2 : Fin 8)) = 0; decide) (by decide) rfl
    (rootO_fix pBAcyclic (2 : Fin 8))
  exact h.symm

/-- **猜想 2 的反驳**：压缩不严格升父层（点 `2` 的父从 `1` 改到根 `0`，两层都是 `2`）。 -/
theorem lev_parent_not_strict :
    ¬ (lev szB (1 : Fin 8) < lev szB (rootO pB pBAcyclic (2 : Fin 8))) := by
  rw [rootB_two, levB_one, levB_zero]
  omega

end IdxFailDemo

end DLMST
