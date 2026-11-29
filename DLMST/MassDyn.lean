import DLMST.MassRoots

/-!
# 第三百九十八批：`MassInv` 在并下的保持与在压缩下的反例（MassDyn）

`linkP p a b`（`b ↦ a`）下 `desc` 的动力学：

* `desc_linkP_of_ne`：`z ≠ a` 时 `desc (linkP p a b) z = desc p z`——`b` 的后代集注入
  结构完全不变（`b` 的子树的**到达者**照旧；新轨道过了 `b` 才落到 `a`）；
* `desc_linkP_a`：`desc (linkP p a b) a = desc p a ∪ desc p b`——新根吸收旧根 `b`
  的整棵子树；
* **`MassInv_linkP`**：并下 `MassInv` 保持（`sz` 同步 `sizeLink`）；
* **`mass_compress_fails`**：`compressChain` **破坏** `MassInv` 的机检反例——
  链 `0→1→2→2`（`Fin 3`）上 `sz := |desc|`，压缩 `0` 后
  `desc 1` 从 `{0,1}` 缩为 `{1}`，`sz 1 = 2 ≠ 1`。

**边界（诚实）**：`MassInv` 仍是显式语义假设。本批说明：秩计数（第 396/397 批）只
能在**冻结的合并森林**（并操作、无压缩）上用；压缩后的快捷指针另需一层。双层模型
`Shortcut f p`（`p v` 是 `f v` 的 `f`-祖先）及其 `idx/lev` 传输未写；`T(m,r)` 记账
实例化未写；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `b` 是根时，并（`b ↦ a`）不改变 `a` 以外各点的后代集。 -/
theorem desc_linkP_of_ne {p : V → V} {a b : V}
    (ha : p a = a) (hb : p b = b) (hab : a ≠ b) {z : V} (hza : z ≠ a) :
    desc (linkP p a b) z = desc p z := by
  apply Finset.ext
  intro w
  simp only [mem_desc]
  constructor
  · -- 新轨道到达 `z` ⟹ 旧轨道到达 `z`
    rintro ⟨k, hk⟩
    by_cases hbhit : ∃ i, i ≤ k ∧ orbit p i w = b
    · -- 首个 `b`-命中
      have hjle : Nat.find hbhit ≤ k := (Nat.find_spec hbhit).1
      have hj : orbit p (Nat.find hbhit) w = b := (Nat.find_spec hbhit).2
      have hjmin : ∀ i, i < Nat.find hbhit → orbit p i w ≠ b := by
        intro i hi hPi
        exact Nat.find_min hbhit hi ⟨by omega, hPi⟩
      have hnewj : orbit (linkP p a b) (Nat.find hbhit) w = b := by
        rw [orbit_link_shadow w (Nat.find hbhit) hjmin, hj]
      rcases Nat.lt_or_ge (Nat.find hbhit) k with hjk | hkj
      · -- 命中严格在 `k` 之前：新轨道在 `k` 处已停在 `a`
        have hpost : orbit (linkP p a b) k w = a := by
          obtain ⟨t, hkt⟩ : ∃ t, k = Nat.find hbhit + 1 + t :=
            ⟨k - (Nat.find hbhit + 1), by omega⟩
          rw [hkt] at hk ⊢
          rw [orbit_add (linkP p a b) (Nat.find hbhit + 1) t w]
          have h1 : orbit (linkP p a b) (Nat.find hbhit + 1) w = a := by
            rw [orbit_succ, hnewj, linkP_b]
          rw [h1]
          exact orbit_link_a ha hab t
        exact absurd (hk.symm.trans hpost) hza
      · -- 命中恰在 `k`：`z = b`，旧轨道在 `k` 处到达 `z`
        have hjk : Nat.find hbhit = k := by omega
        have hkn : orbit (linkP p a b) k w = b := by
          rw [← hjk]
          exact hnewj
        have hkold : orbit p k w = b := by
          rw [← hjk]
          exact hj
        have hzb : z = b := hk.symm.trans hkn
        exact ⟨k, hkold.trans hzb.symm⟩
    · -- 全程不碰 `b`：影子
      have hno : ∀ i, i < k → orbit p i w ≠ b := by
        intro i hi hPi
        exact hbhit ⟨i, le_of_lt hi, hPi⟩
      exact ⟨k, (orbit_link_shadow w k hno).symm.trans hk⟩
  · -- 旧轨道到达 `z` ⟹ 新轨道到达 `z`
    rintro ⟨k, hk⟩
    by_cases hbhit : ∃ i, i ≤ k ∧ orbit p i w = b
    · have hjle : Nat.find hbhit ≤ k := (Nat.find_spec hbhit).1
      have hj : orbit p (Nat.find hbhit) w = b := (Nat.find_spec hbhit).2
      have hjmin : ∀ i, i < Nat.find hbhit → orbit p i w ≠ b := by
        intro i hi hPi
        exact Nat.find_min hbhit hi ⟨by omega, hPi⟩
      have hnewj : orbit (linkP p a b) (Nat.find hbhit) w = b := by
        rw [orbit_link_shadow w (Nat.find hbhit) hjmin, hj]
      -- 旧轨道命中了 `b`：此后旧轨道停在 `b`，故 `z = b`
      have hzb : z = b := by
        have hpost : orbit p k w = b := by
          obtain ⟨t, hkt⟩ : ∃ t, k = Nat.find hbhit + t :=
            ⟨k - Nat.find hbhit, by omega⟩
          rw [hkt]
          rw [orbit_add p (Nat.find hbhit) t w, hj]
          exact orbit_of_fix p hb t
        exact hk.symm.trans hpost
      exact ⟨Nat.find hbhit, hnewj.trans hzb.symm⟩
    · have hno : ∀ i, i < k → orbit p i w ≠ b := by
        intro i hi hPi
        exact hbhit ⟨i, le_of_lt hi, hPi⟩
      exact ⟨k, (orbit_link_shadow w k hno).trans hk⟩

/-- 新根 `a` 的后代集 = 两棵旧子树之并。 -/
theorem desc_linkP_a {p : V → V} {a b : V} (ha : p a = a) (hab : a ≠ b) :
    desc (linkP p a b) a = desc p a ∪ desc p b := by
  apply Finset.ext
  intro w
  simp only [mem_desc, Finset.mem_union]
  constructor
  · -- 新轨道到达 `a`
    rintro ⟨k, hk⟩
    by_cases hbhit : ∃ i, i ≤ k ∧ orbit p i w = b
    · have hj : orbit p (Nat.find hbhit) w = b := (Nat.find_spec hbhit).2
      exact Or.inr ⟨Nat.find hbhit, hj⟩
    · have hno : ∀ i, i < k → orbit p i w ≠ b := by
        intro i hi hPi
        exact hbhit ⟨i, le_of_lt hi, hPi⟩
      exact Or.inl ⟨k, (orbit_link_shadow w k hno).symm.trans hk⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · -- 旧轨道到达 `a`
      by_cases hbhit : ∃ i, i ≤ k ∧ orbit p i w = b
      · have hjle : Nat.find hbhit ≤ k := (Nat.find_spec hbhit).1
        have hj : orbit p (Nat.find hbhit) w = b := (Nat.find_spec hbhit).2
        have hjmin : ∀ i, i < Nat.find hbhit → orbit p i w ≠ b := by
          intro i hi hPi
          exact Nat.find_min hbhit hi ⟨by omega, hPi⟩
        have hnewj : orbit (linkP p a b) (Nat.find hbhit) w = b := by
          rw [orbit_link_shadow w (Nat.find hbhit) hjmin, hj]
        have hjk : Nat.find hbhit < k := by
          rcases Nat.lt_or_ge (Nat.find hbhit) k with h | h
          · exact h
          · exfalso
            have hkj : Nat.find hbhit = k := by omega
            exact hab (by rw [← hk, ← hkj]; exact hj)
        have hpost : orbit (linkP p a b) k w = a := by
          obtain ⟨t, hkt⟩ : ∃ t, k = Nat.find hbhit + 1 + t :=
            ⟨k - (Nat.find hbhit + 1), by omega⟩
          rw [hkt] at hk ⊢
          rw [orbit_add (linkP p a b) (Nat.find hbhit + 1) t w]
          have h1 : orbit (linkP p a b) (Nat.find hbhit + 1) w = a := by
            rw [orbit_succ, hnewj, linkP_b]
          rw [h1]
          exact orbit_link_a ha hab t
        exact ⟨k, hpost⟩
      · have hno : ∀ i, i < k → orbit p i w ≠ b := by
          intro i hi hPi
          exact hbhit ⟨i, le_of_lt hi, hPi⟩
        exact ⟨k, (orbit_link_shadow w k hno).trans hk⟩
    · -- 旧轨道到达 `b`：首个命中后一步即为 `a`
      have hbhit : ∃ i, i ≤ k ∧ orbit p i w = b := ⟨k, le_rfl, hk⟩
      have hjle : Nat.find hbhit ≤ k := (Nat.find_spec hbhit).1
      have hj : orbit p (Nat.find hbhit) w = b := (Nat.find_spec hbhit).2
      have hjmin : ∀ i, i < Nat.find hbhit → orbit p i w ≠ b := by
        intro i hi hPi
        exact Nat.find_min hbhit hi ⟨by omega, hPi⟩
      have hnewj : orbit (linkP p a b) (Nat.find hbhit) w = b := by
        rw [orbit_link_shadow w (Nat.find hbhit) hjmin, hj]
      exact ⟨Nat.find hbhit + 1, by rw [orbit_succ, hnewj, linkP_b]⟩

/-- **并下 `MassInv` 保持**。 -/
theorem MassInv_linkP {p : V → V} {sz : V → ℕ} (hmass : MassInv p sz)
    {a b : V} (ha : p a = a) (hb : p b = b) (hab : a ≠ b) :
    MassInv (linkP p a b) (sizeLink sz a b) := by
  intro z
  by_cases hza : z = a
  · rw [hza]
    rw [sizeLink_a, desc_linkP_a ha hab,
      Finset.card_union_of_disjoint (desc_disjoint_roots ha hb hab),
      hmass a, hmass b]
  · rw [sizeLink_of_ne (a := a) hza, desc_linkP_of_ne ha hb hab hza]
    exact hmass z

/-! ## 压缩破坏 `MassInv` 的机检反例：链 `0 → 1 → 2 → 2` -/

/-- 链 `0 → 1 → 2 → 2`（`Fin 3`）。 -/
def chainP : Fin 3 → Fin 3 := fun v => if v = 0 then 1 else if v = 1 then 2 else 2

theorem chainP_zero : chainP 0 = 1 := by simp [chainP]

theorem chainP_one : chainP 1 = 2 := by simp [chainP]

theorem chainP_two : chainP 2 = 2 := by simp [chainP]

/-- `0` 出发的轨道：`0, 1, 2, 2, …`。 -/
theorem chain_orbit0 (k : ℕ) :
    orbit chainP k 0 = if k = 0 then 0 else if k = 1 then 1 else 2 := by
  induction k with
  | zero => rw [orbit_zero]; simp
  | succ k ih =>
    rw [orbit_succ, ih]
    by_cases h0 : k = 0
    · subst h0
      simp [chainP]
    · rw [if_neg h0]
      by_cases h1 : k = 1
      · subst h1
        simp [chainP]
      · rw [if_neg h1]
        rw [if_neg (by omega : ¬ (k + 1 = 0)), if_neg (by omega : ¬ (k + 1 = 1))]
        simp [chainP]

/-- `1` 出发的轨道：`1, 2, 2, …`。 -/
theorem chain_orbit1 (k : ℕ) :
    orbit chainP k 1 = if k = 0 then 1 else 2 := by
  induction k with
  | zero => rw [orbit_zero]; simp
  | succ k ih =>
    rw [orbit_succ, ih]
    by_cases h0 : k = 0
    · subst h0
      simp [chainP]
    · rw [if_neg h0]
      rw [if_neg (by omega : ¬ (k + 1 = 0))]
      simp [chainP]

/-- `2` 出发的轨道不动。 -/
theorem chain_orbit2 (k : ℕ) : orbit chainP k 2 = 2 :=
  orbit_of_fix chainP chainP_two k

/-- 链函数满足轨道无环性。 -/
theorem fin3_three (y : Fin 3) (h0 : y ≠ 0) (h1 : y ≠ 1) : y = 2 :=
  (by decide : ∀ y : Fin 3, y ≠ 0 → y ≠ 1 → y = 2) y h0 h1

theorem chain_acyclic : OrbitAcyclic chainP := by
  intro x k hk hcyc
  by_cases hx0 : x = 0
  · subst hx0
    rw [chain_orbit0 k] at hcyc
    by_cases h0 : k = 0
    · omega
    · rw [if_neg h0] at hcyc
      by_cases h1 : k = 1
      · rw [if_pos h1] at hcyc
        exact absurd hcyc (by decide)
      · rw [if_neg h1] at hcyc
        exact absurd hcyc (by decide)
  · by_cases hx1 : x = 1
    · subst hx1
      rw [chain_orbit1 k] at hcyc
      by_cases h0 : k = 0
      · omega
      · rw [if_neg h0] at hcyc
        exact absurd hcyc (by decide)
    · have hx2 : x = 2 := fin3_three x hx0 hx1
      subst hx2
      rw [chain_orbit2 k] at hcyc
      exact chainP_two

theorem chain_orbit_one_zero : orbit chainP 1 0 = 1 := by
  rw [chain_orbit0]
  simp

theorem chain_orbit_two_zero : orbit chainP 2 0 = 2 := by
  rw [chain_orbit0]
  simp

/-- `0` 的首个不动点在 `2`。 -/
theorem chain_roots : roots chainP = ({2} : Finset (Fin 3)) := by
  apply Finset.ext
  intro v
  rw [roots, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hv⟩
    by_cases h0 : v = 0
    · rw [h0, chainP_zero] at hv
      exact absurd hv (by decide)
    · by_cases h1 : v = 1
      · rw [h1, chainP_one] at hv
        exact absurd hv (by decide)
      · exact fin3_three v h0 h1
  · rintro rfl
    exact ⟨Finset.mem_univ _, chainP_two⟩

theorem chain_rootO : rootO chainP chain_acyclic 0 = 2 := by
  have h := rootO_mem_roots chain_acyclic (0 : Fin 3)
  rwa [chain_roots, Finset.mem_singleton] at h

/-- `0` 的首次不动点不早于 `2`（`0`, `1` 都不是不动点）。 -/
theorem chain_dep_ge_two : 2 ≤ dep chainP chain_acyclic 0 := by
  by_contra h
  have hd : dep chainP chain_acyclic 0 = 0 ∨ dep chainP chain_acyclic 0 = 1 := by omega
  have hfix' := dep_fix chain_acyclic (0 : Fin 3)
  rcases hd with h0 | h1
  · rw [h0, orbit_zero, chainP_zero] at hfix'
    exact absurd hfix' (by decide)
  · rw [h1, chain_orbit_one_zero, chainP_one] at hfix'
    exact absurd hfix' (by decide)

theorem chain_mem0 : (0 : Fin 3) ∈ chainSet chainP chain_acyclic 0 :=
  (self_mem_chainSet_iff chain_acyclic 0).mpr (by rw [chainP_zero]; decide)

theorem chain_mem1 : (1 : Fin 3) ∈ chainSet chainP chain_acyclic 0 :=
  (mem_chainSet chain_acyclic 0 1).mpr
    ⟨1, by have := chain_dep_ge_two; omega, chain_orbit_one_zero⟩

/-- 压缩 `0` 后的函数：全体映到 `2`。 -/
theorem chain_compress : compressChain chainP chain_acyclic 0 = fun _ => (2 : Fin 3) := by
  funext z
  by_cases hz0 : z = 0
  · subst hz0
    rw [compressChain_of_mem chain_acyclic 0 chain_mem0]
    exact chain_rootO
  · by_cases hz1 : z = 1
    · subst hz1
      rw [compressChain_of_mem chain_acyclic 0 chain_mem1]
      exact chain_rootO
    · have hz2 : z = 2 := fin3_three z hz0 hz1
      subst hz2
      rw [compressChain_of_not_mem chain_acyclic 0 (by
        intro hmem
        rw [← chain_rootO] at hmem
        exact rootO_not_mem_chainSet chain_acyclic 0 hmem)]
      exact chainP_two

/-- 旧 `desc 1 = {0, 1}`。 -/
theorem desc_one : desc chainP 1 = ({0, 1} : Finset (Fin 3)) := by
  apply Finset.ext
  intro w
  simp only [mem_desc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    · by_cases hw1 : w = 1
      · exact Or.inr hw1
      · exfalso
        have hw2 : w = 2 := fin3_three w hw0 hw1
        rw [hw2, chain_orbit2 k] at hk
        exact absurd hk (by decide)
  · rintro (rfl | rfl)
    · exact ⟨1, chain_orbit_one_zero⟩
    · exact ⟨0, orbit_zero chainP 1⟩

/-- 子树语义下的规模函数（`MassInv` 按定义成立）。 -/
noncomputable def chainSz : Fin 3 → ℕ := fun v => (desc chainP v).card

theorem chain_mass : MassInv chainP chainSz := fun _ => rfl

/-- 压缩后新 `desc 1 = {1}`：`0` 再也不经过 `1`。 -/
theorem desc_new_one :
    desc (compressChain chainP chain_acyclic 0) 1 = ({1} : Finset (Fin 3)) := by
  rw [chain_compress]
  apply Finset.ext
  intro w
  simp only [mem_desc, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk⟩
    rw [orbit_const] at hk
    by_cases h0 : k = 0
    · rw [if_pos h0] at hk
      exact hk
    · rw [if_neg h0] at hk
      exact absurd hk (by decide)
  · rintro rfl
    exact ⟨0, orbit_zero _ _⟩

/-- **压缩破坏 `MassInv`**（机检反例）。 -/
theorem mass_compress_fails :
    ¬ MassInv (compressChain chainP chain_acyclic 0) chainSz := by
  intro h
  have h1 : chainSz 1 = (desc (compressChain chainP chain_acyclic 0) 1).card := h 1
  rw [desc_new_one] at h1
  have hold : chainSz 1 = 2 := by
    show (desc chainP 1).card = 2
    rw [desc_one]
    simp
  rw [hold] at h1
  exact absurd h1 (by decide)

end Session

end DLMST
