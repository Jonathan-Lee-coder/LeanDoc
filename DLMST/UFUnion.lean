import DLMST.UFAcyclic

/-!
# 第三百二十三批：B2 第六块——并操作保持无环（UFUnion）

第 321 批把查找的终止归到无环性，但当时没有任何**保无环的并操作**。本批补上：

* `orbit p n x`：父函数 `p` 的 `n` 次迭代（不依赖 `UF`，供 `link` 使用）；
  `orbit_succ`、**`orbit_add`**；
* `OrbitAcyclic p`：`p` 的正长度迭代回到原点 ⟹ 原点已是根；
  **`UF.acyclic_iff`**：`U.Acyclic ↔ OrbitAcyclic U.par`（经 `anc_eq_orbit`）；
* `UF.link U a b`：把 `b` 改指向 `a`，其余不动；`link_of_ne`、`link_b`；
* **`orbit_link_of_avoid`**（轨道不碰 `b` 时，`link` 轨道 = 原轨道）、
  `orbit_link_a`（`a` 为根则 `link` 轨道停在 `a`）、`orbit_link_b`；
* **`UF.link_orbitAcyclic`**：`a`、`b` 都是根且相异、`U` 无环 ⟹ `link` 无环。
  证明分两支：原轨道从不碰 `b`（则由 `U` 的无环性得 `p x = x`），或首次命中 `b`
  于最小 `j`（则此后停在 `a`，由 `link^(k+1) x = x` 得 `x = a`）。

诚实边界：`link` 目前只是父函数的无环性，尚未包装成带秩的 `UF`（下一步：重新证
`step_le` 或改为「无环＋秩仅作合并提示」的结构）；路径压缩与逆 Ackermann 分摊、
「`find u = find v` ⟺ `Conn`」的 Kruskal 接口未写。义务 4 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V : Type*}

/-- 父函数 `p` 的 `n` 次迭代。 -/
def orbit (p : V → V) : ℕ → V → V
  | 0, x => x
  | n + 1, x => p (orbit p n x)

theorem orbit_zero (p : V → V) (x : V) : orbit p 0 x = x := rfl

theorem orbit_succ (p : V → V) (n : ℕ) (x : V) : orbit p (n + 1) x = p (orbit p n x) := rfl

theorem orbit_one (p : V → V) (x : V) : orbit p 1 x = p x := rfl

theorem orbit_add (p : V → V) (i : ℕ) :
    ∀ k x, orbit p (i + k) x = orbit p k (orbit p i x) := by
  intro k
  induction k with
  | zero => intro x; simp [orbit]
  | succ k ih =>
    intro x
    rw [Nat.add_succ, orbit_succ, ih, orbit_succ]

/-- 无环性（函数形式）。 -/
def OrbitAcyclic (p : V → V) : Prop :=
  ∀ x k, 0 < k → orbit p k x = x → p x = x

namespace UF

variable [Fintype V] [DecidableEq V]

/-- `UF.anc` 就是父函数的迭代。 -/
theorem anc_eq_orbit (U : UF V) : ∀ (k : ℕ) (x : V), U.anc k x = orbit U.par k x
  | 0, x => rfl
  | k + 1, x => by
    rw [anc_succ, anc_eq_orbit U k x, orbit_succ]

theorem acyclic_iff (U : UF V) : U.Acyclic ↔ OrbitAcyclic U.par := by
  constructor
  · intro h x k hk heq
    exact h x k hk (by rw [anc_eq_orbit U k x]; exact heq)
  · intro h x k hk heq
    exact h x k hk (by rw [← anc_eq_orbit U k x]; exact heq)

/-- 把 `b` 改指向 `a`，其余不动。 -/
def link (U : UF V) (a b : V) : V → V := fun x => if x = b then a else U.par x

theorem link_of_ne (U : UF V) {a b x : V} (hx : x ≠ b) : U.link a b x = U.par x := by
  simp [link, hx]

theorem link_b (U : UF V) (a b : V) : U.link a b b = a := by
  simp [link]

/-- 轨道不碰 `b`（前 `m` 步）⟹ `link` 轨道与原轨道一致。 -/
theorem orbit_link_of_avoid (U : UF V) (a b : V) :
    ∀ (m : ℕ) (x : V), (∀ i, i < m → orbit U.par i x ≠ b) →
      orbit (U.link a b) m x = orbit U.par m x := by
  intro m
  induction m with
  | zero => intro x _; rfl
  | succ m ih =>
    intro x h
    rw [orbit_succ, ih x (fun i hi => h i (Nat.lt_succ_of_lt hi)), orbit_succ]
    exact U.link_of_ne (h m (Nat.lt_succ_self m))

/-- `a` 为根时，从 `a` 出发的 `link` 轨道停在 `a`。 -/
theorem orbit_link_a (U : UF V) {a b : V} (ha : U.par a = a) (hab : a ≠ b) :
    ∀ m, orbit (U.link a b) m a = a := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [orbit_succ, ih, U.link_of_ne hab, ha]

/-- 从 `b` 出发，一步之后停在 `a`。 -/
theorem orbit_link_b (U : UF V) {a b : V} (ha : U.par a = a) (hab : a ≠ b) :
    ∀ m, 0 < m → orbit (U.link a b) m b = a
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | m + 1, _ => by
    cases m with
    | zero => rw [orbit_one]; exact U.link_b a b
    | succ m =>
      rw [orbit_succ, U.orbit_link_b ha hab (m + 1) (Nat.succ_pos m)]
      rw [U.link_of_ne hab, ha]

/-- **并操作保持无环**：两个不同的根相连后仍无环。 -/
theorem link_orbitAcyclic (U : UF V) {a b : V}
    (hac : OrbitAcyclic U.par) (ha : U.par a = a) (_hb : U.par b = b)
    (hab : a ≠ b) : OrbitAcyclic (U.link a b) := by
  intro x k hk heq
  cases k with
  | zero => omega
  | succ k =>
    by_cases hxb : x = b
    · rw [hxb] at heq ⊢
      have h1 := U.orbit_link_b ha hab (k + 1) (Nat.succ_pos k)
      rw [h1] at heq
      rw [U.link_b]
      exact heq
    · rw [U.link_of_ne hxb]
      by_cases hcase : ∃ i, i ≤ k ∧ orbit U.par i x = b
      · -- 首次命中 `b` 于最小 `j`
        let j := Nat.find hcase
        have hjle : j ≤ k := (Nat.find_spec hcase).1
        have hjP : orbit U.par j x = b := (Nat.find_spec hcase).2
        have hjmin : ∀ i, i < j → orbit U.par i x ≠ b := by
          intro i hi hPi
          exact Nat.find_min hcase hi ⟨by omega, hPi⟩
        have hitj : orbit (U.link a b) j x = orbit U.par j x :=
          U.orbit_link_of_avoid a b j x hjmin
        have hstep : orbit (U.link a b) (j + 1) x = a := by
          rw [orbit_succ, hitj, hjP, U.link_b]
        have hfinal : orbit (U.link a b) (k + 1) x = a := by
          have hle : j + 1 ≤ k + 1 := by omega
          rw [← Nat.add_sub_of_le hle, orbit_add, hstep]
          exact U.orbit_link_a ha hab ((k + 1) - (j + 1))
        rw [hfinal] at heq
        rw [← heq]
        exact ha
      · -- 轨道从不碰 `b`：退化为原轨道，用 `U` 的无环性
        have h := U.orbit_link_of_avoid a b (k + 1) x (by
          intro i hi hPi
          exact hcase ⟨i, by omega, hPi⟩)
        rw [h] at heq
        exact hac x (k + 1) (Nat.succ_pos k) heq

/-- `UF` 层的推论：原结构无环则 `link` 无环（迭代形式）。 -/
theorem link_acyclic (U : UF V) {a b : V}
    (hac : U.Acyclic) (ha : U.par a = a) (hb : U.par b = b) (hab : a ≠ b) :
    OrbitAcyclic (U.link a b) :=
  U.link_orbitAcyclic ((U.acyclic_iff).mp hac) ha hb hab

end UF

/-! ## 具体见证：平坦结构上连根 -/

/-- 三元素平坦结构：每个元素都是根、秩 0。 -/
def Uz : UF (Fin 3) where
  par x := x
  rk _ := 0
  step_le := by
    intro x
    exact Or.inl rfl

theorem Uz_acyclic : Uz.Acyclic := by
  intro x k _ _; rfl

/-- 平坦结构上把 `0` 连到 `1` 后无环。 -/
theorem Uz_link_orbitAcyclic : OrbitAcyclic (Uz.link 1 0) :=
  Uz.link_acyclic Uz_acyclic rfl rfl (by decide)

/-- 根 `1` 的轨道不动。 -/
theorem Uz_link_orbit_one : orbit (Uz.link 1 0) 3 1 = 1 := by decide

/-- `0` 一步到 `1` 后不动。 -/
theorem Uz_link_orbit_zero : orbit (Uz.link 1 0) 2 0 = 1 := by decide

end DLMST