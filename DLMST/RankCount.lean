import DLMST.ChainCompress
import DLMST.SizeWf
import DLMST.Ackermann

/-!
# 第三百九十六批：秩计数引理（RankCount）——同 `log₂` 秩的结点数 ≤ `|V| / 2^r`

边界（ii）（Tarjan 反阿克曼记账）**组合引擎**的第一块：**秩计数**。集合论侧的语义
不变量是「子树规模 = 后代集合大小」：

* **`MassInv p sz`**：`sz v = |{w : 某个时刻 w 的轨道到达 v}|`（`desc p v` 的基数）。

在 `SizeInv`（非根处父规模翻倍）与 `MassInv`（规模 = 后代基数）下：

* `orbit_add_reach`：共同后代的轨道关系——`k₁ ≤ k₂` 时 `orbit (k₂-k₁) (orbit k₁ w) = orbit k₂ w`；
* `desc_common_reachable`：`w` 同时到达 `u ≠ v` ⟹ `u`、`v` 有祖先关系（正步数）；
* `sz_orbit_step_le`／`sz_orbit_mono`：轨道上规模不减（倍增或不动）；
* **`two_pow_mul_le_orbit`**：`k ≤ dep ⟹ 2^k · sz v ≤ sz (orbit k v)`（逐级倍增的乘法版）；
* **`two_mul_sz_of_reach`**：祖先 `u ≠ v` ⟹ `2 · sz v ≤ sz u`（`dep` 内用乘法版，`dep` 外用根的翻倍）；
* **`log2_sz_lt_of_reach`**：祖先 `u ≠ v` ⟹ `log₂ (sz v) < log₂ (sz u)`（倍增 ⟹ `log₂` 至少 +1）；
* **`desc_disjoint_of_log2_eq`**：`u ≠ v` 且 `log₂` 秩相同 ⟹ 后代集合不交（同秩可比较会矛盾）；
* **`class_sum_le`**：同秩类的规模总和 ≤ `|V|`（不交后代嵌入 `univ`，`card_biUnion`）；
* **`class_card_mul_le`**：`#{v : log₂ (sz v) = r} · 2^r ≤ |V|`（每个成员规模 ≥ `2^r`）；
* **`class_card_le`**：`#{v : log₂ (sz v) = r} ≤ |V| / 2^r`——**秩计数引理**。

非空实例：`demoP ≡ 2`（`Fin 4` 上的常函数）、`demoSz 2 = 4`、其余 `1`——`desc 2 = univ`、
`desc v = {v}`（`v ≠ 2`），故 `MassInv` 可证；同秩 `r = 0` 类为 `{0,1,3}`（3 ≤ 4）、
`r = 2` 类为 `{2}`（1 ≤ 1）。

**边界（诚实）**：`MassInv` 作为**语义假设**显式传入：由运行级构造（并/查轨迹的子树
语义）导出它**未写**；且计数用的是 `Nat.log2` 秩（同秩不交），**塔级 `lev` 类不可数**
（`tpow` 间距远大于倍增：父层可以等于子层，同 `lev` 可比较——故 `lev` 只用于迭代层数，
`log*` 由第 395 批主定理负责）；`T(m,r)` 的记账实例化（把本批计数插进第 395 批的递推）
**未写**；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 后代集合：其轨道某一时刻到达 `v` 的顶点集。 -/
noncomputable def desc (p : V → V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => ∃ k, orbit p k w = v)

/-- 后代集合的成员刻画。 -/
theorem mem_desc {p : V → V} {w v : V} : w ∈ desc p v ↔ ∃ k, orbit p k w = v := by
  classical
  simp [desc]

/-- **子树语义**：规模 = 后代集合的基数。 -/
def MassInv (p : V → V) (sz : V → ℕ) : Prop := ∀ v, sz v = (desc p v).card

/-- 共同后代的轨道关系：`k₁ ≤ k₂` 时，后一时刻的值由前一时刻的值再走 `k₂-k₁` 步得到。 -/
theorem orbit_add_reach {p : V → V} {w : V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    orbit p (k₂ - k₁) (orbit p k₁ w) = orbit p k₂ w := by
  have h := orbit_add p k₁ (k₂ - k₁) w
  rw [Nat.add_sub_of_le hle] at h
  exact h.symm

/-- `w` 同时到达相异的两点 ⟹ 二者有祖先关系（正步数）。 -/
theorem desc_common_reachable {p : V → V} {u v w : V} (hne : u ≠ v)
    (hu : w ∈ desc p u) (hv : w ∈ desc p v) :
    (∃ j, 0 < j ∧ orbit p j u = v) ∨ (∃ j, 0 < j ∧ orbit p j v = u) := by
  obtain ⟨k₁, hk₁⟩ := mem_desc.mp hu
  obtain ⟨k₂, hk₂⟩ := mem_desc.mp hv
  rcases Nat.le_total k₁ k₂ with hle | hle
  · have h := orbit_add_reach (p := p) (w := w) hle
    rw [hk₁, hk₂] at h
    by_cases h0 : k₂ - k₁ = 0
    · exfalso
      rw [h0, orbit_zero] at h
      exact hne h
    · exact Or.inl ⟨k₂ - k₁, Nat.pos_of_ne_zero h0, h⟩
  · have h := orbit_add_reach (p := p) (w := w) hle
    rw [hk₂, hk₁] at h
    by_cases h0 : k₁ - k₂ = 0
    · exfalso
      rw [h0, orbit_zero] at h
      exact hne h.symm
    · exact Or.inr ⟨k₁ - k₂, Nat.pos_of_ne_zero h0, h⟩

/-- 轨道上每一步规模不减（倍增或不动）。 -/
theorem sz_orbit_step_le {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) (v : V) (k : ℕ) :
    sz (orbit p k v) ≤ sz (orbit p (k + 1) v) := by
  rw [orbit_succ]
  by_cases h : p (orbit p k v) = orbit p k v
  · rw [h]
  · have := hwf.doub (orbit p k v) h
    omega

/-- 轨道上规模单调不减。 -/
theorem sz_orbit_mono {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) (v : V) (j : ℕ) :
    sz v ≤ sz (orbit p j v) := by
  induction j with
  | zero => rw [orbit_zero]
  | succ j ih => exact le_trans ih (sz_orbit_step_le hwf v j)

/-- 沿父链逐级倍增（乘法版）：`2^k · sz v ≤ sz (orbit k v)`。 -/
theorem two_pow_mul_le_orbit {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (v : V) :
    ∀ k, k ≤ dep p hac v → 2 ^ k * sz v ≤ sz (orbit p k v) := by
  intro k
  induction k with
  | zero => intro _; rw [orbit_zero]; simp
  | succ k ih =>
    intro hk
    have hklt : k < dep p hac v := hk
    have hnonfix : p (orbit p k v) ≠ orbit p k v := dep_min hac v hklt
    have hstep : 2 * sz (orbit p k v) ≤ sz (orbit p (k + 1) v) := by
      rw [orbit_succ]
      exact hwf.doub _ hnonfix
    have hik := ih (le_of_lt hklt)
    calc 2 ^ (k + 1) * sz v = 2 * (2 ^ k * sz v) := by rw [pow_succ]; ring
      _ ≤ 2 * sz (orbit p k v) := Nat.mul_le_mul_left 2 hik
      _ ≤ sz (orbit p (k + 1) v) := hstep

/-- **祖先倍增**：沿轨道正步数到达的相异点，规模至少翻倍。 -/
theorem two_mul_sz_of_reach {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) {v u : V}
    (h : ∃ j, 0 < j ∧ orbit p j v = u) (hne : u ≠ v) : 2 * sz v ≤ sz u := by
  obtain ⟨j, hj, hju⟩ := h
  rcases Nat.lt_or_ge (dep p hac v) j with hlt | hge
  · have hroot : orbit p j v = rootO p hac v := orbit_eq_rootO hac (x := v) (k := j) (le_of_lt hlt)
    have hpv : p v ≠ v := by
      intro he
      rw [orbit_of_fix p he j] at hju
      exact hne hju.symm
    rw [← hju, hroot]
    exact two_mul_sz_le_rootO hwf hac hpv
  · have h2 := two_pow_mul_le_orbit hwf hac v j hge
    rw [hju] at h2
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
    have hge2 : 2 ≤ 2 ^ (j' + 1) := by
      rw [pow_succ]
      have h1 : 1 ≤ 2 ^ j' := Nat.one_le_pow j' 2 (by norm_num)
      omega
    exact le_trans (Nat.mul_le_mul_right (sz v) hge2) h2

/-- **`log₂` 秩的严格上升**：祖先相异 ⟹ `log₂` 秩严格变大。 -/
theorem log2_sz_lt_of_reach {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) {v u : V}
    (h : ∃ j, 0 < j ∧ orbit p j v = u) (hne : u ≠ v) :
    Nat.log2 (sz v) < Nat.log2 (sz u) := by
  have hd := two_mul_sz_of_reach hwf hac h hne
  have hpos := hwf.pos v
  have h1 : Nat.log2 (2 * sz v) ≤ Nat.log2 (sz u) := log2_le_log2 hd
  rw [Nat.log2_two_mul (by omega)] at h1
  omega

/-- **同秩不交**：`u ≠ v` 且 `Nat.log2` 秩相同 ⟹ 后代集合不交。 -/
theorem desc_disjoint_of_log2_eq {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) {u v : V} (hne : u ≠ v)
    (heq : Nat.log2 (sz u) = Nat.log2 (sz v)) : Disjoint (desc p u) (desc p v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rcases desc_common_reachable hne hwu hwv with ⟨j, hj, he⟩ | ⟨j, hj, he⟩
  · have := log2_sz_lt_of_reach hwf hac ⟨j, hj, he⟩ hne.symm
    omega
  · have := log2_sz_lt_of_reach hwf hac ⟨j, hj, he⟩ hne
    omega

/-- 秩类：`log₂ (sz v) = r` 的顶点集。 -/
def rankClass (sz : V → ℕ) (r : ℕ) : Finset V :=
  Finset.univ.filter (fun v => Nat.log2 (sz v) = r)

/-- **秩类的规模总和 ≤ `|V|`**：不交后代嵌入全集。 -/
theorem class_sum_le {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (hmass : MassInv p sz) (r : ℕ) :
    (rankClass sz r).sum sz ≤ Fintype.card V := by
  have hpd : (↑(rankClass sz r) : Set V).PairwiseDisjoint (desc p) := by
    intro a ha b hb hne
    have ha' : Nat.log2 (sz a) = r := (Finset.mem_filter.mp ha).2
    have hb' : Nat.log2 (sz b) = r := (Finset.mem_filter.mp hb).2
    exact desc_disjoint_of_log2_eq hwf hac hne (by rw [ha', hb'])
  have hcard : ((rankClass sz r).biUnion (desc p)).card
      = (rankClass sz r).sum (fun v => (desc p v).card) :=
    Finset.card_biUnion hpd
  have hle : (rankClass sz r).sum (fun v => (desc p v).card) ≤ Fintype.card V := by
    rw [← hcard]
    exact Finset.card_le_univ _
  calc (rankClass sz r).sum sz = (rankClass sz r).sum (fun v => (desc p v).card) := by
        apply Finset.sum_congr rfl
        intro v _
        exact hmass v
    _ ≤ Fintype.card V := hle

/-- **秩类计数（乘法形）**：`#{秩 r} · 2^r ≤ |V|`。 -/
theorem class_card_mul_le {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (hmass : MassInv p sz) (r : ℕ) :
    (rankClass sz r).card * 2 ^ r ≤ Fintype.card V := by
  have h1 : (rankClass sz r).sum sz ≤ Fintype.card V := class_sum_le hwf hac hmass r
  have h2 : (rankClass sz r).card * 2 ^ r ≤ (rankClass sz r).sum sz := by
    have hconst : (rankClass sz r).sum (fun _ => 2 ^ r) = (rankClass sz r).card * 2 ^ r := by
      rw [Finset.sum_const, smul_eq_mul]
    rw [← hconst]
    apply Finset.sum_le_sum
    intro v hv
    have hlog : Nat.log2 (sz v) = r := (Finset.mem_filter.mp hv).2
    have hpos : sz v ≠ 0 := by have := hwf.pos v; omega
    exact ((Nat.log2_eq_iff hpos).mp hlog).1
  omega

/-- **秩计数引理**：`#{v : log₂ (sz v) = r} ≤ |V| / 2^r`。 -/
theorem class_card_le {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (hmass : MassInv p sz) (r : ℕ) :
    (rankClass sz r).card ≤ Fintype.card V / 2 ^ r := by
  have h := class_card_mul_le hwf hac hmass r
  have hp : 0 < 2 ^ r := Nat.pow_pos (by norm_num)
  exact (Nat.le_div_iff_mul_le hp).mpr h

/-! ### 非空实例：`Fin 4` 上的常函数 `demoP ≡ 2` -/

/-- 常函数的轨道：`k = 0` 时原地，之后恒为常数值。 -/
theorem orbit_const (c : V) (x : V) (k : ℕ) :
    orbit (fun _ : V => c) k x = if k = 0 then x else c := by
  cases k with
  | zero => rfl
  | succ k => rw [orbit_succ]; simp

/-- 常函数无环。 -/
theorem OrbitAcyclic_const (c : V) : OrbitAcyclic (fun _ : V => c) := by
  intro x k hk hcyc
  rw [orbit_const] at hcyc
  simp [show k ≠ 0 by omega] at hcyc
  exact hcyc

/-- 常函数 `Fin 4 → Fin 4`，值恒为 `2`。 -/
def demoP : Fin 4 → Fin 4 := fun _ => 2

/-- 规模表：`2` 上为 4，其余为 1。 -/
def demoSz : Fin 4 → ℕ := fun v => if v = 2 then 4 else 1

theorem orbit_demoP (k : ℕ) (w : Fin 4) :
    orbit demoP k w = if k = 0 then w else 2 :=
  orbit_const 2 w k

theorem demo_mass : MassInv demoP demoSz := by
  intro v
  show demoSz v = (desc demoP v).card
  by_cases hv : v = 2
  · have huniv : desc demoP v = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro w
      rw [mem_desc]
      refine ⟨1, ?_⟩
      rw [orbit_demoP, hv]
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    simp [demoSz, hv]
  · have hsingle : desc demoP v = {v} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨?_, ?_⟩
      · rw [mem_desc]
        exact ⟨0, by rw [orbit_demoP]; simp⟩
      · intro x hx
        rw [mem_desc] at hx
        obtain ⟨k, hk⟩ := hx
        rw [orbit_demoP] at hk
        by_cases hk0 : k = 0
        · simpa [hk0] using hk
        · simp [hk0] at hk
          exact absurd hk.symm hv
    rw [hsingle, Finset.card_singleton]
    simp [demoSz, hv]

theorem demo_size : SizeInv demoP demoSz where
  pos v := by
    show 0 < (if v = 2 then 4 else 1)
    by_cases hv : v = 2 <;> simp [hv]
  card_le v _ := by
    show demoSz v ≤ Fintype.card (Fin 4)
    rw [show Fintype.card (Fin 4) = 4 from rfl]
    by_cases hv : v = 2 <;> simp [demoSz, hv]
  doub v hne := by
    show 2 * demoSz v ≤ demoSz (demoP v)
    have hpv : demoP v = 2 := rfl
    rw [hpv]
    by_cases hv : v = 2
    · exact absurd (hv.trans hpv.symm) (Ne.symm hne)
    · simp [demoSz, hv]

/-- 实例的秩计数：`r = 0` 类 `{0,1,3}` 有 3 个，`3 ≤ 4 / 1`。 -/
theorem demo_class_zero :
    (rankClass demoSz 0).card ≤ Fintype.card (Fin 4) / 2 ^ 0 :=
  class_card_le demo_size (OrbitAcyclic_const 2) demo_mass 0

end Session

end DLMST
