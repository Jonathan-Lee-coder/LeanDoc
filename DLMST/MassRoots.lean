import DLMST.RankCount

/-!
# 第三百九十七批：根的划分与 `Σ_root sz = |V|`（MassRoots）

`MassInv`（子树语义）的第二个直接推论：**根的后代集合划分全集**，从而根规模总和
恰为 `|V|`。这正是裸 `SizeInv` 缺的那条不变量（第 395 批记录的反例：`V = 4`、两个
根各 `sz = 4`——`card_le` 对根没有约束；`MassInv` 下这种状态被**机检排除**）：

* `roots p := {v : p v = v}`（可计算 filter）；
* `rootO_mem_roots`：根 `rootO w` 在 `roots` 中；`desc_rootO_self`：`w` 在自己的根的后代集里；
* **`desc_disjoint_roots`**：相异的两个根的后代集合不交（根是不动点，祖先关系退化为相等）；
* **`roots_sum_eq`**：`Σ_{v ∈ roots} sz v = |V|`（`card_biUnion` + 划分覆盖 `univ`）；
* `mass_sz_le_card`：`sz v ≤ |V|`（后代 ⊆ 全集，不依赖 `SizeInv`）；
* **`not_two_full_roots`**：`MassInv` 下不存在两个相异根都满足 `|V| ≤ sz`——反例状态被排除；
* `class_card_eq_zero_of_lt`：`|V| < 2^r` 时秩 `r` 类为空（`class_card_mul_le` 的界只允许空类）；
* 实例：`demo_roots_sum`（`demoP ≡ 2` 的根集 `{2}`，`sz 2 = 4 = |V|`）。

**边界（诚实）**：`MassInv` 仍是显式语义假设（运行级导出未写）；本批只把 `MassInv` 的
**静态后果**（根的划分与总和）机检，`T(m,r)` 记账实例化仍未写；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 根集：`p v = v` 的顶点（可计算）。 -/
def roots (p : V → V) : Finset V :=
  Finset.univ.filter (fun v => p v = v)

/-- 根 `rootO w` 属于根集。 -/
theorem rootO_mem_roots {p : V → V} (hac : OrbitAcyclic p) (w : V) :
    rootO p hac w ∈ roots p := by
  rw [roots, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, rootO_fix hac w⟩

/-- 每个顶点都在自己根的后代集合里。 -/
theorem desc_rootO_self {p : V → V} (hac : OrbitAcyclic p) (w : V) :
    w ∈ desc p (rootO p hac w) := by
  rw [mem_desc]
  exact ⟨dep p hac w, orbit_eq_rootO hac (x := w) (k := dep p hac w) le_rfl⟩

/-- 相异根的后代集合不交。 -/
theorem desc_disjoint_roots {p : V → V} {u v : V}
    (hu : p u = u) (hv : p v = v) (hne : u ≠ v) :
    Disjoint (desc p u) (desc p v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rcases desc_common_reachable hne hwu hwv with ⟨j, hj, he⟩ | ⟨j, hj, he⟩
  · rw [orbit_of_fix p hu j] at he
    exact hne he
  · rw [orbit_of_fix p hv j] at he
    exact hne he.symm

/-- **根的划分**：根的后代集合拼成全集。 -/
theorem roots_biUnion_univ {p : V → V} (hac : OrbitAcyclic p) :
    (roots p).biUnion (desc p) = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro w
  rw [Finset.mem_biUnion]
  exact ⟨rootO p hac w, rootO_mem_roots hac w, desc_rootO_self hac w⟩

/-- **根规模总和 = `|V|`**：`Σ_{根} sz = |V|`。 -/
theorem roots_sum_eq {p : V → V} {sz : V → ℕ} (hac : OrbitAcyclic p)
    (hmass : MassInv p sz) : (roots p).sum sz = Fintype.card V := by
  have hpd : (↑(roots p) : Set V).PairwiseDisjoint (desc p) := by
    intro a ha b hb hne
    have ha' : p a = a := (Finset.mem_filter.mp ha).2
    have hb' : p b = b := (Finset.mem_filter.mp hb).2
    exact desc_disjoint_roots ha' hb' hne
  have hcard : ((roots p).biUnion (desc p)).card = (roots p).sum (fun v => (desc p v).card) :=
    Finset.card_biUnion hpd
  calc (roots p).sum sz = (roots p).sum (fun v => (desc p v).card) := by
        apply Finset.sum_congr rfl
        intro v _
        exact hmass v
    _ = ((roots p).biUnion (desc p)).card := hcard.symm
    _ = Fintype.card V := by rw [roots_biUnion_univ hac, Finset.card_univ]

/-- `MassInv` 直接给规模上界（不依赖 `SizeInv`）。 -/
theorem mass_sz_le_card {p : V → V} {sz : V → ℕ} (hmass : MassInv p sz) (v : V) :
    sz v ≤ Fintype.card V := by
  rw [hmass v]
  exact Finset.card_le_univ _

/-- **两个满根不可能**：`MassInv` 排除裸 `SizeInv` 的反例状态。 -/
theorem not_two_full_roots {p : V → V} {sz : V → ℕ} (hac : OrbitAcyclic p)
    (hmass : MassInv p sz) {u v : V} (hu : p u = u) (hv : p v = v) (hne : u ≠ v)
    (hu' : Fintype.card V ≤ sz u) (hv' : Fintype.card V ≤ sz v) : False := by
  have hsum := roots_sum_eq (sz := sz) hac hmass
  have humem : u ∈ roots p := by
    rw [roots, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hu⟩
  have hvmem : v ∈ roots p := by
    rw [roots, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hv⟩
  have hsub : ({u, v} : Finset V) ⊆ roots p := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact humem
    · exact hvmem
  have hle : sz u + sz v ≤ (roots p).sum sz := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := sz) hsub (fun z _ _ => Nat.zero_le _)
    rwa [Finset.sum_pair hne] at this
  have hcpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  omega

/-- 秩类为空：`|V| < 2^r` 时没有秩 `r` 的顶点。 -/
theorem class_card_eq_zero_of_lt {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (hmass : MassInv p sz) {r : ℕ} (h : Fintype.card V < 2 ^ r) :
    (rankClass sz r).card = 0 := by
  rcases Nat.eq_zero_or_pos (rankClass sz r).card with h0 | hpos
  · exact h0
  · exfalso
    have h1 := class_card_mul_le hwf hac hmass r
    have h2 : 2 ^ r ≤ (rankClass sz r).card * 2 ^ r :=
      Nat.le_mul_of_pos_left (2 ^ r) hpos
    omega

/-- 实例：`demoP` 的根集规模总和。 -/
theorem demo_roots_sum : (roots demoP).sum demoSz = Fintype.card (Fin 4) :=
  roots_sum_eq (OrbitAcyclic_const 2) demo_mass

end Session

end DLMST
