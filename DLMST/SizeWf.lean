import DLMST.SessionCore

/-!
# 第三百八十五批：按大小合并的规模不变量与深度对数界（SizeWf）

第 384 批给出了会话模型的地基（裸父函数上的 `dep`／`rootO`／`compressP`）。本批补
**规模侧**：

* `SizeInv p sz`：三条不变量——`1 ≤ sz v`（正）、根处 `sz r ≤ |V|`、非根处
  `2 · sz v ≤ sz (p v)`（合并时较大者吸收较小者造成的**翻倍**）；
* **`two_pow_le_orbit`**：`k ≤ dep v` 时 `2^k ≤ sz (orbit k v)`（沿父链逐级翻倍）；
* **`two_pow_dep_le`**：`2 ^ dep v ≤ |V|`；**`dep_le_log2`**：`dep v ≤ log₂ |V|`；
* `sizeLink`（并操作后的规模表：`sz a + sz b`，其余不变）；
* **`sizeLink_linkP_sizeInv`**：按大小合并（`sz b ≤ sz a`）保持 `SizeInv`——
  「两块不交」以显式假设 `sz a + sz b ≤ |V|` 传入（组件互斥的计数事实本批未从结构推出，
  诚实标注）；
* 4 顶点实例：两次按大小合并后 `dep ≤ log₂ 4`。

`SizeInv` 不含 `Acyclic`；无环性由调用方另给（`linkAcyclic` 已证保无环）。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 按大小合并的规模不变量。 -/
structure SizeInv (p : V → V) (sz : V → ℕ) : Prop where
  /-- 每个子树非空。 -/
  pos : ∀ v, 1 ≤ sz v
  /-- 根处的规模不超过顶点总数。 -/
  card_le : ∀ v, p v = v → sz v ≤ Fintype.card V
  /-- 非根处父规模至少翻倍（按大小合并的瞬时事实，此后只增不减）。 -/
  doub : ∀ v, p v ≠ v → 2 * sz v ≤ sz (p v)

/-- 沿父链逐级翻倍：`dep` 之前每一步规模至少翻倍。 -/
theorem two_pow_le_orbit {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (v : V) :
    ∀ k, k ≤ dep p hac v → 2 ^ k ≤ sz (orbit p k v) := by
  intro k
  induction k with
  | zero => intro _; simpa [orbit] using hwf.pos v
  | succ k ih =>
    intro hk
    have hklt : k < dep p hac v := hk
    have hnonfix : p (orbit p k v) ≠ orbit p k v := dep_min hac v hklt
    have hstep : 2 * sz (orbit p k v) ≤ sz (orbit p (k + 1) v) := by
      rw [orbit_succ]
      exact hwf.doub _ hnonfix
    have hik := ih (le_of_lt hklt)
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
      _ ≤ 2 * sz (orbit p k v) := Nat.mul_le_mul_left 2 hik
      _ ≤ sz (orbit p (k + 1) v) := hstep

/-- **深度—规模翻倍**：`2 ^ dep v ≤ |V|`。 -/
theorem two_pow_dep_le {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (v : V) :
    2 ^ dep p hac v ≤ Fintype.card V := by
  have h := two_pow_le_orbit hwf hac v (dep p hac v) le_rfl
  rw [orbit_eq_rootO (p := p) hac (x := v) le_rfl] at h
  exact le_trans h (hwf.card_le _ (rootO_fix hac v))

/-- **深度对数界**：`dep v ≤ log₂ |V|`。 -/
theorem dep_le_log2 {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (v : V) :
    dep p hac v ≤ Nat.log2 (Fintype.card V) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  rw [Nat.le_log2 (Nat.ne_of_gt hpos)]
  exact two_pow_dep_le hwf hac v

/-- 并操作后的规模表：新根的规模是两者之和。 -/
def sizeLink (sz : V → ℕ) (a b : V) : V → ℕ :=
  fun z => if z = a then sz a + sz b else sz z

theorem sizeLink_a (sz : V → ℕ) (a b : V) : sizeLink sz a b a = sz a + sz b := by
  simp [sizeLink]

theorem sizeLink_of_ne {sz : V → ℕ} {a b z : V} (hz : z ≠ a) :
    sizeLink sz a b z = sz z := by
  simp [sizeLink, hz]

/-- **按大小合并保持规模不变量**：`a`、`b` 都是根、相异、`sz b ≤ sz a`，且两块合计不超
过顶点总数（「互斥」的计数面，显式传入）。 -/
theorem sizeLink_linkP_sizeInv {p : V → V} {sz : V → ℕ} {a b : V}
    (hwf : SizeInv p sz) (ha : p a = a) (hb : p b = b) (hab : a ≠ b)
    (hle : sz b ≤ sz a) (hcard : sz a + sz b ≤ Fintype.card V) :
    SizeInv (linkP p a b) (sizeLink sz a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = a
    · rw [hz, sizeLink_a]
      have h1 := hwf.pos a
      have h2 := hwf.pos b
      omega
    · rw [sizeLink_of_ne hz]
      exact hwf.pos z
  · intro z hzroot
    by_cases hza : z = a
    · rw [hza, sizeLink_a]
      exact hcard
    · have hzb : z ≠ b := by
        rintro rfl
        rw [linkP_b] at hzroot
        exact hab hzroot
      rw [linkP_of_ne (x := z) hzb] at hzroot
      rw [sizeLink_of_ne hza]
      exact hwf.card_le z hzroot
  · intro z hz
    by_cases hzb : z = b
    · subst z
      show 2 * sizeLink sz a b b ≤ sizeLink sz a b (linkP p a b b)
      rw [sizeLink_of_ne (sz := sz) (a := a) (b := b) (z := b) hab.symm, linkP_b,
        sizeLink_a]
      omega
    · have hzb' : z ≠ b := hzb
      rw [linkP_of_ne (x := z) hzb'] at hz
      have hd : 2 * sz z ≤ sz (p z) := hwf.doub z hz
      have hza : z ≠ a := by
        intro hza'
        rw [hza'] at hz
        exact hz ha
      show 2 * sizeLink sz a b z ≤ sizeLink sz a b (linkP p a b z)
      rw [linkP_of_ne (x := z) hzb', sizeLink_of_ne hza]
      by_cases hpza : p z = a
      · rw [hpza, sizeLink_a]
        rw [hpza] at hd
        omega
      · rw [sizeLink_of_ne hpza]
        exact hd

end Session

/-! ## 实例：4 顶点两次按大小合并 -/

open Session

namespace SessionDemo

/-- 平坦结构：每个点都是根，规模都是 1。 -/
def wP0 : Fin 4 → Fin 4 := fun x => x

def wS0 : Fin 4 → ℕ := fun _ => 1

theorem wP0_acyclic : OrbitAcyclic wP0 := by
  intro x k _ _
  rfl

theorem wS0_inv : SizeInv wP0 wS0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro v; exact le_rfl
  · intro v _
    simp [wS0]
  · intro v hv
    exact absurd rfl hv

/-- 第一次合并：`1` 挂到 `0` 下（规模 2）。 -/
noncomputable def wP1 : Fin 4 → Fin 4 := linkP wP0 0 1

def wS1 : Fin 4 → ℕ := sizeLink wS0 0 1

theorem wP0_zero : wP0 0 = 0 := rfl

theorem wP0_one : wP0 1 = 1 := rfl

theorem wP0_two : wP0 2 = 2 := rfl

theorem wP1_zero : wP1 0 = 0 := by
  simp [wP1, linkP, wP0]

theorem wP1_two : wP1 2 = 2 := by
  simp [wP1, linkP, wP0]

theorem wS1_zero : wS1 0 = 2 := by
  simp [wS1, sizeLink, wS0]

theorem wS1_one : wS1 1 = 1 := by
  simp [wS1, sizeLink, wS0]

theorem wS1_two : wS1 2 = 1 := by
  simp [wS1, sizeLink, wS0]

theorem wP1_acyclic : OrbitAcyclic wP1 :=
  linkAcyclic (p := wP0) (a := 0) (b := 1) wP0_acyclic wP0_zero (by decide)

theorem wS1_inv : SizeInv wP1 wS1 :=
  sizeLink_linkP_sizeInv (p := wP0) (sz := wS0) (a := 0) (b := 1)
    wS0_inv wP0_zero wP0_one (by decide) (by decide) (by decide)

/-- 第二次合并：`2` 挂到 `0` 下（规模 3）。 -/
noncomputable def wP2 : Fin 4 → Fin 4 := linkP wP1 0 2

def wS2 : Fin 4 → ℕ := sizeLink wS1 0 2

theorem wS2_zero : wS2 0 = 3 := by
  simp [wS2, sizeLink, wS1_zero, wS1_two]

theorem wS2_two : wS2 2 = 1 := by
  simp [wS2, sizeLink, wS1_two]

theorem wP2_acyclic : OrbitAcyclic wP2 :=
  linkAcyclic (p := wP1) (a := 0) (b := 2) wP1_acyclic wP1_zero (by decide)

theorem wS2_inv : SizeInv wP2 wS2 :=
  sizeLink_linkP_sizeInv (p := wP1) (sz := wS1) (a := 0) (b := 2)
    wS1_inv wP1_zero wP1_two (by decide)
    (by rw [wS1_two, wS1_zero]; decide)
    (by rw [wS1_zero, wS1_two]; simp)

/-- 两次合并后，第 1 点的深度仍在 `log₂ 4` 以内。 -/
theorem w2_dep_le_log2 : dep wP2 wP2_acyclic 1 ≤ Nat.log2 (Fintype.card (Fin 4)) :=
  dep_le_log2 wS2_inv wP2_acyclic 1

/-- 第 1 点的翻倍式：`2 ^ dep 1 ≤ 4`。 -/
theorem w2_two_pow : 2 ^ dep wP2 wP2_acyclic 1 ≤ Fintype.card (Fin 4) :=
  two_pow_dep_le wS2_inv wP2_acyclic 1

end SessionDemo

end DLMST
