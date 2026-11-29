import DLMST.SessionMerge
import DLMST.LevelFn

/-!
# 第三百九十批：层函数接上会话规模表——压缩保 `SizeInv` 与带规模的会话状态（SizeLev）

第 387 批给了层函数 `lev`（塔阈值版），第 385 批给了 `SizeInv`（按大小合并的规模
不变量）。本批把两者接上，这是 Tarjan 层势分析的前置：

* **`sz_orbit_step`**：`k < dep` 时父链上规模不减（`doub` 的逐步版）；
* **`sz_orbit_le_root`**：`k ≤ dep` 时 `sz (orbit k) ≤ sz root`；
* **`two_mul_sz_le_rootO`**：非根 `v` 有 `2 · sz v ≤ sz (rootO v)`；
* **`sz_le_card`**：`SizeInv` 下**任何**点（不只根）的规模 ≤ `|V|`；
* **`lev_le_lgStar_card`**：任何点的层 ≤ `log* |V|`；
* **`lev_mono_parent`**：父链上（非根）层不减；
* **`SizeInv_compressP`**：**单点路径压缩保持 `SizeInv`**（唯一新边 `x → rootO x`
  仍满足翻倍：`2 sz x ≤ sz (rootO x)`）——这正是「压缩后不变量跨查找存活」的关键；
* **`PSS`**（父函数 + 无环 + 规模 + `SizeInv`）与 `PSS.find`／`PSS.link`（后者需
  「两块合计 ≤ `|V|`」的互斥计数假设）：每一步的状态都带不变量；
* `PSS.dep_le_log2`／`PSS.lev_le`／`PSS.find_cost_le`：**任意**状态任意查找 ≤ `log₂|V| + 1`。

**边界（诚实）**：本批完成「层 + 规模不变量」这一层，是 `α` 分析的**前半**：层的取值
界（`log* |V|`）与压缩下的不变量存活都已机检。Tarjan 的 **索引（index）与
Ackermann 逆函数的分层结账**（把每次查找的代价摊到「索引/层的变动」上，得到
`O(m α)`）仍未写——这是边界 (ii) 剩下的主体（估计 600–900 行：慢增长 Ackermann 层级、
其单调与支配性、索引的记账与 telescoping）。义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `dep` 为正 ⟸ 非不动点。 -/
theorem dep_ne_zero_of_nonfix {p : V → V} (hac : OrbitAcyclic p) {v : V}
    (hne : p v ≠ v) : dep p hac v ≠ 0 := by
  intro h0
  exact hne (by
    have := dep_fix hac v
    rw [h0] at this
    simpa [orbit] using this)

/-- 父链每一步规模不减（`k < dep`）。 -/
theorem sz_orbit_step {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) (hac : OrbitAcyclic p)
    (v : V) {k : ℕ} (hk : k < dep p hac v) :
    sz (orbit p k v) ≤ sz (orbit p (k + 1) v) := by
  have hd : 2 * sz (orbit p k v) ≤ sz (p (orbit p k v)) :=
    hwf.doub _ (dep_min hac v hk)
  rw [orbit_succ]
  omega

/-- 父链上 `k ≤ dep` 时规模不超过根的规模。 -/
theorem sz_orbit_le_root {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) (hac : OrbitAcyclic p)
    (v : V) {k : ℕ} (hk : k ≤ dep p hac v) :
    sz (orbit p k v) ≤ sz (rootO p hac v) := by
  have key : ∀ d, ∀ k, k + d = dep p hac v →
      sz (orbit p k v) ≤ sz (orbit p (dep p hac v) v) := by
    intro d
    induction d with
    | zero =>
      intro k hk'
      rw [Nat.add_zero] at hk'
      rw [hk']
    | succ d ih =>
      intro k hk'
      have hklt : k < dep p hac v := by omega
      have hstep := sz_orbit_step hwf hac v hklt
      have hnext := ih (k + 1) (by omega)
      exact le_trans hstep hnext
  have := key (dep p hac v - k) k (by omega)
  simpa [rootO] using this

/-- 非根点：`2 · sz v ≤ sz (rootO v)`。 -/
theorem two_mul_sz_le_rootO {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) {v : V} (hne : p v ≠ v) :
    2 * sz v ≤ sz (rootO p hac v) := by
  have hd := hwf.doub v hne
  have h1 : sz (orbit p 1 v) ≤ sz (rootO p hac v) :=
    sz_orbit_le_root hwf hac v (k := 1) (by
      have := dep_ne_zero_of_nonfix hac hne
      omega)
  rw [orbit_one] at h1
  omega

/-- `SizeInv` 下任何点的规模 ≤ `|V|`。 -/
theorem sz_le_card {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) (hac : OrbitAcyclic p)
    (v : V) : sz v ≤ Fintype.card V := by
  by_cases hne : p v = v
  · exact hwf.card_le v hne
  · have h1 : sz (orbit p 0 v) ≤ sz (rootO p hac v) :=
      sz_orbit_le_root hwf hac v (k := 0) (Nat.zero_le _)
    have h2 : sz (rootO p hac v) ≤ Fintype.card V := hwf.card_le _ (rootO_fix hac v)
    simpa [orbit] using le_trans h1 h2

/-- 任何点的层 ≤ `log* |V|`。 -/
theorem lev_le_lgStar_card {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (v : V) : lev sz v ≤ lgStar (Fintype.card V) :=
  lev_le_lgStar (hwf.pos v) (sz_le_card hwf hac v)

/-- 父链上（非根）层不减。 -/
theorem lev_mono_parent {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) {v : V}
    (hne : p v ≠ v) : lev sz v ≤ lev sz (p v) :=
  lev_mono (by have := hwf.doub v hne; omega) (hwf.pos v)

/-- **单点路径压缩保持 `SizeInv`**：唯一新边 `x → rootO x` 仍翻倍。 -/
theorem SizeInv_compressP {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (x : V) : SizeInv (compressP p hac x) sz := by
  refine ⟨hwf.pos, ?_, ?_⟩
  · intro z _
    exact sz_le_card hwf hac z
  · intro z hz
    by_cases hzx : z = x
    · subst z
      have hpx : p x ≠ x := by
        intro he
        rw [compressP_eq_of_root hac he] at hz
        exact hz he
      show 2 * sz x ≤ sz (compressP p hac x x)
      rw [show compressP p hac x x = rootO p hac x from linkP_b _ _]
      exact two_mul_sz_le_rootO hwf hac hpx
    · have hcomp : compressP p hac x z = p z := linkP_of_ne hzx
      show 2 * sz z ≤ sz (compressP p hac x z)
      rw [hcomp]
      exact hwf.doub z (by
        intro he
        apply hz
        rw [hcomp]
        exact he)

/-- 带规模不变量的会话状态。 -/
structure PSS (V : Type*) [Fintype V] where
  p : V → V
  ac : OrbitAcyclic p
  sz : V → ℕ
  inv : SizeInv p sz

/-- 查找（单点压缩），状态仍带不变量。 -/
noncomputable def PSS.find (S : PSS V) (x : V) : PSS V :=
  ⟨compressP S.p S.ac x, compressP_acyclic S.ac x, S.sz, SizeInv_compressP S.inv S.ac x⟩

/-- 任意状态、任意点：深度 ≤ `log₂ |V|`。 -/
theorem PSS.dep_le_log2 (S : PSS V) (v : V) :
    dep S.p S.ac v ≤ Nat.log2 (Fintype.card V) :=
  Session.dep_le_log2 S.inv S.ac v

/-- 任意状态、任意点：层 ≤ `log* |V|`。 -/
theorem PSS.lev_le (S : PSS V) (v : V) : lev S.sz v ≤ lgStar (Fintype.card V) :=
  lev_le_lgStar_card S.inv S.ac v

/-- 一次查找的测试数 ≤ `log₂ |V| + 1`。 -/
theorem PSS.find_cost_le (S : PSS V) (x : V) :
    dep S.p S.ac x + 1 ≤ Nat.log2 (Fintype.card V) + 1 := by
  have := S.dep_le_log2 x
  omega

/-- 按大小合并（两块都是根、相异、较小者 ≤ 较大者、合计 ≤ `|V|`）后的状态。 -/
noncomputable def PSS.link (S : PSS V) (a b : V) (ha : S.p a = a) (hb : S.p b = b)
    (hab : a ≠ b) (hle : S.sz b ≤ S.sz a) (hcard : S.sz a + S.sz b ≤ Fintype.card V) :
    PSS V :=
  ⟨linkP S.p a b, linkAcyclic (a := a) (b := b) S.ac ha hab, sizeLink S.sz a b,
    sizeLink_linkP_sizeInv S.inv ha hb hab hle hcard⟩

/-- 合并后每点的层仍 ≤ `log* |V|`。 -/
theorem PSS.link_lev_le (S : PSS V) (a b : V) (ha : S.p a = a) (hb : S.p b = b)
    (hab : a ≠ b) (hle : S.sz b ≤ S.sz a) (hcard : S.sz a + S.sz b ≤ Fintype.card V)
    (v : V) :
    lev (S.link a b ha hb hab hle hcard).sz v ≤ lgStar (Fintype.card V) :=
  (S.link a b ha hb hab hle hcard).lev_le v

end Session

/-! ## 非空实例：`Fin 2` 上的平坦状态 -/

namespace SizeLevDemo

open Session

/-- 平坦父函数（恒等）。 -/
def flatP : Fin 2 → Fin 2 := fun x => x

/-- 平坦规模表（全 1）。 -/
def flatS : Fin 2 → ℕ := fun _ => 1

theorem flatAcyclic : OrbitAcyclic flatP := by
  intro x k _ _
  rfl

theorem flatInv : SizeInv flatP flatS := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    exact le_rfl
  · intro v _
    simp [flatS]
  · intro v hv
    exact absurd rfl hv

/-- 平坦状态。 -/
def flatPSS : PSS (Fin 2) := ⟨flatP, flatAcyclic, flatS, flatInv⟩

/-- 实例：平坦状态上任何点的层 ≤ `log* 2`。 -/
theorem flat_lev_le (v : Fin 2) : lev flatS v ≤ lgStar (Fintype.card (Fin 2)) :=
  flatPSS.lev_le v

/-- 实例：平坦状态上任何查找 ≤ `log₂ 2 + 1 = 1`。 -/
theorem flat_find_cost (v : Fin 2) :
    dep flatP flatAcyclic v + 1 ≤ Nat.log2 (Fintype.card (Fin 2)) + 1 :=
  flatPSS.find_cost_le v

end SizeLevDemo

end DLMST
