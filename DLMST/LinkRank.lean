/-
# 合并侧秩不减（第 417 批）

第 415 批给出「合并使根迁走」（`LTrace.root_double` 用的 `LSS.link_rootO`），第 416 批
给出「有效压缩使父秩 `log₂ sz (p ·)` 严格上升」。本批补上两侧之间的第三条：
**一次合并从不降低任何点的父秩**。

- `prk_linkP_ge`：裸父函数层。若 `b` 是根（`p b = b`），则对任意 `v`
  `log₂ (sz (p v)) ≤ log₂ (sizeLink sz a b ((linkP p a b) v))`。
  分两支——`v = b`：新父是 `a`，`sz' a = sz a + sz b ≥ sz b`；`v ≠ b`：父不动，
  `sizeLink` 处处不减（`sizeLink_self_le`）。
- `PSS.prk_link_ge`：`PSS` 层封装（`PSS.link` 的 `sz`/`p` 是 `sizeLink`/`linkP`，
  `rfl` 归约）。
- 实例（`Fin 4`，两块根 `0`、`2`，链 `1→0`、`3→2`）：合并 `2 ↦ 0` 使点 `2` 的父秩
  **严格上升**（`log₂ 2 = 1 → log₂ 4 = 2`），`demo_prk_link_strict`。

**边界（诚实）**：这是**单步**合并的秩不减；把它与第 415 批 `changes`、第 416 批
`effCount` 并成轨迹层统一计（`LTrace.effTotal`）仍未写；Tarjan `idx` 层 α 核计
（`O(m α)`）仍未写——第 414 批已机检反驳两条自然猜想；无 RAM 计时；义务 4 不变。
-/

import DLMST.SizeLev
import DLMST.TraceLevel
import DLMST.Ackermann

namespace DLMST.Session

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 合并（`b` 是根）不降低任何点的父秩 `log₂ (sz (p ·))`。 -/
theorem prk_linkP_ge {p : V → V} {sz : V → ℕ} {a b v : V} (hb : p b = b) :
    Nat.log2 (sz (p v)) ≤ Nat.log2 (sizeLink sz a b ((linkP p a b) v)) := by
  by_cases hvb : v = b
  · rw [hvb, linkP_b, hb, sizeLink_a]
    exact log2_le_log2 (Nat.le_add_left (sz b) (sz a))
  · rw [linkP_of_ne hvb]
    exact log2_le_log2 (sizeLink_self_le sz a b (p v))

/-- `PSS` 层：按大小合并不降低任何点的父秩。 -/
theorem PSS.prk_link_ge (S : PSS V) (a b : V) (ha : S.p a = a) (hb : S.p b = b)
    (hab : a ≠ b) (hle : S.sz b ≤ S.sz a) (hcard : S.sz a + S.sz b ≤ Fintype.card V)
    (v : V) :
    Nat.log2 (S.sz (S.p v))
      ≤ Nat.log2 ((S.link a b ha hb hab hle hcard).sz ((S.link a b ha hb hab hle hcard).p v)) :=
  prk_linkP_ge (p := S.p) (sz := S.sz) hb

end DLMST.Session

/-! ## 非空实例：`Fin 4` 上两块根，合并使父秩严格上升 -/

namespace DLMST.LinkRankDemo

open DLMST.Session

/-- 两块：`1→0`、`3→2`，根 `0` 与 `2`。 -/
def pC : Fin 4 → Fin 4 := fun z => if z = 1 then 0 else if z = 3 then 2 else z

/-- 规模：根 `0`、`2` 各 2，叶 `1`、`3` 各 1。 -/
def szC : Fin 4 → ℕ := fun z => if z = 0 then 2 else if z = 2 then 2 else 1

theorem pC_zero : pC 0 = 0 := by decide

theorem pC_two : pC 2 = 2 := by decide

theorem pC_one : pC 1 = 0 := by decide

theorem pC_three : pC 3 = 2 := by decide

theorem szC_zero : szC 0 = 2 := by decide

theorem szC_two : szC 2 = 2 := by decide

theorem szC_one : szC 1 = 1 := by decide

theorem szC_three : szC 3 = 1 := by decide

/-- 一步之后就停在不动点：`orbit 2 = orbit 1`（对所有点）。 -/
theorem orbit_pC_two (x : Fin 4) : orbit pC 2 x = orbit pC 1 x := by
  fin_cases x <;> decide

/-- 任意正步数的轨道等于一步后的位置。 -/
theorem orbit_pC_step : ∀ (k : ℕ) (x : Fin 4), orbit pC (k + 1) x = orbit pC 1 x
  | 0, x => rfl
  | k + 1, x => by
    rw [orbit_succ, orbit_pC_step k x]
    simpa [orbit_succ] using orbit_pC_two x

theorem pC_acyclic : OrbitAcyclic pC := by
  intro x k hk heq
  rcases k with _ | j
  · exact absurd hk (by decide)
  · rw [orbit_pC_step j x, orbit_one] at heq
    exact heq

theorem pC_inv : SizeInv pC szC := by
  refine ⟨?_, ?_, ?_⟩
  · intro z; fin_cases z <;> decide
  · intro z hz
    fin_cases z
    · show szC 0 ≤ Fintype.card (Fin 4); decide
    · exact absurd hz (by decide)
    · show szC 2 ≤ Fintype.card (Fin 4); decide
    · exact absurd hz (by decide)
  · intro z hz
    fin_cases z
    · exact absurd hz (by decide)
    · show 2 * szC 1 ≤ szC (pC 1); rw [pC_one]; decide
    · exact absurd hz (by decide)
    · show 2 * szC 3 ≤ szC (pC 3); rw [pC_three]; decide

/-- `Fin 4` 两块状态。 -/
def SC : PSS (Fin 4) := ⟨pC, pC_acyclic, szC, pC_inv⟩

theorem SC_p : SC.p = pC := rfl

theorem SC_sz : SC.sz = szC := rfl

/-- 合并 `2 ↦ 0` 使点 `2` 的父秩严格上升：`log₂ 2 = 1 → log₂ 4 = 2`。 -/
theorem demo_prk_link_strict :
    Nat.log2 (szC (pC 2))
      < Nat.log2 ((SC.link 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).sz
          ((SC.link 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).p 2)) := by
  show Nat.log2 (szC (pC 2)) < Nat.log2 (sizeLink szC 0 2 (linkP pC 0 2 2))
  rw [linkP_b, sizeLink_a, pC_two, szC_two, szC_zero]
  decide

/-- 点 `3` 的父（`2`）不动，规模不变：不减（实为相等）。 -/
theorem demo_prk_link_three :
    Nat.log2 (szC (pC 3))
      ≤ Nat.log2 ((SC.link 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).sz
          ((SC.link 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).p 3)) :=
  SC.prk_link_ge 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) 3

end DLMST.LinkRankDemo
