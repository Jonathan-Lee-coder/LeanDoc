import DLMST.RankGrad
import DLMST.IdxFail
import DLMST.RootStable

/-!
# 第四百一十六批：有效压缩计数（GradCount）——每点沿一串查找至多毕业 `log₂|V|` 次

第 415 批补了**合并侧**的跨时间计数；本批补**查找侧**：一次全链查找中，链上点 `v`
的旧父不是根时称**有效压缩**（`PSS.eff`），此时父的 `log₂` 秩**严格上升**
（第 400 批 `log2_parent_lt_root`）——而秩是整个运行中**单调不减**的整数、封顶
`log₂|V|`。于是：

* **`PSS.prk_compress_lt_of_eff`**：有效压缩 ⟹ `log₂ (sz (p v))` 严格上升
  （新父是根，`compress_p_mem`）；
* **`PSS.prk_compress_ge`**：任意压缩不降秩（链外 `compress_p_not_mem`、
  已挂根者不变、链上非根者严格升）；
* **`PSS.effCount`**：一串查找的有效压缩总数（状态随查找推进）；
* **`PSS.effCount_add_le`**：**`c + effCount ≤ 末秩`**（给定 `c ≤ 初秩`，对列表归纳）；
* **`PSS.prk_le_card`**：`log₂ (sz (p v)) ≤ log₂ |V|`（根处 `SizeInv.card_le`，
  非根处 `sz_orbit_le_root`）；
* **`PSS.effCount_le`**：**`effCount ≤ log₂ |V|`**——每个顶点沿一串查找至多被
  有效压缩 `log₂ |V|` 次。

实例（`Fin 8` 链 `3→2→1→0`，规模 `8,4,2,1`，`chainPSS`）：`demo_eff_three = 1`、
`demo_eff_two = 1`（中链点）、`demo_eff_root = 0`（根不毕业）、
`demo_effCount = 1`（压缩 `3` 之后 `2` 的旧父已是根，第二次查找不再毕业）、
`demo_effCount_le`（`≤ log₂ 8 = 3`）。

**边界（诚实）**：这是**查找串**层的计数；把合并步接进来的**轨迹层**版本（`LTrace`
上 `effTotal` 与第 415 批 `changes` 并列）未写；Tarjan `idx` 层 α 核计（`O(m α)`）
仍未写（第 414 批已机检反驳两条自然猜想）；无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 一次全链查找对 `v` 的**有效压缩**指示：在链上且旧父不是根。 -/
noncomputable def PSS.eff (S : PSS V) (x v : V) : ℕ :=
  if v ∈ chainSet S.p S.ac x ∧ S.p v ≠ rootO S.p S.ac x then 1 else 0

/-- **有效压缩 ⟹ 父的 `log₂` 秩严格上升**。 -/
theorem PSS.prk_compress_lt_of_eff (S : PSS V) {x v : V}
    (h : v ∈ chainSet S.p S.ac x ∧ S.p v ≠ rootO S.p S.ac x) :
    Nat.log2 (S.sz (S.p v)) < Nat.log2 ((S.compress x).sz ((S.compress x).p v)) := by
  show Nat.log2 (S.sz (S.p v)) < Nat.log2 (S.sz ((S.compress x).p v))
  rw [PSS.compress_p_mem S h.1]
  exact log2_parent_lt_root S.inv S.ac h.1 h.2

/-- **任意压缩不降秩**。 -/
theorem PSS.prk_compress_ge (S : PSS V) (x v : V) :
    Nat.log2 (S.sz (S.p v)) ≤ Nat.log2 ((S.compress x).sz ((S.compress x).p v)) := by
  show Nat.log2 (S.sz (S.p v)) ≤ Nat.log2 (S.sz ((S.compress x).p v))
  by_cases hmem : v ∈ chainSet S.p S.ac x
  · by_cases hne : S.p v = rootO S.p S.ac x
    · rw [PSS.compress_p_mem S hmem, ← hne]
    · exact le_of_lt (PSS.prk_compress_lt_of_eff S ⟨hmem, hne⟩)
  · rw [PSS.compress_p_not_mem S hmem]

/-- 一串查找中的有效压缩总数（状态随查找推进）。 -/
noncomputable def PSS.effCount (S : PSS V) : List V → V → ℕ
  | [], _ => 0
  | x :: xs, v => PSS.eff S x v + PSS.effCount (S.compress x) xs v

/-- **秩账**：`c + effCount ≤ 末秩`（给定 `c ≤ 初秩`）。 -/
theorem PSS.effCount_add_le (S : PSS V) (l : List V) (v : V) (c : ℕ)
    (hc : c ≤ Nat.log2 (S.sz (S.p v))) :
    c + PSS.effCount S l v ≤ Nat.log2 ((runCompress S l).sz ((runCompress S l).p v)) := by
  induction l generalizing S c with
  | nil =>
    show c + 0 ≤ Nat.log2 (S.sz (S.p v))
    simpa using hc
  | cons x xs ih =>
    have hstep : c + PSS.eff S x v ≤ Nat.log2 ((S.compress x).sz ((S.compress x).p v)) := by
      by_cases h : v ∈ chainSet S.p S.ac x ∧ S.p v ≠ rootO S.p S.ac x
      · have heff : PSS.eff S x v = 1 := by
          unfold PSS.eff
          rw [if_pos h]
        rw [heff]
        have := PSS.prk_compress_lt_of_eff S h
        omega
      · have heff : PSS.eff S x v = 0 := by
          unfold PSS.eff
          rw [if_neg h]
        rw [heff, Nat.add_zero]
        exact le_trans hc (PSS.prk_compress_ge S x v)
    have := ih (S.compress x) (c + PSS.eff S x v) hstep
    show c + (PSS.eff S x v + PSS.effCount (S.compress x) xs v)
      ≤ Nat.log2 ((runCompress (S.compress x) xs).sz ((runCompress (S.compress x) xs).p v))
    omega

/-- 任意状态下，点 `v` 的父秩 ≤ `log₂ |V|`。 -/
theorem PSS.prk_le_card (S : PSS V) (v : V) :
    Nat.log2 (S.sz (S.p v)) ≤ Nat.log2 (Fintype.card V) := by
  by_cases hp : S.p v = v
  · rw [hp]
    exact log2_le_log2 (S.inv.card_le v hp)
  · have hdep : 1 ≤ dep S.p S.ac v := by
      have := dep_ne_zero_of_nonfix S.ac hp
      omega
    have h := sz_orbit_le_root S.inv S.ac v (k := 1) hdep
    rw [orbit_one] at h
    exact log2_le_log2 (le_trans h (S.inv.card_le _ (rootO_fix S.ac v)))

/-- **每点沿一串查找的有效压缩 ≤ `log₂ |V|`**。 -/
theorem PSS.effCount_le (S : PSS V) (l : List V) (v : V) :
    PSS.effCount S l v ≤ Nat.log2 (Fintype.card V) := by
  have h := PSS.effCount_add_le S l v 0 (Nat.zero_le _)
  rw [Nat.zero_add] at h
  exact le_trans h (PSS.prk_le_card (runCompress S l) v)

end Session

/-! ## 非空实例：`Fin 8` 链 `3→2→1→0` -/

namespace GradCountDemo

open Session

/-- 链 `3→2→1→0`、规模 `8,4,2,1` 的会话状态。 -/
def chainPSS : PSS (Fin 8) :=
  ⟨IdxFailDemo.pB, IdxFailDemo.pBAcyclic, IdxFailDemo.szB, IdxFailDemo.pBInv⟩

/-- 点 `3` 的根是 `0`。 -/
theorem chain_root_three : rootO IdxFailDemo.pB IdxFailDemo.pBAcyclic (3 : Fin 8) = 0 := by
  have h := fix_unique_orbit (p := IdxFailDemo.pB) (y := (3 : Fin 8))
    (k := 3) (j := dep IdxFailDemo.pB IdxFailDemo.pBAcyclic (3 : Fin 8))
    (by show IdxFailDemo.pB (IdxFailDemo.pB (IdxFailDemo.pB (3 : Fin 8))) = 0; decide)
    (by decide) rfl (rootO_fix IdxFailDemo.pBAcyclic (3 : Fin 8))
  exact h.symm

/-- `3` 在自身链上（平凡），且旧父 `2` 不是根。 -/
theorem demo_eff_three : chainPSS.eff 3 3 = 1 := by
  have hmem : (3 : Fin 8) ∈ chainSet chainPSS.p chainPSS.ac 3 :=
    (mem_chainSet chainPSS.ac 3 3).mpr
      ⟨0, lt_dep_of_nonfix chainPSS.ac 3 (by decide), rfl⟩
  have hr : rootO chainPSS.p chainPSS.ac (3 : Fin 8) = 0 := chain_root_three
  have hne : chainPSS.p (3 : Fin 8) ≠ rootO chainPSS.p chainPSS.ac 3 := by
    rw [hr]
    show (2 : Fin 8) ≠ 0
    decide
  unfold PSS.eff
  rw [if_pos ⟨hmem, hne⟩]

/-- 中链点 `2` 也在链上，且旧父 `1` 不是根。 -/
theorem demo_eff_two : chainPSS.eff 3 2 = 1 := by
  have hmem : (2 : Fin 8) ∈ chainSet chainPSS.p chainPSS.ac 3 :=
    (mem_chainSet chainPSS.ac 3 2).mpr
      ⟨1, lt_dep_of_nonfix chainPSS.ac 3 (by decide), by decide⟩
  have hr : rootO chainPSS.p chainPSS.ac (3 : Fin 8) = 0 := chain_root_three
  have hne : chainPSS.p (2 : Fin 8) ≠ rootO chainPSS.p chainPSS.ac 3 := by
    rw [hr]
    show (1 : Fin 8) ≠ 0
    decide
  unfold PSS.eff
  rw [if_pos ⟨hmem, hne⟩]

/-- 根不毕业（旧父即根）。 -/
theorem demo_eff_root : chainPSS.eff 3 0 = 0 := by
  have hr : rootO chainPSS.p chainPSS.ac (3 : Fin 8) = 0 := chain_root_three
  have hne : chainPSS.p (0 : Fin 8) = rootO chainPSS.p chainPSS.ac 3 := by
    rw [hr]
    rfl
  unfold PSS.eff
  rw [if_neg]
  intro h
  exact h.2 hne

/-- 压缩 `3` 之后，链上点 `2` 的父就是根。 -/
theorem chain_compress_two : (chainPSS.compress 3).p 2 = 0 := by
  rw [PSS.compress_p_mem chainPSS
    ((mem_chainSet chainPSS.ac 3 2).mpr
      ⟨1, lt_dep_of_nonfix chainPSS.ac 3 (by decide), by decide⟩)]
  exact chain_root_three

/-- 压缩 `3` 后 `2` 的旧父已是根，第二次查找不再毕业。 -/
theorem chain_eff_two_after : (chainPSS.compress 3).eff 2 2 = 0 := by
  have hr : rootO (chainPSS.compress 3).p (chainPSS.compress 3).ac (2 : Fin 8) = 0 := by
    rw [PSS.rootO_compress]
    exact IdxFailDemo.rootB_two
  have hne : (chainPSS.compress 3).p (2 : Fin 8) = rootO (chainPSS.compress 3).p
      (chainPSS.compress 3).ac 2 := by
    rw [hr]
    exact chain_compress_two
  unfold PSS.eff
  rw [if_neg]
  intro h
  exact h.2 hne

/-- 一串查找 `[3]` 对点 `2` 的有效压缩数为 `1`。 -/
theorem demo_effCount : chainPSS.effCount [3] 2 = 1 := by
  show PSS.eff chainPSS 3 2 + PSS.effCount (chainPSS.compress 3) [] 2 = 1
  rw [demo_eff_two]
  rfl

/-- 一串查找 `[3, 2]`：`2` 只毕业一次（第二次已是根之子）。 -/
theorem demo_effCount_two : chainPSS.effCount [3, 2] 2 = 1 := by
  show PSS.eff chainPSS 3 2 + PSS.effCount (chainPSS.compress 3) [2] 2 = 1
  rw [demo_eff_two]
  show 1 + (PSS.eff (chainPSS.compress 3) 2 2
    + PSS.effCount ((chainPSS.compress 3).compress 2) [] 2) = 1
  rw [chain_eff_two_after]
  rfl

/-- 计数不超过 `log₂ |V| = 3`。 -/
theorem demo_effCount_le :
    chainPSS.effCount [3, 2] 2 ≤ Nat.log2 (Fintype.card (Fin 8)) :=
  PSS.effCount_le chainPSS [3, 2] 2

end GradCountDemo

end DLMST
