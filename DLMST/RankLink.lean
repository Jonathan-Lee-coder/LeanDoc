import DLMST.RankGrad
import DLMST.TarjanRec

/-!
# 第四百零一批：合并侧的秩预算——查找–合并–查找的三段收支（RankLink）

第 400 批给了**查找串**的秩预算 `rankUsed` 与递减账 `rankBudget`（`run_cost_le`：
`m` 次全链查找 `≤ 2m + |V|·log₂|V|`）。剩下的半边是**合并**：按大小合并（`linkP`：
把根 `b` 挂到根 `a` 下）也应能从同一预算里「付账」，而不是第 386 批的粗界
`pot_linkP_le (≤ |V|)`。

本批证明：

* **`rankUsed_linkP_ge`**：`a`、`b` 都是根、相异 ⟹ `rankUsed + 1 ≤ rankUsed'`——
  合并把 `b` 的秩势从 `0` 抬到 `log₂ (sz a + sz b) ≥ 1`（`sz b ≥ 1`），其余点的
  秩势不降（唯一被改的规模 `sz a ↦ sz a + sz b` 只会抬高那些挂着 `a` 的点）；
* **`link_rankBudget_decr`**：`1 + 预算' ≤ 预算`——**合并耗一次预算单位**；
* **`run_link_step`**：`PSS` 层合并步的同一陈述（供三段组合直接用）；
* **`runPhase_budget`**：查找串 ① – 合并 – 查找串 ② 的总账
  `cost₁ + 1 + cost₂ ≤ 2m₁ + 2m₂ + 预算₀`；
* **`runPhase_cost`**：化为 `≤ 2m₁ + 2m₂ + |V|·log₂|V|`（无剩余预算形）；
* 非空实例（`Fin 2` 平坦态 `SizeLevDemo.flatPSS`，合并 `0 ← 1`）：
  基底秩势 `0`、合并后 `1`（`flat_link_graduation`）、预算 `2 → 1`
  （`flat_link_budget`），以及三段总账的实例 `flat_phase_demo`。

**边界（诚实）**：本批让**合并**进入同一 `log₂` 秩预算，于是「查找 + 合并」交替运行
的总账 `≤ 2m + 2n + |V|·log₂|V|`（`n` = 合并次数）机检成立，取代第 386 批每次合并
`≤ |V|` 的粗界。这仍是 `log₂` 秩账，**不是**自建实现层的 `T(m,r) ≤ T(m, log₂ r) + O(m)`
迭代到 `log*` 的逐层递推（论文无并查集、无该递推；`lev`/`idx` 的精确记账未写；第 400 批
已机检排除两条自然猜想）。无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 合并抬高秩势 -/

/-- **合并抬高秩势至少 1**：`b` 从根（秩势 `0`）变为挂到 `a` 下
（秩势 `log₂ (sz a + sz b) ≥ 1`），其余点秩势不降。 -/
theorem rankUsed_linkP_ge {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) {a b : V}
    (hb : p b = b) (hab : a ≠ b) :
    rankUsed p sz + 1 ≤ rankUsed (linkP p a b) (sizeLink sz a b) := by
  have hpt : ∀ z ∈ Finset.univ.erase b,
      (if p z = z then 0 else Nat.log2 (sz (p z)))
        ≤ (if linkP p a b z = z then 0
            else Nat.log2 (sizeLink sz a b (linkP p a b z))) := by
    intro z hz
    have hzb : z ≠ b := (Finset.mem_erase.mp hz).1
    rw [linkP_of_ne hzb]
    by_cases hpz : p z = z
    · rw [if_pos hpz, if_pos hpz]
    · rw [if_neg hpz, if_neg hpz]
      by_cases hpa : p z = a
      · rw [hpa, sizeLink_a]
        exact log2_le_log2 (Nat.le_add_right (sz a) (sz b))
      · rw [sizeLink_of_ne hpa]
  have hfb : (if p b = b then 0 else Nat.log2 (sz (p b))) = 0 := by rw [if_pos hb]
  have hfb' : 1 ≤ (if linkP p a b b = b then 0
      else Nat.log2 (sizeLink sz a b (linkP p a b b))) := by
    rw [linkP_b, if_neg hab, sizeLink_a]
    exact log2_pos_of_two_le (by have := hwf.pos a; have := hwf.pos b; omega)
  have hsum := Finset.sum_le_sum hpt
  unfold rankUsed
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
  omega

/-- **合并耗一次预算单位**：`1 + 预算' ≤ 预算`（`rankBudget = |V|·log₂|V| − rankUsed`）。 -/
theorem link_rankBudget_decr {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) {a b : V} (ha : p a = a) (hb : p b = b) (hab : a ≠ b)
    (hle : sz b ≤ sz a) (hcard : sz a + sz b ≤ Fintype.card V) :
    1 + rankBudget (linkP p a b) (sizeLink sz a b) ≤ rankBudget p sz := by
  have hge := rankUsed_linkP_ge hwf hb hab
  have hcap := rankUsed_le_card hwf hac
  have hcap' : rankUsed (linkP p a b) (sizeLink sz a b)
      ≤ Fintype.card V * Nat.log2 (Fintype.card V) :=
    rankUsed_le_card (sizeLink_linkP_sizeInv hwf ha hb hab hle hcard)
      (linkAcyclic hac ha hab)
  unfold rankBudget
  omega

/-- **`PSS` 层合并步耗一次预算**。 -/
theorem run_link_step (S : PSS V) (a b : V) (ha : S.p a = a) (hb : S.p b = b)
    (hab : a ≠ b) (hle : S.sz b ≤ S.sz a) (hcard : S.sz a + S.sz b ≤ Fintype.card V) :
    1 + rankBudget (S.link a b ha hb hab hle hcard).p (S.link a b ha hb hab hle hcard).sz
      ≤ rankBudget S.p S.sz :=
  link_rankBudget_decr S.inv S.ac ha hb hab hle hcard

/-! ## 查找–合并–查找的三段收支 -/

/-- **三段总账**：`cost₁ + 1 + cost₂ ≤ 2m₁ + 2m₂ + 预算₀`。 -/
theorem runPhaseRank_budget (S : PSS V) (l1 l2 : List V) (a b : V)
    (ha : (runCompress S l1).p a = a) (hb : (runCompress S l1).p b = b)
    (hab : a ≠ b) (hle : (runCompress S l1).sz b ≤ (runCompress S l1).sz a)
    (hcard : (runCompress S l1).sz a + (runCompress S l1).sz b ≤ Fintype.card V) :
    costRun S l1 + 1
        + costRun ((runCompress S l1).link a b ha hb hab hle hcard) l2
      ≤ 2 * l1.length + 2 * l2.length + rankBudget S.p S.sz := by
  have h1 := run_budget S l1
  have hs := run_link_step (runCompress S l1) a b ha hb hab hle hcard
  have h2 := run_budget ((runCompress S l1).link a b ha hb hab hle hcard) l2
  omega

/-- **三段总账（无剩余预算形）**：`≤ 2m₁ + 2m₂ + |V|·log₂|V|`。 -/
theorem runPhaseRank_cost (S : PSS V) (l1 l2 : List V) (a b : V)
    (ha : (runCompress S l1).p a = a) (hb : (runCompress S l1).p b = b)
    (hab : a ≠ b) (hle : (runCompress S l1).sz b ≤ (runCompress S l1).sz a)
    (hcard : (runCompress S l1).sz a + (runCompress S l1).sz b ≤ Fintype.card V) :
    costRun S l1 + 1
        + costRun ((runCompress S l1).link a b ha hb hab hle hcard) l2
      ≤ 2 * l1.length + 2 * l2.length + Fintype.card V * Nat.log2 (Fintype.card V) := by
  have h := runPhaseRank_budget S l1 l2 a b ha hb hab hle hcard
  have hcap := rankUsed_le_card S.inv S.ac
  unfold rankBudget at h
  omega

end Session

/-! ## 非空实例：`Fin 2` 平坦态上把 `1` 挂到 `0` 下 -/

namespace LinkDemo

open Session

/-- 基底秩势：平坦态所有点都是根，`rankUsed = 0`。 -/
theorem flat_base_rankUsed : rankUsed SizeLevDemo.flatP SizeLevDemo.flatS = 0 := by
  unfold rankUsed
  rw [Fin.sum_univ_two]
  simp [SizeLevDemo.flatP]

/-- 合并后秩势：`1` 挂到 `0` 下，`rankUsed' = log₂ 2 = 1`。 -/
theorem flat_link_rankUsed :
    rankUsed (linkP SizeLevDemo.flatP 0 1) (sizeLink SizeLevDemo.flatS 0 1) = 1 := by
  unfold rankUsed
  rw [Fin.sum_univ_two]
  simp [linkP, sizeLink, SizeLevDemo.flatP, SizeLevDemo.flatS]

/-- 合并确实毕业：`0 + 1 ≤ 1`。 -/
theorem flat_link_graduation :
    rankUsed SizeLevDemo.flatP SizeLevDemo.flatS + 1
      ≤ rankUsed (linkP SizeLevDemo.flatP 0 1) (sizeLink SizeLevDemo.flatS 0 1) :=
  rankUsed_linkP_ge SizeLevDemo.flatInv rfl (by decide)

/-- 合并耗一次预算：`2 → 1`。 -/
theorem flat_link_budget :
    1 + rankBudget (linkP SizeLevDemo.flatP 0 1) (sizeLink SizeLevDemo.flatS 0 1)
      ≤ rankBudget SizeLevDemo.flatP SizeLevDemo.flatS :=
  link_rankBudget_decr SizeLevDemo.flatInv SizeLevDemo.flatAcyclic rfl rfl
    (by decide) (by decide) (by decide)

/-- 三段总账实例：空查找串 → 合并 → 查找 `0`，代价 `≤ 2·0 + 2·1 + 2`。 -/
theorem flat_phase_demo :
    costRun SizeLevDemo.flatPSS [] + 1
        + costRun ((runCompress SizeLevDemo.flatPSS []).link 0 1 rfl rfl
            (by decide) (by decide) (by decide)) [0]
      ≤ 2 * ([] : List (Fin 2)).length + 2 * ([0] : List (Fin 2)).length
        + Fintype.card (Fin 2) * Nat.log2 (Fintype.card (Fin 2)) :=
  runPhaseRank_cost SizeLevDemo.flatPSS [] [0] 0 1 rfl rfl (by decide) (by decide) (by decide)

end LinkDemo

end DLMST
