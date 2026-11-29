import DLMST.TwoLayerSim
import DLMST.RankLink

/-!
# 第四百零五批：合并段的运行时对接（PhaseLSS）

第 404 批把第 400 批的**查找串**账本落到了 `LSS`；但查找–合并–查找的三段总账
（第 401 批 `runPhaseRank_budget`/`runPhaseRank_cost`）仍只在 `PSS` 上。本批把
**合并段**也对接到双层状态：

* **`LSS.p_fix_of_f_root`**：`f`-根在快捷层也是根（第 402 批的装配：`hsc`/`acf`/`acp`）；
* **`LSS.link_toPSS_p`／`LSS.link_toPSS_sz`**：合并后投影的 `p`/`sz` 就是
  `linkP L.p a b`／`sizeLink L.sz a b`（`rfl`）；
* **`LSS.runPhase_budget`**：在 `LSS` 上直接跑「查找串 ① – 按大小合并 – 查找串 ②」，
  `L.costRun l₁ + 1 + ((L.runFind l₁).link …).costRun l₂
   ≤ 2m₁ + 2m₂ + rankBudget L.toPSS.p L.toPSS.sz`——证明把两段代价经
  `LSS.costRun_eq` 换到投影，`p`/`sz` 在两套运行间的同一性由第 404 批的
  `LSS.runFind_p_sz` 提供，再经 `costRun_congr_p` 把合并后的投影对齐到
  `(runCompress L.toPSS l₁).link …`，最后交给 `runPhaseRank_budget`；
* **`LSS.runPhase_cost`**：无剩余预算形 `≤ 2m₁ + 2m₂ + |V|·log₂|V|`；
* 非空实例（`Fin 2` 平坦双层态）：`flatLSS_phase`（空查找串 → 合并 `1 ↦ 0` → 查找 `0`）。

**边界（诚实）**：这是 `log₂` 秩账（单层路径压缩）在双层状态上的完整三段收支；
自建实现层的 `T(m,r) ≤ T(m, log₂ r) + O(m)` 递推迭代到 `log*` 的逐层 `idx`/`lev` 记账**未写**
（论文无并查集、无 `T(m,r)`，其线性经比较计数 + [PR02] 归约）；无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `f`-根在快捷层也是根（`LSS` 版装配）。 -/
theorem LSS.p_fix_of_f_root (L : LSS V) {a : V} (ha : L.f a = a) : L.p a = a :=
  Shortcut.p_fix_of_f_root L.hsc L.acf L.acp ha

/-- 合并后投影的 `p`。 -/
theorem LSS.link_toPSS_p (L : LSS V) (a b : V) (ha : L.f a = a) (hb : L.f b = b)
    (hab : a ≠ b) (hle : L.sz b ≤ L.sz a) (hcard : L.sz a + L.sz b ≤ Fintype.card V) :
    (L.link a b ha hb hab hle hcard).toPSS.p = linkP L.p a b := rfl

/-- 合并后投影的 `sz`。 -/
theorem LSS.link_toPSS_sz (L : LSS V) (a b : V) (ha : L.f a = a) (hb : L.f b = b)
    (hab : a ≠ b) (hle : L.sz b ≤ L.sz a) (hcard : L.sz a + L.sz b ≤ Fintype.card V) :
    (L.link a b ha hb hab hle hcard).toPSS.sz = sizeLink L.sz a b := rfl

/-- **`LSS` 上的三段总账**：查找串 ① – 合并 – 查找串 ②。 -/
theorem LSS.runPhase_budget (L : LSS V) (l1 l2 : List V) (a b : V)
    (ha : (L.runFind l1).f a = a) (hb : (L.runFind l1).f b = b) (hab : a ≠ b)
    (hle : (L.runFind l1).sz b ≤ (L.runFind l1).sz a)
    (hcard : (L.runFind l1).sz a + (L.runFind l1).sz b ≤ Fintype.card V) :
    L.costRun l1 + 1
        + ((L.runFind l1).link a b ha hb hab hle hcard).costRun l2
      ≤ 2 * l1.length + 2 * l2.length + rankBudget L.toPSS.p L.toPSS.sz := by
  have h1 := LSS.costRun_eq L l1
  have h2 := LSS.costRun_eq ((L.runFind l1).link a b ha hb hab hle hcard) l2
  obtain ⟨hP, hS⟩ := LSS.runFind_p_sz L l1
  have hap : (runCompress L.toPSS l1).p a = a := by
    rw [← hP]
    exact LSS.p_fix_of_f_root (L.runFind l1) ha
  have hbp : (runCompress L.toPSS l1).p b = b := by
    rw [← hP]
    exact LSS.p_fix_of_f_root (L.runFind l1) hb
  have hlep : (runCompress L.toPSS l1).sz b ≤ (runCompress L.toPSS l1).sz a := by
    rw [← hS]
    exact hle
  have hcardp : (runCompress L.toPSS l1).sz a + (runCompress L.toPSS l1).sz b
      ≤ Fintype.card V := by
    rw [← hS]
    exact hcard
  have hpEq :
      ((L.runFind l1).link a b ha hb hab hle hcard).toPSS.p
        = ((runCompress L.toPSS l1).link a b hap hbp hab hlep hcardp).p := by
    simp [LSS.toPSS_p, LSS.link_p, PSS.link, hP]
  have hc := costRun_congr_p hpEq l2
  rw [h1, h2, hc]
  exact runPhaseRank_budget L.toPSS l1 l2 a b hap hbp hab hlep hcardp

/-- **`LSS` 上的三段总账（无剩余预算形）**：`≤ 2m₁ + 2m₂ + |V|·log₂|V|`。 -/
theorem LSS.runPhase_cost (L : LSS V) (l1 l2 : List V) (a b : V)
    (ha : (L.runFind l1).f a = a) (hb : (L.runFind l1).f b = b) (hab : a ≠ b)
    (hle : (L.runFind l1).sz b ≤ (L.runFind l1).sz a)
    (hcard : (L.runFind l1).sz a + (L.runFind l1).sz b ≤ Fintype.card V) :
    L.costRun l1 + 1
        + ((L.runFind l1).link a b ha hb hab hle hcard).costRun l2
      ≤ 2 * l1.length + 2 * l2.length
        + Fintype.card V * Nat.log2 (Fintype.card V) := by
  have h := LSS.runPhase_budget L l1 l2 a b ha hb hab hle hcard
  have hcap := rankUsed_le_card L.toPSS.inv L.toPSS.ac
  unfold rankBudget at h
  omega

end Session

/-! ## 非空实例：`Fin 2` 双层平坦态上的三段总账 -/

namespace PhaseLSSDemo

open Session

/-- 空查找串 → 合并 `1 ↦ 0` → 查找 `0`：代价 `≤ 2·0 + 2·1 + 2`。 -/
theorem flatLSS_phase :
    LSSDemo.flatLSS.costRun [] + 1
        + ((LSSDemo.flatLSS.runFind []).link 0 1 rfl rfl
            (by decide) (by decide) (by decide)).costRun [0]
      ≤ 2 * ([] : List (Fin 2)).length + 2 * ([0] : List (Fin 2)).length
        + Fintype.card (Fin 2) * Nat.log2 (Fintype.card (Fin 2)) :=
  LSS.runPhase_cost LSSDemo.flatLSS [] [0] 0 1 rfl rfl (by decide) (by decide) (by decide)

end PhaseLSSDemo

end DLMST
