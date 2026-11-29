/-
# 轨迹层统一计数 `LTrace.effTotal`（第 418 批）

第 415 批在轨迹层数「根变更」（`LTrace.changes`），第 416 批在压缩串层数「有效压缩」
（`PSS.effCount`），第 417 批证了合并侧父秩不减。本批把三者焊到同一条轨迹上：

- **`LTrace.effTotal t v`**：轨迹 `t` 中 `v` 被**有效压缩**的总次数——查找步用第 416 批
  `PSS.effCount L.toPSS l v`（经第 404 批 `LSS.runFind_p_sz` 的模拟桥对齐），合并步不计
  （合并只迁根）。
- **`LTrace.effTotal_add_le`**：`c ≤ log₂ (L.sz (L.p v)) ⟹
  c + effTotal ≤ log₂ (末态 sz (p v)))`——父秩沿整条轨迹单调不减：查找步用第 416 批
  `PSS.effCount_add_le`（`runCompress` 与 `runFind` 的 `p`/`sz` 由 `runFind_p_sz` 对齐），
  合并步用第 417 批 `PSS.prk_link_ge`。
- **`LTrace.effTotal_le`**：`effTotal t v ≤ log₂ |V|`——初值用第 416 批 `PSS.prk_le_card`
  （初态）、末界用同一引理（末态）。
- 实例（`flatLSS`，`Fin 2` 平坦层）：`PSS.eff` 恒 0（根无链）、`flatFinds` 上
  `effTotal = 0`、总界成立。

**边界（诚实）**：这里只数了**有效压缩**；根变更 `changes`（415）与它尚无联合定理
（两者是不同事件：合并改根但不压缩）；Tarjan `idx` 层 α 核计（`O(m α)`）仍未写——
第 414 批已机检反驳两条自然猜想；无 RAM 计时；义务 4 不变。
-/

import DLMST.LinkRank
import DLMST.GradCount
import DLMST.LSSRun
import DLMST.TwoLayerSim

namespace DLMST.Session

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 单步查找后投影的 `p` 就是投影的全链压缩（`rfl` 归约）。 -/
theorem LSS.find_toPSS_p (L : LSS V) (x : V) :
    (L.find x).toPSS.p = (L.toPSS.compress x).p := by
  simp [LSS.toPSS, LSS.find, PSS.compress]

/-- 单步查找后投影的 `sz` 不动（压缩不改规模）。 -/
theorem LSS.find_toPSS_sz (L : LSS V) (x : V) :
    (L.find x).toPSS.sz = (L.toPSS.compress x).sz := by
  simp [LSS.toPSS, LSS.find, PSS.compress]

/-- 轨迹中 `v` 被有效压缩的总次数（查找步累加 `effCount`，合并步不计）。 -/
noncomputable def LTrace.effTotal : {L L' : LSS V} → LTrace L L' → V → ℕ
  | _, _, .nil _, _ => 0
  | _, _, .finds L l rest, v => PSS.effCount L.toPSS l v + LTrace.effTotal rest v
  | _, _, .links _ _ _ _ _ _ _ _ rest, v => LTrace.effTotal rest v

/-- **父秩沿轨迹单调不减**：`c + effTotal ≤ 末态秩`。 -/
theorem LTrace.effTotal_add_le {L L' : LSS V} (t : LTrace L L') (v : V) (c : ℕ)
    (hc : c ≤ Nat.log2 (L.sz (L.p v))) :
    c + t.effTotal v ≤ Nat.log2 (L'.sz (L'.p v)) := by
  induction t generalizing c with
  | nil L => simpa [LTrace.effTotal] using hc
  | finds L l rest ih =>
    have hmid : Nat.log2 ((runCompress L.toPSS l).sz ((runCompress L.toPSS l).p v))
        = Nat.log2 ((L.runFind l).sz ((L.runFind l).p v)) := by
      obtain ⟨hp, hs⟩ := LSS.runFind_p_sz L l
      rw [hp, hs]
    have hstep : c + PSS.effCount L.toPSS l v
        ≤ Nat.log2 ((L.runFind l).sz ((L.runFind l).p v)) := by
      have h := PSS.effCount_add_le L.toPSS l v c (by simpa [LSS.toPSS] using hc)
      rwa [hmid] at h
    have hrec := ih (Nat.log2 ((L.runFind l).sz ((L.runFind l).p v))) (le_refl _)
    simp only [LTrace.effTotal]
    omega
  | links L a b ha hb hab hle hcard rest ih =>
    have hap : L.p a = a := LSS.p_fix_of_f_root L ha
    have hbp : L.p b = b := LSS.p_fix_of_f_root L hb
    have hnd : Nat.log2 (L.sz (L.p v))
        ≤ Nat.log2 ((L.link a b ha hb hab hle hcard).sz
            ((L.link a b ha hb hab hle hcard).p v)) :=
      PSS.prk_link_ge L.toPSS a b hap hbp hab hle hcard v
    have hc' : c ≤ Nat.log2 ((L.link a b ha hb hab hle hcard).sz
        ((L.link a b ha hb hab hle hcard).p v)) := le_trans hc hnd
    have hrec := ih c hc'
    simpa only [LTrace.effTotal] using hrec

/-- **任意轨迹的有效压缩总次数 ≤ `log₂ |V|`**。 -/
theorem LTrace.effTotal_le {L L' : LSS V} (t : LTrace L L') (v : V) :
    t.effTotal v ≤ Nat.log2 (Fintype.card V) := by
  have h1 := t.effTotal_add_le v (Nat.log2 (L.sz (L.p v))) (le_refl _)
  have h2 := PSS.prk_le_card L'.toPSS v
  exact le_trans (Nat.le_add_left _ _) (le_trans h1 h2)

end DLMST.Session

/-! ## 非空实例：`flatLSS` 上的查找轨迹（平坦层，无有效压缩） -/

namespace DLMST.EffTraceDemo

open DLMST.Session

/-- 平坦层根 `0` 的链集为空（`dep 0 = 0`），故 `eff` 恒 0。 -/
theorem flat_eff_zero (v : Fin 2) : PSS.eff LSSDemo.flatLSS.toPSS 0 v = 0 := by
  unfold PSS.eff
  have hzero : dep LSSDemo.flatLSS.toPSS.p LSSDemo.flatLSS.toPSS.ac 0 = 0 := by
    apply dep_eq_zero_of_fix
    show LSSDemo.flatLSS.toPSS.p 0 = 0
    rfl
  have hmem : v ∉ chainSet LSSDemo.flatLSS.toPSS.p LSSDemo.flatLSS.toPSS.ac 0 := by
    intro h
    obtain ⟨k, hk, _⟩ := (mem_chainSet LSSDemo.flatLSS.toPSS.ac 0 v).mp h
    omega
  simp [hmem]

/-- 在平坦层对 `0` 查找一次的轨迹。 -/
noncomputable def flatFinds :
    LTrace LSSDemo.flatLSS (LSSDemo.flatLSS.runFind [0]) :=
  LTrace.finds LSSDemo.flatLSS [0] (LTrace.nil _)

theorem demo_flat_eff : flatFinds.effTotal 1 = 0 := by
  simp [flatFinds, LTrace.effTotal, PSS.effCount, flat_eff_zero]

theorem demo_flat_eff_le : flatFinds.effTotal 1 ≤ Nat.log2 (Fintype.card (Fin 2)) :=
  flatFinds.effTotal_le 1

end DLMST.EffTraceDemo
