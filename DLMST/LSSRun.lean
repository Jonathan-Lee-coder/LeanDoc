import DLMST.PhaseLSS

/-!
# 第四百零六批：任意操作串的总账（LSSRun）

第 404/405 批只结了「一条查找串」与「查找–合并–查找」两段的账。真实的并查集运行
是**任意交错**的查找与合并。本批把账本提升到任意轨迹：

* **`LSS.runFind_budget`**：`L.costRun l + 预算(L.runFind l) ≤ 2|l| + 预算(L)`
  （第 404 批 `runFind_p_sz` 把投影的 `p`/`sz` 对齐后直接用 `run_budget`）；
* **`LSS.link_budget`**：`1 + 预算(L.link a b …) ≤ 预算(L)`
  （`f`-根转 `p`-根（`p_fix_of_f_root`）后交给第 401 批 `link_rankBudget_decr`）；
* **`LTrace`**：状态间轨迹的类型——空、查找串、合并、接连（索引族，依赖每一步的状态）；
  `LTrace.cost`（累计实测代价）与 `LTrace.len`（累计「`2m` 配额」：查找串计 `|l|`、
  合并计 1）；
* **`LTrace.cost_budget`**：**`cost + 末预算 ≤ 2·len + 初预算`**（对轨迹归纳，
  查找步与合并步分别用上面两条预算引理）；
* **`LTrace.cost_le`**：**`cost ≤ 2·len + |V|·log₂|V|`**——任意交错运行的最后一笔账。

**边界（诚实）**：这是 `log₂` 秩账（路径压缩单用）在双层模型上的**任意轨迹**形式；
自建实现层的 `T(m,r) ≤ T(m, log₂ r) + O(m)` 递推（论文无并查集、无该递推；论文的比较计数
递推是单参数 `T(m) = T(m/2) + O(m)`）迭代到 `log*`／Tarjan `idx` 逐层充电**未写**
（第 400 批已机检排除两条自然猜想）；无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 一条查找串的预算账：`cost + 末预算 ≤ 2|l| + 初预算`。 -/
theorem LSS.runFind_budget (L : LSS V) (l : List V) :
    L.costRun l + rankBudget (L.runFind l).toPSS.p (L.runFind l).toPSS.sz
      ≤ 2 * l.length + rankBudget L.toPSS.p L.toPSS.sz := by
  rw [LSS.costRun_eq L l]
  obtain ⟨hP, hS⟩ := LSS.runFind_p_sz L l
  have hb : rankBudget (L.runFind l).toPSS.p (L.runFind l).toPSS.sz
      = rankBudget (runCompress L.toPSS l).p (runCompress L.toPSS l).sz := by
    rw [LSS.toPSS_p, LSS.toPSS_sz, hP, hS]
  rw [hb]
  have hr := run_budget L.toPSS l
  omega

/-- 合并步的预算账：`1 + 末预算 ≤ 初预算`。 -/
theorem LSS.link_budget (L : LSS V) (a b : V) (ha : L.f a = a) (hb : L.f b = b)
    (hab : a ≠ b) (hle : L.sz b ≤ L.sz a) (hcard : L.sz a + L.sz b ≤ Fintype.card V) :
    1 + rankBudget (L.link a b ha hb hab hle hcard).toPSS.p
          (L.link a b ha hb hab hle hcard).toPSS.sz
      ≤ rankBudget L.toPSS.p L.toPSS.sz := by
  have hap : L.p a = a := LSS.p_fix_of_f_root L ha
  have hbp : L.p b = b := LSS.p_fix_of_f_root L hb
  have hb1 : rankBudget (L.link a b ha hb hab hle hcard).toPSS.p
        (L.link a b ha hb hab hle hcard).toPSS.sz
      = rankBudget (linkP L.p a b) (sizeLink L.sz a b) := by
    rw [LSS.toPSS_p, LSS.toPSS_sz, LSS.link_p, LSS.link_sz]
  rw [hb1]
  exact link_rankBudget_decr L.toPSS.inv L.toPSS.ac hap hbp hab hle hcard

/-- 任意操作轨迹（依赖每一步的状态）。 -/
inductive LTrace : LSS V → LSS V → Type _
  | nil (L : LSS V) : LTrace L L
  | finds (L : LSS V) (l : List V) {L' : LSS V} (rest : LTrace (L.runFind l) L') :
      LTrace L L'
  | links (L : LSS V) (a b : V) (ha : L.f a = a) (hb : L.f b = b) (hab : a ≠ b)
      (hle : L.sz b ≤ L.sz a) (hcard : L.sz a + L.sz b ≤ Fintype.card V)
      {L' : LSS V} (rest : LTrace (L.link a b ha hb hab hle hcard) L') :
      LTrace L L'

/-- 轨迹的实测代价。 -/
noncomputable def LTrace.cost : {L L' : LSS V} → LTrace L L' → ℕ
  | _, _, .nil _ => 0
  | _, _, .finds L l rest => L.costRun l + LTrace.cost rest
  | _, _, .links _ _ _ _ _ _ _ _ rest => 1 + LTrace.cost rest

/-- 轨迹的「`2m` 配额」：查找串计 `|l|`、合并计 1。 -/
noncomputable def LTrace.len : {L L' : LSS V} → LTrace L L' → ℕ
  | _, _, .nil _ => 0
  | _, _, .finds _ l rest => l.length + LTrace.len rest
  | _, _, .links _ _ _ _ _ _ _ _ rest => 1 + LTrace.len rest

/-- **轨迹预算账**：`cost + 末预算 ≤ 2·len + 初预算`。 -/
theorem LTrace.cost_budget {L L' : LSS V} (t : LTrace L L') :
    t.cost + rankBudget L'.toPSS.p L'.toPSS.sz
      ≤ 2 * t.len + rankBudget L.toPSS.p L.toPSS.sz := by
  induction t with
  | nil L => simp [LTrace.cost, LTrace.len]
  | finds L l rest ih =>
    simp only [LTrace.cost, LTrace.len]
    have hstep := LSS.runFind_budget L l
    omega
  | links L a b ha hb hab hle hcard rest ih =>
    simp only [LTrace.cost, LTrace.len]
    have hstep := LSS.link_budget L a b ha hb hab hle hcard
    omega

/-- **任意轨迹总账**：`cost ≤ 2·len + |V|·log₂|V|`。 -/
theorem LTrace.cost_le {L L' : LSS V} (t : LTrace L L') :
    t.cost ≤ 2 * t.len + Fintype.card V * Nat.log2 (Fintype.card V) := by
  have h := t.cost_budget
  have hcap := rankUsed_le_card L.toPSS.inv L.toPSS.ac
  unfold rankBudget at h
  omega

end Session

/-! ## 非空实例：`Fin 2` 平坦双层态上的轨迹 -/

namespace LSSRunDemo

open Session

/-- 平坦态的 `f`-根：`0`。 -/
theorem flat_root0 : LSSDemo.flatLSS.f 0 = 0 := by
  simp [LSSDemo.flatLSS, SizeLevDemo.flatP]

/-- 平坦态的 `f`-根：`1`。 -/
theorem flat_root1 : LSSDemo.flatLSS.f 1 = 1 := by
  simp [LSSDemo.flatLSS, SizeLevDemo.flatP]

/-- 合并的两个根相异。 -/
theorem flat_ne : (0 : Fin 2) ≠ 1 := by decide

/-- 按大小合并的尺寸条件。 -/
theorem flat_le : LSSDemo.flatLSS.sz 1 ≤ LSSDemo.flatLSS.sz 0 := by decide

/-- 按大小合并的合计条件。 -/
theorem flat_card :
    LSSDemo.flatLSS.sz 0 + LSSDemo.flatLSS.sz 1 ≤ Fintype.card (Fin 2) := by decide

/-- 合并 `1 ↦ 0` → 查找 `0` 的轨迹。 -/
noncomputable def demoTrace :
    LTrace LSSDemo.flatLSS
      ((LSSDemo.flatLSS.link 0 1 flat_root0 flat_root1 flat_ne flat_le flat_card).runFind [0]) :=
  .links LSSDemo.flatLSS 0 1 flat_root0 flat_root1 flat_ne flat_le flat_card
    (.finds (LSSDemo.flatLSS.link 0 1 flat_root0 flat_root1 flat_ne flat_le flat_card) [0]
      (.nil _))

/-- 合并后 `0` 仍是（快捷层）根。 -/
theorem flatLinked_p0 :
    (LSSDemo.flatLSS.link 0 1 flat_root0 flat_root1 flat_ne flat_le flat_card).p 0 = 0 := by
  rw [LSS.link_p]
  rw [linkP_of_ne (x := (0 : Fin 2)) (b := (1 : Fin 2)) (by decide)]
  rfl

/-- 合并后查找根 `0` 花 1 次测试。 -/
theorem flatLinked_cost0 :
    LSS.costFind
      (LSSDemo.flatLSS.link 0 1 flat_root0 flat_root1 flat_ne flat_le flat_card) 0 = 1 := by
  show dep (LSSDemo.flatLSS.link 0 1 flat_root0 flat_root1 flat_ne flat_le flat_card).p
      (LSSDemo.flatLSS.link 0 1 flat_root0 flat_root1 flat_ne flat_le flat_card).acp 0 + 1 = 1
  rw [dep_eq_zero_of_fix
    (LSSDemo.flatLSS.link 0 1 flat_root0 flat_root1 flat_ne flat_le flat_card).acp
    flatLinked_p0]

/-- 轨迹的实测代价为 2（一次合并 + 一次查找；查找根花 1 次测试）。 -/
theorem demo_cost : demoTrace.cost = 2 := by
  simp [demoTrace, LTrace.cost, LSS.costRun, flatLinked_cost0]

/-- 轨迹配额为 2（合并 1 + 查找串 `[0]` 的 1）。 -/
theorem demo_len : demoTrace.len = 2 := by
  simp [demoTrace, LTrace.len]

/-- 轨迹总账（`≤ 2·2 + 2`）。 -/
theorem demo_ledger :
    demoTrace.cost ≤ 2 * demoTrace.len + Fintype.card (Fin 2) * Nat.log2 (Fintype.card (Fin 2)) :=
  demoTrace.cost_le

end LSSRunDemo

end DLMST
