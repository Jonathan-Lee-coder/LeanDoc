import DLMST.RootStable
import DLMST.TwoLayerSim

/-!
# 第四百一十三批：合并侧的根迁移公式（MergeRoot）

第 412 批证了「查找不动根」；互补的一半是**合并如何移动根**。本批机检会话层的
合并侧公式：`a`、`b` 都是根（`p a = a`、`p b = b`）、`a ≠ b`，把 `b` 挂到 `a`
（`linkP p a b`，即 `p' b = a`、其余不动）。则对任意 `v`：

**`rootO (linkP p a b) v = if rootO p v = b then a else rootO p v`**

即**根为 `b` 的点迁到 `a`，其余点的根不变**。证明走「轨道影子」
（`orbit_link_shadow`：不碰 `b` 的轨道照旧）＋「同一出发点两个不动点相等」
（`fix_unique_orbit`）：

* 根是 `b` 时，`dep` 步以内轨道不碰 `b`（否则 `dep` 不最小：`b` 是不动点，
  用 `dep_min`），影子走 `dep` 步到 `b`，再一步 `linkP b = a`，而 `a` 是
  `linkP`-不动点——`a` 与 `rootO` 经 `fix_unique_orbit` 相等；
* 根不是 `b` 时，`p`-轨道全程不碰 `b`（碰了则根为 `b`：前段用 `dep` 最小性、
  后段用轨道停根），影子走满 `dep` 步到原根 `r ≠ b`，`r` 也是 `linkP`-不动点——
  经 `fix_unique_orbit` 与 `rootO` 相等。

推论：**`rootO_linkP_a`**（`v = a` 留 `a`）、**`rootO_linkP_b`**（`v = b` 迁 `a`）；
`LSS` 层：**`LSS.link_rootO`**（`f`-根经 `LSS.p_fix_of_f_root` 转成 `p`-根，
两个无环性证明经第 404 批 `rootO_congr` 桥接）、
**`LSS.link_find_rootO`**（合并后再查找，迁移后的根不变——用第 412 批 `find_rootO`）。

非空实例：`Fin 2` 平坦层 `flat_link_root`／`flat_link_find_root`（`1` 的根迁到 `0`）；
`Fin 3` 链 `0↦0, 1↦1, 2↦1` 上 `demo_link_root_two`（非根点 `2` 的根 `1` 迁到 `0`）。

**边界（诚实）**：这是**单次合并**的根迁移（静态公式）。「压缩目标的树大小沿
运行逐次翻倍」的**跨时间计数**（需要合并历史的规模链）与 Tarjan `idx` 核计
（`O(m α)`，递推本体）仍未写；无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. 单次合并的根迁移 -/

/-- **合并侧根迁移**：`a`、`b` 为根、`a ≠ b` 时，`linkP p a b` 把根为 `b` 的点
迁到 `a`，其余点的根不变。 -/
theorem rootO_linkP {p : V → V} (hac : OrbitAcyclic p) {a b : V}
    (ha : p a = a) (hb : p b = b) (hab : a ≠ b) (v : V) :
    rootO (linkP p a b) (linkAcyclic hac ha hab) v
      = if rootO p hac v = b then a else rootO p hac v := by
  have hfixA : linkP p a b a = a := by rw [linkP_of_ne (x := a) hab, ha]
  by_cases hvb : rootO p hac v = b
  · -- 根为 `b`：影子走到 `b`，再一步到 `a`
    have horb : orbit p (dep p hac v) v = b := hvb
    have havoid : ∀ i, i < dep p hac v → orbit p i v ≠ b := by
      intro i hi heq
      have hfix : p (orbit p i v) = orbit p i v := by rw [heq, hb]
      exact dep_min hac v hi hfix
    have hshadow := orbit_link_shadow (a := a) (b := b) v (dep p hac v) havoid
    have hstep : orbit (linkP p a b) (dep p hac v + 1) v = a := by
      rw [orbit_succ, hshadow, horb, linkP_b]
    have h := fix_unique_orbit (p := linkP p a b) (y := v)
      (k := dep p hac v + 1)
      (j := dep (linkP p a b) (linkAcyclic hac ha hab) v)
      hstep hfixA rfl (rootO_fix (linkAcyclic hac ha hab) v)
    rw [if_pos hvb]
    exact h.symm
  · -- 根不是 `b`：轨道全程不碰 `b`，原根不动
    rw [if_neg hvb]
    have havoid : ∀ i, orbit p i v ≠ b := by
      intro i heq
      rcases Nat.le_total i (dep p hac v) with hile | hge
      · have hdep : orbit p (dep p hac v) v
            = orbit p (dep p hac v - i) (orbit p i v) := by
          conv_lhs => rw [← Nat.add_sub_of_le hile]
          rw [orbit_add]
        rw [heq, orbit_of_fix p hb] at hdep
        exact hvb hdep
      · have hstab : orbit p i v = rootO p hac v := orbit_eq_rootO hac hge
        exact hvb (hstab.symm.trans heq)
    have hfixr : linkP p a b (rootO p hac v) = rootO p hac v := by
      rw [linkP_of_ne (x := rootO p hac v) hvb, rootO_fix hac v]
    have hshadow := orbit_link_shadow (a := a) (b := b) v (dep p hac v)
      (fun i _ => havoid i)
    have hpt : orbit (linkP p a b) (dep p hac v) v = rootO p hac v := by
      rw [hshadow]
      rfl
    have h := fix_unique_orbit (p := linkP p a b) (y := v)
      (k := dep p hac v)
      (j := dep (linkP p a b) (linkAcyclic hac ha hab) v)
      hpt hfixr rfl (rootO_fix (linkAcyclic hac ha hab) v)
    exact h.symm

/-- 合并后 `a` 的根仍是 `a`。 -/
theorem rootO_linkP_a {p : V → V} (hac : OrbitAcyclic p) {a b : V}
    (ha : p a = a) (hb : p b = b) (hab : a ≠ b) :
    rootO (linkP p a b) (linkAcyclic hac ha hab) a = a := by
  rw [rootO_linkP hac ha hb hab a, rootO_of_fix hac ha, if_neg hab]

/-- 合并后 `b` 的根迁到 `a`。 -/
theorem rootO_linkP_b {p : V → V} (hac : OrbitAcyclic p) {a b : V}
    (ha : p a = a) (hb : p b = b) (hab : a ≠ b) :
    rootO (linkP p a b) (linkAcyclic hac ha hab) b = a := by
  rw [rootO_linkP hac ha hb hab b, rootO_of_fix hac hb, if_pos rfl]

/-! ### 2. `LSS` 层 -/

/-- 双层状态一次合并后的根迁移（`f`-根转 `p`-根；无环性证明经 `rootO_congr` 桥接）。 -/
theorem LSS.link_rootO (L : LSS V) (a b : V) (ha : L.f a = a) (hb : L.f b = b)
    (hab : a ≠ b) (hle : L.sz b ≤ L.sz a) (hcard : L.sz a + L.sz b ≤ Fintype.card V)
    (v : V) :
    rootO (L.link a b ha hb hab hle hcard).p (L.link a b ha hb hab hle hcard).acp v
      = if rootO L.p L.acp v = b then a else rootO L.p L.acp v := by
  change rootO (linkP L.p a b) (L.link a b ha hb hab hle hcard).acp v
      = if rootO L.p L.acp v = b then a else rootO L.p L.acp v
  rw [rootO_congr (p := linkP L.p a b) ((L.link a b ha hb hab hle hcard).acp)
    (linkAcyclic L.acp (LSS.p_fix_of_f_root L ha) hab) v]
  exact rootO_linkP L.acp (LSS.p_fix_of_f_root L ha) (LSS.p_fix_of_f_root L hb) hab v

/-- 合并后再查找，迁移后的根不变。 -/
theorem LSS.link_find_rootO (L : LSS V) (a b : V) (ha : L.f a = a) (hb : L.f b = b)
    (hab : a ≠ b) (hle : L.sz b ≤ L.sz a) (hcard : L.sz a + L.sz b ≤ Fintype.card V)
    (x v : V) :
    rootO ((L.link a b ha hb hab hle hcard).find x).p
        ((L.link a b ha hb hab hle hcard).find x).acp v
      = if rootO L.p L.acp v = b then a else rootO L.p L.acp v := by
  rw [LSS.find_rootO (L.link a b ha hb hab hle hcard) x v]
  exact LSS.link_rootO L a b ha hb hab hle hcard v

end Session

/-! ## 非空实例 -/

namespace MergeRootDemo

open Session

/-- 平坦层上每点的根就是自身。 -/
theorem flat_rootO_all (v : Fin 2) :
    rootO LSSDemo.flatLSS.p LSSDemo.flatLSS.acp v = v :=
  rootO_of_fix (x := v) LSSDemo.flatLSS.acp rfl

/-- 平坦层合并 `1 ↦ 0` 后，两个点的根都变成 `0`。 -/
theorem flat_link_root (v : Fin 2) :
    rootO (LSSDemo.flatLSS.link 0 1 rfl rfl (by decide) (by decide) (by decide)).p
        (LSSDemo.flatLSS.link 0 1 rfl rfl (by decide) (by decide) (by decide)).acp v = 0 := by
  rw [LSS.link_rootO LSSDemo.flatLSS 0 1 rfl rfl (by decide) (by decide) (by decide),
    flat_rootO_all v]
  fin_cases v
  · change (if (0 : Fin 2) = 1 then 0 else 0) = 0
    rw [if_neg (by decide)]
  · change (if (1 : Fin 2) = 1 then 0 else 1) = 0
    rw [if_pos rfl]

/-- 平坦层合并后再查找，根仍是 `0`。 -/
theorem flat_link_find_root (x v : Fin 2) :
    rootO ((LSSDemo.flatLSS.link 0 1 rfl rfl (by decide) (by decide) (by decide)).find x).p
        ((LSSDemo.flatLSS.link 0 1 rfl rfl (by decide) (by decide) (by decide)).find x).acp v
      = 0 := by
  rw [LSS.link_find_rootO LSSDemo.flatLSS 0 1 rfl rfl (by decide) (by decide) (by decide),
    flat_rootO_all v]
  fin_cases v
  · change (if (0 : Fin 2) = 1 then 0 else 0) = 0
    rw [if_neg (by decide)]
  · change (if (1 : Fin 2) = 1 then 0 else 1) = 0
    rw [if_pos rfl]

/-- 链 `0↦0, 1↦1, 2↦1`。 -/
def demoP3 : Fin 3 → Fin 3 := fun z => if z = 2 then 1 else z

theorem demoP3_fix0 : demoP3 0 = 0 := by decide

theorem demoP3_fix1 : demoP3 1 = 1 := by decide

theorem demoP3_two : demoP3 2 = 1 := by decide

/-- 链 `2 → 1 → 1` 无环。 -/
theorem demoP3_acyclic : OrbitAcyclic demoP3 := by
  intro x k hk heq
  by_cases hx : x = 2
  · subst hx
    cases k with
    | zero => omega
    | succ k =>
      have h2 : ∀ j, orbit demoP3 (Nat.succ j) (2 : Fin 3) = 1 := by
        intro j
        induction j with
        | zero => exact demoP3_two
        | succ j ih =>
          show orbit demoP3 (Nat.succ (Nat.succ j)) (2 : Fin 3) = 1
          rw [orbit_succ, ih, demoP3_fix1]
      have heq2 : orbit demoP3 (Nat.succ k) (2 : Fin 3) = 2 := heq
      rw [h2 k] at heq2
      exact heq2
  · have hx' : demoP3 x = x := by simp only [demoP3, if_neg hx]
    exact hx'

/-- 链上 `2` 的根是 `1`。 -/
theorem demo_rootO_two : rootO demoP3 demoP3_acyclic (2 : Fin 3) = 1 := by
  have h := fix_unique_orbit (p := demoP3) (y := (2 : Fin 3))
    (k := 1) (j := dep demoP3 demoP3_acyclic (2 : Fin 3))
    (by rw [orbit_one]; exact demoP3_two) demoP3_fix1 rfl
    (rootO_fix demoP3_acyclic (2 : Fin 3))
  exact h.symm

/-- 合并 `1 ↦ 0` 后，非根点 `2`（原根 `1`）迁到 `0`。 -/
theorem demo_link_root_two :
    rootO (linkP demoP3 0 1) (linkAcyclic demoP3_acyclic demoP3_fix0 (by decide))
        (2 : Fin 3) = 0 := by
  rw [rootO_linkP demoP3_acyclic demoP3_fix0 demoP3_fix1 (by decide) (2 : Fin 3),
    demo_rootO_two, if_pos rfl]

/-- 合并 `1 ↦ 0` 后，`0` 的根仍是 `0`。 -/
theorem demo_link_root_zero :
    rootO (linkP demoP3 0 1) (linkAcyclic demoP3_acyclic demoP3_fix0 (by decide))
        (0 : Fin 3) = 0 :=
  rootO_linkP_a demoP3_acyclic demoP3_fix0 demoP3_fix1 (by decide)

end MergeRootDemo

end DLMST
