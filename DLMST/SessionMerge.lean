import DLMST.SessionRun
import DLMST.UnionJump

/-!
# 第三百八十九批：边界 (i) 的会话侧——合并的精确势能增量（SessionMerge）

第 386 批的合并势能界是粗的（`Φ' ≤ Φ + |V|`）。本批给出**精确**的单步作用：
按大小合并时把根 `b` 挂到根 `a` 下，

* **`dep_linkP_eq_of_root`**：每个点 `v` 的深度变化恰是
  `dep' v = dep v + if rootO v = b then 1 else 0`——**恰是 `b` 分量内的点各 +1**；
* **`pot_linkP_eq_of_root`**：`Φ' = Φ + #{v : root v = b}`（`Finset.filter` 计数）；
* `PS.link_phi_eq_of_root`：会话状态上的同一等式。

这是把第 386 批的粗界 `Φ' ≤ Φ + |V|` 收紧到「被挂分量的顶点数」，也就是第 388 批
合并树里 `min (sz l) (sz r)` 那一项的会话对应物（合起来即 `Σ 增量 ≤ n·log n` 的
两个侧面）。

**边界（诚实）**：本批只给**单次合并**的精确增量；「会话运行轨迹 ↔ 合并计划树」的
整体翻译（每个时刻的父森林与计划树的 `parT` 一致，从而整个合并序列的 `Φ` 总增量
= `UPlan.jsum`）仍未写（约 200–300 行）。Tarjan 的 `α` 折算（边界 (ii)）未动。
义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **合并的精确单点作用**：把根 `b` 挂到根 `a` 下，则 `v` 的深度恰在
`rootO v = b`（即 `v` 属于 `b` 的分量）时 +1，其余不变。 -/
theorem dep_linkP_eq_of_root {p : V → V} (hac : OrbitAcyclic p) {a b : V} (ha : p a = a)
    (hb : p b = b) (hab : a ≠ b) (v : V) :
    dep (linkP p a b) (linkAcyclic (a := a) (b := b) hac ha hab) v
      = dep p hac v + if rootO p hac v = b then 1 else 0 := by
  have hac' : OrbitAcyclic (linkP p a b) := linkAcyclic (a := a) (b := b) hac ha hab
  by_cases hroot : rootO p hac v = b
  · rw [ite_eq_left hroot]
    have hle := dep_linkP_le hac ha hab v
    have hnonfix : ∀ j, j ≤ dep p hac v →
        linkP p a b (orbit (linkP p a b) j v) ≠ orbit (linkP p a b) j v := by
      intro j hj
      have hnohitj : ∀ i, i < j → orbit p i v ≠ b := by
        intro i hi hbeq
        exact dep_min hac v (lt_of_lt_of_le hi hj) (by rw [hbeq, hb])
      rw [orbit_link_shadow (p := p) (a := a) (b := b) v j hnohitj]
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · rw [linkP_of_ne (x := orbit p j v) (fun hbeq => dep_min hac v hlt (by rw [hbeq, hb]))]
        exact dep_min hac v hlt
      · rw [heq]
        have hrb : orbit p (dep p hac v) v = b := by rw [← hroot]; rfl
        rw [hrb, linkP_b]
        exact hab
    have hlow : dep p hac v + 1 ≤ dep (linkP p a b) hac' v := by
      by_contra hcon
      push Not at hcon
      exact hnonfix (dep (linkP p a b) hac' v) (Nat.lt_succ_iff.mp hcon) (dep_fix hac' v)
    omega
  · rw [ite_eq_right hroot]
    have hnohit : ∀ j, orbit p j v ≠ b := by
      intro j hj
      have hbr : b = rootO p hac v :=
        fix_unique_orbit (p := p) (y := v) (z₁ := b) (z₂ := rootO p hac v)
          (k := j) (j := dep p hac v) hj hb rfl (rootO_fix hac v)
      exact hroot hbr.symm
    have hshadow : ∀ j, orbit (linkP p a b) j v = orbit p j v := by
      intro j
      exact orbit_link_shadow (p := p) (a := a) (b := b) v j (fun i _ => hnohit i)
    have hupper : dep (linkP p a b) hac' v ≤ dep p hac v := by
      apply dep_le_of_root hac'
      rw [hshadow (dep p hac v), orbit_eq_rootO (p := p) hac (x := v) le_rfl]
      show linkP p a b (rootO p hac v) = rootO p hac v
      rw [linkP_of_ne (x := rootO p hac v) (fun he => hroot he)]
      exact rootO_fix hac v
    have hlower : dep p hac v ≤ dep (linkP p a b) hac' v := by
      by_contra hcon
      push Not at hcon
      have hnon : ∀ j, j < dep p hac v →
          linkP p a b (orbit (linkP p a b) j v) ≠ orbit (linkP p a b) j v := by
        intro j hj
        rw [hshadow j, linkP_of_ne (x := orbit p j v) (hnohit j)]
        exact dep_min hac v hj
      exact hnon (dep (linkP p a b) hac' v) hcon (dep_fix hac' v)
    omega

/-- **合并的精确势能增量**：`Φ' = Φ + #{v : root v = b}`。 -/
theorem pot_linkP_eq_of_root {p : V → V} (hac : OrbitAcyclic p) {a b : V} (ha : p a = a)
    (hb : p b = b) (hab : a ≠ b) :
    (∑ v, dep (linkP p a b) (linkAcyclic (a := a) (b := b) hac ha hab) v)
      = (∑ v, dep p hac v) + (Finset.univ.filter (fun v => rootO p hac v = b)).card := by
  classical
  calc (∑ v, dep (linkP p a b) (linkAcyclic (a := a) (b := b) hac ha hab) v)
      = ∑ v, (dep p hac v + if rootO p hac v = b then 1 else 0) :=
        Finset.sum_congr rfl (fun v _ => dep_linkP_eq_of_root hac ha hb hab v)
    _ = (∑ v, dep p hac v) + ∑ v, (if rootO p hac v = b then 1 else 0) :=
        Finset.sum_add_distrib
    _ = (∑ v, dep p hac v) + (Finset.univ.filter (fun v => rootO p hac v = b)).card := by
        rw [Finset.card_filter]

/-- 会话状态上的合并精确增量。 -/
theorem PS.link_phi_eq_of_root (S : PS V) (a b : V) (ha : S.p a = a) (hb : S.p b = b)
    (hab : a ≠ b) :
    (S.link a b ha hab).phi
      = S.phi + (Finset.univ.filter (fun v => rootO S.p S.ac v = b)).card :=
  pot_linkP_eq_of_root S.ac ha hb hab

end Session

/-! ## 非空实例：`Fin 2` 上把 `1` 挂到 `0` 下（恒等父函数） -/

namespace SessionMergeDemo

open Session

/-- 恒等父函数无环。 -/
theorem idAcyclic : OrbitAcyclic (fun x : Fin 2 => x) := by
  intro x k _ _
  rfl

/-- 挂接后仍无环。 -/
theorem idLinkedAcyclic : OrbitAcyclic (linkP (fun x : Fin 2 => x) 0 1) :=
  linkAcyclic (p := fun x : Fin 2 => x) (a := 0) (b := 1) idAcyclic rfl (by decide)

/-- 非空实例：深度增量的精确式（作用于具体状态）。 -/
theorem demo_inc :
    dep (linkP (fun x : Fin 2 => x) 0 1) idLinkedAcyclic 1
      = dep (fun x : Fin 2 => x) idAcyclic 1
        + if rootO (fun x : Fin 2 => x) idAcyclic 1 = 1 then 1 else 0 :=
  dep_linkP_eq_of_root (p := fun x : Fin 2 => x) (a := 0) (b := 1)
    idAcyclic rfl rfl (by decide) 1

/-- 非空实例：势能精确增量（作用于具体状态）。 -/
theorem demo_pot :
    (∑ v : Fin 2, dep (linkP (fun x : Fin 2 => x) 0 1) idLinkedAcyclic v)
      = (∑ v : Fin 2, dep (fun x : Fin 2 => x) idAcyclic v)
        + (Finset.univ.filter (fun v => rootO (fun x : Fin 2 => x) idAcyclic v = 1)).card :=
  pot_linkP_eq_of_root (p := fun x : Fin 2 => x) (a := 0) (b := 1)
    idAcyclic rfl rfl (by decide)

end SessionMergeDemo

end DLMST
