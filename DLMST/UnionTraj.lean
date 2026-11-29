import DLMST.UnionJump
import DLMST.SessionRun
import DLMST.DisjPlan

/-!
# 第三百九十二批：边界 (i) 的运行轨迹桥——合并树 ↔ 会话父森林的势能（UnionTraj）

第 388 批在**合并树模型**上证明了「合并总增量 ≤ `n·log₂ n`」（`jsum_le`），但当时
留下的一层是：合并树的 `jsum` 与会话层父森林的势能 `Φ = Σ dep` 之间的**轨迹翻译**
（每个时刻的父森林与计划树一致）。本批把它证死：

* `UBS.T.rootT`（分量根 = 最右叶）、`leavesT_rootT`、`rootT_memT`；
* 复用第 383 批的 **`parOf t`**（合并树 ↔ 父指针函数），在其上补互异版结构引理：
  `parOf_of_memT_false`（树外点不动）、`parOf_mem`（成员封闭）、
  `parOf_rootT_nodup`（根是不动点）、**`parOf_fix_iff`**（叶子互异时
  `parOf t v = v ↔ v = rootT t`）；
* `dep_eq_zero_iff`（`dep t v = 0 ↔ v = rootT t`）；
* **`orbit_dep_eq_and_ne`**：`orbit (parOf t) (dep t v) v = rootT t`，且更早的轨道
  （`< dep t v`）都不在根上——这是「首次不动点」的最小性，用一致段引理 + 归纳证；
* `orbit_mem`（轨道不出叶子集）；
* **`parOf_acyclic`**：叶子互异 ⟹ `parOf t` 无环（用「轨道必落到根」+ 周期性证）；
* **`dep_parOf_eq`**：`Session.dep (parOf t) v = dep t v`——会话深度 = 树上跳数；
* `dep_lt_sz`、`dep_le_card`（深度 < 规模 ≤ `|V|`）；
* **`pot_parOf_eq`**：`Φ(parOf t) = Σ_v dep (parOf t) v = jsum t`（`Bal` + 叶子互异）；
* **`pot_parOf_le`**：`Φ ≤ sz t · log₂ (sz t)`（接 `jsum_le`）；
* 计划层：`UPlan.leavesT_tree_nodup`、**`UPlan.pot_tree_le`**（任何叶子互异的计划，
  其树对应的父森林势能 ≤ `size · log₂ size`）与 `p4` 实例（势能恰为 `4`）。

* **运行层（动态）**：`UPlan.runPlan`——从恒等父函数出发、按计划顺序执行
  `Session.linkP`（挂接方向与 `merge` 的按大小选择一致）；`UBS.T.memT_merge`
  （`memT` 穿过合并）；**`runPlan_agree`**（`f` 在叶上恒等 ⟹ 合并完成后
  `runPlan f p` 在叶上与 `parOf (tree p)` 一致、叶外仍是 `f`）；**`runPlan_id_eq`**
  （`runPlan id p = parOf (tree p)`）——「按计划跑并」与「计划树的父森林」逐点一致。

**意义（诚实）**：这把「`Σ` 合并增量 ≤ `n log n`」从**静态树**搬到**可达的父森林**：
静态侧 `Φ(parOf t) = jsum t ≤ n log₂ n`，动态侧 `runPlan` 恰把这些挂接一次一次执行出来。
边界 (i) 的运行轨迹一层由此闭合。**边界 (ii)（Tarjan 的 α 折算）仍是单独的一层**；
义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace UBS

namespace T

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical

/-- `memT` 穿过一次合并。 -/
theorem memT_merge (t₁ t₂ : T V) (v : V) :
    memT (merge t₁ t₂) v = (memT t₁ v || memT t₂ v) := by
  unfold merge
  split
  · rfl
  · exact Bool.or_comm _ _

/-! ## 分量根（复用 `FindTree` 的 `rootT`） -/

/-- `node` 的根是右孩子的根。 -/

theorem rootT_node (l r : T V) : rootT (node l r) = rootT r := rfl

/-- 根在自己的叶子表里。 -/
theorem leavesT_rootT : ∀ t : T V, rootT t ∈ leavesT t
  | leaf v => List.mem_singleton_self v
  | node l r => List.mem_append_right _ (leavesT_rootT r)

/-- 成员 ⟹ `memT = true`。 -/
theorem memT_true_of_mem {t : T V} {v : V} (h : v ∈ leavesT t) : memT t v = true :=
  (memT_leavesT_iff t v).mpr h

/-- 非成员 ⟹ `memT = false`。 -/
theorem memT_false_of_not_mem {t : T V} {v : V} (h : v ∉ leavesT t) : memT t v = false := by
  cases hh : memT t v with
  | false => rfl
  | true => exact absurd ((memT_leavesT_iff t v).mp hh) h

/-- `b = false` ⟹ 条件 `b = true` 不成立。 -/
theorem not_true_of_false {b : Bool} (h : b = false) : ¬ (b = true) := by
  rw [h]
  simp

/-! ## 树上的父指针函数 `parOf` -/

/-- 树外点不动。 -/
theorem parOf_of_memT_false : ∀ (t : T V) {v : V}, memT t v = false → parOf t v = v
  | leaf _, v, _ => rfl
  | node l r, v, h => by
    have h' : memT l v = false ∧ memT r v = false := by
      simpa only [memT, Bool.or_eq_false_iff] using h
    show (if memT l v then (if v = rootT l then rootT r else parOf l v) else parOf r v) = v
    rw [ite_eq_right (not_true_of_false h'.1)]
    exact parOf_of_memT_false r h'.2

/-- 成员封闭：成员在树上的父仍在叶子表里。 -/
theorem parOf_mem : ∀ (t : T V) {v : V}, (leavesT t).Nodup → v ∈ leavesT t →
    parOf t v ∈ leavesT t
  | leaf w, v, _, hv => by
    have hvw : v = w := List.mem_singleton.mp (by simpa [leavesT] using hv)
    rw [hvw]
    exact List.mem_singleton_self w
  | node l r, v, hnd, hv => by
    obtain ⟨hndl, hndr, hdisj⟩ := List.nodup_append.mp hnd
    by_cases hm : memT l v = true
    · have hvl : v ∈ leavesT l := (memT_leavesT_iff l v).mp hm
      show (if memT l v then (if v = rootT l then rootT r else parOf l v) else parOf r v)
        ∈ leavesT l ++ leavesT r
      rw [ite_eq_left hm]
      by_cases hr : v = rootT l
      · rw [ite_eq_left hr]
        exact List.mem_append_right _ (leavesT_rootT r)
      · rw [ite_eq_right hr]
        exact List.mem_append_left _ (parOf_mem l hndl hvl)
    · have hmf : memT l v = false := by
        cases h : memT l v with
        | false => rfl
        | true => exact absurd h hm
      have hvl : v ∉ leavesT l := fun h => hm ((memT_leavesT_iff l v).mpr h)
      have hvr : v ∈ leavesT r := by
        rcases List.mem_append.mp hv with h | h
        · exact absurd h hvl
        · exact h
      show (if memT l v then (if v = rootT l then rootT r else parOf l v) else parOf r v)
        ∈ leavesT l ++ leavesT r
      rw [ite_eq_right (not_true_of_false hmf)]
      exact List.mem_append_right _ (parOf_mem r hndr hvr)

/-- 根是固定点。 -/
theorem parOf_rootT_nodup : ∀ (t : T V), (leavesT t).Nodup → parOf t (rootT t) = rootT t
  | leaf _, _ => rfl
  | node l r, hnd => by
    obtain ⟨hndl, hndr, hdisj⟩ := List.nodup_append.mp hnd
    have hnf : ¬ (memT l (rootT r) = true) := by
      rw [memT_false_of_not_mem (fun h => hdisj (rootT r) h (rootT r) (leavesT_rootT r) rfl)]
      simp
    show (if memT l (rootT r) then (if rootT r = rootT l then rootT r else parOf l (rootT r))
      else parOf r (rootT r)) = rootT r
    rw [ite_eq_right hnf]
    exact parOf_rootT_nodup r hndr

/-- 叶子互异时，成员点是固定点当且仅当它是根。 -/
theorem parOf_fix_iff : ∀ (t : T V), (leavesT t).Nodup → ∀ {v : V}, v ∈ leavesT t →
    (parOf t v = v ↔ v = rootT t)
  | leaf w, _, v, hv => by
    have hvw : v = w := List.mem_singleton.mp (by simpa [leavesT] using hv)
    rw [hvw]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | node l r, hnd, v, hv => by
    obtain ⟨hndl, hndr, hdisj⟩ := List.nodup_append.mp hnd
    have hnr : rootT r ∉ leavesT l :=
      fun h => hdisj (rootT r) h (rootT r) (leavesT_rootT r) rfl
    by_cases hm : memT l v = true
    · have hvl : v ∈ leavesT l := (memT_leavesT_iff l v).mp hm
      show (if memT l v then (if v = rootT l then rootT r else parOf l v) else parOf r v) = v
        ↔ v = rootT r
      rw [ite_eq_left hm]
      by_cases hr : v = rootT l
      · rw [ite_eq_left hr]
        exact eq_comm
      · rw [ite_eq_right hr]
        have hiff := parOf_fix_iff l hndl hvl
        constructor
        · intro h
          exact absurd (hiff.mp h) hr
        · intro h
          exact absurd (h ▸ hvl) hnr
    · have hmf : memT l v = false := by
        cases h : memT l v with
        | false => rfl
        | true => exact absurd h hm
      have hvl : v ∉ leavesT l := fun h => hm ((memT_leavesT_iff l v).mpr h)
      have hvr : v ∈ leavesT r := by
        rcases List.mem_append.mp hv with h | h
        · exact absurd h hvl
        · exact h
      show (if memT l v then (if v = rootT l then rootT r else parOf l v) else parOf r v) = v
        ↔ v = rootT r
      rw [ite_eq_right (not_true_of_false hmf)]
      exact parOf_fix_iff r hndr hvr

/-- 左成员点的父指针形式。 -/
theorem parOf_node_of_mem_left {l r : T V} {v : V} (hm : memT l v = true) :
    parOf (node l r) v = (if v = rootT l then rootT r else parOf l v) := by
  show (if memT l v then _ else _) = _
  exact ite_eq_left hm

/-- 非左成员点的父指针形式。 -/
theorem parOf_node_of_not_mem_left {l r : T V} {v : V} (hm : ¬ (memT l v = true)) :
    parOf (node l r) v = parOf r v := by
  show (if memT l v then _ else _) = _
  exact ite_eq_right hm

/-- `dep = 0` 当且仅当在根上。 -/
theorem dep_eq_zero_iff : ∀ (t : T V), (leavesT t).Nodup → ∀ {v : V}, v ∈ leavesT t →
    (dep t v = 0 ↔ v = rootT t)
  | leaf w, _, v, hv => by
    have hvw : v = w := List.mem_singleton.mp (by simpa [leavesT] using hv)
    rw [hvw]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | node l r, hnd, v, hv => by
    obtain ⟨hndl, hndr, hdisj⟩ := List.nodup_append.mp hnd
    have hnr : rootT r ∉ leavesT l :=
      fun h => hdisj (rootT r) h (rootT r) (leavesT_rootT r) rfl
    by_cases hm : memT l v = true
    · have hvl : v ∈ leavesT l := (memT_leavesT_iff l v).mp hm
      show (if memT l v then dep l v + 1 else dep r v) = 0 ↔ v = rootT r
      rw [ite_eq_left hm]
      constructor
      · intro h
        omega
      · intro h
        exact absurd (h ▸ hvl) hnr
    · have hmf : memT l v = false := by
        cases h : memT l v with
        | false => rfl
        | true => exact absurd h hm
      have hvl : v ∉ leavesT l := fun h => hm ((memT_leavesT_iff l v).mpr h)
      have hvr : v ∈ leavesT r := by
        rcases List.mem_append.mp hv with h | h
        · exact absurd h hvl
        · exact h
      show (if memT l v then dep l v + 1 else dep r v) = 0 ↔ v = rootT r
      rw [ite_eq_right (not_true_of_false hmf)]
      exact dep_eq_zero_iff r hndr hvr

/-! ## 轨道的精确形态：`dep` 步到根，且之前都不到 -/

/-- 轨道不出叶子集。 -/
theorem orbit_mem : ∀ (t : T V) {v : V}, (leavesT t).Nodup → v ∈ leavesT t →
    ∀ i, orbit (parOf t) i v ∈ leavesT t
  | t, v, hnd, hv, i => by
    induction i with
    | zero => exact hv
    | succ i ih => rw [orbit_succ]; exact parOf_mem t hnd ih

/-- **轨道精确形态**：`dep t v` 步到根，更早的轨道都不在根上。 -/
theorem orbit_dep_eq_and_ne : ∀ (t : T V), (leavesT t).Nodup → ∀ {v : V}, v ∈ leavesT t →
    orbit (parOf t) (dep t v) v = rootT t ∧
      ∀ i, i < dep t v → orbit (parOf t) i v ≠ rootT t
  | leaf w, _, v, hv => by
    have hvw : v = w := List.mem_singleton.mp (by simpa [leavesT] using hv)
    rw [hvw]
    constructor
    · rfl
    · intro i hi
      exact absurd hi (by simp [dep])
  | node l r, hnd, v, hv => by
    obtain ⟨hndl, hndr, hdisj⟩ := List.nodup_append.mp hnd
    have hnr : rootT r ∉ leavesT l :=
      fun h => hdisj (rootT r) h (rootT r) (leavesT_rootT r) rfl
    by_cases hm : memT l v = true
    · have hvl : v ∈ leavesT l := (memT_leavesT_iff l v).mp hm
      have hdep : dep (node l r) v = dep l v + 1 := by
        show (if memT l v then dep l v + 1 else dep r v) = dep l v + 1
        exact ite_eq_left hm
      have agree : ∀ i, i ≤ dep l v →
          orbit (parOf (node l r)) i v = orbit (parOf l) i v := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi
          have hi' : i ≤ dep l v := by omega
          have hne : orbit (parOf l) i v ≠ rootT l :=
            (orbit_dep_eq_and_ne l hndl hvl).2 i (by omega)
          have hmem : orbit (parOf l) i v ∈ leavesT l := orbit_mem l hndl hvl i
          rw [orbit_succ, orbit_succ, ih hi']
          rw [parOf_node_of_mem_left ((memT_leavesT_iff l _).mpr hmem)]
          rw [ite_eq_right hne]
      constructor
      · rw [hdep, orbit_succ, agree (dep l v) le_rfl, (orbit_dep_eq_and_ne l hndl hvl).1]
        rw [parOf_node_of_mem_left ((memT_leavesT_iff l _).mpr (leavesT_rootT l)),
          ite_eq_left rfl, rootT_node]
      · intro i hi
        rw [hdep] at hi
        by_cases hlt : i < dep l v
        · rw [agree i (by omega), rootT_node]
          intro he
          exact hnr (he ▸ orbit_mem l hndl hvl i)
        · have hieq : i = dep l v := by omega
          rw [hieq, agree (dep l v) le_rfl, (orbit_dep_eq_and_ne l hndl hvl).1, rootT_node]
          exact hdisj (rootT l) (leavesT_rootT l) (rootT r) (leavesT_rootT r)
    · have hmf : memT l v = false := by
        cases h : memT l v with
        | false => rfl
        | true => exact absurd h hm
      have hvl : v ∉ leavesT l := fun h => hm ((memT_leavesT_iff l v).mpr h)
      have hvr : v ∈ leavesT r := by
        rcases List.mem_append.mp hv with h | h
        · exact absurd h hvl
        · exact h
      have hdep : dep (node l r) v = dep r v := by
        show (if memT l v then dep l v + 1 else dep r v) = dep r v
        rw [ite_eq_right (not_true_of_false hmf)]
      have agree2 : ∀ i, orbit (parOf (node l r)) i v = orbit (parOf r) i v := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih =>
          have hmem : orbit (parOf r) i v ∈ leavesT r := orbit_mem r hndr hvr i
          have hnf : ¬ (memT l (orbit (parOf r) i v) = true) :=
            not_true_of_false (memT_false_of_not_mem (fun h =>
              hdisj (orbit (parOf r) i v) h (orbit (parOf r) i v) hmem rfl))
          rw [orbit_succ, orbit_succ, ih, parOf_node_of_not_mem_left hnf]
      constructor
      · rw [hdep, agree2 (dep r v), (orbit_dep_eq_and_ne r hndr hvr).1, rootT_node]
      · intro i hi
        rw [hdep] at hi
        rw [agree2 i]
        exact (orbit_dep_eq_and_ne r hndr hvr).2 i hi

/-! ## 无环与深度相等 -/

/-- 周期性：`orbit p k x = x` ⟹ 任何倍数步都回到原地。 -/
theorem orbit_mul_of_period {p : V → V} {x : V} {k : ℕ} (h : orbit p k x = x) :
    ∀ m : ℕ, orbit p (m * k) x = x := by
  intro m
  induction m with
  | zero => rw [Nat.zero_mul]; exact orbit_zero p x
  | succ m ih =>
    rw [Nat.succ_mul, orbit_add, ih, h]

/-- **父森林无环**：叶子互异 ⟹ `parOf t` 无环。 -/
theorem parOf_acyclic (t : T V) (hnd : (leavesT t).Nodup) : OrbitAcyclic (parOf t) := by
  intro x k hk hcyc
  by_cases hx : x ∈ leavesT t
  · have hroot : parOf t (rootT t) = rootT t := parOf_rootT_nodup t hnd
    have hspec : orbit (parOf t) (dep t x) x = rootT t :=
      (orbit_dep_eq_and_ne t hnd hx).1
    have hper : ∀ m, orbit (parOf t) (m * k) x = x := orbit_mul_of_period hcyc
    have hge : dep t x ≤ k * (dep t x + 1) := by
      have h1 : dep t x + 1 ≤ k * (dep t x + 1) := Nat.le_mul_of_pos_left _ hk
      omega
    have hstab : orbit (parOf t) (k * (dep t x + 1)) x = rootT t := by
      rw [← Nat.add_sub_of_le hge]
      rw [orbit_add, hspec]
      exact Session.orbit_of_fix (parOf t) hroot _
    have hper2 : orbit (parOf t) (k * (dep t x + 1)) x = x := by
      rw [Nat.mul_comm]
      exact hper (dep t x + 1)
    rw [hper2] at hstab
    rw [hstab]
    exact hroot
  · exact parOf_of_memT_false t (memT_false_of_not_mem hx)

/-- 深度 < 规模。 -/
theorem dep_lt_sz : ∀ (t : T V) {v : V}, v ∈ leavesT t → dep t v < sz t
  | leaf w, v, hv => by
    have hvw : v = w := List.mem_singleton.mp (by simpa [leavesT] using hv)
    show dep (leaf w) v < 1
    rw [hvw]
    show (0 : ℕ) < 1
    exact Nat.zero_lt_one
  | node l r, v, hv => by
    by_cases hm : memT l v = true
    · have hvl : v ∈ leavesT l := (memT_leavesT_iff l v).mp hm
      have ih := dep_lt_sz l hvl
      have hsr := sz_pos r
      show (if memT l v then dep l v + 1 else dep r v) < sz l + sz r
      rw [ite_eq_left hm]
      omega
    · have hmf : memT l v = false := by
        cases h : memT l v with
        | false => rfl
        | true => exact absurd h hm
      have hvl : v ∉ leavesT l := fun h => hm ((memT_leavesT_iff l v).mpr h)
      have hvr : v ∈ leavesT r := by
        rcases List.mem_append.mp hv with h | h
        · exact absurd h hvl
        · exact h
      have ih := dep_lt_sz r hvr
      have hsl := sz_pos l
      show (if memT l v then dep l v + 1 else dep r v) < sz l + sz r
      rw [ite_eq_right (not_true_of_false hmf)]
      omega

/-- 深度 < `|V|`（叶子互异）。 -/
theorem dep_lt_card_nodup (t : T V) (hnd : (leavesT t).Nodup) {v : V} (hv : v ∈ leavesT t) :
    dep t v < Fintype.card V := by
  have h1 := dep_lt_sz t hv
  have h2 : sz t = (leavesT t).length := sz_eq_length_leavesT t
  have h3 : (leavesT t).length ≤ Fintype.card V := hnd.length_le_card
  omega

/-- **会话深度 = 树上跳数**。 -/
theorem dep_parOf_eq (t : T V) (hnd : (leavesT t).Nodup) {v : V} (hv : v ∈ leavesT t) :
    Session.dep (parOf t) (parOf_acyclic t hnd) v = dep t v := by
  have hac := parOf_acyclic t hnd
  have hspec := orbit_dep_eq_and_ne t hnd hv
  have hle : Session.dep (parOf t) hac v ≤ dep t v :=
    Session.dep_le_of_root hac (by
      show parOf t (orbit (parOf t) (dep t v) v) = orbit (parOf t) (dep t v) v
      rw [hspec.1]
      exact parOf_rootT_nodup t hnd)
  have hge : dep t v ≤ Session.dep (parOf t) hac v := by
    by_contra hcon
    push Not at hcon
    have hfix := Session.dep_fix hac v
    have hmem : orbit (parOf t) (Session.dep (parOf t) hac v) v ∈ leavesT t :=
      orbit_mem t hnd hv _
    have hne : orbit (parOf t) (Session.dep (parOf t) hac v) v ≠ rootT t :=
      hspec.2 _ hcon
    exact hne ((parOf_fix_iff t hnd hmem).mp hfix)
  omega

/-! ## 势能 = `jsum` -/

/-- **父森林势能等于合并树的 `jsum`**。 -/
theorem pot_parOf_eq (t : T V) (hb : Bal t) (hnd : (leavesT t).Nodup) :
    (∑ v : V, Session.dep (parOf t) (parOf_acyclic t hnd) v) = jsum t := by
  have hac := parOf_acyclic t hnd
  have hzero : ∀ v : V, v ∉ leavesT t → Session.dep (parOf t) hac v = 0 := by
    intro v hv
    exact Session.dep_eq_zero_of_fix hac (parOf_of_memT_false t (memT_false_of_not_mem hv))
  have h1 : (leavesT t).toFinset.sum (fun v => Session.dep (parOf t) hac v)
      = (List.map (fun w => dep t w) (leavesT t)).sum := by
    rw [List.sum_toFinset (fun v => Session.dep (parOf t) hac v) hnd]
    exact congrArg List.sum (List.map_congr_left (fun w hw => dep_parOf_eq t hnd hw))
  have h2 : (leavesT t).toFinset.sum (fun v => Session.dep (parOf t) hac v)
      = ∑ v : V, Session.dep (parOf t) hac v := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    exact hzero x (fun h => hx (List.mem_toFinset.mpr h))
  rw [← h2, h1]
  exact sum_dep_eq_jsum t hb hnd

/-- **运行轨迹的势能定额**：`Φ ≤ n · log₂ n`。 -/
theorem pot_parOf_le (t : T V) (hb : Bal t) (hnd : (leavesT t).Nodup) :
    (∑ v : V, Session.dep (parOf t) (parOf_acyclic t hnd) v) ≤ sz t * Nat.log2 (sz t) := by
  rw [pot_parOf_eq t hb hnd]
  exact jsum_le t hb

end T

end UBS

/-! ## 计划层：叶子互异的计划给出可达父森林的势能界 -/

namespace UPlan

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 计划树的叶子表是计划叶子表的排列。 -/
theorem leavesT_tree_perm (p : UPlan V) :
    (UBS.T.leavesT (tree p)).Perm (leaves p) := by
  induction p with
  | leaf v => exact List.Perm.refl _
  | join a b iha ihb =>
    show (UBS.T.leavesT (UBS.T.merge (tree a) (tree b))).Perm (leaves a ++ leaves b)
    exact (UBS.T.leavesT_merge _ _).trans (List.Perm.append iha ihb)

/-- 叶子互异的计划，其树的叶子表也互异。 -/
theorem leavesT_tree_nodup (p : UPlan V) (h : (leaves p).Nodup) :
    (UBS.T.leavesT (tree p)).Nodup :=
  (leavesT_tree_perm p).nodup_iff.mpr h

/-- **计划级势能定额**：任何叶子互异的计划，其树对应的父森林势能 ≤ `size · log₂ size`。 -/
theorem pot_tree_le (p : UPlan V) (h : (leaves p).Nodup) :
    (∑ v : V, Session.dep (UBS.T.parOf (tree p))
        (UBS.T.parOf_acyclic (tree p) (leavesT_tree_nodup p h)) v)
      ≤ size p * Nat.log2 (size p) := by
  have hle := UBS.T.pot_parOf_le (tree p) (tree_bal p) (leavesT_tree_nodup p h)
  rwa [sz_tree] at hle

/-- **实例**：4 叶计划的父森林势能恰为 `jsum = 4`（≤ `4 · log₂ 4 = 8`）。 -/
theorem p4_pot_eq :
    (∑ v : Fin 4, Session.dep (UBS.T.parOf (tree p4))
        (UBS.T.parOf_acyclic (tree p4) (leavesT_tree_nodup p4 (by decide))) v) = 4 := by
  rw [UBS.T.pot_parOf_eq (tree p4) (tree_bal p4) (leavesT_tree_nodup p4 (by decide))]
  decide


/-! ## 运行层：按计划的合并顺序执行 `linkP` 得到 `parOf (tree p)` -/

/-- 按计划的合并顺序执行 `linkP`（按大小挂接，顺序与 `merge` 一致）。 -/
noncomputable def runPlan (f : V → V) : UPlan V → V → V
  | leaf _ => f
  | join a b =>
    if UBS.T.sz (UPlan.tree a) ≤ UBS.T.sz (UPlan.tree b) then
      Session.linkP (runPlan (runPlan f a) b) (UBS.T.rootT (UPlan.tree b)) (UBS.T.rootT (UPlan.tree a))
    else
      Session.linkP (runPlan (runPlan f a) b) (UBS.T.rootT (UPlan.tree a)) (UBS.T.rootT (UPlan.tree b))

/-- **运行一致引理**：若 `f` 在计划的叶子上是恒等，则按计划合并后
`runPlan f p` 在叶子上与 `parOf (tree p)` 一致、在叶子外仍是 `f`。 -/
theorem runPlan_agree : ∀ (p : UPlan V), (leaves p).Nodup → ∀ (f : V → V),
    (∀ v, UBS.T.memT (tree p) v = true → f v = v) → ∀ v : V,
      runPlan f p v = if UBS.T.memT (tree p) v = true then UBS.T.parOf (tree p) v else f v
  | leaf w, _, f, hf, v => by
    show f v = if UBS.T.memT (UPlan.tree (UPlan.leaf w)) v = true then
        UBS.T.parOf (UPlan.tree (UPlan.leaf w)) v else f v
    by_cases hm : UBS.T.memT (UPlan.tree (UPlan.leaf w)) v = true
    · rw [if_pos hm]
      exact hf v hm
    · rw [if_neg hm]
  | join a b, hnd, f, hf, v => by
    obtain ⟨hnda, hndb, hdisj⟩ := List.nodup_append.mp hnd
    have hmt : ∀ x : V, UBS.T.memT (UPlan.tree (UPlan.join a b)) x
        = (UBS.T.memT (UPlan.tree a) x || UBS.T.memT (UPlan.tree b) x) := by
      intro x
      show UBS.T.memT (UBS.T.merge (UPlan.tree a) (UPlan.tree b)) x = _
      exact UBS.T.memT_merge _ _ x
    have hfa : ∀ x, UBS.T.memT (tree a) x = true → f x = x := by
      intro x hx
      exact hf x (by rw [hmt x, hx]; simp)
    have hfb : ∀ x, UBS.T.memT (tree b) x = true → runPlan f a x = x := by
      intro x hx
      rw [runPlan_agree a hnda f hfa x, if_neg, hf x (by rw [hmt x, hx]; simp)]
      intro hxa
      exact absurd rfl (hdisj x ((memT_tree_iff a x).mp hxa) x ((memT_tree_iff b x).mp hx))
    have har := runPlan_agree a hnda f hfa
    have hbr := runPlan_agree b hndb (runPlan f a) hfb
    have hneb : ∀ x, UBS.T.memT (tree a) x = true → UBS.T.memT (tree b) x = false := by
      intro x hx
      cases hb : UBS.T.memT (tree b) x with
      | false => rfl
      | true => exact absurd rfl (hdisj x ((memT_tree_iff a x).mp hx) x ((memT_tree_iff b x).mp hb))
    have hness : ∀ x, UBS.T.memT (tree b) x = true → UBS.T.memT (tree a) x = false := by
      intro x hx
      cases ha : UBS.T.memT (tree a) x with
      | false => rfl
      | true => exact absurd rfl (hdisj x ((memT_tree_iff a x).mp ha) x ((memT_tree_iff b x).mp hx))
    show (if UBS.T.sz (UPlan.tree a) ≤ UBS.T.sz (UPlan.tree b) then
        Session.linkP (runPlan (runPlan f a) b) (UBS.T.rootT (UPlan.tree b)) (UBS.T.rootT (UPlan.tree a))
      else
        Session.linkP (runPlan (runPlan f a) b) (UBS.T.rootT (UPlan.tree a)) (UBS.T.rootT (UPlan.tree b))) v
      = (if UBS.T.memT (tree (join a b)) v = true then UBS.T.parOf (tree (join a b)) v else f v)
    by_cases hsz : UBS.T.sz (UPlan.tree a) ≤ UBS.T.sz (UPlan.tree b)
    · rw [if_pos hsz]
      have htree : tree (join a b) = UBS.T.node (tree a) (tree b) := by
        show UBS.T.merge (tree a) (tree b) = UBS.T.node (tree a) (tree b)
        unfold UBS.T.merge
        rw [if_pos hsz]
      rw [htree]
      have hinner : runPlan (runPlan f a) b v = if UBS.T.memT (tree b) v = true then
          UBS.T.parOf (tree b) v else runPlan f a v := hbr v
      by_cases hva : UBS.T.memT (tree a) v = true
      · have hvb : UBS.T.memT (tree b) v = false := hneb v hva
        have habv : runPlan (runPlan f a) b v = UBS.T.parOf (tree a) v := by
          rw [hinner, if_neg (UBS.T.not_true_of_false hvb), har v, if_pos hva]
        rw [if_pos (by
          show (UBS.T.memT (tree a) v || UBS.T.memT (tree b) v) = true
          rw [hva]; simp)]
        rw [UBS.T.parOf_node_of_mem_left hva]
        by_cases hvr : v = UBS.T.rootT (tree a)
        · subst hvr
          rw [Session.linkP_b, if_pos rfl]
        · rw [Session.linkP_of_ne hvr, if_neg hvr]
          exact habv
      · have hva' : UBS.T.memT (tree a) v = false := by
          cases ha : UBS.T.memT (tree a) v with
          | false => rfl
          | true => exact absurd ha hva
        by_cases hvb : UBS.T.memT (tree b) v = true
        · rw [if_pos (by
            show (UBS.T.memT (tree a) v || UBS.T.memT (tree b) v) = true
            rw [hvb]; simp)]
          rw [UBS.T.parOf_node_of_not_mem_left (UBS.T.not_true_of_false hva')]
          have hvr : v ≠ UBS.T.rootT (UPlan.tree a) := by
            intro he
            have hx : UBS.T.memT (tree a) v = true := by rw [he]; exact UBS.T.rootT_mem _
            exact UBS.T.not_true_of_false hva' hx
          rw [Session.linkP_of_ne hvr, hinner, if_pos hvb]
        · have hvb' : UBS.T.memT (tree b) v = false := by
            cases hb : UBS.T.memT (tree b) v with
            | false => rfl
            | true => exact absurd hb hvb
          rw [if_neg (by
            show ¬ ((UBS.T.memT (tree a) v || UBS.T.memT (tree b) v) = true)
            rw [hva', hvb']
            exact Bool.false_ne_true)]
          have hvr : v ≠ UBS.T.rootT (UPlan.tree a) := by
            intro he
            have hx : UBS.T.memT (tree a) v = true := by rw [he]; exact UBS.T.rootT_mem _
            exact UBS.T.not_true_of_false hva' hx
          rw [Session.linkP_of_ne hvr, hinner, if_neg (UBS.T.not_true_of_false hvb'), har v,
            if_neg (UBS.T.not_true_of_false hva')]
    · rw [if_neg hsz]
      have htree : tree (join a b) = UBS.T.node (tree b) (tree a) := by
        show UBS.T.merge (tree a) (tree b) = UBS.T.node (tree b) (tree a)
        unfold UBS.T.merge
        rw [if_neg hsz]
      rw [htree]
      have hinner : runPlan (runPlan f a) b v = if UBS.T.memT (tree b) v = true then
          UBS.T.parOf (tree b) v else runPlan f a v := hbr v
      by_cases hva : UBS.T.memT (tree a) v = true
      · have hvb : UBS.T.memT (tree b) v = false := hneb v hva
        have habv : runPlan (runPlan f a) b v = UBS.T.parOf (tree a) v := by
          rw [hinner, if_neg (UBS.T.not_true_of_false hvb), har v, if_pos hva]
        rw [if_pos (by
          show (UBS.T.memT (tree b) v || UBS.T.memT (tree a) v) = true
          rw [hva]; simp)]
        rw [UBS.T.parOf_node_of_not_mem_left (UBS.T.not_true_of_false hvb)]
        have hvr : v ≠ UBS.T.rootT (UPlan.tree b) := by
          intro he
          have hx : UBS.T.memT (tree b) v = true := by rw [he]; exact UBS.T.rootT_mem _
          exact UBS.T.not_true_of_false hvb hx
        rw [Session.linkP_of_ne hvr]
        exact habv
      · by_cases hvb : UBS.T.memT (tree b) v = true
        · rw [if_pos (by
            show (UBS.T.memT (tree b) v || UBS.T.memT (tree a) v) = true
            rw [hvb]; simp)]
          rw [UBS.T.parOf_node_of_mem_left hvb]
          by_cases hvr : v = UBS.T.rootT (tree b)
          · subst hvr
            rw [Session.linkP_b, if_pos rfl]
          · rw [Session.linkP_of_ne hvr, if_neg hvr, hinner, if_pos hvb]
        · have hva' : UBS.T.memT (tree a) v = false := by
            cases ha : UBS.T.memT (tree a) v with
            | false => rfl
            | true => exact absurd ha hva
          have hvb' : UBS.T.memT (tree b) v = false := by
            cases hb : UBS.T.memT (tree b) v with
            | false => rfl
            | true => exact absurd hb hvb
          rw [if_neg (by
            show ¬ ((UBS.T.memT (tree b) v || UBS.T.memT (tree a) v) = true)
            rw [hva', hvb']
            exact Bool.false_ne_true)]
          have hvr : v ≠ UBS.T.rootT (UPlan.tree b) := by
            intro he
            have hx : UBS.T.memT (tree b) v = true := by rw [he]; exact UBS.T.rootT_mem _
            exact UBS.T.not_true_of_false hvb' hx
          rw [Session.linkP_of_ne hvr, hinner, if_neg (UBS.T.not_true_of_false hvb'), har v,
            if_neg (UBS.T.not_true_of_false hva')]

/-- **轨迹桥**：从恒等父函数出发、按计划顺序执行按大小挂接，结果恰是 `parOf (tree p)`。 -/
theorem runPlan_id_eq (p : UPlan V) (h : (leaves p).Nodup) :
    runPlan (fun v => v) p = UBS.T.parOf (tree p) := by
  funext v
  rw [runPlan_agree p h (fun v => v) (fun v _ => rfl) v]
  by_cases hm : UBS.T.memT (tree p) v = true
  · rw [if_pos hm]
  · rw [if_neg hm]
    have hmf : UBS.T.memT (tree p) v = false := by
      cases hh : UBS.T.memT (tree p) v with
      | false => rfl
      | true => exact absurd hh hm
    exact (UBS.T.parOf_of_memT_false (tree p) hmf).symm

end UPlan

end DLMST
