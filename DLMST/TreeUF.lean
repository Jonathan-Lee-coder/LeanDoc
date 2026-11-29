import DLMST.FindExact
import DLMST.FindTree

/-!
# 第三百六十九批：B2 的合并树 → `UF` 实例（TreeUF）

第 362／365 批的树模型与第 320 批起的抽象 `UF` 是两套账。本批把**合并树**装成 `UF`：

* `disj t`：合并的叶子集互斥（Kruskal 合并不同分量时成立）；
* `parOf t`：把左子树的根挂到右子树的根之下（其余不变）；
* 结构引理：`dep_rootT`、`dep_eq_zero`、`parOf_rootT`、`parOf_memT`（成员保持）、
  `parOf_notmem`、**`dep_parOf`**（非根的父结点深度恰少 1）；
* **`UFofTree t hdis : UF V`**：`par := parOf t`、`rk := dep t`——秩条件正是「深度严格下降」；
* **`UFofTree_acyclic`**：得到的是无环 `UF`（`anc_dep` 给出祖先深度 = `dep − k`，
  `anc_root` 给出燃料够时落到根）。

**边界（诚实）**：这是「树 → UF」方向（树模型产出的状态满足 UF 不变量）；反方向（任意
`UF` 状态都由某棵按大小合并树在某步产生）未证、也不真（`UF` 允许任意秩函数）。逆
Ackermann 分摊不改；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

set_option linter.unusedSectionVars false

namespace UBS

namespace T

variable {V : Type*} [DecidableEq V]

/-- 叶子集互斥：合并的两侧没有共同叶子。 -/
def disj : T V → Prop
  | leaf _ => True
  | node l r => disj l ∧ disj r ∧ ∀ v, memT l v = true → memT r v = false

/-- 父指针：把左子树的根挂到右子树的根之下，其余不变。 -/
def parOf : T V → V → V
  | leaf _, v => v
  | node l r, v =>
    if memT l v then (if v = rootT l then rootT r else parOf l v) else parOf r v

section Lemmas

variable {l r : T V} {v : V}

theorem memT_node (w : V) : memT (node l r) w = (memT l w || memT r w) := rfl

theorem parOf_node_pos (h : memT l v = true) :
    parOf (node l r) v = (if v = rootT l then rootT r else parOf l v) := by
  show (if memT l v then (if v = rootT l then rootT r else parOf l v) else parOf r v)
      = (if v = rootT l then rootT r else parOf l v)
  rw [ite_eq_left h]

theorem parOf_node_neg (h : memT l v = false) :
    parOf (node l r) v = parOf r v := by
  show (if memT l v then (if v = rootT l then rootT r else parOf l v) else parOf r v)
      = parOf r v
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

theorem dep_node_pos (h : memT l v = true) :
    dep (node l r) v = dep l v + 1 := by
  show (if memT l v then dep l v + 1 else dep r v) = dep l v + 1
  rw [ite_eq_left h]

theorem dep_node_neg (h : memT l v = false) :
    dep (node l r) v = dep r v := by
  show (if memT l v then dep l v + 1 else dep r v) = dep r v
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

theorem memT_false_left (h : memT (node l r) v = false) : memT l v = false := by
  cases hl : memT l v with
  | false => rfl
  | true =>
    have h' := h
    rw [memT_node] at h'
    rw [hl] at h'
    simp at h'

theorem memT_false_right (h : memT (node l r) v = false) : memT r v = false := by
  cases hr : memT r v with
  | false => rfl
  | true =>
    have h' := h
    rw [memT_node] at h'
    rw [hr] at h'
    simp at h'

theorem memT_right (h : memT (node l r) v = true) (hl : memT l v = false) :
    memT r v = true := by
  cases hr : memT r v with
  | true => rfl
  | false =>
    have h' := h
    rw [memT_node] at h'
    rw [hl, hr] at h'
    simp at h'

/-- 左成员遇到 `hdj`：它必不在右侧。 -/
theorem not_mem_right (hdj : ∀ v, memT l v = true → memT r v = false)
    (h : memT r v = true) : memT l v = false := by
  cases hl : memT l v with
  | false => rfl
  | true =>
    have hc := hdj v hl
    rw [h] at hc
    simp at hc

end Lemmas

/-- 成员在父指针下保持。 -/
theorem parOf_memT (t : T V) (hdis : disj t) :
    ∀ v, memT t v = true → memT t (parOf t v) = true := by
  induction t with
  | leaf w =>
    intro v hm
    have hwv : w = v := by simpa [memT] using hm
    rw [hwv]
    simp [parOf, memT]
  | node l r ih_l ih_r =>
    obtain ⟨dl, dr, hdj⟩ := hdis
    intro v hm
    by_cases hml : memT l v = true
    · rw [parOf_node_pos (l := l) (r := r) hml]
      by_cases hvr : v = rootT l
      · subst hvr
        rw [ite_eq_left rfl]
        have hnr : memT l (rootT r) = false := not_mem_right hdj (rootT_mem (t := r))
        show (memT l (rootT r) || memT r (rootT r)) = true
        rw [hnr, rootT_mem]
        rfl
      · rw [ite_eq_right hvr]
        have hmem := ih_l dl v hml
        show (memT l (parOf l v) || memT r (parOf l v)) = true
        rw [hmem]
        rfl
    · have hml' : memT l v = false := by
        cases h : memT l v with
        | true => exact absurd h hml
        | false => rfl
      have hmr := memT_right (l := l) (r := r) hm hml'
      rw [parOf_node_neg (l := l) (r := r) hml']
      have hmem := ih_r dr v hmr
      have hlr : memT l (parOf r v) = false := not_mem_right hdj hmem
      show (memT l (parOf r v) || memT r (parOf r v)) = true
      rw [hlr, hmem]
      rfl

/-- 非成员在父指针下不动。 -/
theorem parOf_notmem (t : T V) :
    ∀ v, memT t v = false → parOf t v = v := by
  induction t with
  | leaf w => intro v _; rfl
  | node l r ih_l ih_r =>
    intro v hm
    have hl := memT_false_left (l := l) (r := r) hm
    have hr := memT_false_right (l := l) (r := r) hm
    rw [parOf_node_neg (l := l) (r := r) hl]
    exact ih_r v hr

/-- 根在父指针下不动。 -/
theorem parOf_rootT (t : T V) (hdis : disj t) : parOf t (rootT t) = rootT t := by
  induction t with
  | leaf w => rfl
  | node l r ih_l ih_r =>
    obtain ⟨dl, dr, hdj⟩ := hdis
    have hnr : memT l (rootT r) = false := not_mem_right hdj (rootT_mem (t := r))
    show parOf (node l r) (rootT r) = rootT r
    rw [parOf_node_neg (l := l) (r := r) hnr]
    exact ih_r dr

/-- 根的深度为 0。 -/
theorem dep_rootT (t : T V) (hdis : disj t) : dep t (rootT t) = 0 := by
  induction t with
  | leaf w => rfl
  | node l r ih_l ih_r =>
    obtain ⟨dl, dr, hdj⟩ := hdis
    have hnr : memT l (rootT r) = false := not_mem_right hdj (rootT_mem (t := r))
    show dep (node l r) (rootT r) = 0
    rw [dep_node_neg (l := l) (r := r) hnr]
    exact ih_r dr

/-- 成员且深度为 0 就是根。 -/
theorem dep_eq_zero (t : T V) :
    ∀ v, dep t v = 0 → memT t v = true → v = rootT t := by
  induction t with
  | leaf w =>
    intro v _ hm
    exact (by simpa [memT] using hm : w = v).symm
  | node l r ih_l ih_r =>
    intro v hd hm
    by_cases hml : memT l v = true
    · have h := hd
      rw [dep_node_pos (l := l) (r := r) hml] at h
      omega
    · have hml' : memT l v = false := by
        cases h : memT l v with
        | true => exact absurd h hml
        | false => rfl
      have hd' : dep r v = 0 := by
        have h := hd
        rw [dep_node_neg (l := l) (r := r) hml'] at h
        exact h
      have hmr := memT_right (l := l) (r := r) hm hml'
      rw [ih_r v hd' hmr]
      rfl

/-- **非根成员的父结点深度恰少 1**。 -/
theorem dep_parOf (t : T V) (hdis : disj t) :
    ∀ v, memT t v = true → v ≠ rootT t → dep t (parOf t v) + 1 = dep t v := by
  induction t with
  | leaf w =>
    intro v hm hne
    have hwv : w = v := by simpa [memT] using hm
    exact absurd hwv.symm hne
  | node l r ih_l ih_r =>
    obtain ⟨dl, dr, hdj⟩ := hdis
    intro v hm hne
    by_cases hml : memT l v = true
    · rw [parOf_node_pos (l := l) (r := r) hml]
      by_cases hvr : v = rootT l
      · subst hvr
        rw [ite_eq_left rfl]
        have hnr : memT l (rootT r) = false := not_mem_right hdj (rootT_mem (t := r))
        have hvdep : dep (node l r) (rootT l) = 1 := by
          rw [dep_node_pos (l := l) (r := r) (rootT_mem (t := l)), dep_rootT l dl]
        have hrdep : dep (node l r) (rootT r) = 0 := by
          rw [dep_node_neg (l := l) (r := r) hnr, dep_rootT r dr]
        rw [hrdep, hvdep]
      · rw [ite_eq_right hvr]
        have hmem := parOf_memT l dl v hml
        have hdp := ih_l dl v hml hvr
        rw [dep_node_pos (l := l) (r := r) hmem, dep_node_pos (l := l) (r := r) hml]
        omega
    · have hml' : memT l v = false := by
        cases h : memT l v with
        | true => exact absurd h hml
        | false => rfl
      have hmr := memT_right (l := l) (r := r) hm hml'
      have hvr : v ≠ rootT r := hne
      rw [parOf_node_neg (l := l) (r := r) hml']
      have hmem := parOf_memT r dr v hmr
      have hlr : memT l (parOf r v) = false := not_mem_right hdj hmem
      have hdp := ih_r dr v hmr hvr
      rw [dep_node_neg (l := l) (r := r) hlr, dep_node_neg (l := l) (r := r) hml']
      omega

end T

end UBS

/-- 合并树装成的 `UF`：父指针是 `parOf`，秩是深度。 -/
noncomputable def UFofTree {V : Type*} [DecidableEq V] (t : UBS.T V) (hdis : UBS.T.disj t) :
    UF V where
  par := UBS.T.parOf t
  rk := UBS.T.dep t
  step_le := by
    intro v
    by_cases hm : UBS.T.memT t v = true
    · by_cases hv : v = UBS.T.rootT t
      · left
        rw [hv]
        exact UBS.T.parOf_rootT t hdis
      · right
        have h := UBS.T.dep_parOf t hdis v hm hv
        omega
    · left
      have hf : UBS.T.memT t v = false := by
        cases h : UBS.T.memT t v with
        | true => exact absurd h hm
        | false => rfl
      exact UBS.T.parOf_notmem t v hf

namespace UBS

namespace T

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 祖先链条上的深度：燃料内 `dep − k`。 -/
theorem anc_dep (t : T V) (hdis : disj t) :
    ∀ (k : ℕ) (v : V), memT t v = true → k ≤ dep t v →
      dep t ((UFofTree t hdis).anc k v) = dep t v - k := by
  intro k
  induction k with
  | zero =>
    intro v _ _
    rw [UF.anc_zero]
    simp
  | succ k ih =>
    intro v hm hk
    have hd1 : 1 ≤ dep t v := by omega
    have hv : v ≠ rootT t := by
      intro h
      rw [h, dep_rootT t hdis] at hd1
      omega
    have hstep : (UFofTree t hdis).anc (k + 1) v
        = (UFofTree t hdis).anc k (parOf t v) := by
      rw [UF.anc_succ'_apply]
      rfl
    rw [hstep]
    have hm' : memT t (parOf t v) = true := parOf_memT t hdis v hm
    have hdp : dep t (parOf t v) = dep t v - 1 := by
      have := dep_parOf t hdis v hm hv
      omega
    rw [ih (parOf t v) hm' (by omega), hdp]
    omega

/-- 燃料够时祖先链落到根。 -/
theorem anc_root (t : T V) (hdis : disj t) :
    ∀ (k : ℕ) (v : V), memT t v = true → dep t v ≤ k →
      (UFofTree t hdis).anc k v = rootT t := by
  intro k
  induction k with
  | zero =>
    intro v hm hk
    have hd : dep t v = 0 := by omega
    rw [UF.anc_zero]
    exact dep_eq_zero t v hd hm
  | succ k ih =>
    intro v hm hk
    by_cases hd0 : dep t v = 0
    · have hv : v = rootT t := dep_eq_zero t v hd0 hm
      rw [hv]
      exact UF.anc_of_fix (UFofTree t hdis)
        (show (UFofTree t hdis).par (rootT t) = rootT t from parOf_rootT t hdis) (k + 1)
    · have hdpos : 1 ≤ dep t v := by omega
      have hv : v ≠ rootT t := by
        intro h
        rw [h, dep_rootT t hdis] at hdpos
        omega
      have hstep : (UFofTree t hdis).anc (k + 1) v
          = (UFofTree t hdis).anc k (parOf t v) := by
        rw [UF.anc_succ'_apply]
        rfl
      rw [hstep]
      have hm' : memT t (parOf t v) = true := parOf_memT t hdis v hm
      have hdp := dep_parOf t hdis v hm hv
      exact ih (parOf t v) hm' (by omega)

/-- **装成的 `UF` 无环**。 -/
theorem UFofTree_acyclic (t : T V) (hdis : disj t) : (UFofTree t hdis).Acyclic := by
  intro x k hk hfix
  by_cases hm : memT t x = true
  · by_cases hkd : k ≤ dep t x
    · have h := anc_dep t hdis k x hm hkd
      rw [hfix] at h
      omega
    · have h := anc_root t hdis k x hm (by omega)
      rw [hfix] at h
      rw [h]
      exact parOf_rootT t hdis
  · have hf : memT t x = false := by
      cases h : memT t x with
      | true => exact absurd h hm
      | false => rfl
    exact parOf_notmem t x hf

end T

end UBS

end DLMST