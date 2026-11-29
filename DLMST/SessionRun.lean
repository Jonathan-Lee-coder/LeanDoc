import DLMST.SizeWf

/-!
# 第三百八十六批：会话级交错记账——势能 Φ = Σ dep 与查找/合并的逐步不等式（SessionRun）

第 384／385 批分别给了会话模型（`dep`／`compressP`／`rootO`）与规模不变量。本批把
**势能法**搬到裸父函数模型上，并做**会话级交错归纳**（状态随操作前进，每步用上一步的状态）：

* `dep_le_of_root`：轨道在第 `k` 步已是根 ⟹ `dep ≤ k`；
* 状态 `PS`（父函数 + 无环见证）；`PS.find x`（查找后压缩）；`PS.phi := Σ_v dep v`；
* **`PS.find_pot`**：`(dep x + 1) + Φ(find x) ≤ Φ + 2`（单步势能不等式）；
* **`runFinds_cost`**：一串查找（每步压缩，状态逐点改变）的总测试数满足
  `cost + Φ_final ≤ Φ_0 + 2·m`（对列表归纳 = 会话级逐步归纳）；
* **`dep_linkP_le`**：挂接后任一点深度至多 +1（只需 `a` 是根、`a ≠ b`）；
* **`pot_linkP_le`**：`Φ(link) ≤ Φ + |V|`；
* `PS.link` 与 **`runPhase_cost`**：查找段 →（按大小）合并 → 查找段的三段交错记账
  `cost ≤ 2m₁ + |V| + 2m₂ + Φ_0`。

**边界（诚实）**：合并步的势能增量只给到 `|V|` 的粗界；要得到论文的
`O(m log n)`（更不用说 `O(m α)`）需要按子树规模把 `Σ 合并增量 ≤ |V|·log n` 精细记账，
以及 Tarjan 的层势函数把合并增量折算到 `α` 阶——**均未写**。合并前提（`a` 是根等）由
调用方在每个状态上就地提供（压缩会改动根指针，这正是它不能预先写进静态列表的原因）。
无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 轨道在第 `k` 步已是根 ⟹ `dep ≤ k`（`dep` 的最小性）。 -/
theorem dep_le_of_root {p : V → V} (hac : OrbitAcyclic p) {x : V} {k : ℕ}
    (h : p (orbit p k x) = orbit p k x) : dep p hac x ≤ k := by
  by_contra hk
  push Not at hk
  exact dep_min hac x hk h

/-- 会话状态：父函数 + 无环见证。 -/
structure PS (V : Type*) [Fintype V] where
  p : V → V
  ac : OrbitAcyclic p

/-- 查找 `x`：返回根，并把 `x` 的父指针直指根（路径压缩单点）。 -/
noncomputable def PS.find (S : PS V) (x : V) : PS V :=
  ⟨compressP S.p S.ac x, compressP_acyclic S.ac x⟩

/-- 势能：所有点深度之和。 -/
noncomputable def PS.phi (S : PS V) : ℕ := ∑ v, dep S.p S.ac v

/-- 压缩不抬任何点的深度。 -/
theorem PS.find_dep_le (S : PS V) (x v : V) :
    dep (S.find x).p (S.find x).ac v ≤ dep S.p S.ac v :=
  dep_compressP_le S.ac x v

/-- 被压缩点的深度 ≤ 1。 -/
theorem PS.find_self_le_one (S : PS V) (x : V) :
    dep (S.find x).p (S.find x).ac x ≤ 1 :=
  dep_compressP_self_le_one S.ac x

/-- **单步势能不等式**：查找 `x`（`dep x + 1` 次测试）后
`(dep x + 1) + Φ' ≤ Φ + 2`。 -/
theorem PS.find_pot (S : PS V) (x : V) :
    dep S.p S.ac x + 1 + (S.find x).phi ≤ S.phi + 2 := by
  classical
  have hsplit : S.phi = dep S.p S.ac x + (Finset.univ.erase x).sum (fun v => dep S.p S.ac v) := by
    show (∑ v, dep S.p S.ac v) = _
    rw [← Finset.add_sum_erase _ (fun v => dep S.p S.ac v) (Finset.mem_univ x)]
  have hsplit' : (S.find x).phi =
      dep (S.find x).p (S.find x).ac x +
        (Finset.univ.erase x).sum (fun v => dep (S.find x).p (S.find x).ac v) := by
    show (∑ v, _) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hsum : (Finset.univ.erase x).sum (fun v => dep (S.find x).p (S.find x).ac v)
      ≤ (Finset.univ.erase x).sum (fun v => dep S.p S.ac v) :=
    Finset.sum_le_sum (fun v _ => S.find_dep_le x v)
  have hself := S.find_self_le_one x
  rw [hsplit, hsplit']
  omega

/-- 依次执行一串查找（每步压缩），返回总测试数与最终状态。 -/
noncomputable def runFinds (S : PS V) : List V → ℕ × PS V
  | [] => (0, S)
  | x :: l =>
    let c := dep S.p S.ac x + 1
    let r := runFinds (S.find x) l
    (c + r.1, r.2)

/-- **会话级逐步归纳**：一串查找的总代价加最终势能不超过 `Φ_0 + 2m`。 -/
theorem runFinds_cost (S : PS V) :
    ∀ l : List V, (runFinds S l).1 + (runFinds S l).2.phi ≤ S.phi + 2 * l.length := by
  intro l
  induction l generalizing S with
  | nil =>
    show 0 + S.phi ≤ S.phi + 2 * 0
    omega
  | cons x l ih =>
    have hstep := S.find_pot x
    have hrest := ih (S.find x)
    show (dep S.p S.ac x + 1 + (runFinds (S.find x) l).1) +
        (runFinds (S.find x) l).2.phi ≤ S.phi + 2 * (l.length + 1)
    omega

/-- **挂接后任一点深度至多 +1**（`a` 是根、`a ≠ b`）。 -/
theorem dep_linkP_le {p : V → V} (hac : OrbitAcyclic p) {a b : V} (ha : p a = a)
    (hab : a ≠ b) (v : V) :
    dep (linkP p a b) (linkAcyclic (a := a) (b := b) hac ha hab) v ≤ dep p hac v + 1 := by
  have hac' : OrbitAcyclic (linkP p a b) := linkAcyclic (a := a) (b := b) hac ha hab
  have ha' : linkP p a b a = a := by
    rw [linkP_of_ne (x := a) hab]
    exact ha
  by_cases hhit : ∃ i, orbit p i v = b
  · let i := Nat.find hhit
    have hiP : orbit p i v = b := Nat.find_spec hhit
    have himin : ∀ j < i, orbit p j v ≠ b := fun j hj => Nat.find_min hhit hj
    have hi_le : i ≤ dep p hac v := by
      by_contra hgt
      push Not at hgt
      have h1 : orbit p (dep p hac v) v = rootO p hac v :=
        orbit_eq_rootO (p := p) hac (x := v) le_rfl
      have h2 : orbit p i v = rootO p hac v :=
        orbit_eq_rootO (p := p) hac (x := v) (le_of_lt hgt)
      have hb : orbit p (dep p hac v) v = b := by rw [h1, ← h2]; exact hiP
      exact himin (dep p hac v) hgt hb
    have hshadow := orbit_link_shadow (p := p) (a := a) (b := b) v i
      (fun j hj => himin j hj)
    have hb' : orbit (linkP p a b) i v = b := by rw [hshadow]; exact hiP
    have hstep : orbit (linkP p a b) (i + 1) v = a := by
      rw [orbit_succ, hb', linkP_b]
    have hfix : linkP p a b (orbit (linkP p a b) (i + 1) v) = orbit (linkP p a b) (i + 1) v := by
      rw [hstep, ha']
    have hbound := dep_le_of_root hac' hfix
    omega
  · push Not at hhit
    have hshadow := orbit_link_shadow (p := p) (a := a) (b := b) v (dep p hac v)
      (fun j _ => hhit j)
    have hrb : rootO p hac v ≠ b := by
      intro he
      exact hhit (dep p hac v) (by
        rw [orbit_eq_rootO (p := p) hac (x := v) le_rfl]
        exact he)
    have hfix : linkP p a b (orbit (linkP p a b) (dep p hac v) v) =
        orbit (linkP p a b) (dep p hac v) v := by
      rw [hshadow, orbit_eq_rootO (p := p) hac (x := v) le_rfl]
      rw [linkP_of_ne (x := rootO p hac v) hrb]
      exact rootO_fix hac v
    have hbound := dep_le_of_root hac' hfix
    omega

/-- **合并步的势能增量 ≤ |V|**。 -/
theorem pot_linkP_le {p : V → V} (hac : OrbitAcyclic p) {a b : V} (ha : p a = a)
    (hab : a ≠ b) :
    (∑ v, dep (linkP p a b) (linkAcyclic (a := a) (b := b) hac ha hab) v)
      ≤ (∑ v, dep p hac v) + Fintype.card V := by
  have h : (∑ v, dep (linkP p a b) (linkAcyclic (a := a) (b := b) hac ha hab) v)
      ≤ ∑ v, (dep p hac v + 1) :=
    Finset.sum_le_sum (fun v _ => dep_linkP_le hac ha hab v)
  calc (∑ v, dep (linkP p a b) (linkAcyclic (a := a) (b := b) hac ha hab) v)
      ≤ ∑ v, (dep p hac v + 1) := h
    _ = (∑ v, dep p hac v) + Fintype.card V := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
        simp

/-- 会话中的一次合并（挂接 `b` 到 `a`），前提由当前状态就地给出。 -/
noncomputable def PS.link (S : PS V) (a b : V) (ha : S.p a = a) (hab : a ≠ b) : PS V :=
  ⟨linkP S.p a b, linkAcyclic (a := a) (b := b) S.ac ha hab⟩

/-- 合并的单步势能界。 -/
theorem PS.link_phi_le (S : PS V) (a b : V) (ha : S.p a = a) (hab : a ≠ b) :
    (S.link a b ha hab).phi ≤ S.phi + Fintype.card V :=
  pot_linkP_le S.ac ha hab

/-- 三段交错：查找段、合并、查找段。合并前提在「第一段之后的状态」上给出
（压缩会改动根指针，故不能预先写死）。 -/
noncomputable def runPhase (S : PS V) (l₁ : List V) (a b : V)
    (ha : (runFinds S l₁).2.p a = a) (hab : a ≠ b) (l₂ : List V) : ℕ × PS V :=
  runFinds ((runFinds S l₁).2.link a b ha hab) l₂

/-- **三段交错的会话记账**：`cost ≤ 2m₁ + |V| + 2m₂ + Φ_0`。 -/
theorem runPhase_cost (S : PS V) (l₁ : List V) (a b : V)
    (ha : (runFinds S l₁).2.p a = a) (hab : a ≠ b) (l₂ : List V) :
    (runPhase S l₁ a b ha hab l₂).1 + (runPhase S l₁ a b ha hab l₂).2.phi
      ≤ S.phi + 2 * l₁.length + Fintype.card V + 2 * l₂.length := by
  have h1 := runFinds_cost S l₁
  have hlink := (runFinds S l₁).2.link_phi_le a b ha hab
  have h2 := runFinds_cost ((runFinds S l₁).2.link a b ha hab) l₂
  show (runFinds ((runFinds S l₁).2.link a b ha hab) l₂).1 +
      (runFinds ((runFinds S l₁).2.link a b ha hab) l₂).2.phi ≤ _
  omega

end Session

end DLMST
