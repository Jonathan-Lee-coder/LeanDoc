import DLMST.UFUnion

/-!
# 第三百八十四批：B2 会话层核心——父函数上的深度、根、连接与压缩（SessionCore）

第 323 批的 `link` 只在父函数层给出「保持无环」。会话（并-查交错）的第一步是**不依赖
`UF.step_le`** 的深度语义：按秩/按大小合并会破坏 `step_le`（等秩合并时父的秩不再严格大于
子），所以会话状态只能用「父函数 + 无环性」。本批建立这套核心：

* `orbit_of_fix`：不动点之后轨道原地不动；
* `orbit_ne_of_no_fix`：无环时，无不动点段的轨道互异；
* `exists_fix_orbit`：无环 ⟹ `|V|` 步内必有不动点（鸽笼）；
* `dep`（首次不动点下标）、`rootO`（根）：`dep_le`／`dep_fix`／`dep_min`／`dep_lt_card`、
  `orbit_eq_rootO`（`dep` 之后停在根）、`fix_unique_orbit`（同一出发点的根唯一）、
  `rootO_of_fix`、`dep_eq_zero_of_fix`；
* `linkP p a b`（把 `b` 改指向 `a`）与**通用**的 `orbit_link_shadow`、
  `linkAcyclic`：`a` 是根、`b ≠ a`、`p` 无环 ⟹ `linkP` 无环（把第 323 批的
  `UF.link_orbitAcyclic` 推广到裸父函数，且**不要求 `b` 是根**——压缩正需要这一点）；
* **单点压缩** `compressP p x = linkP p (rootO x) x`：
  `compressP_acyclic`、**`rootO_compressP_eq`**（压缩保持所有点的根）、
  **`dep_compressP_le`**（压缩不增加任何点的深度）、
  **`dep_compressP_self_le_one`**（压缩后 `x` 的深度 ≤ 1）。

这些是「层势函数 + 会话级交错归纳」所需的最小语义层：下一批把 `dep` 组装成势能
`Φ = Σ dep`，再下一批做按大小合并与会话代价。**未写**：势能不等式本身、按大小合并的
`Wf` 保持、会话总代价、Tarjan 层函数的 `log*` 定额；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Classical

variable {V : Type*}

/-! ## 轨道层：不动点、互异性、鸽笼 -/

/-- 不动点之后轨道原地不动。 -/
theorem orbit_of_fix (p : V → V) {z : V} (hz : p z = z) (t : ℕ) : orbit p t z = z := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit_succ, ih, hz]

/-- 无环时，无不动点段的轨道两两互异。 -/
theorem orbit_ne_of_no_fix {p : V → V} (hac : OrbitAcyclic p) (x : V) :
    ∀ n, (∀ k, k ≤ n → p (orbit p k x) ≠ orbit p k x) →
      ∀ i j, i < j → j ≤ n → orbit p i x ≠ orbit p j x := by
  intro n hn i j hij hjn heq
  have hpos : 0 < j - i := Nat.sub_pos_of_lt hij
  have hcycle : orbit p (j - i) (orbit p i x) = orbit p i x := by
    rw [← orbit_add, Nat.add_sub_of_le (Nat.le_of_lt hij), heq]
  have hfix := hac (orbit p i x) (j - i) hpos hcycle
  exact hn i (by omega) hfix

/-- **无环 ⟹ `|V|` 步内必有不动点**（鸽笼）。 -/
theorem exists_fix_orbit {V : Type*} [Fintype V] {p : V → V} (hac : OrbitAcyclic p) (x : V) :
    ∃ k, k ≤ Fintype.card V ∧ p (orbit p k x) = orbit p k x := by
  by_contra h
  push Not at h
  have hinj : Function.Injective (fun i : Fin (Fintype.card V + 1) => orbit p i.val x) := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact orbit_ne_of_no_fix hac x (Fintype.card V) h i.val j.val hlt (by omega) hij
    · exact hne (Fin.ext heq)
    · exact orbit_ne_of_no_fix hac x (Fintype.card V) h j.val i.val hgt (by omega) hij.symm
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

/-! ## 首次不动点下标 `dep` 与根 `rootO` -/

/-- 首次不动点下标（无环时存在）。 -/
noncomputable def dep {V : Type*} [Fintype V] (p : V → V) (hac : OrbitAcyclic p) (x : V) : ℕ :=
  Nat.find (exists_fix_orbit hac x)

theorem dep_le {V : Type*} [Fintype V] {p : V → V} (hac : OrbitAcyclic p) (x : V) :
    dep p hac x ≤ Fintype.card V := (Nat.find_spec (exists_fix_orbit hac x)).1

theorem dep_fix {V : Type*} [Fintype V] {p : V → V} (hac : OrbitAcyclic p) (x : V) :
    p (orbit p (dep p hac x) x) = orbit p (dep p hac x) x :=
  (Nat.find_spec (exists_fix_orbit hac x)).2

/-- 首次不动点之前都不是不动点。 -/
theorem dep_min {V : Type*} [Fintype V] {p : V → V} (hac : OrbitAcyclic p) (x : V) {k : ℕ}
    (hk : k < dep p hac x) : p (orbit p k x) ≠ orbit p k x := by
  intro hfix
  exact Nat.find_min (exists_fix_orbit hac x) hk ⟨by have := dep_le hac x; omega, hfix⟩

/-- 根：首次不动点处的顶点。 -/
noncomputable def rootO {V : Type*} [Fintype V] (p : V → V) (hac : OrbitAcyclic p) (x : V) : V :=
  orbit p (dep p hac x) x

theorem rootO_fix {V : Type*} [Fintype V] {p : V → V} (hac : OrbitAcyclic p) (x : V) :
    p (rootO p hac x) = rootO p hac x := dep_fix hac x

/-- `dep` 之后轨道停在根。 -/
theorem orbit_eq_rootO {V : Type*} [Fintype V] {p : V → V} (hac : OrbitAcyclic p) {x : V} {k : ℕ}
    (hk : dep p hac x ≤ k) : orbit p k x = rootO p hac x := by
  have hthis := orbit_add p (dep p hac x) (k - dep p hac x) x
  rw [Nat.add_sub_of_le hk] at hthis
  rw [hthis]
  exact orbit_of_fix p (rootO_fix hac x) (k - dep p hac x)

/-- 同一出发点的两个根相同。 -/
theorem fix_unique_orbit {V : Type*} {p : V → V} {y z₁ z₂ : V} {k j : ℕ}
    (h₁ : orbit p k y = z₁) (f₁ : p z₁ = z₁)
    (h₂ : orbit p j y = z₂) (f₂ : p z₂ = z₂) : z₁ = z₂ := by
  rcases Nat.le_total k j with hkj | hjk
  · have hj : orbit p j y = orbit p (j - k) (orbit p k y) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkj]
      rw [orbit_add]
    rw [hj, h₁] at h₂
    rw [← h₂, orbit_of_fix p f₁]
  · have hk : orbit p k y = orbit p (k - j) (orbit p j y) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjk]
      rw [orbit_add]
    rw [hk, h₂] at h₁
    rw [← h₁, orbit_of_fix p f₂]

/-- 根自己的深度是 0。 -/
theorem dep_eq_zero_of_fix {V : Type*} [Fintype V] {p : V → V} (hac : OrbitAcyclic p) {x : V}
    (hx : p x = x) : dep p hac x = 0 := by
  have h := Nat.find_min' (exists_fix_orbit hac x)
    (show (fun k => k ≤ Fintype.card V ∧ p (orbit p k x) = orbit p k x) 0 from
      ⟨Nat.zero_le _, by show p x = x; exact hx⟩)
  exact Nat.le_zero.mp h

theorem rootO_of_fix {V : Type*} [Fintype V] {p : V → V} (hac : OrbitAcyclic p) {x : V}
    (hx : p x = x) : rootO p hac x = x := by
  show orbit p (dep p hac x) x = x
  rw [dep_eq_zero_of_fix hac hx]
  rfl

/-- 非空顶点类型上，首次不动点下标严格小于 `|V|`。 -/
theorem dep_lt_card {V : Type*} [Fintype V] [Nonempty V] {p : V → V} (hac : OrbitAcyclic p)
    (x : V) : dep p hac x < Fintype.card V := by
  by_contra h
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  have hdep_ge : Fintype.card V ≤ dep p hac x := by omega
  have hdep_pos : 0 < dep p hac x := lt_of_lt_of_le hcard hdep_ge
  have hnon : ∀ k, k < dep p hac x → p (orbit p k x) ≠ orbit p k x :=
    fun k hk => dep_min hac x hk
  have hbound : ∀ k, k ≤ dep p hac x - 1 → p (orbit p k x) ≠ orbit p k x :=
    fun k hk => hnon k ((Nat.le_sub_one_iff_lt hdep_pos).mp hk)
  have hinj : Function.Injective (fun i : Fin (dep p hac x + 1) => orbit p i.val x) := by
    intro i j hij
    change orbit p i.val x = orbit p j.val x at hij
    by_contra hne
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · -- i < j，j ≤ dep
      rcases Nat.lt_or_ge j.val (dep p hac x) with hjlt | hjge
      · exact orbit_ne_of_no_fix hac x (dep p hac x - 1) hbound i.val j.val hlt
          ((Nat.le_sub_one_iff_lt hdep_pos).mpr hjlt) hij
      · have hjdep : j.val = dep p hac x := by omega
        have hroot : orbit p j.val x = rootO p hac x := by
          rw [hjdep]; rfl
        rw [hroot] at hij
        exact hnon i.val (by omega) (by rw [hij]; exact rootO_fix hac x)
    · exact hne (Fin.ext heq)
    · -- j < i，对称
      rcases Nat.lt_or_ge i.val (dep p hac x) with hilt | hige
      · exact orbit_ne_of_no_fix hac x (dep p hac x - 1) hbound j.val i.val hgt
          ((Nat.le_sub_one_iff_lt hdep_pos).mpr hilt) hij.symm
      · have hidep : i.val = dep p hac x := by omega
        have hroot : orbit p i.val x = rootO p hac x := by
          rw [hidep]; rfl
        rw [hroot] at hij
        exact hnon j.val (by omega) (hij ▸ rootO_fix hac x)
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

/-- 非不动点下标必在 `dep` 之前。 -/
theorem lt_dep_of_nonfix {V : Type*} [Fintype V] {p : V → V} (hac : OrbitAcyclic p) (x : V)
    {i : ℕ} (h : p (orbit p i x) ≠ orbit p i x) : i < dep p hac x := by
  by_contra hge
  push Not at hge
  have hstab : orbit p i x = rootO p hac x := orbit_eq_rootO hac (x := x) hge
  rw [hstab] at h
  exact h (rootO_fix hac x)

/-! ## 通用连接：`linkP` 与保无环 -/

/-- 把 `b` 改指向 `a`，其余不动（裸父函数版）。 -/
noncomputable def linkP {V : Type*} (p : V → V) (a b : V) : V → V :=
  fun z => if z = b then a else p z

theorem linkP_of_ne {V : Type*} {p : V → V} {a b x : V} (hx : x ≠ b) :
    linkP p a b x = p x := by
  simp [linkP, hx]

theorem linkP_b {V : Type*} {p : V → V} (a b : V) : linkP p a b b = a := by
  simp [linkP]

/-- 轨道不碰 `b`（前 `m` 步）⟹ 连接后轨道照旧。 -/
theorem orbit_link_shadow {V : Type*} {p : V → V} {a b : V} (x : V) :
    ∀ m, (∀ i, i < m → orbit p i x ≠ b) → orbit (linkP p a b) m x = orbit p m x := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    rw [orbit_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), orbit_succ]
    exact linkP_of_ne (h m (Nat.lt_succ_self m))

/-- `a` 为根时，从 `a` 出发的连接轨道停在 `a`。 -/
theorem orbit_link_a {V : Type*} {p : V → V} {a b : V} (ha : p a = a) (hab : a ≠ b) :
    ∀ m, orbit (linkP p a b) m a = a := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [orbit_succ, ih, linkP_of_ne hab, ha]

/-- 从 `b` 出发，一步之后停在 `a`。 -/
theorem orbit_link_b {V : Type*} {p : V → V} {a b : V} (ha : p a = a) (hab : a ≠ b) :
    ∀ m, 0 < m → orbit (linkP p a b) m b = a
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | m + 1, _ => by
    cases m with
    | zero => rw [orbit_one]; exact linkP_b a b
    | succ m =>
      rw [orbit_succ, orbit_link_b ha hab (m + 1) (Nat.succ_pos m), linkP_of_ne hab, ha]

/-- **连接保持无环**（父函数版）：`a` 是根、`b ≠ a`、`p` 无环 ⟹ `linkP p a b` 无环。
注意**不要求 `b` 是根**：把任意结点直接挂到根上同样保无环，这正是压缩所需。 -/
theorem linkAcyclic {V : Type*} {p : V → V} {a b : V}
    (hac : OrbitAcyclic p) (ha : p a = a) (hab : a ≠ b) :
    OrbitAcyclic (linkP p a b) := by
  intro x k hk heq
  cases k with
  | zero => omega
  | succ k =>
    by_cases hxb : x = b
    · rw [hxb] at heq ⊢
      have h1 := orbit_link_b ha hab (k + 1) (Nat.succ_pos k)
      rw [h1] at heq
      rw [linkP_b]
      exact heq
    · rw [linkP_of_ne hxb]
      by_cases hcase : ∃ i, i ≤ k ∧ orbit p i x = b
      · let j := Nat.find hcase
        have hjle : j ≤ k := (Nat.find_spec hcase).1
        have hjP : orbit p j x = b := (Nat.find_spec hcase).2
        have hjmin : ∀ i, i < j → orbit p i x ≠ b := by
          intro i hi hPi
          exact Nat.find_min hcase hi ⟨by omega, hPi⟩
        have hitj : orbit (linkP p a b) j x = orbit p j x :=
          orbit_link_shadow x j hjmin
        have hstep : orbit (linkP p a b) (j + 1) x = a := by
          rw [orbit_succ, hitj, hjP, linkP_b]
        have hfinal : orbit (linkP p a b) (k + 1) x = a := by
          have hle : j + 1 ≤ k + 1 := by omega
          rw [← Nat.add_sub_of_le hle, orbit_add, hstep]
          exact orbit_link_a ha hab ((k + 1) - (j + 1))
        rw [hfinal] at heq
        subst heq
        exact ha
      · have h := orbit_link_shadow (a := a) x (k + 1) (by
          intro i hi hPi
          exact hcase ⟨i, by omega, hPi⟩)
        rw [h] at heq
        exact hac x (k + 1) (Nat.succ_pos k) heq

/-! ## 单点压缩（裸父函数版） -/

/-- 单点压缩：把 `x` 直接指向它的根。 -/
noncomputable def compressP {V : Type*} [Fintype V] (p : V → V) (hac : OrbitAcyclic p) (x : V) :
    V → V := linkP p (rootO p hac x) x

/-- 根上的压缩不改父函数。 -/
theorem compressP_eq_of_root {V : Type*} [Fintype V] {p : V → V} (hac : OrbitAcyclic p) {x : V}
    (hx : p x = x) : compressP p hac x = p := by
  funext z
  by_cases hz : z = x
  · rw [hz]
    show linkP p (rootO p hac x) x x = p x
    rw [linkP_b, rootO_of_fix hac hx, hx]
  · show linkP p (rootO p hac x) x z = p z
    rw [linkP_of_ne hz]

/-- **压缩保持无环**。 -/
theorem compressP_acyclic {V : Type*} [Fintype V] {p : V → V} (hac : OrbitAcyclic p) (x : V) :
    OrbitAcyclic (compressP p hac x) := by
  by_cases hx : p x = x
  · rw [compressP_eq_of_root hac hx]; exact hac
  · have hne : rootO p hac x ≠ x := fun he => hx (he ▸ rootO_fix hac x)
    exact linkAcyclic hac (rootO_fix hac x) hne

/-- **压缩保持所有点的根**。 -/
theorem rootO_compressP_eq {V : Type*} [Fintype V] {p : V → V} (hac : OrbitAcyclic p) (x v : V) :
    rootO (compressP p hac x) (compressP_acyclic hac x) v = rootO p hac v := by
  haveI : Nonempty V := ⟨x⟩
  have hrx : p (rootO p hac x) = rootO p hac x := rootO_fix hac x
  have hfix' : compressP p hac x (rootO p hac x) = rootO p hac x := by
    by_cases he : rootO p hac x = x
    · show linkP p (rootO p hac x) x (rootO p hac x) = rootO p hac x
      rw [he, linkP_b]
    · show linkP p (rootO p hac x) x (rootO p hac x) = rootO p hac x
      rw [linkP_of_ne he]
      exact hrx
  by_cases hhit : ∃ i, i ≤ dep p hac v ∧ orbit p i v = x
  · let i := Nat.find hhit
    have hile : i ≤ dep p hac v := (Nat.find_spec hhit).1
    have hiP : orbit p i v = x := (Nat.find_spec hhit).2
    have himin : ∀ j, j < i → orbit p j v ≠ x := by
      intro j hj hP
      exact Nat.find_min hhit hj ⟨by omega, hP⟩
    have hshadow : orbit (compressP p hac x) i v = orbit p i v := by
      show orbit (linkP p (rootO p hac x) x) i v = orbit p i v
      exact orbit_link_shadow v i himin
    have hstep : orbit (compressP p hac x) (i + 1) v = rootO p hac x := by
      rw [orbit_succ, hshadow, hiP]
      exact linkP_b _ _
    have hstab : ∀ m, i + 1 ≤ m → orbit (compressP p hac x) m v = rootO p hac x := by
      intro m hm
      rw [← Nat.add_sub_of_le hm, orbit_add, hstep]
      exact orbit_of_fix (compressP p hac x) hfix' (m - (i + 1))
    have hi1 : i + 1 ≤ Fintype.card V := by
      have := dep_lt_card hac v
      omega
    have horb : orbit (compressP p hac x) (Fintype.card V) v = rootO p hac x := hstab _ hi1
    have hroot : rootO (compressP p hac x) (compressP_acyclic hac x) v = rootO p hac x := by
      have h := orbit_eq_rootO (p := compressP p hac x) (compressP_acyclic hac x) (x := v)
        (k := Fintype.card V) (dep_le (compressP_acyclic hac x) v)
      rw [horb] at h
      exact h.symm
    have hvr : rootO p hac v = rootO p hac x := by
      have hcont : orbit p (dep p hac v - i) (orbit p i v) = orbit p (dep p hac v) v := by
        rw [← orbit_add, Nat.add_sub_of_le hile]
      rw [hiP] at hcont
      exact fix_unique_orbit hcont (rootO_fix hac v) rfl (rootO_fix hac x)
    rw [hroot, hvr]
  · have hrv : rootO p hac v ≠ x := by
      intro he
      exact hhit ⟨dep p hac v, le_rfl, he⟩
    have hno : ∀ j, orbit p j v ≠ x := by
      intro j hj
      rcases Nat.lt_or_ge j (dep p hac v) with hlt | hge
      · exact hhit ⟨j, by omega, hj⟩
      · exact hrv ((orbit_eq_rootO hac hge).symm.trans hj)
    have horb : orbit (compressP p hac x) (Fintype.card V) v = rootO p hac v := by
      show orbit (linkP p (rootO p hac x) x) (Fintype.card V) v = rootO p hac v
      rw [orbit_link_shadow v (Fintype.card V) (fun j _ => hno j)]
      exact orbit_eq_rootO hac (dep_le hac v)
    have hroot : rootO (compressP p hac x) (compressP_acyclic hac x) v = rootO p hac v := by
      have h := orbit_eq_rootO (p := compressP p hac x) (compressP_acyclic hac x) (x := v)
        (k := Fintype.card V) (dep_le (compressP_acyclic hac x) v)
      rw [horb] at h
      exact h.symm
    exact hroot

/-- **压缩不增加任何点的深度**。 -/
theorem dep_compressP_le {V : Type*} [Fintype V] {p : V → V} (hac : OrbitAcyclic p) (x v : V) :
    dep (compressP p hac x) (compressP_acyclic hac x) v ≤ dep p hac v := by
  haveI : Nonempty V := ⟨x⟩
  have hrx : p (rootO p hac x) = rootO p hac x := rootO_fix hac x
  have hfix' : compressP p hac x (rootO p hac x) = rootO p hac x := by
    by_cases he : rootO p hac x = x
    · show linkP p (rootO p hac x) x (rootO p hac x) = rootO p hac x
      rw [he, linkP_b]
    · show linkP p (rootO p hac x) x (rootO p hac x) = rootO p hac x
      rw [linkP_of_ne he]
      exact hrx
  by_cases hhit : ∃ i, i ≤ dep p hac v ∧ orbit p i v = x
  · let i := Nat.find hhit
    have hile : i ≤ dep p hac v := (Nat.find_spec hhit).1
    have hiP : orbit p i v = x := (Nat.find_spec hhit).2
    have himin : ∀ j, j < i → orbit p j v ≠ x := by
      intro j hj hP
      exact Nat.find_min hhit hj ⟨by omega, hP⟩
    have hshadow : orbit (compressP p hac x) i v = orbit p i v := by
      show orbit (linkP p (rootO p hac x) x) i v = orbit p i v
      exact orbit_link_shadow v i himin
    have hstep : orbit (compressP p hac x) (i + 1) v = rootO p hac x := by
      rw [orbit_succ, hshadow, hiP]
      exact linkP_b _ _
    rcases Nat.lt_or_eq_of_le hile with hlt | heq
    · have hprop : (fun m => m ≤ Fintype.card V ∧
          compressP p hac x (orbit (compressP p hac x) m v)
            = orbit (compressP p hac x) m v) (i + 1) := by
        refine ⟨by have := dep_lt_card hac v; omega, ?_⟩
        rw [hstep]
        exact hfix'
      have hle1 : dep (compressP p hac x) (compressP_acyclic hac x) v ≤ Nat.find hhit + 1 :=
        Nat.find_min' (exists_fix_orbit (compressP_acyclic hac x) v) hprop
      have hlt' : Nat.find hhit < dep p hac v := hlt
      omega
    · -- `i = dep v`：`x = rootO v` 是根，压缩后 `v` 的轨道仍在 `dep v` 处停住
      have hxd : x = rootO p hac v := by
        rw [heq] at hiP
        exact hiP.symm
      have hxfix : p x = x := hxd ▸ rootO_fix hac v
      have hshadowd : orbit (compressP p hac x) (dep p hac v) v = x := by
        show orbit (linkP p (rootO p hac x) x) (dep p hac v) v = x
        rw [orbit_link_shadow v (dep p hac v) (fun j hj => himin j (by omega))]
        rw [heq] at hiP
        exact hiP
      have hprop : (fun m => m ≤ Fintype.card V ∧
          compressP p hac x (orbit (compressP p hac x) m v)
            = orbit (compressP p hac x) m v) (dep p hac v) := by
        refine ⟨dep_le hac v, ?_⟩
        rw [hshadowd]
        show linkP p (rootO p hac x) x x = x
        rw [linkP_b, rootO_of_fix hac hxfix]
      exact Nat.find_min' (exists_fix_orbit (compressP_acyclic hac x) v) hprop
  · have hrv : rootO p hac v ≠ x := by
      intro he
      exact hhit ⟨dep p hac v, le_rfl, he⟩
    have hno : ∀ j, orbit p j v ≠ x := by
      intro j hj
      rcases Nat.lt_or_ge j (dep p hac v) with hlt | hge
      · exact hhit ⟨j, by omega, hj⟩
      · exact hrv ((orbit_eq_rootO hac hge).symm.trans hj)
    have hshadowdep : orbit (compressP p hac x) (dep p hac v) v = orbit p (dep p hac v) v := by
      show orbit (linkP p (rootO p hac x) x) (dep p hac v) v = orbit p (dep p hac v) v
      exact orbit_link_shadow v (dep p hac v) (fun j _ => hno j)
    have hprop : (fun m => m ≤ Fintype.card V ∧
        compressP p hac x (orbit (compressP p hac x) m v)
          = orbit (compressP p hac x) m v) (dep p hac v) := by
      refine ⟨dep_le hac v, ?_⟩
      rw [hshadowdep]
      show linkP p (rootO p hac x) x (rootO p hac v) = rootO p hac v
      rw [linkP_of_ne hrv]
      exact rootO_fix hac v
    exact Nat.find_min' (exists_fix_orbit (compressP_acyclic hac x) v) hprop

/-- **压缩后被压缩点深度 ≤ 1**。 -/
theorem dep_compressP_self_le_one {V : Type*} [Fintype V] {p : V → V} (hac : OrbitAcyclic p)
    (x : V) : dep (compressP p hac x) (compressP_acyclic hac x) x ≤ 1 := by
  haveI : Nonempty V := ⟨x⟩
  have hrx : p (rootO p hac x) = rootO p hac x := rootO_fix hac x
  have hfix' : compressP p hac x (rootO p hac x) = rootO p hac x := by
    by_cases he : rootO p hac x = x
    · show linkP p (rootO p hac x) x (rootO p hac x) = rootO p hac x
      rw [he, linkP_b]
    · show linkP p (rootO p hac x) x (rootO p hac x) = rootO p hac x
      rw [linkP_of_ne he]
      exact hrx
  have hstep : orbit (compressP p hac x) 1 x = rootO p hac x := by
    rw [orbit_one]
    exact linkP_b _ _
  have hprop : (fun m => m ≤ Fintype.card V ∧
      compressP p hac x (orbit (compressP p hac x) m x)
        = orbit (compressP p hac x) m x) 1 := by
    refine ⟨Fintype.card_pos, ?_⟩
    rw [hstep]
    exact hfix'
  exact Nat.find_min' (exists_fix_orbit (compressP_acyclic hac x) x) hprop

end Session

end DLMST
