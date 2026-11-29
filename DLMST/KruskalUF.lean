import DLMST.UFUnion

/-!
# 第三百二十四批：B2 第七块——可执行的并查集折叠（KruskalUF）

第 323 批的 `link` 是 `UF` 方法，而 Kruskal 需要**原始父函数**上的并。本批：

* `linkp p a b`：原始父函数版并（`b ↦ a`），及其轨道引理（`linkp_of_ne`、
  `orbit_linkp_of_avoid`、`orbit_linkp_a`、`orbit_linkp_b`、**`linkp_orbitAcyclic`**）；
* `findOf p x = orbit p |V| x`：可执行查找；鸽笼版存在性 **`orbit_exists_fix`**
  （轨道前 `|V|+1` 个值互异则装不下）与 **`findOf_fix`**；
* **`kpar G l p`**：Kruskal 的并查集折叠（端点根相同 ⇒ 丢弃该边，否则连根），
  纯函数、可计算；
* **`kpar_orbitAcyclic`**：初态无环 ⟹ 折叠后无环（逐步用 `linkp_orbitAcyclic`）；
* 两点两平行边见证：第 2 条边被识别为环（`decide`）。

诚实边界：`kpar` 尚未与 `Conn` 对接（「接受 ⟺ 不成环」的语义等价、以及接受边集
与 `Finset E` 的对应是下一批）；路径压缩与逆 Ackermann 分摊未写。义务 4 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 原始父函数版并：把 `b` 指向 `a`。 -/
def linkp (p : V → V) (a b : V) : V → V := fun x => if x = b then a else p x

theorem linkp_of_ne (p : V → V) {a b x : V} (hx : x ≠ b) : linkp p a b x = p x := by
  simp [linkp, hx]

theorem linkp_b (p : V → V) (a b : V) : linkp p a b b = a := by
  simp [linkp]

theorem orbit_linkp_of_avoid (p : V → V) (a b : V) :
    ∀ (m : ℕ) (x : V), (∀ i, i < m → orbit p i x ≠ b) →
      orbit (linkp p a b) m x = orbit p m x := by
  intro m
  induction m with
  | zero => intro x _; rfl
  | succ m ih =>
    intro x h
    rw [orbit_succ, ih x (fun i hi => h i (Nat.lt_succ_of_lt hi)), orbit_succ]
    exact linkp_of_ne p (h m (Nat.lt_succ_self m))

theorem orbit_linkp_a (p : V → V) {a b : V} (ha : p a = a) (hab : a ≠ b) :
    ∀ m, orbit (linkp p a b) m a = a := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [orbit_succ, ih, linkp_of_ne p hab, ha]

theorem orbit_linkp_b (p : V → V) {a b : V} (ha : p a = a) (hab : a ≠ b) :
    ∀ m, 0 < m → orbit (linkp p a b) m b = a
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | m + 1, _ => by
    cases m with
    | zero => rw [orbit_one]; exact linkp_b p a b
    | succ m =>
      rw [orbit_succ, orbit_linkp_b p ha hab (m + 1) (Nat.succ_pos m)]
      rw [linkp_of_ne p hab, ha]

/-- 原始版：连根保持无环（`b` 需要是根这件事其实用不到，已删去）。 -/
theorem linkp_orbitAcyclic (p : V → V) {a b : V}
    (hac : OrbitAcyclic p) (ha : p a = a) (hab : a ≠ b) :
    OrbitAcyclic (linkp p a b) := by
  intro x k hk heq
  cases k with
  | zero => omega
  | succ k =>
    by_cases hxb : x = b
    · rw [hxb] at heq ⊢
      have h1 := orbit_linkp_b p ha hab (k + 1) (Nat.succ_pos k)
      rw [h1] at heq
      rw [linkp_b]
      exact heq
    · rw [linkp_of_ne p hxb]
      by_cases hcase : ∃ i, i ≤ k ∧ orbit p i x = b
      · let j := Nat.find hcase
        have hjle : j ≤ k := (Nat.find_spec hcase).1
        have hjP : orbit p j x = b := (Nat.find_spec hcase).2
        have hjmin : ∀ i, i < j → orbit p i x ≠ b := by
          intro i hi hPi
          exact Nat.find_min hcase hi ⟨by omega, hPi⟩
        have hitj : orbit (linkp p a b) j x = orbit p j x :=
          orbit_linkp_of_avoid p a b j x hjmin
        have hstep : orbit (linkp p a b) (j + 1) x = a := by
          rw [orbit_succ, hitj, hjP, linkp_b]
        have hfinal : orbit (linkp p a b) (k + 1) x = a := by
          have hle : j + 1 ≤ k + 1 := by omega
          rw [← Nat.add_sub_of_le hle, orbit_add, hstep]
          exact orbit_linkp_a p ha hab ((k + 1) - (j + 1))
        rw [hfinal] at heq
        rw [← heq]
        exact ha
      · have h := orbit_linkp_of_avoid p a b (k + 1) x (by
          intro i hi hPi
          exact hcase ⟨i, by omega, hPi⟩)
        rw [h] at heq
        exact hac x (k + 1) (Nat.succ_pos k) heq

/-- 可执行查找：燃料 `|V|` 的轨道。 -/
def findOf (p : V → V) (x : V) : V := orbit p (Fintype.card V) x

/-- 前 `n` 步无不动点 ⟹ 轨道前 `n+1` 个值互异。 -/
theorem orbit_ne_of_no_fix (p : V → V) (hac : OrbitAcyclic p) (x : V) :
    ∀ n, (∀ k, k ≤ n → p (orbit p k x) ≠ orbit p k x) →
      ∀ i j, i < j → j ≤ n → orbit p i x ≠ orbit p j x := by
  intro n hn i j hij hjn heq
  have hpos : 0 < j - i := Nat.sub_pos_of_lt hij
  have hcycle : orbit p (j - i) (orbit p i x) = orbit p i x := by
    rw [← orbit_add, Nat.add_sub_of_le (Nat.le_of_lt hij), heq]
  have hfix := hac (orbit p i x) (j - i) hpos hcycle
  exact hn i (by omega) hfix

/-- **无环 ⟹ `|V|` 步内必有不动点**（鸽笼）。 -/
theorem orbit_exists_fix (p : V → V) (hac : OrbitAcyclic p) (x : V) :
    ∃ k, k ≤ Fintype.card V ∧ p (orbit p k x) = orbit p k x := by
  by_contra h
  push Not at h
  have hinj : Function.Injective (fun i : Fin (Fintype.card V + 1) => orbit p i.val x) := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact orbit_ne_of_no_fix p hac x (Fintype.card V) h i.val j.val hlt (by omega) hij
    · exact hne (Fin.ext heq)
    · exact orbit_ne_of_no_fix p hac x (Fintype.card V) h j.val i.val hgt
        (by omega) hij.symm
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

/-- **`findOf` 返回根**。 -/
theorem findOf_fix (p : V → V) (hac : OrbitAcyclic p) (x : V) :
    p (findOf p x) = findOf p x := by
  -- 不动点吸收：到达不动点后轨道不再变化
  obtain ⟨k, hk, hfix⟩ := orbit_exists_fix p hac x
  have hstab : ∀ m, k ≤ m → orbit p m x = orbit p k x := by
    intro m hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.add_succ, orbit_succ, ih (by omega)]
      exact hfix
  unfold findOf
  rw [hstab (Fintype.card V) hk]
  exact hfix

/-- Kruskal 的并查集折叠：根相同则丢边，否则连根。 -/
def kpar {E : Type*} (G : WGraph V E) : List E → (V → V) → V → V
  | [], p => p
  | e :: es, p =>
    if findOf p (G.src e) = findOf p (G.dst e) then kpar G es p
    else kpar G es (linkp p (findOf p (G.src e)) (findOf p (G.dst e)))

/-- 折叠保持无环。 -/
theorem kpar_orbitAcyclic {E : Type*} (G : WGraph V E) :
    ∀ (l : List E) (p : V → V), OrbitAcyclic p → OrbitAcyclic (kpar G l p) := by
  intro l
  induction l with
  | nil => intro p hp; exact hp
  | cons e es ih =>
    intro p hp
    by_cases h : findOf p (G.src e) = findOf p (G.dst e)
    · rw [kpar, ite_eq_left h]
      exact ih p hp
    · rw [kpar, ite_eq_right h]
      exact ih _ (linkp_orbitAcyclic p hp (findOf_fix p hp _) h)

/-! ## 见证：两点两条平行边 -/

/-- 两点两条平行边。 -/
def Gp2 : WGraph (Fin 2) (Fin 2) where
  endpoints _ := (0, 1)
  weight _ := 0

theorem Gp2_src (e : Fin 2) : Gp2.src e = 0 := rfl
theorem Gp2_dst (e : Fin 2) : Gp2.dst e = 1 := rfl

/-- 恒等父函数无环。 -/
theorem id_orbitAcyclic : OrbitAcyclic (id : Fin 2 → Fin 2) := by
  intro x k hk heq
  rfl

theorem Gp2_find0 : findOf (id : Fin 2 → Fin 2) (Gp2.src 0) = 0 := by
  rw [Gp2_src]; decide

theorem Gp2_find1 : findOf (id : Fin 2 → Fin 2) (Gp2.dst 0) = 1 := by
  rw [Gp2_dst]; decide

theorem Gp2_find_ne : findOf (id : Fin 2 → Fin 2) (Gp2.src 0) ≠
    findOf (id : Fin 2 → Fin 2) (Gp2.dst 0) := by
  rw [Gp2_find0, Gp2_find1]; decide

/-- 第一条边连根：`1` 指向 `0`。 -/
theorem kpar_Gp2_one : ∀ x, kpar Gp2 [0] (id : Fin 2 → Fin 2) x = if x = 1 then 0 else x := by
  intro x
  rw [kpar, ite_eq_right Gp2_find_ne, kpar, Gp2_find0, Gp2_find1]
  simp [linkp]

/-- 第二条平行边被识别为环并丢弃（结果仍把 `1` 指向 `0`）。 -/
theorem kpar_Gp2_two :
    kpar Gp2 [0, 1] (id : Fin 2 → Fin 2) 1 = 0 := by
  rw [kpar, ite_eq_right Gp2_find_ne, kpar, Gp2_find0, Gp2_find1]
  have hsame : findOf (linkp (id : Fin 2 → Fin 2) 0 1) (Gp2.src 1) =
      findOf (linkp (id : Fin 2 → Fin 2) 0 1) (Gp2.dst 1) := by
    rw [Gp2_src, Gp2_dst]
    decide
  rw [ite_eq_left hsame, kpar]
  decide

/-- 折叠后的无环性（见证实例）。 -/
theorem kpar_Gp2_acyclic : OrbitAcyclic (kpar Gp2 [0, 1] (id : Fin 2 → Fin 2)) :=
  kpar_orbitAcyclic Gp2 [0, 1] id id_orbitAcyclic

end DLMST