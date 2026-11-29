import DLMST.KruskalUF

/-!
# 第三百二十五批：B2 第八块——并查集折叠与 `Conn` 的语义对接

第 324 批的 `kpar` 只是一条父函数链；本批把它与「用了哪些边、连通了谁」接上：

* 轨道工具：`orbit_stab`（不动点后轨道冻结）、`orbit_of_fix`、`findOf_of_fix`、
  **`findOf_par`**（父步不改根）、`findOf_orbit`、**`findOf_eq_of_reach_fix`**
  （根唯一：从 `x` 能走到的不动点就是 `findOf x`）、**`findOf_eq_iff_meet`**
  （根相同 ⟺ 两条轨道相遇）；
* **`findOf_linkp`**：连根后 `findOf' x = if findOf x = b then a else findOf x`
  （首次命中 `b` 于最小 `j`，`j = |V|` 时与 `findOf'` 的不动点性矛盾）；
* `kfold G l p F`：同时携带父函数与**接受边集**（`Finset E`）的 Kruskal 折叠；
* **`kfold_step_inv`**：一步的不变式保持——接受 `e` 后
  `Conn G (insert e F) u v ↔ findOf' u = findOf' v`（两方向：一边沿 `Conn` 推导，
  一边沿 `p'` 轨道逐步走）；
* **`kfold_conn` / `kruskal_conn`**：折叠结束（从 `id, ∅` 出发）后
  `Conn G F u v ↔ findOf p u = findOf p v`——「`find u = find v` ⟺ 连通」；
* **`kfold_forest` / `kruskal_forest`**：接受边集是**森林**（每次接受都用
  `IsForest.add` 的「不连通」前提，该前提恰是不变式读出的「根不同」）；
* `kfold_accept_iff`：在任意中间状态，「根同」⟺「该边两端在 `F` 中已连通」，
  即**被丢弃 ⟺ 成环**；
* 见证：两点平行边——首边接受后 `0`、`1` 连通（`kruskal_Gp2_conn`），
  第二条平行边判为环（`kruskal_Gp2_parallel`），最终边集仍只有首边。

诚实边界：本批只对接「根相等 ⟺ `Conn`」与森林性；**Kruskal 选最小权边的交换论证**
（`IsMSFOf` 的最优性）未写；路径压缩与逆 Ackermann 分摊未写；`selAt`/调度/驱动仍
非可执行。义务 4 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ## 轨道与查找的根唯一性 -/

/-- 到达不动点后轨道冻结。 -/
theorem orbit_stab (p : V → V) {k : ℕ} {x : V}
    (hfix : p (orbit p k x) = orbit p k x) :
    ∀ m, k ≤ m → orbit p m x = orbit p k x := by
  intro m hm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction t with
  | zero => rw [Nat.add_zero]
  | succ t ih =>
    rw [Nat.add_succ, orbit_succ, ih (by omega), hfix]

/-- 不动点的轨道恒等于自身。 -/
theorem orbit_of_fix (p : V → V) {r : V} (hr : p r = r) : ∀ k, orbit p k r = r := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [orbit_succ, ih, hr]

theorem findOf_of_fix (p : V → V) {r : V} (hr : p r = r) : findOf p r = r := by
  unfold findOf
  exact orbit_of_fix p hr _

/-- 恒等父函数无环。 -/
theorem orbitAcyclic_id : OrbitAcyclic (id : V → V) := by
  intro x k _ _
  rfl

theorem orbit_id (x : V) : ∀ k, orbit (id : V → V) k x = x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [orbit_succ, ih]; rfl

theorem findOf_id (x : V) : findOf (id : V → V) x = x := by
  unfold findOf
  exact orbit_id x _

/-- **父步不改根**。 -/
theorem findOf_par (p : V → V) (hac : OrbitAcyclic p) (x : V) :
    findOf p (p x) = findOf p x := by
  have hfix' : p (orbit p (Fintype.card V) x) = orbit p (Fintype.card V) x :=
    findOf_fix p hac x
  have h1 := orbit_add p 1 (Fintype.card V) x
  rw [orbit_one] at h1
  rw [show 1 + Fintype.card V = Fintype.card V + 1 by omega, orbit_succ, hfix'] at h1
  exact h1.symm

/-- 根唯一：从 `x` 能走到的不动点就是 `findOf x`。 -/
theorem findOf_eq_of_reach_fix (p : V → V) (hac : OrbitAcyclic p) {x r : V}
    (hr : p r = r) (h : ∃ i, orbit p i x = r) : findOf p x = r := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨k, hk, hfix⟩ := orbit_exists_fix p hac x
  have hkfind : findOf p x = orbit p k x := by
    unfold findOf
    exact orbit_stab p hfix (Fintype.card V) hk
  have hrr : ∀ t, orbit p t r = r := orbit_of_fix p hr
  by_cases hik : i ≤ k
  · have hk_eq : orbit p k x = r := by
      rw [← Nat.add_sub_of_le hik, orbit_add, hi, hrr]
    rw [hkfind, hk_eq]
  · have hki : k ≤ i := by omega
    have hki_eq : orbit p i x = orbit p k x := orbit_stab p hfix i hki
    rw [hi] at hki_eq
    rw [hkfind, ← hki_eq]

/-- 沿轨道移动不改根。 -/
theorem findOf_orbit (p : V → V) (hac : OrbitAcyclic p) (i : ℕ) (x : V) :
    findOf p (orbit p i x) = findOf p x := by
  have hfix := findOf_fix p hac (orbit p i x)
  have hreach : ∃ t, orbit p t x = findOf p (orbit p i x) :=
    ⟨i + Fintype.card V, by rw [orbit_add]; rfl⟩
  exact (findOf_eq_of_reach_fix p hac hfix hreach).symm

/-- 根相同 ⟺ 两条轨道相遇。 -/
theorem findOf_eq_iff_meet (p : V → V) (hac : OrbitAcyclic p) (u v : V) :
    findOf p u = findOf p v ↔ ∃ i j, orbit p i u = orbit p j v := by
  constructor
  · intro h; exact ⟨Fintype.card V, Fintype.card V, h⟩
  · intro ⟨i, j, h⟩
    rw [← findOf_orbit p hac i u, h, findOf_orbit p hac j v]

/-! ## 一次连根之后的查找 -/

/-- **连根后的根**：`b` 这棵树并入 `a`。 -/
theorem findOf_linkp (p : V → V) {a b : V} (ha : p a = a) (hb : p b = b)
    (hab : a ≠ b) (hac : OrbitAcyclic p) (x : V) :
    findOf (linkp p a b) x = if findOf p x = b then a else findOf p x := by
  by_cases hxb : findOf p x = b
  · -- 首次命中 `b` 于最小 `j`，此后一步蹦到 `a`
    rw [ite_eq_left hxb]
    have hne : ∃ k, orbit p k x = b := ⟨Fintype.card V, hxb⟩
    let j := Nat.find hne
    have hjP : orbit p j x = b := Nat.find_spec hne
    have hjle : j ≤ Fintype.card V := Nat.find_min' hne hxb
    have hjmin : ∀ i, i < j → orbit p i x ≠ b := by
      intro i hi hP
      exact Nat.find_min hne hi hP
    have hhit : orbit (linkp p a b) j x = b := by
      rw [orbit_linkp_of_avoid p a b j x hjmin, hjP]
    have hjlt : j < Fintype.card V := by
      rcases Nat.lt_or_ge j (Fintype.card V) with h | h
      · exact h
      · exfalso
        have hjV : j = Fintype.card V := by omega
        have hfix' := findOf_fix (linkp p a b) (linkp_orbitAcyclic p hac ha hab) x
        unfold findOf at hfix'
        rw [← hjV] at hfix'
        rw [hhit, linkp_b] at hfix'
        exact hab hfix'
    have hstep : orbit (linkp p a b) (j + 1) x = a := by
      rw [orbit_succ, hhit, linkp_b]
    have hstab' : ∀ t, orbit (linkp p a b) (j + 1 + t) x = a := by
      intro t
      induction t with
      | zero => simpa using hstep
      | succ t ih =>
        rw [Nat.add_succ, orbit_succ, ih, linkp_of_ne p hab, ha]
    have hle : j + 1 ≤ Fintype.card V := by omega
    unfold findOf
    rw [← Nat.add_sub_of_le hle]
    exact hstab' _
  · -- 轨道从不碰 `b`，`linkp` 与原函数逐点相同
    rw [ite_eq_right hxb]
    have havoid : ∀ i, i < Fintype.card V → orbit p i x ≠ b := by
      intro i hi hP
      have hstab := orbit_stab p (k := i) (x := x) (by rw [hP, hb])
        (Fintype.card V) (by omega)
      exact hxb (by unfold findOf; rw [hstab, hP])
    unfold findOf
    exact orbit_linkp_of_avoid p a b (Fintype.card V) x havoid

/-! ## 折叠与不变式 -/

/-- 携带父函数与接受边集的 Kruskal 折叠。 -/
def kfold (G : WGraph V E) : List E → (V → V) → Finset E → (V → V) × Finset E
  | [], p, F => (p, F)
  | e :: es, p, F =>
    if findOf p (G.src e) = findOf p (G.dst e) then kfold G es p F
    else kfold G es (linkp p (findOf p (G.src e)) (findOf p (G.dst e))) (insert e F)

/-- **一步的不变式保持**（接受一条不成环的边）。 -/
theorem kfold_step_inv (G : WGraph V E) {p : V → V} {F : Finset E} {e : E}
    (hp : OrbitAcyclic p)
    (hinv : ∀ u v, Conn G F u v ↔ findOf p u = findOf p v)
    (hne : findOf p (G.src e) ≠ findOf p (G.dst e)) :
    OrbitAcyclic (linkp p (findOf p (G.src e)) (findOf p (G.dst e))) ∧
    ∀ u v, Conn G (insert e F) u v ↔
      findOf (linkp p (findOf p (G.src e)) (findOf p (G.dst e))) u =
      findOf (linkp p (findOf p (G.src e)) (findOf p (G.dst e))) v := by
  set a := findOf p (G.src e) with ha
  set b := findOf p (G.dst e) with hb
  have hra : p a = a := by rw [ha]; exact findOf_fix p hp _
  have hrb : p b = b := by rw [hb]; exact findOf_fix p hp _
  have hab : a ≠ b := by rw [ha, hb]; exact hne
  have hac' : OrbitAcyclic (linkp p a b) := linkp_orbitAcyclic p hp hra hab
  refine ⟨hac', ?_⟩
  intro u v
  constructor
  · -- `Conn` ⟹ 根相同
    intro hc
    induction hc with
    | refl w => rfl
    | step f hf =>
      rcases Finset.mem_insert.mp hf with hfe | hfF
      · rw [hfe] at *
        have h1 : findOf (linkp p a b) (G.src e) = a := by
          rw [findOf_linkp p hra hrb hab hp, ite_eq_right (by rw [← ha]; exact hab), ha.symm]
        have h2 : findOf (linkp p a b) (G.dst e) = a := by
          rw [findOf_linkp p hra hrb hab hp, ite_eq_left hb.symm]
        rw [h1, h2]
      · have heq : findOf p (G.src f) = findOf p (G.dst f) :=
          (hinv (G.src f) (G.dst f)).mp (Conn.step f hfF)
        simp only [findOf_linkp p hra hrb hab hp, heq]
    | symm h ih => exact ih.symm
    | trans h1 h2 ih1 ih2 => exact ih1.trans ih2
  · -- 根相同 ⟹ `Conn`：沿 `p'` 轨道逐步走
    intro hfin
    have hstepconn : ∀ y, Conn G (insert e F) y (linkp p a b y) := by
      intro y
      by_cases hyb : y = b
      · subst hyb
        rw [linkp_b]
        have h1 : Conn G (insert e F) b (G.dst e) :=
          Conn.symm (Conn.mono (Finset.subset_insert e F)
            ((hinv (G.dst e) b).mpr (by rw [hb.symm]; exact (findOf_of_fix p hrb).symm)))
        have h2 : Conn G (insert e F) (G.dst e) (G.src e) :=
          Conn.symm (Conn.step e (Finset.mem_insert_self e F))
        have h3 : Conn G (insert e F) (G.src e) a :=
          Conn.mono (Finset.subset_insert e F)
            ((hinv (G.src e) a).mpr (by rw [ha.symm]; exact (findOf_of_fix p hra).symm))
        exact Conn.trans h1 (Conn.trans h2 h3)
      · rw [linkp_of_ne p hyb]
        exact Conn.mono (Finset.subset_insert e F) ((hinv y (p y)).mpr (findOf_par p hp y).symm)
    have hchain : ∀ (k : ℕ) (x : V), Conn G (insert e F) x (orbit (linkp p a b) k x) := by
      intro k
      induction k with
      | zero => intro x; rw [orbit_zero]; exact Conn.refl x
      | succ k ih =>
        intro x
        rw [orbit_succ]
        exact Conn.trans (ih x) (hstepconn _)
    have h1 : Conn G (insert e F) u (findOf (linkp p a b) u) := hchain (Fintype.card V) u
    have h2 : Conn G (insert e F) v (findOf (linkp p a b) v) := hchain (Fintype.card V) v
    rw [← hfin] at h2
    exact Conn.trans h1 (Conn.symm h2)

/-- 折叠保持「根相等 ⟺ `Conn`」。 -/
theorem kfold_conn (G : WGraph V E) :
    ∀ (l : List E) (p : V → V) (F : Finset E), OrbitAcyclic p →
      (∀ u v, Conn G F u v ↔ findOf p u = findOf p v) →
      ∀ u v, Conn G (kfold G l p F).2 u v ↔
        findOf (kfold G l p F).1 u = findOf (kfold G l p F).1 v := by
  intro l
  induction l with
  | nil => intro p F _ hinv u v; exact hinv u v
  | cons e es ih =>
    intro p F hp hinv u v
    by_cases hsame : findOf p (G.src e) = findOf p (G.dst e)
    · rw [kfold, ite_eq_left hsame]
      exact ih p F hp hinv u v
    · rw [kfold, ite_eq_right hsame]
      obtain ⟨hac', hnew⟩ := kfold_step_inv G hp hinv hsame
      exact ih _ _ hac' hnew u v

/-- 折叠保持森林性。 -/
theorem kfold_forest (G : WGraph V E) :
    ∀ (l : List E) (p : V → V) (F : Finset E), OrbitAcyclic p →
      (∀ u v, Conn G F u v ↔ findOf p u = findOf p v) → IsForest G F →
      IsForest G (kfold G l p F).2 := by
  intro l
  induction l with
  | nil => intro p F _ _ hF; exact hF
  | cons e es ih =>
    intro p F hp hinv hF
    by_cases hsame : findOf p (G.src e) = findOf p (G.dst e)
    · rw [kfold, ite_eq_left hsame]
      exact ih p F hp hinv hF
    · rw [kfold, ite_eq_right hsame]
      obtain ⟨hac', hnew⟩ := kfold_step_inv G hp hinv hsame
      refine ih _ _ hac' hnew (IsForest.add hF ?_ ?_)
      · intro hsd
        exact hsame (by rw [hsd])
      · intro hconn
        exact hsame ((hinv _ _).mp hconn)

/-- 在任意中间状态，「根同」⟺「该边成环」。 -/
theorem kfold_accept_iff (G : WGraph V E) (p : V → V) (F : Finset E) (e : E)
    (_hp : OrbitAcyclic p)
    (hinv : ∀ u v, Conn G F u v ↔ findOf p u = findOf p v) :
    (findOf p (G.src e) = findOf p (G.dst e)) ↔ Conn G F (G.src e) (G.dst e) :=
  (hinv _ _).symm

/-! ## 从空集出发 -/

/-- 从空边集、恒等父函数出发的 Kruskal。 -/
def kruskal (G : WGraph V E) (l : List E) : (V → V) × Finset E :=
  kfold G l id ∅

/-- **主定理**：接受边集与根函数互为刻画。 -/
theorem kruskal_conn (G : WGraph V E) (l : List E) (u v : V) :
    Conn G (kruskal G l).2 u v ↔ findOf (kruskal G l).1 u = findOf (kruskal G l).1 v := by
  refine kfold_conn G l id ∅ orbitAcyclic_id ?_ u v
  intro x y
  constructor
  · intro h; rw [conn_empty_eq h, findOf_id]
  · intro h
    rw [findOf_id, findOf_id] at h
    rw [h]
    exact Conn.refl y

/-- 接受边集是森林。 -/
theorem kruskal_forest (G : WGraph V E) (l : List E) : IsForest G (kruskal G l).2 := by
  refine kfold_forest G l id ∅ orbitAcyclic_id ?_ IsForest.empty
  intro x y
  constructor
  · intro h; rw [conn_empty_eq h, findOf_id]
  · intro h
    rw [findOf_id, findOf_id] at h
    rw [h]
    exact Conn.refl y

/-! ## 见证：两点平行边 -/

/-- 首边接受后 `0`、`1` 连通。 -/
theorem kruskal_Gp2_conn : Conn Gp2 (kruskal Gp2 [0, 1]).2 0 1 := by
  rw [kruskal_conn]
  decide

/-- 处理完首边后，第二条平行边的两端根相同（将被丢弃）。 -/
theorem kruskal_Gp2_parallel :
    (findOf (kruskal Gp2 [0]).1 (Gp2.src 1) = findOf (kruskal Gp2 [0]).1 (Gp2.dst 1)) := by
  decide

end DLMST