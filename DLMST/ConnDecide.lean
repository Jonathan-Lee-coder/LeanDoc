import DLMST.KruskalMsfOf

/-!
# 第三百一十七批：B2 第一块——连通判定可计算，Kruskal 核心可执行（ConnDecide）

B2（「线性时间」的机检）卡在两处：没有 RAM 代价模型、没有可执行实现（`K`／`step` 的
`if ¬ Conn` 走 `Classical.propDecidable`，故整条扫描链 `noncomputable`）。本批把第二处的
**核心决策**消掉：

* `grow`／`reachN`／`reachC`——可计算的闭包：从 `{a}` 出发，每轮把「有一端已在集合里」的
  边的两端加进来，迭代 `|V|` 轮；
* **`reachC_fixpoint`**——`|V|` 轮后闭包是不动点。证明是计数论证：若某轮集合不变，
  则此后永远不变（迭代是确定的）；若 `i ≤ |V|` 的每一轮都变，则 `|reachN (|V|+1) {a}| ≥ |V|+1`，
  与 `⊆ univ` 矛盾；
* **`reachC_iff`**——`v ∈ reachC G F a ↔ Conn G F a v`（可靠性逐轮归纳；完备性走
  「不动点两侧端点同进同出」的等价类归纳）；
* **`instDecidableConn`**——`Decidable (Conn G F u v)` 由闭包成员测试给出（判定码可计算）；
* **`stepK`／`KK`**——用成员测试取代 `if ¬ Conn` 的 Kruskal 步与累加器，`stepK_eq`／
  `KK_eq_K` 证明与 `step`／`K` 相等；于是 **`isMSFOf_KK`**（排序扫描的可执行输出是所扫
  边集的 MSF）与 `exists_isMSFOf_KK` 成立；
* `decide` 见证：三点路径图上闭包与 Kruskal 步的内核计算；以及闭包判定与 `Conn` 判定的一致。

如实口径：这只把**扫描决策**从 `Classical` 里解放出来；`selAt`／调度／驱动仍 `noncomputable`，
单位代价 RAM 模型仍未写（自建实现层）。「论文的线性时间已被机检」仍不成立——原因是论文从比较
计数到时间的桥（[PR02] 归约）是外部引用、未机检（义务 4 排除），不是本层的 RAM 模型。义务 4 不在范围。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-! ### 1. 可计算闭包 -/

/-- 一轮闭包：保留 `s`，并把「有一端在 `s` 里」的 `F` 边的两端都加进来。 -/
def grow (G : WGraph V E) (s : Finset V) (F : Finset E) : Finset V :=
  s ∪ F.biUnion (fun e =>
    if G.src e ∈ s ∨ G.dst e ∈ s then {G.src e, G.dst e} else ∅)

/-- 逐轮迭代（燃料显式）。 -/
def reachN (G : WGraph V E) (F : Finset E) : ℕ → Finset V → Finset V
  | 0, s => s
  | n + 1, s => grow G (reachN G F n s) F

/-- `|V|` 轮闭包：`a` 的可达顶点集（可计算）。 -/
def reachC (G : WGraph V E) (F : Finset E) (a : V) : Finset V :=
  reachN G F (Fintype.card V) {a}

theorem grow_subset_self (G : WGraph V E) (s : Finset V) (F : Finset E) :
    s ⊆ grow G s F :=
  Finset.subset_union_left

theorem grow_mono (G : WGraph V E) {F : Finset E} {s t : Finset V} (h : s ⊆ t) :
    grow G s F ⊆ grow G t F := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact Finset.mem_union.mpr (Or.inl (h hv))
  · obtain ⟨e, heF, hve⟩ := Finset.mem_biUnion.mp hv
    refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨e, heF, ?_⟩))
    by_cases hc : G.src e ∈ s ∨ G.dst e ∈ s
    · have hc' : G.src e ∈ t ∨ G.dst e ∈ t :=
        hc.elim (fun h1 => Or.inl (h h1)) (fun h2 => Or.inr (h h2))
      simpa [if_pos hc, if_pos hc'] using hve
    · rw [if_neg hc] at hve
      exact absurd hve (by simp)

theorem reachN_mono_fuel (G : WGraph V E) (F : Finset E) (n : ℕ) (s : Finset V) :
    reachN G F n s ⊆ reachN G F (n + 1) s := by
  induction n generalizing s with
  | zero => exact grow_subset_self G s F
  | succ n ih => exact grow_mono G (ih s)

theorem reachN_mono_fuel_le (G : WGraph V E) (F : Finset E) {m n : ℕ} (h : m ≤ n)
    (s : Finset V) : reachN G F m s ⊆ reachN G F n s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    exact Finset.Subset.trans ih (reachN_mono_fuel G F (m + k) s)

/-- **可靠性**：闭包里的每个顶点都从 `a` 可达。 -/
theorem reachN_sound (G : WGraph V E) (F : Finset E) (a : V) :
    ∀ (n : ℕ) (s : Finset V), (∀ v ∈ s, Conn G F a v) →
      ∀ v ∈ reachN G F n s, Conn G F a v := by
  intro n
  induction n with
  | zero => intro s hs v hv; exact hs v hv
  | succ n ih =>
    intro s hs v hv
    have hrec : ∀ w ∈ reachN G F n s, Conn G F a w := fun w hw => ih s hs w hw
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hrec v hv
    · obtain ⟨e, heF, hve⟩ := Finset.mem_biUnion.mp hv
      by_cases hc : G.src e ∈ reachN G F n s ∨ G.dst e ∈ reachN G F n s
      · rw [if_pos hc] at hve
        have hstep : Conn G F (G.src e) (G.dst e) := Conn.step e heF
        rcases Finset.mem_insert.mp hve with rfl | hve
        · rcases hc with hs1 | hs1
          · exact hrec _ hs1
          · exact Conn.trans (hrec _ hs1) (Conn.symm hstep)
        · rw [Finset.mem_singleton.mp hve]
          rcases hc with hs1 | hs1
          · exact Conn.trans (hrec _ hs1) hstep
          · exact hrec _ hs1
      · rw [if_neg hc] at hve
        exact absurd hve (by simp)

/-- **不动点处的端点进出**：若 `s` 是闭包的不动点，则每条 `F` 边的两端在 `s` 里同进同出。 -/
theorem grow_iff_endpoints (G : WGraph V E) {F : Finset E} {s : Finset V}
    (hfix : grow G s F = s) {e : E} (he : e ∈ F) :
    (G.src e ∈ s → G.dst e ∈ s) ∧ (G.dst e ∈ s → G.src e ∈ s) := by
  have hboth : ∀ x : V, x ∈ s → (x = G.src e ∨ x = G.dst e) →
      ∀ y ∈ ({G.src e, G.dst e} : Finset V), y ∈ s := by
    intro x hx hxend y hy
    have hcond : G.src e ∈ s ∨ G.dst e ∈ s := by
      rcases hxend with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
    have hsub : ({G.src e, G.dst e} : Finset V) ⊆ s := by
      have hmem : ({G.src e, G.dst e} : Finset V) ⊆ grow G s F := by
        intro z hz
        exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_biUnion.mpr ⟨e, he, by rw [if_pos hcond]; exact hz⟩))
      rwa [hfix] at hmem
    exact hsub hy
  constructor
  · intro hsrc
    exact hboth _ hsrc (Or.inl rfl) _
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl)))
  · intro hdst
    exact hboth _ hdst (Or.inr rfl) _ (Finset.mem_insert.mpr (Or.inl rfl))

/-- 一旦某轮不变，此后永远不变（迭代是确定的）。 -/
theorem reachN_stable_of_fix (G : WGraph V E) (F : Finset E) {s : Finset V} {i : ℕ}
    (hfix : grow G (reachN G F i s) F = reachN G F i s) :
    ∀ j : ℕ, reachN G F (i + j) s = reachN G F i s := by
  intro j
  induction j with
  | zero => rw [Nat.add_zero]
  | succ j ih =>
    have hstep : reachN G F (i + (j + 1)) s = grow G (reachN G F (i + j) s) F := by
      rw [Nat.add_succ]
      rfl
    rw [hstep, ih, hfix]

/-- **`|V|` 轮闭包是不动点**（计数论证）。 -/
theorem reachC_fixpoint (G : WGraph V E) (F : Finset E) (a : V) :
    grow G (reachC G F a) F = reachC G F a := by
  set N := Fintype.card V with hN
  change grow G (reachN G F N {a}) F = reachN G F N {a}
  by_contra hne
  have hstrictV : reachN G F (N + 1) {a} ≠ reachN G F N {a} := by
    intro h
    exact hne h
  have hstrict : ∀ i, i ≤ N → reachN G F (i + 1) {a} ≠ reachN G F i {a} := by
    intro i hi heq
    have hfixi : grow G (reachN G F i {a}) F = reachN G F i {a} := heq
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    have h1 : reachN G F N {a} = reachN G F i {a} := by
      rw [hk]
      exact reachN_stable_of_fix G F hfixi k
    have h2 : reachN G F (N + 1) {a} = reachN G F i {a} := by
      have hk1 : N + 1 = i + (k + 1) := by omega
      rw [hk1]
      exact reachN_stable_of_fix G F hfixi (k + 1)
    exact hstrictV (h2.trans h1.symm)
  have hcard : ∀ n, n ≤ N + 1 →
      (reachN G F 0 {a}).card + n ≤ (reachN G F n {a}).card := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      have hn' : n ≤ N := by omega
      have hsub := reachN_mono_fuel G F n ({a} : Finset V)
      have hne' : reachN G F n {a} ≠ reachN G F (n + 1) {a} :=
        fun h => hstrict n hn' h.symm
      have hlt : (reachN G F n {a}).card < (reachN G F (n + 1) {a}).card := by
        rcases lt_or_ge (reachN G F n {a}).card (reachN G F (n + 1) {a}).card with h | h
        · exact h
        · exact absurd (Finset.eq_of_subset_of_card_le hsub h) hne'
      have ih' := ih (by omega)
      omega
  have hbig := hcard (N + 1) (le_refl _)
  have h0 : (reachN G F 0 {a}).card = 1 := by
    change ({a} : Finset V).card = 1
    simp
  have hle : (reachN G F (N + 1) {a}).card ≤ N := by
    calc (reachN G F (N + 1) {a}).card
        ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = N := by rw [Finset.card_univ, hN]
  omega

/-- **等价类**：`Conn` 相连的两个顶点在闭包里同进同出。 -/
theorem mem_reachC_iff_of_conn (G : WGraph V E) (F : Finset E) (a : V) {u v : V}
    (h : Conn G F u v) : (u ∈ reachC G F a ↔ v ∈ reachC G F a) := by
  have hfix := reachC_fixpoint G F a
  have hpair : ∀ {e : E}, e ∈ F →
      (G.src e ∈ reachC G F a → G.dst e ∈ reachC G F a) ∧
        (G.dst e ∈ reachC G F a → G.src e ∈ reachC G F a) :=
    fun he => grow_iff_endpoints G hfix he
  induction h with
  | refl v => exact Iff.rfl
  | step e he => exact ⟨(hpair he).1, (hpair he).2⟩
  | symm h ih => exact ih.symm
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

/-- **可达性判定正确**：闭包成员 ⟺ `Conn`。 -/
theorem reachC_iff (G : WGraph V E) (F : Finset E) (a v : V) :
    v ∈ reachC G F a ↔ Conn G F a v := by
  constructor
  · intro hv
    refine reachN_sound G F a (Fintype.card V) {a} ?_ v hv
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    exact Conn.refl a
  · intro h
    have hiff := mem_reachC_iff_of_conn G F a h
    have ha : a ∈ reachC G F a :=
      reachN_mono_fuel_le G F (Nat.zero_le _) {a} (Finset.mem_singleton.mpr rfl)
    exact hiff.mp ha

/-- **连通判定**：由闭包成员测试给出（判定码是计算，证明部分只作传输）。 -/
instance instDecidableConn (G : WGraph V E) (F : Finset E) (u v : V) :
    Decidable (Conn G F u v) :=
  decidable_of_iff (v ∈ reachC G F u) (reachC_iff G F u v)

/-! ### 2. 可执行的 Kruskal 步与累加器 -/

/-- 用闭包成员测试取代 `if ¬ Conn` 的 Kruskal 步（可计算）。 -/
def stepK (G : WGraph V E) (F : Finset E) (e : E) : Finset E :=
  if G.dst e ∈ reachC G F (G.src e) then F else insert e F

/-- 可计算的 Kruskal 累加器。 -/
def KK (G : WGraph V E) (l : List E) (F : Finset E) : Finset E :=
  l.foldl (fun acc e => stepK G acc e) F

theorem stepK_eq (G : WGraph V E) (F : Finset E) (e : E) :
    stepK G F e = step G F e := by
  by_cases h : ¬ Conn G F (G.src e) (G.dst e)
  · have hmem : G.dst e ∉ reachC G F (G.src e) :=
      fun hin => h ((reachC_iff G F (G.src e) (G.dst e)).mp hin)
    rw [stepK, if_neg hmem, step_accept G F e h]
  · have hmem : G.dst e ∈ reachC G F (G.src e) :=
      (reachC_iff G F (G.src e) (G.dst e)).mpr (not_not.mp h)
    rw [stepK, if_pos hmem, step_reject G F e (not_not.mp h)]

/-- 与 `step_eq_or_conn` 同形的两分支（可计算版）。 -/
theorem stepK_eq_or_conn (G : WGraph V E) (F : Finset E) (e : E) :
    (stepK G F e = F ∧ Conn G F (G.src e) (G.dst e)) ∨
      (stepK G F e = insert e F ∧ ¬ Conn G F (G.src e) (G.dst e)) := by
  by_cases h : G.dst e ∈ reachC G F (G.src e)
  · exact Or.inl ⟨if_pos h, (reachC_iff G F (G.src e) (G.dst e)).mp h⟩
  · exact Or.inr ⟨if_neg h, fun hc => h ((reachC_iff G F (G.src e) (G.dst e)).mpr hc)⟩

theorem KK_eq_K (G : WGraph V E) : ∀ (l : List E) (F : Finset E), KK G l F = K G l F
  | [], F => rfl
  | a :: as, F => by
    have h1 : KK G (a :: as) F = KK G as (stepK G F a) := rfl
    have h2 : K G (a :: as) F = K G as (step G F a) := rfl
    rw [h1, h2, stepK_eq, KK_eq_K G as (step G F a)]

/-- 排序扫描的可执行输出是所扫边集的 MSF。 -/
theorem isMSFOf_KK (G : WGraph V E) [LinearOrder E] (l : List E)
    (hsorted : Sorted G l) : IsMSFOf G l.toFinset (KK G l ∅) := by
  rw [KK_eq_K]
  exact isMSFOf_K l hsorted

/-- 每个有限带权图都有排序列表，使可计算 Kruskal 输出是全边集的 MSF。 -/
theorem exists_isMSFOf_KK (G : WGraph V E) [LinearOrder E] :
    ∃ l : List E, Sorted G l ∧ IsMSFOf G (Finset.univ : Finset E) (KK G l ∅) := by
  obtain ⟨l, hl, hfull⟩ := sortedScan_spec (G := G)
  have hS : l.toFinset = (Finset.univ : Finset E) := by
    ext e
    rw [List.mem_toFinset]
    exact ⟨fun _ => Finset.mem_univ e, fun _ => hfull e⟩
  exact ⟨l, hl, by rw [← hS]; exact isMSFOf_KK G l hl⟩

/-! ### 3. 内核计算见证（`decide`，不是 `#eval` 打印） -/

/-- 三点路径图：`0: 0—1`、`1: 1—2`，权重全 `0`。 -/
def Gpc : WGraph (Fin 3) (Fin 2) where
  endpoints e := if e = 0 then (0, 1) else (1, 2)
  weight _ := 0

@[simp] theorem Gpc_src0 : Gpc.src (0 : Fin 2) = 0 := by simp [WGraph.src, Gpc]
@[simp] theorem Gpc_dst0 : Gpc.dst (0 : Fin 2) = 1 := by simp [WGraph.dst, Gpc]
@[simp] theorem Gpc_src1 : Gpc.src (1 : Fin 2) = 1 := by simp [WGraph.src, Gpc]
@[simp] theorem Gpc_dst1 : Gpc.dst (1 : Fin 2) = 2 := by simp [WGraph.dst, Gpc]

/-- 一轮之后 `1` 在闭包里。 -/
example : (1 : Fin 3) ∈ reachC Gpc ({0} : Finset (Fin 2)) (0 : Fin 3) := by decide

/-- 两轮之后 `2` 也在闭包里。 -/
example : (2 : Fin 3) ∈ reachC Gpc ({0, 1} : Finset (Fin 2)) (0 : Fin 3) := by decide

/-- 只扫边 `0` 时 `2` 不可达。 -/
example : (2 : Fin 3) ∉ reachC Gpc ({0} : Finset (Fin 2)) (0 : Fin 3) := by decide

/-- Kruskal 步在「尚未连通」时插入。 -/
example : stepK Gpc (∅ : Finset (Fin 2)) (0 : Fin 2) = {0} := by decide

/-- Kruskal 步在「已连通」时插入另一条边。 -/
example : stepK Gpc ({0} : Finset (Fin 2)) (1 : Fin 2) = {0, 1} := by decide

/-- 扫描两条边：两条全收（路径是森林），可计算输出 `{0,1}`。 -/
example : KK Gpc [0, 1] (∅ : Finset (Fin 2)) = {0, 1} := by decide

/-- 闭包判定与 `Conn` 判定一致（内核计算的一条实例）。 -/
example : Conn Gpc ({0, 1} : Finset (Fin 2)) (0 : Fin 3) (2 : Fin 3) := by decide

end DLMST