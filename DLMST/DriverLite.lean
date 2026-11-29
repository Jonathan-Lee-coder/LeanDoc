import DLMST.SpokeFsp

/-!
# 第三百四十五批：`DriverLite`——去掉总供给的忠实驱动

第三百四十三批机检反驳了 `DriverCall.hsupply`（每个顶点每轮都有批次内、森林外的入射边）：
叶子边实例上驱动结构为空（`no_driverCall_Gtree2`）。第三百四十四批把 `hFsp` 从供给解耦。
本批给出**不再要求总供给**的驱动结构 `DriverLite`：字段与 `DriverCall` 相同，去掉 `hsupply`。

* 所有**不依赖供给**的导出照原样重建：`sc`／`sc_cover`／`cls`／`roundData`／`roundData_F`／
  `sched`／`history`／`history_consistent`／`history_isForest`（证明逐字复用第 331 批的组件）；
* `hFsp` 改为**条件式**（第 344 批的形状）：`history_hFsp_of_spokeNotMem`（辐条不进森林 ⟹ `hFsp`）
  与 `history_hFsp_of_selNonempty`（逐顶点选择非空 ⟹ `hFsp`）；
* §3.5 计数把 `hadm` 显式化为假设：`Evidence.card_U_le_number_bound`（带 `hadm`）与
  `card_U_le_number_bound_of_selNonempty`（由选择非空导出 `hadm`）；
* **兼容性**：`DriverCall.toLite` 把旧结构嵌入新结构，`toLite_roundData`／`toLite_history` 是 `rfl`
  ——旧驱动上的全部下游定理对 `toLite R` 逐字可用；
* **非空性**：自环图上 `F = ∅`（`K` 对自环恒不动，`K_eq_of_loop`），于是 `adm := (· ∉ F)` 全真，
  选择非空；`Gloop` 上的显式 `DriverLite` 与其 `hFsp` 均机检——与第 343 批的树实例相映：
  供给不是普遍可满足的，但驱动结构本身不是空洞的。

**边界（诚实）**：本批重建的是结构层；论文的「辐条缺失」仍以「取一个非入射的默认边」建模
（`prefFind` 已区分），未把 `σ : V → Option E` 一等化；`hconn`／`hlift`／`hspokeW` 几何产出、
`hproj` 一般分支、`hBfroz`／`hret`／`hsub`、B6 一般调度、排序代价、均摊与义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **The driver without the total-supply field.**  Exactly the fields a recursive invocation
decides: the flat slot map, the shared portal set (within budget), the per-round spoke batches with
their quota.  No supply requirement — the spokes' avoidance of the forest is a hypothesis of the
theorems that need it (`history_hFsp_of_spokeNotMem`), not a field. -/
structure DriverLite (G : WGraph V E) (P : Finset V) (E₀ : Finset E) (t : ℕ) where
  slot : E → Fin (t ^ 2)
  Pp : Finset V
  hP' : Pp ⊆ P
  hbudget : 4 * (Fintype.card (Fin (t ^ 2)) * Pp.card) ≤ P.card
  hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P
  B : Fin t → Fin t → Finset E
  quota : ℕ
  hquota : 1 ≤ quota

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- The rounds' batch lists: round `k` scans the instance's edges of slot `k`, in weight order. -/
noncomputable def sc (R : DriverLite G P E₀ t) : ℕ → List E :=
  scanOfSlot R.slot P E₀

theorem sc_sub (R : DriverLite G P E₀ t) {k : ℕ} {e : E} (he : e ∈ R.sc k) : e ∈ E₀ :=
  scanOfSlot_sub R.slot P E₀ k he

theorem sc_cover (R : DriverLite G P E₀ t) {e : E} (he : e ∈ E₀) :
    ∃ k, k < t ^ 2 ∧ e ∈ R.sc k :=
  scanOfSlot_cover R.slot P E₀ he

/-- The classification the batches induce, into the single child of each round (`Fin 1`). -/
noncomputable def cls (R : DriverLite G P E₀ t) : E → Option (Fin (t ^ 2) × Fin 1) :=
  fun e => (Strategy.clsOf R.sc t e).map (fun r => (r, 0))

theorem cls_total (R : DriverLite G P E₀ t) {e : E} (he : e ∈ E₀) :
    ∃ p : Fin (t ^ 2) × Fin 1, R.cls e = some p := by
  obtain ⟨k, hk, hmem⟩ := R.sc_cover he
  have hex : ∃ k, k < t ^ 2 ∧ e ∈ R.sc k := ⟨k, hk, hmem⟩
  have hsome : ∃ p : Fin (t ^ 2), Strategy.clsOf R.sc t e = some p := by
    unfold Strategy.clsOf
    rw [dite_eq_left hex]
    exact ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hsome
  refine ⟨(p, 0), ?_⟩
  rw [cls, hp]
  rfl

/-- The call's round data: the scan's batches, the batch-induced classification, the portal set. -/
noncomputable def roundData (R : DriverLite G P E₀ t) : CallOut.RoundData G P E₀ (Fin 1) t :=
  CallOut.RoundData.ofScan (G := G) R.sc (fun k e he => R.sc_sub he) R.Pp R.cls R.hP'
    (by simpa using R.hbudget) R.hends (fun e he _ _ => R.cls_total he)

theorem roundData_F (R : DriverLite G P E₀ t) :
    R.roundData.F = preF (G := G) R.sc (t ^ 2) := by
  show Finset.univ.biUnion (fun r : Fin (t ^ 2) => preF (G := G) R.sc ((r : ℕ) + 1))
      = preF (G := G) R.sc (t ^ 2)
  exact biUnion_preF (sc := R.sc) t

theorem roundData_F_sub (R : DriverLite G P E₀ t) : R.roundData.F ⊆ E₀ := by
  rw [roundData_F]
  exact preF_subset_of_scan (fun k e he => R.sc_sub he) (t ^ 2)

section History

variable [Nonempty E]

/-- The schedule as the paper's pair index `ρ : E → [t]×[t]`. -/
noncomputable def sched (R : DriverLite G P E₀ t) : E → Fin t × Fin t :=
  fun e => (roundIdx t).symm (R.slot e)

theorem sched_slot (R : DriverLite G P E₀ t) (e : E) : roundIdx t (R.sched e) = R.slot e :=
  Equiv.apply_symm_apply (roundIdx t) (R.slot e)

/-- The call's history, read off the round data and the spoke batches. -/
noncomputable def history (R : DriverLite G P E₀ t) : History V E t :=
  historyOfTable R.roundData R.B (fun e => e ∉ R.roundData.F) R.quota

theorem history_consistent (R : DriverLite G P E₀ t) : R.history.Consistent (G := G) :=
  historyOfRoundData_consistent R.roundData _

theorem history_isForest (R : DriverLite G P E₀ t) :
    ∀ b i, IsForest G (R.history.forest b i) :=
  isForest_historyOfRoundData R.roundData _

/-- **`hFsp`, conditional on the spokes avoiding the kept forest** — the faithful interface
(the paper's `⊥ ∉ F`), no supply needed. -/
theorem history_hFsp_of_spokeNotMem (R : DriverLite G P E₀ t)
    (hspoke : ∀ (b i : Fin t) (v : V), R.history.spoke b i v ∉ R.roundData.F) :
    ∀ (b i : Fin t) (g : E), g ∈ R.history.forest b i → ¬ IsSpoke (R.history.spoke b i) g :=
  hFsp_of_spokes_notMem R.history R.roundData.F
    (fun b i => by
      show forestUpTo R.roundData (b, i) ⊆ R.roundData.F
      exact forestUpTo_sub R.roundData (b, i))
    hspoke

/-- **`hFsp`, from per-vertex selection nonemptiness**: every round's selection at every vertex is
nonempty, so each table entry is the minimum of a nonempty selection and avoids `F`. -/
theorem history_hFsp_of_selNonempty (R : DriverLite G P E₀ t)
    (hne : ∀ (i j : Fin t) (v : V),
      (selAt G (R.B i j) (fun x => x ∉ R.roundData.F) R.quota v).Nonempty) :
    ∀ (b i : Fin t) (g : E), g ∈ R.history.forest b i → ¬ IsSpoke (R.history.spoke b i) g := by
  refine history_hFsp_of_spokeNotMem R (fun b i v => ?_)
  show spokeTable (G := G) R.B (fun x => x ∉ R.roundData.F) R.quota b i v ∉ R.roundData.F
  exact spokeTable_notMem_of_nonempty R.B R.roundData.F R.quota b i v (hne b i v)

/-- The `hadm` premise of §3.5's table count, derived from selection nonemptiness: the table entry is
a batch edge at the vertex and avoids the kept forest. -/
theorem hadm_of_selNonempty (R : DriverLite G P E₀ t)
    (hne : ∀ (i j : Fin t) (v : V),
      (selAt G (R.B i j) (fun x => x ∉ R.roundData.F) R.quota v).Nonempty) :
    ∀ (i j : Fin t) (v : V), ∃ e ∈ Bv G v (R.B i j), e ∉ R.roundData.F := by
  intro i j v
  refine ⟨spokeTable (G := G) R.B (fun x => x ∉ R.roundData.F) R.quota i j v,
    (batchSpec_selAt G (R.B i j) (fun x => x ∉ R.roundData.F) R.quota).sel_sub v
      (spokeTable_mem (G := G) R.B (fun x => x ∉ R.roundData.F) R.quota i j v (hne i j v)),
    ?_⟩
  exact spokeTable_notMem_of_nonempty R.B R.roundData.F R.quota i j v (hne i j v)

/-- The ground-set enumerations the geometric family `A r` decodes against. -/
noncomputable def eN (R : DriverLite G P E₀ t) (b i : Fin t) :
    Ground G (R.history.spoke b i) (R.history.forest b i) ≃
      Fin (Fintype.card (Ground G (R.history.spoke b i) (R.history.forest b i))) :=
  Fintype.equivFin _

/-- **The sampling evidence of one call** (no supply; §3.5's count takes `hadm` separately). -/
structure Evidence (R : DriverLite G P E₀ t) where
  c : (r : Fin t × Fin t) → {e : E // R.sched e = r} → Pref
  hc : ∀ r, c r ∈ geomFamily (G := G) R.history R.sched R.eN r
  edge_ok : ∀ e ∈ E₀, ¬ supported G R.roundData.F e →
    R.history.errOf (fun e => c (R.sched e) ⟨e, rfl⟩) e (R.sched e)
  hlost : (R.history.lost R.sched : ℝ) * Real.log 2 ≤
    (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
      Real.sqrt ((Fintype.card E : ℝ) * (P.card : ℝ)) + 2 * (Fintype.card E : ℝ) / (t : ℝ)

/-- **§3.5's per-call count with an explicit admissibility premise.**  `hadm` is what total supply
used to provide; here it is a hypothesis (derivable from selection nonemptiness,
`card_U_le_number_bound_of_selNonempty`). -/
theorem Evidence.card_U_le_number_bound {R : DriverLite G P E₀ t} (Ev : Evidence R)
    (hadm : ∀ (i j : Fin t) (v : V), ∃ e ∈ Bv G v (R.B i j), e ∉ R.roundData.F)
    (ht : 2 ≤ t)
    (agree : ∀ (r : Fin t × Fin t) (x : {e : E // R.sched e = r}),
      x ∈ sampleSets ht R.sched (geomFamily (G := G) R.history R.sched R.eN) r →
      Ev.c (R.sched x.1) ⟨x.1, rfl⟩ = R.history.pref x.1 r.1 r.2) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((Fintype.card E : ℝ) * (P.card : ℝ)) +
        4 * (Fintype.card E : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_table R.roundData R.B R.quota R.hquota hadm R.sched R.eN
    Ev.c Ev.hc ht (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl Ev.edge_ok Ev.hlost agree

/-- **§3.5's per-call count from selection nonemptiness** — no supply hypothesis anywhere. -/
theorem Evidence.card_U_le_number_bound_of_selNonempty {R : DriverLite G P E₀ t} (Ev : Evidence R)
    (hne : ∀ (i j : Fin t) (v : V),
      (selAt G (R.B i j) (fun x => x ∉ R.roundData.F) R.quota v).Nonempty)
    (ht : 2 ≤ t)
    (agree : ∀ (r : Fin t × Fin t) (x : {e : E // R.sched e = r}),
      x ∈ sampleSets ht R.sched (geomFamily (G := G) R.history R.sched R.eN) r →
      Ev.c (R.sched x.1) ⟨x.1, rfl⟩ = R.history.pref x.1 r.1 r.2) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((Fintype.card E : ℝ) * (P.card : ℝ)) +
        4 * (Fintype.card E : ℝ) / (t : ℝ) :=
  Ev.card_U_le_number_bound (hadm_of_selNonempty R hne) ht agree

end History

end DriverLite

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **Every full driver is a lite driver** — the supply field is simply dropped. -/
def toLite (R : DriverCall G P E₀ t) : DriverLite G P E₀ t where
  slot := R.slot
  Pp := R.Pp
  hP' := R.hP'
  hbudget := R.hbudget
  hends := R.hends
  B := R.B
  quota := R.quota
  hquota := R.hquota

theorem toLite_roundData (R : DriverCall G P E₀ t) :
    R.toLite.roundData = R.roundData := rfl

theorem toLite_history [Nonempty E] (R : DriverCall G P E₀ t) :
    R.toLite.history = R.history := rfl

end DriverCall

/-! ## A non-vacuous lite driver: the self-loop graph

On a graph whose ends coincide everywhere, Kruskal never accepts (`step` rejects: the ends are `Conn.refl`),
so the kept forest is empty, `adm := (· ∉ F)` is vacuous, and selection nonemptiness holds. This is the
counterpart to batch 343's refutation: total supply is not universally satisfiable, but `DriverLite` is
not empty. -/

/-- A scan whose edges are all loops never changes the accumulator. -/
theorem K_eq_of_loop (es : List E) (F : Finset E)
    (h : ∀ e ∈ es, G.src e = G.dst e) : K G es F = F := by
  induction es generalizing F with
  | nil => rfl
  | cons a as ih =>
    rw [K_cons]
    have ha : G.src a = G.dst a := h a List.mem_cons_self
    have hstep : step G F a = F :=
      step_reject G F a (by rw [ha]; exact Conn.refl _)
    rw [hstep]
    exact ih F (fun e he => h e (List.mem_cons_of_mem a he))

/-- On an all-loop graph the prefix forests are all empty. -/
theorem preF_eq_empty_of_loop {sc : ℕ → List E}
    (h : ∀ (k : ℕ) (e : E), e ∈ sc k → G.src e = G.dst e) :
    ∀ k, preF (G := G) sc k = ∅ := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [preF_succ, ih]; exact K_eq_of_loop (sc k) ∅ (fun e he => h k e he)

/-- The one-vertex self-loop graph. -/
def Gloop : WGraph (Fin 1) (Fin 1) where
  endpoints _ := (0, 0)
  weight _ := 0

/-- A concrete lite driver on `Gloop`: one round, the whole edge set as the batch. -/
noncomputable def exLite : DriverLite Gloop (Finset.univ) (Finset.univ) 1 where
  slot := fun _ => 0
  Pp := ∅
  hP' := Finset.empty_subset _
  hbudget := by simp
  hends := fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  B := fun _ _ => Finset.univ
  quota := 1
  hquota := le_rfl

/-- The example's kept forest is empty. -/
theorem exLite_F_empty : exLite.roundData.F = ∅ := by
  rw [DriverLite.roundData_F]
  exact preF_eq_empty_of_loop (G := Gloop) (fun k e _ => rfl) (1 ^ 2)

/-- **Non-vacuity of `DriverLite`**: the example's history satisfies `hFsp`, with no supply field. -/
theorem exLite_hFsp :
    ∀ (b i : Fin 1) (g : Fin 1),
      g ∈ exLite.history.forest b i → ¬ IsSpoke (exLite.history.spoke b i) g :=
  exLite.history_hFsp_of_selNonempty (fun i j v => by
    have hinc : incident Gloop v (0 : Fin 1) := Or.inl (Subsingleton.elim _ _)
    refine selAt_nonempty_of_adm (le_refl 1) ⟨0, ?_, ?_⟩
    · exact mem_Bv.mpr ⟨Finset.mem_univ _, hinc⟩
    · rw [exLite_F_empty]
      exact Finset.notMem_empty 0)

end DLMST