import DLMST.PerCallCount
import DLMST.BatchProc

/-!
# 第 308 批：T4——逐调用账目接线（真实批次 ⟹ `KidBoundCall`）

第 306 批（T2）把驱动的每轮批次固定为 `cbatch E₀ slot k = E₀.filter (slot · = k)`；
`PerCallCount.lean` 把 p. 24 的输入计数压成一份数据 `KidBoundCall`（`roundIn`／`blkIn`
两类输入及其规模界）。本批把两者接起来：

1. **`inp_sub_cbatch`**：驱动派发到第 `r` 轮的孩子输入 `inp r 0` 就落在该轮批次里——
   因为批次诱导的 `clsOf` 只会把边送回扫描它的那一轮（`clsOf_eq_some` ＋ `scanOfSlot_slot`）。
   于是「派发边都在批次中」是定理，不是 `KidBoundCall` 的额外假设。
2. **`kidBoundOfInp`**：`roundIn := inp · 0`、`blkIn := ∅`——包含关系免费，只剩每轮
   孩子输入 `≤ 2(n−1)` 这一条数字界。
3. **`kidBoundOfBatches`**：把该数字界换成**批次规模界** `|cbatch r| ≤ 2(n−1)`。
4. **`display_of_driver_batches`／`work_linear_of_driver_batches`／`driver_display_and_work_batches`**：
   把构造出的 `KidBoundCall` 直接喂给第 300／334 批的显示层与工作量层。

**边界（诚实）**：`|cbatch| ≤ 2(n−1)` 是论文「每轮派发至多 `2(n−1)` 条」的算法事实；
本模型的批次按 §3.2 由逐顶点选择并（`BatchSel`）得到，其规模只有 `|B| ≤ 2·quota·n` 一级的
界，`2(n−1)` 未从选择层推出（B1 其余，约 200–400 行）。`KidBoundCall` 的 `hsub` 里的
`U` 仍是驱动返回值；`hproj`（B8）、`selRec` 的非计算性、B2 均不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
  [LinearOrder E] {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **派发的孩子输入落在该轮批次里。**  驱动的 `inp r 0` 是 `cls` 送回第 `r` 轮的边集；
批次诱导的 `cls` 只会把 `e` 送回扫描它的轮（`clsOf_eq_some`），而扫描轮就是 `slot e`。 -/
theorem inp_sub_cbatch (R : DriverCall G P E₀ t) (r : Fin (t ^ 2)) :
    R.roundData.inp r 0 ⊆ cbatch E₀ R.slot r := by
  intro e he
  have he' : e ∈ E₀.filter (fun e => R.cls e = some (r, 0)) := he
  obtain ⟨he₀, hcls⟩ := Finset.mem_filter.mp he'
  unfold DriverCall.cls at hcls
  cases hc : Strategy.clsOf R.sc t e with
  | none => rw [hc] at hcls; simp at hcls
  | some k =>
      rw [hc] at hcls
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcls
      obtain ⟨hkr, -⟩ := hcls
      have hmem : e ∈ R.sc (k : ℕ) := Strategy.clsOf_eq_some hc
      have hslotk : R.slot e = k := by
        obtain ⟨h, hh⟩ := scanOfSlot_slot R.slot P E₀ (k : ℕ) hmem
        simpa using hh
      rw [cbatch, Finset.mem_filter]
      refine ⟨he₀, ?_⟩
      rw [hslotk]
      exact hkr

/-- **逐调用输入数据，只剩每轮孩子输入的规模界。**  `roundIn := inp · 0`、`blkIn := ∅`：
§3.6 的包含关系由 `inp'` 的定义直接成立。 -/
noncomputable def kidBoundOfInp (R : DriverCall G P E₀ t)
    (hinp : ∀ p : Fin (t ^ 2), (R.roundData.inp p 0).card ≤ 2 * (P.card - 1)) :
    KidBoundCall R where
  roundIn p := R.roundData.inp p 0
  blkIn _ := ∅
  hsub := fun p => by
    intro e he
    rw [CallOut.RoundData.inp'_mem] at he
    have h0 : p.2 = 0 := Subsingleton.elim p.2 0
    rw [h0] at he
    refine Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, he⟩))
  hround := hinp
  hblk := fun _ => by simp

/-- **逐调用输入数据，由批次规模界给出**：`|cbatch r| ≤ 2(n−1)` ⟹ `KidBoundCall`。 -/
noncomputable def kidBoundOfBatches (R : DriverCall G P E₀ t)
    (hcard : ∀ p : Fin (t ^ 2), (cbatch E₀ R.slot p).card ≤ 2 * (P.card - 1)) :
    KidBoundCall R :=
  kidBoundOfInp R fun p =>
    le_trans (Finset.card_le_card (inp_sub_cbatch R p)) (hcard p)

end DriverCall

/-! ## 显示层与工作量层：直接消费批次规模界 -/

namespace DriverCall

variable {tOf : Finset V → Finset E → ℕ}

/-- **§3.6 的显示，输入数据由批次规模界产出。** -/
theorem display_of_driver_batches
    (DR : ∀ (P : Finset V) (E₀ : Finset E), DriverCall G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), DriverCall.EvidenceOn (DR P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DR P E₀).sched e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DR P E₀).sched
        (geomFamilyOn (G := G) (DR P E₀).history (DR P E₀).sched E₀ (DR P E₀).eN) r →
      (EvOn P E₀).c ((DR P E₀).sched x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DR P E₀).history.pref x.1 r.1 r.2)
    (hcard : ∀ (P : Finset V) (E₀ : Finset E) (p : Fin ((tOf P E₀) ^ 2)),
      (cbatch E₀ (DR P E₀).slot p).card ≤ 2 * (P.card - 1))
    (P : Finset V) (E₀ : Finset E) {γ ε : ℝ}
    (hγ1 : 1 ≤ γ) (hε : 0 < ε) (hγε : 16 ≤ ε * γ)
    (hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategy DR)
      (driverStrategy_wf DR) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ((driverStrategy DR P E₀).2.F.card : ℝ) +
        (((driverStrategy DR P E₀).2.U).card : ℝ) +
        (((∑ i, ((driverStrategy DR P E₀).2.kidE i).card) : ℕ) : ℝ) ≤
      ε * (E₀.card : ℝ) +
        (Real.sqrt 2 + γ ^ 2 * 800000 +
            Real.sqrt 2 * ((2 * γ ^ 2 + γ + 64 * γ ^ 7) * ((202 : ℝ) ^ 21 * 2))) *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) :=
  display_of_driver_derived DR EvOn htOf agree
    (fun P E₀ => kidBoundOfBatches (DR P E₀) (hcard P E₀)) P E₀ hγ1 hε hγε hnm htd

/-- **§3.6 的总工作量，输入数据由批次规模界产出。** -/
theorem work_linear_of_driver_batches
    (DR : ∀ (P : Finset V) (E₀ : Finset E), DriverCall G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), DriverCall.EvidenceOn (DR P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DR P E₀).sched e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DR P E₀).sched
        (geomFamilyOn (G := G) (DR P E₀).history (DR P E₀).sched E₀ (DR P E₀).eN) r →
      (EvOn P E₀).c ((DR P E₀).sched x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DR P E₀).history.pref x.1 r.1 r.2)
    (hcard : ∀ (P : Finset V) (E₀ : Finset E) (p : Fin ((tOf P E₀) ^ 2)),
      (cbatch E₀ (DR P E₀).slot p).card ≤ 2 * (P.card - 1))
    (P : Finset V) (E₀ : Finset E) {γ : ℝ} (hγ16 : 16 ≤ γ)
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategy DR)
      (driverStrategy_wf DR) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ∀ D : ℕ, (∑ d ∈ Finset.range D,
        (((Level.chain P E₀ (driverStrategy DR) (driverStrategy_wf DR) d).verts : ℝ) +
          ((Level.chain P E₀ (driverStrategy DR) (driverStrategy_wf DR) d).edges : ℝ))) ≤
      4 / 3 * (P.card : ℝ) + 4 / 3 * ((E₀.card : ℝ) +
        (10 * (γ ^ 2 * 40000 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) +
          (64 * γ ^ 7 * ((202 : ℝ) ^ 21 * 2) + 2 * (40000 * γ ^ 2) + 40000 * γ) *
            (P.card : ℝ))) :=
  work_linear_of_driver_derived DR EvOn htOf agree
    (fun P E₀ => kidBoundOfBatches (DR P E₀) (hcard P E₀)) P E₀ hγ16 htd

end DriverCall

end DLMST