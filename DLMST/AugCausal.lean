import DLMST.AugMinRet

/-!
# 第 260 批：增广的因果性——返回只进入未来，不改写过去

增广史把返回并入**严格更晚**的轮次（第 250｜253 批的构造）。本批机检这条因果性：

* `augCross_forest_of_empty_before`／`augCross_pref_of_empty_before`：若返回表在 `(b,i)` 之前
  的所有轮次为空，则该轮森林／动作与原史相同（`pref` 需 `H.Consistent`）。
* `augAll_forest_of_empty_before`／`augAll_pref_of_empty_before`：块内版（`r < i`）。
* 驱动层 `augCrossHist_pref_of_empty_before`／`augHist_pref_of_empty_before` 及其推论
  `pref_project_of_empty_before`／`pref_project_augHist`：**`hproj` 只需在原史上证明**，
  只要返回从 `e` 自己轮次之后才开始。

**边界**：因果性只到「该轮之前为空」；返回一旦早于该轮就改变该轮动作（这正是第 248 批
`aug_pref_own` 的补角）。B1 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace History

variable {t : ℕ} {H : History V E t}

/-- 早于 `(b,i)` 的返回全空 ⟹ 该轮的增广并集为空。 -/
theorem augCross_union_eq_empty (_H : History V E t) (Ret : Fin t × Fin t → Finset E)
    (b i : Fin t)
    (hRet : ∀ q : Fin t × Fin t, roundIdx t q < roundIdx t (b, i) → Ret q = ∅) :
    (Finset.univ.filter fun q : Fin t × Fin t => roundIdx t q < roundIdx t (b, i)).biUnion
        Ret = ∅ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq, hx⟩
    rw [hRet q hq] at hx
    exact absurd hx (Finset.notMem_empty x)
  · intro hx
    exact absurd hx (Finset.notMem_empty x)

/-- **因果性（森林）**：早于 `(b,i)` 的返回全空 ⟹ 该轮森林不变。 -/
theorem augCross_forest_of_empty_before (H : History V E t) (Ret : Fin t × Fin t → Finset E)
    (b i : Fin t)
    (hRet : ∀ q : Fin t × Fin t, roundIdx t q < roundIdx t (b, i) → Ret q = ∅) :
    (H.augCross (G := G) Ret).forest b i = H.forest b i := by
  simp only [augCross]
  rw [augCross_union_eq_empty H Ret b i hRet, Finset.union_empty]

/-- **因果性（动作）**：早于 `(b,i)` 的返回全空 ⟹ 该轮动作与原史相同。 -/
theorem augCross_pref_of_empty_before (H : History V E t) (hc : H.Consistent (G := G))
    (Ret : Fin t × Fin t → Finset E) (e : E) (b i : Fin t)
    (hRet : ∀ q : Fin t × Fin t, roundIdx t q < roundIdx t (b, i) → Ret q = ∅) :
    (H.augCross (G := G) Ret).pref e b i = H.pref e b i := by
  simp only [augCross]
  rw [augCross_union_eq_empty H Ret b i hRet, Finset.union_empty, ← hc e b i]

/-- **因果性（森林，块内）**：块内更早轮次的返回全空 ⟹ 该轮森林不变。 -/
theorem augAll_forest_of_empty_before (H : History V E t) (Ret : Fin t → Finset E) (b i : Fin t)
    (hRet : ∀ r : Fin t, r < i → Ret r = ∅) :
    (H.augAll (G := G) Ret).forest b i = H.forest b i := by
  simp only [augAll]
  have hb : (Finset.univ.filter fun r : Fin t => r < i).biUnion Ret = ∅ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, hx⟩
      rw [hRet r hr] at hx
      exact absurd hx (Finset.notMem_empty x)
    · intro hx
      exact absurd hx (Finset.notMem_empty x)
  rw [hb, Finset.union_empty]

/-- **因果性（动作，块内）**：块内更早轮次的返回全空 ⟹ 该轮动作与原史相同。 -/
theorem augAll_pref_of_empty_before (H : History V E t) (hc : H.Consistent (G := G))
    (Ret : Fin t → Finset E) (e : E) (b i : Fin t)
    (hRet : ∀ r : Fin t, r < i → Ret r = ∅) :
    (H.augAll (G := G) Ret).pref e b i = H.pref e b i := by
  simp only [augAll]
  have hb : (Finset.univ.filter fun r : Fin t => r < i).biUnion Ret = ∅ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, hx⟩
      rw [hRet r hr] at hx
      exact absurd hx (Finset.notMem_empty x)
    · intro hx
      exact absurd hx (Finset.notMem_empty x)
  rw [hb, Finset.union_empty, ← hc e b i]

end History

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **驱动层因果性（跨块）**：`e` 轮之前的返回全空 ⟹ `e` 的动作不变。 -/
theorem augCrossHist_pref_of_empty_before (R : DriverCall G P E₀ t)
    (Ret : Fin t × Fin t → Finset E) (e : E)
    (hRet : ∀ q : Fin t × Fin t, roundIdx t q < roundIdx t (R.sched e) → Ret q = ∅) :
    (R.augCrossHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2
      = R.history.pref e (R.sched e).1 (R.sched e).2 :=
  History.augCross_pref_of_empty_before R.history R.history_consistent Ret e
    (R.sched e).1 (R.sched e).2 (fun q hq => hRet q (by simpa using hq))

/-- **`hproj` 只需在原史上证明**（跨块增广）：若返回从 `e` 轮之后才开始，
原史的 `project` 动作直接转移到增广史。 -/
theorem pref_project_of_empty_before (R : DriverCall G P E₀ t)
    (Ret : Fin t × Fin t → Finset E) (e : E)
    (hproj : R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hRet : ∀ q : Fin t × Fin t, roundIdx t q < roundIdx t (R.sched e) → Ret q = ∅) :
    (R.augCrossHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2 = Pref.project := by
  rw [R.augCrossHist_pref_of_empty_before Ret e hRet, hproj]

/-- **驱动层因果性（块内）**：`e` 轮之前的返回全空 ⟹ `e` 的动作不变。 -/
theorem augHist_pref_of_empty_before (R : DriverCall G P E₀ t)
    (Ret : Fin t → Finset E) (e : E)
    (hRet : ∀ r : Fin t, r < (R.sched e).2 → Ret r = ∅) :
    (R.augHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2
      = R.history.pref e (R.sched e).1 (R.sched e).2 :=
  History.augAll_pref_of_empty_before R.history R.history_consistent Ret e
    (R.sched e).1 (R.sched e).2 hRet

/-- **`hproj` 只需在原史上证明**（块内增广）。 -/
theorem pref_project_augHist (R : DriverCall G P E₀ t)
    (Ret : Fin t → Finset E) (e : E)
    (hproj : R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hRet : ∀ r : Fin t, r < (R.sched e).2 → Ret r = ∅) :
    (R.augHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2 = Pref.project := by
  rw [R.augHist_pref_of_empty_before Ret e hRet, hproj]

end DriverCall

end DLMST