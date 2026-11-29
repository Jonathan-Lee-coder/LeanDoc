import DLMST.SelStep

/-!
# 第 297 批：top-`k` 语义——代表枚举、`|selAnswer| = min k |reps|`、答案最轻

第 290 批用「名次 `< k`」定义答案 `selAnswer`，但没证明它就是**最轻的 `k` 个代表**。
本批用序枚举 `(reps U).orderEmbOfFin rfl` 把名次钉住：

* **`rank_orderEmbOfFin`**：第 `i` 轻的代表名次恰为 `i`（`filter (< w i)` 与
  `{j : j < i}` 的枚举像等势）。
* `rank_inj`：名次在代表集上单射（`rank_lt` + `lt_trichotomy`）。
* **`answer_card_eq_min`**：`|selAnswer U k| = min k |reps U|`——配额 `k` 的输出大小
  精确（此前只有 `≤ k` 与「代表不足时取全部」两个不等式）。
* **`answer_lt_notin`**：答案中的每个代表都严格轻于任何**不在**答案中的代表——
  即 `selAnswer` 确实是前 `k` 个最轻代表（Kruskal 语义）。
* `answer_subset_reps`。

**边界**：纯组合语义，不涉及代价；中位枢轴理想化与 B1/B2 均不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {E ι : Type*} [DecidableEq E] [DecidableEq ι] [LinearOrder E] {grp : E → ι}
  {adm : E → Prop}

/-- **名次钉住**：代表集按序枚举后，第 `i` 个代表的名次就是 `i`。 -/
theorem rank_orderEmbOfFin (U : Finset E) (i : Fin (repsOf grp adm U).card) :
    rank grp adm U ((repsOf grp adm U).orderEmbOfFin rfl i) = (i : ℕ) := by
  classical
  unfold rank
  have himg : (repsOf grp adm U).filter
        (fun f => f < (repsOf grp adm U).orderEmbOfFin rfl i)
      = Finset.image ((repsOf grp adm U).orderEmbOfFin rfl)
          (Finset.univ.filter (fun j : Fin (repsOf grp adm U).card =>
            (repsOf grp adm U).orderEmbOfFin rfl j
              < (repsOf grp adm U).orderEmbOfFin rfl i)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hfR, hflt⟩
      have hfr : f ∈ Set.range ⇑((repsOf grp adm U).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hfR
      obtain ⟨j, hj⟩ := Set.mem_range.mp hfr
      refine ⟨j, ?_, hj⟩
      rw [← hj] at hflt
      exact hflt
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, hj⟩
      exact Finset.orderEmbOfFin_mem (repsOf grp adm U) rfl j
  rw [himg, Finset.card_image_of_injective _
    ((repsOf grp adm U).orderEmbOfFin rfl).injective]
  have hfil : (Finset.univ.filter (fun j : Fin (repsOf grp adm U).card =>
        (repsOf grp adm U).orderEmbOfFin rfl j
          < (repsOf grp adm U).orderEmbOfFin rfl i))
      = Finset.univ.filter (fun j : Fin (repsOf grp adm U).card => (j : ℕ) < (i : ℕ)) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨-, hlt⟩
      exact ⟨Finset.mem_univ _, ((repsOf grp adm U).orderEmbOfFin rfl).lt_iff_lt.mp hlt⟩
    · rintro ⟨-, hlt⟩
      exact ⟨Finset.mem_univ _, ((repsOf grp adm U).orderEmbOfFin rfl).lt_iff_lt.mpr hlt⟩
  rw [hfil]
  exact card_fin_filter_lt i.isLt.le

/-- **名次在代表集上单射**。 -/
theorem rank_inj {U : Finset E} {e f : E} (he : e ∈ repsOf grp adm U)
    (hf : f ∈ repsOf grp adm U) (h : rank grp adm U e = rank grp adm U f) : e = f := by
  rcases lt_trichotomy e f with hlt | heq | hgt
  · have := rank_lt (mem_repsOf.mp he) (mem_repsOf.mp hf) hlt
    omega
  · exact heq
  · have := rank_lt (mem_repsOf.mp hf) (mem_repsOf.mp he) hgt
    omega

/-- 答案 ⊆ 代表集。 -/
theorem answer_subset_reps (U : Finset E) (k : ℕ) :
    selAnswer grp adm U k ⊆ repsOf grp adm U := by
  intro e he
  exact mem_repsOf.mpr (mem_answer.mp he).1

/-- **答案大小精确**：`|selAnswer U k| = min k |reps U|`。 -/
theorem answer_card_eq_min (U : Finset E) (k : ℕ) :
    (selAnswer grp adm U k).card = min k (repsOf grp adm U).card := by
  classical
  have himg : selAnswer grp adm U k
      = Finset.image ((repsOf grp adm U).orderEmbOfFin rfl)
          (Finset.univ.filter (fun j : Fin (repsOf grp adm U).card => (j : ℕ) < k)) := by
    ext f
    rw [mem_answer, Finset.mem_image]
    constructor
    · rintro ⟨hrep, hrk⟩
      have hfr : f ∈ Set.range ⇑((repsOf grp adm U).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact mem_repsOf.mpr hrep
      obtain ⟨j, hj⟩ := Set.mem_range.mp hfr
      refine ⟨j, ?_, hj⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hrw := rank_orderEmbOfFin (grp := grp) (adm := adm) U j
      rw [← hj] at hrk
      omega
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj
      have hmem : ((repsOf grp adm U).orderEmbOfFin rfl j) ∈ repsOf grp adm U :=
        Finset.orderEmbOfFin_mem (repsOf grp adm U) rfl j
      refine ⟨mem_repsOf.mp hmem, ?_⟩
      rw [rank_orderEmbOfFin (grp := grp) (adm := adm) U j]
      exact hj.2
  rw [himg, Finset.card_image_of_injective _
    ((repsOf grp adm U).orderEmbOfFin rfl).injective]
  by_cases hk : k ≤ (repsOf grp adm U).card
  · rw [card_fin_filter_lt hk, Nat.min_eq_left hk]
  · have hlt : (repsOf grp adm U).card < k := Nat.lt_of_not_le hk
    have hall : (Finset.univ.filter
        (fun j : Fin (repsOf grp adm U).card => (j : ℕ) < k)) = Finset.univ := by
      ext j
      rw [Finset.mem_filter]
      exact ⟨fun _ => Finset.mem_univ _,
        fun _ => ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le j.isLt hlt.le⟩⟩
    rw [hall, Finset.card_univ, Fintype.card_fin]
    exact (Nat.min_eq_right hlt.le).symm

/-- **top-`k` 语义**：答案中的代表严格轻于任何不在答案中的代表。 -/
theorem answer_lt_notin {U : Finset E} {k : ℕ} {e f : E}
    (he : e ∈ selAnswer grp adm U k) (hf : f ∈ repsOf grp adm U)
    (hfk : f ∉ selAnswer grp adm U k) : e < f := by
  have hea := mem_answer.mp he
  have hrk : rank grp adm U e < k := hea.2
  have hkf : k ≤ rank grp adm U f := by
    by_contra h
    exact hfk (mem_answer.mpr ⟨mem_repsOf.mp hf, Nat.lt_of_not_le h⟩)
  rcases lt_trichotomy e f with hlt | heq | hgt
  · exact hlt
  · subst heq
    omega
  · have := rank_lt (mem_repsOf.mp hf) hea.1 hgt
    omega

end DLMST