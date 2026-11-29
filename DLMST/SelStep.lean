import DLMST.SelSplit
import DLMST.Halving

/-!
# 第 290 批：选择过程的一步正确性——答案集在下半区、大小 ≤ `k`

第 288 批给出了理想下半区 `lowerHalf U` 与「`k` 个组通过 ⟹ `U` 的 `k` 个最轻代表都在
`lowerHalf U`」（`reps_below_lowerHalf`）；本批把它变成**关于过程的陈述**：

* `repsOf`／`mem_repsOf`：`U` 的代表集。
* `rank`：`U` 中比 `e` 轻的代表数（`e` 的名次）。
* `rank_lt`：代表的顺序与名次一致（`e < f` ⟹ `rank e < rank f`）。
* `selAnswer U k`：前 `k` 个代表——即名次 `< k` 的代表。
* `answer_subset_lowerHalf`：若下半区已有 `k` 个代表通过，则答案全部落在 `lowerHalf U`。
  这是 Lemma 3.3 递归「不丢失 `k` 个最轻代表」的直接形式，现在只需 `reps_below_lowerHalf`。
* `answer_card_le`：答案至多 `k` 个（配额 `k` 的输出上界）。
* `answer_eq_repsOf_of_card_le`：代表不足 `k` 个时答案就是全部代表（过程不会凭空多给）。

**边界**：`k ≤ |下半区代表|` 是「中位分割后仍有 `k` 个组存活」的算法事实（`[BFP+72]`），
与第 265 批的 `|D| ≤ m/2` 一样作为前提，未形式化选择过程本身；「组」与「子调用」的对应仍是
装配（B1）。B2 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {E ι : Type*} [DecidableEq E] [DecidableEq ι]

section Select

variable [LinearOrder E] {grp : E → ι} {adm : E → Prop}

/-- `U` 的代表集：`U` 中满足 `IsRep` 的边。 -/
noncomputable def repsOf (grp : E → ι) (adm : E → Prop) (U : Finset E) : Finset E := by
  classical exact U.filter fun e => IsRep grp adm U e

theorem mem_repsOf {U : Finset E} {e : E} :
    e ∈ repsOf grp adm U ↔ IsRep grp adm U e := by
  classical
  unfold repsOf
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- `e` 的名次：`U` 中比 `e` 轻的代表个数。 -/
noncomputable def rank (grp : E → ι) (adm : E → Prop) (U : Finset E) (e : E) : ℕ := by
  classical exact ((repsOf grp adm U).filter fun f => f < e).card

/-- **名次与序一致**：两个代表的先后推移到名次。 -/
theorem rank_lt {U : Finset E} {e f : E} (he : IsRep grp adm U e) (_hf : IsRep grp adm U f)
    (hef : e < f) : rank grp adm U e < rank grp adm U f := by
  classical
  unfold rank
  have hins : insert e ((repsOf grp adm U).filter fun g => g < e)
      ⊆ (repsOf grp adm U).filter fun g => g < f := by
    intro g hg
    rw [Finset.mem_insert] at hg
    rw [Finset.mem_filter]
    rcases hg with rfl | hg
    · exact ⟨mem_repsOf.mpr he, hef⟩
    · rw [Finset.mem_filter] at hg
      exact ⟨hg.1, lt_trans hg.2 hef⟩
  have hnot : e ∉ (repsOf grp adm U).filter fun g => g < e := by
    rw [Finset.mem_filter]
    exact fun h => lt_irrefl e h.2
  have hcard := Finset.card_le_card hins
  rw [Finset.card_insert_of_notMem hnot] at hcard
  omega

/-- **过程的输出**：`U` 的前 `k` 个代表（名次 `< k` 者）。 -/
noncomputable def selAnswer (grp : E → ι) (adm : E → Prop) (U : Finset E) (k : ℕ) : Finset E := by
  classical exact (repsOf grp adm U).filter fun e => rank grp adm U e < k

theorem mem_answer {U : Finset E} {k : ℕ} {e : E} :
    e ∈ selAnswer grp adm U k ↔ IsRep grp adm U e ∧ rank grp adm U e < k := by
  classical
  unfold selAnswer
  rw [Finset.mem_filter, mem_repsOf]

/-- **答案留在下半区**：下半区已有 `k` 个代表通过时，`U` 的前 `k` 个代表都在 `lowerHalf U` 里。
这正是 Lemma 3.3 递归的「不丢失」：配额为 `k` 的子调用可以只看下半区。 -/
theorem answer_subset_lowerHalf {U : Finset E} {k : ℕ}
    (hk : k ≤ (repsOf grp adm (lowerHalf U)).card) :
    selAnswer grp adm U k ⊆ lowerHalf U := by
  classical
  intro e he
  by_contra hne
  have hea := mem_answer.mp he
  have hle := reps_below_lowerHalf (grp := grp) (adm := adm) (U := U)
    (R := repsOf grp adm U) (R' := repsOf grp adm (lowerHalf U))
    (fun x => mem_repsOf) (fun x => mem_repsOf) hk hea.1 hne
  have hle' : k ≤ rank grp adm U e := hle
  have hlt : rank grp adm U e < rank grp adm U e := lt_of_lt_of_le hea.2 hle'
  exact lt_irrefl _ hlt

/-- **输出至多 `k` 个**：名次把答案单射进 `range k`。 -/
theorem answer_card_le (U : Finset E) (k : ℕ) :
    (selAnswer grp adm U k).card ≤ k := by
  classical
  have hmap : Set.MapsTo (rank grp adm U) ↑(selAnswer grp adm U k) ↑(Finset.range k) := by
    intro e he
    rw [Finset.mem_coe] at he
    change rank grp adm U e ∈ Finset.range k
    rw [Finset.mem_range]
    exact (mem_answer.mp he).2
  have hinj : Set.InjOn (rank grp adm U) ↑(selAnswer grp adm U k) := by
    intro e he f hf hEq
    rw [Finset.mem_coe] at he hf
    rcases lt_trichotomy e f with h | h | h
    · exact absurd hEq (ne_of_lt (rank_lt (mem_answer.mp he).1 (mem_answer.mp hf).1 h))
    · exact h
    · exact absurd hEq.symm (ne_of_lt (rank_lt (mem_answer.mp hf).1 (mem_answer.mp he).1 h))
  have h := Finset.card_le_card_of_injOn (rank grp adm U) hmap hinj
  rwa [Finset.card_range] at h

/-- **代表不足 `k` 个时答案就是全部**：名次 `< k` 对所有代表自动成立。 -/
theorem answer_eq_repsOf_of_card_le {U : Finset E} {k : ℕ}
    (hk : (repsOf grp adm U).card ≤ k) :
    selAnswer grp adm U k = repsOf grp adm U := by
  classical
  refine Finset.Subset.antisymm ?_ ?_
  · intro e he
    exact mem_repsOf.mpr (mem_answer.mp he).1
  · intro e he
    refine mem_answer.mpr ⟨mem_repsOf.mp he, ?_⟩
    have hsub : (repsOf grp adm U).filter (fun f => f < e) ⊆ (repsOf grp adm U).erase e := by
      intro g hg
      rw [Finset.mem_filter] at hg
      rw [Finset.mem_erase]
      exact ⟨ne_of_lt hg.2, hg.1⟩
    have hlt : ((repsOf grp adm U).filter fun f => f < e).card < (repsOf grp adm U).card :=
      lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem he)
    have : ((repsOf grp adm U).filter fun f => f < e).card = rank grp adm U e := rfl
    omega

end Select

end DLMST