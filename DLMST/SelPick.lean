import DLMST.SelRank

/-!
# 第 298 批：配额 1 = 最轻代表（Borůvka 步的选择语义）

第 297 批给出名次枚举与 top-`k` 语义。本批把配额 1 钉死：

* `exists_rank_zero`：代表集非空时存在名次 0 的代表（第一个枚举元素）。
* **`mem_answer_one_iff`**：`e` 在配额 1 的答案中 ⟺ `e` 是代表且名次 0。
* **`selAnswer_one_eq`**：代表集非空时 `selAnswer U 1` 恰为**最轻代表**的单点集。
* `lightest_rep_le`：最轻代表 ≤ 其余任何代表——Borůvka 组内选边的「最小性」。

**边界**：这是选择过程的组合语义；「每组恰有一条入射边被选」与真实 Borůvka 步的对应
仍属装配（B1），B2 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {E ι : Type*} [DecidableEq E] [DecidableEq ι] [LinearOrder E] {grp : E → ι}
  {adm : E → Prop}

/-- 代表集非空时名次 0 的代表存在（序枚举的第一个元素）。 -/
theorem exists_rank_zero {U : Finset E} (hR : (repsOf grp adm U).Nonempty) :
    ∃ e ∈ repsOf grp adm U, rank grp adm U e = 0 := by
  refine ⟨(repsOf grp adm U).orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hR⟩, ?_, ?_⟩
  · exact Finset.orderEmbOfFin_mem _ rfl _
  · rw [rank_orderEmbOfFin]

/-- **配额 1 的刻画**：答案 = 名次 0 的代表。 -/
theorem mem_answer_one_iff {U : Finset E} {e : E} :
    e ∈ selAnswer grp adm U 1 ↔ e ∈ repsOf grp adm U ∧ rank grp adm U e = 0 := by
  rw [mem_answer, mem_repsOf]
  constructor
  · rintro ⟨h, hr⟩
    exact ⟨h, by omega⟩
  · rintro ⟨h, hr⟩
    exact ⟨h, by omega⟩

/-- **配额 1 的输出**：代表集非空时，答案就是最轻代表的单点集。 -/
theorem selAnswer_one_eq {U : Finset E} (hR : (repsOf grp adm U).Nonempty) :
    selAnswer grp adm U 1
      = {((repsOf grp adm U).orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hR⟩)} := by
  classical
  ext e
  rw [mem_answer_one_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨heR, hr0⟩
    have h0 : rank grp adm U
        ((repsOf grp adm U).orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hR⟩) = 0 := by
      rw [rank_orderEmbOfFin]
    have hw : ((repsOf grp adm U).orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hR⟩)
        ∈ repsOf grp adm U :=
      Finset.orderEmbOfFin_mem _ rfl _
    exact rank_inj heR hw (by rw [hr0, h0])
  · rintro rfl
    exact ⟨Finset.orderEmbOfFin_mem _ rfl _, by rw [rank_orderEmbOfFin]⟩

/-- **最轻代表的最小性**：它 ≤ 其余任何代表。 -/
theorem lightest_rep_le {U : Finset E} (hR : (repsOf grp adm U).Nonempty) {f : E}
    (hf : f ∈ repsOf grp adm U) :
    (repsOf grp adm U).orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hR⟩ ≤ f := by
  rcases lt_trichotomy ((repsOf grp adm U).orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hR⟩) f
    with hlt | heq | hgt
  · exact hlt.le
  · exact heq.le
  · have h1 : rank grp adm U f
        < rank grp adm U ((repsOf grp adm U).orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr hR⟩) :=
      rank_lt (mem_repsOf.mp hf)
        (mem_repsOf.mp (Finset.orderEmbOfFin_mem _ rfl _)) hgt
    rw [rank_orderEmbOfFin] at h1
    exact absurd h1 (Nat.not_lt_zero _)

end DLMST