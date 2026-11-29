import DLMST.SelStep
import DLMST.Halving

/-!
# 第 291 批：递归不变量——代表集在下半区不变、`selAnswer` 逐层相等

第 290 批给出「`k` 个组通过 ⟹ 答案 ⊆ 下半区」。本批补上递归真正需要的不变量，使「配额 `k`
的子调用只看下半区」无损：

* `IsRep.exists_of_mem`：`U` 中可接受边所在组必有代表（`IsRep` 的存在性——`Selection.lean`
  把代表当给定，此处用 `Finset.min'` 造出）。
* `mem_repsOf_lowerHalf`：`reps(L) = reps(U) ∩ L`——下半区的代表恰是 `U` 的代表中落在下半区者
  （`⊆` 用存在性 + `IsRep.of_lower` + `IsRep.unique`，`⊇` 只用下半区的初始化段性质）。
* `repsOf_lowerHalf_eq_of_subset`／`selAnswer_lowerHalf_eq_of_subset`：若 `U` 的全部代表已在
  下半区，则 `reps(L) = reps(U)` 且**配额 `k` 的答案集在 `L` 上完全相同**——`rank` 不动，这正是
  论文「在 `H` 上继续、不丢失 `k` 个最轻代表」的集合形式。
* `card_repsOf_lowerHalf_of_subset`：通过计数 `k` 原样保留。
* `quota1_searches_tests`／`quota1_searches_comparisons`：配额 1 搜索的账目实例化——`J` 个搜索
  （`|J| ≤ k`）各在 `⊆ U` 上运行，测试 ≤ `k(log₂|U|+1)`；输入两两不交时比较 ≤ `2c|U|`。

**边界**：「`U` 的全部代表都落在下半区」等价于「中位分割后 `k` 个组存活」的算法事实
（`[BFP+72]`），仍作前提；本批只证「一旦如此，递归无损」。B1 装配、B2 计算模型不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {E ι : Type*} [DecidableEq E] [DecidableEq ι]

section Invariant

variable [LinearOrder E] {grp : E → ι} {adm : E → Prop}

/-- **代表存在**：`U` 中可接受边所在组在 `U` 中有代表（取该组可接受边的最小者）。 -/
theorem IsRep.exists_of_mem {U : Finset E} {e : E} (he : e ∈ U) (ha : adm e) :
    ∃ e', IsRep grp adm U e' ∧ grp e' = grp e := by
  classical
  have hne : (U.filter fun x => grp x = grp e ∧ adm x).Nonempty :=
    ⟨e, by rw [Finset.mem_filter]; exact ⟨he, rfl, ha⟩⟩
  refine ⟨(U.filter fun x => grp x = grp e ∧ adm x).min' hne, ?_, ?_⟩
  · have hm := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hm
    refine ⟨hm.1, hm.2.2, fun f hf hgf hfa => Finset.min'_le _ f ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hf, hgf.trans hm.2.1, hfa⟩
  · have hm := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hm
    exact hm.2.1

/-- **下半区的代表 = `U` 的代表 ∩ 下半区**。 -/
theorem mem_repsOf_lowerHalf {U : Finset E} {e : E} :
    e ∈ repsOf grp adm (lowerHalf U) ↔ e ∈ repsOf grp adm U ∧ e ∈ lowerHalf U := by
  classical
  constructor
  · intro he
    have hrepL := mem_repsOf.mp he
    obtain ⟨e', he'U, hgrp⟩ :=
      IsRep.exists_of_mem (grp := grp) (adm := adm) (U := U)
        (lowerHalf_subset U hrepL.1) hrepL.2.1
    have hmeet : ∃ f ∈ lowerHalf U, grp f = grp e' ∧ adm f :=
      ⟨e, hrepL.1, hgrp.symm, hrepL.2.1⟩
    have he'Lrep : IsRep grp adm (lowerHalf U) e' :=
      IsRep.of_lower (lowerHalf_subset U) (fun a ha f hf hfL => lowerHalf_lt ha hf hfL) he'U hmeet
    have huniq : e' = e := IsRep.unique he'Lrep hrepL hgrp
    subst huniq
    exact ⟨mem_repsOf.mpr he'U, he'Lrep.1⟩
  · intro ⟨heU, heL⟩
    have hrepU := mem_repsOf.mp heU
    refine mem_repsOf.mpr ⟨heL, hrepU.2.1, fun f hfL hgf hfa => ?_⟩
    exact hrepU.2.2 f (lowerHalf_subset U hfL) hgf hfa

/-- **全部代表都在下半区 ⟹ 代表集不变**。 -/
theorem repsOf_lowerHalf_eq_of_subset {U : Finset E}
    (hsub : repsOf grp adm U ⊆ lowerHalf U) :
    repsOf grp adm (lowerHalf U) = repsOf grp adm U := by
  classical
  ext e
  rw [mem_repsOf_lowerHalf]
  exact ⟨fun h => h.1, fun h => ⟨h, hsub h⟩⟩

/-- **代表数不变**（`U` 的代表全在下半区时）。 -/
theorem card_repsOf_lowerHalf_of_subset {U : Finset E}
    (hsub : repsOf grp adm U ⊆ lowerHalf U) :
    (repsOf grp adm (lowerHalf U)).card = (repsOf grp adm U).card := by
  rw [repsOf_lowerHalf_eq_of_subset hsub]

/-- **逐层答案不变**：`U` 的代表全在下半区时，配额 `k` 的答案集在 `L` 上与原答案相同——
递归「丢失」为零，名次也原样保留。 -/
theorem selAnswer_lowerHalf_eq_of_subset {U : Finset E} {k : ℕ}
    (hsub : repsOf grp adm U ⊆ lowerHalf U) :
    selAnswer grp adm (lowerHalf U) k = selAnswer grp adm U k := by
  classical
  have hreps := repsOf_lowerHalf_eq_of_subset (grp := grp) (adm := adm) (U := U) hsub
  unfold selAnswer rank
  rw [hreps]

end Invariant

section Quota

variable [LinearOrder E]

/-- **配额 1 搜索的测试账目（实例化）**：`|J| ≤ k` 个搜索、输入都在 `U` 内，
总测试 ≤ `k·(⌊log₂|U|⌋+1)`。 -/
theorem quota1_searches_tests (U : Finset E) (J : Finset ι) (sz : ι → Finset E) {k : ℕ}
    (hJ : J.card ≤ k) (hsub : ∀ j ∈ J, sz j ⊆ U) :
    (Finset.sum J fun j => Nat.log 2 (sz j).card + 1) ≤ k * (Nat.log 2 U.card + 1) :=
  tests_quota1 J (fun j => (sz j).card) k U.card hJ
    (fun j hj => Finset.card_le_card (hsub j hj))

/-- **配额 1 搜索的比较账目（实例化）**：输入两两不交且都在 `U` 内时，
总比较 ≤ `(2c)·|U|`——`Halving.sum_card_disjoint_le` 的直接推论。 -/
theorem quota1_searches_comparisons (U : Finset E) (J : Finset ι) (sz : ι → Finset E) {c : ℝ}
    (hc : 0 ≤ c) (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (sz i) (sz j))
    (hsub : ∀ j ∈ J, sz j ⊆ U) :
    (2 * c) * ((∑ j ∈ J, (sz j).card : ℕ) : ℝ) ≤ (2 * c) * (U.card : ℝ) := by
  have h1 : (∑ j ∈ J, (sz j).card) ≤ U.card :=
    sum_card_disjoint_le J sz U (Finset.biUnion_subset.mpr hsub) hdisj
  have h2 : ((∑ j ∈ J, (sz j).card : ℕ) : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast h1
  exact mul_le_mul_of_nonneg_left h2 (by linarith)

end Quota

end DLMST