import DLMST.SelInv

/-!
# 第 293 批：中位分割过程本身——枢轴形式与双分支递归

第 290／291 批把「下半区已有 `k` 个代表通过」当**前提**；本批把它消掉，改为**分割过程自身的
分支**：

* `lowerHalf_eq_filter_lt`／`exists_pivot`：理想下半区就是「与一个元素（第 `⌊m/2⌋` 个）比较取小」
  的划分——分割只需一个枢轴，不需要外部排序。
* `passedGroups`／`residual`：本层通过（在 `L` 中可接受）的组；残余问题 = 被弃半区中**失败组**的边。
* `mem_repsOf_residual`：`reps(U') = reps(U) ∩ (U \\ L)`——残余问题的代表恰是原问题落在下半区
  外的代表（最终段不像初始段，必须按**失败组**过滤，这正是过程知道的信息）。
* `card_residual_le`：`|U'| ≤ m − ⌊m/2⌋ = ⌈m/2⌉`。
* `rank_eq_pass_add`：`e ∉ L` 时 `rank_U e = |reps L| + rank_{U'} e`（名次平移）。
* `selAnswer_eq_of_pass`：通过数 `≥ k` ⟹ **配额 `k` 原样递归到 `L`**，答案集完全不变
  （这是 291 的 `hsub` 前提的弱化：只要 `k` 个通过，不需要全部代表都在 `L`）。
* `selAnswer_of_lt`：通过数 `< k` ⟹ 输出通过组全部代表，**配额降到 `k − |reps L|` 递归到残余**，
  答案 = `reps L ∪ 递归答案`。
* `split_dichotomy`／`split_process`：两步分支的合取形式——任一分支深调用都减半
  （`|L| = ⌊m/2⌋` 或 `|U'| ≤ ⌈m/2⌉`），分支 B 配额严格下降。

**边界**：枢轴是「第 `⌊m/2⌋` 名元素」，即理想化的中位选择；`[BFP+72]` 的**线性比较数**中位
查找本身仍属 B2（无代价模型，比较数无法计数），这里机检的是「用单个枢轴做比较划分就得到精确
两半」，以及两种情形下递归的**正确性**。组/子调用与调用树的对应仍属装配（B1）。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {E ι : Type*} [DecidableEq E] [DecidableEq ι] [LinearOrder E]
variable {grp : E → ι} {adm : E → Prop}

/-! ## 枢轴：分割由与一个元素的比较决定 -/

/-- **枢轴形式**：第 `⌊m/2⌋` 个元素作枢轴，`lowerHalf` 就是「比枢轴轻」的部分——分割只需
一个元素的比较，不需要排序。 -/
theorem lowerHalf_eq_filter_lt {U : Finset E} {p : E}
    (hp : ∃ i : Fin U.card, (i : ℕ) = U.card / 2 ∧ U.orderEmbOfFin rfl i = p) :
    lowerHalf U = U.filter (fun x => x < p) := by
  classical
  obtain ⟨i0, hi0, rfl⟩ := hp
  ext x
  rw [mem_lowerHalf, Finset.mem_filter]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨U.orderEmbOfFin_mem rfl i, ?_⟩
    refine (U.orderEmbOfFin rfl).lt_iff_lt.mpr ?_
    show (i : ℕ) < (i0 : ℕ)
    rw [hi0]
    exact hi
  · rintro ⟨hxU, hxp⟩
    have hxr : x ∈ Set.range ⇑(U.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hxU
    obtain ⟨i, hie⟩ := Set.mem_range.mp hxr
    refine ⟨i, ?_, hie⟩
    have hlt : U.orderEmbOfFin rfl i < U.orderEmbOfFin rfl i0 := by
      rw [← hie] at hxp
      exact hxp
    have hij : i < i0 := (U.orderEmbOfFin rfl).lt_iff_lt.mp hlt
    show (i : ℕ) < U.card / 2
    rw [← hi0]
    exact hij

/-- 非空集合存在枢轴。 -/
theorem exists_pivot (U : Finset E) (hU : U.Nonempty) :
    ∃ p ∈ U, lowerHalf U = U.filter (fun x => x < p) := by
  classical
  have hpos : 0 < U.card := Finset.card_pos.mpr hU
  have hlt : U.card / 2 < U.card := Nat.div_lt_self hpos (by norm_num)
  refine ⟨U.orderEmbOfFin rfl ⟨U.card / 2, hlt⟩, U.orderEmbOfFin_mem rfl _, ?_⟩
  exact lowerHalf_eq_filter_lt ⟨⟨U.card / 2, hlt⟩, rfl, rfl⟩

/-! ## 通过计数的分支（配额 `k` 保持，深调用到 `L`） -/

/-- **通过数 `≥ k` ⟹ 配额 `k` 递归到 `L` 无损**：答案集完全不变。弱化了 291 的
`selAnswer_lowerHalf_eq_of_subset`——不需要全部代表都在 `L`，只要 `k` 个通过。 -/
theorem selAnswer_eq_of_pass {U : Finset E} {k : ℕ}
    (hk : k ≤ (repsOf grp adm (lowerHalf U)).card) :
    selAnswer grp adm U k = selAnswer grp adm (lowerHalf U) k := by
  classical
  refine Finset.Subset.antisymm ?_ ?_
  · intro e he
    obtain ⟨hrep, hrank⟩ := mem_answer.mp he
    have hL := answer_subset_lowerHalf (grp := grp) (adm := adm) hk he
    refine mem_answer.mpr ⟨mem_repsOf.mp (mem_repsOf_lowerHalf.mpr ⟨mem_repsOf.mpr hrep, hL⟩), ?_⟩
    have hsub : (repsOf grp adm (lowerHalf U)).filter (fun f => f < e)
        ⊆ (repsOf grp adm U).filter (fun f => f < e) := by
      intro f hf
      rw [Finset.mem_filter] at hf ⊢
      exact ⟨(mem_repsOf_lowerHalf.mp hf.1).1, hf.2⟩
    exact lt_of_le_of_lt (Finset.card_le_card hsub) hrank
  · intro e he
    obtain ⟨hrepL, hrankL⟩ := mem_answer.mp he
    have heL : e ∈ lowerHalf U := hrepL.1
    have hrepU : IsRep grp adm U e :=
      mem_repsOf.mp (mem_repsOf_lowerHalf.mp (mem_repsOf.mpr hrepL)).1
    refine mem_answer.mpr ⟨hrepU, ?_⟩
    have hEq : (repsOf grp adm U).filter (fun f => f < e)
        = (repsOf grp adm (lowerHalf U)).filter (fun f => f < e) := by
      ext f
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨hfU, hfe⟩
        have hfL : f ∈ lowerHalf U := by
          by_contra hfL
          exact absurd hfe
            (not_lt.mpr (lowerHalf_lt heL (mem_repsOf.mp hfU).1 hfL).le)
        exact ⟨mem_repsOf_lowerHalf.mpr ⟨hfU, hfL⟩, hfe⟩
      · rintro ⟨hfL, hfe⟩
        exact ⟨(mem_repsOf_lowerHalf.mp hfL).1, hfe⟩
    show ((repsOf grp adm U).filter (fun f => f < e)).card < k
    rw [hEq]
    exact hrankL

/-! ## 残余问题：被弃半区中失败组的边 -/

/-- 本层通过（在 `L` 中有可接受边）的组集。 -/
noncomputable def passedGroups (grp : E → ι) (adm : E → Prop) (L : Finset E) : Finset ι := by
  classical exact (L.filter adm).image grp

/-- **残余问题**：被弃半区中失败组的边。失败组 = 在 `L` 中无可接受边的组（过程测过就知道）。 -/
noncomputable def residual (grp : E → ι) (adm : E → Prop) (U : Finset E) : Finset E := by
  classical exact (U \ lowerHalf U).filter fun x => grp x ∉ passedGroups grp adm (lowerHalf U)

theorem mem_passedGroups {L : Finset E} {g : ι} :
    g ∈ passedGroups grp adm L ↔ ∃ f ∈ L, adm f ∧ grp f = g := by
  classical
  unfold passedGroups
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [Finset.mem_filter] at hf
    exact ⟨f, hf.1, hf.2, rfl⟩
  · rintro ⟨f, hfL, hfa, rfl⟩
    exact ⟨f, by rw [Finset.mem_filter]; exact ⟨hfL, hfa⟩, rfl⟩

theorem mem_residual {U : Finset E} {x : E} :
    x ∈ residual grp adm U ↔
      x ∈ U ∧ x ∉ lowerHalf U ∧ grp x ∉ passedGroups grp adm (lowerHalf U) := by
  classical
  unfold residual
  rw [Finset.mem_filter, Finset.mem_sdiff]
  tauto

/-- **残余问题的代表 = 原问题落在下半区外的代表**（必须按失败组过滤，最终段才成立）。 -/
theorem mem_repsOf_residual {U : Finset E} {e : E} :
    e ∈ repsOf grp adm (residual grp adm U) ↔ e ∈ repsOf grp adm U ∧ e ∉ lowerHalf U := by
  classical
  constructor
  · intro he
    have hrep := mem_repsOf.mp he
    have hx := mem_residual.mp hrep.1
    have hno : ∀ f ∈ U, grp f = grp e → adm f → f ∉ lowerHalf U := by
      intro f _ hgf hfa hfL
      exact hx.2.2 (mem_passedGroups.mpr ⟨f, hfL, hfa, hgf⟩)
    refine ⟨mem_repsOf.mpr ⟨hx.1, hrep.2.1, fun f hfU hgf hfa => ?_⟩, hx.2.1⟩
    exact hrep.2.2 f (mem_residual.mpr ⟨hfU, hno f hfU hgf hfa, by rw [hgf]; exact hx.2.2⟩) hgf hfa
  · rintro ⟨heU, heL⟩
    have hrepU := mem_repsOf.mp heU
    have hno : grp e ∉ passedGroups grp adm (lowerHalf U) := by
      intro hg
      obtain ⟨f, hfL, hfa, hgf⟩ := mem_passedGroups.mp hg
      exact absurd (lowerHalf_lt hfL hrepU.1 heL)
        (not_lt.mpr (hrepU.2.2 f (lowerHalf_subset U hfL) hgf hfa))
    refine mem_repsOf.mpr ⟨mem_residual.mpr ⟨hrepU.1, heL, hno⟩, hrepU.2.1, fun f hfR hgf hfa => ?_⟩
    exact hrepU.2.2 f (mem_residual.mp hfR).1 hgf hfa

/-- **残余规模 ≤ ⌈m/2⌉**：深调用（分支 B）仍然减半。 -/
theorem card_residual_le (U : Finset E) :
    (residual grp adm U).card ≤ U.card - U.card / 2 := by
  classical
  have hsub : residual grp adm U ⊆ U \ lowerHalf U := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨(mem_residual.mp hx).1, (mem_residual.mp hx).2.1⟩
  calc (residual grp adm U).card ≤ (U \ lowerHalf U).card := Finset.card_le_card hsub
    _ = U.card - U.card / 2 := by
        rw [Finset.card_sdiff_of_subset (lowerHalf_subset U), card_lowerHalf]

/-- **名次平移**：`e` 在 `L` 外时，`rank_U e = |reps L| + rank_{U'} e`——分支 B 的配额换算。 -/
theorem rank_eq_pass_add {U : Finset E} {e : E} (heU : e ∈ repsOf grp adm U)
    (heL : e ∉ lowerHalf U) :
    rank grp adm U e
      = (repsOf grp adm (lowerHalf U)).card + rank grp adm (residual grp adm U) e := by
  classical
  have hbelow : (repsOf grp adm U).filter (fun f => f < e)
      = repsOf grp adm (lowerHalf U) ∪
          (repsOf grp adm (residual grp adm U)).filter (fun f => f < e) := by
    ext f
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, mem_repsOf_lowerHalf,
      mem_repsOf_residual]
    constructor
    · rintro ⟨hfU, hfe⟩
      by_cases hfL : f ∈ lowerHalf U
      · exact Or.inl ⟨hfU, hfL⟩
      · exact Or.inr ⟨⟨hfU, hfL⟩, hfe⟩
    · rintro (⟨hfU, hfL⟩ | ⟨hf, hfe⟩)
      · exact ⟨hfU, lowerHalf_lt hfL (mem_repsOf.mp heU).1 heL⟩
      · exact ⟨hf.1, hfe⟩
  have hdisj : Disjoint (repsOf grp adm (lowerHalf U))
      (repsOf grp adm (residual grp adm U)) := by
    refine Finset.disjoint_left.mpr fun f hfL hfR => ?_
    exact (mem_residual.mp (mem_repsOf.mp hfR).1).2.1 (mem_repsOf.mp hfL).1
  have hdisj' : Disjoint (repsOf grp adm (lowerHalf U))
      ((repsOf grp adm (residual grp adm U)).filter (fun f => f < e)) :=
    hdisj.mono_right (Finset.filter_subset _ _)
  show ((repsOf grp adm U).filter (fun f => f < e)).card
    = (repsOf grp adm (lowerHalf U)).card
      + ((repsOf grp adm (residual grp adm U)).filter (fun f => f < e)).card
  rw [hbelow, Finset.card_union_of_disjoint hdisj']

/-! ## 分支 B：通过数 `< k`，输出通过组、配额严降到残余问题 -/

/-- **通过数 `< k` ⟹ 答案 = 通过组的代表 ∪ 残余问题的递归答案（配额 `k − |reps L|`）**。 -/
theorem selAnswer_of_lt {U : Finset E} {k : ℕ}
    (hk : (repsOf grp adm (lowerHalf U)).card < k) :
    selAnswer grp adm U k
      = repsOf grp adm (lowerHalf U) ∪
          selAnswer grp adm (residual grp adm U) (k - (repsOf grp adm (lowerHalf U)).card) := by
  classical
  refine Finset.ext fun e => ?_
  rw [Finset.mem_union]
  constructor
  · intro he
    obtain ⟨hrep, hrank⟩ := mem_answer.mp he
    by_cases heL : e ∈ lowerHalf U
    · exact Or.inl (mem_repsOf_lowerHalf.mpr ⟨mem_repsOf.mpr hrep, heL⟩)
    · refine Or.inr (mem_answer.mpr ⟨mem_repsOf.mp (mem_repsOf_residual.mpr
        ⟨mem_repsOf.mpr hrep, heL⟩), ?_⟩)
      have hshift := rank_eq_pass_add (mem_repsOf.mpr hrep) heL
      omega
  · rintro (heP | heA)
    · have heUm : e ∈ repsOf grp adm U := (mem_repsOf_lowerHalf.mp heP).1
      have hrepU : IsRep grp adm U e := mem_repsOf.mp heUm
      have heL : e ∈ lowerHalf U := (mem_repsOf_lowerHalf.mp heP).2
      refine mem_answer.mpr ⟨hrepU, ?_⟩
      have hsub : (repsOf grp adm U).filter (fun f => f < e)
          ⊆ (repsOf grp adm (lowerHalf U)).erase e := by
        intro f hf
        rw [Finset.mem_filter] at hf
        rw [Finset.mem_erase]
        refine ⟨fun hfe => lt_irrefl e (hfe ▸ hf.2), ?_⟩
        refine mem_repsOf_lowerHalf.mpr ⟨hf.1, ?_⟩
        by_contra hfL
        exact absurd hf.2 (not_lt.mpr (lowerHalf_lt heL (mem_repsOf.mp hf.1).1 hfL).le)
      have hlt := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem
        (mem_repsOf_lowerHalf.mpr ⟨mem_repsOf.mpr hrepU, heL⟩)] at hlt
      have hle : rank grp adm U e ≤ (repsOf grp adm (lowerHalf U)).card - 1 := hlt
      omega
    · obtain ⟨hrepR, hrankR⟩ := mem_answer.mp heA
      have hRU := (mem_repsOf_residual.mp (mem_repsOf.mpr hrepR)).1
      have hRL := (mem_repsOf_residual.mp (mem_repsOf.mpr hrepR)).2
      refine mem_answer.mpr ⟨mem_repsOf.mp hRU, ?_⟩
      have hshift := rank_eq_pass_add hRU hRL
      omega

/-! ## 两步分支的合取形式 -/

theorem split_dichotomy (U : Finset E) (k : ℕ) :
    (k ≤ (repsOf grp adm (lowerHalf U)).card ∧
        selAnswer grp adm U k = selAnswer grp adm (lowerHalf U) k) ∨
      ((repsOf grp adm (lowerHalf U)).card < k ∧
        selAnswer grp adm U k = repsOf grp adm (lowerHalf U) ∪
          selAnswer grp adm (residual grp adm U) (k - (repsOf grp adm (lowerHalf U)).card)) := by
  by_cases h : k ≤ (repsOf grp adm (lowerHalf U)).card
  · exact Or.inl ⟨h, selAnswer_eq_of_pass h⟩
  · have hlt : (repsOf grp adm (lowerHalf U)).card < k := Nat.lt_of_not_le h
    exact Or.inr ⟨hlt, selAnswer_of_lt hlt⟩

/-- **分割过程本身**：任一分支的深调用都减半（`|L| = ⌊m/2⌋` 或 `|U'| ≤ ⌈m/2⌉`），
分支 A 配额保持 `k`，分支 B 配额严格下降——不再需要「每层仍有 `k` 个组通过」作为假设。 -/
theorem split_process (U : Finset E) (k : ℕ) :
    ((repsOf grp adm (lowerHalf U)).card ≥ k ∧ (lowerHalf U).card = U.card / 2 ∧
        selAnswer grp adm U k = selAnswer grp adm (lowerHalf U) k) ∨
      ((repsOf grp adm (lowerHalf U)).card < k ∧
        (residual grp adm U).card ≤ U.card - U.card / 2 ∧
        selAnswer grp adm U k = repsOf grp adm (lowerHalf U) ∪
          selAnswer grp adm (residual grp adm U) (k - (repsOf grp adm (lowerHalf U)).card)) := by
  by_cases h : k ≤ (repsOf grp adm (lowerHalf U)).card
  · exact Or.inl ⟨h, card_lowerHalf U, selAnswer_eq_of_pass h⟩
  · have hlt : (repsOf grp adm (lowerHalf U)).card < k := Nat.lt_of_not_le h
    exact Or.inr ⟨hlt, card_residual_le U, selAnswer_of_lt hlt⟩

end DLMST