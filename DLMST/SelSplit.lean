import DLMST.Selection
import DLMST.SelDisjoint

/-!
# 第 288 批：真正的下半区——按秩取前 `⌊m/2⌋` 个，`hlow` 与 `hdeep` 成为定理

`Selection.lean` 的 `IsRep.of_lower`／`reps_below_of_not_lower` 以「`L` 是（破平局序下的）初始段」
为前提；`Halving.lean` 的 `hdeep : deep m ≤ m/2` 也一直是引用 `[BFP+72]` 的前提。本批把**理想的**
下半区定义出来并证明它的全部结构性质：

* `lowerHalf U`：`U` 按序枚举 `U.orderEmbOfFin` 后的前 `|U|/2` 个元素；
* `card_fin_filter_lt`：`{i : Fin c | i < k}` 的基数 = `k`（`k ≤ c`）；
* `card_lowerHalf`：`|lowerHalf U| = |U|/2`——正是 `hdeep` 的形状；
* `lowerHalf_subset`：`lowerHalf U ⊆ U`；
* `lowerHalf_lt`：下半区的每个元素严格小于上半区的每个元素——正是 `hlow` 的形状；
* `card_sdiff_lowerHalf`：`|U \ lowerHalf U| = |U| - |U|/2`（被弃半区的大小）；
* `lowerHalf_rep_of_lower`／`reps_below_lowerHalf`：把 Selection 的两条配额正确性结论实例化到
  这个具体的下半区上。

**诚实边界**：这是**理想**下半区（按秩，用序同构定义），不是 `[BFP+72]` 的中位选择**算法**；
「能在 `O(m)` 内算出它」仍是外部引理（B2：无代价模型）。`Selection.lean` 已指出分割必须按
破平局序（`lowerHalf_lt` 给的就是这个），本批使该前提不再抽象。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {E ι : Type*} [LinearOrder E]

/-- **`{i : Fin c | i < k}` 的基数**（`k ≤ c`）：它是 `Fin k` 在 `Fin.castLE` 下的像。 -/
theorem card_fin_filter_lt {c k : ℕ} (hk : k ≤ c) :
    ((Finset.univ : Finset (Fin c)).filter (fun (i : Fin c) => (i : ℕ) < k)).card = k := by
  classical
  have himg : (Finset.univ : Finset (Fin c)).filter (fun (i : Fin c) => (i : ℕ) < k)
      = Finset.image (Fin.castLE hk) (Finset.univ : Finset (Fin k)) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, hi⟩
      exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · rintro ⟨j, -, rfl⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      show (j : ℕ) < k
      exact j.2
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_univ,
    Fintype.card_fin]

/-- **理想下半区**：按序枚举后的前 `|U|/2` 个元素。 -/
noncomputable def lowerHalf (U : Finset E) : Finset E :=
  Finset.image (U.orderEmbOfFin rfl)
    ((Finset.univ : Finset (Fin U.card)).filter (fun (i : Fin U.card) => (i : ℕ) < U.card / 2))

/-- 成员资格：`e` 是序枚举中下标小于 `|U|/2` 的那个元素。 -/
theorem mem_lowerHalf {U : Finset E} {e : E} :
    e ∈ lowerHalf U ↔ ∃ i : Fin U.card, (i : ℕ) < U.card / 2 ∧ U.orderEmbOfFin rfl i = e := by
  rw [lowerHalf, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, hie⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2, hie⟩
  · rintro ⟨i, hi, hie⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hie⟩

/-- 下半区在 `U` 内。 -/
theorem lowerHalf_subset (U : Finset E) : lowerHalf U ⊆ U := by
  intro e he
  obtain ⟨i, -, hie⟩ := mem_lowerHalf.mp he
  rw [← hie]
  exact U.orderEmbOfFin_mem rfl i

/-- **`hdeep`**：`|lowerHalf U| = |U|/2`。 -/
theorem card_lowerHalf (U : Finset E) : (lowerHalf U).card = U.card / 2 := by
  rw [lowerHalf,
    Finset.card_image_of_injective _ (RelEmbedding.injective (U.orderEmbOfFin rfl))]
  exact card_fin_filter_lt (Nat.div_le_self _ _)

/-- **`hlow`**：下半区的任何元素严格小于上半区的任何元素。 -/
theorem lowerHalf_lt {U : Finset E} {e f : E} (he : e ∈ lowerHalf U) (hf : f ∈ U)
    (hfe : f ∉ lowerHalf U) : e < f := by
  obtain ⟨i, hi, hie⟩ := mem_lowerHalf.mp he
  have himg : f ∈ Finset.image (U.orderEmbOfFin rfl) (Finset.univ : Finset (Fin U.card)) := by
    rw [Finset.image_orderEmbOfFin_univ]
    exact hf
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp himg
  have hjk : U.card / 2 ≤ (j : ℕ) := by
    by_contra h
    exact hfe (mem_lowerHalf.mpr ⟨j, not_le.mp h, hj⟩)
  have hijNat : (i : ℕ) < (j : ℕ) := lt_of_lt_of_le hi hjk
  have hij : i < j := hijNat
  rw [← hie, ← hj]
  exact (OrderEmbedding.lt_iff_lt (U.orderEmbOfFin rfl)).mpr hij

/-- **被弃半区的大小**：`|U \ lowerHalf U| = |U| - |U|/2`。 -/
theorem card_sdiff_lowerHalf (U : Finset E) :
    (U \ lowerHalf U).card = U.card - U.card / 2 := by
  rw [Finset.card_sdiff_of_subset (lowerHalf_subset U), card_lowerHalf]

/-- **下半区的代表仍是代表**（`IsRep.of_lower` 在 `lowerHalf` 上的实例）。 -/
theorem lowerHalf_rep_of_lower {grp : E → ι} {adm : E → Prop} {U : Finset E} {e : E}
    (he : IsRep grp adm U e) (hmeet : ∃ f ∈ lowerHalf U, grp f = grp e ∧ adm f) :
    IsRep grp adm (lowerHalf U) e :=
  IsRep.of_lower (U := U) (L := lowerHalf U) (lowerHalf_subset U)
    (fun _ he _ hf hfe => lowerHalf_lt he hf hfe) he hmeet

/-- **配额正确性**（`reps_below_of_not_lower` 在 `lowerHalf` 上的实例）：下半区通过 `k` 组时，
下半区之外的任何代表都被至少 `k` 个代表压过。 -/
theorem reps_below_lowerHalf {grp : E → ι} {adm : E → Prop} {U R R' : Finset E} {k : ℕ}
    (hR : ∀ e, e ∈ R ↔ IsRep grp adm U e)
    (hR' : ∀ e, e ∈ R' ↔ IsRep grp adm (lowerHalf U) e)
    (hk : k ≤ R'.card) {e : E} (he : IsRep grp adm U e) (hne : e ∉ lowerHalf U) :
    k ≤ (R.filter fun x => x < e).card :=
  reps_below_of_not_lower (U := U) (L := lowerHalf U) (R := R) (R' := R')
    (lowerHalf_subset U) (fun _ he _ hf hfe => lowerHalf_lt he hf hfe) hR hR' hk e he hne

end DLMST