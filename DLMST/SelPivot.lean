/-
# 第一百七十批：Lemma 3.3 搜索的主轴——第 k 轻代表（SelPivot）

第 169 批补齐了截断序列的结构；论文的选择过程是**确定性中位分割**（[BFP+72]，固定边序
破平），其判定结果就是「第 k 轻代表」（`k < |repsAt|` 时的 `sortReps[k]`）。本批把这个
「主轴」机检成定理：

* `length_sortReps` — 序列长度 = 代表数；
* `mem_selAt_iff_idxOf_lt` — 被选 ⟺ 该边在排序表中的下标 `< k`（搜索的成员测试口径，
  `List.mem_take_iff_idxOf_lt`）；
* `pivot_mem`／`pivot_not_mem_selAt` — 主轴是代表、且自己不被选；
* `selAt_lt_pivot` — 被选的边**严格轻于**主轴；
* `pivot_le_of_not_mem` — 落选代表不轻于主轴；
* `mem_selAt_iff_lt_pivot` — 代表边被选 ⟺ 它轻于主轴（这就是中位分割的判定那一步）；
* `card_lt_pivot` — 严格轻于主轴的代表恰有 `k` 个（主轴的秩是 `k`）。

诚实口径：这些是**判定**口径（给定排序表与 `k` 的判定正确性）；「用多少次比较得到该表」
仍属 `Halving` 的比较计数与 B2（无 RAM 模型），不在本批。
-/
import DLMST.SelProp

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : WGraph V E} [LinearOrder E]

theorem length_sortReps (B : Finset E) (adm : E → Prop) (v : V) :
    (sortReps G B adm v).length = (repsAt G B adm v).card := by
  rw [sortReps, Finset.length_sort]

/-- **成员测试**：代表边被选，当且仅当它在排序表中的下标 `< k`。 -/
theorem mem_selAt_iff_idxOf_lt (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V) {e : E}
    (he : e ∈ repsAt G B adm v) :
    e ∈ selAt G B adm k v ↔ (sortReps G B adm v).idxOf e < k := by
  rw [mem_selAt, List.mem_take_iff_idxOf_lt (mem_sortReps.mpr he)]

/-- **主轴**：排序表中第 `k` 个代表（要求 `k < |repsAt|`）。 -/
noncomputable def pivot (G : WGraph V E) (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V)
    (hk : k < (repsAt G B adm v).card) : E :=
  (sortReps G B adm v).get ⟨k, by rw [length_sortReps]; exact hk⟩

theorem pivot_mem (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V)
    (hk : k < (repsAt G B adm v).card) :
    pivot G B adm k v hk ∈ repsAt G B adm v := by
  unfold pivot
  exact mem_sortReps.mp (List.getElem_mem _)

/-- **被选的边严格轻于主轴**。 -/
theorem selAt_lt_pivot (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V)
    (hk : k < (repsAt G B adm v).card) {e : E} (he : e ∈ selAt G B adm k v) :
    e < pivot G B adm k v hk := by
  have hklen : k < (sortReps G B adm v).length := by
    rw [length_sortReps]
    exact hk
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (mem_selAt.mp he)
  have hi' : i < k := by
    rw [List.length_take] at hi
    exact lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hi0 : i < (sortReps G B adm v).length := by
    rw [List.length_take] at hi
    exact lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have hget' : (sortReps G B adm v)[i] = e :=
    (List.getElem_take (h := hi)).symm.trans hget
  have hlt := (sortReps_pairwise (B := B) (adm := adm) (v := v)).rel_get_of_lt
    (a := ⟨i, hi0⟩) (b := ⟨k, hklen⟩) (by simpa using hi')
  unfold pivot
  rw [← hget']
  exact hlt

/-- **落选代表不轻于主轴**。 -/
theorem pivot_le_of_not_mem (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V)
    (hk : k < (repsAt G B adm v).card) {f : E}
    (hf : f ∈ repsAt G B adm v) (hfn : f ∉ selAt G B adm k v) :
    pivot G B adm k v hk ≤ f := by
  have hklen : k < (sortReps G B adm v).length := by
    rw [length_sortReps]
    exact hk
  have hfl : f ∈ sortReps G B adm v := mem_sortReps.mpr hf
  have hidx : (sortReps G B adm v).idxOf f < (sortReps G B adm v).length :=
    List.idxOf_lt_length_iff.mpr hfl
  have hge : k ≤ (sortReps G B adm v).idxOf f := by
    by_contra hlt
    exact hfn ((mem_selAt_iff_idxOf_lt B adm k v hf).mpr (by omega))
  have hgetf : (sortReps G B adm v)[(sortReps G B adm v).idxOf f] = f :=
    List.getElem_idxOf hidx
  rcases lt_or_eq_of_le hge with hlt | heq
  · have hlt' := (sortReps_pairwise (B := B) (adm := adm) (v := v)).rel_get_of_lt
      (a := ⟨k, hklen⟩) (b := ⟨_, hidx⟩) (by simpa using hlt)
    unfold pivot
    rw [← hgetf]
    exact le_of_lt hlt'
  · have hp : (sortReps G B adm v).get ⟨k, hklen⟩ = f := by
      have hfin : (⟨k, hklen⟩ : Fin (sortReps G B adm v).length) = ⟨_, hidx⟩ :=
        Fin.ext heq
      rw [hfin]
      exact hgetf
    unfold pivot
    exact hp.le

/-- **二分比较步**：代表边被选 ⟺ 它轻于主轴。 -/
theorem mem_selAt_iff_lt_pivot (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V)
    (hk : k < (repsAt G B adm v).card) {e : E} (he : e ∈ repsAt G B adm v) :
    e ∈ selAt G B adm k v ↔ e < pivot G B adm k v hk := by
  constructor
  · intro h
    exact selAt_lt_pivot B adm k v hk h
  · intro hlt
    by_contra hnot
    exact absurd hlt (not_lt.mpr (pivot_le_of_not_mem B adm k v hk he hnot))

/-- 主轴自己不被选。 -/
theorem pivot_not_mem_selAt (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V)
    (hk : k < (repsAt G B adm v).card) :
    pivot G B adm k v hk ∉ selAt G B adm k v := by
  intro hm
  exact absurd ((mem_selAt_iff_lt_pivot B adm k v hk (pivot_mem B adm k v hk)).mp hm)
    (lt_irrefl _)

/-- **主轴的秩恰为 `k`**：严格轻于它的代表正好 `k` 个。 -/
theorem card_lt_pivot (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V)
    (hk : k < (repsAt G B adm v).card) :
    ((repsAt G B adm v).filter (fun e => e < pivot G B adm k v hk)).card = k := by
  have hset : (repsAt G B adm v).filter (fun e => e < pivot G B adm k v hk) =
      selAt G B adm k v := by
    ext e
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨he, hlt⟩
      exact (mem_selAt_iff_lt_pivot B adm k v hk he).mpr hlt
    · intro hmem
      have h1 := selAt_sub_repsAt B adm k v hmem
      have h2 := selAt_lt_pivot B adm k v hk hmem
      simpa [Finset.mem_filter] using ⟨h1, h2⟩
  rw [hset, card_selAt, Nat.min_eq_left (le_of_lt hk)]

end DLMST