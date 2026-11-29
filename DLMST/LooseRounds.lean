import DLMST.LooseCall
import DLMST.KidData

/-!
# 第 311 批：驱动 → 覆盖式调用（派发边入孩子）

把 `DriverCall` 的一次调用转成论文口径的 `LooseCall`（第 310 批的接口）：

* 森林 `F`：轮森林之并（`RoundData.F`）；
* 孩子 `kidE p = (inp p.1 p.2 \ F) ∩ E₀`——**派发到该轮、且没有被该轮留下的边**：
  留下的边归 `F`，派发的边归孩子，这正是论文「旧森林 + 新标签」的输入语义；
* `kidV p = P'`（共享门户集的副本，故 `4·Σ|kidV| = 4·|Fin(t²)×ι|·|P'| ≤ |P|` 直接取
  `RoundData.hbudget`）；
* `drop = E₀ \ (F ∪ unsupp ∪ ⋃kid)`——被 `F` 支持而丢弃者（`RoundData.hcover` 的分类保证）。

得到的机检结果是：

1. `RoundData.toLoose`：结构健全（`hFsub/hforest/hFcard` 取自 `RoundData`，孩子两两不交
   取自 `hdisj`，`hdrop_supp`/`hcover` 由四路覆盖逐支验证）；
2. `RoundData.toLoose_U`：`U = unsupp ∩ E₀` 与 `RoundData.U` 同一（`rfl`）；
3. `RoundData.kidOf_subset_inp`／`kidOf_sdiff`：孩子 ⊆ 该轮派发输入、且相对 `F` 是新增；
4. `RoundData.sum_kidE_le_sum_inp`／`toLoose_lhs_le_inp`：显示左边 ≤ `|F| + |U| + Σ|inp|`
   ——把 `Σ|kid|` 的计数交给 B1(ii) 的每轮输入界（`KidBoundCall.hround`）；
5. `DriverCall.toLoose`、`DriverCall.toLoose_U`、`DriverCall.toLoose_kidE_sub_cbatch`：
   驱动实例化，孩子输入落在该轮批次 `cbatch` 内（`KidData.inp_sub_cbatch`）。

**边界（诚实）**：孩子 ⊆ `inp ⊆ cbatch`，但 `|cbatch| ≤ 2(n−1)` 来自 §3.2 的选择层
（`KidBoundCall.ofForests` + `InputCount.card_roundIn_le`），不是 `RoundData` 的字段；本批
不伪造它，只把 `LooseCall` 的计数与 `Σ|inp|` 接好（第 314 批机检该缺口）。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace CallOut.RoundData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ} {P : Finset V} {E₀ : Finset E}
  (D : RoundData G P E₀ ι t)

/-- The edges dispatched to the child at `p` that the returned forest does not keep. -/
noncomputable def kidOf (p : Fin (t ^ 2) × ι) : Finset E := (D.inp p.1 p.2 \ D.F) ∩ E₀

/-- The discarded bucket: supported edges outside both the kept forest and every child's input. -/
noncomputable def dropOf : Finset E := E₀ \ (D.F ∪ unsupp G D.F ∪ Finset.univ.biUnion D.kidOf)

/-- **The instance as a loose call.**  Children receive the dispatched-minus-kept edges; the
discarded bucket is the supported remainder. -/
noncomputable def toLoose : LooseCall G (Fin (t ^ 2) × ι) where
  P := P
  E₀ := E₀
  F := D.F
  kidE := D.kidOf
  kidV := fun _ => D.P'
  drop := D.dropOf
  hFsub := D.hsubF
  hforest := D.hforest
  hFcard := D.hFcard
  hkidE := fun p => Finset.inter_subset_right
  hkidV := fun _ => D.hP'
  hkidEdisj := fun p q hpq => by
    rw [Finset.disjoint_left]
    intro e hp hq
    have hp1 : e ∈ D.inp p.1 p.2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp).1).1
    have hq1 : e ∈ D.inp q.1 q.2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq).1).1
    exact Finset.disjoint_left.mp
      (D.hdisj (Finset.mem_univ p) (Finset.mem_univ q) hpq) hp1 hq1
  hFkid := fun p => by
    rw [Finset.disjoint_left]
    intro e hF hk
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hk).1).2 hF
  hdropE := Finset.sdiff_subset
  hdrop_supp := fun e he => by
    have heE : e ∈ E₀ := Finset.sdiff_subset he
    have hnot := (Finset.mem_sdiff.mp he).2
    have hF : e ∉ D.F := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hU : e ∉ unsupp G D.F :=
      fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hK : e ∉ Finset.univ.biUnion D.kidOf := fun h => hnot (Finset.mem_union_right _ h)
    rcases D.hcover e heE with h | h | h | ⟨p, hp⟩
    · exact absurd h hF
    · exact absurd h hU
    · exact h
    · exact absurd (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p,
        Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp, hF⟩, heE⟩⟩) hK
  hFdrop := by
    rw [Finset.disjoint_left]
    intro e hF hd
    exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hF))
  hkid_drop := fun p => by
    rw [Finset.disjoint_left]
    intro e hk hd
    exact (Finset.mem_sdiff.mp hd).2
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hk⟩))
  hcover := fun e he => by
    by_cases hF : e ∈ D.F
    · exact Or.inl hF
    · by_cases hK : e ∈ Finset.univ.biUnion D.kidOf
      · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hK
        exact Or.inr (Or.inr (Or.inr ⟨p, hp⟩))
      · rcases D.hcover e he with h | h | h | ⟨p, hp⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨he, ?_⟩)))
          intro hmem
          rcases Finset.mem_union.mp hmem with hFU | hKK
          · rcases Finset.mem_union.mp hFU with hFF | hUU
            · exact hF hFF
            · exact (mem_unsupp.mp hUU) h
          · exact hK hKK
        · exact Or.inr (Or.inr (Or.inr ⟨p, Finset.mem_inter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hp, hF⟩, he⟩⟩))
  hshrink := by
    have hsum : (∑ p : Fin (t ^ 2) × ι, (D.P').card)
        = Fintype.card (Fin (t ^ 2) × ι) * D.P'.card := by
      rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
    show 4 * (∑ p : Fin (t ^ 2) × ι, (D.P').card) ≤ P.card
    rw [hsum]
    exact D.hbudget

/-- The loose call's retained set is the round data's. -/
theorem toLoose_U : D.toLoose.U = D.U := rfl

/-- The loose call's forest is the round data's. -/
theorem toLoose_F : D.toLoose.F = D.F := rfl

/-- A child's input lies inside that round's dispatched batch. -/
theorem kidOf_subset_inp {p : Fin (t ^ 2) × ι} : D.kidOf p ⊆ D.inp p.1 p.2 := fun _ h =>
  (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1

/-- A child's input is new relative to the returned forest. -/
theorem kidOf_sdiff {p : Fin (t ^ 2) × ι} : D.kidOf p ⊆ E₀ \ D.F := fun _ h =>
  Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp h).2, (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).2⟩

/-- Total child input is at most the total dispatched batch. -/
theorem sum_kidE_le_sum_inp :
    (∑ p : Fin (t ^ 2) × ι, (D.toLoose.kidE p).card)
      ≤ ∑ p : Fin (t ^ 2) × ι, (D.inp p.1 p.2).card :=
  Finset.sum_le_sum (fun _ _ => Finset.card_le_card D.kidOf_subset_inp)

/-- **The display left-hand side against the dispatched batches**:
`|F| + |U| + Σ|kid| ≤ |F| + |U| + Σ|inp|`.  The per-round input bound (`B1(ii)`) applies to the
right side; children may reuse retained edges, so this is a cover bound, not a partition. -/
theorem toLoose_lhs_le_inp :
    D.toLoose.F.card + D.toLoose.U.card + ∑ p, (D.toLoose.kidE p).card
      ≤ D.F.card + D.U.card + ∑ p : Fin (t ^ 2) × ι, (D.inp p.1 p.2).card := by
  rw [D.toLoose_F, D.toLoose_U]
  exact Nat.add_le_add_left D.sum_kidE_le_sum_inp _

end CallOut.RoundData

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverCall G P E₀ t)

/-- The driver's invocation as a loose call (single child per round). -/
noncomputable def toLoose : LooseCall G (Fin (t ^ 2) × Fin 1) := R.roundData.toLoose

/-- The driver's retained set is unchanged by the recast. -/
theorem toLoose_U : R.toLoose.U = R.roundData.U := rfl

/-- **Dispatched edges land in the round's batch.**  The child at round `r` receives only edges the
round scanned, hence lies in `cbatch E₀ slot r`. -/
theorem toLoose_kidE_sub_cbatch [Nonempty E] (r : Fin (t ^ 2)) :
    R.toLoose.kidE (r, 0) ⊆ cbatch E₀ R.slot r :=
  fun _ he => inp_sub_cbatch R r (R.roundData.kidOf_subset_inp he)

end DriverCall

end DLMST