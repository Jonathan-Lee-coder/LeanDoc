/-
# 第一百六十九批：选择序列 `sortReps` 与截断 `selAt` 的结构性质（SelProp）

`BatchSel.lean` 用「排好序的代表表截前 `k` 个」定义 `selAt`，并证明它满足 `BatchSpec`。本批补上
该**序列**本身的结构事实——这正是 Lemma 3.3 的搜索（在排好序的表上二分）所依赖的前提：

* `sortReps_sorted` — 代表序列按序升序（`Finset.pairwise_sort`；无重复已由 `BatchSel.sortReps_nodup`）；
* `sortReps_toFinset` — 序列的底集就是全部代表 `repsAt`（`Finset.sort_toFinset`）；
* `selAt_mono` — 截断随 `k` 单调：`k ≤ k′ ⟹ selAt k ⊆ selAt k′`（`List.take_take` + `List.take_subset`）；
* `selAt_sub_repsAt`／`selAt_sub_Bv` — 选择集只含代表、只含 `v` 处关联的批次边；
* `selAt_eq_repsAt_of_card_le` — 代表数不超过 `k` 时「全取」：`|repsAt| ≤ k ⟹ selAt = repsAt`
  （`List.take_of_length_le`）；
* `card_selAt` — 精确大小 `|selAt k| = min k |repsAt|`（`List.toFinset_card_of_nodup` + `List.length_take`）；
* `demo_G4_selAt_zero` — 运行例 `G4` 顶点 `0`：只有边 `0` 关联它，故 `selAt 1 ⊆ {0}` 且 `|selAt 1| ≤ 1`。

诚实口径：`repsAt` 的**基数**由 `IsRep` 的逐组唯一性决定（`Batch.lean` 的 `card_Sv`），本批不重算它；
「搜索在预算内找到这些代表」仍是 `Selection`／`Halving` 的比较计数口径（B2：无 RAM 模型），不在本批。
-/
import DLMST.StopWitness
import DLMST.BatchSel

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : WGraph V E} [LinearOrder E]

/-- **代表序列已排序**（破 tie 序升序）。无重复见 `BatchSel.sortReps_nodup`。 -/
theorem sortReps_sorted (B : Finset E) (adm : E → Prop) (v : V) :
    List.Pairwise (fun a b : E => a ≤ b) (sortReps G B adm v) :=
  Finset.pairwise_sort _ _

/-- **序列的底集 = 全部代表**。 -/
theorem sortReps_toFinset (B : Finset E) (adm : E → Prop) (v : V) :
    (sortReps G B adm v).toFinset = repsAt G B adm v :=
  Finset.sort_toFinset _ _

/-- **截断随 `k` 单调**。 -/
theorem selAt_mono (B : Finset E) (adm : E → Prop) {k k' : ℕ} (h : k ≤ k') (v : V) :
    selAt G B adm k v ⊆ selAt G B adm k' v := by
  intro e he
  unfold selAt at he ⊢
  simp only [List.mem_toFinset] at he ⊢
  have htake : (sortReps G B adm v).take k =
      ((sortReps G B adm v).take k').take k := by
    rw [List.take_take, Nat.min_eq_left h]
  rw [show (sortReps G B adm v).take k =
      ((sortReps G B adm v).take k').take k from htake] at he
  exact List.take_subset k ((sortReps G B adm v).take k') he

/-- **选择集只含代表**。 -/
theorem selAt_sub_repsAt (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V) :
    selAt G B adm k v ⊆ repsAt G B adm v := by
  intro e he
  unfold selAt at he
  rw [← sortReps_toFinset]
  simp only [List.mem_toFinset] at he ⊢
  exact List.take_subset k (sortReps G B adm v) he

/-- **选择集只含 `v` 处关联的批次边**。 -/
theorem selAt_sub_Bv (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V) :
    selAt G B adm k v ⊆ Bv G v B := by
  intro e he
  exact (mem_repsAt.mp (selAt_sub_repsAt B adm k v he)).1

/-- **代表数不超过 `k` 时全取**：`|repsAt| ≤ k ⟹ selAt = repsAt`。 -/
theorem selAt_eq_repsAt_of_card_le (B : Finset E) (adm : E → Prop) {k : ℕ} (v : V)
    (h : (repsAt G B adm v).card ≤ k) : selAt G B adm k v = repsAt G B adm v := by
  unfold selAt
  have hlen : (sortReps G B adm v).length ≤ k := by
    rw [sortReps, Finset.length_sort]
    exact h
  rw [List.take_of_length_le hlen, sortReps_toFinset]

/-- **选择的精确大小**：`|selAt k| = min k |repsAt|`。 -/
theorem card_selAt (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V) :
    (selAt G B adm k v).card = min k (repsAt G B adm v).card := by
  unfold selAt
  have hnd : (List.take k (sortReps G B adm v)).Nodup :=
    (sortReps_nodup (B := B) (adm := adm) (v := v)).take (i := k)
  rw [List.toFinset_card_of_nodup hnd,
    List.length_take, sortReps, Finset.length_sort]

/-- 运行例 `G4` 顶点 `0`：只有边 `0` 关联 `0`，故选择集只含代表、代表只含边 `0`。 -/
theorem demo_G4_selAt_zero :
    selAt G4 (Finset.univ : Finset (Fin 3)) (fun (_ : Fin 3) => True) 1 0 ⊆
        ({0} : Finset (Fin 3)) ∧
      (selAt G4 (Finset.univ : Finset (Fin 3)) (fun (_ : Fin 3) => True) 1 0).card ≤ 1 := by
  have hsub : selAt G4 (Finset.univ : Finset (Fin 3)) (fun (_ : Fin 3) => True) 1 0 ⊆
      repsAt G4 (Finset.univ : Finset (Fin 3)) (fun (_ : Fin 3) => True) 0 :=
    selAt_sub_repsAt _ _ _ _
  have hrep : repsAt G4 (Finset.univ : Finset (Fin 3)) (fun (_ : Fin 3) => True) 0 ⊆
      ({0} : Finset (Fin 3)) := by
    intro e he
    have hBv : e ∈ Bv G4 (0 : Fin 4) (Finset.univ : Finset (Fin 3)) := (mem_repsAt.mp he).1
    rw [mem_Bv] at hBv
    have hinc := hBv.2
    rw [Finset.mem_singleton]
    fin_cases e <;> simp_all [G4, incident, WGraph.src, WGraph.dst]
  refine ⟨hsub.trans hrep, ?_⟩
  calc (selAt G4 (Finset.univ : Finset (Fin 3)) (fun (_ : Fin 3) => True) 1 0).card
      ≤ ({0} : Finset (Fin 3)).card := Finset.card_le_card (hsub.trans hrep)
    _ = 1 := rfl

end DLMST