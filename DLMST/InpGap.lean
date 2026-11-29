import DLMST.LooseRounds

/-!
# 第 314 批：B1(ii) 的缺口——`RoundData` 本身不界派发输入（机检反驳）

第 311 批把驱动转成 `LooseCall` 时，孩子的计数只剩 `Σ|kid| ≤ Σ|inp|`。B1(ii) 的每轮输入界
`|inp r i| ≤ 2(n−1)`（`KidBoundCall.hround`）**不是** `RoundData` 的字段：`RoundData` 只要求
孩子输入两两不交、并在覆盖里出现，完全不限制它的大小。

本批给出一个 5 条平行边的 3 顶点实例 `Gpar5`，机检：

1. **`RD5`**：合法 `RoundData`——`F 0 = {0}`（单边森林）、唯一孩子拿走全部 5 条边、
   `P′ = ∅`（预算 `0 ≤ 3`）；
2. **`roundData_inp_unbounded`**：`2(|P|−1) = 4 < Σ|inp| = 5`——**`RoundData` 的字段不能推出
   每轮输入界**；B1(ii) 必须来自 §3.2 的调度语义（「旧森林 + 新森林」），即
   `KidBoundCall.ofForests`（`InputCount.card_roundIn_le`／`card_blkIn_le`）；
3. **`RD5_lhs_not_two_U`**：同一实例上 `Σ|kid| = 4`、`|U| = 0`、`|F| = 1`，故
   `lhs_le_two_U` 的前提（孩子 ⊆ `U`）可满足性在此**失败**——驱动的派发孩子（被支持却被派发
   的边）正是 §4 与驱动两条路线的分界，`2W` 路线不适用于驱动侧。

**边界（诚实）**：本批只做「缺口的机检反驳」与分界的实例化；正向装配（`KidBoundCall` →
`hrnd` → 显示层）已由第 264 批前后的 `KidBoundCall.hrnd`／`display_of_driver_derived` 机检，
本批不重复，也不声称能从 `RoundData` 单字段推出输入界。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- Three vertices, five parallel `0—1` edges (no loops), all of weight `0`. -/
def Gpar5 : WGraph (Fin 3) (Fin 5) where
  endpoints _ := (0, 1)
  weight _ := 0

@[simp] theorem Gpar5_src (e : Fin 5) : Gpar5.src e = 0 := rfl
@[simp] theorem Gpar5_dst (e : Fin 5) : Gpar5.dst e = 1 := rfl
@[simp] theorem Gpar5_w (e : Fin 5) : Gpar5.weight e = 0 := rfl

/-- A single parallel edge is still a forest. -/
theorem Gpar5_forest_single : IsForest Gpar5 ({(0 : Fin 5)} : Finset (Fin 5)) := by
  refine IsForest.add IsForest.empty ?_ ?_
  · rw [Gpar5_src, Gpar5_dst]
    decide
  · intro h
    have h01 := conn_empty_eq h
    rw [Gpar5_src, Gpar5_dst] at h01
    exact absurd h01 (by decide)

/-- Every edge is supported by the single-edge forest `{0}` (threshold `0` keeps `0` itself). -/
theorem Gpar5_supported (e : Fin 5) :
    supported Gpar5 ({(0 : Fin 5)} : Finset (Fin 5)) e := by
  show Conn Gpar5 (({(0 : Fin 5)} : Finset (Fin 5)).filter
    (fun g => Gpar5.weight g ≤ Gpar5.weight e)) 0 1
  have hf : ({(0 : Fin 5)} : Finset (Fin 5)).filter
      (fun g => Gpar5.weight g ≤ Gpar5.weight e) = {(0 : Fin 5)} := by
    simp
  rw [hf]
  exact Conn.step (0 : Fin 5) (by simp)

private theorem biUnion_single5 :
    Finset.univ.biUnion (fun _ : Fin (1 ^ 2) => ({(0 : Fin 5)} : Finset (Fin 5)))
      = {(0 : Fin 5)} := by
  simp

/-- **The counterexample round data**: every edge is handed to the only (round-`0`) child, the
kept forest is `{0}`, and the shared portal set is empty. -/
def RD5 : CallOut.RoundData Gpar5 (Finset.univ : Finset (Fin 3))
    (Finset.univ : Finset (Fin 5)) (Fin 1) 1 where
  Fr := fun _ => {(0 : Fin 5)}
  inp := fun _ _ => Finset.univ
  P' := ∅
  hsubF := Finset.subset_univ _
  hforest := by
    rw [biUnion_single5]
    exact Gpar5_forest_single
  hFcard := by
    rw [biUnion_single5]
    simp
  hP' := Finset.empty_subset _
  hbudget := by simp
  hcover := fun _ _ => Or.inr (Or.inr (Or.inr ⟨((0 : Fin (1 ^ 2)), (0 : Fin 1)), by simp⟩))
  hdisj := by
    intro a _ b _ hab
    refine absurd ?_ hab
    have hv : a.1.val = b.1.val := by
      have ha2 : a.1.val < 1 ^ 2 := a.1.isLt
      have hb2 : b.1.val < 1 ^ 2 := b.1.isLt
      omega
    have h1 : a.1 = b.1 := Fin.ext hv
    have h2 : a.2 = b.2 := Subsingleton.elim a.2 b.2
    exact Prod.ext h1 h2

/-- The kept forest is the single edge `{0}`. -/
theorem RD5_F : RD5.F = {(0 : Fin 5)} := by
  show Finset.univ.biUnion (fun _ : Fin (1 ^ 2) => ({(0 : Fin 5)} : Finset (Fin 5))) = _
  exact biUnion_single5

/-- **`RoundData` does not bound the dispatched input**: this legal round data has
`Σ|inp| = 5 > 2(|P| − 1) = 4`.  B1(ii)'s per-round bound must therefore come from the §3.2
schedule decomposition (`KidBoundCall.ofForests`), not from the `RoundData` fields. -/
theorem roundData_inp_unbounded :
    ∃ D : CallOut.RoundData Gpar5 (Finset.univ : Finset (Fin 3))
        (Finset.univ : Finset (Fin 5)) (Fin 1) 1,
      2 * ((Finset.univ : Finset (Fin 3)).card - 1) <
        ∑ p : Fin (1 ^ 2) × Fin 1, (D.inp p.1 p.2).card := by
  refine ⟨RD5, ?_⟩
  show 2 * ((Finset.univ : Finset (Fin 3)).card - 1) <
    ∑ _p : Fin (1 ^ 2) × Fin 1, (Finset.univ : Finset (Fin 5)).card
  simp

/-- Every edge is supported by `RD5`'s forest, so the instance's retained set is empty. -/
theorem RD5_U_empty : RD5.U = ∅ := by
  show unsupp Gpar5 RD5.F ∩ (Finset.univ : Finset (Fin 5)) = ∅
  rw [RD5_F]
  have hun : unsupp Gpar5 ({(0 : Fin 5)} : Finset (Fin 5)) = ∅ := by
    show Finset.univ.filter (fun e => ¬ supported Gpar5 ({(0 : Fin 5)} : Finset (Fin 5)) e) = ∅
    refine Finset.filter_false_of_mem ?_
    intro e _
    exact fun h => h (Gpar5_supported e)
  rw [hun, Finset.empty_inter]

/-- Each dispatched-minus-kept child input has exactly `4` edges. -/
theorem RD5_kidE_card (p : Fin (1 ^ 2) × Fin 1) :
    (RD5.toLoose.kidE p).card = 4 := by
  show (((Finset.univ : Finset (Fin 5)) \
      (Finset.univ.biUnion (fun _ : Fin (1 ^ 2) => ({(0 : Fin 5)} : Finset (Fin 5)))))
      ∩ (Finset.univ : Finset (Fin 5))).card = 4
  rw [biUnion_single5]
  decide

/-- **The `2W` hypothesis fails on the driver side**: here `|F| = 1`, `|U| = 0`, `Σ|kid| = 4`, so
`|F| + |U| + Σ|kid| ≤ |F| + 2|U|` is false.  The dispatched kids carry supported edges, which is
why the driver's route is the input count (B1(ii)), not the retained-set `2W` route. -/
theorem RD5_lhs_not_two_U :
    ¬ (RD5.toLoose.F.card + RD5.toLoose.U.card +
        ∑ i, (RD5.toLoose.kidE i).card
          ≤ RD5.toLoose.F.card + 2 * RD5.toLoose.U.card) := by
  intro h
  have hF : RD5.toLoose.F.card = 1 := by
    show RD5.F.card = 1
    rw [RD5_F]
    simp
  have hU : RD5.toLoose.U.card = 0 := by
    show RD5.U.card = 0
    rw [RD5_U_empty]
    simp
  have hs : (∑ i, (RD5.toLoose.kidE i).card) = 4 := by
    rw [Finset.sum_congr rfl (fun p _ => RD5_kidE_card p)]
    simp
  rw [hF, hU, hs] at h
  omega

end DLMST