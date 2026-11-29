import DLMST.ContractStrategy
import DLMST.LooseCall

/-!
# 第 312 批：§4 → 覆盖式调用（跨边作孩子输入）

把 §4 的一个节点 `ContractOut` 转成论文口径的 `LooseCall`——这是第 310 批冲突的**另一侧**：

* 森林 `F = O.F 2`：两相位 `Borůvka` 的产物，森林性、`⊆ E₀`、`|F 2| ≤ |P|`
  （`card_le_card_of_isForest_of_ends`，端点都在 `P` 里由 `hPE` 给出）；
* 孩子输入 `kidE = crossE G (F 2) E₀`，`kidV = repSet G P (F 2)`：§4 的递归**正是**在跨边上
  展开，故孩子与 `U(F)` 重叠不是缺陷而是分节版论文的 `2W` 记账（`final.pdf` 无 `2W` 记号）；
* `drop`：被 `F 2` 支持、又不在 `F 2` 与跨边里的实例边；
* `hshrink`：`4·|repSet| ≤ |P|` 直接取 `smallV`。

机检结果：

1. `ContractOut.toLoose`：结构健全（孩子间互斥对 `Unit` 平凡，`F` 与孩子不交取
   `disjoint_crossE_F`，覆盖对「`F`／跨边／被支持／未被支持」四路分类逐支验证）；
2. `toLoose_F`／`toLoose_U`：森林与 `U` 的同一性；
3. `kid_subset_U`：跨边 ⊆ `unsupp ∩ E₀`——§4 的方向；
4. `lhs_le_two_U`：显示左边 ≤ `|F 2| + 2|U|`，即论文 `2W` 在 §4 节点上的实例；
5. `card_F_add_cross_le`：`|F 2| + |crossE| ≤ |E₀|`（两桶不交且都在实例里）；
6. `answer_card_le_lhs`：§4 的应答 `answer = F 2 ∪ B.image` 的大小不超过显示左边的
   `|F 2| + |crossE|` 部分——「4 ↔ 3.6」在计数上的接入点。

**边界（诚实）**：本批只建立节点级的接口实例；跨边作为**同一个**孩子输入（`B ⊆ crossE` 是
§4 子调用在全跨边实例上的 MSF，不是划分）在 `kidE` 里以整体出现，正是论文口径。B1(i) 子调用
对象与 B2 均不变；已有定理不废除。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace ContractOut

variable (O : ContractOut G)

/-- The phase chain's forest at depth 2 lies in the instance. -/
theorem fTwo_subset : O.F 2 ⊆ O.E₀ := by
  have h1 : O.F 1 ⊆ O.E₀ := by
    rw [O.hstep 0, O.hF0, Finset.empty_union]
    exact phaseIn_subset O.E₀ ∅
  rw [O.hstep 1]
  exact Finset.union_subset h1 (phaseIn_subset O.E₀ (O.F 1))

/-- Two Borůvka phases keep the forest. -/
theorem isForest_fTwo : IsForest G (O.F 2) :=
  isForest_phaseChain O.E₀ O.F 2 O.hF0 O.hstep

/-- The phase forest has at most `|P|` edges — its ends are instance ends. -/
theorem card_fTwo_le : (O.F 2).card ≤ O.P.card :=
  card_le_card_of_isForest_of_ends O.isForest_fTwo
    (fun e he => O.hPE e (O.fTwo_subset he))

/-- The discarded bucket of the loose account: supported edges outside the kept forest and the
cross edges. -/
noncomputable def dropOf : Finset E :=
  (O.E₀ \ (O.F 2 ∪ crossE G (O.F 2) O.E₀)).filter (supported G (O.F 2))

/-- **The §4 node as a loose call.**  One child, fed the whole cross-edge set; this is exactly the
§4 recursion's own instance. -/
noncomputable def toLoose : LooseCall G Unit where
  P := O.P
  E₀ := O.E₀
  F := O.F 2
  kidE := fun _ => crossE G (O.F 2) O.E₀
  kidV := fun _ => repSet G O.P (O.F 2)
  drop := O.dropOf
  hFsub := O.fTwo_subset
  hforest := O.isForest_fTwo
  hFcard := O.card_fTwo_le
  hkidE := fun _ => crossE_subset (O.F 2) O.E₀
  hkidV := fun _ => repSet_subset O.P (O.F 2)
  hkidEdisj := fun i j hij => absurd (Subsingleton.elim i j) hij
  hFkid := fun _ => disjoint_crossE_F (O.F 2) O.E₀
  hdropE := fun e he => Finset.sdiff_subset (Finset.mem_filter.mp he).1
  hdrop_supp := fun e he => (Finset.mem_filter.mp he).2
  hFdrop := by
    rw [Finset.disjoint_left]
    intro e hF hd
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).2 (Finset.mem_union_left _ hF)
  hkid_drop := fun _ => by
    rw [Finset.disjoint_left]
    intro e hk hd
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).2 (Finset.mem_union_right _ hk)
  hcover := fun e he => by
    by_cases hF : e ∈ O.F 2
    · exact Or.inl hF
    · by_cases hX : e ∈ crossE G (O.F 2) O.E₀
      · exact Or.inr (Or.inr (Or.inr ⟨(), hX⟩))
      · by_cases hS : supported G (O.F 2) e
        · refine Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he, ?_⟩, hS⟩)))
          intro hmem
          rcases Finset.mem_union.mp hmem with hFF | hXX
          · exact hF hFF
          · exact hX hXX
        · exact Or.inr (Or.inl (mem_unsupp.mpr hS))
  hshrink := by
    show 4 * (∑ _ : Unit, (repSet G O.P (O.F 2)).card) ≤ O.P.card
    simpa using O.smallV

/-- The loose call's forest is the phase forest. -/
theorem toLoose_F : O.toLoose.F = O.F 2 := rfl

/-- The loose call's retained set is `unsupp ∩ E₀` on the phase forest. -/
theorem toLoose_U : O.toLoose.U = unsupp G (O.F 2) ∩ O.E₀ := rfl

/-- **§4's direction**: the cross edges — the child's whole input — lie in the retained set. -/
theorem kid_subset_U : crossE G (O.F 2) O.E₀ ⊆ O.toLoose.U := fun _ he =>
  Finset.mem_inter.mpr ⟨crossE_subset_unsupp (O.F 2) O.E₀ he, crossE_subset (O.F 2) O.E₀ he⟩

/-- **The paper's `2W` on a §4 node**: `|F 2| + |U| + |crossE| ≤ |F 2| + 2|U|`. -/
theorem lhs_le_two_U :
    O.toLoose.F.card + O.toLoose.U.card + ∑ i, (O.toLoose.kidE i).card
      ≤ O.toLoose.F.card + 2 * O.toLoose.U.card :=
  LooseCall.lhs_le_two_U O.toLoose (fun _ => O.kid_subset_U)

/-- **The two buckets exhaust a forest-free part of the instance**:
`|F 2| + |crossE| ≤ |E₀|` — §4 keeps the forest and hands exactly the rest-of-instance cross edges
to the child. -/
theorem card_F_add_cross_le :
    (O.F 2).card + (crossE G (O.F 2) O.E₀).card ≤ O.E₀.card := by
  rw [← Finset.card_union_of_disjoint
    (disjoint_crossE_F (G := G) (F := O.F 2) (E₀ := O.E₀))]
  exact Finset.card_le_card
    (Finset.union_subset O.fTwo_subset (crossE_subset (O.F 2) O.E₀))

/-- **The spliced answer never exceeds the display's kept-plus-child part**:
`|answer| ≤ |F 2| + |crossE|`.  The child's MSF `B` is a subset of the cross edges, so §4's answer
size is charged against the same two buckets the §3.6 display counts. -/
theorem answer_card_le_lhs :
    O.answer.card ≤ O.toLoose.F.card + ∑ i, (O.toLoose.kidE i).card := by
  have hB : (O.B.image Subtype.val).card ≤ (crossE G (O.F 2) O.E₀).card :=
    Finset.card_le_card (fun e he => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
      exact x.2)
  calc O.answer.card
      = (O.F 2 ∪ O.B.image Subtype.val).card := by rw [O.answer_eq]
    _ ≤ (O.F 2).card + (O.B.image Subtype.val).card := Finset.card_union_le _ _
    _ ≤ (O.F 2).card + (crossE G (O.F 2) O.E₀).card := Nat.add_le_add_left hB _
    _ = O.toLoose.F.card + ∑ i, (O.toLoose.kidE i).card := by
        simp [toLoose]

end ContractOut

end DLMST