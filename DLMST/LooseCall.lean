import DLMST.Procedure
import DLMST.Contract

/-!
# 第 310 批：覆盖式调用记录（`LooseCall`）——论文的允许重计记账

`ContractStrategy` 已机检证明 §3.6 的 `CallOut`（`hUkid`：孩子输入避开 `U(F) = unsupp ∩ E₀`）
与 §4 的孩子输入（`crossE ⊆ unsupp ∩ E₀`，且 §4 的递归正是关于这些边）不可能相容
（`CallOut.not_subset_kidE_of_crossE`、`CallOut.not_mem_kidE_of_phase`）。本批把矛盾落到它的
出处：**论文的记账本身就是允许重计的计数上界**，不是划分。

* 显示行 `|F| + |U(F)| + Σ_j |B_j| ≤ O_h(N) + 2W`：`W` 出现两次——
  `|U(F)| ≤ W`（Lemma 1.5）与「被拒绝标签在首次无效投影处新插入一次」的 `≤ W` 分开计入。
  **版本注**：该显示行与 `W` 记号出自分节版 `paper/mst-O-m--certificate-procedure.pdf`；
  单册 `final.pdf` 没有 §1.6 节号、也没有 `2W` 写法（两份文本的记账表述不同）。本文件按分节版引用；
* 论文对标签的排他性只说了「each entering label goes to at most one child」（孩子间互斥），
  没有要求孩子输入与 `U(F)` 不相交；`unsupp` 的定义注释即「everything recurses on」；
* 于是同一条 unsupported 边既计入 `|U(F)|`、又进入某个孩子——这正是 §4 的做法。

本批定义 `LooseCall`：`CallOut` 去掉 `hUkid`，其余字段（孩子 ⊆ 实例、孩子两两不交、`F` 与
孩子不交、`drop ⊆ supported`、覆盖、`4·Σ|kidV| ≤ |P|`）全部保留。给出的机检结果是：

1. `LooseCall.partition_double`：**双计恒等式**
   `|F| + |U| + |drop| + Σ|kid| = |E₀| + |U ∩ ⋃kid|`——重计的部分恰是重叠；
2. `LooseCall.lhs_le_add_overlap`：由此得 `LHS ≤ |E₀| + |U ∩ ⋃kid|`；
3. `LooseCall.sum_kidE_le_U`／`lhs_le_two_U`：若孩子输入落在 `U` 里（驱动与 §4 的方向），
   则 `Σ|kid| ≤ |U|`，显示左边 `≤ |F| + 2|U|`——即论文 `2W` 的形状；
4. `CallOut.toLoose`：严格记录嵌入为宽松记录（忘掉 `hUkid`）；并在严格情形下
   `CallOut.toLoose_overlap_eq_empty` 证明重叠为空，`CallOut.toLoose_partition` 把
   `partition_double` 退化为 `partition_eq`——严格是零重叠特例；
5. `LooseCall.crossE_subset_U`：§4 的跨边整体落在 `U` 里，宽松接口不禁止孩子持有它们；
6. `LooseCall.reindex`：孩子按等价重标号。

**边界（诚实）**：本批只建立接口层与两条计数恒等式。「驱动 → `LooseCall`」（派发边入孩子）与
「§4 → `LooseCall`」（`kidE` 取跨边的一份划分）是下一批的实例化；把 `Σ|kid| ≤ |U|` 接进 §3.6
显示层的数值输入再下一批。B1 其余（子调用对象、选择层推出 `|cbatch| ≤ 2(n−1)`）与 B2 均不变；
已有的 `CallOut`／`CallPart` 定理全部保持并仍然为真（`hUkid` 是严格构造的真实性质，不是假前提），
故本批不废除任何已验证命题。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **一次调用的覆盖式记账（论文口径）**：`F` 是返回森林，`U(F) = unsupp ∩ E₀` 是保留集，
`kidE i` 是第 `i` 个孩子的输入，`drop` 是被 `F` 支持而丢弃的边。

与 `CallOut` 同字段，**唯一**的差别是没有 `hUkid`：孩子输入允许与 `U(F)` 重叠——论文的
`2W` 上界正是按「同一条 unsupported 边既属 `U(F)` 又进入某个孩子」重计的。覆盖是析取式，
故不再有四桶划分恒等式，只有 `partition_double`（双计恒等式）。 -/
structure LooseCall (G : WGraph V E) (ι : Type*) [Fintype ι] where
  P : Finset V
  E₀ : Finset E
  F : Finset E
  kidE : ι → Finset E
  kidV : ι → Finset V
  drop : Finset E
  hFsub : F ⊆ E₀
  hforest : IsForest G F
  hFcard : F.card ≤ P.card
  hkidE : ∀ i, kidE i ⊆ E₀
  hkidV : ∀ i, kidV i ⊆ P
  hkidEdisj : ∀ i j, i ≠ j → Disjoint (kidE i) (kidE j)
  hFkid : ∀ i, Disjoint F (kidE i)
  hdropE : drop ⊆ E₀
  hdrop_supp : ∀ e ∈ drop, supported G F e
  hFdrop : Disjoint F drop
  hkid_drop : ∀ i, Disjoint (kidE i) drop
  hcover : ∀ e ∈ E₀, e ∈ F ∨ e ∈ unsupp G F ∨ e ∈ drop ∨ ∃ i, e ∈ kidE i
  hshrink : 4 * (∑ i, (kidV i).card) ≤ P.card

namespace LooseCall

variable {ι : Type*} [Fintype ι] (L : LooseCall G ι)

/-- 实例的未支持边——论文的 `U(F)` 限制在本实例。 -/
noncomputable def U (L : LooseCall G ι) : Finset E := unsupp G L.F ∩ L.E₀

theorem U_sub (L : LooseCall G ι) : L.U ⊆ L.E₀ := Finset.inter_subset_right

theorem FU_disjoint (L : LooseCall G ι) : Disjoint L.F L.U :=
  (disjoint_unsupp (G := G) (F := L.F)).mono_right Finset.inter_subset_left

/-- `U(F)` 与丢弃桶不交：丢弃的边被支持，`U(F)` 的边不被支持。`CallOut` 把它当字段
（`hUdrop`）；在覆盖式记账里它是 `hdrop_supp` 的推论。 -/
theorem drop_disjoint_U (L : LooseCall G ι) : Disjoint L.U L.drop := by
  rw [Finset.disjoint_left]
  intro e he hd
  exact (mem_unsupp.mp (Finset.mem_inter.mp he).1) (L.hdrop_supp e hd)

theorem kids_disjoint (L : LooseCall G ι) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) L.kidE :=
  fun i _ j _ hij => L.hkidEdisj i j hij

/-- 四桶只覆盖、不划分。 -/
theorem cover_eq (L : LooseCall G ι) :
    L.E₀ = L.F ∪ L.U ∪ L.drop ∪ Finset.univ.biUnion L.kidE := by
  ext e
  constructor
  · intro he
    rcases L.hcover e he with hF | hU | hD | ⟨i, hi⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hF))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hU, he⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hD)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  · intro he
    rcases Finset.mem_union.mp he with h | hk
    · rcases Finset.mem_union.mp h with h | hD
      · rcases Finset.mem_union.mp h with hF | hU
        · exact L.hFsub hF
        · exact L.U_sub hU
      · exact L.hdropE hD
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hk
      exact L.hkidE i hi

/-- 孩子并的基数 = 孩子基数之和（两两不交）。 -/
theorem biUnion_kidE_card (L : LooseCall G ι) :
    (Finset.univ.biUnion L.kidE).card = ∑ i, (L.kidE i).card := by
  rw [Finset.card_biUnion]
  intro i _ j _ hij
  exact L.hkidEdisj i j hij

/-- **双计恒等式**：四桶之和超过实例规模的部分，恰好是保留集与孩子输入的重叠。
严格 `CallOut` 的重叠为 `∅`，退化为 `partition_eq`（`CallOut.toLoose_partition`）。 -/
theorem partition_double (L : LooseCall G ι) :
    L.F.card + L.U.card + L.drop.card + ∑ i, (L.kidE i).card
      = L.E₀.card + ((Finset.univ.biUnion L.kidE) ∩ L.U).card := by
  set K := Finset.univ.biUnion L.kidE
  set K' := K \ L.U
  have hK : K.card = ∑ i, (L.kidE i).card := L.biUnion_kidE_card
  have hKsplit : K.card = K'.card + (K ∩ L.U).card := by
    have hunion : K' ∪ (K ∩ L.U) = K := by
      ext e
      constructor
      · intro he
        rcases Finset.mem_union.mp he with h | h
        · exact (Finset.mem_sdiff.mp h).1
        · exact (Finset.mem_inter.mp h).1
      · intro he
        by_cases hu : e ∈ L.U
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he, hu⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hu⟩)
    have hdisj : Disjoint K' (K ∩ L.U) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    calc K.card = (K' ∪ (K ∩ L.U)).card := by rw [hunion]
      _ = K'.card + (K ∩ L.U).card := Finset.card_union_of_disjoint hdisj
  have hK'U : Disjoint K' L.U := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp h1).2 h2
  have hFK : Disjoint L.F K := by
    rw [Finset.disjoint_left]
    intro e hF hk
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hk
    exact Finset.disjoint_left.mp (L.hFkid i) hF hi
  have hDK : Disjoint L.drop K := by
    rw [Finset.disjoint_left]
    intro e hD hk
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hk
    exact Finset.disjoint_left.mp (L.hkid_drop i) hi hD
  have hK'F : Disjoint K' L.F := (hFK.mono_right Finset.sdiff_subset).symm
  have hK'D : Disjoint K' L.drop := (hDK.mono_right Finset.sdiff_subset).symm
  have hFDK' : Disjoint (L.F ∪ L.drop) K' :=
    Finset.disjoint_union_left.mpr ⟨hK'F.symm, hK'D.symm⟩
  have hE : L.E₀ = (L.F ∪ L.drop ∪ K') ∪ L.U := by
    ext e
    constructor
    · intro he
      rcases L.hcover e he with hF | hU | hD | hk
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ hF))
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hU, he⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ hD))
      · obtain ⟨i, hi⟩ := hk
        by_cases hu : e ∈ L.U
        · exact Finset.mem_union_right _ hu
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _
              (Finset.mem_sdiff.mpr
                ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩, hu⟩))
    · intro he
      rcases Finset.mem_union.mp he with h | hU
      · rcases Finset.mem_union.mp h with h | hK'
        · rcases Finset.mem_union.mp h with hF | hD
          · exact L.hFsub hF
          · exact L.hdropE hD
        · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hK').1
          exact L.hkidE i hi
      · exact L.U_sub hU
  have hdisjU : Disjoint (L.F ∪ L.drop ∪ K') L.U := by
    rw [Finset.disjoint_left]
    intro e he hu
    rcases Finset.mem_union.mp he with h | hK'
    · rcases Finset.mem_union.mp h with hF | hD
      · exact Finset.disjoint_left.mp L.FU_disjoint hF hu
      · exact Finset.disjoint_left.mp L.drop_disjoint_U hu hD
    · exact Finset.disjoint_left.mp hK'U hK' hu
  have hcard : L.E₀.card = L.F.card + L.drop.card + K'.card + L.U.card := by
    rw [hE, Finset.card_union_of_disjoint hdisjU]
    have h1 : (L.F ∪ L.drop ∪ K').card = (L.F ∪ L.drop).card + K'.card :=
      Finset.card_union_of_disjoint hFDK'
    have h2 : (L.F ∪ L.drop).card = L.F.card + L.drop.card :=
      Finset.card_union_of_disjoint L.hFdrop
    omega
  omega

/-- 若重计项为空，双计恒等式退化为划分恒等式。 -/
theorem partition_of_overlap_eq_empty (L : LooseCall G ι)
    (h : (Finset.univ.biUnion L.kidE) ∩ L.U = ∅) :
    L.F.card + L.U.card + L.drop.card + ∑ i, (L.kidE i).card = L.E₀.card := by
  have hh := L.partition_double
  rw [h, Finset.card_empty, Nat.add_zero] at hh
  exact hh

/-- 显示左边至多「实例规模 + 重叠」。 -/
theorem lhs_le_add_overlap (L : LooseCall G ι) :
    L.F.card + L.U.card + ∑ i, (L.kidE i).card
      ≤ L.E₀.card + ((Finset.univ.biUnion L.kidE) ∩ L.U).card := by
  have h := L.partition_double
  omega

/-- 孩子输入落在 `U` 里时（驱动与 §4 的方向），`Σ|kid| ≤ |U|`。 -/
theorem sum_kidE_le_U (L : LooseCall G ι) (hkidU : ∀ i, L.kidE i ⊆ L.U) :
    ∑ i, (L.kidE i).card ≤ L.U.card := by
  rw [← L.biUnion_kidE_card]
  exact Finset.card_le_card (fun e he => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp he
    exact hkidU i hi)

/-- **论文的 `2W` 形状**：孩子输入 ⊆ `U(F)` 时，显示左边 `≤ |F| + 2|U|`。 -/
theorem lhs_le_two_U (L : LooseCall G ι) (hkidU : ∀ i, L.kidE i ⊆ L.U) :
    L.F.card + L.U.card + ∑ i, (L.kidE i).card ≤ L.F.card + 2 * L.U.card := by
  have h := L.sum_kidE_le_U hkidU
  omega

/-- §4 的跨边整体落在 `U(F)` 里——宽松接口不禁止孩子持有它们。 -/
theorem crossE_subset_U (L : LooseCall G ι) :
    crossE G L.F L.E₀ ⊆ L.U :=
  fun _ he => Finset.mem_inter.mpr
    ⟨crossE_subset_unsupp (G := G) (F := L.F) (E₀ := L.E₀) he,
      crossE_subset (G := G) (F := L.F) (E₀ := L.E₀) he⟩

/-- 孩子按索引等价重标号。 -/
def reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (L : LooseCall G ι) : LooseCall G ι' where
  P := L.P
  E₀ := L.E₀
  F := L.F
  kidE := fun i => L.kidE (e.symm i)
  kidV := fun i => L.kidV (e.symm i)
  drop := L.drop
  hFsub := L.hFsub
  hforest := L.hforest
  hFcard := L.hFcard
  hkidE := fun i => L.hkidE (e.symm i)
  hkidV := fun i => L.hkidV (e.symm i)
  hkidEdisj := fun i j hij =>
    L.hkidEdisj _ _ (fun h => hij (e.symm.injective h))
  hFkid := fun i => L.hFkid (e.symm i)
  hdropE := L.hdropE
  hdrop_supp := L.hdrop_supp
  hFdrop := L.hFdrop
  hkid_drop := fun i => L.hkid_drop (e.symm i)
  hcover := by
    intro x hx
    rcases L.hcover x hx with hF | hU | hD | ⟨i, hi⟩
    · exact Or.inl hF
    · exact Or.inr (Or.inl hU)
    · exact Or.inr (Or.inr (Or.inl hD))
    · exact Or.inr (Or.inr (Or.inr ⟨e i, by simpa using hi⟩))
  hshrink := by
    have h : (∑ i : ι', (L.kidV (e.symm i)).card) = ∑ j : ι, (L.kidV j).card :=
      Equiv.sum_comp e.symm (fun j => (L.kidV j).card)
    rw [h]
    exact L.hshrink

end LooseCall

namespace CallOut

variable {ι : Type*} [Fintype ι]

/-- 严格记录嵌入为宽松记录：只忘掉 `hUkid`，其余字段原样保留。 -/
def toLoose (O : CallOut G ι) : LooseCall G ι where
  P := O.P
  E₀ := O.E₀
  F := O.F
  kidE := O.kidE
  kidV := O.kidV
  drop := O.drop
  hFsub := O.hFsub
  hforest := O.hforest
  hFcard := O.hFcard
  hkidE := O.hkidE
  hkidV := O.hkidV
  hkidEdisj := O.hkidEdisj
  hFkid := O.hFkid
  hdropE := O.hdropE
  hdrop_supp := O.hdrop_supp
  hFdrop := O.hFdrop
  hkid_drop := O.hkid_drop
  hcover := O.hcover
  hshrink := O.hshrink

/-- 严格调用的重计项为零：`hUkid` 正是「孩子 ∩ U = ∅」。 -/
theorem toLoose_overlap_eq_empty (O : CallOut G ι) :
    (Finset.univ.biUnion O.kidE ∩ (unsupp G O.F ∩ O.E₀)) = ∅ := by
  have hsub : Finset.univ.biUnion O.kidE ∩ (unsupp G O.F ∩ O.E₀) ⊆ ∅ := by
    intro e he
    obtain ⟨hK, hU⟩ := Finset.mem_inter.mp he
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hK
    exact (Finset.disjoint_left.mp (O.hUkid i) hU hi).elim
  exact Finset.Subset.antisymm hsub (Finset.empty_subset _)

/-- 严格情形是零重叠特例：`partition_double` 退化为 `partition_eq`。 -/
theorem toLoose_partition (O : CallOut G ι) :
    O.F.card + O.U.card + O.drop.card + ∑ i, (O.kidE i).card = O.E₀.card :=
  LooseCall.partition_of_overlap_eq_empty O.toLoose O.toLoose_overlap_eq_empty

end CallOut

end DLMST