import DLMST.S4DriverFix

/-!
# 第四百九十一批：`KB`（`KidBound`）建模输入的非空见证——`Gloop` 上的具体实例

第四百九十批在 `Gloop` 上机检了 `Adm`（`adm_gloop`）、孩子保留性（`exDL_pres`，即 `hAdmPres`
的可满足性）与 display（`exDL_disp`）。本批补上最后一个列出的建模输入 **`KB`**：p. 24 的每调用
输入计数结构 `KidBound`（孩子输入 ⊆ `U ∪` 轮输入 ∪ 块输入，尺寸 `2(n−1)` 与 `(n−1) + r²n`，
`r = 8t³`）在 `exDL` 上有**具体居民**：

* `exDL_inp_sub`——`ofScan` 的孩子输入是 `E₀` 的过滤，故 `inp' ⊆ E₀`（逐实例展开）；
* `exDL_kidBound`——取 `roundIn := ∅`、`blkIn := E₀`：`hsub` 由 `inp' ⊆ E₀` 直接给出，`hround`
  是 `0 ≤ 2(n−1)`（`|P| = 1`），`hblk` 是 `|E₀| ≤ (n−1) + (8·128³)²·n`（`|E₀| ≤ 1 ≤ (8·128³)²`）；
* `endsIn_gloop_singleton`——`{0}` 实例的端点闭合（`hen​ds` 显式化，非空 `E₀` 时 `|P| = 1` 的来源）；
* `demo_kb_gloop`——`Adm ∧ EndsIn` 具体实例上的 `KidBound` 居民。

**边界（诚实）**：这见证的是 `KB` 这一**结构输入自身可满足**，不是论文 §3.5 → display 的推导链
本身——`EvOn`（`EvidenceOpt`）、`agree`、`htd` 与推导（`display_driverLeaf_ownP` /
`display_of_driver_opt`）仍是建模输入（490 批已把 `hdisp` 在具体族上**直接证明**，绕开该链）；
487 的全局 `htd` 判决、489 的总族反驳、490 的 `EndsIn` 修复打包均不变。义务 4 不动。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

-- `⋃` over `Fin (128)`（`KidBound` 的轮/块索引）令结构字段类型的定义等价检查很深（同一现象见
-- `DriverGeneral`，那里设 8000）。
set_option maxRecDepth 8000

namespace DriverLite

namespace LeafDriver

/-- 轮输入：全空（`|P| = 1` 时轮限额 `2(n−1) = 0` 恰满）。 -/
noncomputable def exDL_roundIn (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)) :
    Fin (tOf128 P E₀ ^ 2) → Finset (Fin 1) := fun _ => ∅

/-- 块输入：整个实例（块限额 `(8·128³)²` 相对单边实例极松）。 -/
noncomputable def exDL_blkIn (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)) :
    Fin (tOf128 P E₀) → Finset (Fin 1) := fun _ => E₀

/-- `ofScan` 装配的 round data 的 `inp` 是 `E₀` 的过滤，故孩子输入落在实例内。 -/
theorem exDL_inp_sub (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)) (h : EndsIn Gloop P E₀)
    (p : Fin (tOf128 P E₀ ^ 2) × Fin 1) :
    (exDL P E₀ h).roundData.inp' p ⊆ E₀ := by
  intro x hx
  simp only [DriverLite.roundData, CallOut.RoundData.inp', CallOut.RoundData.ofScan] at hx
  exact (Finset.mem_filter.mp hx).1

/-- 每个孩子输入都进块并（`blkIn` 覆盖整个 `E₀`）。 -/
theorem exDL_hsub (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)) (h : EndsIn Gloop P E₀)
    (p : Fin (tOf128 P E₀ ^ 2) × Fin 1) :
    (exDL P E₀ h).roundData.inp' p ⊆
      (exDL P E₀ h).roundData.toCall.U ∪
        (Finset.univ.biUnion (exDL_roundIn P E₀) ∪
          Finset.univ.biUnion (exDL_blkIn P E₀)) := by
  intro x hx
  have hxE : x ∈ E₀ := exDL_inp_sub P E₀ h p hx
  have hxB : x ∈ Finset.univ.biUnion (exDL_blkIn P E₀) :=
    Finset.mem_biUnion.mpr ⟨⟨0, by show (0 : ℕ) < 128; norm_num⟩,
      Finset.mem_univ _, hxE⟩
  generalize hA : (Finset.univ.biUnion (exDL_roundIn P E₀)) = A at *
  generalize hB : (Finset.univ.biUnion (exDL_blkIn P E₀)) = B at *
  exact Finset.mem_union_right _ (Finset.mem_union_right _ hxB)

/-- **`KB` 的具体居民**：`roundIn := ∅`、`blkIn := E₀`；尺寸约束由 `|P| = 1`（`EndsIn` 且
`E₀ ≠ ∅`）与 `|E₀| ≤ 1` 给出，块限额 `(8·128³)²` 对单边实例恒成立。 -/
noncomputable def exDL_kidBound (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)) (h : EndsIn Gloop P E₀) :
    KidBound (exDL P E₀ h) where
  roundIn := exDL_roundIn P E₀
  blkIn := exDL_blkIn P E₀
  hsub := by
    intro p
    exact exDL_hsub P E₀ h p
  hround := by
    intro i
    show (∅ : Finset (Fin 1)).card ≤ 2 * (P.card - 1)
    exact Nat.zero_le _
  hblk := by
    intro b
    show E₀.card ≤ (P.card - 1) + (8 * 128 ^ 3) ^ 2 * P.card
    rcases Finset.eq_empty_or_nonempty E₀ with h0 | ⟨e, he⟩
    · rw [h0]
      exact Nat.zero_le _
    · have hle1 : E₀.card ≤ 1 := by simpa using Finset.card_le_univ E₀
      have hP : 0 < P.card := by
        obtain ⟨hs, -⟩ := h e he
        exact Finset.card_pos.mpr ⟨Gloop.src e, hs⟩
      have hmul : 1 ≤ (8 * 128 ^ 3) ^ 2 * P.card :=
        Nat.succ_le_of_lt (Nat.mul_pos (by norm_num) hP)
      omega

/-- `{0}` 实例的端点闭合：自环两端都是 0。 -/
theorem endsIn_gloop_singleton :
    EndsIn Gloop ({0} : Finset (Fin 1)) ({0} : Finset (Fin 1)) := by
  intro e he
  rw [Finset.mem_singleton] at he
  subst he
  exact ⟨Finset.mem_singleton_self 0, Finset.mem_singleton_self 0⟩

/-- **具体实例上的 `KB`**：`Adm {0} {0}`（`adm_gloop`）且 `EndsIn`，`KidBound` 有居民。 -/
noncomputable def demo_kb_gloop :
    KidBound (exDL ({0} : Finset (Fin 1)) ({0} : Finset (Fin 1)) endsIn_gloop_singleton) :=
  exDL_kidBound {0} {0} endsIn_gloop_singleton

end LeafDriver

end DriverLite

end DLMST
