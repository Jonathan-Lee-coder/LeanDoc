/-
DriverReturn.lean —— 第 215 批：`callGG` 上返回链的形状——选择出的 `es` 非空且全为 `0`，并明式给出链条 `[0]`

第 214 批把第 213 批的逐 `T` 孩子证书在真实驱动 `callGG` 上组装成 `stepGGT`，其中
`es`／`hlift` 经 `liftsLe_of_childConnT` 用经典选择取出。本批刻画这条返回链的**形状**：

* `portalGG_src2`／`portalGG_dst2`：该驱动的门户端点为 `q = 2`、`r = 3`（`e = 2` 的端点
  `0, 1` 的门户是 `2, 3`）；
* `liftsLe_eq_of_nil`：空链的提升必是原地（`q = r`）——所以 `q ≠ r` 迫使链非空；
* `stepGGT_es_ne_nil`／`stepGGT_es_shape`：第 214 批选择出的 `stepGGT.es` **非空**，且由
  `stepGGT_es_sub` 每条都是 `0`——即实际返回的连接边就是孩子实例的最轻门户边；
* `liftsLeGG_explicit`：不依赖经典选择，直接构造 `LiftsLe … q [0] r`：孩子边 `0`
  （端点 `(3,2)`，权 `1`）以 `a = 3, b = 2` 提升，门户 `2`、`3` 即子实例的两个端口；
  `hS`／`hw` 逐条满足（`0 ∈ S`，`σGG 3 = σGG 2 = 4 ∈ S`，`1, 10 ≤ 50`）。

诚实边界：这是**一个见证**上的形状事实（返回边确为 `0`），不是「返回连接必存在」的一般
定理——一般实例的产出过程仍未建模（B1 其余）；B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.DriverGeneralT

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open Classical
open DriverGeneral

noncomputable section

namespace DriverGeneral

/-! ## 门户端点 -/

/-- 驱动辐条口径下 `e = 2` 的起点门户是 `2`。 -/
theorem portalGG_src2 :
    portal GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2) (GG.src (2 : Fin 7)) = (2 : Fin 4) := by
  rw [callGG_sched_two, callGG_spoke_eq, src_two, portal_0]

/-- 驱动辐条口径下 `e = 2` 的终点门户是 `3`。 -/
theorem portalGG_dst2 :
    portal GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2) (GG.dst (2 : Fin 7)) = (3 : Fin 4) := by
  rw [callGG_sched_two, callGG_spoke_eq, dst_two, portal_1]

/-! ## 空链只能是原地 -/

/-- 空链的提升必为原地：`q = r`。 -/
theorem liftsLe_eq_of_nil {S : Finset (Fin 7)} {θ : ℝ} {σ : Fin 4 → Fin 7}
    {q r : Fin 4} (h : LiftsLe GG σ S θ q [] r) : q = r := by
  cases h
  rfl

/-! ## 选择出的链非空 -/

/-- 第 214 批选择出的返回链**非空**：端口 `2 ≠ 3`，空链不可能。 -/
theorem stepGGT_es_ne_nil : stepGGT.es ≠ [] := by
  intro hnil
  have hq : portal GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2) (GG.src (2 : Fin 7)) =
      portal GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
        (callGG.sched (2 : Fin 7)).2) (GG.dst (2 : Fin 7)) := by
    have h := stepGGT.hlift
    rw [hnil] at h
    exact liftsLe_eq_of_nil h
  rw [portalGG_src2, portalGG_dst2] at hq
  exact absurd hq (by decide)

/-- **返回链的形状**：非空，且每条边都是 `0`（结合第 214 批 `stepGGT_es_sub`）。 -/
theorem stepGGT_es_shape : stepGGT.es ≠ [] ∧
    ∀ f ∈ stepGGT.es, f = (0 : Fin 7) :=
  ⟨stepGGT_es_ne_nil,
    fun f hf => Finset.mem_singleton.mp (stepGGT_es_sub f hf)⟩

/-! ## 明式链条 `[0]` -/

/-- **明式返回证书**：`LiftsLe … q [0] r`——孩子边 `0`（端点 `(3,2)`、权 `1`）以
`a = 3, b = 2` 提升，门户 `2`、`3` 恰是两个端口；`hS`／`hw` 逐条成立。 -/
theorem liftsLeGG_explicit : LiftsLe GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
    (callGG.sched (2 : Fin 7)).2) ({0, 1, 3, 4, 5, 6} : Finset (Fin 7))
    (GG.weight (2 : Fin 7))
    (portal GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2) (GG.src (2 : Fin 7)))
    [0]
    (portal GG (callGG.history.spoke (callGG.sched (2 : Fin 7)).1
      (callGG.sched (2 : Fin 7)).2) (GG.dst (2 : Fin 7))) := by
  rw [portalGG_src2, portalGG_dst2]
  refine LiftsLe.step (a := (3 : Fin 4)) (b := (2 : Fin 4))
    (f := (0 : Fin 7)) (es := []) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ LiftsLe.nil
  · rw [callGG_spoke_eq]
    exact portal_3
  · rw [callGG_spoke_eq]
    exact portal_2
  · right
    constructor <;> decide
  · decide
  · rw [callGG_spoke_eq, σGG_3]
    decide
  · rw [callGG_spoke_eq, σGG_2]
    decide
  · rw [w_zero, w_two]
    norm_num
  · rw [callGG_spoke_eq, σGG_3, w_four, w_two]
    norm_num
  · rw [callGG_spoke_eq, σGG_2, w_four, w_two]
    norm_num

end DriverGeneral

end

end DLMST