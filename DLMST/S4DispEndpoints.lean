import DLMST.S4Admissible

/-!
# 第四百八十八批：空真的解决——逐实例 display 收尾（取代 487 判空的全局 `htd` 收尾）

第四百八十七批机检：三个 `_linearAdm` 收尾面的**全局无界** `htd` 前提不可满足
（`S4HtdVerdict.global_htd_false`），故它们在陈述层空真。本批给出**非空真替换**。

**空真的来源是打包方式，不是数学**：`Strategy.costFN_le_potential_adm` 的归纳逐节点只消费
`hdisp`（该实例自己的 display），从不要求跨根一致的 `tOf`。把收尾面的全局 `htd` 换成
**逐实例 display 前提**（`hdisp`，即 `treeCost_linear_adm` 的输入），定理立即可满足：

* `theorem_4_1_driver_ownP_disp`（一般 `DL`）与
  `theorem_4_1_driver_ownP_blockSplitCum_disp`（块批次合成）机检；两者取代 483 批的三个
  `_linearAdm` 收尾（`badFor`／`sched` 的差别只在 `hdisp` 的**推导**，换到 `hdisp` 作前提后
  合并为同一条定理）。
* 逐实例的 `htd ⟹ display` 推导原样保留：`display_driverLeaf_ownP` 对每个实例用它自己的链与
  `KB`；**单实例**的 `htd` 不被 487 判决触及（判决要同一实例同时作为根与别人的孩子，即两个
  实例的 `htd` 并置）。故新表面既非空真，也不丢失 479 批的非空真替换。
* 非空实例化见证在策略层已有机检（481 `S4AdmWitness.rejectAll_linear_demo`：`rejectAll` 的
  `Σ|kidE| = 0` 使 `hdisp` 平凡成立，`adm_G2` 是真实 `Adm` 实例，`k ≤ c'` 结论落地）。

**注意（诚实）**：`hdisp` 是 §3.6 显示，其逐实例推导（§3.5 证据 + `KB` + 该实例自己的 `htd`）
仍需子调用数据与证据输入——建模输入不变；本批只消除「全局 `tOf` 打包」这一层空真。把 `t`
按论文做成调用位置索引（随调用数据携带）的端到端重构仍未写，约 400–800 行，但**不是**非空真
的必要条件（`hdisp` 已是潜函数归纳的全部输入）。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（非空真收尾，逐实例 display 前提）**：取代
`theorem_4_1_driver_ownP_badFor_linearAdm` 的全局 `htd` 打包——`hdisp` 逐实例给出
（该实例自己的 §3.6 显示），孩子保留性同 479 批。结论：`∃ c' ≥ 0`，对每个 `Adm` 实例
`treeCost ≤ c'·|E₀|`。 -/
theorem theorem_4_1_driver_ownP_disp
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    {C : ℝ} (hC : 0 ≤ C)
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((∑ i, ((driverLeaf DL P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)))
    (hAdmPres : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ∀ i : Fin ((driverLeaf DL P E₀).1),
        Adm G ((driverLeaf DL P E₀).2.kidV i) ((driverLeaf DL P E₀).2.kidE i))
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((treeCost (driverLeaf DL) kn P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  Strategy.treeCost_linear_adm (driverLeaf DL) (driverLeaf_wf DL) kn hC hdisp hAdmPres

/-- **Theorem 4.1（合流面，非空真收尾）**：`DL` 取块批次合成
（`fun P E₀ => blockBatch (DL P E₀)`），取代 `theorem_4_1_driver_ownP_blockSplitCum_sched_linearAdm`
的全局 `htd` 打包。 -/
theorem theorem_4_1_driver_ownP_blockSplitCum_disp
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    {C : ℝ} (hC : 0 ≤ C)
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((∑ i, ((driverLeaf (fun P E₀ => blockBatch (DL P E₀)) P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)))
    (hAdmPres : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ∀ i : Fin ((driverLeaf (fun P E₀ => blockBatch (DL P E₀)) P E₀).1),
        Adm G ((driverLeaf (fun P E₀ => blockBatch (DL P E₀)) P E₀).2.kidV i)
          ((driverLeaf (fun P E₀ => blockBatch (DL P E₀)) P E₀).2.kidE i))
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((treeCost (driverLeaf (fun P E₀ => blockBatch (DL P E₀))) kn P E₀ : ℕ) : ℝ) ≤
        c' * (E₀.card : ℝ) :=
  Strategy.treeCost_linear_adm (driverLeaf (fun P E₀ => blockBatch (DL P E₀)))
    (driverLeaf_wf _) kn hC hdisp hAdmPres

end LeafDriver

end DriverLite

end DLMST
