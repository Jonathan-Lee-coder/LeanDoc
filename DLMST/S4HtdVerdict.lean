import DLMST.S4Admissible
import DLMST.LevelSize

/-!
# 第四百八十七批：全局 `htd` 的机检判决——S4 收尾表面的空真边界

第四百七十九批把「无孤立点」从统一前提换成逐实例 `Adm`＋孩子保留性，但三个
`_linearAdm` 收尾表面（`theorem_4_1_driver_ownP_{badFor,sched,blockSplitCum_sched}_linearAdm`）
仍保留**全局无界**的层级印记前提

  `htd : ∀ (P E₀) (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
     (driverStrategyL_wf_opt DL) d).insts, (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3`.

本批机检：**该前提不可满足**（`E` 非空时）。机制就是 `LevelSize.htd_all_roots_impossible`
（B2）：`htd` 在根 `(∅, E₀)` 的深度 `1` 处把它的任一孩子 `X` 定为 `tOf X = 8γ`，在 `X` 作为
自身根的深度 `0` 处又定为 `tOf X = γ`；`γ ≥ 128 ≠ 0` 故矛盾。孩子下标由 `htd` 自身在深度 `0`
的取值 `tOf ∅ E₀ = γ ≥ 128` 保证存在（根调用 arity `= tOf²`）。因此这些表面与 479 批的
`hnm`／`hnP` 面一样**在陈述层空真**——它们证明的不是合法模型上的界，而是「不存在这样的
`tOf`」。这是模型的索引化缺口（`tOf` 以实例为索引，论文的 `t = γd³` 以调用位置为索引），
不是数学错误。

**诚实读数**：收尾表面的证明只消费**逐根** `htd P E₀`（`p` 处 `display_driverLeaf_ownP`
对每个实例用它自己的链）。逐根形式是 `Theorem41.display_of_roundDataLeaf_nat`（`P E₀` 在参数里，
`d ≤ E₀.card`），S4Driver 的 `strict`／`kids` 链同样逐根。把 `t` 从 `tOf` 移入调用数据
（「逐根 t 随调用而变」）的端到端重述**未写**，约 400–800 行。

**影响面**（`grep` 记数，`∀ P E₀ d` 全局量化的 `htd` 表面 34 处）：S4Admissible 3、
S4LinearDriver 5、S4Driver 1（bounded 但全局）、S4OwnP 2、S4Hlost 2、S4Constants 2、
S4Truth／S4BadFor 各 1、BlockBatch／BatchData／DriverHlost／FindBranch 1–4／FindConn／
FindInputs／FindSplit／FindWle／FrozenDriver／NextForest／ProjSplit／SlotData／
SpokeInBatch／StepDataOpt 各 1。逐根 `htd`（`P E₀` 为参数）的表面不受本判决影响。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

/-- **全局无界 `htd` 不可满足。** 若一个实例索引的 `tOf` 沿**每个**根的层级链都满足
`t = γ(d+1)³`，则矛盾：取任一非空 `E₀`，`htd` 在深度 `0` 给出 `tOf ∅ E₀ = γ ≥ 128`，故根调用
的孩子下标存在（arity `= tOf² > 0`）；同一孩子在母根深度 `1` 处要求 `tOf = 8γ`、在自身根的
深度 `0` 处要求 `tOf = γ`。`d ≤ E₀.card` 的界在全局形式里不存在，故直接取 `d = 1`。 -/
theorem global_htd_false [Nonempty E] {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ)
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ),
      ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL) (driverStrategyL_wf_opt DL) d).insts,
        (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) : False := by
  classical
  set e : E := Classical.arbitrary E
  set E₀ : Finset E := {e} with hE₀
  have hne : E₀.Nonempty := by
    rw [hE₀]
    exact Finset.singleton_nonempty e
  have hroot : ((∅ : Finset V), E₀) ∈
      (Level.chain (∅ : Finset V) E₀ (driverStrategyL DL) (driverStrategyL_wf_opt DL) 0).insts := by
    show ((∅ : Finset V), E₀) ∈ (Level.root (∅ : Finset V) E₀).insts
    exact Finset.mem_singleton_self _
  have ht0 := htd ∅ E₀ 0 ((∅ : Finset V), E₀) hroot
  norm_num at ht0
  have hposR : (0 : ℝ) < (tOf ∅ E₀ : ℝ) := by
    rw [ht0]
    linarith
  have hpos : 0 < tOf ∅ E₀ := by exact_mod_cast hposR
  have hchild : Nonempty (Fin ((driverStrategyL DL ∅ E₀).1)) := by
    refine ⟨⟨0, ?_⟩⟩
    show 0 < tOf ∅ E₀ ^ 2 * 1
    have h2 : 0 < tOf ∅ E₀ ^ 2 := pow_pos hpos 2
    omega
  obtain ⟨i⟩ := hchild
  exact Strategy.htd_all_roots_impossible tOf (driverStrategyL DL) (driverStrategyL_wf_opt DL)
    (by intro h; linarith) hne i (fun Q F₀ d _ => htd Q F₀ d)

/-- **主线 `blockSplitCum_sched_linearAdm` 的 `htd` 前提不可满足**（`DL` 取块批次合成，
与 S4Admissible:378 的陈述逐字一致）。 -/
theorem blockSplitCum_htd_false [Nonempty E] {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ)
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL (fun P E₀ => blockBatch (DL P E₀)))
      (driverStrategyL_wf_opt (fun P E₀ => blockBatch (DL P E₀))) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) : False :=
  global_htd_false (fun P E₀ => blockBatch (DL P E₀)) hγ128 htd

end DriverLite

end DLMST
