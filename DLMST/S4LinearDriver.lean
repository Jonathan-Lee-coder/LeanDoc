import DLMST.S4Linear
import DLMST.S4Hlost

/-!
# 第四百七十八批：§4 收尾链改用潜函数——`hnP`／`j`／`hj` 从表面消失

第四百七十七批的 `Strategy.treeCost_linear` 只用逐实例 display 与 `n ≤ 2m` 证明 `treeCost ≤ c'·m`。
本批把它落到驱动收尾链上，得到**三个新表面**（与 446／475／476 的 `_sched`／`_badFor` 版并列）：

* `theorem_4_1_driver_ownP_badFor_linear` —— 表面 = `hlost`（或 `hbad`）＋ `KB` ＋ `hγ128` ＋
  `hnm : ∀ P E₀, |P| ≤ 2|E₀|` ＋ `htd` ＋ `kn`；**没有** `j`、`hj`、`hnP`；
* `theorem_4_1_driver_ownP_sched_linear` —— 把 `hlost` 换成 `hsched`（474 的定理化）；
* `theorem_4_1_driver_ownP_blockSplitCum_sched_linear` —— 合流表面的线性版（`[Nonempty E]`），
  `hbad` 由 `blockBatch_badFor_SB_splitCum`（468）兑现，`hlost` 由 `hlost_blockBatch_sched`（474）兑现；
* 两条 `_128` 常数特化（`γ = 128`；线性版不需要 `j`，故只固定 `γ`）。

**边界（诚实）**：`hnm`（逐实例"无孤立点"）替代了 `hnP`——它弱得多（不涉 Borůvka 轮数，与 `j`
无关），且由 Algorithm 2 每次调用开头的孤立点剔除保证。`hB`／`hmono`／`hw`／子调用数据
（`F₁`／`hnext`／`S`／`es`／`hmsf`／`hSB`／`hlift`／`hliftmem`）与 `KB`／`htOf`／`htd`／`kn`
照旧在其位；义务 4 不动。

**更正（第 479 批）**：`hnm` 是**统一**前提，在 `P ≠ ∅, E₀ = ∅` 上机检可反驳
（`S4Admissible.not_uniform_nm`），故本文件的定理空真。非空真的替换：
`S4Admissible.theorem_4_1_driver_ownP_badFor_linearAdm` 与
`theorem_4_1_driver_ownP_blockSplitCum_sched_linearAdm`（表面 = 逐 `Adm` 实例的 display ＋
孩子保留性 `hAdmPres`；根的 `n ≤ 2m` 是定理）。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（`badFor` 表面，潜函数版）**：`hlost`（Lemma 3.11 于 `|P|`）＋ `hbad`（Lemma 3.7
原命题）＋ `KB` ＋ `hnm`（逐实例 `n ≤ 2m`）＋ `htd` ⟹ `∃ c', ∀ P E₀, treeCost ≤ c'·|E₀|`；
无 `j`／`hj`／`hnP`。 -/
theorem theorem_4_1_driver_ownP_badFor_linear
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((DL P E₀).historyOpt.lostOn E₀ (DL P E₀).schedOpt : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (hbad : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ¬ supported G (DL P E₀).roundData.F e →
      (DL P E₀).historyOpt.badFor e ((DL P E₀).schedOpt e))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ)
    (hnm : ∀ (P : Finset V) (E₀ : Finset E), (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL DL) (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost (driverLeaf DL) kn P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  Strategy.treeCost_linear (driverLeaf DL) (driverLeaf_wf DL) kn
    (displayC_nonneg (by linarith))
    (fun P E₀ => display_driverLeaf_ownP DL
      (fun P E₀ => evidenceOpt_of_badFor (DL P E₀) (hlost P E₀) (hbad P E₀))
      htOf
      (fun P E₀ => agree_truthOpt (DL P E₀) (htOf P E₀))
      KB P E₀ hγ128 (hnm P E₀) (htd P E₀))
    hnm

/-- **Theorem 4.1（`hsched` 表面，潜函数版）**：`hlost` 换成「调度取 ρ*」，其余同上。 -/
theorem theorem_4_1_driver_ownP_sched_linear
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hB : ∀ (P : Finset V) (E₀ : Finset E) (b i : Fin (tOf P E₀)), (DL P E₀).B b i ⊆ E₀)
    (hbad : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ¬ supported G (DL P E₀).roundData.F e →
      (DL P E₀).historyOpt.badFor e ((DL P E₀).schedOpt e))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (hsched : ∀ (P : Finset V) (E₀ : Finset E),
      (DL P E₀).schedOpt = goodSchedOf (DL P E₀) (htOf P E₀))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ)
    (hnm : ∀ (P : Finset V) (E₀ : Finset E), (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL DL) (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost (driverLeaf DL) kn P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  Strategy.treeCost_linear (driverLeaf DL) (driverLeaf_wf DL) kn
    (displayC_nonneg (by linarith))
    (fun P E₀ => display_driverLeaf_ownP_sched DL hB hbad htOf hsched KB P E₀ hγ128
      (hnm P E₀) (htd P E₀))
    hnm

/-- **`γ = 128` 常数特化（`hsched` 表面，潜函数版）**。 -/
theorem theorem_4_1_driver_ownP_sched_linear_128
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hB : ∀ (P : Finset V) (E₀ : Finset E) (b i : Fin (tOf P E₀)), (DL P E₀).B b i ⊆ E₀)
    (hbad : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ¬ supported G (DL P E₀).roundData.F e →
      (DL P E₀).historyOpt.badFor e ((DL P E₀).schedOpt e))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (hsched : ∀ (P : Finset V) (E₀ : Finset E),
      (DL P E₀).schedOpt = goodSchedOf (DL P E₀) (htOf P E₀))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    (hnm : ∀ (P : Finset V) (E₀ : Finset E), (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL DL) (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = 128 * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost (driverLeaf DL) kn P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_sched_linear DL hB hbad htOf hsched KB (by norm_num) hnm htd kn

/-! ## 合流表面（`[Nonempty E]`）：`hbad` 与 `hlost` 都由块批次构造兑现 -/


/-- **Theorem 4.1（合流表面，潜函数版）**：`hlost` 由 `hlost_blockBatch_sched`（474）兑现，
`hbad` 由 `blockBatch_badFor_SB_splitCum`（468）从子调用数据兑现；表面 = `DL`／`hw`／`hmono`／
子调用数据／`htOf`／`hsched`／`KB`／`hγ128`／`hnm`／`htd`／`kn`。无 `j`／`hj`／`hnP`。 -/
theorem theorem_4_1_driver_ownP_blockSplitCum_sched_linear
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hw : OrderedByWeight G)
    (hmono : ∀ (P : Finset V) (E₀ : Finset E) (e f : E), G.weight e < G.weight f →
      (DL P E₀).slot e ≤ (DL P E₀).slot f)
    (F₁ : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (hnext : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      F₁ P E₀ e ⊆ nextForestL (blockBatch (DL P E₀)) e)
    (S : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (es : ∀ (P : Finset V) (E₀ : Finset E), E → List E)
    (hmsf : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      IsMSFOf G (S P E₀ e) (F₁ P E₀ e))
    (hSB : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ∀ p : Fin (tOf P E₀) × Fin (tOf P E₀), p.1 ≤ ((blockBatch (DL P E₀)).schedOpt e).1 →
        (blockBatch (DL P E₀)).B p.1 p.2 ⊆ S P E₀ e)
    (hlift : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      Path G (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
        ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2)
        (G.src e)) (es P E₀ e)
        (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
          ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2)
          (G.dst e)))
    (hliftmem : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ g ∈ es P E₀ e,
      g ∈ S P E₀ e ∧ G.weight g ≤ G.weight e)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (hsched : ∀ (P : Finset V) (E₀ : Finset E),
      (DL P E₀).schedOpt = goodSchedOf (DL P E₀) (htOf P E₀))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (blockBatch (DL P E₀)))
    {γ : ℝ} (hγ128 : 128 ≤ γ)
    (hnm : ∀ (P : Finset V) (E₀ : Finset E), (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL (fun P E₀ => blockBatch (DL P E₀)))
      (driverStrategyL_wf_opt (fun P E₀ => blockBatch (DL P E₀))) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost (driverLeaf (fun P E₀ => blockBatch (DL P E₀))) kn P E₀ : ℕ) : ℝ) ≤
        c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_badFor_linear (fun P E₀ => blockBatch (DL P E₀))
    (fun P E₀ => hlost_blockBatch_sched (DL P E₀) (htOf P E₀) (hsched P E₀))
    (fun P E₀ => blockBatch_badFor_SB_splitCum (DL P E₀)
      (lt_of_lt_of_le (by norm_num) (htOf P E₀)) hw (hmono P E₀) (F₁ P E₀)
      (hnext P E₀) (S P E₀) (es P E₀) (hmsf P E₀) (hSB P E₀) (hlift P E₀) (hliftmem P E₀))
    htOf KB hγ128 hnm htd kn

/-- **`γ = 128` 常数特化（合流表面，潜函数版）**。 -/
theorem theorem_4_1_driver_ownP_blockSplitCum_sched_linear_128
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hw : OrderedByWeight G)
    (hmono : ∀ (P : Finset V) (E₀ : Finset E) (e f : E), G.weight e < G.weight f →
      (DL P E₀).slot e ≤ (DL P E₀).slot f)
    (F₁ : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (hnext : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      F₁ P E₀ e ⊆ nextForestL (blockBatch (DL P E₀)) e)
    (S : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (es : ∀ (P : Finset V) (E₀ : Finset E), E → List E)
    (hmsf : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      IsMSFOf G (S P E₀ e) (F₁ P E₀ e))
    (hSB : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ∀ p : Fin (tOf P E₀) × Fin (tOf P E₀), p.1 ≤ ((blockBatch (DL P E₀)).schedOpt e).1 →
        (blockBatch (DL P E₀)).B p.1 p.2 ⊆ S P E₀ e)
    (hlift : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      Path G (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
        ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2)
        (G.src e)) (es P E₀ e)
        (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
          ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2)
          (G.dst e)))
    (hliftmem : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ g ∈ es P E₀ e,
      g ∈ S P E₀ e ∧ G.weight g ≤ G.weight e)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (hsched : ∀ (P : Finset V) (E₀ : Finset E),
      (DL P E₀).schedOpt = goodSchedOf (DL P E₀) (htOf P E₀))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (blockBatch (DL P E₀)))
    (hnm : ∀ (P : Finset V) (E₀ : Finset E), (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL (fun P E₀ => blockBatch (DL P E₀)))
      (driverStrategyL_wf_opt (fun P E₀ => blockBatch (DL P E₀))) d).insts,
      (tOf a.1 a.2 : ℝ) = 128 * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost (driverLeaf (fun P E₀ => blockBatch (DL P E₀))) kn P E₀ : ℕ) : ℝ) ≤
        c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_blockSplitCum_sched_linear DL hw hmono F₁ hnext S es hmsf hSB
    hlift hliftmem htOf hsched KB (by norm_num) hnm htd kn

end LeafDriver

end DriverLite

end DLMST
