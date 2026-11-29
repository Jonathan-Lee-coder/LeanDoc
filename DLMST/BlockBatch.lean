import DLMST.FrozenDriver

/-!
# 第四百五十五批：块批次驱动——`hfroz` 与 `hbB` 同时由构造给出

第四百五十三批留下 `hbB`（`e` 在它自己那一轮的批次里），第四百五十四批用 `frozen` 把 `hfroz`
变成构造。本批把两者合成一个更干净的构造：**块批次** `B b _` = 调度第一下标为 `b` 的 `E₀` 边。

* `DriverLite.blockBatch` —— 第 `b` 块（任意槽位）的批次是块内边集
  `E₀.filter (fun e => (R.schedOpt e).1 = b)`；槽位、门户、配额照抄；
* `blockBatch_frozen` —— 它恰是 `frozen (blockBatch R) h0`（定义相等）：`hfroz` 是 `rfl`；
* `blockBatch_mem_B` —— `e ∈ E₀` ⟹ `e` 在自己的块批次里（`Finset.mem_filter` 两行）：`hbB` 是定理；
* `DriverLite.blockBatch_badFor` —— 批次数据表面（无 `hfroz`／`hbB`）在同一驱动上给出 `hbad`；
* `LeafDriver.theorem_4_1_driver_ownP_block` —— Theorem 4.1 的块批次表面。

**边界（诚实）**：块批次是**建模选择**（论文的批次是轮内输入；本驱动把「块内边集」取作批次）。
其余表面（`hlost`／`hw`／`spk`／子递归数据／`htOf`／`KB`／`hnP`／`htd`／常数）不变；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **块批次驱动**：第 `b` 块任意槽位的批次都是调度落在 `b` 块的 `E₀` 边。 -/
noncomputable def blockBatch (R : DriverLite G P E₀ t) : DriverLite G P E₀ t where
  slot := R.slot
  Pp := R.Pp
  hP' := R.hP'
  hbudget := R.hbudget
  hends := R.hends
  B := fun b _ => E₀.filter fun e => (R.schedOpt e).1 = b
  quota := R.quota
  hquota := R.hquota

/-- 块批次驱动的调度与原驱动相同（槽位照抄）。 -/
theorem blockBatch_schedOpt (R : DriverLite G P E₀ t) :
    (blockBatch R).schedOpt = R.schedOpt := rfl

/-- 块批次驱动的逐轮数据与原驱动相同。 -/
theorem blockBatch_roundData (R : DriverLite G P E₀ t) :
    (blockBatch R).roundData = R.roundData := rfl

/-- **块批次就是冻结驱动**：`hfroz` 由 `rfl` 给出。 -/
theorem blockBatch_frozen (R : DriverLite G P E₀ t) (h0 : 0 < t) :
    frozen (blockBatch R) h0 = blockBatch R := rfl

/-- **`hbB` 由构造给出**：`e ∈ E₀` ⟹ `e` 在自己的块批次里。 -/
theorem blockBatch_mem_B (R : DriverLite G P E₀ t) {e : E} (he : e ∈ E₀) :
    e ∈ (blockBatch R).B ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2 :=
  Finset.mem_filter.mpr ⟨he, rfl⟩

/-- **`hbad`（块批次表面）**：`hfroz` 与 `hbB` 都已由构造给出；结论与前提都在块批次驱动上。 -/
theorem blockBatch_badFor (R : DriverLite G P E₀ t) (h0 : 0 < t)
    (hw : OrderedByWeight G)
    (spk : ∀ e ∈ E₀, ∃ a c : E,
      (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 (G.src e) = some a ∧
      (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 (G.dst e) = some c ∧
      other G (G.src e) a ≠ other G (G.dst e) c)
    (F₁ : E → Finset E)
    (hret : ∀ e ∈ E₀, ∀ i, (((blockBatch R).schedOpt e).2).val + 1 ≤ i.val →
      F₁ e ⊆ (blockBatch R).historyOpt.forest ((blockBatch R).schedOpt e).1 i)
    (hsub : ∀ e ∈ E₀, F₁ e ⊆ (blockBatch R).roundData.F)
    (S : E → Finset E) (es : E → List E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hσS : ∀ e ∈ E₀, ∀ x g,
      (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 x = some g → g ∈ S e)
    (hlift : ∀ e ∈ E₀, Path G (portalOpt G ((blockBatch R).historyOpt.spoke
      ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) (G.src e)) (es e)
      (portalOpt G ((blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
      ((blockBatch R).schedOpt e).2) (G.dst e)))
    (hliftmem : ∀ e ∈ E₀, ∀ g ∈ es e, g ∈ S e ∧ G.weight g ≤ G.weight e) :
    ∀ e ∈ E₀, ¬ supported G (blockBatch R).roundData.F e →
      (blockBatch R).historyOpt.badFor e ((blockBatch R).schedOpt e) := by
  have h := frozen_badFor_of_batchData (blockBatch R) h0 hw spk
    (fun e he => blockBatch_mem_B R he) F₁ hret hsub S es hmsf hσS hlift hliftmem
  rwa [blockBatch_frozen] at h

end DriverLite

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（块批次表面）**：`hfroz` 与 `hbB` 已由构造消去；表面 = `hlost` + `hw` + `spk`
+ 子递归数据 + `htOf`／`KB`／`hnP`／`htd` + 常数条件。 -/
theorem theorem_4_1_driver_ownP_block
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((blockBatch (DL P E₀)).historyOpt.lostOn E₀ (blockBatch (DL P E₀)).schedOpt : ℝ) *
        Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (hw : ∀ (P : Finset V) (E₀ : Finset E), OrderedByWeight G)
    (spk : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∃ a c : E,
      (blockBatch (DL P E₀)).historyOpt.spoke ((blockBatch (DL P E₀)).schedOpt e).1
        ((blockBatch (DL P E₀)).schedOpt e).2 (G.src e) = some a ∧
      (blockBatch (DL P E₀)).historyOpt.spoke ((blockBatch (DL P E₀)).schedOpt e).1
        ((blockBatch (DL P E₀)).schedOpt e).2 (G.dst e) = some c ∧
      other G (G.src e) a ≠ other G (G.dst e) c)
    (F₁ : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (hret : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ i,
      (((blockBatch (DL P E₀)).schedOpt e).2).val + 1 ≤ i.val →
        F₁ P E₀ e ⊆ (blockBatch (DL P E₀)).historyOpt.forest
          ((blockBatch (DL P E₀)).schedOpt e).1 i)
    (hsub : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      F₁ P E₀ e ⊆ (blockBatch (DL P E₀)).roundData.F)
    (S : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (es : ∀ (P : Finset V) (E₀ : Finset E), E → List E)
    (hmsf : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      IsMSFOf G (S P E₀ e) (F₁ P E₀ e))
    (hσS : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ x g,
      (blockBatch (DL P E₀)).historyOpt.spoke ((blockBatch (DL P E₀)).schedOpt e).1
        ((blockBatch (DL P E₀)).schedOpt e).2 x = some g → g ∈ S P E₀ e)
    (hlift : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      Path G (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
        ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2)
        (G.src e)) (es P E₀ e) (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
        ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2)
        (G.dst e)))
    (hliftmem : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ g ∈ es P E₀ e,
      g ∈ S P E₀ e ∧ G.weight g ≤ G.weight e)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (blockBatch (DL P E₀)))
    {γ : ℝ} (hγ128 : 128 ≤ γ) {j : ℕ}
    (hj : displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8)
    (hnP : ∀ (P : Finset V) (E₀ : Finset E),
      (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL (fun P E₀ => blockBatch (DL P E₀)))
      (driverStrategyL_wf_opt (fun P E₀ => blockBatch (DL P E₀))) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost (driverLeaf (fun P E₀ => blockBatch (DL P E₀))) kn P E₀ : ℕ) : ℝ) ≤
        c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_badFor (fun P E₀ => blockBatch (DL P E₀)) hlost
    (fun P E₀ =>
      blockBatch_badFor (DL P E₀) (lt_of_lt_of_le (by norm_num) (htOf P E₀))
        (hw P E₀) (spk P E₀) (F₁ P E₀) (hret P E₀) (hsub P E₀) (S P E₀) (es P E₀)
        (hmsf P E₀) (hσS P E₀) (hlift P E₀) (hliftmem P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
