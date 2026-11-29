import DLMST.S4Hlost

/-!
# 第四百七十六批：常数的机检——`γ = 128`、`j = 226`

§4 的收尾定理以任意 `(γ, j)`（满足 `128 ≤ γ`、`displayC γ · 2 / 2^j ≤ 3/8`）为参数。本批把这对
常数**取定并机检**：

* `displayC_128_le` —— `displayC 128 ≤ 2^221`（`√2 ≤ 2`、`64·128⁷ = 2^48`、`202 < 2^8` 的粗估，
  `norm_num` 全部核对）；
* `displayC_128_hj` —— `displayC 128 * 2 / 2^226 ≤ 3/8`；
* `theorem_4_1_driver_ownP_sched_128` —— 475 的端到端定理在 `(γ, j) = (128, 226)` 处，常数条件
  不在表面；
* `theorem_4_1_driver_ownP_blockSplitCum_sched_128` —— 474 的 `_sched` 表面同样例化。

**边界（诚实）**：这只把**常数条件**变成定理；`hB`／`hsched`／`hbad`／`hmono`／子调用数据／
`KB`／`hnP`／`htd` 与义务 4 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- `√2 ≤ 2`。 -/
theorem sqrt2_le_two : Real.sqrt 2 ≤ 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- **`displayC 128 ≤ 2^221`**：`√2 ≤ 2`；`128²·800000 = 2^34·…`；`64·128⁷ = 2^48`；`202 < 2^8`
故 `(2γ² + γ + 64γ⁷)·(202²¹·2) < 2^49·2^169 = 2^218`… 逐项 `norm_num`。 -/
theorem displayC_128_le : displayC 128 ≤ (2 : ℝ) ^ 221 := by
  have h2 : Real.sqrt 2 ≤ 2 := sqrt2_le_two
  have hb : ((2 * (128 : ℝ) ^ 2 + 128 + 64 * (128 : ℝ) ^ 7) * ((202 : ℝ) ^ 21 * 2)) ≤
      (2 : ℝ) ^ 219 := by norm_num
  have hb0 : (0 : ℝ) ≤
      ((2 * (128 : ℝ) ^ 2 + 128 + 64 * (128 : ℝ) ^ 7) * ((202 : ℝ) ^ 21 * 2)) := by
    norm_num
  have ht : Real.sqrt 2 *
      ((2 * (128 : ℝ) ^ 2 + 128 + 64 * (128 : ℝ) ^ 7) * ((202 : ℝ) ^ 21 * 2)) ≤
      (2 : ℝ) ^ 220 := by
    have h := mul_le_mul h2 hb hb0 (by norm_num : (0 : ℝ) ≤ 2)
    calc Real.sqrt 2 *
        ((2 * (128 : ℝ) ^ 2 + 128 + 64 * (128 : ℝ) ^ 7) * ((202 : ℝ) ^ 21 * 2)) ≤
        2 * (2 : ℝ) ^ 219 := h
      _ = (2 : ℝ) ^ 220 := by norm_num
  have hA : Real.sqrt 2 + (128 : ℝ) ^ 2 * 800000 ≤ (2 : ℝ) ^ 35 := by
    have h0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hsum : (2 : ℝ) ^ 35 + (2 : ℝ) ^ 220 ≤ (2 : ℝ) ^ 221 := by norm_num
  have hd : displayC 128 = Real.sqrt 2 + (128 : ℝ) ^ 2 * 800000 +
      Real.sqrt 2 * ((2 * (128 : ℝ) ^ 2 + 128 + 64 * (128 : ℝ) ^ 7) * ((202 : ℝ) ^ 21 * 2)) := by
    rw [displayC]
  rw [hd]
  linarith [hA, ht, hsum]

/-- **常数条件在 `(γ, j) = (128, 226)` 处成立**：`displayC 128 · 2 / 2^226 ≤ 3/8`。 -/
theorem displayC_128_hj : displayC 128 * 2 / (2 : ℝ) ^ 226 ≤ 3 / 8 := by
  have h1 : displayC 128 * 2 ≤ (2 : ℝ) ^ 222 := by
    nlinarith [displayC_128_le]
  calc displayC 128 * 2 / (2 : ℝ) ^ 226 ≤ (2 : ℝ) ^ 222 / (2 : ℝ) ^ 226 :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ = 1 / 16 := by norm_num
    _ ≤ 3 / 8 := by norm_num

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（`hsched` 版，常数取定）**：`γ = 128`、`j = 226`，常数条件不在表面。 -/
theorem theorem_4_1_driver_ownP_sched_128
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hB : ∀ (P : Finset V) (E₀ : Finset E) (b i : Fin (tOf P E₀)), (DL P E₀).B b i ⊆ E₀)
    (hbad : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ¬ supported G (DL P E₀).roundData.F e →
      (DL P E₀).historyOpt.badFor e ((DL P E₀).schedOpt e))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (hsched : ∀ (P : Finset V) (E₀ : Finset E),
      (DL P E₀).schedOpt = goodSchedOf (DL P E₀) (htOf P E₀))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    (hnP : ∀ (P : Finset V) (E₀ : Finset E),
      (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * 226))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL DL) (driverStrategyL_wf_opt DL) d).insts,
      (tOf a.1 a.2 : ℝ) = 128 * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost (driverLeaf DL) kn P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_sched DL hB hbad htOf hsched KB
    (γ := 128) (by norm_num) (j := 226) displayC_128_hj hnP htd kn

/-- **Theorem 4.1 合流表面（`hsched` 版，常数取定）**：474 的 `_sched` 表面在 `(128, 226)` 处。 -/
theorem theorem_4_1_driver_ownP_blockSplitCum_sched_128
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
    (hnP : ∀ (P : Finset V) (E₀ : Finset E),
      (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * 226))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL (fun P E₀ => blockBatch (DL P E₀)))
      (driverStrategyL_wf_opt (fun P E₀ => blockBatch (DL P E₀))) d).insts,
      (tOf a.1 a.2 : ℝ) = 128 * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost (driverLeaf (fun P E₀ => blockBatch (DL P E₀))) kn P E₀ : ℕ) : ℝ) ≤
        c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_blockSplitCum_sched (G := G) DL hw hmono F₁ hnext S es hmsf hSB
    hlift hliftmem htOf hsched KB (γ := 128) (by norm_num) (j := 226) displayC_128_hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
