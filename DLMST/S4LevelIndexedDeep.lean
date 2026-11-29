import DLMST.S4LevelIndexedCounts
import DLMST.Section36

/-!
# 第五百零一批：任意深度子树的 display——`t_d = 128(d+1)³` 的深度依赖被显式化

第四百九十八批的 `display_levelIndexed_root` 只处理**根**（全局层 `d0 = 0`）。本批补上论文的
逐调用 display 在任意起点深度 `d0` 上的版本：

`Σ_i |kidE i| ≤ |E₀|/8 + displayCd d0 · √(|E₀||P|)`，

其中 `displayCd d0 = √2 + (Td d0)²·800000 + √2·(A·(d0+1)²¹·202²¹·2)`、`A = 2·128²+128+64·128⁷`。

**技术障碍与修法（双尺度）**：`display_of_callout_poly_coef` 要求逐层 `herr` 是**同一个** `γ` 的
`K·(γ(d+1)³)²√(m_d n_d) + 4m_d/(γ(d+1)³)`。起点深度 `d0` 的子树在第 `k` 局部层的轮数是
`t_k = Td(d0+k) = 128(d0+k+1)³`：

* `√` 项：`t_k ≤ Td d0 · (k+1)³`（`Td_shift_le`），故 `K·t_k²√ ≤ K·(γ_d0(k+1)³)²√`——用 `γ = Td d0`；
* `4m/t` 项：`t_k ≥ Td k = 128(k+1)³`（`Td_le_shift`），故 `4m_k/t_k ≤ 4m_k/(128(k+1)³)`
  ——**分母仍是 `γ_m = 128` 的 `(k+1)³`**。

既然两个尺度的分母**不同**，单一 `γ` 的 `herr` 形状不可用（`148 批方案里的猜想「用 `4m/γ` 打底」
被下面的数论否掉：`16m/Td d0 < m/16` 在 `d0 ≥ 1` 时已不成立）。本批先把 §3.6 的层和链改成**双参数**
版本（`errors_levels_poly_coef_two`／`hrest_of_levels_poly_coef_two`／`display_of_callout_poly_coef_two`），
其结论的 `16m/γm` 项保留 `γm = 128`；再由 `lemma12_bound_extra` 以 `γ := 128`、`K' := (Td d0/128)²·K`
收束——因为 `128²·K' = (Td d0)²·K`，最终常数里 `√` 项的系数仍是 `(Td d0)²·80000·10`。

**诚实发现（深度依赖不可消）**：`displayCd` 关于 `d0` **严格增长**（`Td d0` 与 `(d0+1)²¹` 都增），
所以「每个子树同一个常数 `C`」在按层索引的计划下**不成立**；能成立的是：子树深度 `d0 ≤ |V|`
（顶点每层四分之一衰减，链上非空实例满足 `4^{d0} ≤ |V|`），故 `displayCd (card V)` 是**整张图**
的统一常数（`display_level_uniform`）。这正是 487 批「全局 `htd` 不可满足」的另一面：平坦
（深度无关常数）路线的常数在模型里不存在，按层索引路线的常数随深度增长、但被图规模封顶。

**边界（与 487/488 一致）**：`DriverLite` 的 `tOf` 是**按实例**索引而非**按调用位**索引；本批的
display 是**按调用位**（`d0` + 实例）的，故它给不出 490 批 `_disp` 端点的逐实例 `hdisp`——
剩下的正是 487/488 记录的「实例索引 vs 调用位索引」包装差，不是分析缺口。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 1. 双尺度层和：`√` 项用 `γ`，`4m/t` 项用 `γm` -/

/-- **§3.6 层和的双尺度版**：逐层 `errL d ≤ K(γ(d+1)³)²√(m_d n_d) + 4m_d/(γm(d+1)³)`，则
`Σ errL + Σ inL ≤ γ²·80000·K·√(mn) + 16m/γm + A·202²¹·2·n`。`errors_levels_poly_coef` 是
`γm = γ` 的特例。 -/
theorem errors_levels_poly_coef_two {n m : ℕ} {γ γm A K : ℝ} (hγ : 0 < γ) (hγm : 0 < γm)
    (hA : 0 ≤ A) (hK : 0 ≤ K) {D : ℕ} {nL mL errL inL : ℕ → ℕ}
    (hn : ∀ i ∈ Finset.range D, (nL i : ℝ) * 4 ^ i ≤ (n : ℝ))
    (hm : ∀ i ∈ Finset.range D, (mL i : ℝ) ≤ (m : ℝ))
    (herr : ∀ i ∈ Finset.range D, (errL i : ℝ) ≤
      K * ((γ * ((i : ℝ) + 1) ^ 3) ^ 2 * Real.sqrt ((mL i : ℝ) * (nL i : ℝ))) +
        4 * (mL i : ℝ) / (γm * ((i : ℝ) + 1) ^ 3))
    (hin : ∀ i ∈ Finset.range D, (inL i : ℝ) ≤ (errL i : ℝ) +
      A * ((i : ℝ) + 1) ^ 21 * (nL i : ℝ)) :
    ((∑ i ∈ Finset.range D, (errL i : ℝ)) + ∑ i ∈ Finset.range D, (inL i : ℝ))
      ≤ γ ^ 2 * 40000 * K * 2 * Real.sqrt ((m : ℝ) * (n : ℝ)) + 16 * (m : ℝ) / γm +
        A * ((202 : ℝ) ^ 21 * 2) * (n : ℝ) := by
  have hgeo := claim_3_13_coef (n := n) (m := m) (γ := γ) (K := K) hγ.le hK
    (D := D) (nL := nL) (mL := mL) hn hm
  have hcub := sum_cubic_le (γ := γm) hγm (D := D) (m := m) (mL := mL) hm
  have hpoly := sum_pow21_mul_le (A := A) hA (D := D) (nL := nL) (n := n) hn
  have hsum_err : (∑ i ∈ Finset.range D, (errL i : ℝ)) ≤
      (∑ i ∈ Finset.range D,
          K * ((γ * ((i : ℝ) + 1) ^ 3) ^ 2 * Real.sqrt ((mL i : ℝ) * (nL i : ℝ)))) +
        ∑ i ∈ Finset.range D, 4 * (mL i : ℝ) / (γm * ((i : ℝ) + 1) ^ 3) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum herr
  have hsum_in : (∑ i ∈ Finset.range D, (inL i : ℝ)) ≤
      (∑ i ∈ Finset.range D, (errL i : ℝ)) +
        ∑ i ∈ Finset.range D, A * ((i : ℝ) + 1) ^ 21 * (nL i : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hin
  have hsplit : γ ^ 2 * 40000 * K * 2 * Real.sqrt ((m : ℝ) * (n : ℝ)) + 16 * (m : ℝ) / γm +
        A * ((202 : ℝ) ^ 21 * 2) * (n : ℝ) =
      (K * (γ ^ 2 * 40000 * Real.sqrt ((m : ℝ) * (n : ℝ))) +
          K * (γ ^ 2 * 40000 * Real.sqrt ((m : ℝ) * (n : ℝ)))) +
        (8 * (m : ℝ) / γm + 8 * (m : ℝ) / γm) +
        A * ((202 : ℝ) ^ 21 * 2) * (n : ℝ) := by ring
  rw [hsplit]
  linarith [hgeo, hcub, hpoly, hsum_err, hsum_in]

/-- **双尺度 `hrest`**：`hrest_of_levels_poly_coef` 的双参数版，结论的 `16m` 项用 `γm`。 -/
theorem hrest_of_levels_poly_coef_two {n m : ℕ} {γ γm A K : ℝ} (hγ : 0 < γ) (hγm : 0 < γm)
    (hA : 0 ≤ A) (hK : 0 ≤ K) {D : ℕ} {L : ℕ → Level V E}
    (hstep : ∀ d, Step (L d) (L (d + 1))) (hn0 : (L 0).verts = n) (hm0 : (L 0).edges = m)
    {errL inL : ℕ → ℕ}
    (herr : ∀ d ∈ Finset.range D, (errL d : ℝ) ≤
      K * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 * Real.sqrt (((L d).edges : ℝ) * ((L d).verts : ℝ))) +
        4 * ((L d).edges : ℝ) / (γm * ((d : ℝ) + 1) ^ 3))
    (hin : ∀ d ∈ Finset.range D, (inL d : ℝ) ≤ (errL d : ℝ) +
      A * ((d : ℝ) + 1) ^ 21 * ((L d).verts : ℝ))
    {U SE : ℕ} (hU : U ≤ ∑ d ∈ Finset.range D, errL d)
    (hSE : SE ≤ ∑ d ∈ Finset.range D, inL d) :
    (U : ℝ) + (SE : ℝ) ≤
      γ ^ 2 * (80000 * K) * Real.sqrt ((m : ℝ) * (n : ℝ)) + 16 * (m : ℝ) / γm +
        A * ((202 : ℝ) ^ 21 * 2) * (n : ℝ) := by
  have hbase := errors_levels_poly_coef_two (n := n) (m := m) (γ := γ) (γm := γm) (A := A) (K := K)
    hγ hγm hA hK
    (D := D) (nL := fun d => (L d).verts) (mL := fun d => (L d).edges) (errL := errL) (inL := inL)
    (fun d _ => by exact_mod_cast LevelChain.verts hstep hn0 d)
    (fun d _ => by exact_mod_cast LevelChain.edges hstep hm0 d) herr hin
  have hbase' : ((∑ d ∈ Finset.range D, (errL d : ℝ)) + ∑ d ∈ Finset.range D, (inL d : ℝ)) ≤
      γ ^ 2 * (80000 * K) * Real.sqrt ((m : ℝ) * (n : ℝ)) + 16 * (m : ℝ) / γm +
        A * ((202 : ℝ) ^ 21 * 2) * (n : ℝ) := by
    have h := hbase
    rw [show γ ^ 2 * 40000 * K * 2 * Real.sqrt ((m : ℝ) * (n : ℝ))
        = γ ^ 2 * (80000 * K) * Real.sqrt ((m : ℝ) * (n : ℝ)) by ring] at h
    exact h
  have h1 : (U : ℝ) ≤ (∑ d ∈ Finset.range D, (errL d : ℝ)) := by exact_mod_cast hU
  have h2 : (SE : ℝ) ≤ (∑ d ∈ Finset.range D, (inL d : ℝ)) := by exact_mod_cast hSE
  linarith

set_option maxHeartbeats 1000000 in
/-- **双尺度 display**：`hrest` 的 `16m` 项取 `γm`，但 `√(mn)` 的系数仍是 `γ²·80000·K`
（`γ` 与 `γm` 分离）。证明用 `lemma12_bound_extra` 于 `γ := γm`、`K' := (γ/γm)²·80000·K`：
`γm²·K' = γ²·80000·K`。 -/
theorem display_of_callout_poly_coef_two {ι : Type*} [Fintype ι] (O : CallOut G ι)
    {γ γm ε A K : ℝ}
    (hγ : 0 < γ) (hγm : 0 < γm) (hε : 0 < ε) (hγε : 16 ≤ ε * γm) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hnm : (O.P.card : ℝ) ≤ 2 * (O.E₀.card : ℝ))
    {D : ℕ} {L : ℕ → Level V E} (hstep : ∀ d, Step (L d) (L (d + 1)))
    (hn0 : (L 0).verts = O.P.card) (hm0 : (L 0).edges = O.E₀.card)
    {errL inL : ℕ → ℕ}
    (herr : ∀ d ∈ Finset.range D, (errL d : ℝ) ≤
      K * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 * Real.sqrt (((L d).edges : ℝ) * ((L d).verts : ℝ))) +
        4 * ((L d).edges : ℝ) / (γm * ((d : ℝ) + 1) ^ 3))
    (hin : ∀ d ∈ Finset.range D, (inL d : ℝ) ≤ (errL d : ℝ) +
      A * ((d : ℝ) + 1) ^ 21 * ((L d).verts : ℝ))
    (hU : (O.U).card ≤ ∑ d ∈ Finset.range D, errL d)
    (hSE : ∑ i, (O.kidE i).card ≤ ∑ d ∈ Finset.range D, inL d) :
    (O.F.card : ℝ) + ((O.U).card : ℝ) + ((∑ i, (O.kidE i).card : ℕ) : ℝ) ≤
      ε * (O.E₀.card : ℝ) +
        (Real.sqrt 2 + γ ^ 2 * (80000 * K) + Real.sqrt 2 * (A * ((202 : ℝ) ^ 21 * 2))) *
          Real.sqrt ((O.E₀.card : ℝ) * (O.P.card : ℝ)) := by
  have hrest := hrest_of_levels_poly_coef_two (n := O.P.card) (m := O.E₀.card)
    (γ := γ) (γm := γm) (A := A) (K := K) hγ hγm hA hK hstep hn0 hm0 herr hin hU hSE
  have hK12 : γm ^ 2 * (80000 * K * (γ ^ 2 / γm ^ 2)) = γ ^ 2 * (80000 * K) := by
    field_simp
  have hrest' : ((O.U).card : ℝ) + ((∑ i, (O.kidE i).card : ℕ) : ℝ) ≤
      γm ^ 2 * (80000 * K * (γ ^ 2 / γm ^ 2)) * Real.sqrt ((O.E₀.card : ℝ) * (O.P.card : ℝ)) +
        16 * (O.E₀.card : ℝ) / γm + (A * ((202 : ℝ) ^ 21 * 2)) * (O.P.card : ℝ) := by
    rw [hK12]
    exact hrest
  have hmain := lemma12_bound_extra (n := O.P.card) (m := O.E₀.card) (Fc := O.F.card)
    (U := (O.U).card) (SE := ∑ i, (O.kidE i).card) (K := 80000 * K * (γ ^ 2 / γm ^ 2))
    (E := A * ((202 : ℝ) ^ 21 * 2)) hγm hε hγε (by positivity) (by positivity) hnm
    (by exact_mod_cast O.hFcard) hrest'
  have hconst : Real.sqrt 2 + γm ^ 2 * (80000 * K * (γ ^ 2 / γm ^ 2)) +
      Real.sqrt 2 * (A * ((202 : ℝ) ^ 21 * 2)) =
      Real.sqrt 2 + γ ^ 2 * (80000 * K) + Real.sqrt 2 * (A * ((202 : ℝ) ^ 21 * 2)) := by
    rw [hK12]
  rw [hconst] at hmain
  exact hmain

/-! ## 2. 深度平移的数论：`Td (d0+k) ≤ Td d0·(k+1)³` 与 `Td k ≤ Td (d0+k)` -/

theorem Td_mono {d d' : ℕ} (h : d ≤ d') : (Td d : ℝ) ≤ (Td d') := by
  rw [Td_cast, Td_cast]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 128)
  apply pow_le_pow_left₀ (by positivity)
  have hle : (d : ℝ) ≤ (d' : ℝ) := Nat.cast_le.mpr h
  linarith

/-- **`t_k = Td(d0+k)` 的上界**：`Td(d0+k) ≤ Td d0 · (k+1)³`（`d0+k+1 ≤ (d0+1)(k+1)`）。 -/
theorem Td_shift_le (d0 k : ℕ) :
    (Td (d0 + k) : ℝ) ≤ (Td d0 : ℝ) * ((k : ℝ) + 1) ^ 3 := by
  rw [Td_cast, Td_cast]
  have hle : ((d0 + k : ℕ) : ℝ) + 1 ≤ ((d0 : ℝ) + 1) * ((k : ℝ) + 1) := by
    push_cast
    nlinarith [(Nat.cast_nonneg d0 : (0:ℝ) ≤ (d0:ℝ)), (Nat.cast_nonneg k : (0:ℝ) ≤ (k:ℝ))]
  have hpos : (0 : ℝ) ≤ ((d0 + k : ℕ) : ℝ) + 1 := by positivity
  have hcube := pow_le_pow_left₀ hpos hle 3
  calc 128 * (((d0 + k : ℕ) : ℝ) + 1) ^ 3
      ≤ 128 * ((((d0 : ℝ) + 1) * ((k : ℝ) + 1)) ^ 3) :=
        mul_le_mul_of_nonneg_left hcube (by norm_num)
    _ = (128 * ((d0 : ℝ) + 1) ^ 3) * ((k : ℝ) + 1) ^ 3 := by ring

/-- **`t_k = Td(d0+k)` 的下界**：`Td k ≤ Td(d0+k)`（`k+1 ≤ d0+k+1`）。 -/
theorem Td_le_shift (d0 k : ℕ) : (Td k : ℝ) ≤ (Td (d0 + k) : ℝ) := by
  rw [Td_cast, Td_cast]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 128)
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  nlinarith [(Nat.cast_nonneg d0 : (0:ℝ) ≤ (d0:ℝ))]

/-! ## 3. 任意起点深度的逐实例计数（498 批 `d0 = 0` 版的平移） -/

/-- **孩子留在 `EndsIn` 里（任意起点深度）**：`subchainL_endsIn` 的 `d0` 平移版。 -/
theorem subchainL_endsIn_shift
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (hendsPres : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀)
      (i : Fin ((Td d) ^ 2) × Fin 1),
        EndsIn G ((SL d P E₀ hE).roundData.toCall.kidV i)
          ((SL d P E₀ hE).roundData.toCall.kidE i))
    (d0 : ℕ) (P : Finset V) (E₀ : Finset E) (hE0 : EndsIn G P E₀) :
    ∀ (k : ℕ) (a : Inst V E),
      a ∈ (Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).insts → EndsIn G a.1 a.2 := by
  intro k
  induction k with
  | zero =>
      intro a ha
      simp only [Level.subchainL, Level.root, Finset.mem_singleton] at ha
      rw [ha]
      exact hE0
  | succ k ih =>
      intro a ha
      simp only [Level.subchainL, Level.nextL, Level.allChildren] at ha
      obtain ⟨b, _, ha'⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha'
      have hEb := ih b.val b.property
      rw [SLI_eq_lite SL hEb]
      exact hendsPres (d0 + k) b.val.1 b.val.2 hEb (finProdFinEquiv.symm i)

/-- **逐实例 §3.5（任意深度）**：第 `k` 局部层（全局深度 `d0+k`）的 `|U| ≤ 10t²√(mn) + 4m/t`。 -/
theorem U_le_level_shift
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (hEv : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀),
      DriverLite.EvidenceOpt (SL d P E₀ hE))
    (hagree : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀)
      (r : Fin (Td d) × Fin (Td d))
      (x : {e : E // e ∈ E₀ ∧ (SL d P E₀ hE).schedOpt e = r}),
      x ∈ sampleSetsOn E₀ (Td_two_le d) (SL d P E₀ hE).schedOpt
          (geomFamilyOnOpt (G := G) (SL d P E₀ hE).historyOpt (SL d P E₀ hE).schedOpt E₀
            (SL d P E₀ hE).eNOpt) r →
        (hEv d P E₀ hE).c ((SL d P E₀ hE).schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ =
          (SL d P E₀ hE).historyOpt.pref x.1 r.1 r.2)
    (hendsPres : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀)
      (i : Fin ((Td d) ^ 2) × Fin 1),
        EndsIn G ((SL d P E₀ hE).roundData.toCall.kidV i)
          ((SL d P E₀ hE).roundData.toCall.kidE i))
    (d0 : ℕ) {P : Finset V} {E₀ : Finset E} (hE0 : EndsIn G P E₀)
    {k : ℕ} {a : Inst V E}
    (ha : a ∈ (Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).insts) :
    (((SLI SL (d0 + k) a.1 a.2).2.U).card : ℝ) ≤
      10 * (Td (d0 + k) : ℝ) ^ 2 * Real.sqrt ((a.2.card : ℝ) * (a.1.card : ℝ)) +
        4 * (a.2.card : ℝ) / (Td (d0 + k) : ℝ) := by
  have hEa := subchainL_endsIn_shift SL hendsPres d0 P E₀ hE0 k a ha
  rw [SLI_eq_lite SL hEa]
  exact DriverLite.EvidenceOpt.card_U_le_number_bound
    (R := SL (d0 + k) a.1 a.2 hEa) (hEv (d0 + k) a.1 a.2 hEa) (Td_two_le (d0 + k))
    (hagree (d0 + k) a.1 a.2 hEa)

/-- **逐实例 §3.6 输入计数（任意深度）**：`Σ|kidE| ≤ |U| + A·(d0+k+1)²¹n`。 -/
theorem kid_level_of_shift
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (hKB : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀),
      DriverLite.KidBound (SL d P E₀ hE))
    (hendsPres : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀)
      (i : Fin ((Td d) ^ 2) × Fin 1),
        EndsIn G ((SL d P E₀ hE).roundData.toCall.kidV i)
          ((SL d P E₀ hE).roundData.toCall.kidE i))
    (d0 : ℕ) {P : Finset V} {E₀ : Finset E} (hE0 : EndsIn G P E₀)
    {k : ℕ} {a : Inst V E}
    (ha : a ∈ (Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).insts) :
    ((∑ i, ((SLI SL (d0 + k) a.1 a.2).2.kidE i).card : ℕ) : ℝ) ≤
      (((SLI SL (d0 + k) a.1 a.2).2.U).card : ℝ) +
        (2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * (((d0 + k : ℕ) : ℝ) + 1) ^ 21 *
          (a.1.card : ℝ) := by
  have hEa := subchainL_endsIn_shift SL hendsPres d0 P E₀ hE0 k a ha
  have h1 := DriverLite.KidBound.hrnd_level (R := SL (d0 + k) a.1 a.2 hEa)
    (hKB (d0 + k) a.1 a.2 hEa) (γ := 128) (d := d0 + k) (Td_cast (d0 + k))
  have h2 := input_poly_of_nat (γ := (128 : ℝ)) (B := ((d0 + k : ℕ) : ℝ) + 1)
    (u := ((a.1.card - 1 : ℕ) : ℝ)) (n := (a.1.card : ℝ))
    (by norm_num)
    (by have hk : (0 : ℝ) ≤ ((d0 + k : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Nat.sub_le a.1.card 1))
  show ((∑ i : Fin (Td (d0 + k) ^ 2 * 1), ((compatCallL SL (d0 + k) a.1 a.2).kidE i).card : ℕ) : ℝ) ≤
    (((compatCallL SL (d0 + k) a.1 a.2).U).card : ℝ) +
      (2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * (((d0 + k : ℕ) : ℝ) + 1) ^ 21 *
        (a.1.card : ℝ)
  rw [compatCallL_kidE_sum SL hEa, compatCallL_U SL hEa]
  nlinarith [h1, h2]

/-- 第 `k` 局部层的错误计数（起点深度 `d0`）。 -/
noncomputable def errLevelAt
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (d0 : ℕ) (k : ℕ) (P : Finset V) (E₀ : Finset E) : ℕ :=
  ∑ a ∈ (Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).insts,
    ((SLI SL (d0 + k) a.1 a.2).2.U).card

/-- 第 `k` 局部层的孩子输入计数（起点深度 `d0`）。 -/
noncomputable def inLevelAt
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (d0 : ℕ) (k : ℕ) (P : Finset V) (E₀ : Finset E) : ℕ :=
  ∑ a ∈ (Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).insts,
    ∑ i, ((SLI SL (d0 + k) a.1 a.2).2.kidE i).card

/-- **第 `k` 局部层的错误计数**（`err_level` 的 `d0` 平移版）。 -/
theorem err_level_shift
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (hEv : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀),
      DriverLite.EvidenceOpt (SL d P E₀ hE))
    (hagree : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀)
      (r : Fin (Td d) × Fin (Td d))
      (x : {e : E // e ∈ E₀ ∧ (SL d P E₀ hE).schedOpt e = r}),
      x ∈ sampleSetsOn E₀ (Td_two_le d) (SL d P E₀ hE).schedOpt
          (geomFamilyOnOpt (G := G) (SL d P E₀ hE).historyOpt (SL d P E₀ hE).schedOpt E₀
            (SL d P E₀ hE).eNOpt) r →
        (hEv d P E₀ hE).c ((SL d P E₀ hE).schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ =
          (SL d P E₀ hE).historyOpt.pref x.1 r.1 r.2)
    (hendsPres : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀)
      (i : Fin ((Td d) ^ 2) × Fin 1),
        EndsIn G ((SL d P E₀ hE).roundData.toCall.kidV i)
          ((SL d P E₀ hE).roundData.toCall.kidE i))
    (d0 : ℕ) (P : Finset V) (E₀ : Finset E) (hE0 : EndsIn G P E₀) (k : ℕ) :
    (errLevelAt SL d0 k P E₀ : ℝ) ≤
      10 * ((128 * (((d0 + k : ℕ) : ℝ) + 1) ^ 3) ^ 2 *
        Real.sqrt (((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).edges : ℝ) *
          ((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).verts : ℝ))) +
        4 * ((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).edges : ℝ) /
          (128 * (((d0 + k : ℕ) : ℝ) + 1) ^ 3) := by
  have h := Level.errors_le_coef (t := (Td (d0 + k) : ℝ)) (K := 10) (by norm_num)
    (Td_pos (d0 + k))
    (Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k)
    (fun a => ((SLI SL (d0 + k) a.1 a.2).2.U).card)
    (fun a ha => by
      have hU := U_le_level_shift SL hEv hagree hendsPres d0 hE0 ha
      nlinarith [hU])
  rw [Td_cast (d0 + k)] at h
  simpa only [errLevelAt, Nat.cast_sum] using h

/-- **第 `k` 局部层的孩子输入计数**（`in_level` 的 `d0` 平移版）。 -/
theorem in_level_shift
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (hKB : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀),
      DriverLite.KidBound (SL d P E₀ hE))
    (hendsPres : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀)
      (i : Fin ((Td d) ^ 2) × Fin 1),
        EndsIn G ((SL d P E₀ hE).roundData.toCall.kidV i)
          ((SL d P E₀ hE).roundData.toCall.kidE i))
    (d0 : ℕ) (P : Finset V) (E₀ : Finset E) (hE0 : EndsIn G P E₀) (k : ℕ) :
    (inLevelAt SL d0 k P E₀ : ℝ) ≤
      (errLevelAt SL d0 k P E₀ : ℝ) +
        ((2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * (((d0 + k : ℕ) : ℝ) + 1) ^ 21) *
          ((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).verts : ℝ) := by
  have h := Level.inputs_le_coef
    (c := (2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * (((d0 + k : ℕ) : ℝ) + 1) ^ 21)
    (Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k)
    (fun a => ((SLI SL (d0 + k) a.1 a.2).2.U).card)
    (fun a => ∑ i, ((SLI SL (d0 + k) a.1 a.2).2.kidE i).card)
    (fun a ha => kid_level_of_shift SL hKB hendsPres d0 hE0 ha)
  simpa only [inLevelAt, errLevelAt, Nat.cast_sum] using h

/-! ## 4. 深度 `d0` 的 display -/

/-- **深度 `d0` 的 display 常数**：`displayCd 0 = displayC 128`（见 `displayCd_zero`），
但随 `d0` 增长——`(d0+1)²¹` 是 p. 24 输入数据 `A·(d+1)²¹n` 在 `4^{-k}` 顶点收缩下的
不可避免的代价（`Td d0` 的平方同理）。 -/
noncomputable def displayCd (d0 : ℕ) : ℝ :=
  Real.sqrt 2 + (Td d0 : ℝ) ^ 2 * 800000 +
    Real.sqrt 2 * ((2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * (((d0 : ℝ) + 1) ^ 21) *
      ((202 : ℝ) ^ 21 * 2))

/-- **与 498 批根常数一致**：`displayCd 0 = displayC 128`。 -/
theorem displayCd_zero : displayCd 0 = displayC 128 := by
  unfold displayCd displayC
  norm_num [Td]

set_option maxHeartbeats 2000000 in
/-- **任意起点深度的逐子树 display**：对深度 `d0` 上的 `EndsIn`＋`Adm` 实例，
`Σ|kidE| ≤ |E₀|/8 + displayCd d0 · √(|E₀||P|)`。498 批 `display_levelIndexed_root` 是 `d0 = 0` 的特例。 -/
theorem display_level_d0
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (hEv : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀),
      DriverLite.EvidenceOpt (SL d P E₀ hE))
    (hagree : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀)
      (r : Fin (Td d) × Fin (Td d))
      (x : {e : E // e ∈ E₀ ∧ (SL d P E₀ hE).schedOpt e = r}),
      x ∈ sampleSetsOn E₀ (Td_two_le d) (SL d P E₀ hE).schedOpt
          (geomFamilyOnOpt (G := G) (SL d P E₀ hE).historyOpt (SL d P E₀ hE).schedOpt E₀
            (SL d P E₀ hE).eNOpt) r →
        (hEv d P E₀ hE).c ((SL d P E₀ hE).schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ =
          (SL d P E₀ hE).historyOpt.pref x.1 r.1 r.2)
    (hKB : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀),
      DriverLite.KidBound (SL d P E₀ hE))
    (hendsPres : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀)
      (i : Fin ((Td d) ^ 2) × Fin 1),
        EndsIn G ((SL d P E₀ hE).roundData.toCall.kidV i)
          ((SL d P E₀ hE).roundData.toCall.kidE i))
    (d0 : ℕ) {P : Finset V} {E₀ : Finset E} (hE0 : EndsIn G P E₀) (hAdm : Adm G P E₀) :
    ((∑ i, (((SL d0 P E₀ hE0).roundData).toCall.kidE i).card : ℕ) : ℝ) ≤
      (1 / 8 : ℝ) * (E₀.card : ℝ) + displayCd d0 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
  have hstep : ∀ k, Step (Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k)
      (Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ (k + 1)) :=
    fun k => Step.subchainL_step (SLI SL) (SLI_wf SL) d0 P E₀ k
  have hU : (((SL d0 P E₀ hE0).roundData).toCall.U).card ≤
      ∑ k ∈ Finset.range (E₀.card + 1), errLevelAt SL d0 k P E₀ := by
    have h0 : (((SL d0 P E₀ hE0).roundData).toCall.U).card = errLevelAt SL d0 0 P E₀ := by
      unfold errLevelAt
      rw [Level.subchainL_zero]
      rw [show (Level.root P E₀).insts = ({(P, E₀)} : Finset (Inst V E)) from rfl]
      rw [Finset.sum_singleton]
      show (((SL d0 P E₀ hE0).roundData).toCall.U).card =
        ((compatCallL SL (d0 + 0) P E₀).U).card
      rw [Nat.add_zero, compatCallL_U SL hE0]
    calc (((SL d0 P E₀ hE0).roundData).toCall.U).card = errLevelAt SL d0 0 P E₀ := h0
      _ ≤ ∑ k ∈ Finset.range (E₀.card + 1), errLevelAt SL d0 k P E₀ :=
          Finset.single_le_sum (f := fun k => errLevelAt SL d0 k P E₀)
            (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos E₀.card))
  have hSE : (∑ i, (((SL d0 P E₀ hE0).roundData).toCall.kidE i).card) ≤
      ∑ k ∈ Finset.range (E₀.card + 1), inLevelAt SL d0 k P E₀ := by
    have h0 : (∑ i, (((SL d0 P E₀ hE0).roundData).toCall.kidE i).card) =
        inLevelAt SL d0 0 P E₀ := by
      unfold inLevelAt
      rw [Level.subchainL_zero]
      rw [show (Level.root P E₀).insts = ({(P, E₀)} : Finset (Inst V E)) from rfl]
      rw [Finset.sum_singleton]
      show (∑ i, (((SL d0 P E₀ hE0).roundData).toCall.kidE i).card) =
        (∑ i : Fin (Td (d0 + 0) ^ 2 * 1), ((compatCallL SL (d0 + 0) P E₀).kidE i).card)
      rw [Nat.add_zero]
      exact (compatCallL_kidE_sum SL hE0).symm
    calc (∑ i, (((SL d0 P E₀ hE0).roundData).toCall.kidE i).card) = inLevelAt SL d0 0 P E₀ := h0
      _ ≤ ∑ k ∈ Finset.range (E₀.card + 1), inLevelAt SL d0 k P E₀ :=
          Finset.single_le_sum (f := fun k => inLevelAt SL d0 k P E₀)
            (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos E₀.card))
  have hmain := display_of_callout_poly_coef_two ((SL d0 P E₀ hE0).roundData).toCall
    (γ := (Td d0 : ℝ)) (γm := (128 : ℝ)) (ε := (1 / 8 : ℝ))
    (A := (2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * ((d0 : ℝ) + 1) ^ 21) (K := (10 : ℝ))
    (Td_pos d0) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by norm_num)
    (by
      show (P.card : ℝ) ≤ 2 * (E₀.card : ℝ)
      exact adm_card_le_two_mul hAdm)
    (L := fun k => Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k) hstep
    (LevelChain.subchainL_verts (SLI SL) (SLI_wf SL) d0 P E₀)
    (LevelChain.subchainL_edges (SLI SL) (SLI_wf SL) d0 P E₀)
    (errL := fun k => errLevelAt SL d0 k P E₀) (inL := fun k => inLevelAt SL d0 k P E₀)
    (fun k _ => by
      have herr := err_level_shift SL hEv hagree hendsPres d0 P E₀ hE0 k
      have ht : (128 * (((d0 + k : ℕ) : ℝ) + 1) ^ 3) = (Td (d0 + k) : ℝ) :=
        (Td_cast (d0 + k)).symm
      rw [ht] at herr
      have hedges : (0 : ℝ) ≤
          ((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).edges : ℝ) := Nat.cast_nonneg _
      have hverts : (0 : ℝ) ≤
          ((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).verts : ℝ) := Nat.cast_nonneg _
      have huniv : (0 : ℝ) ≤ Real.sqrt
          (((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).edges : ℝ) *
            ((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).verts : ℝ)) :=
        Real.sqrt_nonneg _
      have hsq : ((Td (d0 + k) : ℝ)) ^ 2 ≤
          ((Td d0 : ℝ) * ((k : ℝ) + 1) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt (Td_pos (d0 + k))) (Td_shift_le d0 k) 2
      have hsqrt : ((Td (d0 + k) : ℝ)) ^ 2 * Real.sqrt
            (((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).edges : ℝ) *
              ((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).verts : ℝ)) ≤
          ((Td d0 : ℝ) * ((k : ℝ) + 1) ^ 3) ^ 2 * Real.sqrt
            (((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).edges : ℝ) *
              ((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).verts : ℝ)) :=
        mul_le_mul_of_nonneg_right hsq huniv
      have hmterm : 4 * ((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).edges : ℝ) /
            (Td (d0 + k) : ℝ) ≤
          4 * ((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).edges : ℝ) /
            (128 * ((k : ℝ) + 1) ^ 3) := by
        have hge : (128 * ((k : ℝ) + 1) ^ 3) ≤ (Td (d0 + k) : ℝ) := by
          have h := Td_le_shift d0 k
          rw [Td_cast k] at h
          exact h
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hge
      nlinarith [herr, mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 10),
        hmterm])
    (fun k _ => by
      have hin := in_level_shift SL hKB hendsPres d0 P E₀ hE0 k
      have hB : ((d0 + k : ℕ) : ℝ) + 1 ≤ ((d0 : ℝ) + 1) * ((k : ℝ) + 1) := by
        push_cast
        nlinarith [(Nat.cast_nonneg d0 : (0:ℝ) ≤ (d0:ℝ)), (Nat.cast_nonneg k : (0:ℝ) ≤ (k:ℝ))]
      have hpow : (((d0 + k : ℕ) : ℝ) + 1) ^ 21 ≤ (((d0 : ℝ) + 1) * ((k : ℝ) + 1)) ^ 21 :=
        pow_le_pow_left₀ (by positivity) hB 21
      have hverts : (0 : ℝ) ≤
          ((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).verts : ℝ) := Nat.cast_nonneg _
      have hquad : ((((d0 + k : ℕ) : ℝ) + 1) ^ 21) *
            ((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).verts : ℝ) ≤
          ((((d0 : ℝ) + 1) * ((k : ℝ) + 1)) ^ 21) *
            ((Level.subchainL (SLI SL) (SLI_wf SL) d0 P E₀ k).verts : ℝ) :=
        mul_le_mul_of_nonneg_right hpow hverts
      nlinarith [hin, mul_le_mul_of_nonneg_left hquad (by positivity :
        (0 : ℝ) ≤ 2 * 128 ^ 2 + 128 + 64 * 128 ^ 7)])
    hU hSE
  have hconst : Real.sqrt 2 + (Td d0 : ℝ) ^ 2 * (80000 * 10) +
      Real.sqrt 2 * (((2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * ((d0 : ℝ) + 1) ^ 21) *
        ((202 : ℝ) ^ 21 * 2)) = displayCd d0 := by
    unfold displayCd
    ring
  rw [hconst] at hmain
  rw [show (SL d0 P E₀ hE0).roundData.toCall.P = P from rfl,
    show (SL d0 P E₀ hE0).roundData.toCall.E₀ = E₀ from rfl] at hmain
  have hF : (0 : ℝ) ≤ (((SL d0 P E₀ hE0).roundData).toCall.F.card : ℝ) := Nat.cast_nonneg _
  have hU' : (0 : ℝ) ≤ (((SL d0 P E₀ hE0).roundData).toCall.U).card := Nat.cast_nonneg _
  linarith [hmain, hF, hU']

/-! ## 5. 一致常数：`d0 ≤ |V|` 时 `displayCd (card V)` -/

/-- **`displayCd` 单调**：`d0` 越大常数越大（两处因子都增）。 -/
theorem displayCd_mono {d d' : ℕ} (h : d ≤ d') : displayCd d ≤ displayCd d' := by
  unfold displayCd
  have h1 : (Td d : ℝ) ^ 2 ≤ (Td d') ^ 2 :=
    pow_le_pow_left₀ (le_of_lt (Td_pos d)) (Td_mono h) 2
  have h2 : ((d : ℝ) + 1) ^ 21 ≤ ((d' : ℝ) + 1) ^ 21 := by
    apply pow_le_pow_left₀ (by positivity)
    have hle : (d : ℝ) ≤ (d' : ℝ) := Nat.cast_le.mpr h
    linarith
  have h3 : (Td d : ℝ) ^ 2 * 800000 ≤ (Td d') ^ 2 * 800000 :=
    mul_le_mul_of_nonneg_right h1 (by norm_num)
  have h4 : ((d : ℝ) + 1) ^ 21 * ((202 : ℝ) ^ 21 * 2) ≤
      ((d' : ℝ) + 1) ^ 21 * ((202 : ℝ) ^ 21 * 2) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have hA : (0 : ℝ) ≤ 2 * 128 ^ 2 + 128 + 64 * 128 ^ 7 := by positivity
  have h5 : (2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * (((d : ℝ) + 1) ^ 21) *
        ((202 : ℝ) ^ 21 * 2) ≤
      (2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * (((d' : ℝ) + 1) ^ 21) *
        ((202 : ℝ) ^ 21 * 2) := by
    calc (2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * (((d : ℝ) + 1) ^ 21) *
          ((202 : ℝ) ^ 21 * 2)
        = (2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) *
            ((((d : ℝ) + 1) ^ 21) * ((202 : ℝ) ^ 21 * 2)) := by ring
      _ ≤ (2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) *
            ((((d' : ℝ) + 1) ^ 21) * ((202 : ℝ) ^ 21 * 2)) :=
          mul_le_mul_of_nonneg_left h4 hA
      _ = (2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * (((d' : ℝ) + 1) ^ 21) *
            ((202 : ℝ) ^ 21 * 2) := by ring
  have h6 : Real.sqrt 2 *
        ((2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * (((d : ℝ) + 1) ^ 21) * ((202 : ℝ) ^ 21 * 2)) ≤
      Real.sqrt 2 *
        ((2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * (((d' : ℝ) + 1) ^ 21) * ((202 : ℝ) ^ 21 * 2)) :=
    mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg 2)
  linarith [h3, h6]

/-- `d ≤ 4^d`（`d ≤ 4^d` 由 `4^{d+1} = 4·4^d ≥ 2·4^d ≥ d+1`）。 -/
theorem self_le_four_pow (d : ℕ) : d ≤ 4 ^ d := by
  induction d with
  | zero => omega
  | succ n ih =>
      have h4n : 0 < 4 ^ n := by positivity
      have hs : 4 ^ (n + 1) = 4 ^ n * 4 := pow_succ 4 n
      omega

/-- **深度封顶**：链上**非空**实例的深度 `d0 ≤ |V|`（`4^{d0} ≤ n₀ ≤ |V|` 且 `d0 ≤ 4^{d0}`）。 -/
theorem depth_le_card
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    {P₀ : Finset V} {E₀₀ : Finset E} (d0 : ℕ) {a : Inst V E}
    (ha : a ∈ (Level.subchainL (SLI SL) (SLI_wf SL) 0 P₀ E₀₀ d0).insts)
    (hP : a.1.Nonempty) :
    d0 ≤ Fintype.card V := by
  have hstep : ∀ d, Step (Level.subchainL (SLI SL) (SLI_wf SL) 0 P₀ E₀₀ d)
      (Level.subchainL (SLI SL) (SLI_wf SL) 0 P₀ E₀₀ (d + 1)) :=
    fun d => Step.subchainL_step (SLI SL) (SLI_wf SL) 0 P₀ E₀₀ d
  have hv := LevelChain.verts hstep (LevelChain.subchainL_verts (SLI SL) (SLI_wf SL) 0 P₀ E₀₀) d0
  have hv' : (Level.subchainL (SLI SL) (SLI_wf SL) 0 P₀ E₀₀ d0).verts * 4 ^ d0 ≤
      Fintype.card V := by
    have hcard : P₀.card ≤ Fintype.card V := Finset.card_le_univ P₀
    omega
  have hpos : 0 < (Level.subchainL (SLI SL) (SLI_wf SL) 0 P₀ E₀₀ d0).verts := by
    rw [Level.verts]
    exact lt_of_lt_of_le (Finset.card_pos.mpr hP)
      (Finset.single_le_sum (f := fun b : Inst V E => b.1.card) (fun b _ => Nat.zero_le _) ha)
  have h4 : 4 ^ d0 ≤ Fintype.card V := by
    calc 4 ^ d0 = 1 * 4 ^ d0 := (one_mul _).symm
      _ ≤ (Level.subchainL (SLI SL) (SLI_wf SL) 0 P₀ E₀₀ d0).verts * 4 ^ d0 :=
          Nat.mul_le_mul_right _ hpos
      _ ≤ Fintype.card V := hv'
  have hd4 : d0 ≤ 4 ^ d0 := self_le_four_pow d0
  omega

/-- **一致常数（非空实例）**：对根链 `(P₀,E₀₀)` 上任意深度 `d0` 的逐实例调用（`EndsIn`＋`Adm`，
`P` 非空），`Σ|kidE| ≤ |E₀|/8 + displayCd (card V)·√(|E₀||P|)`——整张图一个常数。 -/
theorem display_level_uniform
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (hEv : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀),
      DriverLite.EvidenceOpt (SL d P E₀ hE))
    (hagree : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀)
      (r : Fin (Td d) × Fin (Td d))
      (x : {e : E // e ∈ E₀ ∧ (SL d P E₀ hE).schedOpt e = r}),
      x ∈ sampleSetsOn E₀ (Td_two_le d) (SL d P E₀ hE).schedOpt
          (geomFamilyOnOpt (G := G) (SL d P E₀ hE).historyOpt (SL d P E₀ hE).schedOpt E₀
            (SL d P E₀ hE).eNOpt) r →
        (hEv d P E₀ hE).c ((SL d P E₀ hE).schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ =
          (SL d P E₀ hE).historyOpt.pref x.1 r.1 r.2)
    (hKB : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀),
      DriverLite.KidBound (SL d P E₀ hE))
    (hendsPres : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀)
      (i : Fin ((Td d) ^ 2) × Fin 1),
        EndsIn G ((SL d P E₀ hE).roundData.toCall.kidV i)
          ((SL d P E₀ hE).roundData.toCall.kidE i))
    {P₀ : Finset V} {E₀₀ : Finset E} (d0 : ℕ) {a : Inst V E}
    (ha : a ∈ (Level.subchainL (SLI SL) (SLI_wf SL) 0 P₀ E₀₀ d0).insts)
    (hP : a.1.Nonempty) (hEa : EndsIn G a.1 a.2) (hAdm : Adm G a.1 a.2) :
    ((∑ i, (((SL d0 a.1 a.2 hEa).roundData).toCall.kidE i).card : ℕ) : ℝ) ≤
      (1 / 8 : ℝ) * (a.2.card : ℝ) +
        displayCd (Fintype.card V) * Real.sqrt ((a.2.card : ℝ) * (a.1.card : ℝ)) := by
  have hd := depth_le_card SL d0 ha hP
  have h0 := display_level_d0 SL hEv hagree hKB hendsPres d0 hEa hAdm
  have hmono := mul_le_mul_of_nonneg_right (displayCd_mono hd)
    (Real.sqrt_nonneg ((a.2.card : ℝ) * (a.1.card : ℝ)))
  linarith [h0, hmono]

end DLMST
