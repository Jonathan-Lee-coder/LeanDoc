import DLMST.S4LevelIndexed
import DLMST.DriverLiteDerived
import DLMST.OptCount

/-!
# 第四百九十八批：层级计数的推导——`herrU`／`hrounds` 不再作为前提

第四百九十七批给出按层索引的结构层（`StrategyL`／`subchainL`）。本批把两条层级计数**推出**
（层级索引的表述；第四百九十四批的平坦端点本身体不改写，见下文边界②）：它们现在从该层自己的 `t_d = 128(d+1)³` 上的论文 §3.5 证据
（`EvidenceOpt`，443 批的 `⊥` 忠实层）与 p. 24 输入数据（`KidBound`）得出，而不是被假定。

**为何用 `EvidenceOpt`（全称 `hne` 是空真的）**：本批初稿用的是 E 值辐条节的 `EvidenceOn`，
其 `[Nonempty E]` 实例与逐点选择非空前提 `hne` 恰是 §4.1 旧 `DriverSupply` 的内容——343 批已在
带叶子边的实例上机检其不可满足（`no_driverCall_Gtree2`），故「对所有 `EndsIn` 实例 `selAt` 非空」
对任何含边图都不可满足（取 `E₀ = {e}` 或星形子集，`F = E₀` 后端点无缝可采）。改用 `EvidenceOpt`
后表面里**没有** `hne`／`hadm`／`[Nonempty E]`：`historyOptOfTable_hFsp` 无条件成立，
`spokeOfOpt = none` 不是辐条，正是论文 `σ = ⊥` 的字面转写。

* `Td d = 128·(d+1)³`——第 `d` 层的轮数（`γ = 128` 的整数值）；
* `compatCallL`／`SLI`——局部族（只在 `EndsIn` 实例上有定义）叶化成按层索引的 `StrategyL`：
  `EndsIn` 实例用该层的 lite 调用（`roundData.toCall` 经 `Fin (t²·1)` 重编号），
  其余用空调用 `rejectCall`（与 490 批的 `compatCall` 同构）；
* `subchainL_endsIn`——**孩子留在 `EndsIn` 里**（论文 §3.4 的门户几何的显式输入
  `hendsPres`）：层级计数只在 `EndsIn` 实例上是论文的 §3.5 语句，故此输入不可省；
* `U_le_level`——逐实例 §3.5：`|U_a| ≤ 10 t_k²√(m_a n_a) + 4m_a/t_k`
  （`EvidenceOpt.card_U_le_number_bound`，余下输入只有采样一致 `hagree`）；
* `hrnd_level_of`——逐实例 §3.6 输入计数，经 `input_poly_of_nat` 化成 `A(k+1)²¹n_a`；
* `err_level`／`in_level` 的逐层聚合（`Level.errors_le_coef`／`Level.inputs_le_coef`）；
* `display_levelIndexed_root`——**根调用的 display 由计数推出**（`display_of_callout_poly_coef`，
  常数即 `displayC 128`）；
* `subchainL_edges_succ_zero`——`subchainL_edges_succ` 的 `d0 = 0` 变体（索引写 `k` 而非
  `0 + k`；`(SLI SL (0 + k) …)` 的展开在 `rw [Nat.zero_add]` 下代价爆炸，故在抽象 `SL` 上
  证一次、实例化廉价）；
* `subchainL_edges_step`——**层边总数的一步递推**（`hrounds` 的层级形状）：
  `m_{k+1} ≤ 10t_k²√(m_k n_k) + 4m_k/t_k + (2t_k² + t_k + 64t_k⁷)n_k`；
* `theorem_4_1_levelIndexed`——**线性收尾**：`∃ c', kn·Σ_d (n_d + m_d) ≤ c'·|E₀|`
  （`level_work_poly`，`c' = kn·(4/3)(3 + Rcon)`，`Rcon` 如上）。层级计数
  （494 表面的 `herrU`／`hrounds`）至此不再是前提。

**诚实边界**：①`hendsPres` 是新的输入（论文的门户几何：孩子的边两端仍在门户集里）——
它与 493 批未见证的 `hlift` 同类，本批不推导（499 批另做两侧判定）；②本批只做根的 display；
逐实例子树 display（`treeCost` 潜函数路线所需）在子树的局部层号与全局层号不一致处需要
「同一实例在更深的 `t` 上的计数」，那不是 §3.5 的结论，仍留在 494 批的表面上（501 批补任意层
的逐调用 display）；③`hEv`（`EvidenceOpt`）／`hagree`／`hKB` 是论文 §3.5／p. 24 的原始数据，
未被本批替换；④义务 4 不动。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 1. 层轮数与叶化的按层索引族 -/

/-- 第 `d` 层的轮数：论文 Theorem 4.1 的 `t_d = γ(d+1)³`，`γ = 128`。 -/
def Td (d : ℕ) : ℕ := 128 * (d + 1) ^ 3

theorem Td_cast (d : ℕ) : (Td d : ℝ) = 128 * ((d : ℝ) + 1) ^ 3 := by
  unfold Td
  push_cast
  ring

theorem Td_pos (d : ℕ) : (0 : ℝ) < (Td d : ℝ) := by
  rw [Td_cast]
  positivity

theorem Td_two_le (d : ℕ) : 2 ≤ Td d := by
  have h : 0 < (d + 1) ^ 3 := by positivity
  unfold Td
  omega

/-- 端点闭合的实例用该层的 lite 调用（`Fin (t_d²·1)` 重编号），否则用空调用。 -/
noncomputable def compatCallL
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (d : ℕ) (P : Finset V) (E₀ : Finset E) : CallOut G (Fin (Td d ^ 2 * 1)) :=
  if hE : EndsIn G P E₀ then
    ((SL d P E₀ hE).roundData).toCall.reindex finProdFinEquiv
  else DriverLite.LeafDriver.rejectCall (G := G) P E₀ (Fin (Td d ^ 2 * 1))

/-- **叶化的按层索引族**：总函数（`StrategyL` 没有 `EndsIn` 参数）。 -/
noncomputable def SLI
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d)) : StrategyL G :=
  fun d P E₀ => ⟨Td d ^ 2 * 1, compatCallL SL d P E₀⟩

theorem SLI_wf
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d)) : StrategyL.Wf (SLI SL) := by
  intro d P E₀
  show (compatCallL SL d P E₀).P = P ∧ (compatCallL SL d P E₀).E₀ = E₀
  unfold compatCallL
  by_cases hE : EndsIn G P E₀
  · rw [dite_eq_left hE]
    exact ⟨rfl, rfl⟩
  · rw [dite_eq_right hE]
    exact ⟨rfl, rfl⟩

/-- `EndsIn` 实例上的叶化调用就是重编号的 lite 调用。 -/
theorem SLI_eq_lite
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    {d : ℕ} {P : Finset V} {E₀ : Finset E} (hE : EndsIn G P E₀) :
    (SLI SL d P E₀).2 =
      ((SL d P E₀ hE).roundData).toCall.reindex finProdFinEquiv := by
  show compatCallL SL d P E₀ = _
  unfold compatCallL
  rw [dite_eq_left hE]

/-! ## 2. `EndsIn` 沿按层索引链的保持（输入 `hendsPres`） -/

/-- **孩子留在 `EndsIn` 里**（论文的门户几何输入）：`EndsIn` 实例的每个孩子的实例
`(kidV, kidE)` 仍端点闭合。 -/
theorem subchainL_endsIn
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (hendsPres : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀)
      (i : Fin ((Td d) ^ 2) × Fin 1),
        EndsIn G ((SL d P E₀ hE).roundData.toCall.kidV i)
          ((SL d P E₀ hE).roundData.toCall.kidE i))
    (P : Finset V) (E₀ : Finset E) (hE0 : EndsIn G P E₀) :
    ∀ (k : ℕ) (a : Inst V E),
      a ∈ (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).insts → EndsIn G a.1 a.2 := by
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
      exact hendsPres (0 + k) b.val.1 b.val.2 hEb (finProdFinEquiv.symm i)

/-! ## 3. 逐实例的 §3.5／§3.6 计数 -/

/-- 重编号不改变孩子边的总数。 -/
theorem sum_kidE_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (O : CallOut G ι) :
    (∑ i : ι', ((O.reindex e).kidE i).card) = ∑ i : ι, ((O.kidE i).card) := by
  show (∑ i : ι', (O.kidE (e.symm i)).card) = ∑ i : ι, ((O.kidE i).card)
  exact Equiv.sum_comp e.symm (fun i => ((O.kidE i).card))

/-- `EndsIn` 实例上叶化调用的孩子边总数就是 lite 调用的孩子边总数
（索引型也显式写成 `Fin (t_d²·1)`）。 -/
theorem compatCallL_kidE_sum
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    {d : ℕ} {P : Finset V} {E₀ : Finset E} (hE : EndsIn G P E₀) :
    (∑ i : Fin (Td d ^ 2 * 1), ((compatCallL SL d P E₀).kidE i).card) =
      ∑ i : (Fin (Td d ^ 2) × Fin 1), (((SL d P E₀ hE).roundData).toCall.kidE i).card := by
  unfold compatCallL
  rw [dite_eq_left hE]
  exact sum_kidE_reindex finProdFinEquiv _

/-- `EndsIn` 实例上叶化调用的 `U` 就是 lite 调用的 `U`。 -/
theorem compatCallL_U
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    {d : ℕ} {P : Finset V} {E₀ : Finset E} (hE : EndsIn G P E₀) :
    (compatCallL SL d P E₀).U = ((SL d P E₀ hE).roundData).toCall.U := by
  unfold compatCallL
  rw [dite_eq_left hE]
  rfl

/-- **逐实例 §3.5**：链上第 `k` 层的实例 `a`（`EndsIn` 由 `subchainL_endsIn` 给出）满足论文的
`|U| ≤ 10t_k²√(m n) + 4m/t_k`，`t_k = 128(k+1)³`。 -/
theorem U_le_level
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
    {P : Finset V} {E₀ : Finset E} (hE0 : EndsIn G P E₀)
    {k : ℕ} {a : Inst V E}
    (ha : a ∈ (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).insts) :
    (((SLI SL k a.1 a.2).2.U).card : ℝ) ≤
      10 * (Td k : ℝ) ^ 2 * Real.sqrt ((a.2.card : ℝ) * (a.1.card : ℝ)) +
        4 * (a.2.card : ℝ) / (Td k : ℝ) := by
  have hEa := subchainL_endsIn SL hendsPres P E₀ hE0 k a ha
  rw [SLI_eq_lite SL hEa]
  exact DriverLite.EvidenceOpt.card_U_le_number_bound
    (R := SL k a.1 a.2 hEa) (hEv k a.1 a.2 hEa) (Td_two_le k) (hagree k a.1 a.2 hEa)

/-- **逐实例 §3.6 输入计数**：`Σ|kidE| ≤ |U| + A(k+1)²¹n`，`A = 2·128² + 128 + 64·128⁷`。 -/
theorem kid_level_of
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (hKB : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀),
      DriverLite.KidBound (SL d P E₀ hE))
    (hendsPres : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀)
      (i : Fin ((Td d) ^ 2) × Fin 1),
        EndsIn G ((SL d P E₀ hE).roundData.toCall.kidV i)
          ((SL d P E₀ hE).roundData.toCall.kidE i))
    {P : Finset V} {E₀ : Finset E} (hE0 : EndsIn G P E₀)
    {k : ℕ} {a : Inst V E}
    (ha : a ∈ (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).insts) :
    ((∑ i, ((SLI SL k a.1 a.2).2.kidE i).card : ℕ) : ℝ) ≤
      (((SLI SL k a.1 a.2).2.U).card : ℝ) +
        (2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * ((k : ℝ) + 1) ^ 21 * (a.1.card : ℝ) := by
  have hEa := subchainL_endsIn SL hendsPres P E₀ hE0 k a ha
  have h1 := DriverLite.KidBound.hrnd_level (R := SL k a.1 a.2 hEa) (hKB k a.1 a.2 hEa)
    (γ := 128) (d := k) (Td_cast k)
  have h2 := input_poly_of_nat (γ := (128 : ℝ)) (B := (k : ℝ) + 1)
    (u := ((a.1.card - 1 : ℕ) : ℝ)) (n := (a.1.card : ℝ))
    (by norm_num) (by have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Nat.sub_le a.1.card 1))
  show ((∑ i : Fin (Td k ^ 2 * 1), ((compatCallL SL k a.1 a.2).kidE i).card : ℕ) : ℝ) ≤
    (((compatCallL SL k a.1 a.2).U).card : ℝ) +
      (2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * ((k : ℝ) + 1) ^ 21 * (a.1.card : ℝ)
  rw [compatCallL_kidE_sum SL hEa, compatCallL_U SL hEa]
  nlinarith [h1, h2]

/-! ## 4. 逐层聚合 -/

/-- 第 `k` 层的错误计数：各实例保留边数之和。 -/
noncomputable def errLevel
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (k : ℕ) (P : Finset V) (E₀ : Finset E) : ℕ :=
  ∑ a ∈ (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).insts,
    ((SLI SL k a.1 a.2).2.U).card

/-- 第 `k` 层的孩子输入计数。 -/
noncomputable def inLevel
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (k : ℕ) (P : Finset V) (E₀ : Finset E) : ℕ :=
  ∑ a ∈ (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).insts,
    ∑ i, ((SLI SL k a.1 a.2).2.kidE i).card

/-- 第 `k` 层的错误计数满足 `10t_k²√(m_k n_k) + 4m_k/t_k`（`Level.errors_le_coef`）。 -/
theorem err_level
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
    (P : Finset V) (E₀ : Finset E) (hE0 : EndsIn G P E₀) (k : ℕ) :
    (errLevel SL k P E₀ : ℝ) ≤
      10 * ((128 * ((k : ℝ) + 1) ^ 3) ^ 2 *
        Real.sqrt (((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).edges : ℝ) *
          ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).verts : ℝ))) +
        4 * ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).edges : ℝ) /
          (128 * ((k : ℝ) + 1) ^ 3) := by
  have h := Level.errors_le_coef (t := (Td k : ℝ)) (K := 10) (by norm_num) (Td_pos k)
    (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k)
    (fun a => ((SLI SL k a.1 a.2).2.U).card)
    (fun a ha => by
      have hU := U_le_level SL hEv hagree hendsPres hE0 ha
      nlinarith [hU])
  rw [Td_cast k] at h
  simpa only [errLevel, Nat.cast_sum] using h

/-- 第 `k` 层的孩子输入计数满足 `Σ|U| + A(k+1)²¹n_k`（`Level.inputs_le_coef`）。 -/
theorem in_level
    (SL : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ →
      DriverLite G P E₀ (Td d))
    (hKB : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀),
      DriverLite.KidBound (SL d P E₀ hE))
    (hendsPres : ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E) (hE : EndsIn G P E₀)
      (i : Fin ((Td d) ^ 2) × Fin 1),
        EndsIn G ((SL d P E₀ hE).roundData.toCall.kidV i)
          ((SL d P E₀ hE).roundData.toCall.kidE i))
    (P : Finset V) (E₀ : Finset E) (hE0 : EndsIn G P E₀) (k : ℕ) :
    (inLevel SL k P E₀ : ℝ) ≤
      (errLevel SL k P E₀ : ℝ) +
        ((2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * ((k : ℝ) + 1) ^ 21) *
          ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).verts : ℝ) := by
  have h := Level.inputs_le_coef (c := (2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * ((k : ℝ) + 1) ^ 21)
    (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k)
    (fun a => ((SLI SL k a.1 a.2).2.U).card)
    (fun a => ∑ i, ((SLI SL k a.1 a.2).2.kidE i).card)
    (fun a ha => kid_level_of SL hKB hendsPres hE0 ha)
  simpa only [inLevel, errLevel, Nat.cast_sum] using h

/-! ## 5. 根的 display 由计数推出 -/

/-- **根的 display（计数已推导）**：`display_of_callout_poly_coef`（`γ = 128`、`K = 10`、
`A = 2·128² + 128 + 64·128⁷`、`ε = 1/8` 把 `16m` 收进 `m/8`）给出

`Σ|kidE| ≤ |E₀|/8 + displayC 128 · √(|E₀||P|)`。 -/
theorem display_levelIndexed_root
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
    {P : Finset V} {E₀ : Finset E} (hE0 : EndsIn G P E₀) (hAdm : Adm G P E₀) :
    ((∑ i, (((SL 0 P E₀ hE0).roundData).toCall.kidE i).card : ℕ) : ℝ) ≤
      (1 / 8 : ℝ) * (E₀.card : ℝ) + displayC 128 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
  have hstep : ∀ d, Step (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ d)
      (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ (d + 1)) :=
    fun d => Step.subchainL_step (SLI SL) (SLI_wf SL) 0 P E₀ d
  have hU : (((SL 0 P E₀ hE0).roundData).toCall.U).card ≤
      ∑ d ∈ Finset.range (E₀.card + 1), errLevel SL d P E₀ := by
    have h0 : (((SL 0 P E₀ hE0).roundData).toCall.U).card = errLevel SL 0 P E₀ := by
      unfold errLevel
      rw [Level.subchainL_zero]
      rw [show (Level.root P E₀).insts = ({(P, E₀)} : Finset (Inst V E)) from rfl]
      rw [Finset.sum_singleton]
      show (((SL 0 P E₀ hE0).roundData).toCall.U).card = ((compatCallL SL 0 P E₀).U).card
      rw [compatCallL_U SL hE0]
    calc (((SL 0 P E₀ hE0).roundData).toCall.U).card = errLevel SL 0 P E₀ := h0
      _ ≤ ∑ d ∈ Finset.range (E₀.card + 1), errLevel SL d P E₀ :=
          Finset.single_le_sum (f := fun d => errLevel SL d P E₀)
            (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos E₀.card))
  have hSE : (∑ i, (((SL 0 P E₀ hE0).roundData).toCall.kidE i).card) ≤
      ∑ d ∈ Finset.range (E₀.card + 1), inLevel SL d P E₀ := by
    have h0 : (∑ i, (((SL 0 P E₀ hE0).roundData).toCall.kidE i).card) =
        inLevel SL 0 P E₀ := by
      unfold inLevel
      rw [Level.subchainL_zero]
      rw [show (Level.root P E₀).insts = ({(P, E₀)} : Finset (Inst V E)) from rfl]
      rw [Finset.sum_singleton]
      exact (compatCallL_kidE_sum SL hE0).symm
    calc (∑ i, (((SL 0 P E₀ hE0).roundData).toCall.kidE i).card) = inLevel SL 0 P E₀ := h0
      _ ≤ ∑ d ∈ Finset.range (E₀.card + 1), inLevel SL d P E₀ :=
          Finset.single_le_sum (f := fun d => inLevel SL d P E₀)
            (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos E₀.card))
  have hmain := display_of_callout_poly_coef ((SL 0 P E₀ hE0).roundData).toCall
    (γ := (128 : ℝ)) (ε := (1 / 8 : ℝ)) (A := 2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) (K := (10 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by norm_num)
    (by
      show (P.card : ℝ) ≤ 2 * (E₀.card : ℝ)
      exact adm_card_le_two_mul hAdm)
    (L := fun d => Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ d) hstep
    (LevelChain.subchainL_verts (SLI SL) (SLI_wf SL) 0 P E₀)
    (LevelChain.subchainL_edges (SLI SL) (SLI_wf SL) 0 P E₀)
    (errL := fun d => errLevel SL d P E₀) (inL := fun d => inLevel SL d P E₀)
    (fun d _ => err_level SL hEv hagree hendsPres P E₀ hE0 d)
    (fun d _ => in_level SL hKB hendsPres P E₀ hE0 d)
    hU hSE
  have hconst : Real.sqrt 2 + (128 : ℝ) ^ 2 * (80000 * 10) +
      Real.sqrt 2 * ((2 * 128 ^ 2 + 128 + 64 * 128 ^ 7) * ((202 : ℝ) ^ 21 * 2)) =
      displayC 128 := by
    unfold displayC
    norm_num
  rw [hconst] at hmain
  rw [show (SL 0 P E₀ hE0).roundData.toCall.P = P from rfl,
    show (SL 0 P E₀ hE0).roundData.toCall.E₀ = E₀ from rfl] at hmain
  have hF : (0 : ℝ) ≤ (((SL 0 P E₀ hE0).roundData).toCall.F.card : ℝ) := Nat.cast_nonneg _
  have hU' : (0 : ℝ) ≤ (((SL 0 P E₀ hE0).roundData).toCall.U).card := Nat.cast_nonneg _
  linarith [hmain, hF, hU']

/-! ## 6. 层和（`hrounds` 的推论）：一步递推与线性收尾 -/

/-- `subchainL_edges_succ` 的 `d0 = 0` 变体：索引写成 `k` 而非 `0 + k`
（后者会让 `(SLI SL (0 + k) …)` 的展开代价爆炸；在抽象 `SL` 上证明一次，实例化是廉价的）。 -/
theorem subchainL_edges_succ_zero (SL : StrategyL G) (hSL : StrategyL.Wf SL)
    (P : Finset V) (E₀ : Finset E) (k : ℕ) :
    (Level.subchainL SL hSL 0 P E₀ (k + 1)).edges =
      ∑ a ∈ (Level.subchainL SL hSL 0 P E₀ k).insts,
        ∑ i, ((SL k a.1 a.2).2.kidE i).card := by
  have h := LevelChain.subchainL_edges_succ SL hSL 0 P E₀ k
  rw [h]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Nat.zero_add]

/-- **层边总数的一步递推**：第 `k+1` 级的边总数不超过
`10t_k²√(m_k n_k) + 4m_k/t_k + (2t_k² + t_k + 64t_k⁷)·n_k`（`t_k = 128(k+1)³`）。
`subchainL_edges_succ` 拆成逐实例孩子边之和，逐实例用 `KidBound`（p. 24）把 `n_a − 1` 换成
`n_a`，逐层用 `err_level` 的 `Σ|U|` 与 `Level.verts` 的 `Σ n_a = n_k`。 -/
theorem subchainL_edges_step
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
    (P : Finset V) (E₀ : Finset E) (hE0 : EndsIn G P E₀) (k : ℕ) :
    ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ (k + 1)).edges : ℝ) ≤
      10 * ((128 * ((k : ℝ) + 1) ^ 3) ^ 2 * Real.sqrt
          (((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).edges : ℝ) *
            ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).verts : ℝ))) +
        4 * ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).edges : ℝ) /
          (128 * ((k : ℝ) + 1) ^ 3) +
          (2 * ((128 * ((k : ℝ) + 1) ^ 3) ^ 2) + (128 * ((k : ℝ) + 1) ^ 3) +
            64 * (128 * ((k : ℝ) + 1) ^ 3) ^ 7) *
            ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).verts : ℝ) := by
  have hsucc : ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ (k + 1)).edges : ℝ) =
      (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).insts.sum
        (fun (a : Inst V E) =>
          ∑ i, (((SLI SL k a.1 a.2).2.kidE i).card : ℝ)) := by
    have hN := subchainL_edges_succ_zero (SLI SL) (SLI_wf SL) P E₀ k
    rw [hN, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Nat.cast_sum]
  have hpt : ∀ a ∈ (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).insts,
      (∑ i, (((SLI SL k a.1 a.2).2.kidE i).card : ℝ)) ≤
        (((SLI SL k a.1 a.2).2.U).card : ℝ) +
          (2 * (128 * ((k : ℝ) + 1) ^ 3) ^ 2 + (128 * ((k : ℝ) + 1) ^ 3) +
            64 * (128 * ((k : ℝ) + 1) ^ 3) ^ 7) * (a.1.card : ℝ) := by
    intro a ha
    have hEa := subchainL_endsIn SL hendsPres P E₀ hE0 k a ha
    have h1 := DriverLite.KidBound.hrnd_cast (R := SL k a.1 a.2 hEa) (hKB k a.1 a.2 hEa)
    have hbridge : (∑ i, (((SLI SL k a.1 a.2).2.kidE i).card : ℝ)) =
        ((∑ i : (Fin (Td k ^ 2) × Fin 1),
          (((SL k a.1 a.2 hEa).roundData).toCall.kidE i).card : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      show ((∑ i : Fin (Td k ^ 2 * 1), ((compatCallL SL k a.1 a.2).kidE i).card : ℕ) : ℝ) = _
      rw [compatCallL_kidE_sum SL hEa]
    have hUeq : (((SLI SL k a.1 a.2).2.U).card : ℝ) =
        ((((SL k a.1 a.2 hEa).roundData).toCall.U).card : ℝ) := by
      show (((compatCallL SL k a.1 a.2).U).card : ℝ) = _
      rw [compatCallL_U SL hEa]
    rw [hbridge, hUeq, ← Td_cast k]
    have hu : ((a.1.card - 1 : ℕ) : ℝ) ≤ (a.1.card : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    have ht0 : (0 : ℝ) ≤ (Td k : ℝ) := le_of_lt (Td_pos k)
    nlinarith [h1, hu, ht0]
  have hsum := Finset.sum_le_sum hpt
  have hsplit : ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).insts.sum
        (fun (a : Inst V E) =>
          (((SLI SL k a.1 a.2).2.U).card : ℝ) +
          (2 * (128 * ((k : ℝ) + 1) ^ 3) ^ 2 + (128 * ((k : ℝ) + 1) ^ 3) +
            64 * (128 * ((k : ℝ) + 1) ^ 3) ^ 7) * (a.1.card : ℝ))) =
      (errLevel SL k P E₀ : ℝ) +
        (2 * (128 * ((k : ℝ) + 1) ^ 3) ^ 2 + (128 * ((k : ℝ) + 1) ^ 3) +
          64 * (128 * ((k : ℝ) + 1) ^ 3) ^ 7) *
          ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).verts : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hv : ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).verts : ℝ) =
        (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).insts.sum
          (fun (a : Inst V E) => (a.1.card : ℝ)) := by
      rw [Level.verts, Nat.cast_sum]
    rw [hv, errLevel, Nat.cast_sum]
  calc ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ (k + 1)).edges : ℝ)
      = (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).insts.sum
          (fun (a : Inst V E) =>
            ∑ i, (((SLI SL k a.1 a.2).2.kidE i).card : ℝ)) := hsucc
    _ ≤ (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).insts.sum
          (fun (a : Inst V E) =>
            (((SLI SL k a.1 a.2).2.U).card : ℝ) +
              (2 * (128 * ((k : ℝ) + 1) ^ 3) ^ 2 + (128 * ((k : ℝ) + 1) ^ 3) +
                64 * (128 * ((k : ℝ) + 1) ^ 3) ^ 7) * (a.1.card : ℝ)) := hsum
    _ = (errLevel SL k P E₀ : ℝ) +
          (2 * (128 * ((k : ℝ) + 1) ^ 3) ^ 2 + (128 * ((k : ℝ) + 1) ^ 3) +
            64 * (128 * ((k : ℝ) + 1) ^ 3) ^ 7) *
            ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).verts : ℝ) := hsplit
    _ ≤ 10 * ((128 * ((k : ℝ) + 1) ^ 3) ^ 2 * Real.sqrt
            (((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).edges : ℝ) *
              ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).verts : ℝ))) +
          4 * ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).edges : ℝ) /
            (128 * ((k : ℝ) + 1) ^ 3) +
            (2 * ((128 * ((k : ℝ) + 1) ^ 3) ^ 2) + (128 * ((k : ℝ) + 1) ^ 3) +
              64 * (128 * ((k : ℝ) + 1) ^ 3) ^ 7) *
              ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ k).verts : ℝ) := by
        have herr := err_level SL hEv hagree hendsPres P E₀ hE0 k
        linarith [herr]

/-- **Theorem 4.1 的层级收尾（计数已推导）**：对每个无孤立点、端点闭合的实例，
`Σ_{d < |E₀|+1} (n_d + m_d) ≤ c'·|E₀|`。两条层级计数（`herrU`／`hrounds`）不再出现在前提里：
它们由该层自己的 `EvidenceOpt`／`KidBound` 经 `err_level`／`in_level`／`subchainL_edges_step`
推出。`kn` 是每次边处理的价格（与 `treeCost` 的 `k` 同位）。 -/
theorem theorem_4_1_levelIndexed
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
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ → EndsIn G P E₀ →
      (kn : ℝ) * (∑ d ∈ Finset.range (E₀.card + 1),
        (((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ d).verts : ℝ) +
          ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ d).edges : ℝ))) ≤
        c' * (E₀.card : ℝ) := by
  let Rcon : ℝ := 10 * ((128 : ℝ) ^ 2 * 40000 * Real.sqrt 2) +
    2 * (64 * (128 : ℝ) ^ 7 * ((202 : ℝ) ^ 21 * 2) + 2 * (40000 * (128 : ℝ) ^ 2) +
      40000 * (128 : ℝ))
  refine ⟨(kn : ℝ) * (4 / 3 * (3 + Rcon)), ?_, ?_⟩
  · have hR : (0 : ℝ) ≤ Rcon := by
      have h1 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      positivity
    positivity
  · intro P E₀ hAdm hE0
    have hstep : ∀ d, Step (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ d)
        (Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ (d + 1)) :=
      fun d => Step.subchainL_step (SLI SL) (SLI_wf SL) 0 P E₀ d
    have hv4le : ∀ d, ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ d).verts : ℝ) *
        (4 : ℝ) ^ d ≤ (P.card : ℝ) := by
      intro d
      have h := LevelChain.verts hstep
        (LevelChain.subchainL_verts (SLI SL) (SLI_wf SL) 0 P E₀) d
      exact_mod_cast h
    have hmM : ∀ d, ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ d).edges : ℝ) ≤
        (E₀.card : ℝ) := by
      intro d
      have h := LevelChain.edges hstep
        (by
        have h := LevelChain.subchainL_edges (SLI SL) (SLI_wf SL) 0 P E₀
        exact_mod_cast h) d
      exact_mod_cast h
    have hw := level_work_poly
      (m := fun d => ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ d).edges : ℝ))
      (n := fun d => ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ d).verts : ℝ))
      (M := (E₀.card : ℝ)) (N := (P.card : ℝ)) (γ := 128)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num) hv4le hmM
      (by
        have h := LevelChain.subchainL_edges (SLI SL) (SLI_wf SL) 0 P E₀
        exact_mod_cast h)
      (fun d => Nat.cast_nonneg _) (fun d => Nat.cast_nonneg _)
      (fun d => subchainL_edges_step SL hEv hagree hKB hendsPres P E₀ hE0 d)
      (E₀.card + 1)
    have hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) := adm_card_le_two_mul hAdm
    have hM0 : (0 : ℝ) ≤ (E₀.card : ℝ) := Nat.cast_nonneg _
    have hsq : Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) ≤
        Real.sqrt 2 * (E₀.card : ℝ) := by
      have hx : (E₀.card : ℝ) * (P.card : ℝ) ≤ 2 * ((E₀.card : ℝ) ^ 2) := by nlinarith
      calc Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) ≤ Real.sqrt (2 * ((E₀.card : ℝ) ^ 2)) :=
            Real.sqrt_le_sqrt hx
        _ = Real.sqrt 2 * (E₀.card : ℝ) := by
            rw [show (2 : ℝ) * ((E₀.card : ℝ) ^ 2) = 2 * (E₀.card : ℝ) ^ 2 by ring,
              Real.sqrt_mul (by norm_num), Real.sqrt_sq hM0]
    have hC2 : (0 : ℝ) ≤ 64 * (128 : ℝ) ^ 7 * ((202 : ℝ) ^ 21 * 2) +
        2 * (40000 * (128 : ℝ) ^ 2) + 40000 * (128 : ℝ) := by positivity
    have hR : 10 * ((128 : ℝ) ^ 2 * 40000 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) +
        (64 * (128 : ℝ) ^ 7 * ((202 : ℝ) ^ 21 * 2) + 2 * (40000 * (128 : ℝ) ^ 2) +
          40000 * (128 : ℝ)) * (P.card : ℝ) ≤ Rcon * (E₀.card : ℝ) := by
      have hsq' : (128 : ℝ) ^ 2 * 40000 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) ≤
          (128 : ℝ) ^ 2 * 40000 * (Real.sqrt 2 * (E₀.card : ℝ)) := by
        have hc : (0 : ℝ) ≤ (128 : ℝ) ^ 2 * 40000 := by positivity
        exact mul_le_mul_of_nonneg_left hsq hc
      have hn2 : (64 * (128 : ℝ) ^ 7 * ((202 : ℝ) ^ 21 * 2) +
          2 * (40000 * (128 : ℝ) ^ 2) + 40000 * (128 : ℝ)) * (P.card : ℝ) ≤
          (64 * (128 : ℝ) ^ 7 * ((202 : ℝ) ^ 21 * 2) +
            2 * (40000 * (128 : ℝ) ^ 2) + 40000 * (128 : ℝ)) * (2 * (E₀.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hnm hC2
      have hRcon : Rcon = 10 * ((128 : ℝ) ^ 2 * 40000 * Real.sqrt 2) +
          (64 * (128 : ℝ) ^ 7 * ((202 : ℝ) ^ 21 * 2) + 2 * (40000 * (128 : ℝ) ^ 2) +
            40000 * (128 : ℝ)) * 2 := by
        unfold Rcon
        ring
      nlinarith [hsq', hn2, hRcon]
    have hbound : (∑ d ∈ Finset.range (E₀.card + 1),
        (((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ d).verts : ℝ) +
          ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ d).edges : ℝ))) ≤
        (4 / 3 : ℝ) * (3 + Rcon) * (E₀.card : ℝ) := by
      have h1 : (4 / 3 : ℝ) * (P.card : ℝ) + 4 / 3 * ((E₀.card : ℝ) +
          (10 * ((128 : ℝ) ^ 2 * 40000 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) +
            (64 * (128 : ℝ) ^ 7 * ((202 : ℝ) ^ 21 * 2) + 2 * (40000 * (128 : ℝ) ^ 2) +
              40000 * (128 : ℝ)) * (P.card : ℝ))) ≤
          (4 / 3 : ℝ) * (3 + Rcon) * (E₀.card : ℝ) := by
        nlinarith [hnm, hR, hM0]
      exact le_trans hw h1
    have hkn : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg _
    calc (kn : ℝ) * (∑ d ∈ Finset.range (E₀.card + 1),
          (((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ d).verts : ℝ) +
            ((Level.subchainL (SLI SL) (SLI_wf SL) 0 P E₀ d).edges : ℝ)))
        ≤ (kn : ℝ) * ((4 / 3 : ℝ) * (3 + Rcon) * (E₀.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hbound hkn
      _ = ((kn : ℝ) * (4 / 3 * (3 + Rcon))) * (E₀.card : ℝ) := by ring

end DLMST
