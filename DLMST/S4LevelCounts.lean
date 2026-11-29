import DLMST.S4DriverFix
import DLMST.Theorem41

/-!
# 第四百九十四批：`hdisp`／`htd` 收尾——层级计数推出逐实例 display，收尾面不再有 `tOf` 等式

第四百八十七批机检：全局无界 `htd`（`tOf a = γ(d+1)³` 沿每个根的链）不可满足。第四百八十八
／四百九十批把「全局 `tOf` 打包」换成；逐实例 `hdisp` 前提——但 `hdisp` 本身仍是输入。
本批把 `hdisp` 也**推出**：

* `hdisp_of_levelCounts`——`hdisp` 的逐实例推导：不再要求任何 `tOf` 等式，只要求论文 §3.5 的
  两条**层级计数**（在该层自己的 `t_d = γ(d+1)³` 上取值）：
  `|U_a| ≤ 10·t_d²√(m_a n_a) + 4m_a/t_d` 与 p. 24 的输入计数。结论是 `Adm ∧ EndsIn` 实例上的
  §3.6 显示 `Σ|kidE| ≤ (1/8)m + displayC γ·√(mn)`（`LevelWork.display_of_strategy_of_nat_counts`
  的常数，直接从 `Strategy` 层定理落到 `driverLeafCompat` 上，`F`／`U` 的非负性剥掉）。
* `theorem_4_1_driver_levelCounts`（一般族）与 `theorem_4_1_driver_blockSplitCum_levelCounts`
  （块批次合成）——收尾面**既无 `htd`、也无 `hdisp`**：`Adm` 实例的 `n ≤ 2m` 由 479 批的
  `adm_card_le_two_mul` 现推，display 由上面推出，只剩论文的两条层级计数＋
  `hAdmPres`／`kn`／局部族。
* `exDL_levelCounts`／`exDL_levelRounds`／`demo_levelCounts_gloop`——**可满足性见证**（非空真）：
  490 批的 `Gloop` 局部族 `exDL` 上，两条层级计数是定理（`Gloop` 的边全是自环，故
  `supported` 平凡成立、`unsupp = ∅`、`U = ∅`；根 `E₀ ⊆ {0}` 使 `d ≤ 1`，`d = 1` 的实例
  `P = ∅` 无孩子），端点在该族上字面实例化，结论落在 `Adm {0} {0}` 上。

**诚实边界**：①层级计数仍是**输入**（论文 §3.5 与 p. 24 每次调用的两条数值输出），但本批把它们
从「实例自己的 `tOf` 上的估计＋`htd` 换算」改为「该层自己的 `t_d` 上的数值」——后者可满足，
前者在 487 批被机检为不可满足；②`spk`（门户与子实例点集的关系）与 493 批的非退化子调用数据
仍未被本批触及：`driverLeafCompat` 的子实例点集是门户集 `Pp`，层级计数在「边端点在 `Pp` 之外」
的节点上仍是真实约束（`Gloop` 上因自环而无此问题）；③`MassInv` 不在本批：它是可选并查集层的
构造性质（`ScanUF.massInv_id` 起由 `initLSS` 直接给出，`MassInv_linkP` 等保持），论文主线
（§3.6／§4）的任何定理都不以它为前提；④义务 4 不动。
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

/-! ## 1. `hdisp` 从层级计数推出 -/

/-- **§3.6 显示从论文的两条层级计数推出**（无 `htd`、无 `tOf` 等式）。 对局部族 `DL`、`γ ≥ 128`，
若在 `Adm ∧ EndsIn` 根 `(P, E₀)` 的链上每个实例 `a`（`d ≤ |E₀|`）都满足：
`|U_a| ≤ 10t_d²√(m_a n_a) + 4m_a/t_d`，以及 p. 24 的输入计数（nat 减法，`t_d = γ(d+1)³`），
则该根的 §3.6 显示成立：`Σ|kidE| ≤ (1/8)|E₀| + displayC γ·√(|E₀||P|)`。
第 487 批的判决表明「`t_d` 处的计数」不能换成「实例自身 `tOf` 处的估计＋`htd` 等式」——
后者不可满足。 -/
theorem hdisp_of_levelCounts
    (DL : ∀ (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ → DriverLite G P E₀ (tOf P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ)
    (herrU : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ → EndsIn G P E₀ →
      ∀ d, d ≤ E₀.card →
        ∀ a ∈ (Level.chain P E₀ (driverLeafCompat DL) (driverLeafCompat_wf DL) d).insts,
          (((driverLeafCompat DL a.1 a.2).2.U).card : ℝ) ≤
            10 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 *
                Real.sqrt ((a.2.card : ℝ) * (a.1.card : ℝ))) +
              4 * (a.2.card : ℝ) / (γ * ((d : ℝ) + 1) ^ 3))
    (hrounds : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ → EndsIn G P E₀ →
      ∀ d, d ≤ E₀.card →
        ∀ a ∈ (Level.chain P E₀ (driverLeafCompat DL) (driverLeafCompat_wf DL) d).insts,
          ((∑ i, ((driverLeafCompat DL a.1 a.2).2.kidE i).card : ℕ) : ℝ) ≤
            (((driverLeafCompat DL a.1 a.2).2.U).card : ℝ) +
              2 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 * (((a.1.card - 1 : ℕ) : ℝ))) +
                (γ * ((d : ℝ) + 1) ^ 3) *
                  ((((a.1.card - 1 : ℕ) : ℝ)) +
                    (8 * (γ * ((d : ℝ) + 1) ^ 3) ^ 3) ^ 2 * (a.1.card : ℝ))) :
    ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ → EndsIn G P E₀ →
      ((∑ i, ((driverLeafCompat DL P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + displayC γ * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
  intro P E₀ hAdm hE
  have hγ1 : (1 : ℝ) ≤ γ := by linarith
  have hε : (0 : ℝ) < 1 / 8 := by norm_num
  have hγε : 16 ≤ (1 / 8 : ℝ) * γ := by linarith
  have hS := driverLeafCompat_wf DL
  have hnm' : ((driverLeafCompat DL P E₀).2.P.card : ℝ) ≤
      2 * ((driverLeafCompat DL P E₀).2.E₀.card : ℝ) := by
    rw [(hS P E₀).1, (hS P E₀).2]
    exact adm_card_le_two_mul hAdm
  have key := display_of_strategy_of_nat_counts P E₀ (driverLeafCompat DL) hS
    hγ1 hε hγε hnm' (herrU P E₀ hAdm hE) (hrounds P E₀ hAdm hE)
  have hF : (0 : ℝ) ≤ ((driverLeafCompat DL P E₀).2.F.card : ℝ) := Nat.cast_nonneg _
  have hU : (0 : ℝ) ≤ ((driverLeafCompat DL P E₀).2.U.card : ℝ) := Nat.cast_nonneg _
  rw [(hS P E₀).1, (hS P E₀).2] at key
  unfold displayC
  linarith

/-- **Theorem 4.1（收尾面，`hdisp`／`htd` 均已消除）**：局部族 `DL` 只在端点闭合的实例上有定义；
论文两条层级别计数（在该层自己的 `t_d` 上）＋孩子保留性 `hAdmPres`，给出
`∃ c' ≥ 0, ∀ Adm 实例, treeCost ≤ c'·|E₀|`。`Adm` 实例的 `n ≤ 2m` 在 `hdisp_of_levelCounts`
内部由 479 批的 `adm_card_le_two_mul` 现推，display 亦由层级计数推出。 -/
theorem theorem_4_1_driver_levelCounts
    (DL : ∀ (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ → DriverLite G P E₀ (tOf P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ)
    (herrU : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ → EndsIn G P E₀ →
      ∀ d, d ≤ E₀.card →
        ∀ a ∈ (Level.chain P E₀ (driverLeafCompat DL) (driverLeafCompat_wf DL) d).insts,
          (((driverLeafCompat DL a.1 a.2).2.U).card : ℝ) ≤
            10 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 *
                Real.sqrt ((a.2.card : ℝ) * (a.1.card : ℝ))) +
              4 * (a.2.card : ℝ) / (γ * ((d : ℝ) + 1) ^ 3))
    (hrounds : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ → EndsIn G P E₀ →
      ∀ d, d ≤ E₀.card →
        ∀ a ∈ (Level.chain P E₀ (driverLeafCompat DL) (driverLeafCompat_wf DL) d).insts,
          ((∑ i, ((driverLeafCompat DL a.1 a.2).2.kidE i).card : ℕ) : ℝ) ≤
            (((driverLeafCompat DL a.1 a.2).2.U).card : ℝ) +
              2 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 * (((a.1.card - 1 : ℕ) : ℝ))) +
                (γ * ((d : ℝ) + 1) ^ 3) *
                  ((((a.1.card - 1 : ℕ) : ℝ)) +
                    (8 * (γ * ((d : ℝ) + 1) ^ 3) ^ 3) ^ 2 * (a.1.card : ℝ)))
    (hAdmPres : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ → EndsIn G P E₀ →
      ∀ i : Fin ((driverLeafCompat DL P E₀).1),
        Adm G ((driverLeafCompat DL P E₀).2.kidV i) ((driverLeafCompat DL P E₀).2.kidE i))
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((treeCost (driverLeafCompat DL) kn P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_disp_compat DL (C := displayC γ) (displayC_nonneg (by linarith))
    (hdisp_of_levelCounts DL hγ128 herrU hrounds) hAdmPres kn

/-- **Theorem 4.1（合流面，`hdisp`／`htd` 均已消除）**：`DL` 取块批次合成
（`fun P E₀ hE => blockBatch (DL P E₀ hE)`），其余同
`theorem_4_1_driver_levelCounts`。 -/
theorem theorem_4_1_driver_blockSplitCum_levelCounts
    (DL : ∀ (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ → DriverLite G P E₀ (tOf P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ)
    (herrU : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ → EndsIn G P E₀ →
      ∀ d, d ≤ E₀.card →
        ∀ a ∈ (Level.chain P E₀ (driverLeafCompat (fun P E₀ hE => blockBatch (DL P E₀ hE)))
          (driverLeafCompat_wf (fun P E₀ hE => blockBatch (DL P E₀ hE))) d).insts,
          (((driverLeafCompat (fun P E₀ hE => blockBatch (DL P E₀ hE)) a.1 a.2).2.U).card : ℝ) ≤
            10 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 *
                Real.sqrt ((a.2.card : ℝ) * (a.1.card : ℝ))) +
              4 * (a.2.card : ℝ) / (γ * ((d : ℝ) + 1) ^ 3))
    (hrounds : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ → EndsIn G P E₀ →
      ∀ d, d ≤ E₀.card →
        ∀ a ∈ (Level.chain P E₀ (driverLeafCompat (fun P E₀ hE => blockBatch (DL P E₀ hE)))
          (driverLeafCompat_wf (fun P E₀ hE => blockBatch (DL P E₀ hE))) d).insts,
          ((∑ i, ((driverLeafCompat (fun P E₀ hE => blockBatch (DL P E₀ hE))
            a.1 a.2).2.kidE i).card : ℕ) : ℝ) ≤
            (((driverLeafCompat (fun P E₀ hE => blockBatch (DL P E₀ hE)) a.1 a.2).2.U).card : ℝ) +
              2 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 * (((a.1.card - 1 : ℕ) : ℝ))) +
                (γ * ((d : ℝ) + 1) ^ 3) *
                  ((((a.1.card - 1 : ℕ) : ℝ)) +
                    (8 * (γ * ((d : ℝ) + 1) ^ 3) ^ 3) ^ 2 * (a.1.card : ℝ)))
    (hAdmPres : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ → EndsIn G P E₀ →
      ∀ i : Fin ((driverLeafCompat (fun P E₀ hE => blockBatch (DL P E₀ hE)) P E₀).1),
        Adm G ((driverLeafCompat (fun P E₀ hE => blockBatch (DL P E₀ hE)) P E₀).2.kidV i)
          ((driverLeafCompat (fun P E₀ hE => blockBatch (DL P E₀ hE)) P E₀).2.kidE i))
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((treeCost (driverLeafCompat (fun P E₀ hE => blockBatch (DL P E₀ hE))) kn P E₀ : ℕ) : ℝ) ≤
        c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_blockSplitCum_disp_compat DL (C := displayC γ)
    (displayC_nonneg (by linarith))
    (hdisp_of_levelCounts (fun P E₀ hE => blockBatch (DL P E₀ hE)) hγ128 herrU hrounds)
    hAdmPres kn

/-! ## 2. 可满足性见证：`Gloop` 上的局部族（`exDL`）

`Gloop` 的每条边都是自环，故 `supported` 对任何 `F` 平凡成立（`Conn.refl`），`unsupp = ∅`，
任何调用的 `U = ∅`。根 `Adm ∧ EndsIn` 使 `E₀ ⊆ {0}`，故 `d ≤ 1`；`d = 1` 的实例有
`P = ∅`（门户集），它没有孩子（`EndsIn` 失败走 `rejectCall`，成功时 `E₀ = ∅`）。 -/

/-- `Gloop` 上一切边都被任何 `F` 支撑（自环：`src = dst`）。 -/
theorem Gloop_supported (F : Finset (Fin 1)) (e : Fin 1) : supported Gloop F e := by
  show Conn Gloop (F.filter fun g => Gloop.weight g ≤ Gloop.weight e) (Gloop.src e) (Gloop.dst e)
  exact Conn.refl 0

/-- `Gloop` 上的保留集为空：`unsupp = ∅`。 -/
theorem Gloop_unsupp (F : Finset (Fin 1)) : unsupp Gloop F = ∅ := by
  refine Finset.not_nonempty_iff_eq_empty.mp ?_
  rintro ⟨e, he⟩
  rw [mem_unsupp] at he
  exact he (Gloop_supported F e)

/-- `Gloop` 上任何调用的 `U` 为空。 -/
theorem CallOut.U_eq_empty_of_Gloop {ι : Type*} [Fintype ι] (O : CallOut Gloop ι) :
    O.U = ∅ := by
  show unsupp Gloop O.F ∩ O.E₀ = ∅
  rw [Gloop_unsupp]
  exact Finset.empty_inter O.E₀

/-- `exDL` 的子调用点集是门户集 `Pp = ∅`。 -/
theorem exDL_kidV_empty (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)) (hE : EndsIn Gloop P E₀)
    (i : Fin ((driverLeafCompat (tOf := tOf128) exDL P E₀).1)) :
    (driverLeafCompat (tOf := tOf128) exDL P E₀).2.kidV i = ∅ := by
  change (compatCall (tOf := tOf128) exDL P E₀).kidV i = ∅
  unfold compatCall
  rw [dite_eq_left hE]
  exact (CallOut.reindex_kidV finProdFinEquiv ((exDL P E₀ hE).roundData.toCall) i).trans
    (roundData_kidV (exDL P E₀ hE) (finProdFinEquiv.symm i))

/-- **点集为空的实例无孩子**：`P = ∅` 时要么 `EndsIn` 失败（`rejectCall`），要么 `E₀ = ∅`
（`roundData` 的孩子输入是 `∅.filter`）。 -/
theorem compat_kidE_empty (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)) (hP : P = ∅)
    (i : Fin ((driverLeafCompat (tOf := tOf128) exDL P E₀).1)) :
    (driverLeafCompat (tOf := tOf128) exDL P E₀).2.kidE i = ∅ := by
  change (compatCall (tOf := tOf128) exDL P E₀).kidE i = ∅
  unfold compatCall
  by_cases hE : EndsIn Gloop P E₀
  · rw [dite_eq_left hE]
    have hE₀ : E₀ = ∅ := by
      refine Finset.not_nonempty_iff_eq_empty.mp ?_
      rintro ⟨e, he⟩
      have h := (hE e he).1
      rw [hP] at h
      exact Finset.notMem_empty _ h
    subst hE₀
    change ((exDL P ∅ hE).roundData).toCall.kidE (finProdFinEquiv.symm i) = ∅
    show (Finset.filter _ (∅ : Finset (Fin 1))) = ∅
    simp
  · rw [dite_eq_right hE]
    exact rejectCall_kidE P E₀ (Fin (tOf128 P E₀ ^ 2 * 1)) i

/-- **层级计数第一式在 `exDL` 上是定理**（`U = ∅`，右侧非负）。 -/
theorem exDL_levelCounts :
    ∀ (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)), Adm Gloop P E₀ → EndsIn Gloop P E₀ →
      ∀ d, d ≤ E₀.card →
        ∀ a ∈ (Level.chain P E₀ (driverLeafCompat (tOf := tOf128) exDL)
          (driverLeafCompat_wf exDL) d).insts,
          (((driverLeafCompat (tOf := tOf128) exDL a.1 a.2).2.U).card : ℝ) ≤
            10 * ((128 * ((d : ℝ) + 1) ^ 3) ^ 2 *
                Real.sqrt ((a.2.card : ℝ) * (a.1.card : ℝ))) +
              4 * (a.2.card : ℝ) / (128 * ((d : ℝ) + 1) ^ 3) := by
  intro P E₀ _ _ d _ a _
  have hU0 : (((driverLeafCompat (tOf := tOf128) exDL a.1 a.2).2.U).card : ℝ) = 0 := by
    rw [CallOut.U_eq_empty_of_Gloop]
    simp
  rw [hU0]
  have ht : (0 : ℝ) < 128 * ((d : ℝ) + 1) ^ 3 := by positivity
  have h1 : (0 : ℝ) ≤
      10 * ((128 * ((d : ℝ) + 1) ^ 3) ^ 2 *
        Real.sqrt ((a.2.card : ℝ) * (a.1.card : ℝ))) := by positivity
  have h2 : (0 : ℝ) ≤ 4 * (a.2.card : ℝ) / (128 * ((d : ℝ) + 1) ^ 3) := by positivity
  linarith

/-- **层级计数第二式在 `exDL` 上是定理**：`d ≤ 1`；`d = 0` 时 `Σ|kidE| ≤ |E₀|` 由四桶分割给出
（`E₀ ⊆ {0}` 使 `|E₀| ≤ 1`，`EndsIn` 给出 `n ≥ 1`，`t_0 = 128` 的 `(8t³)²` 项吞掉 1），
`d = 1` 时实例有 `P = ∅`，无孩子。 -/
theorem exDL_levelRounds :
    ∀ (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)), Adm Gloop P E₀ → EndsIn Gloop P E₀ →
      ∀ d, d ≤ E₀.card →
        ∀ a ∈ (Level.chain P E₀ (driverLeafCompat (tOf := tOf128) exDL)
          (driverLeafCompat_wf exDL) d).insts,
          ((∑ i, ((driverLeafCompat (tOf := tOf128) exDL a.1 a.2).2.kidE i).card : ℕ) : ℝ) ≤
            (((driverLeafCompat (tOf := tOf128) exDL a.1 a.2).2.U).card : ℝ) +
              2 * ((128 * ((d : ℝ) + 1) ^ 3) ^ 2 * (((a.1.card - 1 : ℕ) : ℝ))) +
                (128 * ((d : ℝ) + 1) ^ 3) *
                  ((((a.1.card - 1 : ℕ) : ℝ)) +
                    (8 * (128 * ((d : ℝ) + 1) ^ 3) ^ 3) ^ 2 * (a.1.card : ℝ)) := by
  intro P E₀ hAdm hE d hd a ha
  have hcard1 : E₀.card ≤ 1 := by simpa using Finset.card_le_univ E₀
  have hd1 : d ≤ 1 := le_trans hd hcard1
  have hU0 : (((driverLeafCompat (tOf := tOf128) exDL P E₀).2.U).card : ℝ) = 0 := by
    rw [CallOut.U_eq_empty_of_Gloop]
    simp
  interval_cases d
  · -- d = 0：唯一实例是根；只用 `t = 128 ≥ 1` 与 `n ≥ 1`（不对闭式做归一化）
    simp only [Nat.cast_zero]
    have ha' : a = (P, E₀) := by
      simpa only [Level.chain, Level.root, Finset.mem_singleton] using ha
    rw [ha']
    dsimp only
    have hsum := Strategy.sum_kidE_le_E₀ (driverLeafCompat (tOf := tOf128) exDL)
      (driverLeafCompat_wf exDL) P E₀
    have hsumR : ((∑ i, ((driverLeafCompat (tOf := tOf128) exDL P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (E₀.card : ℝ) := by exact_mod_cast hsum
    by_cases hm : E₀.card = 0
    · have hER : (E₀.card : ℝ) = 0 := by rw [hm]; simp
      have h1 : (0 : ℝ) ≤ 2 * ((128 * ((0 : ℝ) + 1) ^ 3) ^ 2 * (((P.card - 1 : ℕ) : ℝ))) := by
        positivity
      have h2 : (0 : ℝ) ≤
          (128 * ((0 : ℝ) + 1) ^ 3) *
            ((((P.card - 1 : ℕ) : ℝ)) +
              (8 * (128 * ((0 : ℝ) + 1) ^ 3) ^ 3) ^ 2 * (P.card : ℝ)) := by positivity
      rw [hU0]
      linarith
    · -- |E₀| = 1：`EndsIn` 给出 `n ≥ 1`；`t = 128`，`(8t³)²` 项 ≥ 64
      have hm1 : E₀.card = 1 := by omega
      have hER : (E₀.card : ℝ) = 1 := by rw [hm1]; norm_num
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < E₀.card)
      have hP1 : 1 ≤ P.card := by
        obtain ⟨hs, -⟩ := hE e he
        exact Finset.card_pos.mpr ⟨Gloop.src e, hs⟩
      have hPR : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP1
      have ht1 : (1 : ℝ) ≤ 128 * ((0 : ℝ) + 1) ^ 3 := by norm_num
      have ht0 : (0 : ℝ) ≤ 128 * ((0 : ℝ) + 1) ^ 3 := le_trans zero_le_one ht1
      have hc1 : (1 : ℝ) ≤ (8 * (128 * ((0 : ℝ) + 1) ^ 3) ^ 3) ^ 2 := by
        have h3 : (1 : ℝ) ≤ (128 * ((0 : ℝ) + 1) ^ 3) ^ 3 := one_le_pow₀ ht1
        have h8 : (1 : ℝ) ≤ 8 * (128 * ((0 : ℝ) + 1) ^ 3) ^ 3 := by
          have := mul_le_mul (show (1 : ℝ) ≤ 8 by norm_num) h3 (by norm_num) (by norm_num)
          linarith
        exact one_le_pow₀ h8
      have hmul1 : (1 : ℝ) ≤
          (128 * ((0 : ℝ) + 1) ^ 3) * (8 * (128 * ((0 : ℝ) + 1) ^ 3) ^ 3) ^ 2 *
            (P.card : ℝ) := by
        have htc : (1 : ℝ) ≤
            (128 * ((0 : ℝ) + 1) ^ 3) * (8 * (128 * ((0 : ℝ) + 1) ^ 3) ^ 3) ^ 2 :=
          by simpa using mul_le_mul ht1 hc1 zero_le_one (le_trans zero_le_one ht1)
        simpa using mul_le_mul htc hPR zero_le_one (le_trans zero_le_one htc)
      have hcn : (8 * (128 * ((0 : ℝ) + 1) ^ 3) ^ 3) ^ 2 * (P.card : ℝ) ≤
          (((P.card - 1 : ℕ) : ℝ)) + (8 * (128 * ((0 : ℝ) + 1) ^ 3) ^ 3) ^ 2 * (P.card : ℝ) := by
        have hu0 : (0 : ℝ) ≤ ((P.card - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hprod : (1 : ℝ) ≤
          (128 * ((0 : ℝ) + 1) ^ 3) *
            ((((P.card - 1 : ℕ) : ℝ)) +
              (8 * (128 * ((0 : ℝ) + 1) ^ 3) ^ 3) ^ 2 * (P.card : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hcn ht0
        have h2 : (128 * ((0 : ℝ) + 1) ^ 3) *
            ((8 * (128 * ((0 : ℝ) + 1) ^ 3) ^ 3) ^ 2 * (P.card : ℝ)) =
            (128 * ((0 : ℝ) + 1) ^ 3) * (8 * (128 * ((0 : ℝ) + 1) ^ 3) ^ 3) ^ 2 *
              (P.card : ℝ) := by ring
        linarith
      have h1 : (0 : ℝ) ≤
          2 * ((128 * ((0 : ℝ) + 1) ^ 3) ^ 2 * (((P.card - 1 : ℕ) : ℝ))) := by positivity
      rw [hU0]
      linarith
  · -- d = 1：a 是根的某个孩子，实例点集是门户集 ∅（无孩子）
    simp only [Nat.cast_one]
    simp only [Level.chain, Level.next, Level.allChildren] at ha
    obtain ⟨p, -, hbval⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨i, -, hbval'⟩ := Finset.mem_image.mp hbval
    have hp : p.val = (P, E₀) := by
      have := p.property
      simpa only [Level.chain, Level.root, Finset.mem_singleton] using this
    have hp1 : p.val.1 = P := by rw [hp]
    have hp2 : p.val.2 = E₀ := by rw [hp]
    have hEp : EndsIn Gloop p.val.1 p.val.2 := by
      simpa only [← hp1, ← hp2] using hE
    have hkv : (driverLeafCompat (tOf := tOf128) exDL p.val.1 p.val.2).2.kidV i = ∅ :=
      exDL_kidV_empty p.val.1 p.val.2 hEp i
    rw [← hbval']
    dsimp only
    have hkid0 : (∑ j, ((driverLeafCompat (tOf := tOf128) exDL
        ((driverLeafCompat (tOf := tOf128) exDL p.val.1 p.val.2).2.kidV i)
        ((driverLeafCompat (tOf := tOf128) exDL p.val.1 p.val.2).2.kidE i)).2.kidE j).card) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [compat_kidE_empty ((driverLeafCompat (tOf := tOf128) exDL p.val.1 p.val.2).2.kidV i)
        ((driverLeafCompat (tOf := tOf128) exDL p.val.1 p.val.2).2.kidE i) hkv j]
      exact Finset.card_empty
    have hsumR : ((∑ j, ((driverLeafCompat (tOf := tOf128) exDL
        ((driverLeafCompat (tOf := tOf128) exDL p.val.1 p.val.2).2.kidV i)
        ((driverLeafCompat (tOf := tOf128) exDL p.val.1 p.val.2).2.kidE i)).2.kidE j).card : ℕ) : ℝ) = 0 := by
      rw [hkid0]
      simp
    have hU0' : (((driverLeafCompat (tOf := tOf128) exDL
        ((driverLeafCompat (tOf := tOf128) exDL p.val.1 p.val.2).2.kidV i)
        ((driverLeafCompat (tOf := tOf128) exDL p.val.1 p.val.2).2.kidE i)).2.U).card : ℝ) = 0 := by
      rw [CallOut.U_eq_empty_of_Gloop]
      simp
    have hcardV : (((driverLeafCompat (tOf := tOf128) exDL p.val.1 p.val.2).2.kidV i).card) = 0 := by
      rw [hkv]
      simp
    have huR : ((((driverLeafCompat (tOf := tOf128) exDL p.val.1 p.val.2).2.kidV i).card - 1 : ℕ) : ℝ) = 0 := by
      rw [hcardV]
      simp
    have hnR : (((driverLeafCompat (tOf := tOf128) exDL p.val.1 p.val.2).2.kidV i).card : ℝ) = 0 := by
      rw [hcardV]
      simp
    have hcnR : (8 * (128 * ((1 : ℝ) + 1) ^ 3) ^ 3) ^ 2 *
        (((driverLeafCompat (tOf := tOf128) exDL p.val.1 p.val.2).2.kidV i).card : ℝ) = 0 := by
      rw [hnR]
      ring
    rw [hsumR, hU0']
    linarith [huR, hcnR]

/-- **端点级可满足性见证**：490 批的 `Gloop` 局部族 `exDL` 上，`theorem_4_1_driver_levelCounts`
字面实例化——两条层级计数由 `exDL_levelCounts`／`exDL_levelRounds` 机检，孩子保留性由
490 批的 `exDL_pres`，结论 `∃ c' ≥ 0` 落在真实 `Adm` 实例 `({0}, {0})` 上。 -/
theorem demo_levelCounts_gloop :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)), Adm Gloop P E₀ →
      ((treeCost (driverLeafCompat (tOf := tOf128) exDL) 1 P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_levelCounts (G := Gloop) (tOf := tOf128) exDL (γ := 128) (by norm_num)
    exDL_levelCounts exDL_levelRounds exDL_pres 1

/-- 结论在具体实例 `({0}, {0})`（`adm_gloop`）上的字面取值。 -/
theorem demo_levelCounts_gloop_value (c' : ℝ)
    (hb : ∀ (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)), Adm Gloop P E₀ →
      ((treeCost (driverLeafCompat (tOf := tOf128) exDL) 1 P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ)) :
    ((treeCost (driverLeafCompat (tOf := tOf128) exDL) 1
      ({0} : Finset (Fin 1)) ({0} : Finset (Fin 1)) : ℕ) : ℝ) ≤ c' := by
  have := hb {0} {0} adm_gloop
  rwa [Finset.card_singleton, Nat.cast_one, mul_one] at this

end LeafDriver

end DriverLite

end DLMST
