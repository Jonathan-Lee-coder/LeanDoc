import DLMST.S4DispEndpoints
import DLMST.S4AdmWitness

/-!
# 第四百九十批：总族空真的修复——端点闭合局部族＋非法实例补齐＋`Gloop` 具体见证

第四百八十九批机检：`DL : ∀ P E₀, DriverLite G P E₀ (tOf P E₀)`（488 与全部驱动收尾面的
前提类型）在 `E` 非空时**无居民**——`DriverLite.hends` 与 `P = ∅` 的实例矛盾。本批给出修复，
并在此层落地**端点级非空见证**（第四百八十七／四百八十九批记下的最后一个建模缺口）。

**修复的打包**（全部机检）：

* `EndsIn`——`DriverLite.hends` 的显式化：实例的每条边两端都在调用点集里。这是论文调用的
  真实性质（调用总在子图上运行），也是驱动结构真正消费的字段；
* `driverLeafCompat`——**总** `Strategy`：`EndsIn` 实例取局部族 `DL` 的 round data；非法实例
  取空调用 `rejectCall`（同孩子数：`kidE`／`kidV` 为空，`F` 为空）。孩子数放在 `Sigma` 的
  第一分量（与分支无关），故 `Wf` 与全部逐点的类型检查不需要任何依赖改写；
* `theorem_4_1_driver_ownP_disp_compat`（一般族）与
  `theorem_4_1_driver_ownP_blockSplitCum_disp_compat`（块批次合成）——`hdisp`／`hAdmPres`
  只在 `Adm ∧ EndsIn` 实例上要求，结论仍是 `∃ c' ≥ 0, ∀ Adm 实例, treeCost ≤ c'·|E₀|`。
  潜函数归纳（`treeCost_linear_adm`）逐节点消费的正是这两个逐实例前提，非法实例不出现在结论里；
* `Strategy.sum_kidE_le_E₀`——`Wf` 策略的 `Σ|kidE| ≤ |E₀|`（四桶分割的直接推论），见证的
  display 用。

**具体见证**（`Gloop`：一个顶点、一条自环边）：

* `exDL`——`Gloop` 上的**具体局部族**：`tOf128 = 128`、整批槽 0、门户 `∅`、配额 1；
* `exDL_disp`／`exDL_pres`——该族的逐实例 display（`Σ|kidE| ≤ |E₀| ≤ |E₀|/8 + √(|E₀||P|)`
  在 `E` 至多一条边时成立）与孩子保留性（`kidV = ∅`，空真）；
* `demo_disp_gloop`——端点在本实例族上的**字面实例化**：`∃ c' ≥ 0, ∀ Adm 实例,
  treeCost ≤ c'·|E₀|`。配合 `adm_gloop : Adm {0} {0}`，结论在具体实例上非空真地成立
  （`demo_disp_gloop_value`）。

**边界（诚实）**：①`EndsIn` 只是 `hends` 的显式化；论文调用还要求 `P` 恰是 `E₀` 的点集（无孤立
点由 `Adm` 另行陈述，`hAdmPres` 仍是输入——本批见证中它因 `kidV = ∅` 而空真）；②`hdisp` 的
逐实例**推导**（§3.5 证据＋`KB`＋子调用数据＋该实例自己的 `htd`，`display_driverLeaf_ownP`）
未改：本批见证直接在具体族上**证明**了 `hdisp`，把「hdisp 层可满足」也机检了，但论文的
`hdisp` 生成链（子调用数据等）仍是建模输入；③487 的 `htd` 判决与 488 的逐实例收尾不变——
新表面不用全局 `htd`；④`badFor`／`sched` 两支仍隐含在 `hdisp` 的推导里（488 已合并）。
义务 4 不动。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **驱动结构真正需要的实例条件**：实例的每条边两端都落在调用点集里
（`DriverLite.hends` 的显式化；489 批机检了把它省掉使总族无居民）。 -/
def EndsIn (G : WGraph V E) (P : Finset V) (E₀ : Finset E) : Prop :=
  ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P

namespace Strategy

/-- **`Wf` 策略的孩子边总数不超过实例边数**：孩子边互不相交且都在 `E₀` 里（四桶分割）。 -/
theorem sum_kidE_le_E₀ (S : Strategy G) (hS : Strategy.Wf S) (P : Finset V) (E₀ : Finset E) :
    (∑ i, ((S P E₀).2.kidE i).card) ≤ E₀.card := by
  have h := (S P E₀).2.sum_kidE_le
  rw [(hS P E₀).2] at h
  exact h

end Strategy

namespace CallOut

/-- 重编号只换孩子索引：`kidV` 沿 `e.symm` 搬运。 -/
theorem reindex_kidV {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (O : CallOut G ι)
    (i : ι') : (reindex e O).kidV i = O.kidV (e.symm i) := rfl

end CallOut

namespace DriverLite

/-- round data 装配出的调用的 `kidV` 是门户集：`kidV i = Pp`（逐字段展开，不依赖其他证据）。 -/
theorem roundData_kidV (R : DriverLite G P E₀ t) (i : Fin (t ^ 2) × Fin 1) :
    R.roundData.toCall.kidV i = R.Pp := rfl

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- 空调用（孩子数任意）：`F`／`kidE`／`kidV` 全空的全拒调用，`cls` 恒 `none`。 -/
noncomputable def rejectCall (P : Finset V) (E₀ : Finset E) (ι : Type*) [Fintype ι]
    [DecidableEq ι] : CallOut G ι :=
  CallOut.ofClass P E₀ ∅ ∅ (fun _ : E => (none : Option ι)) (Finset.empty_subset E₀)
    IsForest.empty (by simp) (Finset.empty_subset P) (by simp)
    (fun _ _ i h => absurd h (by simp))

theorem rejectCall_kidE (P : Finset V) (E₀ : Finset E) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (i : ι) : (rejectCall (G := G) P E₀ ι).kidE i = ∅ := by
  simp [rejectCall, CallOut.ofClass]

theorem rejectCall_kidV (P : Finset V) (E₀ : Finset E) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (i : ι) : (rejectCall (G := G) P E₀ ι).kidV i = ∅ := rfl

theorem rejectCall_sum (P : Finset V) (E₀ : Finset E) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (∑ i : ι, ((rejectCall (G := G) P E₀ ι).kidE i).card) = 0 := by
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [rejectCall_kidE]
  exact Finset.card_empty

/-- 单次调用的第二分量（固定索引型 `Fin (t²·1)`，与 `Sigma` 分离）：`EndsIn` 实例用 `DL` 的
round data（「轮 × 单孩子」重编号）；非法实例用空调用 `rejectCall`。 -/
noncomputable def compatCall
    (DL : ∀ (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ → DriverLite G P E₀ (tOf P E₀))
    (P : Finset V) (E₀ : Finset E) : CallOut G (Fin (tOf P E₀ ^ 2 * 1)) :=
  if hE : EndsIn G P E₀ then
    ((DL P E₀ hE).roundData).toCall.reindex finProdFinEquiv
  else rejectCall (G := G) P E₀ (Fin (tOf P E₀ ^ 2 * 1))

/-- **局部族的叶化策略（总函数）**：`compatCall` 的孩子数写在 `Sigma` 第一分量、与分支无关，
故一切逐点类型检查无依赖改写。 -/
noncomputable def driverLeafCompat
    (DL : ∀ (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ → DriverLite G P E₀ (tOf P E₀)) :
    Strategy G :=
  fun P E₀ => ⟨tOf P E₀ ^ 2 * 1, compatCall DL P E₀⟩

/-- 局部族策略回答它被告知的实例（两分支都保留 `P`、`E₀` 字段）。 -/
theorem driverLeafCompat_wf
    (DL : ∀ (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ → DriverLite G P E₀ (tOf P E₀)) :
    Strategy.Wf (driverLeafCompat DL) := by
  intro P E₀
  change (compatCall DL P E₀).P = P ∧ (compatCall DL P E₀).E₀ = E₀
  unfold compatCall
  by_cases hE : EndsIn G P E₀
  · rw [dite_eq_left hE]
    exact ⟨rfl, rfl⟩
  · rw [dite_eq_right hE]
    exact ⟨rfl, rfl⟩

/-- **Theorem 4.1（局部族收尾，非空真）**：无总族前提——`DL` 只定义在端点闭合的实例上；
`hdisp`／`hAdmPres` 只在 `Adm ∧ EndsIn` 实例上要求；结论对每个 `Adm` 实例给出
`treeCost ≤ c'·|E₀|`。取代 488 的 `_disp`（其 `DL` 总族前提已被 489 批机检为空真）。 -/
theorem theorem_4_1_driver_ownP_disp_compat
    (DL : ∀ (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ → DriverLite G P E₀ (tOf P E₀))
    {C : ℝ} (hC : 0 ≤ C)
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ → EndsIn G P E₀ →
      ((∑ i, ((driverLeafCompat DL P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)))
    (hAdmPres : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ → EndsIn G P E₀ →
      ∀ i : Fin ((driverLeafCompat DL P E₀).1),
        Adm G ((driverLeafCompat DL P E₀).2.kidV i) ((driverLeafCompat DL P E₀).2.kidE i))
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((treeCost (driverLeafCompat DL) kn P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) := by
  refine Strategy.treeCost_linear_adm (driverLeafCompat DL) (driverLeafCompat_wf DL) kn hC ?_ ?_
  · intro P E₀ hAdm
    by_cases hE : EndsIn G P E₀
    · simpa only [driverLeafCompat, compatCall, dite_eq_left hE] using hdisp P E₀ hAdm hE
    · have hsum0 :
          (∑ i, ((driverLeafCompat DL P E₀).2.kidE i).card) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => Finset.card_eq_zero.mpr ?_)
        change (compatCall DL P E₀).kidE i = ∅
        unfold compatCall
        rw [dite_eq_right hE]
        exact rejectCall_kidE P E₀ (Fin (tOf P E₀ ^ 2 * 1)) i
      rw [hsum0, Nat.cast_zero]
      have h1 : (0 : ℝ) ≤ (1 / 8 : ℝ) * (E₀.card : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) :=
        mul_nonneg hC (Real.sqrt_nonneg _)
      linarith
  · intro P E₀ hAdm i
    by_cases hE : EndsIn G P E₀
    · simpa only [driverLeafCompat, compatCall, dite_eq_left hE] using hAdmPres P E₀ hAdm hE i
    · have h0 : ((driverLeafCompat DL P E₀).2.kidV i) = ∅ := by
        change (compatCall DL P E₀).kidV i = ∅
        unfold compatCall
        rw [dite_eq_right hE]
        exact rejectCall_kidV P E₀ (Fin (tOf P E₀ ^ 2 * 1)) i
      rw [h0]
      intro v hv
      exact absurd hv (Finset.notMem_empty v)

/-- **Theorem 4.1（合流面，局部族收尾）**：`DL` 取块批次合成
（`fun P E₀ hE => blockBatch (DL P E₀ hE)`，455 批的块批次驱动），其余同
`theorem_4_1_driver_ownP_disp_compat`。 -/
theorem theorem_4_1_driver_ownP_blockSplitCum_disp_compat
    (DL : ∀ (P : Finset V) (E₀ : Finset E), EndsIn G P E₀ → DriverLite G P E₀ (tOf P E₀))
    {C : ℝ} (hC : 0 ≤ C)
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ → EndsIn G P E₀ →
      ((∑ i, ((driverLeafCompat (fun P E₀ hE => blockBatch (DL P E₀ hE)) P E₀).2.kidE i).card :
          ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)))
    (hAdmPres : ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ → EndsIn G P E₀ →
      ∀ i : Fin ((driverLeafCompat (fun P E₀ hE => blockBatch (DL P E₀ hE)) P E₀).1),
        Adm G ((driverLeafCompat (fun P E₀ hE => blockBatch (DL P E₀ hE)) P E₀).2.kidV i)
          ((driverLeafCompat (fun P E₀ hE => blockBatch (DL P E₀ hE)) P E₀).2.kidE i))
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((treeCost (driverLeafCompat (fun P E₀ hE => blockBatch (DL P E₀ hE))) kn P E₀ : ℕ) : ℝ) ≤
        c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_disp_compat (fun P E₀ hE => blockBatch (DL P E₀ hE)) hC hdisp hAdmPres kn

/-! ## 具体见证：`Gloop`（一顶点、一自环）上的局部族 -/

/-- 固定的 128 轮参数（与 476 批的 `γ = 128` 一致）。 -/
def tOf128 (_P : Finset (Fin 1)) (_E₀ : Finset (Fin 1)) : ℕ := 128

/-- **`Gloop` 上的具体局部驱动族**：整批扫描槽 0、门户 `∅`、配额 1。 -/
noncomputable def exDL (P : Finset (Fin 1)) (E₀ : Finset (Fin 1))
    (h : EndsIn Gloop P E₀) : DriverLite Gloop P E₀ (tOf128 P E₀) where
  slot := fun _ => ⟨0, by show 0 < 128 ^ 2; norm_num⟩
  Pp := ∅
  hP' := Finset.empty_subset P
  hbudget := by simp
  hends := h
  B := fun _ _ => ∅
  quota := 1
  hquota := le_rfl

/-- **该族的 display 是定理**（非空真）：`Σ|kidE| ≤ |E₀|`，而 `E` 至多一条边、`EndsIn` 使
`P` 非空，故 `|E₀| ≤ |E₀|/8 + √(|E₀||P|)`。 -/
theorem exDL_disp :
    ∀ (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)), Adm Gloop P E₀ → EndsIn Gloop P E₀ →
      ((∑ i, ((driverLeafCompat (tOf := tOf128) exDL P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + 1 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
  intro P E₀ _ hE
  have hsum : (∑ i, ((driverLeafCompat (tOf := tOf128) exDL P E₀).2.kidE i).card) ≤ E₀.card :=
    Strategy.sum_kidE_le_E₀ _ (driverLeafCompat_wf exDL) P E₀
  have hsumR : ((∑ i, ((driverLeafCompat (tOf := tOf128) exDL P E₀).2.kidE i).card : ℕ) : ℝ) ≤
      (E₀.card : ℝ) := by
    exact_mod_cast hsum
  refine le_trans hsumR ?_
  rcases Finset.eq_empty_or_nonempty E₀ with h0 | ⟨e, he⟩
  · rw [h0]
    simp
  · have h1 : E₀.card = 1 := by
      have hle : E₀.card ≤ 1 := by simpa using Finset.card_le_univ E₀
      have hpos : 1 ≤ E₀.card := Finset.card_pos.mpr ⟨e, he⟩
      omega
    have hP : 0 < P.card := by
      obtain ⟨hs, -⟩ := hE e he
      exact Finset.card_pos.mpr ⟨Gloop.src e, hs⟩
    have hs1 : (1 : ℝ) ≤ Real.sqrt (P.card : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast hP)
    have hcard : (E₀.card : ℝ) = 1 := by rw [h1]; norm_num
    rw [hcard]
    simp only [one_mul, mul_one]
    linarith

/-- **该族的孩子保留性**：`kidV = ∅`（门户集为空），任意 `kidE` 都无孤立点。 -/
theorem exDL_pres :
    ∀ (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)), Adm Gloop P E₀ → EndsIn Gloop P E₀ →
      ∀ i : Fin ((driverLeafCompat (tOf := tOf128) exDL P E₀).1),
        Adm Gloop ((driverLeafCompat (tOf := tOf128) exDL P E₀).2.kidV i)
          ((driverLeafCompat (tOf := tOf128) exDL P E₀).2.kidE i) := by
  intro P E₀ _ hE i
  have hkv : ((driverLeafCompat (tOf := tOf128) exDL P E₀).2.kidV i) = ∅ := by
    change (compatCall (tOf := tOf128) exDL P E₀).kidV i = ∅
    unfold compatCall
    rw [dite_eq_left hE]
    exact (CallOut.reindex_kidV finProdFinEquiv ((exDL P E₀ hE).roundData.toCall) i).trans
      (roundData_kidV (exDL P E₀ hE) (finProdFinEquiv.symm i))
  rw [hkv]
  intro v hv
  exact absurd hv (Finset.notMem_empty v)

/-- `Gloop` 上的真实 `Adm` 实例：单顶点与其自环。 -/
theorem adm_gloop : Adm Gloop ({0} : Finset (Fin 1)) ({0} : Finset (Fin 1)) := by
  intro v hv
  rw [Finset.mem_singleton] at hv
  subst hv
  exact ⟨0, Finset.mem_singleton_self 0, Or.inl rfl⟩

/-- **端点级非空见证**：488／479 的收尾面在本文件的具体局部族上字面实例化。 -/
theorem demo_disp_gloop :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)), Adm Gloop P E₀ →
      ((treeCost (driverLeafCompat (tOf := tOf128) exDL) 1 P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_disp_compat (G := Gloop) (tOf := tOf128) exDL (C := 1) (by norm_num)
    exDL_disp exDL_pres 1

/-- **结论落在具体实例上**：`Adm {0} {0}` 且 `|E₀| = 1`，代价被同一 `c'` 控制。 -/
theorem demo_disp_gloop_value (c' : ℝ)
    (hb : ∀ (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)), Adm Gloop P E₀ →
      ((treeCost (driverLeafCompat (tOf := tOf128) exDL) 1 P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ)) :
    ((treeCost (driverLeafCompat (tOf := tOf128) exDL) 1
      ({0} : Finset (Fin 1)) ({0} : Finset (Fin 1)) : ℕ) : ℝ) ≤ c' := by
  have := hb {0} {0} adm_gloop
  rwa [Finset.card_singleton, Nat.cast_one, mul_one] at this

end LeafDriver

end DriverLite

end DLMST
