import DLMST.S4KidForests

/-!
# 第四百八十一批：非空真见证——「全拒」策略上的线性闭包（§4 表面可满足）

第四百七十九批把 `n ≤ 2m` 从（空真的）统一前提换成逐实例 `Adm`＋孩子保留性后，需要一个
**机检的非空真见证**：存在具体图与具体策略，使 `treeCost_linear_adm` 的全部前提成立、结论
在真实实例上给出数值不等式。本批给出最简的一个：

* `rejectAll` —— 每个实例都返回「不保留任何边、无孩子」的调用
  （`CallOut.ofClass P E₀ ∅ ∅ (fun _ => none)`；所有边进入 `U(F)`）；
* `rejectAll_wf`／`rejectAll_disp`／`rejectAll_pres` —— `Wf`、display（两边为 `0 ≤ …`）与
  保留性（无孩子，空真）都是定理；
* `treeCost_rejectAll` —— 该策略的可执行代价恰为 `k·|E₀|`（每层只计一次 `k m`，无孩子）；
* `rejectAll_linear` —— `treeCost_linear_adm` 在该策略上的实例：`∃ c', ∀ P E₀, Adm P E₀ →
  k·|E₀| ≤ c'·|E₀|`；`rejectAll_linear_demo` 在两顶点单边图 `G2` 的真实 `Adm` 实例上给出
  `k ≤ c'`，`adm_G2` 证明该实例确实无孤立点。

**边界（诚实）**：本见证只说明**策略层**的线性闭包表面可满足（display 前提对「全拒」平凡）；
驱动版的 `hdisp` 需要 §3.5 证据（`EvOn`／`agree`）与 `hlost`／`hbad`，其可满足性由
`display_driverLeaf_ownP` 与 468／474 的兑现定理分担——那部分的表面输入（`KB`／`htOf`／`htd`／
`kn`／`hAdmPres` 等）仍是建模假设。义务 4 不动。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **全拒策略**：每个实例返回「森林为空、无孩子、全部边不支持」的调用。 -/
noncomputable def rejectAll (G : WGraph V E) : Strategy G :=
  fun P E₀ => ⟨0, CallOut.ofClass P E₀ ∅ ∅ (fun _ => none)
    (Finset.empty_subset E₀) IsForest.empty (by simp) (Finset.empty_subset P)
    (by simp) (fun _ _ i _ => Fin.elim0 i)⟩

theorem rejectAll_wf : Strategy.Wf (rejectAll G) :=
  fun _ _ => ⟨rfl, rfl⟩

/-- 全拒策略的 display：孩子和为 `0`，右端非负。 -/
theorem rejectAll_disp {C : ℝ} (hC : 0 ≤ C) :
    ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((∑ i, ((rejectAll G P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
  intro P E₀ _
  have hempty : (Finset.univ : Finset (Fin ((rejectAll G P E₀).1))) = ∅ :=
    Finset.univ_eq_empty_iff.mpr ⟨fun i => Fin.elim0 i⟩
  have h0 : ((∑ i, ((rejectAll G P E₀).2.kidE i).card : ℕ) : ℝ) = 0 := by
    rw [hempty, Finset.sum_empty, Nat.cast_zero]
  rw [h0]
  have hm : (0 : ℝ) ≤ (E₀.card : ℝ) := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := Real.sqrt_nonneg _
  nlinarith

/-- 全拒策略的孩子保留性：没有孩子，空真。 -/
theorem rejectAll_pres :
    ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ∀ i : Fin ((rejectAll G P E₀).1),
        Adm G ((rejectAll G P E₀).2.kidV i) ((rejectAll G P E₀).2.kidE i) :=
  fun _ _ _ i => Fin.elim0 i

/-- **全拒策略的代价恰为 `k·|E₀|`**：每层只计一次 `k m`，没有孩子。 -/
theorem treeCost_rejectAll (k : ℕ) (P : Finset V) (E₀ : Finset E) :
    treeCost (rejectAll G) k P E₀ = k * E₀.card := by
  unfold treeCost
  cases h : E₀.card with
  | zero =>
      rw [costFN_zero, Nat.mul_zero]
  | succ n =>
      rw [costFN_succ, h]
      have hempty : (Finset.univ : Finset (Fin ((rejectAll G P E₀).1))) = ∅ :=
        Finset.univ_eq_empty_iff.mpr ⟨fun i => Fin.elim0 i⟩
      rw [hempty, Finset.sum_empty, Nat.add_zero]

/-- **非空真见证（策略层）**：`treeCost_linear_adm` 在全拒策略上成立——
`∃ c', ∀ P E₀, Adm P E₀ → k·|E₀| ≤ c'·|E₀|`。 -/
theorem rejectAll_linear (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E), Adm G P E₀ →
      ((treeCost (rejectAll G) k P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  Strategy.treeCost_linear_adm (rejectAll G) rejectAll_wf k hC
    (rejectAll_disp hC) rejectAll_pres

/-! ## 具体实例：两顶点、单边 -/

/-- 两顶点之间的单边（权 `0`）。 -/
noncomputable def G2 : WGraph (Fin 2) (Fin 1) where
  endpoints _ := (0, 1)
  weight _ := 0

/-- `G2` 的全顶点集在全部边上无孤立点：`v = 0` 取 `e = 0` 的源端，`v = 1` 取异端。 -/
theorem adm_G2 : Adm G2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 1)) := by
  intro v _
  refine ⟨0, Finset.mem_univ _, ?_⟩
  have hv : v = 0 ∨ v = 1 := by
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **数值见证**：在 `G2` 的真实 `Adm` 实例上，线性界给出 `k ≤ c'`（`|E₀| = 1`）。 -/
theorem rejectAll_linear_demo (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ c' : ℝ, 0 ≤ c' ∧ (k : ℝ) ≤ c' := by
  obtain ⟨c', hc, h⟩ := rejectAll_linear (G := G2) k hC
  refine ⟨c', hc, ?_⟩
  have hh := h Finset.univ Finset.univ adm_G2
  rw [treeCost_rejectAll] at hh
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_one, mul_one] at hh
  exact hh

end DLMST
