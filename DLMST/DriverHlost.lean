import DLMST.FindSplit
import DLMST.HlostOpt

/-!
# 第四百七十四批：`hlost` 从表面消去——驱动史合法 + 调度取 Lemma 3.11 的 ρ*

第四百七十三批把 Lemma 3.10／3.11 做成 `Option` 层（`LegalOpt`、`exists_good_scheduleOpt`，无
`[Nonempty E]`）。本批把它焊到驱动表面：

* `historyOpt_legalOpt` —— `blockBatch R` 的 `Option` 史在所有 `hB : B ⊆ E₀` 的驱动上**合法**
  （辐条：`cumSpoke` 的 `some` 经 `mem_cumSet`／`spokeOfOpt_mem`／`selAt ⊆ Bv` 落进批次 ⊆ `E₀`；
  森林：`forestUpTo ⊆ roundData.F ⊆ E₀` 且两端在 `P`，`≤ |P|−1`）；
* `goodSchedOf`／`goodSchedOf_spec` —— 从 `exists_good_scheduleOpt` 取出对所有合法史同时好的
  调度 ρ*（论文 Lemma 3.11 的「与执行无关地选 ρ*」）；
* `withSched`／`withSched_schedOpt` —— 只替换驱动槽位为 `roundIdx ∘ ρ*` 的驱动，其
  `schedOpt` **定义上**等于 ρ*（`Equiv.symm_apply_apply`）；
* `hlost_blockBatch_sched` —— `R.schedOpt = goodSchedOf R ht` 时，`hlost` 的不等式**成定理**
  （`P.card = 0` 时 `E₀ = ∅`、`lostOn = 0` 平凡；否则 `historyOpt_legalOpt` + `goodSchedOf_spec`）；
* `hlost_blockBatch_withSched` —— 直接把 `withSched R ρ*` 代入，无需任何额外假设；
* `theorem_4_1_driver_ownP_blockSplitCum_sched` —— Theorem 4.1 的合流表面，`hlost` 换成
  `hsched : ∀ P E₀, (DL P E₀).schedOpt = goodSchedOf (DL P E₀) (htOf P E₀)`
  （「调度取 ρ*」这一算法侧选择），其余表面不变。

**边界（诚实）**：`hsched` 是**对驱动的选择**（论文在算法 1 初始化时选 ρ*），不是分析结论；
`hmono`（调度与权序相容）与 `evidenceOn_of_good_schedule` 的 `hsupply` 一样属建模层的额外假设，
本批不消去；义务 4 不动。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-! ## 1. 驱动史在实例上合法 -/

/-- **驱动史合法**（`LegalOpt` 版）：批次 ⊆ `E₀` 且 `P` 非空时，`blockBatch R` 的 `Option` 史满足
Lemma 3.10 的合法性前提。 -/
theorem historyOpt_legalOpt (R : DriverLite G P E₀ t)
    (hB : ∀ b i, R.B b i ⊆ E₀) (hP0 : 0 < P.card) :
    LegalOpt (G := G) P E₀ R.historyOpt := by
  refine ⟨R.historyOpt_consistent, ?_, ?_⟩
  · intro b i v
    show cumSpoke (G := G) R.B (fun e => e ∉ R.roundData.F) R.quota b v = none ∨
      ∃ e ∈ E₀, cumSpoke (G := G) R.B (fun e => e ∉ R.roundData.F) R.quota b v = some e ∧
        incident G v e
    rcases hcs : cumSpoke (G := G) R.B (fun e => e ∉ R.roundData.F) R.quota b v with _ | g
    · exact Or.inl rfl
    · obtain ⟨p, -, hp⟩ := mem_cumSet.mp (cumSpoke_mem hcs)
      have hsel : g ∈ selAt G (R.B p.1 p.2) (fun e => e ∉ R.roundData.F) R.quota v :=
        spokeOfOpt_mem (G := G) hp
      have hbv : g ∈ Bv G v (R.B p.1 p.2) :=
        (batchSpec_selAt G (R.B p.1 p.2) (fun e => e ∉ R.roundData.F) R.quota).sel_sub v hsel
      exact Or.inr ⟨g, hB p.1 p.2 (mem_Bv.mp hbv).1, rfl, cumSpoke_incident hcs⟩
  · intro b i
    have hsub : R.historyOpt.forest b i ⊆ R.roundData.F := forestUpTo_sub R.roundData (b, i)
    refine ⟨hsub.trans R.roundData_F_sub, ?_⟩
    exact card_le_card_sub_one_of_isForest_of_ends (R.historyOpt_isForest b i)
      (fun e he => R.hends e (R.roundData_F_sub (hsub he))) hP0

/-! ## 2. ρ* 与换调度的驱动 -/

/-- **Lemma 3.11 选出的调度**：对所有合法 `Option` 史同时好的 ρ*（论文的「与执行无关」）。 -/
noncomputable def goodSchedOf (R : DriverLite G P E₀ t) (ht : 2 ≤ t) : Sched E t :=
  Classical.choose (exists_good_scheduleOpt (G := G) P E₀ R.hends ht)

/-- ρ* 的规格：对一切合法史，`lostOn` 被论文的界控制。 -/
theorem goodSchedOf_spec (R : DriverLite G P E₀ t) (ht : 2 ≤ t) :
    ∀ H : HistoryOpt V E t, LegalOpt (G := G) P E₀ H →
      (H.lostOn E₀ (goodSchedOf R ht) : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ) :=
  Classical.choose_spec (exists_good_scheduleOpt (G := G) P E₀ R.hends ht)

/-- **换调度的驱动**：只把槽位改成 `roundIdx ∘ ρ`，其余字段照抄。 -/
noncomputable def withSched (R : DriverLite G P E₀ t) (ρ : Sched E t) :
    DriverLite G P E₀ t where
  slot := fun e => roundIdx t (ρ e)
  Pp := R.Pp
  hP' := R.hP'
  hbudget := R.hbudget
  hends := R.hends
  B := R.B
  quota := R.quota
  hquota := R.hquota

/-- 换调度的驱动，其 `schedOpt` **就是** ρ。 -/
theorem withSched_schedOpt (R : DriverLite G P E₀ t) (ρ : Sched E t) :
    (withSched R ρ).schedOpt = ρ := by
  funext e
  exact Equiv.symm_apply_apply (roundIdx t) (ρ e)

/-- `goodSchedOf` 对换调度的驱动不敏感（`hends` 相同，定义相等）。 -/
theorem goodSchedOf_withSched (R : DriverLite G P E₀ t) (ρ : Sched E t) (ht : 2 ≤ t) :
    goodSchedOf (withSched R ρ) ht = goodSchedOf R ht := rfl

/-! ## 3. `hlost` 成定理 -/

/-- **`hlost`（`P.card = 0` 也覆盖）**：驱动的调度取 ρ* 时，块批次史的 `lostOn` 满足 §3.6 的数。 -/
theorem hlost_blockBatch_sched (R : DriverLite G P E₀ t) (ht : 2 ≤ t)
    (hρ : R.schedOpt = goodSchedOf R ht) :
    ((blockBatch R).historyOpt.lostOn E₀ (blockBatch R).schedOpt : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ) := by
  rcases Nat.eq_zero_or_pos P.card with hP | hP0
  · have hPempty : P = ∅ := Finset.card_eq_zero.mp hP
    have hE₀ : E₀ = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr (fun e he => ?_)
      have h := (R.hends e he).1
      rw [hPempty] at h
      exact Finset.notMem_empty _ h
    have hlost : (blockBatch R).historyOpt.lostOn E₀ (blockBatch R).schedOpt = 0 := by
      simp [HistoryOpt.lostOn, hE₀]
    rw [hlost, Nat.cast_zero, zero_mul]
    have hs : ((E₀.card : ℝ) * (P.card : ℝ)) = 0 := by
      rw [hE₀, hPempty]
      simp
    have h1 : (0 : ℝ) ≤ (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
        Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
      rw [hs, Real.sqrt_zero, mul_zero]
    have h2 : (0 : ℝ) ≤ 2 * (E₀.card : ℝ) / (t : ℝ) := by
      rw [hE₀]
      simp
    linarith
  · have hB : ∀ b i, (blockBatch R).B b i ⊆ E₀ := fun b i => Finset.filter_subset _ _
    have hleg := historyOpt_legalOpt (blockBatch R) hB hP0
    have hs : (blockBatch R).schedOpt = goodSchedOf (blockBatch R) ht := by
      rw [blockBatch_schedOpt]
      exact hρ
    have hspec := goodSchedOf_spec (blockBatch R) ht (blockBatch R).historyOpt hleg
    simpa only [hs] using hspec

/-- **`hlost` 的最干净形式**：`withSched R ρ*` 的块批次史直接满足 §3.6 的数，无任何附加假设。 -/
theorem hlost_blockBatch_withSched (R : DriverLite G P E₀ t) (ht : 2 ≤ t) :
    ((blockBatch (withSched R (goodSchedOf R ht))).historyOpt.lostOn E₀
        (blockBatch (withSched R (goodSchedOf R ht))).schedOpt : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ) := by
  refine hlost_blockBatch_sched (withSched R (goodSchedOf R ht)) ht ?_
  rw [withSched_schedOpt]
  exact goodSchedOf_withSched R (goodSchedOf R ht) ht

end DriverLite

/-! ## 4. Theorem 4.1 表面：`hlost` → `hsched` -/

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（`hlost` 换成调度选择）**：表面不再有 `hlost`，换为
`hsched : 每个调用的调度恰是 ρ*`——论文算法 1 初始化时的调度选择。 -/
theorem theorem_4_1_driver_ownP_blockSplitCum_sched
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
  theorem_4_1_driver_ownP_blockSplitCum (G := G) DL
    (fun P E₀ => hlost_blockBatch_sched (DL P E₀) (htOf P E₀) (hsched P E₀))
    hw hmono F₁ hnext S es hmsf hSB hlift hliftmem htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

/-! ## 5. 非空实例：`Fin 1` 顶点、`Fin 1` 边、`t = 2` -/

namespace DriverLite

/-- 演示驱动：单顶点单环图、`t = 2`、批次取全图。 -/
noncomputable def demoLite : DriverLite (G := Gloop) (Finset.univ) (Finset.univ) 2 where
  slot := fun _ => 0
  Pp := ∅
  hP' := Finset.empty_subset _
  hbudget := by simp
  hends := fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  B := fun _ _ => Finset.univ
  quota := 1
  hquota := le_rfl

/-- 演示：换调度驱动的 `schedOpt` 就是 ρ*。 -/
theorem demo_withSched_schedOpt :
    (demoLite.withSched (goodSchedOf demoLite (by norm_num))).schedOpt =
      goodSchedOf demoLite (by norm_num) :=
  withSched_schedOpt _ _

/-- 演示：`hlost` 在演示驱动上直接是定理（无任何数值假设）。 -/
theorem demo_hlost :
    ((blockBatch (demoLite.withSched (goodSchedOf demoLite (by norm_num)))).historyOpt.lostOn
        (Finset.univ : Finset (Fin 1))
        (blockBatch (demoLite.withSched (goodSchedOf demoLite (by norm_num)))).schedOpt : ℝ) *
        Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * ((2 : ℕ) : ℝ) ^ 2 *
          Real.sqrt (((Finset.univ : Finset (Fin 1)).card : ℝ) *
            ((Finset.univ : Finset (Fin 1)).card : ℝ)) +
        2 * ((Finset.univ : Finset (Fin 1)).card : ℝ) / ((2 : ℕ) : ℝ) :=
  hlost_blockBatch_withSched demoLite (by norm_num)

end DriverLite

end DLMST
