import DLMST.EstErr2

/-!
# 第 283 批：非空性见证——真值估计使 §3.5 的一致性前提成立且误估为 0

第 275–282 批的主定理都以「估计与回答一致」为前提。本批证明这不是空前提：

* `misCount_truth`：取逐轮估计为真值 `fun x => H.pref x.1 r.1 r.2`，则每轮的误估集为空，
  `misCount = 0`（`simp`：谓词是 `a ≠ a`）；
* `misSet_truth`：同一估计下全局误估集为空；
* `section35_witness`：真值估计逐轮属于几何族（`truth_mem_geomFamily`）且与真值一致（`rfl`），
  误估数为 0——所以 `section35_plan` 的三条前提可同时满足；
* **`error_count_le_of_plan_truth`**：把第 282 批的组装定理用在真值估计上：存在调度 `ρ`，
  使任何 `U ≤ H.lost ρ` 的保留集大小满足 `U ≤ 10t²√(|E|·|V|) + 4|E|/t`。

这条见证说明整条 §3.4+§3.5 装配在语义上不自相矛盾：理想（全知）估计满足一切前提，且第二类错误为零。

**诚实边界**：真值估计在算法里不可得（要全知）；本批只证前提可满足性（非空性），不提供算法。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-- **真值估计的误估数为 0**。 -/
theorem misCount_truth (H : History V E t) (slot : E → Fin t × Fin t) :
    misCount H slot (fun r x => H.pref x.1 r.1 r.2) = 0 := by
  simp [misCount]

/-- **真值估计的全局误估集为空**。 -/
theorem misSet_truth (H : History V E t) (slot : E → Fin t × Fin t) :
    misSet H slot (fun r x => H.pref x.1 r.1 r.2) = ∅ := by
  simp [misSet, estOf]

/-- **非空性见证**：逐轮真值估计属于几何族、与真值一致，误估数为 0。 -/
theorem section35_witness (H : History V E t) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (H.spoke b i) (H.forest b i) ≃
      Fin (Fintype.card (Ground G (H.spoke b i) (H.forest b i))))
    (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g) :
    ∃ c : ∀ r : Fin t × Fin t, {e : E // slot e = r} → Pref,
      (∀ r, c r ∈ geomFamily (G := G) H slot eN r) ∧
      misCount H slot c = 0 :=
  ⟨fun r x => H.pref x.1 r.1 r.2,
    fun r => truth_mem_geomFamily H slot eN r hcons hF hFsp,
    misCount_truth H slot⟩

/-- **整链非空性**：真值估计下，`error_count_le_of_plan` 的结论对任何 `U ≤ H.lost ρ` 成立。 -/
theorem error_count_le_of_plan_truth {e₀ : E} (H : History V E t) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (H.spoke b i) (H.forest b i) ≃
      Fin (Fintype.card (Ground G (H.spoke b i) (H.forest b i))))
    (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g)
    (ht : 2 ≤ t)
    {Hs : Finset (History V E t)} (hH : H ∈ Hs)
    (hleg : ∀ H' ∈ Hs, Legal (G := G) e₀ (Fintype.card V) H') (hpos : 0 < Hs.card) :
    ∃ ρ : Sched E t, ∀ U : ℝ, U ≤ (H.lost ρ : ℝ) →
        U ≤ 10 * (t : ℝ) ^ 2 *
              Real.sqrt ((Fintype.card E : ℝ) * (Fintype.card V : ℝ)) +
            4 * (Fintype.card E : ℝ) / (t : ℝ) := by
  obtain ⟨S, ρ, -, -, hprop⟩ := error_count_le_of_plan H slot eN hcons hF hFsp ht hH hleg hpos
  refine ⟨ρ, fun U hU => ?_⟩
  refine hprop (fun r x => H.pref x.1 r.1 r.2) U
    (fun r => truth_mem_geomFamily H slot eN r hcons hF hFsp)
    (fun r x _ => rfl) ?_
  have h0 : (misCount H slot (fun r x => H.pref x.1 r.1 r.2) : ℝ) = 0 := by
    rw [misCount_truth]
    norm_num
  linarith

end DLMST