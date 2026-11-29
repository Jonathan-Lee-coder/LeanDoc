import DLMST.AugHlostFew

/-!
# 第 286 批：`hlost` 的第三种充分条件——调度负载（每轮纤维 ≤ ℓ）

第 262–264 批的充分条件来自「`lostOn` 的平凡界 `≤ |E₀|`」与「损失率 `≤ t²`」。本批给出
**调度侧**的结构条件：若每条轮次分到的实例边数不超过 `ℓ`，则 `lostOn ≤ t²·ℓ`，从而只要
`ℓ·log 2` 被 `(2√2+4)√(|E₀||P|)` 吸收，`hlost` 就成立。

* `lostOn_eq_sum_fiber`：把 `lostOn` 精确分解为逐轮纤维（并与「坏」取交）；
* `lostOn_le_fiber_sum`：丢掉「坏」这一层，`lostOn ≤ Σ_r |{e ∈ E₀ | ρ e = r}|`；
* `lostOn_le_rounds_mul_fiber`：每轮纤维 ≤ ℓ ⟹ `lostOn ≤ t²·ℓ`；
* `lostOn_le_rounds_mul_fiber_real`：实数版；
* `augCrossHist_hlost_of_fiber`／`card_U_le_number_bound_of_maxSteps_fiber`：驱动层与计数；
* `card_U_le_number_bound_of_maxSteps_fiber_one`：`ℓ = 1` 时预算自动（`|E₀|,|P| ≥ 1`）。

**诚实边界**：纤维负载 `≤ ℓ` 是**调度**的结构条件（随机调度的期望负载 `≈ |E₀|/t²`，集中性
未机检）；与 263 的规模条件互不包含（负载均匀但 `|E₀|` 大时本条件可用）。`hproj`、B1、B2 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

namespace History

/-- **`lostOn` 的逐轮纤维分解**：`lostOn = Σ_r |{e ∈ E₀ | ρ e = r ∧ 坏(e, r)}|`。 -/
theorem lostOn_eq_sum_fiber (H : History V E t) (E₀ : Finset E) (ρ : Sched E t) :
    H.lostOn E₀ ρ =
      ∑ r : Fin t × Fin t, (E₀.filter fun e => ρ e = r ∧ H.badFor e r).card := by
  unfold lostOn
  rw [Finset.card_eq_sum_card_fiberwise (s := E₀.filter (fun e => H.badFor e (ρ e)))
    (t := (Finset.univ : Finset (Fin t × Fin t))) (f := ρ) (fun e _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨he, hb⟩, hρ⟩
    exact ⟨he, hρ, by rwa [hρ] at hb⟩
  · rintro ⟨he, hρ, hb⟩
    exact ⟨⟨he, by rw [hρ]; exact hb⟩, hρ⟩

/-- **丢掉「坏」这一层**：`lostOn ≤ Σ_r |{e ∈ E₀ | ρ e = r}|`。 -/
theorem lostOn_le_fiber_sum (H : History V E t) (E₀ : Finset E) (ρ : Sched E t) :
    H.lostOn E₀ ρ ≤ ∑ r : Fin t × Fin t, (E₀.filter fun e => ρ e = r).card := by
  rw [lostOn_eq_sum_fiber]
  refine Finset.sum_le_sum fun r _ => ?_
  refine Finset.card_le_card (fun e he => ?_)
  simp only [Finset.mem_filter] at he ⊢
  exact ⟨he.1, he.2.1⟩

/-- **负载条件**：每轮纤维 ≤ ℓ ⟹ `lostOn ≤ t²·ℓ`。 -/
theorem lostOn_le_rounds_mul_fiber (H : History V E t) (E₀ : Finset E) (ρ : Sched E t)
    {ℓ : ℕ} (hfiber : ∀ r : Fin t × Fin t, (E₀.filter fun e => ρ e = r).card ≤ ℓ) :
    H.lostOn E₀ ρ ≤ t ^ 2 * ℓ := by
  refine (lostOn_le_fiber_sum H E₀ ρ).trans ?_
  calc (∑ r : Fin t × Fin t, (E₀.filter fun e => ρ e = r).card)
      ≤ ∑ _r : Fin t × Fin t, ℓ := Finset.sum_le_sum fun r _ => hfiber r
    _ = t ^ 2 * ℓ := by
        have h1 : (∑ _r : Fin t × Fin t, ℓ) =
            (Finset.univ : Finset (Fin t × Fin t)).card * ℓ :=
          Finset.sum_const_nat (fun _ _ => rfl)
        rw [h1, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_two]

/-- **负载条件的实数版**。 -/
theorem lostOn_le_rounds_mul_fiber_real (H : History V E t) (E₀ : Finset E) (ρ : Sched E t)
    {ℓ : ℕ} (hfiber : ∀ r : Fin t × Fin t, (E₀.filter fun e => ρ e = r).card ≤ ℓ) :
    (H.lostOn E₀ ρ : ℝ) ≤ (t : ℝ) ^ 2 * (ℓ : ℝ) := by
  have h := lostOn_le_rounds_mul_fiber H E₀ ρ hfiber
  have h' : ((H.lostOn E₀ ρ : ℕ) : ℝ) ≤ ((t ^ 2 * ℓ : ℕ) : ℝ) := by exact_mod_cast h
  simpa [Nat.cast_mul, Nat.cast_pow] using h'

end History

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **负载条件给出 `hlost`**（任意返回表）。 -/
theorem augCrossHist_hlost_of_fiber (R : DriverCall G P E₀ t)
    (Ret : Fin t × Fin t → Finset E) {ℓ : ℕ}
    (hfiber : ∀ r : Fin t × Fin t, (E₀.filter fun e => R.sched e = r).card ≤ ℓ)
    (hlℓ : (ℓ : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) :
    ((R.augCrossHist (G := G) Ret).lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ) :=
  hB_of_lostOn_scaled _ (ℓ : ℝ) (E₀.card : ℝ) (P.card : ℝ) (Nat.cast_nonneg _)
    (History.lostOn_le_rounds_mul_fiber_real _ E₀ R.sched hfiber) hlℓ

/-- **负载区的计数**：只剩 `hproj` 与逐轮纤维负载。 -/
theorem card_U_le_number_bound_of_maxSteps_fiber (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hproj : ∀ e : E, (R.augCrossHist (G := G) (retOf R D)).pref e (R.sched e).1 (R.sched e).2
      = Pref.project)
    (ht : 0 < t) {ℓ : ℕ}
    (hfiber : ∀ r : Fin t × Fin t, (E₀.filter fun e => R.sched e = r).card ≤ ℓ)
    (hlℓ : (ℓ : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  R.card_U_le_number_bound_of_maxSteps D hproj ht
    (R.augCrossHist_hlost_of_fiber (retOf R D) hfiber hlℓ)

/-- **`ℓ = 1` 的计数**：每轮至多分到一条实例边时预算自动满足。 -/
theorem card_U_le_number_bound_of_maxSteps_fiber_one (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hproj : ∀ e : E, (R.augCrossHist (G := G) (retOf R D)).pref e (R.sched e).1 (R.sched e).2
      = Pref.project)
    (ht : 0 < t) (hE : 1 ≤ E₀.card) (hP : 1 ≤ P.card)
    (hfiber : ∀ r : Fin t × Fin t, (E₀.filter fun e => R.sched e = r).card ≤ 1) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  R.card_U_le_number_bound_of_maxSteps_fiber D hproj ht hfiber
    (by
      have h1 := log_two_le_scale_sqrt (E₀.card : ℝ) (P.card : ℝ)
        (by exact_mod_cast hE) (by exact_mod_cast hP)
      simpa using h1)

end DriverCall

end DLMST