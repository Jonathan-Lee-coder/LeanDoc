import DLMST.AugHlostSmall

/-!
# 第 264 批：`hlost` 的损失率充分条件——与规模条件互补

第 263 批的规模条件解决「`|E₀|` 相对 `t⁴|P|` 小」的参数区。本批补另一头：**损失边数本身不大**时也无条件成立。

* `hB_of_lostOn_scaled`：若 `L ≤ t²·ℓ` 且 `ℓ·log 2 ≤ (2√2+4)·√(mn)`，则
  `L·log 2 ≤ (2√2+4)·t²·√(mn) + 2m/t`——逐轮平均损失 `ℓ` 被 `√(mn)` 的预算吸收。
* `hB_of_lostOn_le_sq`：`ℓ = 1` 的特例；`ℓ·log 2 ≤ C√(mn)` 由 `|E₀|, |P| ≥ 1` 自动
  （`log 2 ≤ 1 ≤ C ≤ C√(mn)`）。
* `augCrossHist_hlost_of_lostOn_le`：`lostOn ≤ t²` 时任意返回表的跨块增广史满足 `hlost`。
* `card_U_le_number_bound_of_maxSteps_few`：计数定理只剩 `hproj` + `lostOn ≤ t²`。
* `augCrossHist_hlost_small_or_few`／`card_U_le_number_bound_of_maxSteps_small_or_few`：
  规模条件与损失率条件**任一**成立即可。

**诚实边界**：仍是充分条件族（论文的 `lostOn` 界是 Lemma 3.11 的统计结论，本库未证）；
`lostOn ≤ t²` 是否对论文调度成立**未**机检；两条条件互不包含（`|E₀|` 大而损失小，或反之）。
B1 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **逐轮损失预算**：`L ≤ t²·ℓ` 且 `ℓ·log 2` 被 `(2√2+4)√(mn)` 吸收 ⟹ `hlost` 的数值前提。 -/
theorem hB_of_lostOn_scaled (L ℓ m n : ℝ) (hm : 0 ≤ m) {t : ℕ}
    (hl : L ≤ (t : ℝ) ^ 2 * ℓ)
    (hlC : ℓ * Real.log 2 ≤ (2 * Real.sqrt 2 + 4) * Real.sqrt (m * n)) :
    L * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt (m * n) + 2 * m / (t : ℝ) := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hstep1 : L * Real.log 2 ≤ ((t : ℝ) ^ 2 * ℓ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hl hlog
  have hstep2 : ((t : ℝ) ^ 2 * ℓ) * Real.log 2
      = (t : ℝ) ^ 2 * (ℓ * Real.log 2) := by ring
  have hstep3 : (t : ℝ) ^ 2 * (ℓ * Real.log 2)
      ≤ (t : ℝ) ^ 2 * ((2 * Real.sqrt 2 + 4) * Real.sqrt (m * n)) :=
    mul_le_mul_of_nonneg_left hlC (by positivity)
  have h2 : 0 ≤ 2 * m / (t : ℝ) := div_nonneg (by positivity) (Nat.cast_nonneg t)
  calc L * Real.log 2 ≤ ((t : ℝ) ^ 2 * ℓ) * Real.log 2 := hstep1
    _ = (t : ℝ) ^ 2 * (ℓ * Real.log 2) := hstep2
    _ ≤ (t : ℝ) ^ 2 * ((2 * Real.sqrt 2 + 4) * Real.sqrt (m * n)) := hstep3
    _ = (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt (m * n) := by ring
    _ ≤ (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt (m * n) + 2 * m / (t : ℝ) :=
        le_add_of_nonneg_right h2

/-- **`ℓ = 1` 的预算自动满足**：`|E₀|, |P| ≥ 1` 时 `log 2 ≤ (2√2+4)·√(mn)`。 -/
theorem log_two_le_scale_sqrt (m n : ℝ) (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) :
    Real.log 2 ≤ (2 * Real.sqrt 2 + 4) * Real.sqrt (m * n) := by
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_two_lt_d9
    linarith
  have hC : (1 : ℝ) ≤ 2 * Real.sqrt 2 + 4 := by
    have := Real.sqrt_nonneg 2
    nlinarith
  have hmn : (1 : ℝ) ≤ m * n := one_le_mul_of_one_le_of_one_le hm1 hn1
  have hs : (1 : ℝ) ≤ Real.sqrt (m * n) := Real.one_le_sqrt.mpr hmn
  have hCs : 2 * Real.sqrt 2 + 4 ≤ (2 * Real.sqrt 2 + 4) * Real.sqrt (m * n) := by
    calc 2 * Real.sqrt 2 + 4 = (2 * Real.sqrt 2 + 4) * 1 := (mul_one _).symm
      _ ≤ (2 * Real.sqrt 2 + 4) * Real.sqrt (m * n) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
  linarith

/-- **损失率条件**：`lostOn ≤ t²`（每轮平均至多一条损失边）时 `hlost` 的数值前提。 -/
theorem hB_of_lostOn_le_sq (L m n : ℝ) (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) {t : ℕ}
    (hl : L ≤ (t : ℝ) ^ 2) :
    L * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt (m * n) + 2 * m / (t : ℝ) :=
  hB_of_lostOn_scaled L 1 m n (by positivity) (by simpa using hl)
    (by simpa using log_two_le_scale_sqrt m n hm1 hn1)

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **`lostOn ≤ t²` 时 `hlost` 自动成立**（任意返回表）。 -/
theorem augCrossHist_hlost_of_lostOn_le (R : DriverCall G P E₀ t)
    (Ret : Fin t × Fin t → Finset E)
    (hE : 1 ≤ E₀.card) (hP : 1 ≤ P.card)
    (hl : ((R.augCrossHist (G := G) Ret).lostOn E₀ R.sched : ℝ) ≤ (t : ℝ) ^ 2) :
    ((R.augCrossHist (G := G) Ret).lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ) :=
  hB_of_lostOn_le_sq _ _ _ (by exact_mod_cast hE) (by exact_mod_cast hP) hl

/-- **损失率区间的计数**：只剩 `hproj` 与 `lostOn ≤ t²`。 -/
theorem card_U_le_number_bound_of_maxSteps_few (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hproj : ∀ e : E, (R.augCrossHist (G := G) (retOf R D)).pref e (R.sched e).1 (R.sched e).2
      = Pref.project)
    (ht : 0 < t) (hE : 1 ≤ E₀.card) (hP : 1 ≤ P.card)
    (hl : ((R.augCrossHist (G := G) (retOf R D)).lostOn E₀ R.sched : ℝ) ≤ (t : ℝ) ^ 2) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  R.card_U_le_number_bound_of_maxSteps D hproj ht
    (R.augCrossHist_hlost_of_lostOn_le (retOf R D) hE hP hl)

/-- **两区并集**：规模条件或损失率条件任一成立，`hlost` 成立。 -/
theorem augCrossHist_hlost_small_or_few (R : DriverCall G P E₀ t)
    (Ret : Fin t × Fin t → Finset E) (hE : 1 ≤ E₀.card) (hP : 1 ≤ P.card)
    (h : E₀.card ≤ t ^ 4 * P.card ∨
      ((R.augCrossHist (G := G) Ret).lostOn E₀ R.sched : ℝ) ≤ (t : ℝ) ^ 2) :
    ((R.augCrossHist (G := G) Ret).lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ) := by
  rcases h with h | h
  · exact augCrossHist_hlost_of_small R Ret h
  · exact augCrossHist_hlost_of_lostOn_le R Ret hE hP h

/-- **两区并集的计数**。 -/
theorem card_U_le_number_bound_of_maxSteps_small_or_few (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hproj : ∀ e : E, (R.augCrossHist (G := G) (retOf R D)).pref e (R.sched e).1 (R.sched e).2
      = Pref.project)
    (ht : 0 < t) (hE : 1 ≤ E₀.card) (hP : 1 ≤ P.card)
    (h : E₀.card ≤ t ^ 4 * P.card ∨
      ((R.augCrossHist (G := G) (retOf R D)).lostOn E₀ R.sched : ℝ) ≤ (t : ℝ) ^ 2) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  R.card_U_le_number_bound_of_maxSteps D hproj ht
    (R.augCrossHist_hlost_small_or_few (retOf R D) hE hP h)

end DriverCall

end DLMST