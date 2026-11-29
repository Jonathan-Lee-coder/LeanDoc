import DLMST.EstHproj
import DLMST.AugHlostFiber

/-!
# 第 287 批：§3.6 计数定理只剩结构前提与调度负载——`hproj` 与 `hlost` 同时消去

第 285 批把 `hproj` 换成「不支持 + 辐条结构 + 返回 ⊆ 轮森林」，第 286 批把 `hlost` 换成
「逐轮纤维负载 ≤ ℓ + 预算」。本批把两者合在一条计数定理里：

* `card_U_le_number_bound_of_unsupp_fiber`：前提 = 逐边的「不支持」与辐条结构、逐边逐轮的
  「更早返回 ⊆ 该轮原森林」、`0 < t`、逐轮纤维负载与预算；结论 =
  `|U| ≤ 10t²√(|E₀||P|) + 4|E₀|/t`；
* `card_U_le_number_bound_of_steps_fiber`：若 `PortalStep` 已带 `proj`，则连「不支持」也省去；
* `card_U_le_number_bound_of_unsupp_fiber_one`：负载 `ℓ = 1` 时预算自动。

**诚实边界**：剩下的是**结构/调度事实**：每条边是否被最终森林支持（B1：来自真实子调用产出）、
辐条的关联／门户分离／重量（Claim 3.5 与 Lemma 3.2 的状态事实）、返回包含（时序装配）、
与负载 `ℓ`（调度）；「这些事实对论文调度成立」未机检。B1／B2 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **结构条件 + 调度负载的计数**（无 `hproj`、无 `hlost` 前提）。 -/
theorem card_U_le_number_bound_of_unsupp_fiber (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hsp : ∀ e : E, ∀ x, incident G x (R.history.spoke (R.sched e).1 (R.sched e).2 x))
    (hne : ∀ e : E, portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) ≠
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))
    (hwu : ∀ e : E, G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src e)) ≤ G.weight e)
    (hwv : ∀ e : E, G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst e)) ≤ G.weight e)
    (hnot : ∀ e : E, ¬ supported G R.roundData.F e)
    (hsub : ∀ (e : E) (q : Fin t × Fin t), roundIdx t q < roundIdx t (R.sched e) →
      retOf R D q ⊆ R.history.forest (R.sched e).1 (R.sched e).2)
    (ht : 0 < t) {ℓ : ℕ}
    (hfiber : ∀ r : Fin t × Fin t, (E₀.filter fun e => R.sched e = r).card ≤ ℓ)
    (hlℓ : (ℓ : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  R.card_U_le_number_bound_of_maxSteps_fiber D
    (R.augCross_hproj_of_unsupp D hsp hne hwu hwv hnot hsub) ht hfiber hlℓ

/-- **`PortalStep` 带 `proj` 时的计数**：只剩返回包含与负载。 -/
theorem card_U_le_number_bound_of_steps_fiber (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hsub : ∀ (e : E) (q : Fin t × Fin t), roundIdx t q < roundIdx t (R.sched e) →
      retOf R D q ⊆ R.history.forest (R.sched e).1 (R.sched e).2)
    (ht : 0 < t) {ℓ : ℕ}
    (hfiber : ∀ r : Fin t × Fin t, (E₀.filter fun e => R.sched e = r).card ≤ ℓ)
    (hlℓ : (ℓ : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  R.card_U_le_number_bound_of_maxSteps_fiber D
    (R.augCross_hproj_of_steps D hsub) ht hfiber hlℓ

/-- **负载 `ℓ = 1` 的结构版**：每轮至多一条实例边时预算自动。 -/
theorem card_U_le_number_bound_of_unsupp_fiber_one (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hsp : ∀ e : E, ∀ x, incident G x (R.history.spoke (R.sched e).1 (R.sched e).2 x))
    (hne : ∀ e : E, portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) ≠
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))
    (hwu : ∀ e : E, G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src e)) ≤ G.weight e)
    (hwv : ∀ e : E, G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst e)) ≤ G.weight e)
    (hnot : ∀ e : E, ¬ supported G R.roundData.F e)
    (hsub : ∀ (e : E) (q : Fin t × Fin t), roundIdx t q < roundIdx t (R.sched e) →
      retOf R D q ⊆ R.history.forest (R.sched e).1 (R.sched e).2)
    (ht : 0 < t) (hE : 1 ≤ E₀.card) (hP : 1 ≤ P.card)
    (hfiber : ∀ r : Fin t × Fin t, (E₀.filter fun e => R.sched e = r).card ≤ 1) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  R.card_U_le_number_bound_of_maxSteps_fiber D
    (R.augCross_hproj_of_unsupp D hsp hne hwu hwv hnot hsub) ht hfiber
    (by
      have h1 := log_two_le_scale_sqrt (E₀.card : ℝ) (P.card : ℝ)
        (by exact_mod_cast hE) (by exact_mod_cast hP)
      simpa using h1)

end DriverCall

end DLMST