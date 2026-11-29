import DLMST.AugHproj
import DLMST.AugHlostSmall
import DLMST.ProjectRule

/-!
# 第 285 批：`hproj` 降为结构前提——「不支持 + 返回落在轮森林内」⟹ 增广史上投影

第 252／258／263 批的计数定理都以 `hproj`（逐边在**增广史**上的动作为 `project`）为前提。
本批把这个前提拆成两个**已在别处机检**的部件：

* `ProjectRule.pref_project_of_unsupp`：若边 `e` 在本轮**不被支持**，且两条辐条都关联、门户分离、
  重量不超过 `e`，则原史上 `e` 的动作是 `project`（不依赖任何历史自由度）；
* `AugHproj.pref_project_of_ret_sub_forest`：若更早轮的返回都落在 `e` 轮的**原森林**内，
  原史上的 `project` 在跨块增广史上保持不变。

合成后：

* `pref_project_augCross_of_unsupp`——逐边的 `hproj`（增广史版），前提是结构条件 + 返回包含；
* `augCross_hproj_of_unsupp`——逐边全称版；
* `card_U_le_number_bound_of_unsupp_small`——接 `AugHlostSmall` 的规模区，得到
  `|U| ≤ 10t²√(|E₀||P|) + 4|E₀|/t`，其中**不再出现** `hproj` 前提；
* `augCross_hproj_of_steps`／`card_U_le_number_bound_of_steps_small`——若 `PortalStep` 已带
  `proj` 字段，则只剩「返回 ⊆ 轮森林」这一条时序前提。

**诚实边界**：`¬ supported`、辐条的关联／门户分离／重量条件与「返回 ⊆ 轮森林」仍是逐边/逐轮的
**装配事实**（B1：哪条边在哪个状态被支持，来自真实子调用的产出）；本批只机检它们的**合成**
形态，不机检这些事实在论文调度中成立。`hE`／`hP`／规模条件与 B2 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **逐边 `hproj`（增广史版），由结构条件推出**。 -/
theorem pref_project_augCross_of_unsupp (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e) {e : E}
    (hsp : ∀ x, incident G x (R.history.spoke (R.sched e).1 (R.sched e).2 x))
    (hne : portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) ≠
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))
    (hwu : G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src e)) ≤ G.weight e)
    (hwv : G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst e)) ≤ G.weight e)
    (hnot : ¬ supported G R.roundData.F e)
    (hsub : ∀ q : Fin t × Fin t, roundIdx t q < roundIdx t (R.sched e) →
      retOf R D q ⊆ R.history.forest (R.sched e).1 (R.sched e).2) :
    (R.augCrossHist (G := G) (retOf R D)).pref e (R.sched e).1 (R.sched e).2 = Pref.project :=
  R.pref_project_of_ret_sub_forest (retOf R D) e
    (R.pref_project_of_unsupp hsp hne hwu hwv hnot) hsub

/-- **全称版**：上述逐边条件的统一写法。 -/
theorem augCross_hproj_of_unsupp (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hsp : ∀ e : E, ∀ x, incident G x (R.history.spoke (R.sched e).1 (R.sched e).2 x))
    (hne : ∀ e : E, portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) ≠
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))
    (hwu : ∀ e : E, G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src e)) ≤ G.weight e)
    (hwv : ∀ e : E, G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst e)) ≤ G.weight e)
    (hnot : ∀ e : E, ¬ supported G R.roundData.F e)
    (hsub : ∀ (e : E) (q : Fin t × Fin t), roundIdx t q < roundIdx t (R.sched e) →
      retOf R D q ⊆ R.history.forest (R.sched e).1 (R.sched e).2) :
    ∀ e : E, (R.augCrossHist (G := G) (retOf R D)).pref e (R.sched e).1 (R.sched e).2
      = Pref.project :=
  fun e => R.pref_project_augCross_of_unsupp D (hsp e) (hne e) (hwu e) (hwv e) (hnot e)
    (hsub e)

/-- **计数（结构条件 + 规模区）**：不再以 `hproj` 为前提。 -/
theorem card_U_le_number_bound_of_unsupp_small (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hsp : ∀ e : E, ∀ x, incident G x (R.history.spoke (R.sched e).1 (R.sched e).2 x))
    (hne : ∀ e : E, portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e) ≠
      portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))
    (hwu : ∀ e : E, G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src e)) ≤ G.weight e)
    (hwv : ∀ e : E, G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst e)) ≤ G.weight e)
    (hnot : ∀ e : E, ¬ supported G R.roundData.F e)
    (hsub : ∀ (e : E) (q : Fin t × Fin t), roundIdx t q < roundIdx t (R.sched e) →
      retOf R D q ⊆ R.history.forest (R.sched e).1 (R.sched e).2)
    (ht : 0 < t) (hsmall : E₀.card ≤ t ^ 4 * P.card) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  R.card_U_le_number_bound_of_maxSteps_small D
    (R.augCross_hproj_of_unsupp D hsp hne hwu hwv hnot hsub) ht hsmall

/-- **`PortalStep` 已带 `proj` 时**：增广史 `hproj` 只需「返回 ⊆ 轮森林」。 -/
theorem augCross_hproj_of_steps (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hsub : ∀ (e : E) (q : Fin t × Fin t), roundIdx t q < roundIdx t (R.sched e) →
      retOf R D q ⊆ R.history.forest (R.sched e).1 (R.sched e).2) :
    ∀ e : E, (R.augCrossHist (G := G) (retOf R D)).pref e (R.sched e).1 (R.sched e).2
      = Pref.project :=
  fun e => R.pref_project_of_ret_sub_forest (retOf R D) e (D e).proj (hsub e)

/-- **计数（`PortalStep` + 返回包含 + 规模区）**。 -/
theorem card_U_le_number_bound_of_steps_small (R : DriverCall G P E₀ t)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hsub : ∀ (e : E) (q : Fin t × Fin t), roundIdx t q < roundIdx t (R.sched e) →
      retOf R D q ⊆ R.history.forest (R.sched e).1 (R.sched e).2)
    (ht : 0 < t) (hsmall : E₀.card ≤ t ^ 4 * P.card) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  R.card_U_le_number_bound_of_maxSteps_small D
    (R.augCross_hproj_of_steps D hsub) ht hsmall

end DriverCall

end DLMST