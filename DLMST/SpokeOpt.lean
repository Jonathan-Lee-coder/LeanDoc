import DLMST.Rounds
import DLMST.DriverLite

/-!
# 第三百四十六批：辐条缺失的一等化——`Option` 语义与哑元编码的机检等价

第三百四十三／三百四十五批记下的建模边界是：论文把「端点无辐条」`σ v = ⊥` 当作一等情形，
本库用「`σ v` 是一个不入射的哑元边」来编码，`prefFind` 的第一条就是 `¬ incident G v (σ v)`。
本批证明这个编码在**动作层面**是忠实的：

* `prefFindOpt` — 论文规则的 `Option` 直译：端点辐条为 `none` 即「无辐条」，`find` 当且仅当
  「无辐条 ∨ 两辐条同 portal ∨ `F≤max{w a, w b}` 连通两端」；
* `prefFind_iff_opt` — 对任意「有的都是入射的」`Option` 辐条族与任意满足「缺处取非入射边」的
  默认族 `d`，`prefFind G (fun v => (σ v).getD (d v)) F e ↔ prefFindOpt G σ F e`——即哑元只在它
  被排除时出现，第四条的阈值 `pE` 由真实辐条组成；
* `actOfOpt`／`actOf_iff_opt` — 动作层面同样等价；
* `actOf_dummy_indep` — **哑元无关性**：两个合格默认族给出同一个动作。这回答了一个具体担心：
  哑元的权重会进入 `pE`，但它只在「至少一端缺辐条」时出现，而此时第一条已经稳定地选中 `find`，
  所以权重污染不可观测；
* `prefFind_some_iff` — 反向桥：辐条全入射时，`some` 编码与现有的全 `E` 值 `prefFind` 逐字一致
  （驱动层的所有历史都满足这一前提，`history_spoke_incident`）。

**边界（诚实）**：本批只机检「动作」层的等价；`pE` 本身在缺辐条时仍依赖哑元（未被任何下游定理
使用——用它的定理都带 `hspoke`）；`HistoryOpt`（`Option` 值辐条的历史结构、`Consistent`、`hFsp`）
未建，仍以全 `E` 值的 `History` 为准；几何产出、`hproj` 一般分支、`hBfroz`／`hret`／`hsub`、B6、
排序代价、均摊与义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : WGraph V E}
  [LinearOrder E]

/-- **The paper's preference rule with `⊥` as a first-class case.**  `none` at an endpoint means "no
spoke"; otherwise the usual two clauses (same portal, or `F≤p(e)` already joins). -/
def prefFindOpt (G : WGraph V E) (σ : V → Option E) (F : Finset E) (e : E) : Prop :=
  σ (G.src e) = none ∨ σ (G.dst e) = none ∨
    ∃ a, σ (G.src e) = some a ∧ ∃ b, σ (G.dst e) = some b ∧
      (other G (G.src e) a = other G (G.dst e) b ∨
        Conn G (belowLe G F (max (G.weight a) (G.weight b))) (G.src e) (G.dst e))

/-- **The dummy encoding is faithful at the action level.**  `σ` lists the genuine spokes (`some`) and
the missing ones (`none`); `d` supplies a non-incident edge wherever `σ` has none.  The total-spoke
predicate `prefFind G (getD σ d)` then agrees with the paper's `Option` rule. -/
theorem prefFind_iff_opt {F : Finset E} {e : E} (σ : V → Option E) (d : V → E)
    (hd : ∀ v : V, σ v = none → ¬ incident G v (d v))
    (hs : ∀ v : V, ∀ a : E, σ v = some a → incident G v a) :
    prefFind G (fun v => (σ v).getD (d v)) F e ↔ prefFindOpt G σ F e := by
  unfold prefFind prefFindOpt
  cases h1 : σ (G.src e) with
  | none =>
    simp [h1, hd _ h1]
  | some a =>
    cases h2 : σ (G.dst e) with
    | none =>
      simp [h1, h2, hd _ h2]
    | some b =>
      constructor
      · intro h
        rcases h with h | h | h | h
        · exact absurd (hs _ a h1) (by simpa [h1] using h)
        · exact absurd (hs _ b h2) (by simpa [h2] using h)
        · have h' : other G (G.src e) a = other G (G.dst e) b := by
            simpa [portal, h1, h2, Option.getD_some] using h
          exact Or.inr (Or.inr ⟨a, rfl, b, rfl, Or.inl h'⟩)
        · have h' : Conn G (belowLe G F (max (G.weight a) (G.weight b)))
              (G.src e) (G.dst e) := by
            simpa [pE, pmax, h1, h2, Option.getD_some] using h
          exact Or.inr (Or.inr ⟨a, rfl, b, rfl, Or.inr h'⟩)
      · intro h
        rcases h with hh | hh | h
        · exact absurd hh (by simp)
        · exact absurd hh (by simp)
        · obtain ⟨a', ha', hbex⟩ := h
          obtain ⟨b', hb', hrest⟩ := hbex
          have hae : a' = a := (Option.some.inj ha').symm
          have hbe : b' = b := (Option.some.inj hb').symm
          subst hae
          subst hbe
          simp only [portal, pE, pmax, h1, h2, Option.getD_some]
          rcases hrest with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))

/-- The paper's action, read off the `Option` rule. -/
noncomputable def actOfOpt (G : WGraph V E) (σ : V → Option E) (F : Finset E) (e : E) : Pref :=
  if prefFindOpt G σ F e then Pref.find else Pref.project

/-- The action layer of `prefFind_iff_opt`. -/
theorem actOf_iff_opt {F : Finset E} {e : E} (σ : V → Option E) (d : V → E)
    (hd : ∀ v : V, σ v = none → ¬ incident G v (d v))
    (hs : ∀ v : V, ∀ a : E, σ v = some a → incident G v a) :
    actOf G (fun v => (σ v).getD (d v)) F e = actOfOpt G σ F e := by
  unfold actOf actOfOpt
  rw [prefFind_iff_opt σ d hd hs]

/-- **Dummy independence**: the choice of non-incident default edges never changes the action. -/
theorem actOf_dummy_indep {F : Finset E} {e : E} (σ : V → Option E) (d₁ d₂ : V → E)
    (hd₁ : ∀ v : V, σ v = none → ¬ incident G v (d₁ v))
    (hd₂ : ∀ v : V, σ v = none → ¬ incident G v (d₂ v))
    (hs : ∀ v : V, ∀ a : E, σ v = some a → incident G v a) :
    actOf G (fun v => (σ v).getD (d₁ v)) F e = actOf G (fun v => (σ v).getD (d₂ v)) F e := by
  rw [actOf_iff_opt σ d₁ hd₁ hs, actOf_iff_opt σ d₂ hd₂ hs]

/-- **The `some` bridge**: with every spoke incident (the driver's situation,
`history_spoke_incident`), the `Option` rule and the total-spoke `prefFind` agree verbatim. -/
theorem prefFind_some_iff {F : Finset E} {e : E} {a : V → E}
    (hin : ∀ v, incident G v (a v)) :
    prefFindOpt G (fun v => some (a v)) F e ↔ prefFind G a F e := by
  have h := prefFind_iff_opt (G := G) (F := F) (e := e) (σ := fun v => some (a v)) (d := a)
    (fun _ hnone => by cases hnone) (fun _ b hb => by cases hb; exact hin _)
  have hfun : (fun v => (some (a v)).getD (a v)) = a := by
    funext v
    rfl
  rw [hfun] at h
  exact h.symm

/-- The same bridge at the action level. -/
theorem actOf_some_iff {F : Finset E} {e : E} {a : V → E}
    (hin : ∀ v, incident G v (a v)) :
    actOfOpt G (fun v => some (a v)) F e = actOf G a F e := by
  unfold actOf actOfOpt
  rw [prefFind_some_iff hin]

end DLMST