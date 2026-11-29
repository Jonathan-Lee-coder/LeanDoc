import DLMST.Geometric
import DLMST.HistoryOpt

/-!
# 第四百四十二批：§3.5 几何的 `Option` 直译——缺失辐条不靠哑元

第三百四十六批把动作层一等化（`prefFindOpt`／`actOfOpt`），第三百五十二批建了 `HistoryOpt`
结构层，但记下的边界是「几何产出（`S_e`、解码、`truth ∈ A`）仍走全 `E` 值 `History`」。
本批补上几何层：

* `wOpt`／`pEOpt`：辐条权重与阈值，缺处取 `0`（只在「两端都有辐条」时才参与解码，见
  `pEOpt_eq_max` 的用法）；
* `spokePairOpt` = `(σ u).toFinset ∪ (σ v).toFinset`、`bothSpokesOpt`（两端都 `some`）、
  `distinctPortalsOpt`（`some` 对的 `other` 值互异）、`sSetOpt = spokePair ∪ pathSet ∪ kick`，
  其中 `kick` 只在**两端都缺辐条**时补一个元件——这是唯一需要「注入」的地方，其含义是
  「决策在该情形下恒为 `find`，与取哪个候选无关」（`geoPrefOpt` 的 else 分支），所以注入不改变
  任何解码值，只保证 argmax 族非空（`sSetOpt_nonempty`）——与哑元编码的关键区别：**注入的边不
  进入任何阈值/几何判断**；
* `prefFindOpt_iff_conn_of_bothSpokes`／`prefFindOpt_of_not_case`／`prefFindOpt_iff_trail_weight`
  ——`Option` 版的 §3.5 三件套，与全 `E` 值版本逐字对应；
* `actOfOpt_eq_geoPrefOpt` — **解码定理的 `Option` 版**：与 `Geometric.actOf_eq_geoPref` 同样
  的 `hP1`/`hP2` 假设、同样的五种情形；
* 纤维打包：`spkEOpt`、`fibreKeyOpt = keyOf eN (rOf weight spkEOpt)`、`roundSOpt`、
  `roundCandOpt`、**`truth_mem_roundCandOpt`（真偏好 ∈ A）**、`roundCandOpt_card_le`。

**设计选择（诚实）**：基集取全体 `E`（不是 `image σ ∪ F`）。这对本层无害——解码定理对
任意候选 `b ∈ S_e` 成立，`truth ∈ A` 只需要存在最大值；代价只是 `argmaxFamily` 的
`|A|` 界变大（`C(|E| + m - 1, m)`），而下游 `hlost` 本来就是前提（`card_U_le_number_bound_of_queriesOn`
取 `hlost` 为假设），所以不损失。

**边界（诚实）**：`pEOpt` 在缺辐条时对 `0` 的取值未与论文对齐（论文该情形不做阈值判断，
`prefFindOpt` 的前两条已短路；`actOfOpt_eq_geoPrefOpt` 的情形分析证明默认值不可观测）。
`hFsp` 仍作为显式假设（与全 `E` 值世界一致）；驱动层的 `spokeOfOpt` 表前端、`⊥` 分支的
§3.6 计数、以及无 `hne` 的显示式定理在本批**未建**（下一批）。义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 权重、辐条对与「两端都有辐条」 -/

/-- 辐条的权重；缺处取 `0`（见文件头：该值在解码中不可观测）。 -/
noncomputable def wOpt (G : WGraph V E) (σ : V → Option E) (v : V) : ℝ :=
  (σ v).elim 0 (fun a => G.weight a)

theorem wOpt_of_some {σ : V → Option E} {v : V} {a : E} (h : σ v = some a) :
    wOpt G σ v = G.weight a := by
  unfold wOpt
  rw [h]
  rfl

/-- `p(e)` 的 `Option` 版：两端辐条权重的较大者。 -/
noncomputable def pEOpt (G : WGraph V E) (σ : V → Option E) (e : E) : ℝ :=
  max (wOpt G σ (G.src e)) (wOpt G σ (G.dst e))

theorem pEOpt_eq_max {σ : V → Option E} {e a b : E}
    (ha : σ (G.src e) = some a) (hb : σ (G.dst e) = some b) :
    pEOpt G σ e = max (G.weight a) (G.weight b) := by
  unfold pEOpt
  rw [wOpt_of_some ha, wOpt_of_some hb]

/-- **`{σ(u), σ(v)}`** 的 `Option` 版：缺失的辐条不贡献元素。 -/
noncomputable def spokePairOpt (G : WGraph V E) (σ : V → Option E) (e : E) : Finset E :=
  (σ (G.src e)).toFinset ∪ (σ (G.dst e)).toFinset

theorem mem_spokePairOpt {σ : V → Option E} {e x : E} :
    x ∈ spokePairOpt G σ e ↔ σ (G.src e) = some x ∨ σ (G.dst e) = some x := by
  unfold spokePairOpt
  rw [Finset.mem_union]
  cases h1 : σ (G.src e) with
  | none => cases h2 : σ (G.dst e) <;> simp [h1, h2, eq_comm]
  | some a => cases h2 : σ (G.dst e) <;> simp [h1, h2, eq_comm]

theorem isSpokeOpt_of_mem_spokePairOpt {σ : V → Option E} {e x : E}
    (h : x ∈ spokePairOpt G σ e) : IsSpokeOpt σ x := by
  rcases mem_spokePairOpt.mp h with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

/-- 两端都 `some`（缺失辐条的否定）。 -/
def bothSpokesOpt (G : WGraph V E) (σ : V → Option E) (e : E) : Prop :=
  σ (G.src e) ≠ none ∧ σ (G.dst e) ≠ none

/-- 两辐条的 portal 互异（`some` 对全称）。 -/
def distinctPortalsOpt (G : WGraph V E) (σ : V → Option E) (e : E) : Prop :=
  ∀ a b : E, σ (G.src e) = some a → σ (G.dst e) = some b →
    other G (G.src e) a ≠ other G (G.dst e) b

/-- **`S_e` 的 `Option` 版**：两条辐条 ∪ `F`-路径 ∪ 一个 kick 元件（仅当两端都缺辐条时注入，
见文件头：该情形决策恒为 `find`，kick 不参与任何阈值判断）。 -/
noncomputable def sSetOpt (G : WGraph V E) (σ : V → Option E) (F : Finset E) (e : E) :
    Finset E :=
  spokePairOpt G σ e ∪ pathSet G F e ∪
    (if σ (G.src e) = none ∧ σ (G.dst e) = none then {e} else ∅)

theorem mem_sSetOpt {σ : V → Option E} {F : Finset E} {e x : E} :
    x ∈ sSetOpt G σ F e ↔
      x ∈ spokePairOpt G σ e ∨ x ∈ pathSet G F e ∨
        (σ (G.src e) = none ∧ σ (G.dst e) = none ∧ x = e) := by
  unfold sSetOpt
  rw [Finset.mem_union, Finset.mem_union]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases hk : σ (G.src e) = none ∧ σ (G.dst e) = none
      · rw [if_pos hk] at h
        exact Or.inr (Or.inr ⟨hk.1, hk.2, Finset.mem_singleton.mp h⟩)
      · rw [if_neg hk] at h
        exact absurd h (by simp)
  · rintro (h | h | ⟨hk1, hk2, hxe⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (by
        rw [if_pos ⟨hk1, hk2⟩, hxe]
        exact Finset.mem_singleton_self e)

theorem sSetOpt_mem_of_spoke {σ : V → Option E} {F : Finset E} {e x : E}
    (h : x ∈ spokePairOpt G σ e) : x ∈ sSetOpt G σ F e :=
  Finset.mem_union_left _ (Finset.mem_union_left _ h)

theorem sSetOpt_mem_of_path {σ : V → Option E} {F : Finset E} {e x : E}
    (h : x ∈ pathSet G F e) : x ∈ sSetOpt G σ F e :=
  Finset.mem_union_left _ (Finset.mem_union_right _ h)

theorem exists_some_of_ne_none {σ : V → Option E} {v : V} (h : σ v ≠ none) :
    ∃ a, σ v = some a := by
  cases hv : σ v with
  | none => exact absurd hv h
  | some a => exact ⟨a, rfl⟩

theorem sSetOpt_nonempty (σ : V → Option E) (F : Finset E) (e : E) :
    (sSetOpt G σ F e).Nonempty := by
  by_cases hboth : σ (G.src e) = none ∧ σ (G.dst e) = none
  · exact ⟨e, Finset.mem_union_right _ (by
      rw [if_pos hboth]
      exact Finset.mem_singleton_self e)⟩
  · rcases not_and_or.mp hboth with h | h
    · obtain ⟨a, ha⟩ := exists_some_of_ne_none h
      exact ⟨a, sSetOpt_mem_of_spoke (mem_spokePairOpt.mpr (Or.inl ha))⟩
    · obtain ⟨b, hb⟩ := exists_some_of_ne_none h
      exact ⟨b, sSetOpt_mem_of_spoke (mem_spokePairOpt.mpr (Or.inr hb))⟩

/-! ## §3.5 的三件套（`Option` 版） -/

/-- 「两端都 `some` 且 portal 互异」时，`prefFindOpt` 恰是连通性。 -/
theorem prefFindOpt_iff_conn_of_bothSpokes {F : Finset E} {σ : V → Option E} {e a b : E}
    (ha : σ (G.src e) = some a) (hb : σ (G.dst e) = some b)
    (h3 : other G (G.src e) a ≠ other G (G.dst e) b) :
    prefFindOpt G σ F e ↔ Conn G (belowLe G F (pEOpt G σ e)) (G.src e) (G.dst e) := by
  have hpem : pEOpt G σ e = max (G.weight a) (G.weight b) := pEOpt_eq_max ha hb
  rw [hpem]
  constructor
  · intro h
    rcases h with h1 | h2 | ⟨a', ha', b', hb', hrest⟩
    · rw [ha] at h1
      exact absurd h1 (by simp)
    · rw [hb] at h2
      exact absurd h2 (by simp)
    · have aeq : a' = a := Option.some.inj (ha'.symm.trans ha)
      have beq : b' = b := Option.some.inj (hb'.symm.trans hb)
      rcases hrest with hsame | hconn
      · exact absurd (by rw [aeq, beq] at hsame; exact hsame) h3
      · rw [aeq, beq] at hconn
        exact hconn
  · intro h
    exact Or.inr (Or.inr ⟨a, ha, b, hb, Or.inr h⟩)

/-- 若「两端都 `some` 且 portal 互异」不成立，则规则给出 `find`。 -/
theorem prefFindOpt_of_not_case {F : Finset E} {σ : V → Option E} {e : E}
    (h : ¬ (bothSpokesOpt G σ e ∧ distinctPortalsOpt G σ e)) :
    prefFindOpt G σ F e := by
  rcases not_and_or.mp h with h | h
  · by_cases h1 : σ (G.src e) = none
    · exact Or.inl h1
    · by_cases h2 : σ (G.dst e) = none
      · exact Or.inr (Or.inl h2)
      · exact absurd ⟨h1, h2⟩ h
  · by_cases h1 : σ (G.src e) = none
    · exact Or.inl h1
    · by_cases h2 : σ (G.dst e) = none
      · exact Or.inr (Or.inl h2)
      · obtain ⟨a, ha⟩ := exists_some_of_ne_none h1
        obtain ⟨b, hb⟩ := exists_some_of_ne_none h2
        have hsame : other G (G.src e) a = other G (G.dst e) b := by
          by_contra hne
          exact h (fun a' b' ha' hb' => by
            have aeq : a' = a := Option.some.inj (ha'.symm.trans ha)
            have beq : b' = b := Option.some.inj (hb'.symm.trans hb)
            simpa [aeq, beq] using hne)
        exact Or.inr (Or.inr ⟨a, ha, b, hb, Or.inl hsame⟩)

/-- 森林里 `θ`-连通的两点之间，任何 `F`-内无折返trail 的每条边权重都 ≤ `θ`。 -/
theorem weights_le_of_conn {F : Finset E} (hF : IsForest G F) {u v : V} {θ : ℝ}
    {es : List E} (hp : Path G u es v) (hsub : ∀ g ∈ es, g ∈ F) (hcf : consecFree es)
    (hconn : Conn G (belowLe G F θ) u v) :
    ∀ g ∈ es, G.weight g ≤ θ := by
  classical
  obtain ⟨fs, hfs, hfsF⟩ := path_of_conn hconn
  have hsuble : belowLe G F θ ⊆ F := Finset.filter_subset _ _
  have hFle : IsForest G (belowLe G F θ) := hF.hereditary _ hsuble
  obtain ⟨fs', hfs', hfs'le, hcf'⟩ := hFle.exists_consecFree_trail fs hfs hfsF
  have hFs' : ∀ g ∈ fs', g ∈ F := fun g hg => hsuble (hfs'le g hg)
  have heq : es = fs' := hF.trail_eq es fs' _ _ hp hfs' hsub hFs' hcf hcf'
  intro g hg
  rw [heq] at hg
  exact (belowLe_mem.mp (hfs'le g hg)).2

/-- **`prefFindOpt` 与「trail 上每条边权重 ≤ `p(e)`」等价**（`Option` 版的
`PrefTrail.prefFind_iff_trail_weight`）。 -/
theorem prefFindOpt_iff_trail_weight {F : Finset E} (hF : IsForest G F)
    {σ : V → Option E} {e a b : E}
    (ha : σ (G.src e) = some a) (hb : σ (G.dst e) = some b)
    (h3 : other G (G.src e) a ≠ other G (G.dst e) b)
    {es : List E} (hp : Path G (G.src e) es (G.dst e))
    (hsub : ∀ g ∈ es, g ∈ F) (hcf : consecFree es) :
    prefFindOpt G σ F e ↔ ∀ g ∈ es, G.weight g ≤ pEOpt G σ e := by
  have hpem : pEOpt G σ e = max (G.weight a) (G.weight b) := pEOpt_eq_max ha hb
  rw [hpem]
  constructor
  · intro hfind
    rcases hfind with h1 | h2 | ⟨a', ha', b', hb', hrest⟩
    · rw [ha] at h1
      exact absurd h1 (by simp)
    · rw [hb] at h2
      exact absurd h2 (by simp)
    · have aeq : a' = a := Option.some.inj (ha'.symm.trans ha)
      have beq : b' = b := Option.some.inj (hb'.symm.trans hb)
      rcases hrest with hsame | hconn
      · exact absurd (by rw [aeq, beq] at hsame; exact hsame) h3
      · rw [aeq, beq] at hconn
        exact weights_le_of_conn hF hp hsub hcf hconn
  · intro h
    exact Or.inr (Or.inr ⟨a, ha, b, hb, Or.inr
      (conn_of_path hp fun g hg => belowLe_mem.mpr ⟨hsub g hg, h g hg⟩)⟩)

/-! ## 解码规则 -/

/-- **§3.5 解码规则的 `Option` 版**（与 `geoPref` 逐字对应；`Option.elim` 的默认权重只有
在两端都 `some` 时才被读到）。 -/
noncomputable def geoPrefOpt (G : WGraph V E) (σ : V → Option E) (F : Finset E) (b e : E) :
    Pref := by
  classical
  exact
    if bothSpokesOpt G σ e ∧ distinctPortalsOpt G σ e then
      (if Conn G (belowLe G F (pEOpt G σ e)) (G.src e) (G.dst e) then
        (if b ∈ spokePairOpt G σ e then Pref.find else Pref.project)
      else Pref.project)
    else Pref.find

theorem actOfOpt_find {σ : V → Option E} {F : Finset E} {e : E}
    (h : prefFindOpt G σ F e) : actOfOpt G σ F e = Pref.find := by
  simp [actOfOpt, h]

theorem actOfOpt_project {σ : V → Option E} {F : Finset E} {e : E}
    (h : ¬ prefFindOpt G σ F e) : actOfOpt G σ F e = Pref.project := by
  simp [actOfOpt, h]

/-- **解码定理的 `Option` 版**：`b` 是 `S_e` 的 `κ`-最大值（`κ` 精化权重序、平权时辐条优先），
则 `e` 的真空动作是 `geoPrefOpt b e`。证明与 `actOf_eq_geoPref` 同样的五种情形。 -/
theorem actOfOpt_eq_geoPrefOpt (hF : IsForest G F) {σ : V → Option E} {e b : E}
    (hFsp : ∀ g ∈ F, ¬ IsSpokeOpt σ g)
    (κ : E → ℕ)
    (hP1 : ∀ y ∈ sSetOpt G σ F e, ∀ x ∈ sSetOpt G σ F e,
      G.weight y < G.weight x → κ y < κ x)
    (hP2 : ∀ y ∈ sSetOpt G σ F e, ∀ x ∈ sSetOpt G σ F e, G.weight y = G.weight x →
      ¬ IsSpokeOpt σ y → IsSpokeOpt σ x → κ y < κ x)
    (hbs : b ∈ sSetOpt G σ F e)
    (hmax : ∀ y ∈ sSetOpt G σ F e, κ y ≤ κ b) :
    actOfOpt G σ F e = geoPrefOpt G σ F b e := by
  classical
  by_cases hcase : bothSpokesOpt G σ e ∧ distinctPortalsOpt G σ e
  · obtain ⟨a, ha⟩ := exists_some_of_ne_none hcase.1.1
    obtain ⟨b₂, hb₂⟩ := exists_some_of_ne_none hcase.1.2
    have h3 : other G (G.src e) a ≠ other G (G.dst e) b₂ := hcase.2 a b₂ ha hb₂
    have hiff := prefFindOpt_iff_conn_of_bothSpokes (F := F) ha hb₂ h3
    have hpem : pEOpt G σ e = max (G.weight a) (G.weight b₂) := pEOpt_eq_max ha hb₂
    by_cases hconn : Conn G (belowLe G F (pEOpt G σ e)) (G.src e) (G.dst e)
    · by_cases hb : b ∈ spokePairOpt G σ e
      · rw [actOfOpt_find (hiff.mpr hconn)]
        unfold geoPrefOpt
        rw [if_pos hcase, if_pos hconn, if_pos hb]
      · rcases mem_sSetOpt.mp hbs with h | h | ⟨hk1, hk2, -⟩
        · exact absurd h hb
        · obtain ⟨hbF, es1, pes1, hes1F, hcf1, hb1⟩ := mem_pathSet.mp h
          obtain ⟨es0, pes0, hsub0⟩ := path_of_conn hconn
          have hsubF : ∀ g ∈ es0, g ∈ F := fun g hg => Finset.filter_subset _ _ (hsub0 g hg)
          obtain ⟨es, pes, hesF, hcf⟩ := hF.exists_consecFree_trail es0 pes0 hsubF
          have heq : es1 = es := hF.trail_eq es1 es _ _ pes1 pes hes1F hesF hcf1 hcf
          rw [heq] at hb1
          have hnot : ¬ prefFindOpt G σ F e := by
            intro hfind
            have hall : ∀ g ∈ es, G.weight g ≤ pEOpt G σ e :=
              (prefFindOpt_iff_trail_weight hF ha hb₂ h3 pes hesF hcf).mp hfind
            have hwb : G.weight b ≤ max (G.weight a) (G.weight b₂) := by
              rw [← hpem]
              exact hall b hb1
            rcases le_max_iff.mp hwb with h1 | h1
            · have hmem : a ∈ sSetOpt G σ F e :=
                sSetOpt_mem_of_spoke (mem_spokePairOpt.mpr (Or.inl ha))
              have hle : κ a ≤ κ b := hmax _ hmem
              rcases lt_or_eq_of_le h1 with hlt | heqw
              · exact absurd (hP1 b hbs _ hmem hlt) (not_lt.mpr hle)
              · exact absurd (hP2 b hbs _ hmem heqw (hFsp b hbF) ⟨_, ha⟩) (not_lt.mpr hle)
            · have hmem : b₂ ∈ sSetOpt G σ F e :=
                sSetOpt_mem_of_spoke (mem_spokePairOpt.mpr (Or.inr hb₂))
              have hle : κ b₂ ≤ κ b := hmax _ hmem
              rcases lt_or_eq_of_le h1 with hlt | heqw
              · exact absurd (hP1 b hbs _ hmem hlt) (not_lt.mpr hle)
              · exact absurd (hP2 b hbs _ hmem heqw (hFsp b hbF) ⟨_, hb₂⟩) (not_lt.mpr hle)
          rw [actOfOpt_project hnot]
          unfold geoPrefOpt
          rw [if_pos hcase, if_pos hconn, if_neg hb]
        · exact absurd hk1 hcase.1.1
    · have hnot : ¬ prefFindOpt G σ F e := fun h => hconn (hiff.mp h)
      rw [actOfOpt_project hnot]
      unfold geoPrefOpt
      rw [if_pos hcase, if_neg hconn]
  · rw [actOfOpt_find (prefFindOpt_of_not_case hcase)]
    unfold geoPrefOpt
    rw [if_neg hcase]

/-! ## 纤维：`A` 作为 `argmax` 族 -/

/-- 全体辐条（`some` 值的集合）。 -/
noncomputable def spkEOpt (G : WGraph V E) (σ : V → Option E) : Finset E :=
  Finset.univ.filter (IsSpokeOpt σ)

theorem mem_spkEOpt {σ : V → Option E} {x : E} :
    x ∈ spkEOpt G σ ↔ IsSpokeOpt σ x := by
  simp [spkEOpt]

/-- 纤维的平权次序（`rOf` 的 `Option` 辐条集）。 -/
noncomputable def fibreKeyOpt (G : WGraph V E) (σ : V → Option E)
    (eN : E ≃ Fin (Fintype.card E)) (x : E) : ℕ :=
  keyOf eN (rOf G.weight (spkEOpt G σ)) x

theorem keyOpt_lt_of_lt {σ : V → Option E} {eN : E ≃ Fin (Fintype.card E)} {y x : E}
    (h : G.weight y < G.weight x) :
    fibreKeyOpt G σ eN y < fibreKeyOpt G σ eN x :=
  keyOf_lt_of_lt eN h

theorem keyOpt_lt_of_eq {σ : V → Option E} {eN : E ≃ Fin (Fintype.card E)} {y x : E}
    (heq : G.weight y = G.weight x) (hny : ¬ IsSpokeOpt σ y) (hxsp : IsSpokeOpt σ x) :
    fibreKeyOpt G σ eN y < fibreKeyOpt G σ eN x :=
  keyOf_lt_of_eq_notMem_mem eN heq (fun h => hny (mem_spkEOpt.mp h)) (mem_spkEOpt.mpr hxsp)

section Fibre

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `S_e` 逐边。 -/
noncomputable def roundSOpt (σ : V → Option E) (F : Finset E) (ιE : ι → E) :
    ι → Finset E :=
  fun i => sSetOpt G σ F (ιE i)

theorem roundSOpt_nonempty (σ : V → Option E) (F : Finset E) (ιE : ι → E) (i : ι) :
    (roundSOpt (G := G) σ F ιE i).Nonempty :=
  sSetOpt_nonempty σ F (ιE i)

/-- **`A` 的 `Option` 版**：argmax 向量经 `geoPrefOpt` 解码。 -/
noncomputable def roundCandOpt (σ : V → Option E) (F : Finset E) (ιE : ι → E)
    (eN : E ≃ Fin (Fintype.card E)) : Finset (ι → Pref) :=
  (argmaxFamily (roundSOpt (G := G) σ F ιE) eN).image
    (fun b i => geoPrefOpt G σ F (b i) (ιE i))

/-- **`truth ∈ A`（`Option` 版）**：真偏好向量由 `S_e` 的 `rOf`-argmax 实现。 -/
theorem truth_mem_roundCandOpt (hF : IsForest G F) {σ : V → Option E}
    (hFsp : ∀ g ∈ F, ¬ IsSpokeOpt σ g) (ιE : ι → E)
    (eN : E ≃ Fin (Fintype.card E)) :
    (fun i => actOfOpt G σ F (ιE i)) ∈ roundCandOpt (G := G) σ F ιE eN := by
  classical
  have hkey : ∀ i, ∃ x ∈ roundSOpt (G := G) σ F ιE i,
      ∀ y ∈ roundSOpt (G := G) σ F ιE i,
        fibreKeyOpt G σ eN y ≤ fibreKeyOpt G σ eN x :=
    fun i => Finset.exists_max_image _ _ (roundSOpt_nonempty σ F ιE i)
  choose a ha using hkey
  have hfam : a ∈ argmaxFamily (roundSOpt (G := G) σ F ιE) eN :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      rOf G.weight (spkEOpt G σ), fun i => ha i⟩
  refine Finset.mem_image.mpr ⟨a, hfam, ?_⟩
  funext i
  have hbS : a i ∈ sSetOpt G σ F (ιE i) := (ha i).1
  have hmax : ∀ y ∈ sSetOpt G σ F (ιE i),
      fibreKeyOpt G σ eN y ≤ fibreKeyOpt G σ eN (a i) :=
    fun y hy => (ha i).2 y hy
  exact (actOfOpt_eq_geoPrefOpt (F := F) hF hFsp (κ := fibreKeyOpt G σ eN)
    (fun y _ x _ hlt => keyOpt_lt_of_lt hlt)
    (fun y _ x _ heqw hny hxsp => keyOpt_lt_of_eq heqw hny hxsp)
    hbS hmax).symm

/-- `|A| ≤ C(|E| + m - 1, m)`（含 kick 元件的坏上界；下游 `hlost` 为假设，不消费此处）。 -/
theorem roundCandOpt_card_le (σ : V → Option E) (F : Finset E) (ιE : ι → E)
    (eN : E ≃ Fin (Fintype.card E)) :
    (roundCandOpt (G := G) σ F ιE eN).card ≤
      Nat.choose (Fintype.card E + Fintype.card ι - 1) (Fintype.card ι) :=
  Finset.card_image_le.trans (argmaxFamily_card_le (roundSOpt (G := G) σ F ιE) eN)

end Fibre

/-! ## 非空性 -/

section Demo

/-- 单点单环图：唯一的边是顶点 0 上的自环。 -/
def Gpt : WGraph (Fin 1) (Fin 1) where
  endpoints _ := (0, 0)
  weight _ := 0

/-- 处处无辐条时动作是 `find`（第一条规则）。 -/
theorem demo_act : actOfOpt Gpt (fun _ => none) ∅ (0 : Fin 1) = Pref.find :=
  actOfOpt_find (Or.inl rfl)

/-- **非空性**：缺失辐条的一等处理不是空谈——全 `none` 的真偏好仍在解码族中。 -/
theorem demo_truth_mem :
    (fun _ : Fin 1 => (Pref.find : Pref)) ∈
      roundCandOpt (G := Gpt) (F := ∅) (fun _ => none)
        (fun _ : Fin 1 => (0 : Fin 1)) (Fintype.equivFin (Fin 1)) := by
  have h := truth_mem_roundCandOpt (G := Gpt) (F := ∅) (σ := fun _ => none)
    IsForest.empty (fun g hg => absurd hg (by simp))
    (fun _ : Fin 1 => (0 : Fin 1)) (Fintype.equivFin (Fin 1))
  have hfun : (fun i : Fin 1 => actOfOpt Gpt (fun _ => none) ∅
      ((fun _ : Fin 1 => (0 : Fin 1)) i)) = (fun _ : Fin 1 => (Pref.find : Pref)) := by
    funext i
    exact actOfOpt_find (Or.inl rfl)
  rw [← hfun]
  exact h

end Demo

end DLMST
