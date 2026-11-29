import DLMST.Rounds
import DLMST.OptGeom

/-!
# 第四百五十批：`⊥` 世界的 Claim 3.6 与 Lemma 3.7（`Option` 辐条）

第四百四十九批给出了 `⊥` 世界的投影规则（`hproj` 由状态推出）。本批把第一百二十三–一百二十五批的
**轮次级引理**搬到 `Option` 辐条上——这是 `hbad`（Lemma 3.7）过程侧推导的最后两块拼图：

* `portalOpt` —— 门户的 `Option` 版：辐条缺失处门户就是顶点自己（`⊥` 不贡献边）；
* `claim_3_6Opt` —— **Claim 3.6 的 `⊥` 版**：子森林 `F₁ = MSF(G[S])`、辐条在 `S` 内且关联
  （凡 `some` 必如此）、子路径读回（`portalOpt` 两端之间、边在 `S` 内且不重于 `e`）⟹
  `F₁` 在阈值 `max{w(e), pEOpt}` 上连通 `e` 的两端。缺失的辐条使对应段的路径为空，
  `some` 处的辐条按 `wOpt` 计入 `pEOpt`；
* `lemma37_project_stepOpt` —— **Lemma 3.7 的投影步 `⊥` 版**：若层级返回森林不支持 `e`，
  则该轮必是坏轮（`bad`），无论估计如何——`⊥` 情形下 `prefFindOpt` 恒真的两条短路
  （`prefFindOpt_of_not_case`）恰好给出论文「`σ = ⊥` 时动作照旧」；
* `lemma37_project_errorOpt` —— 反证形（`error = bad ∨ 估计错`）。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-! ## 1. 门户的 `Option` 版 -/

/-- **门户（`Option` 辐条）**：辐条 `some a` 处是 `a` 的另一端，缺失处就是顶点自己。 -/
noncomputable def portalOpt (G : WGraph V E) (σ : V → Option E) (v : V) : V :=
  match σ v with
  | some a => other G v a
  | none => v

theorem portalOpt_of_some {σ : V → Option E} {v : V} {a : E} (h : σ v = some a) :
    portalOpt G σ v = other G v a := by
  simp [portalOpt, h]

theorem portalOpt_of_none {σ : V → Option E} {v : V} (h : σ v = none) :
    portalOpt G σ v = v := by
  simp [portalOpt, h]

/-! ## 2. Claim 3.6 的 `⊥` 版 -/

/-- **Claim 3.6（`Option` 辐条）**：子森林、辐条数据与读回的子路径给出返回连通性。
`hspoke`／`hσS` 是「凡 `some` 的辐条必关联、必在子实例内」；缺失辐条段为空。 -/
theorem claim_3_6Opt {S F₁ : Finset E} {σ : V → Option E} {e : E} {es : List E}
    (hT : IsMSFOf G S F₁)
    (hspoke : ∀ x a, σ x = some a → incident G x a)
    (hσS : ∀ x a, σ x = some a → a ∈ S)
    (hpath : Path G (portalOpt G σ (G.src e)) es (portalOpt G σ (G.dst e)))
    (hmem : ∀ g ∈ es, g ∈ S ∧ G.weight g ≤ G.weight e) :
    Conn G (belowLe G F₁ (max (G.weight e) (pEOpt G σ e))) (G.src e) (G.dst e) := by
  have hleft : ∃ l : List E, Path G (G.src e) l (portalOpt G σ (G.src e)) ∧
      ∀ g ∈ l, g ∈ S ∧ G.weight g ≤ max (G.weight e) (pEOpt G σ e) := by
    cases hs : σ (G.src e) with
    | none =>
        refine ⟨[], ?_, ?_⟩
        · rw [portalOpt_of_none hs]
          exact Path.nil _
        · intro g hg
          simp at hg
    | some a =>
        refine ⟨[a], ?_, ?_⟩
        · rw [portalOpt_of_some hs]
          exact Path.of_joins (joins_of_other (hspoke _ a hs) rfl)
        · intro g hg
          simp only [List.mem_singleton] at hg
          subst g
          refine ⟨hσS _ a hs, ?_⟩
          have h1 : G.weight a ≤ pEOpt G σ e := by
            rw [← wOpt_of_some hs]
            unfold pEOpt
            exact le_max_left _ _
          exact le_trans h1 (le_max_right _ _)
  have hright : ∃ l : List E, Path G (portalOpt G σ (G.dst e)) l (G.dst e) ∧
      ∀ g ∈ l, g ∈ S ∧ G.weight g ≤ max (G.weight e) (pEOpt G σ e) := by
    cases hs : σ (G.dst e) with
    | none =>
        refine ⟨[], ?_, ?_⟩
        · rw [portalOpt_of_none hs]
          exact Path.nil _
        · intro g hg
          simp at hg
    | some b =>
        refine ⟨[b], ?_, ?_⟩
        · rw [portalOpt_of_some hs]
          exact Path.of_joins (joins_swap (joins_of_other (hspoke _ b hs) rfl))
        · intro g hg
          simp only [List.mem_singleton] at hg
          subst g
          refine ⟨hσS _ b hs, ?_⟩
          have h1 : G.weight b ≤ pEOpt G σ e := by
            rw [← wOpt_of_some hs]
            unfold pEOpt
            exact le_max_right _ _
          exact le_trans h1 (le_max_right _ _)
  obtain ⟨l1, hp1, hm1⟩ := hleft
  obtain ⟨l2, hp2, hm2⟩ := hright
  have hfull : Path G (G.src e) (l1 ++ es ++ l2) (G.dst e) :=
    (hp1.append es _ hpath).append l2 _ hp2
  refine IsMSFOf.below_span hT (conn_of_path hfull ?_)
  intro g hg
  rw [List.mem_append, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact belowLe_mem.mpr (hm1 g hg)
  · exact belowLe_mem.mpr ⟨(hmem g hg).1, le_trans (hmem g hg).2 (le_max_left _ _)⟩
  · exact belowLe_mem.mpr (hm2 g hg)

/-! ## 3. Lemma 3.7 的投影步（`Option` 版） -/

/-- **Lemma 3.7 的投影步（`Option` 辐条）**：层级返回森林不支持 `e` ⟹ 被指派的轮次是坏轮。 -/
theorem lemma37_project_stepOpt {F₁ Fre : Finset E} {σ : V → Option E}
    {F : Fin t → Finset E} {e : E} {b r : Fin t} (act : Fin t → Fin t → Pref)
    (hact : ∀ j, act b j = actOfOpt G σ (F j) e)
    (hpref : ¬ prefFindOpt G σ (F r) e)
    (hgood : ¬ bad act (b, r))
    (hret : ∀ j : Fin t, (r.val + 1 : ℕ) ≤ j.val → Fre ⊆ F j)
    (hsub : Fre ⊆ F₁)
    (hconn : Conn G (belowLe G Fre (max (G.weight e) (pEOpt G σ e))) (G.src e) (G.dst e)) :
    supported G F₁ e := by
  by_cases hp : pEOpt G σ e ≤ G.weight e
  · refine conn_belowLe_mono F₁ (max (G.weight e) (pEOpt G σ e)) (G.weight e)
      (max_le_iff.mpr ⟨le_refl _, hp⟩) ?_
    exact hconn.mono (belowLe_subset hsub _)
  · have hlt : G.weight e < pEOpt G σ e := lt_of_not_ge hp
    rw [max_eq_right (le_of_lt hlt)] at hconn
    have hfind : ∀ j : Fin t, (r : ℕ) < j → act b j = Pref.find := by
      intro j hj
      rw [hact j]
      refine actOfOpt_find ?_
      by_cases hcase : bothSpokesOpt G σ e ∧ distinctPortalsOpt G σ e
      · obtain ⟨⟨h1, h2⟩, h3⟩ := hcase
        obtain ⟨a, ha⟩ := exists_some_of_ne_none h1
        obtain ⟨b', hb⟩ := exists_some_of_ne_none h2
        refine (prefFindOpt_iff_conn_of_bothSpokes ha hb (h3 a b' ha hb)).mpr ?_
        rw [pEOpt_eq_max ha hb] at hconn ⊢
        refine hconn.mono (belowLe_subset (hret j ?_) _)
        have hjv : r.val < j.val := hj
        show (r.val + 1 : ℕ) ≤ j.val
        omega
      · exact prefFindOpt_of_not_case hcase
    exact absurd (Or.inl ⟨(hact r).trans (actOfOpt_project hpref), hfind⟩ : bad act (b, r)) hgood

/-- **Lemma 3.7 的轮次级反证形（`Option` 版）**：不支持 ⟹ `error`（坏轮或估计错）。 -/
theorem lemma37_project_errorOpt {F₁ Fre : Finset E} {σ : V → Option E}
    {F : Fin t → Finset E} {e : E} {b r : Fin t}
    (act : Fin t → Fin t → Pref) (est : Fin t × Fin t → Pref)
    (hact : ∀ j, act b j = actOfOpt G σ (F j) e)
    (hpref : ¬ prefFindOpt G σ (F r) e)
    (hret : ∀ j : Fin t, (r.val + 1 : ℕ) ≤ j.val → Fre ⊆ F j)
    (hsub : Fre ⊆ F₁)
    (hconn : Conn G (belowLe G Fre (max (G.weight e) (pEOpt G σ e))) (G.src e) (G.dst e))
    (hnot : ¬ supported G F₁ e) :
    error (act := act) est (b, r) :=
  by_contra fun hno =>
    hnot (lemma37_project_stepOpt act hact hpref (fun hb => hno (Or.inl hb)) hret hsub hconn)

end DLMST
