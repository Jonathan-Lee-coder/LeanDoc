/-
# 第一百六十八批：§3.2 的辐条更新——新旧取轻只改善投影界（SpokeUpd）

第 164 批把 `SpokeSpec` 的辐条取成「本层候选」`σ := cnd`（最弱数据），并在诚实口径里记下：
「论文的更新取新旧两者之轻，只会让 `p(e)` 更小（对结论有利）」。本批把这一步机检：

* `spokeUpd` — 逐点更新 `σnew v = if w(cnd v) ≤ w(σold v) then cnd v else σold v`；
* `spokeUpd_weight_le_cnd` — 更新后的辐条不重于**候选**（两个分支都 ≤ `w(cnd v)`）；
* `spokeUpd_incident` — 旧辐条与候选都关联 `v` 时，更新后的辐条也关联 `v`；
* `pmax_spokeUpd_le` — `p(e)` 随更新单调不增：`pmax σnew u v ≤ pmax cnd u v`；
* `exists_spoke_dichotomy_upd` — 把 Lemma 3.2 的二择一写成「更新后的辐条」：旧辐条在**每个顶点**
  都是真辐条时，第二支的投影用 `σnew` 仍成立且界只会更小；
* `exists_spoke_dichotomy_upd_selAt` — 同一结论落到真实选择 `selAt` 上（第 167 批的接口）。

诚实口径：`σold` 的关联性是前提（论文里 `σ` 是全映射、无辐条处记 `⊥`；模型里要求每个顶点都有真辐条，
比论文的「局部有」更强，因而结论不弱于论文）。更新只改善第二支的界；第一支（被支持）与更新无关。
B1/B2 与一般 Lemma 3.7 不变。
-/
import DLMST.Lemma32Sel

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  [Nonempty E] {G : WGraph V E} {B : Finset E} {adm : E → Prop} {k r : ℕ} {sel : V → Finset E}

/-- **辐条更新**：新旧取轻（等于时取新候选）。 -/
noncomputable def spokeUpd (G : WGraph V E) (σold cnd : V → E) (v : V) : E :=
  if G.weight (cnd v) ≤ G.weight (σold v) then cnd v else σold v

/-- 更新后的辐条不重于候选。 -/
theorem spokeUpd_weight_le_cnd (G : WGraph V E) (σold cnd : V → E) (v : V) :
    G.weight (spokeUpd G σold cnd v) ≤ G.weight (cnd v) := by
  unfold spokeUpd
  split
  · exact le_refl _
  · rename_i h
    exact le_of_lt (lt_of_not_ge h)

/-- 旧辐条与候选都关联 `v` 时，更新后的辐条也关联 `v`。 -/
theorem spokeUpd_incident (G : WGraph V E) (σold cnd : V → E) {v : V}
    (ho : incident G v (σold v)) (hc : incident G v (cnd v)) :
    incident G v (spokeUpd G σold cnd v) := by
  unfold spokeUpd
  split
  · exact hc
  · exact ho

/-- **投影界随更新单调不增**：`pmax σnew ≤ pmax cnd`。 -/
theorem pmax_spokeUpd_le (G : WGraph V E) (σold cnd : V → E) (u v : V) :
    pmax G (spokeUpd G σold cnd) u v ≤ pmax G cnd u v := by
  unfold pmax
  exact max_le_max (spokeUpd_weight_le_cnd G σold cnd u) (spokeUpd_weight_le_cnd G σold cnd v)

/-- **Lemma 3.2 的二择一（更新后的辐条）**：旧辐条在每个顶点都是真辐条时，第二支的投影用
`σnew = 新旧取轻` 仍成立，且 `p(e)` 只会更小。 -/
theorem exists_spoke_dichotomy_upd (hw : OrderedByWeight G) (hsel : BatchSpec G B adm k sel)
    (hr : 0 < r) (hrk : r * r ≤ k)
    {F F₁ D : Finset E} (hDec : Dcl sel ⊆ D) (hT₁ : IsMSFOf G (F ∪ D) F₁)
    (σold : V → E) (hσold : ∀ v, incident G v (σold v))
    (e : E) (heB : e ∈ B) (hadm : adm e) :
    ∃ (P : Finset V) (σ : V → E),
      r * P.card ≤ 2 * Fintype.card V ∧
        (supported G F₁ e ∨
          (incident G (G.src e) (σ (G.src e)) ∧ incident G (G.dst e) (σ (G.dst e)) ∧
            pmax G σ (G.src e) (G.dst e) ≤ G.weight e)) := by
  obtain ⟨P, cnd, hcard, hdisj⟩ :=
    exists_spoke_dichotomy hw hsel hr hrk hDec hT₁ e heB hadm
  refine ⟨P, spokeUpd G σold cnd, hcard, ?_⟩
  rcases hdisj with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨spokeUpd_incident G σold cnd (hσold _) h1,
      spokeUpd_incident G σold cnd (hσold _) h2, ?_⟩
    exact le_trans (pmax_spokeUpd_le G σold cnd _ _) h3

/-- **同一结论在真实选择 `selAt` 上**（第 167 批的接口）：不再假设 `BatchSpec`。 -/
theorem exists_spoke_dichotomy_upd_selAt (hw : OrderedByWeight G) (B : Finset E) (adm : E → Prop)
    (k r : ℕ) (hr : 0 < r) (hrk : r * r ≤ k)
    {F F₁ D : Finset E} (hDec : Dcl (selAt G B adm k) ⊆ D) (hT₁ : IsMSFOf G (F ∪ D) F₁)
    (σold : V → E) (hσold : ∀ v, incident G v (σold v))
    (e : E) (heB : e ∈ B) (hadm : adm e) :
    ∃ (P : Finset V) (σ : V → E),
      r * P.card ≤ 2 * Fintype.card V ∧
        (supported G F₁ e ∨
          (incident G (G.src e) (σ (G.src e)) ∧ incident G (G.dst e) (σ (G.dst e)) ∧
            pmax G σ (G.src e) (G.dst e) ≤ G.weight e)) :=
  exists_spoke_dichotomy_upd hw (batchSpec_selAt G B adm k) hr hrk hDec hT₁ σold hσold e heB hadm

/-- **运行例 `G4`**：旧辐条取 `v ↦ (if v < 2 then 0 else 1)`（边 0 = (0,1)、边 1 = (2,3)），
每个顶点都关联；更新版的二择一在 `k = r = 1`、`F = ∅`、`D = univ`、`F₁ = {0,1,2}` 上实例化。 -/
theorem demo_G4_spokeUpd :
    ∃ (P : Finset (Fin 4)) (σ : Fin 4 → Fin 3),
      1 * P.card ≤ 2 * Fintype.card (Fin 4) ∧
        (supported G4 ({0, 1, 2} : Finset (Fin 3)) (0 : Fin 3) ∨
          (incident G4 (G4.src 0) (σ (G4.src 0)) ∧ incident G4 (G4.dst 0) (σ (G4.dst 0)) ∧
            pmax G4 σ (G4.src 0) (G4.dst 0) ≤ G4.weight 0)) :=
  exists_spoke_dichotomy_upd_selAt (G := G4) (hw := G4_orderedByWeight)
    (B := (Finset.univ : Finset (Fin 3))) (adm := fun (_ : Fin 3) => True)
    (k := 1) (r := 1) (by norm_num) (by norm_num)
    (D := (Finset.univ : Finset (Fin 3))) (F := ∅) (F₁ := ({0, 1, 2} : Finset (Fin 3)))
    (Finset.subset_univ _)
    (by simpa only [Finset.empty_union] using MinDepthDemo.G4_display_phase1_msf)
    (fun v => if (v : ℕ) < 2 then (0 : Fin 3) else 1)
    (by
      intro v
      fin_cases v <;> simp [G4, incident, WGraph.src, WGraph.dst])
    (0 : Fin 3) (Finset.mem_univ _) trivial

end DLMST