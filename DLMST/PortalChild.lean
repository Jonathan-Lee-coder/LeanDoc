import DLMST.PortalGraph
import DLMST.OneStep

/-!
# 第一百五十三批：子返回是「门户连通」也能推坏轮（把 `StepData` 的子 MSF 换成连通 + 辐条归属）

第 124 批把 Lemma 3.7 的逐边义务压到 `StepData`，它带着**父方口径**的子 MSF
（`hmsf : IsMSFOf G S F₁`）与一条提升路径 `hlift`。第 136 批把子实例重建成门户图
`portalGraph G σ`，第 138 批机检了「父方 MSF 与门户方 MSF 互不可推」——所以门户口径的
`hmsf` 不能直接换进来。本批改走论文本意：子调用**返回的是连接**，不是 MSF。于是把
`hmsf`／`hlift` 换成一个**子返回边集** `C`、它在门户图上于阈值 `w(e)` 上连 `e` 的两个门户，
再加上辐条的归属与轻重：

1. **逐边换算**（`conn_of_portalConn`）：门户图上的走道，逐条边换回父图的「辐条–边–辐条」
   走道；只需走道内每条边的两端辐条都在父方森林 `F₁` 里且不重于阈值 `θ`。
2. **主引理**（`conn_of_childReturn`）：`C ⊆ F₁`、`C` 在门户图上连 `π(src e)` 与 `π(dst e)`、
   `C` 内各边的两端辐条与 `e` 两端辐条都在 `F₁` 里且不重于 `max (w e) (pE e)`，则
   `Conn G (belowLe G F₁ (max (w e) (pE e))) (src e) (dst e)`——与 `claim_3_6` 同形。
3. **接口替换**（`StepDataP`）：`StepData` 的 `hmsf`／`hlift`／`hσS` 换成 `C` 与上述条件，
   `conn`／`step_error`／`badFor` 三条照推；`DriverCall` 层的
   `badFor_of_stepsOnP`／`evidenceOn_of_stepsP`／`card_U_le_number_bound_of_stepsP`
   与第 124 批的三条一一对应。
4. **见证**（`PortalChildDemo`）：4 顶点 4 边图，`e = 2`（1–2，权 5）被跟踪，子返回
   `C = {3}`（1–2 的平行轻边，权 2），`F₁ = {0, 1, 3}`；各项条件全部由计算给出，结论落到
   `F₁≤5` 上的 1–2 连通。

边界（记账）：`hCσ`／`heσ` 里的「辐条落在返回森林里」不是论文的父方 MSF 口径，而是**另一种
充分接口**；它与 `StepData` 互不可导（第 138 批给出的是反方向的不可迁移）。一般实例上
`StepData`／`StepDataP` 的存在性仍未证（B1／B7），B2 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : WGraph V E}
  [LinearOrder E]

/-- 门户图的 `belowLe` 与父图的相同（权重没变，只是两端换成门户）。 -/
theorem belowLe_portalGraph (σ : V → E) (F : Finset E) (θ : ℝ) :
    belowLe (portalGraph G σ) F θ = belowLe G F θ := rfl

/-! ## 门户走道换回父图 -/

/-- **逐边换算**：门户图上的走道，每条边 `f` 换成父图的「辐条 `σ(src f)` — `f` — 辐条
`σ(dst f)`」，只要走道内每条边的两端辐条都在 `F₁` 里且不重于 `θ`。 -/
theorem conn_of_portalConn {P F₁ : Finset E} {θ : ℝ} {σ : V → E}
    (hsp : ∀ x, incident G x (σ x))
    (hP : ∀ f ∈ P, f ∈ F₁ ∧ G.weight f ≤ θ)
    (hσP : ∀ f ∈ P, σ (G.src f) ∈ F₁ ∧ G.weight (σ (G.src f)) ≤ θ ∧
      σ (G.dst f) ∈ F₁ ∧ G.weight (σ (G.dst f)) ≤ θ)
    {q r : V} (h : Conn (portalGraph G σ) P q r) :
    Conn G (belowLe G F₁ θ) q r := by
  induction h with
  | refl x => exact Conn.refl x
  | step f hf =>
      rw [src_portalGraph, dst_portalGraph]
      have h1 : Conn G (belowLe G F₁ θ) (portal G σ (G.src f)) (G.src f) :=
        conn_of_path (Path.of_joins (joins_swap (joins_portal (hsp (G.src f)))))
          (fun g hg => by
            have hge : g = σ (G.src f) := by simpa using hg
            subst hge
            exact belowLe_mem.mpr ⟨(hσP f hf).1, (hσP f hf).2.1⟩)
      have h2 : Conn G (belowLe G F₁ θ) (G.src f) (G.dst f) :=
        Conn.step f (belowLe_mem.mpr ⟨(hP f hf).1, (hP f hf).2⟩)
      have h3 : Conn G (belowLe G F₁ θ) (G.dst f) (portal G σ (G.dst f)) :=
        conn_of_path (Path.of_joins (joins_portal (hsp (G.dst f))))
          (fun g hg => by
            have hge : g = σ (G.dst f) := by simpa using hg
            subst hge
            exact belowLe_mem.mpr ⟨(hσP f hf).2.2.1, (hσP f hf).2.2.2⟩)
      exact h1.trans (h2.trans h3)
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **主引理**：子返回边集 `C ⊆ F₁` 在门户图上把 `e` 的两个门户连通（阈值 `w(e)`），
且 `C` 内各边与 `e` 两端辐条都在 `F₁` 里、不重于 `max (w e) (pE e)`，则父图在
`F₁≤max` 上连 `e` 的两端。这就是 `claim_3_6` 的结论，只是子方给的是「连接」而非 MSF。 -/
theorem conn_of_childReturn {C F₁ : Finset E} {σ : V → E} {e : E}
    (hCF : C ⊆ F₁)
    (hsp : ∀ x, incident G x (σ x))
    (hspoke : ∀ f ∈ C, σ (G.src f) ∈ F₁ ∧
      G.weight (σ (G.src f)) ≤ max (G.weight e) (pE G σ e) ∧
      σ (G.dst f) ∈ F₁ ∧ G.weight (σ (G.dst f)) ≤ max (G.weight e) (pE G σ e))
    (heσ : σ (G.src e) ∈ F₁ ∧
      G.weight (σ (G.src e)) ≤ max (G.weight e) (pE G σ e) ∧
      σ (G.dst e) ∈ F₁ ∧ G.weight (σ (G.dst e)) ≤ max (G.weight e) (pE G σ e))
    (hconn : Conn (portalGraph G σ) (belowLe G C (G.weight e))
      (portal G σ (G.src e)) (portal G σ (G.dst e))) :
    Conn G (belowLe G F₁ (max (G.weight e) (pE G σ e))) (G.src e) (G.dst e) := by
  have hcore : Conn G (belowLe G F₁ (max (G.weight e) (pE G σ e)))
      (portal G σ (G.src e)) (portal G σ (G.dst e)) :=
    conn_of_portalConn hsp
      (fun f hf => ⟨hCF (belowLe_mem.mp hf).1,
        le_trans (belowLe_mem.mp hf).2 (le_max_left _ _)⟩)
      (fun f hf => hspoke f (belowLe_mem.mp hf).1)
      hconn
  have h1 : Conn G (belowLe G F₁ (max (G.weight e) (pE G σ e)))
      (G.src e) (portal G σ (G.src e)) :=
    conn_of_path (Path.of_joins (joins_portal (hsp (G.src e))))
      (fun g hg => by
        have hge : g = σ (G.src e) := by simpa using hg
        subst hge
        exact belowLe_mem.mpr ⟨heσ.1, heσ.2.1⟩)
  have h3 : Conn G (belowLe G F₁ (max (G.weight e) (pE G σ e)))
      (portal G σ (G.dst e)) (G.dst e) :=
    conn_of_path (Path.of_joins (joins_swap (joins_portal (hsp (G.dst e)))))
      (fun g hg => by
        have hge : g = σ (G.dst e) := by simpa using hg
        subst hge
        exact belowLe_mem.mpr ⟨heσ.2.2.1, heσ.2.2.2⟩)
  exact h1.trans (hcore.trans h3)

/-! ## 子返回是「门户连通」的 `StepData` -/

/-- **门户口径的一层数据**：`StepData` 的 `hmsf`／`hlift`／`hσS` 换成子返回边集 `C`、它在门户图上
的阈值连通，以及 `C` 内各边与 `e` 两端辐条落在 `F₁` 里且不重于 `max (w e) (pE e)`。 -/
structure StepDataP (G : WGraph V E) (H : History V E t) (e : E) (F F₁ : Finset E)
    (b : Fin t) (r : Fin t) where
  hcons : H.Consistent (G := G)
  hproj : H.pref e b r = Pref.project
  hfroz : ∀ i, H.spoke b i = H.spoke b r
  hret : ∀ i, ((r.val + 1 : ℕ) ≤ i.val) → F₁ ⊆ H.forest b i
  hsub : F₁ ⊆ F
  C : Finset E
  hinc : ∀ x, incident G x (H.spoke b r x)
  hCF : C ⊆ F₁
  hCσ : ∀ f ∈ C, H.spoke b r (G.src f) ∈ F₁ ∧
    G.weight (H.spoke b r (G.src f)) ≤ max (G.weight e) (pE G (H.spoke b r) e) ∧
    H.spoke b r (G.dst f) ∈ F₁ ∧
    G.weight (H.spoke b r (G.dst f)) ≤ max (G.weight e) (pE G (H.spoke b r) e)
  heσ : H.spoke b r (G.src e) ∈ F₁ ∧
    G.weight (H.spoke b r (G.src e)) ≤ max (G.weight e) (pE G (H.spoke b r) e) ∧
    H.spoke b r (G.dst e) ∈ F₁ ∧
    G.weight (H.spoke b r (G.dst e)) ≤ max (G.weight e) (pE G (H.spoke b r) e)
  hconn : Conn (portalGraph G (H.spoke b r)) (belowLe G C (G.weight e))
    (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e))

namespace StepDataP

variable {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-- The recorded action at the slot is the preferred action of the round state. -/
theorem hpref (D : StepDataP (G := G) H e F F₁ b r) :
    ¬ prefFind G (H.spoke b r) (H.forest b r) e := by
  have h : actOf G (H.spoke b r) (H.forest b r) e = Pref.project :=
    (D.hcons e b r).symm.trans D.hproj
  intro hf
  rw [actOf_find hf] at h
  exact Pref.noConfusion h

/-- On the slot's block the whole action row of `e` is `actOf` of the frozen spoke vector. -/
theorem haction (D : StepDataP (G := G) H e F F₁ b r) :
    ∀ i, H.pref e b i = actOf G (H.spoke b r) (H.forest b i) e := by
  intro i
  rw [D.hcons e b i, D.hfroz i]

/-- The child's return connection gives the parent connection of `e`'s ends. -/
theorem conn (D : StepDataP (G := G) H e F F₁ b r) :
    Conn G (belowLe G F₁ (max (G.weight e) (pE G (H.spoke b r) e)))
      (G.src e) (G.dst e) :=
  conn_of_childReturn D.hCF D.hinc D.hCσ D.heσ D.hconn

/-- **The per-level identification, single level.** -/
theorem step_error (D : StepDataP (G := G) H e F F₁ b r) (est : E → Pref)
    (hnot : ¬ supported G F e) :
    error (H.pref e) (fun _ => est e) (b, r) :=
  lemma37_project_error (F₁ := F) (Fre := F₁) (σ := H.spoke b r) (F := H.forest b)
    (e := e) (b := b) (r := r) (H.pref e) (fun _ => est e)
    D.haction D.hpref D.hret D.hsub D.conn hnot

/-- **The slot is a bad round** — Lemma 3.7's conclusion from a portal-side child return. -/
theorem badFor (D : StepDataP (G := G) H e F F₁ b r) (hnot : ¬ supported G F e) :
    H.badFor e (b, r) := by
  rcases D.step_error (fun e' => H.pref e' b r) hnot with h | h
  · exact h
  · exact absurd rfl h

end StepDataP

/-! ## `DriverCall` 层的三条包装（与第 124 批一一对应） -/

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **The per-edge sentence from one portal-level datum per edge.** -/
theorem badFor_of_stepsOnP (R : DriverCall G P E₀ t) (F₁ : E → Finset E)
    (D : ∀ (e : E), e ∈ E₀ →
      StepDataP (G := G) R.history e R.roundData.F (F₁ e) (R.sched e).1 (R.sched e).2) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.history.badFor e (R.sched e) :=
  fun e he hnot => (D e he).badFor hnot

/-- **`EvidenceOn` from per-edge portal-level data.** -/
noncomputable def evidenceOn_of_stepsP (R : DriverCall G P E₀ t) (F₁ : E → Finset E)
    (D : ∀ (e : E), e ∈ E₀ →
      StepDataP (G := G) R.history e R.roundData.F (F₁ e) (R.sched e).1 (R.sched e).2)
    (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card)
    (hgood : ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    EvidenceOn R :=
  evidenceOn_of_good_schedule_badFor R e₀ hB hP0 hgood
    (badFor_of_stepsOnP R F₁ D)

/-- **§3.5's per-call bound from per-edge portal-level data.** -/
theorem card_U_le_number_bound_of_stepsP (R : DriverCall G P E₀ t) (F₁ : E → Finset E)
    (D : ∀ (e : E), e ∈ E₀ →
      StepDataP (G := G) R.history e R.roundData.F (F₁ e) (R.sched e).1 (R.sched e).2)
    (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card) (ht : 2 ≤ t)
    (hgood : ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_badFor R e₀ hB hP0 ht hgood
    (badFor_of_stepsOnP R F₁ D)

end DriverCall

/-! ## 见证：子返回一条平行轻边的连接 -/

namespace PortalChildDemo

/-- 4 顶点 4 边：`e0 = 0–1` 权 1、`e1 = 2–3` 权 1、`e2 = 1–2` 权 5（被跟踪的重边）、
`e3 = 1–2` 权 2（子返回的平行轻边）。 -/
def GC : WGraph (Fin 4) (Fin 4) where
  endpoints e :=
    if e = 0 then (0, 1) else if e = 1 then (2, 3) else (1, 2)
  weight e := if e = 0 ∨ e = 1 then (1 : ℝ) else if e = 2 then 5 else 2

theorem GC_src0 : GC.src (0 : Fin 4) = 0 := by decide
theorem GC_dst0 : GC.dst (0 : Fin 4) = 1 := by decide
theorem GC_src1 : GC.src (1 : Fin 4) = 2 := by decide
theorem GC_dst1 : GC.dst (1 : Fin 4) = 3 := by decide
theorem GC_src2 : GC.src (2 : Fin 4) = 1 := by decide
theorem GC_dst2 : GC.dst (2 : Fin 4) = 2 := by decide
theorem GC_src3 : GC.src (3 : Fin 4) = 1 := by decide
theorem GC_dst3 : GC.dst (3 : Fin 4) = 2 := by decide

theorem GC_w0 : GC.weight (0 : Fin 4) = 1 := rfl
theorem GC_w1 : GC.weight (1 : Fin 4) = 1 := rfl
theorem GC_w2 : GC.weight (2 : Fin 4) = 5 := rfl
theorem GC_w3 : GC.weight (3 : Fin 4) = 2 := rfl

/-- 辐条：`σ(0) = σ(1) = e0`（`π(1) = 0`），`σ(2) = σ(3) = e1`（`π(2) = 3`）。 -/
def σC : Fin 4 → Fin 4 := fun x => if x = 0 ∨ x = 1 then 0 else 1

theorem σC_0 : σC (0 : Fin 4) = 0 := by decide
theorem σC_1 : σC (1 : Fin 4) = 0 := by decide
theorem σC_2 : σC (2 : Fin 4) = 1 := by decide
theorem σC_3 : σC (3 : Fin 4) = 1 := by decide

/-- 每条辐条都真的接在自己的顶点上。 -/
theorem incC : ∀ x : Fin 4, incident GC x (σC x) := by
  intro x
  fin_cases x
  · change incident GC 0 (σC 0)
    rw [σC_0]; exact Or.inl GC_src0
  · change incident GC 1 (σC 1)
    rw [σC_1]; exact Or.inr GC_dst0
  · change incident GC 2 (σC 2)
    rw [σC_2]; exact Or.inl GC_src1
  · change incident GC 3 (σC 3)
    rw [σC_3]; exact Or.inr GC_dst1

/-- 子返回边 `C = {3}` 不含被跟踪的 `e = 2`：连接是**另一条**边给出的，不是 `e` 自己。 -/
theorem GC_two_not_mem_C : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide

/-- `C` 内边的两端辐条在 `F₁ = {0, 1, 3}` 里且不重于 `max (w 2) (pE 2) = 5`。 -/
theorem GC_hCσ : ∀ f ∈ ({3} : Finset (Fin 4)),
    σC (GC.src f) ∈ ({0, 1, 3} : Finset (Fin 4)) ∧
      GC.weight (σC (GC.src f)) ≤ max (GC.weight 2) (pE GC σC 2) ∧
      σC (GC.dst f) ∈ ({0, 1, 3} : Finset (Fin 4)) ∧
      GC.weight (σC (GC.dst f)) ≤ max (GC.weight 2) (pE GC σC 2) := by
  intro f hf
  simp only [Finset.mem_singleton] at hf
  subst hf
  refine ⟨by decide, ?_, by decide, ?_⟩
  · rw [GC_src3, σC_1, GC_w0]
    exact le_trans (by rw [GC_w2]; norm_num) (le_max_left _ _)
  · rw [GC_dst3, σC_2, GC_w1]
    exact le_trans (by rw [GC_w2]; norm_num) (le_max_left _ _)

/-- `e = 2` 两端的辐条也在 `F₁` 里且不重于阈值。 -/
theorem GC_heσ : σC (GC.src 2) ∈ ({0, 1, 3} : Finset (Fin 4)) ∧
    GC.weight (σC (GC.src 2)) ≤ max (GC.weight 2) (pE GC σC 2) ∧
    σC (GC.dst 2) ∈ ({0, 1, 3} : Finset (Fin 4)) ∧
    GC.weight (σC (GC.dst 2)) ≤ max (GC.weight 2) (pE GC σC 2) := by
  refine ⟨by rw [GC_src2, σC_1]; decide, ?_, by rw [GC_dst2, σC_2]; decide, ?_⟩
  · rw [GC_src2, σC_1, GC_w0]
    exact le_trans (by rw [GC_w2]; norm_num) (le_max_left _ _)
  · rw [GC_dst2, σC_2, GC_w1]
    exact le_trans (by rw [GC_w2]; norm_num) (le_max_left _ _)

/-- 子返回：门户图上 `e3` 一步把 `π(1) = 0` 与 `π(2) = 3` 连通（阈值 `w(2) = 5`）。 -/
theorem GC_hconn : Conn (portalGraph GC σC) (belowLe GC ({3} : Finset (Fin 4)) (GC.weight 2))
    (portal GC σC (GC.src 2)) (portal GC σC (GC.dst 2)) := by
  have h : Conn (portalGraph GC σC) (belowLe GC ({3} : Finset (Fin 4)) (GC.weight 2))
      ((portalGraph GC σC).src 3) ((portalGraph GC σC).dst 3) :=
    Conn.step 3 (belowLe_mem.mpr ⟨by decide, by rw [GC_w3]; rw [GC_w2]; norm_num⟩)
  rw [src_portalGraph, dst_portalGraph] at h
  exact h

/-- **主引理在见证图上求值**：`F₁ = {0, 1, 3}` 在阈值 5 上把 `e2` 的两端 1、2 连通。 -/
theorem demo_childReturn :
    Conn GC (belowLe GC ({0, 1, 3} : Finset (Fin 4)) (max (GC.weight 2) (pE GC σC 2)))
      (GC.src 2) (GC.dst 2) :=
  conn_of_childReturn (C := {3}) (F₁ := {0, 1, 3}) (e := 2) (σ := σC)
    (by decide) incC GC_hCσ GC_heσ GC_hconn

/-- 结论在见证图上直接读出：走道 `1 —e3→ 2`（`e3` 就在 `F₁≤5` 内，且与被跟踪的 `e2` 平行）。 -/
theorem demo_childReturn_direct :
    Conn GC (belowLe GC ({0, 1, 3} : Finset (Fin 4)) (max (GC.weight 2) (pE GC σC 2)))
      (GC.src 2) (GC.dst 2) := by
  have he3 : (3 : Fin 4) ∈ belowLe GC ({0, 1, 3} : Finset (Fin 4))
      (max (GC.weight 2) (pE GC σC 2)) :=
    belowLe_mem.mpr ⟨by decide, by rw [GC_w3]; exact le_trans (by rw [GC_w2]; norm_num) (le_max_left _ _)⟩
  have hstep3 : Conn GC (belowLe GC ({0, 1, 3} : Finset (Fin 4)) (max (GC.weight 2) (pE GC σC 2)))
      (GC.src 3) (GC.dst 3) := Conn.step 3 he3
  simpa [GC_src2, GC_dst2, GC_src3, GC_dst3] using hstep3

end PortalChildDemo

end DLMST