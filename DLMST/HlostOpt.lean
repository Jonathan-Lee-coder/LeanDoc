import DLMST.InstanceHistory
import DLMST.OptCount

/-!
# 第四百七十三批：`hlost` 的 `Option` 侧——无 `[Nonempty E]` 的 Lemma 3.10／3.11

`InstanceHistory` 把 Lemma 3.10／3.11 焊到实例 `(P, E₀)` 上，但史是全 `E` 值（辐条缺失用默认边
`e₀` 命名）。`OptCount` 的 `HistoryOpt` 把 ⊥ 作 `none` 一等化，可 `lemma311_onOpt` 为了回到
`History` 又用了 `Classical.arbitrary E`（即 `[Nonempty E]`）。

本批把这层默认边彻底去掉：

* `spokeValSet`／`card_spokeValSet` —— 一个顶点处的合法 `Option` 辐条取值（`none` 或入射实例边），
  基数 `deg_{E₀}(v) + 1`；
* `SpokeOKOpt`／`card_spokeOKOpt_le`／`card_spokeSeqsOpt_le` —— `Option` 辐条向量的计数
  `≤ ∏_{v∈P}(deg_{E₀}(v)+1)`，**不需要默认边、不需要 `e₀ : E`**（`v ∉ P` 处由 `hends` 强制 `none`）；
* `LegalOpt`／`card_historiesOpt_le`／`log_card_historiesOpt_le` —— 实例版 Lemma 3.10（`Option` 史）；
* `lemma311_onOpt'` —— Lemma 3.11（`Option` 史）。`E₀ ≠ ∅` 时取 `e₀ ∈ E₀` 编码回 `History`
  调用 `InstanceCount.lemma311_on`；`E₀ = ∅` 时 `lostOn = 0` 平凡。**全程无 `[Nonempty E]`**；
* `exists_good_scheduleOpt` —— 对所有合法 `Option` 史同时好的调度，形如 `(2√2+4)t²√(|E₀||P|)+2|E₀|/t`。

**边界（诚实）**：本批是 Lemma 3.10／3.11 的 `Option` 重述与去实例化；它不消除终定理表面上的
`hmono`（调度与权序相容，属建模层的额外假设，论文不要求），也不动义务 4。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-! ## 一个顶点的合法 `Option` 辐条取值 -/

/-- 顶点 `v` 处的合法 `Option` 辐条取值：缺失（`none`）或一条入射的实例边。 -/
noncomputable def spokeValSet (E₀ : Finset E) (v : V) : Finset (Option E) :=
  insert none ((E₀.filter (incident G v)).image some)

theorem mem_spokeValSet {E₀ : Finset E} {v : V} {x : Option E} :
    x ∈ spokeValSet (G := G) E₀ v ↔
      x = none ∨ ∃ e ∈ E₀.filter (incident G v), x = some e := by
  unfold spokeValSet
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (h | ⟨e, he, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, hx.symm⟩
  · rintro (h | ⟨e, he, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, hx.symm⟩

theorem card_spokeValSet (E₀ : Finset E) (v : V) :
    (spokeValSet (G := G) E₀ v).card = degOn G E₀ v + 1 := by
  unfold spokeValSet degOn
  have hnone : none ∉ (E₀.filter (incident G v)).image (some : E → Option E) := by
    intro h
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
    exact Option.some_ne_none e he
  rw [Finset.card_insert_of_notMem hnone,
    Finset.card_image_of_injective _ (fun a b h => Option.some.inj h)]

/-! ## Lemma 3.10：`Option` 辐条向量 -/

/-- **合法实例辐条向量（`Option` 版）**：每个分量是 `none` 或一条入射的实例边
（论文 `δ_{E₀}(v) ∪ {⊥}`，⊥ = `none`）。 -/
def SpokeOKOpt (E₀ : Finset E) (σ : V → Option E) : Prop :=
  ∀ v, σ v = none ∨ ∃ e ∈ E₀, σ v = some e ∧ incident G v e

/-- **`# legal Option spoke vectors ≤ ∏_{v∈P}(deg_{E₀}(v)+1)`**，无默认边。
`v ∉ P` 处只可能 `none`（`hends` 把实例边的两端放在 `P`）。 -/
lemma card_spokeOKOpt_le (P : Finset V) (E₀ : Finset E)
    (hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) :
    Fintype.card {σ : V → Option E // SpokeOKOpt (G := G) E₀ σ} ≤
      ∏ v ∈ P, (degOn G E₀ v + 1) := by
  classical
  have hmem : ∀ (σ : V → Option E), SpokeOKOpt (G := G) E₀ σ → ∀ v ∈ P,
      σ v ∈ spokeValSet (G := G) E₀ v := by
    intro σ hσ v _
    rw [mem_spokeValSet]
    rcases hσ v with h | ⟨e, hE, hs, hinc⟩
    · exact Or.inl h
    · exact Or.inr ⟨e, Finset.mem_filter.mpr ⟨hE, hinc⟩, hs⟩
  have hout : ∀ (σ : V → Option E), SpokeOKOpt (G := G) E₀ σ → ∀ v, v ∉ P → σ v = none := by
    intro σ hσ v hv
    rcases hσ v with h | ⟨e, hE, hs, hinc⟩
    · exact h
    · exfalso
      simp only [incident] at hinc
      rcases hinc with h | h
      · exact hv (h ▸ (hends e hE).1)
      · exact hv (h ▸ (hends e hE).2)
  let f : {σ : V → Option E // SpokeOKOpt (G := G) E₀ σ} →
      (∀ v : ↥P, ↥(spokeValSet (G := G) E₀ v.1)) :=
    fun σ v => ⟨σ.1 v.1, hmem σ.1 σ.2 v.1 v.2⟩
  have hinj : Function.Injective f := by
    intro σ₁ σ₂ h
    refine Subtype.ext (funext fun v => ?_)
    by_cases hv : v ∈ P
    · exact congrArg (fun g => (g ⟨v, hv⟩).1) h
    · rw [hout σ₁.1 σ₁.2 v hv, hout σ₂.1 σ₂.2 v hv]
  calc Fintype.card {σ : V → Option E // SpokeOKOpt (G := G) E₀ σ}
      ≤ Fintype.card (∀ v : ↥P, ↥(spokeValSet (G := G) E₀ v.1)) :=
        Fintype.card_le_of_injective f hinj
    _ = ∏ v : ↥P, (spokeValSet (G := G) E₀ v.1).card := by
        rw [Fintype.card_pi]
        exact Finset.prod_congr rfl fun v _ => Fintype.card_coe _
    _ = ∏ v : ↥P, (degOn G E₀ v.1 + 1) :=
        Finset.prod_congr rfl fun v _ => card_spokeValSet E₀ v.1
    _ = ∏ v ∈ P, (degOn G E₀ v + 1) :=
        Finset.prod_coe_sort (s := P) (f := fun v => degOn G E₀ v + 1)

/-- **实例的 `Option` 辐条序列**：至多 `(∏_{v∈P}(deg_{E₀}(v)+1))^{t²}`。 -/
lemma card_spokeSeqsOpt_le (P : Finset V) (E₀ : Finset E)
    (hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) :
    (Finset.univ.filter (fun σ : Fin t × Fin t → V → Option E =>
      ∀ p, SpokeOKOpt (G := G) E₀ (σ p))).card ≤
      (∏ v ∈ P, (degOn G E₀ v + 1)) ^ (t * t) := by
  rw [card_filter_forall (P := fun σ : V → Option E => SpokeOKOpt (G := G) E₀ σ),
    show Fintype.card (Fin t × Fin t) = t * t from by simp [Fintype.card_prod]]
  exact Nat.pow_le_pow_left (card_spokeOKOpt_le P E₀ hends) _

/-! ## 实例的合法 `Option` 史与 Lemma 3.10 -/

/-- 全 `E` 值史那个 `Fintype` 的 `Option` 版。 -/
def historyOptEquiv :
    HistoryOpt V E t ≃ ((Fin t → Fin t → V → Option E) × (Fin t → Fin t → Finset E) ×
      (E → Fin t → Fin t → Pref)) where
  toFun H := (H.spoke, H.forest, H.pref)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv H := by cases H; rfl
  right_inv p := by rcases p with ⟨s, f, pr⟩; rfl

instance : Fintype (HistoryOpt V E t) :=
  Fintype.ofEquiv _ (historyOptEquiv (V := V) (E := E) (t := t)).symm

/-- **合法实例 `Option` 史**：一致、辐条逐轮合法（`none` 或入射实例边）、森林 ⊆ `E₀` 且 ≤ `|P|−1`。 -/
def LegalOpt (P : Finset V) (E₀ : Finset E) (H : HistoryOpt V E t) : Prop :=
  H.Consistent (G := G) ∧ (∀ b i, SpokeOKOpt (G := G) E₀ (H.spoke b i)) ∧
    ∀ b i, H.forest b i ⊆ E₀ ∧ (H.forest b i).card ≤ P.card - 1

/-- **Lemma 3.10（`Option` 史，实例版）的计数**。 -/
theorem card_historiesOpt_le (P : Finset V) (E₀ : Finset E)
    (hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (Hs : Finset (HistoryOpt V E t))
    (hleg : ∀ H ∈ Hs, LegalOpt (G := G) P E₀ H) :
    Hs.card ≤ (∏ v ∈ P, (degOn G E₀ v + 1)) ^ (t * t) *
      (Nat.choose (E₀.card + (P.card - 1)) (P.card - 1)) ^ (t * t) := by
  classical
  set SP := Finset.univ.filter (fun σ : Fin t × Fin t → V → Option E =>
    ∀ p, SpokeOKOpt (G := G) E₀ (σ p)) with hSP
  set FO := Finset.univ.filter (fun F : Fin t × Fin t → Finset E =>
    ∀ p, F p ⊆ E₀ ∧ (F p).card ≤ P.card - 1) with hFO
  let g : HistoryOpt V E t → (Fin t × Fin t → V → Option E) × (Fin t × Fin t → Finset E) :=
    fun H => (fun p => H.spoke p.1 p.2, fun p => H.forest p.1 p.2)
  have hmaps : Set.MapsTo g ↑Hs ↑(SP.product FO) := by
    intro H hH
    obtain ⟨hcons, hsp, hfo⟩ := hleg H hH
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · rw [hSP, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun p => hsp p.1 p.2⟩
    · rw [hFO, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun p => hfo p.1 p.2⟩
  have hinj : Set.InjOn g ↑Hs := by
    intro H₁ h₁ H₂ h₂ heq
    obtain ⟨s1, f1, p1⟩ := H₁
    obtain ⟨s2, f2, p2⟩ := H₂
    have hsp : s1 = s2 := by
      have h := congrArg Prod.fst heq
      funext b i
      exact congrFun h (b, i)
    have hfo : f1 = f2 := by
      have h := congrArg Prod.snd heq
      funext b i
      exact congrFun h (b, i)
    have hpref : p1 = p2 := by
      funext e b i
      have h1 := (hleg ⟨s1, f1, p1⟩ h₁).1 e b i
      have h2 := (hleg ⟨s2, f2, p2⟩ h₂).1 e b i
      rw [hsp] at h1
      rw [hfo] at h1
      exact h1.trans h2.symm
    rw [hsp, hfo, hpref]
  have h1 := Finset.card_le_card_of_injOn g hmaps hinj
  have h2 : (SP.product FO).card = SP.card * FO.card := Finset.card_product SP FO
  rw [h2] at h1
  exact h1.trans (Nat.mul_le_mul (card_spokeSeqsOpt_le P E₀ hends)
    (card_forestSeqsOn_le E₀ P.card))

/-- **Lemma 3.10（`Option` 史，实例版）的对数形式**：
`log |Hs| ≤ t²(2√(2|E₀||P|) + 4√(|E₀|(|P|−1)))`。 -/
theorem log_card_historiesOpt_le (P : Finset V) (E₀ : Finset E)
    (hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (Hs : Finset (HistoryOpt V E t))
    (hleg : ∀ H ∈ Hs, LegalOpt (G := G) P E₀ H) (hpos : 0 < Hs.card) :
    Real.log (Hs.card : ℝ) ≤ (t : ℝ) ^ 2 *
      (2 * Real.sqrt (2 * (E₀.card : ℝ) * (P.card : ℝ)) +
        4 * Real.sqrt ((E₀.card : ℝ) * (((P.card - 1 : ℕ)) : ℝ))) := by
  classical
  have hpt : (0 : ℝ) < ((∏ v ∈ P, (degOn G E₀ v + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_pos fun v _ => by positivity
  have hct : (0 : ℝ) <
      (Nat.choose (E₀.card + (P.card - 1)) (P.card - 1) : ℝ) := by
    have := Nat.choose_pos (show P.card - 1 ≤ E₀.card + (P.card - 1)
      from Nat.le_add_left _ _)
    exact_mod_cast this
  have hlogP : Real.log (((∏ v ∈ P, (degOn G E₀ v + 1) : ℕ) : ℝ)) =
      ∑ v ∈ P, Real.log ((degOn G E₀ v : ℝ) + 1) := by
    rw [Nat.cast_prod, Real.log_prod (fun v _ => by positivity)]
    exact Finset.sum_congr rfl fun v _ => by push_cast; ring
  have hcard := card_historiesOpt_le P E₀ hends Hs hleg
  have hcardR : (Hs.card : ℝ) ≤
      ((∏ v ∈ P, (degOn G E₀ v + 1) : ℕ) : ℝ) ^ (t * t) *
        ((Nat.choose (E₀.card + (P.card - 1)) (P.card - 1) : ℕ) : ℝ) ^ (t * t) := by
    exact_mod_cast hcard
  have hlog := Real.log_le_log (by exact_mod_cast hpos) hcardR
  have hp1 : (0 : ℝ) < ((∏ v ∈ P, (degOn G E₀ v + 1) : ℕ) : ℝ) ^ (t * t) := pow_pos hpt _
  have hc1 : (0 : ℝ) < ((Nat.choose (E₀.card + (P.card - 1)) (P.card - 1) : ℕ) : ℝ) ^ (t * t) :=
    pow_pos hct _
  rw [Real.log_mul (ne_of_gt hp1) (ne_of_gt hc1), Real.log_pow, Real.log_pow] at hlog
  have hPle : Real.log (((∏ v ∈ P, (degOn G E₀ v + 1) : ℕ) : ℝ)) ≤
      2 * Real.sqrt (2 * (E₀.card : ℝ) * (P.card : ℝ)) := by
    rw [hlogP]
    exact sum_log_degOn_le P E₀
  have hCle : Real.log ((Nat.choose (E₀.card + (P.card - 1)) (P.card - 1) : ℕ) : ℝ) ≤
      4 * Real.sqrt ((E₀.card : ℝ) * (((P.card - 1 : ℕ)) : ℝ)) :=
    log_choose_le _ _
  have ht2 : ((t * t : ℕ) : ℝ) = (t : ℝ) ^ 2 := by push_cast; ring
  calc Real.log (Hs.card : ℝ)
      ≤ ((t * t : ℕ) : ℝ) * Real.log (((∏ v ∈ P, (degOn G E₀ v + 1) : ℕ) : ℝ)) +
          ((t * t : ℕ) : ℝ) * Real.log ((Nat.choose (E₀.card + (P.card - 1))
            (P.card - 1) : ℕ) : ℝ) := hlog
    _ ≤ ((t * t : ℕ) : ℝ) * (2 * Real.sqrt (2 * (E₀.card : ℝ) * (P.card : ℝ))) +
          ((t * t : ℕ) : ℝ) *
            (4 * Real.sqrt ((E₀.card : ℝ) * (((P.card - 1 : ℕ)) : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left hPle (by positivity))
          (mul_le_mul_of_nonneg_left hCle (by positivity))
    _ = (t : ℝ) ^ 2 * (2 * Real.sqrt (2 * (E₀.card : ℝ) * (P.card : ℝ)) +
          4 * Real.sqrt ((E₀.card : ℝ) * (((P.card - 1 : ℕ)) : ℝ))) := by
        rw [ht2]; ring

/-! ## Lemma 3.11：`Option` 史，无 `[Nonempty E]` -/

/-- `encode` 不碰 `pref`，所以 `lostOn` 不变（与 `OptCount` 的同名引理逐字同形，但无实例）。 -/
theorem lostOn_encode' (H : HistoryOpt V E t) (d : V → E) (E₀ : Finset E) (ρ : Sched E t) :
    (H.encode d).lostOn E₀ ρ = H.lostOn E₀ ρ := rfl

/-- **Lemma 3.11（`Option` 史版，无 `[Nonempty E]`）**：`lostOn·log 2 ≤ log|Hs| + 2|E₀|/t`。
`E₀ ≠ ∅` 时取 `e₀ ∈ E₀` 编码回 `History` 用 `lemma311_on`；`E₀ = ∅` 时 `lostOn = 0`。 -/
theorem lemma311_onOpt (ht : 2 ≤ t) (Hs : Finset (HistoryOpt V E t)) (E₀ : Finset E) :
    ∃ ρ : Sched E t, ∀ H ∈ Hs, (H.lostOn E₀ ρ : ℝ) * Real.log 2 ≤
      Real.log (Hs.card : ℝ) + 2 * (E₀.card : ℝ) / (t : ℝ) := by
  classical
  rcases Finset.eq_empty_or_nonempty E₀ with rfl | hE
  · refine ⟨fun _ => (⟨0, by omega⟩, ⟨0, by omega⟩), fun H hH => ?_⟩
    have hlost : H.lostOn (∅ : Finset E) (fun _ => (⟨0, by omega⟩, ⟨0, by omega⟩)) = 0 := by
      unfold HistoryOpt.lostOn
      simp
    rw [hlost, Nat.cast_zero, zero_mul]
    have hc : (1 : ℝ) ≤ (Hs.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨H, hH⟩
    have h1 := Real.log_nonneg hc
    have h2 : (0 : ℝ) ≤ 2 * ((∅ : Finset E).card : ℝ) / (t : ℝ) := by
      have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    linarith
  · obtain ⟨e₀, he₀⟩ := hE
    rcases Nat.eq_zero_or_pos Hs.card with h0 | hpos
    · refine ⟨fun _ => (⟨0, by omega⟩, ⟨0, by omega⟩), fun H hH => ?_⟩
      rw [Finset.card_eq_zero.mp h0] at hH
      exact absurd hH (by simp)
    · let d : V → E := fun _ => e₀
      let Hs' : Finset (History V E t) := Hs.image (fun H => H.encode d)
      obtain ⟨ρ, hρ⟩ := History.lemma311_on (V := V) (E := E) ht Hs' E₀
      refine ⟨ρ, fun H hH => ?_⟩
      have hmem : H.encode d ∈ Hs' := Finset.mem_image.mpr ⟨H, hH, rfl⟩
      have h1 := hρ (H.encode d) hmem
      rw [lostOn_encode'] at h1
      have h3 : (Hs'.card : ℝ) ≤ (Hs.card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      have h4 : Real.log (Hs'.card : ℝ) ≤ Real.log (Hs.card : ℝ) :=
        Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr ⟨H.encode d, hmem⟩) h3
      linarith

/-! ## Lemma 3.11 + 3.10：对所有合法 `Option` 史同时好的调度 -/

/-- 全默认 `Option` 史：处处 `none`，森林空。 -/
noncomputable def canonicalHistoryOpt : HistoryOpt V E t where
  spoke := fun _ _ _ => none
  forest := fun _ _ => ∅
  pref := fun e b i => actOfOpt G (fun _ => none) (∅ : Finset E) e

/-- 全默认史在任意实例上合法。 -/
theorem legalOpt_canonical (P : Finset V) (E₀ : Finset E) :
    LegalOpt (G := G) P E₀ (canonicalHistoryOpt (G := G) (V := V) (E := E) (t := t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e b i
    rfl
  · intro b i v
    exact Or.inl rfl
  · intro b i
    show (∅ : Finset E) ⊆ E₀ ∧ (∅ : Finset E).card ≤ P.card - 1
    exact ⟨Finset.empty_subset _, by simp⟩

/-- **对所有合法 `Option` 史同时好的调度**（Lemma 3.11 + 3.10，实例版，无 `[Nonempty E]`）。 -/
theorem exists_good_scheduleOpt (P : Finset V) (E₀ : Finset E)
    (hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (ht : 2 ≤ t) :
    ∃ ρ : Sched E t, ∀ H : HistoryOpt V E t, LegalOpt (G := G) P E₀ H →
      (H.lostOn E₀ ρ : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ) := by
  classical
  set Hs := Finset.univ.filter (fun H : HistoryOpt V E t => LegalOpt (G := G) P E₀ H) with hHs
  have hleg : ∀ H ∈ Hs, LegalOpt (G := G) P E₀ H := by
    intro H hH
    rw [hHs, Finset.mem_filter] at hH
    exact hH.2
  have hpos : 0 < Hs.card := by
    rw [hHs]
    exact Finset.card_pos.mpr ⟨canonicalHistoryOpt (G := G) (t := t), by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, legalOpt_canonical P E₀⟩⟩
  obtain ⟨ρ, hρ⟩ := lemma311_onOpt ht Hs E₀
  refine ⟨ρ, fun H hH => ?_⟩
  have hmem : H ∈ Hs := by rw [hHs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hH⟩
  have h1 := hρ H hmem
  have hlog := log_card_historiesOpt_le P E₀ hends Hs hleg hpos
  have hm : (0 : ℝ) ≤ (E₀.card : ℝ) := Nat.cast_nonneg _
  have hn1 : (((P.card - 1 : ℕ)) : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast Nat.sub_le P.card 1
  have hsq : Real.sqrt ((E₀.card : ℝ) * (((P.card - 1 : ℕ)) : ℝ)) ≤
      Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hn1 hm)
  have hsq2 : Real.sqrt (2 * (E₀.card : ℝ) * (P.card : ℝ)) =
      Real.sqrt 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
    rw [show 2 * (E₀.card : ℝ) * (P.card : ℝ) =
        2 * ((E₀.card : ℝ) * (P.card : ℝ)) by ring]
    exact Real.sqrt_mul (by norm_num) _
  have hkey : 2 * Real.sqrt (2 * (E₀.card : ℝ) * (P.card : ℝ)) +
      4 * Real.sqrt ((E₀.card : ℝ) * (((P.card - 1 : ℕ)) : ℝ)) ≤
      (2 * Real.sqrt 2 + 4) * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
    rw [hsq2]
    nlinarith [hsq]
  linarith [h1, mul_le_mul_of_nonneg_left hkey (sq_nonneg (t : ℝ))]

end DLMST
