/-
# §4's answer as a §3.6 call (boundary B1, the root)

`ContractStrategy` records that the contraction recursion's *inner* nodes cannot be `CallOut` nodes:
the cross edges are unsupported (`crossE_subset_unsupp`), while `CallOut.hUkid` keeps child inputs
away from `unsupp`.  This file closes the one direction that does go through — the **root**.

The key observation is Fact 2.5 at `S = E₀`, with no connectivity needed: an MSF of `G[E₀]` supports
*every* edge of `E₀`, because each edge is itself a witness at its own weight.  So if `F` is the
algorithm's answer (`answerMST`), then `unsupp G F ∩ E₀ = ∅`: the instance has **zero** unsupported
edges for the returned forest.

Consequently `answerMST` fills a genuine `CallOut` with

* `F` — the answer,
* `U(F) = ∅`,
* `drop = E₀ \ F` — the supported edges outside the answer, all legitimately discarded,
* no children (`ι = Empty`).

Every field is a theorem, and `display_of_callout` (Lemma 1.2 at a call) then applies with the error
term `|U| + Σ|Eᵢ| = 0`.  The display's left-hand side becomes `|F| ≤ ε|E₀| + C√(|E₀||P|)`, which on a
connected instance is sharper than what the paper needs.

This is deliberately *not* a claim that B1 is closed.  §3.6's display counts only `F`, `U` and the
children's inputs; a call that drops all supported edges and has no children meets it trivially, and
the display's whole content — the recursion on unsupported edges — lives exactly where §4 puts the
cross edges.  The machine-checked content is the precise statement that the §3.6 record is *not*
inconsistent with §4's output at the root, so the interface mismatch is confined to the children.
-/
import DLMST.Algorithm
import DLMST.Procedure

open Classical

namespace DLMST

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## An MSF supports its whole instance -/

/-- **Fact 2.5 at `S = E₀`, squared away**: every edge of the instance is supported by any MSF of the
instance.  The witness is the edge itself — `e ∈ E₀` and `w(e) ≤ w(e)` — so no connectivity of `G`
is involved. -/
theorem IsMSFOf.supported_of_mem {S F : Finset E} (hT : IsMSFOf G S F) {e : E} (he : e ∈ S) :
    supported G F e :=
  IsMSFOf.below_span hT (Conn.step e (belowLe_mem.mpr ⟨he, le_rfl⟩))

/-- **The instance's unsupported set is empty** for an MSF of the instance. -/
theorem IsMSFOf.unsupp_inter_eq_empty {S F : Finset E} (hT : IsMSFOf G S F) :
    unsupp G F ∩ S = ∅ := by
  ext e
  constructor
  · intro he
    rw [Finset.mem_inter, mem_unsupp] at he
    exact (he.1 (IsMSFOf.supported_of_mem hT he.2)).elim
  · intro he
    simp at he

/-! ## The call -/

namespace RootCall

/-- **The root call**: §4's `answerMST` on the instance, with no children and every supported edge
outside the answer discarded. -/
noncomputable def ofAnswer (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) : CallOut G Empty where
  P := P
  E₀ := E₀
  F := answerMST G P E₀ hPE hP hconn
  kidE := fun i => i.elim
  kidV := fun i => i.elim
  drop := E₀ \ answerMST G P E₀ hPE hP hconn
  hFsub := (answerMST_isMSFOf G P E₀ hPE hP hconn).1.2.1
  hforest := (answerMST_isMSFOf G P E₀ hPE hP hconn).1.1
  hFcard := by
    have h := answerMST_card G P E₀ hPE hP hconn
    omega
  hkidE := fun i => i.elim
  hkidV := fun i => i.elim
  hkidEdisj := fun i => i.elim
  hFkid := fun i => i.elim
  hUkid := fun i => i.elim
  hdropE := Finset.sdiff_subset
  hdrop_supp := fun e he =>
    IsMSFOf.supported_of_mem (answerMST_isMSFOf G P E₀ hPE hP hconn)
      (Finset.mem_sdiff.mp he).1
  hFdrop := Finset.disjoint_sdiff
  hUdrop := by
    rw [IsMSFOf.unsupp_inter_eq_empty (answerMST_isMSFOf G P E₀ hPE hP hconn)]
    simp
  hkid_drop := fun i => i.elim
  hcover := by
    intro e he
    by_cases h : e ∈ answerMST G P E₀ hPE hP hconn
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨he, h⟩)))
  hshrink := by simp

theorem ofAnswer_F (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    (ofAnswer G P E₀ hPE hP hconn).F = answerMST G P E₀ hPE hP hconn := rfl

theorem ofAnswer_drop (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    (ofAnswer G P E₀ hPE hP hconn).drop = E₀ \ answerMST G P E₀ hPE hP hconn := rfl

/-- **Zero unsupported edges** at the root. -/
theorem ofAnswer_U (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    (ofAnswer G P E₀ hPE hP hconn).U = ∅ :=
  IsMSFOf.unsupp_inter_eq_empty (answerMST_isMSFOf G P E₀ hPE hP hconn)

/-- **No child input** at the root. -/
theorem ofAnswer_kidE_sum (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    (∑ i : Empty, ((ofAnswer G P E₀ hPE hP hconn).kidE i).card) = 0 := by
  simp

/-- The four-bucket partition at the root is the trivial one: the answer plus the discarded supported
edges exhaust the instance. -/
theorem ofAnswer_partition (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    (answerMST G P E₀ hPE hP hconn).card +
        (E₀ \ answerMST G P E₀ hPE hP hconn).card = E₀.card := by
  have h := (ofAnswer G P E₀ hPE hP hconn).partition_eq
  simp only [ofAnswer_U, ofAnswer_kidE_sum, Finset.card_empty, Nat.add_zero] at h
  exact h

/-- **`|P| ≤ 2|E₀|` on a connected instance of at least two vertices** — the display's shape
hypothesis, derived from `|F| = |P| - 1 ⊆ E₀`. -/
theorem two_mul_cardE_ge_cardP (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) (h2 : 2 ≤ P.card) :
    (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) := by
  have hcard := answerMST_card G P E₀ hPE hP hconn
  have hsub := (answerMST_isMSFOf G P E₀ hPE hP hconn).1.2.1
  have hle : (answerMST G P E₀ hPE hP hconn).card ≤ E₀.card :=
    Finset.card_le_card hsub
  have h1 : 1 ≤ (answerMST G P E₀ hPE hP hconn).card := by omega
  have hE : 1 ≤ E₀.card := le_trans h1 hle
  have hEm : 1 ≤ (E₀.card : ℝ) := by exact_mod_cast hE
  have hPm : (P.card : ℝ) = ((answerMST G P E₀ hPE hP hconn).card : ℝ) + 1 := by
    have hnat : P.card = (answerMST G P E₀ hPE hP hconn).card + 1 := by omega
    exact_mod_cast hnat
  have hFm : ((answerMST G P E₀ hPE hP hconn).card : ℝ) ≤ (E₀.card : ℝ) := by
    exact_mod_cast hle
  linarith

/-- **The §3.6 display (Lemma 1.2 at a call) at the root**, with the error term identically zero:
`|F| ≤ ε|E₀| + (√2 + γ²·40000)√(|E₀||P|)`. -/
theorem ofAnswer_display (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hγε : 16 ≤ ε * γ)
    (hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ)) :
    ((answerMST G P E₀ hPE hP hconn).card : ℝ) ≤
      ε * (E₀.card : ℝ) +
        (Real.sqrt 2 + γ ^ 2 * 40000) *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
  have h := display_of_callout (G := G) (ofAnswer G P E₀ hPE hP hconn) hγ hε hγε hnm (by
    rw [ofAnswer_U, ofAnswer_kidE_sum]
    simp only [Nat.cast_zero, add_zero]
    positivity)
  simp only [ofAnswer_U, ofAnswer_kidE_sum, Finset.card_empty, Nat.cast_zero, add_zero] at h
  exact h

/-- The same, with the display's shape hypothesis supplied by connectivity and `2 ≤ |P|`. -/
theorem ofAnswer_display' (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) (h2 : 2 ≤ P.card)
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hγε : 16 ≤ ε * γ) :
    ((answerMST G P E₀ hPE hP hconn).card : ℝ) ≤
      ε * (E₀.card : ℝ) +
        (Real.sqrt 2 + γ ^ 2 * 40000) *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) :=
  ofAnswer_display G P E₀ hPE hP hconn hγ hε hγε
    (two_mul_cardE_ge_cardP G P E₀ hPE hP hconn h2)

/-! ## The demo on `G4` -/

namespace Demo

theorem G4_U :
    (ofAnswer G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
      stop_hPE stop_hP ActivationBdDemo.G4_conn_root).U = ∅ :=
  ofAnswer_U G4 _ _ _ _ _

theorem G4_display :
    ((answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
        stop_hPE stop_hP ActivationBdDemo.G4_conn_root).card : ℝ) ≤
      4 * 3 + (Real.sqrt 2 + 4 ^ 2 * 40000) * Real.sqrt (3 * 4) := by
  have h := ofAnswer_display' (G := G4) (P := Finset.univ) (E₀ := Finset.univ)
    stop_hPE stop_hP ActivationBdDemo.G4_conn_root (by decide)
    (γ := 4) (ε := 4) (by norm_num) (by norm_num) (by norm_num)
  simpa [Finset.card_univ, Fintype.card_fin] using h

end Demo

end RootCall

end DLMST