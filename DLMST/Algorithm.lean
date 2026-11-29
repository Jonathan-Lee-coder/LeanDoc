/-
# The algorithm, closed form

Batches 149–151 give, in separate statements: the stop exists at a bounded depth, the tower's
answer there is an MSF, and that MSF has exactly `|P| - 1` edges.  This file rolls them into one
object — the recursion *is* a function of the instance:

  `stopIndex`   — the first spanning level, `Nat.find` inside `log₄|P| + 1`;
  `answerMST`   — the tower's answer at that level (bottom = the level's phase-1 chain);

with the specification

  `answerMST_isMSFOf`  : it is an MSF of `G[E₀]`,
  `answerMST_card`     : it has exactly `|P| - 1` edges,
  `answerMST_three`    : `3|F| ≤ 4|P|`.

All three need only `hPE`, `hP : 0 < |P|` and connectivity of the instance.  This is the §4
headline as a single term; the §3.6 interface (B1), the RAM model (B2) and general Lemma 3.7 are
untouched.
-/
import DLMST.SpanningTree

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

open Classical

/-- The bounded existence of a spanning first-phase level, as a single object (so that `Nat.find`
and `Nat.find_spec` see the same proof). -/
theorem stopEx (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    ∃ D, D ≤ stopDepth P ∧ ∀ u ∈ lvlVerts G P E₀ D, ∀ w ∈ lvlVerts G P E₀ D,
      Conn (lvlGraph G P E₀ D) (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1) u w :=
  spans_phaseChain_exists_le hPE hP hconn (stopDepth P)
    (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) P.card))

/-- The stopping depth of the recursion: the first spanning level. -/
noncomputable def stopIndex (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) : ℕ :=
  Nat.find (stopEx G P E₀ hPE hP hconn)

theorem stopIndex_le (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    stopIndex G P E₀ hPE hP hconn ≤ stopDepth P :=
  (Nat.find_spec (stopEx G P E₀ hPE hP hconn)).1

theorem stopIndex_spans (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    ∀ u ∈ lvlVerts G P E₀ (stopIndex G P E₀ hPE hP hconn),
      ∀ w ∈ lvlVerts G P E₀ (stopIndex G P E₀ hPE hP hconn),
      Conn (lvlGraph G P E₀ (stopIndex G P E₀ hPE hP hconn))
        (phaseChain (lvlGraph G P E₀ (stopIndex G P E₀ hPE hP hconn))
          (lvlE G P E₀ (stopIndex G P E₀ hPE hP hconn)) 1) u w :=
  (Nat.find_spec (stopEx G P E₀ hPE hP hconn)).2

/-- **Minimality**: any spanning level at most `stopDepth P` bounds the stopping depth. -/
theorem stopIndex_le_of_spans (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) {D : ℕ} (hD : D ≤ stopDepth P)
    (hsp : ∀ u ∈ lvlVerts G P E₀ D, ∀ w ∈ lvlVerts G P E₀ D,
      Conn (lvlGraph G P E₀ D) (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1) u w) :
    stopIndex G P E₀ hPE hP hconn ≤ D :=
  Nat.find_min' (stopEx G P E₀ hPE hP hconn) ⟨hD, hsp⟩

/-- **The stopping depth is the least spanning level**: `stopIndex = D` exactly when level `D`
spans (inside the depth budget) and no smaller level does. -/
theorem stopIndex_eq_iff (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) {D : ℕ} :
    stopIndex G P E₀ hPE hP hconn = D ↔
      (D ≤ stopDepth P ∧ ∀ u ∈ lvlVerts G P E₀ D, ∀ w ∈ lvlVerts G P E₀ D,
        Conn (lvlGraph G P E₀ D) (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1) u w) ∧
      ∀ m < D, ¬(m ≤ stopDepth P ∧ ∀ u ∈ lvlVerts G P E₀ m,
        ∀ w ∈ lvlVerts G P E₀ m,
        Conn (lvlGraph G P E₀ m) (phaseChain (lvlGraph G P E₀ m) (lvlE G P E₀ m) 1) u w) :=
  Nat.find_eq_iff (stopEx G P E₀ hPE hP hconn)

/-- The algorithm's answer: the tower at the first spanning level, bottom the phase-1 chain. -/
noncomputable def answerMST (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) : Finset E :=
  answer G P E₀ (stopIndex G P E₀ hPE hP hconn)
    (phaseChain (lvlGraph G P E₀ (stopIndex G P E₀ hPE hP hconn))
      (lvlE G P E₀ (stopIndex G P E₀ hPE hP hconn)) 1)

/-- **The algorithm returns an MSF of the instance.** -/
theorem answerMST_isMSFOf (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    IsMSFOf G E₀ (answerMST G P E₀ hPE hP hconn) := by
  have hnext : ∀ d < stopIndex G P E₀ hPE hP hconn,
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1) := by
    intro d hd
    have hnot := Nat.find_min (stopEx G P E₀ hPE hP hconn) hd
    have hns : ¬ ∀ u ∈ lvlVerts G P E₀ d, ∀ w ∈ lvlVerts G P E₀ d,
        Conn (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1) u w :=
      fun hsp => hnot ⟨le_trans (le_of_lt hd) (stopIndex_le G P E₀ hPE hP hconn), hsp⟩
    exact two_le_compCountOn_of_not_spans (Finset.card_pos.mp (lvlVerts_pos hP d)) hns
  exact tower_msf_of_phase1_span hPE hP _
    (tower_hact_bd_of_root_conn hPE _ hconn (hc_of_phase1 _ hnext))
    (stopIndex_spans G P E₀ hPE hP hconn)

/-- **The algorithm's answer is a spanning tree**: exactly `|P| - 1` edges. -/
theorem answerMST_card (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    (answerMST G P E₀ hPE hP hconn).card = P.card - 1 :=
  card_eq_card_sub_one_of_isMSFOf_conn hPE hP hconn
    (answerMST_isMSFOf G P E₀ hPE hP hconn)

/-- **The `4/3` bound for the algorithm's output.** -/
theorem answerMST_three (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    3 * (answerMST G P E₀ hPE hP hconn).card ≤ 4 * P.card := by
  have h := answerMST_card G P E₀ hPE hP hconn
  omega

/-! ## The demo on `G4` -/

namespace AlgorithmDemo

theorem G4_answer_msf :
    IsMSFOf G4 (Finset.univ : Finset (Fin 3))
      (answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
        stop_hPE stop_hP ActivationBdDemo.G4_conn_root) :=
  answerMST_isMSFOf G4 _ _ _ _ _

/-- On `G4` the algorithm's answer has exactly `4 - 1 = 3` edges. -/
theorem G4_answer_card :
    (answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
      stop_hPE stop_hP ActivationBdDemo.G4_conn_root).card = 3 := by
  have h := answerMST_card G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
    stop_hPE stop_hP ActivationBdDemo.G4_conn_root
  simpa using h

theorem G4_answer_three : 3 * (answerMST G4 (Finset.univ : Finset (Fin 4))
    (Finset.univ : Finset (Fin 3)) stop_hPE stop_hP ActivationBdDemo.G4_conn_root).card
    ≤ 4 * 4 :=
  answerMST_three G4 _ _ _ _ _

end AlgorithmDemo

end DLMST