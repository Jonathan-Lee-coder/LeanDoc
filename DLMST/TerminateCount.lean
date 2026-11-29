/-
# The complete §4 package: bounded stop, MSF, 4/3 display, counting bound

Batch 149 derived termination from connectivity but did not bound the stopping depth, and the
counting bound `tower_work_le_bd` was still stated with the activation premise.  This file puts
them together at the *first spanning level* `D* ≤ log₄|P| + 1`:

* the dichotomy of batch 149, sharpened: some level `≤ log₄|P| + 1` has a spanning first phase
  (`spans_phaseChain_exists_le`);
* `stopData`: at the minimal such level `D*` (well-founded, `Nat.find` on the bounded predicate),
  the tower yields an MSF *and* satisfies the counting bound
  `3·work(D*) ≤ 4|P| + 3·D*·|E₀|` — from `hPE`, `hP`, connectivity only;
* `termination_package`: all six conjuncts at that `D*` — bounded depth, MSF, weight telescope,
  `4|P| + 3|B|` cardinality bound, per-level quartering, work bound.

Bookkeeping: these remove the last premises from §4's *statements* (activation, stopping depth,
termination).  The counting model is the existing `totalWork` (item touches per level) — no RAM
model (B2), and the §3.6 side (B1) and general Lemma 3.7 are untouched.
-/
import DLMST.Termination

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

open Classical

/-! ## Bounded termination -/

/-- **A spanning level exists at or below `D`** whenever `|P| ≤ 4^D` — the sharpened dichotomy:
if no level `≤ D` spans, then activation and quartering force level `D` itself to collapse to one
point, which spans. -/
theorem spans_phaseChain_exists_le {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) (D : ℕ) (hpow : P.card ≤ 4 ^ D) :
    ∃ D', D' ≤ D ∧ ∀ u ∈ lvlVerts G P E₀ D', ∀ w ∈ lvlVerts G P E₀ D',
      Conn (lvlGraph G P E₀ D') (phaseChain (lvlGraph G P E₀ D') (lvlE G P E₀ D') 1) u w := by
  by_contra h
  have h' : ∀ d, d ≤ D → ¬ ∀ u ∈ lvlVerts G P E₀ d, ∀ w ∈ lvlVerts G P E₀ d,
      Conn (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1) u w :=
    fun d hd hsp => h ⟨d, hd, hsp⟩
  have hnext : ∀ d < D, 2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
      (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1) :=
    fun d hd => two_le_compCountOn_of_not_spans
      (Finset.card_pos.mp (lvlVerts_pos hP d)) (h' d (le_of_lt hd))
  have hact := tower_hact_bd_of_root_conn hPE D hconn (hc_of_phase1 D hnext)
  have hle : (lvlVerts G P E₀ D).card ≤ 1 :=
    lvlVerts_card_le_one_of_le_pow_bd hPE hP D hact hpow
  exact h ⟨D, le_rfl, spans_of_card_le_one hle⟩

/-- **Stopping data at the first spanning level**: a depth `D* ≤ log₄|P| + 1`, the tower's answer
there is an MSF, and the work bound holds — with no activation, stopping, or termination
hypothesis. -/
theorem stopData {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    ∃ D, D ≤ stopDepth P ∧
      IsMSFOf G E₀
        (answer G P E₀ D (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1)) ∧
      3 * totalWork (G := G) P E₀ D ≤ 4 * P.card + 3 * (D * E₀.card) := by
  have hpow : P.card ≤ 4 ^ stopDepth P :=
    le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) P.card)
  have hEx := spans_phaseChain_exists_le hPE hP hconn (stopDepth P) hpow
  let D := Nat.find hEx
  have hspec : D ≤ stopDepth P ∧ ∀ u ∈ lvlVerts G P E₀ D, ∀ w ∈ lvlVerts G P E₀ D,
      Conn (lvlGraph G P E₀ D) (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1) u w :=
    Nat.find_spec hEx
  have hnext : ∀ d < D, 2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
      (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1) := by
    intro d hd
    have hnot := Nat.find_min hEx hd
    have hns : ¬ ∀ u ∈ lvlVerts G P E₀ d, ∀ w ∈ lvlVerts G P E₀ d,
        Conn (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1) u w :=
      fun hsp => hnot ⟨le_trans (le_of_lt hd) hspec.1, hsp⟩
    exact two_le_compCountOn_of_not_spans (Finset.card_pos.mp (lvlVerts_pos hP d)) hns
  have hact := tower_hact_bd_of_root_conn hPE D hconn (hc_of_phase1 D hnext)
  exact ⟨D, hspec.1,
    tower_msf_of_phase1_span hPE hP D hact hspec.2,
    tower_work_le_bd hPE D hact le_rfl⟩

/-- **The full §4 package at the first spanning level**: bounded depth, MSF, weight telescope,
`4|P| + 3|B|` cardinality bound, per-level quartering, and the work bound — six conjuncts, with
only `hPE`, `hP` and connectivity as hypotheses. -/
theorem termination_package {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    ∃ D, D ≤ stopDepth P ∧
      IsMSFOf G E₀
        (answer G P E₀ D (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1)) ∧
      wsum G (answer G P E₀ D (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1)) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) +
          wsum G (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1) ∧
      3 * (answer G P E₀ D (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1)).card ≤
        4 * P.card + 3 * (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1).card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) ∧
      3 * totalWork (G := G) P E₀ D ≤ 4 * P.card + 3 * (D * E₀.card) := by
  have hpow : P.card ≤ 4 ^ stopDepth P :=
    le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) P.card)
  have hEx := spans_phaseChain_exists_le hPE hP hconn (stopDepth P) hpow
  let D := Nat.find hEx
  have hspec : D ≤ stopDepth P ∧ ∀ u ∈ lvlVerts G P E₀ D, ∀ w ∈ lvlVerts G P E₀ D,
      Conn (lvlGraph G P E₀ D) (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1) u w :=
    Nat.find_spec hEx
  have hnext : ∀ d < D, 2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
      (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1) := by
    intro d hd
    have hnot := Nat.find_min hEx hd
    have hns : ¬ ∀ u ∈ lvlVerts G P E₀ d, ∀ w ∈ lvlVerts G P E₀ d,
        Conn (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1) u w :=
      fun hsp => hnot ⟨le_trans (le_of_lt hd) hspec.1, hsp⟩
    exact two_le_compCountOn_of_not_spans (Finset.card_pos.mp (lvlVerts_pos hP d)) hns
  have hact := tower_hact_bd_of_root_conn hPE D hconn (hc_of_phase1 D hnext)
  obtain ⟨hmsf, hwsum, hcard, hquart⟩ :=
    contractDisplay_bottom (G := G) hPE hP D hact _
      (phaseChain_one_msf_of_spanning (G := lvlGraph G P E₀ D) (P := lvlVerts G P E₀ D)
        (S := lvlE G P E₀ D) (lvl_hPE hPE D) (lvlVerts_pos hP D) hspec.2)
  exact ⟨D, hspec.1, hmsf, hwsum, hcard, hquart, tower_work_le_bd hPE D hact le_rfl⟩

/-! ## The demo on `G4` -/

namespace TerminateCountDemo

/-- On `G4`: a stopping depth `≤ 2` with an MSF of at most three edges and the work bound. -/
theorem G4_stopData : ∃ D, D ≤ 2 ∧ ∃ F, IsMSFOf G4 (Finset.univ : Finset (Fin 3)) F
    ∧ F.card ≤ (Finset.univ : Finset (Fin 4)).card - 1
    ∧ 3 * totalWork (G := G4) (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) D
        ≤ 4 * 4 + 3 * (D * 3) := by
  obtain ⟨D, hD, hmsf, hwork⟩ :=
    stopData (G := G4) (P := Finset.univ) (E₀ := Finset.univ)
      stop_hPE stop_hP ActivationBdDemo.G4_conn_root
  have hD2 : D ≤ 2 := by
    have h := hD
    have hsd : stopDepth (Finset.univ : Finset (Fin 4)) = 2 := by decide
    rwa [hsd] at h
  exact ⟨D, hD2, _, hmsf, msf_card_le_sub_one stop_hPE stop_hP hmsf, hwork⟩

end TerminateCountDemo

end DLMST