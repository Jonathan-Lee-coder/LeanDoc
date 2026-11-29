/-
# Termination of the phase chain, hence an unconditional stopping tower

Batches 147–148 left one process premise in the stopping-tower route: `hspanEx`, the existence of
a depth whose *first* phase spans (the paper's termination of the phase chain).  This file proves
it — from connectivity and the cardinality bound `|P| ≤ 4^D`, nothing else.

The mechanism is a dichotomy on each level: either its first phase spans, or it does not.  If no
level `≤ D` spans, then every level's phase-1 chain leaves `≥ 2` components
(`two_le_compCountOn_of_not_spans`), which is exactly `hnext`; activation below `D` follows from
connectivity (`tower_hact_bd_of_root_conn`), the levels quarter
(`four_mul_lvlVerts_succ_le_bd`), and `|P| ≤ 4^D` forces `|lvlVerts D| ≤ 1`
(`lvlVerts_card_le_one_of_le_pow_bd`) — and then phase 1 at `D` spans trivially.  Contradiction:
some spanning level exists.  Taking `D = Nat.log 4 |P| + 1` gives the depth outright.

Consequently:

* `mst_main_terminate` — a connected instance has an MSF with `|F| ≤ |P| - 1`, with **no**
  activation, stopping, or termination hypothesis: only `hPE`, `hP`, `hconn`;
* `contractDisplay_terminate` — the four-conjunct §4 display, with the depth produced internally.

Bookkeeping: this closes the stopping route's premises (§4 stopping display + phase-1 bottom), it
does not close B1's §3.6↔§4 interface nor B2 (no RAM model); the result coincides with batch 113's
unconditional `mst_main_connected`, now with the quartering/stop display attached.
-/
import DLMST.PhaseStopFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

open Classical

/-! ## Small levels span -/

set_option linter.unusedSectionVars false in
/-- A level with at most one vertex is spanned by any edge set. -/
theorem spans_of_card_le_one {G : WGraph V E} {P : Finset V} {F : Finset E}
    (h : P.card ≤ 1) : ∀ u ∈ P, ∀ w ∈ P, Conn G F u w := by
  intro u hu w hw
  have huw : u = w := Finset.card_le_one.mp h u hu w hw
  subst huw
  exact Conn.refl u

/-- **The phase chain terminates**: from connectivity and `|P| ≤ 4^D`, some level `≤ D` has a
spanning first phase.  If not, the non-degeneracy `hnext` holds everywhere, activation is derived,
the levels quarter to `|lvlVerts D| ≤ 1`, and phase 1 at `D` spans after all. -/
theorem spans_phaseChain_exists {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) (D : ℕ) (hpow : P.card ≤ 4 ^ D) :
    ∃ D', ∀ u ∈ lvlVerts G P E₀ D', ∀ w ∈ lvlVerts G P E₀ D',
      Conn (lvlGraph G P E₀ D') (phaseChain (lvlGraph G P E₀ D') (lvlE G P E₀ D') 1) u w := by
  by_contra h
  have h' : ∀ d, ¬ ∀ u ∈ lvlVerts G P E₀ d, ∀ w ∈ lvlVerts G P E₀ d,
      Conn (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1) u w :=
    fun d hsp => h ⟨d, hsp⟩
  have hnext : ∀ d < D, 2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
      (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1) :=
    fun d _ => two_le_compCountOn_of_not_spans (Finset.card_pos.mp (lvlVerts_pos hP d)) (h' d)
  have hact := tower_hact_bd_of_root_conn hPE D hconn (hc_of_phase1 D hnext)
  have hle : (lvlVerts G P E₀ D).card ≤ 1 :=
    lvlVerts_card_le_one_of_le_pow_bd hPE hP D hact hpow
  exact h ⟨D, spans_of_card_le_one hle⟩

/-! ## The unconditional tower -/

/-- **A connected instance has an MSF with at most `|P| - 1` edges — no process premise.**  The
stopping depth is `Nat.log 4 |P| + 1`; termination is the dichotomy above, the bottom is the
spanning first phase of batch 147. -/
theorem mst_main_terminate {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    ∃ F, IsMSFOf G E₀ F ∧ F.card ≤ P.card - 1 :=
  mst_main_phase1_find hPE hP hconn
    (spans_phaseChain_exists hPE hP hconn (Nat.log 4 P.card + 1)
      (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) P.card)))

/-- **The whole four-conjunct display with the depth produced internally**: MSF, weight telescope,
`4|P| + 3|B|` cardinality bound, per-level quartering — for every connected instance. -/
theorem contractDisplay_terminate {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    ∃ D, IsMSFOf G E₀
        (answer G P E₀ D (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1)) ∧
      wsum G (answer G P E₀ D (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1)) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) +
          wsum G (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1) ∧
      3 * (answer G P E₀ D (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1)).card ≤
        4 * P.card + 3 * (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1).card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) :=
  contractDisplay_phase1_find hPE hP hconn
    (spans_phaseChain_exists hPE hP hconn (Nat.log 4 P.card + 1)
      (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) P.card)))

/-! ## The demo on `G4` -/

namespace TerminationDemo

/-- On `G4` the tower terminates with no stopping data: an MSF with at most three edges. -/
theorem G4_terminate : ∃ F, IsMSFOf G4 (Finset.univ : Finset (Fin 3)) F
    ∧ F.card ≤ (Finset.univ : Finset (Fin 4)).card - 1 :=
  mst_main_terminate stop_hPE stop_hP ActivationBdDemo.G4_conn_root

/-- And the four-conjunct display, depth produced internally. -/
theorem G4_display_terminate : ∃ D, IsMSFOf G4 (Finset.univ : Finset (Fin 3))
      (answer G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) D
        (phaseChain (lvlGraph G4 (Finset.univ : Finset (Fin 4))
          (Finset.univ : Finset (Fin 3)) D)
          (lvlE G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) D) 1)) ∧
    wsum G4 (answer G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) D
        (phaseChain (lvlGraph G4 (Finset.univ : Finset (Fin 4))
          (Finset.univ : Finset (Fin 3)) D)
          (lvlE G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) D) 1)) =
      Finset.sum (Finset.range D) (fun j => wsum G4 (lvlForest G4
        (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) j)) +
        wsum G4 (phaseChain (lvlGraph G4 (Finset.univ : Finset (Fin 4))
          (Finset.univ : Finset (Fin 3)) D)
          (lvlE G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) D) 1) ∧
    3 * (answer G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) D
        (phaseChain (lvlGraph G4 (Finset.univ : Finset (Fin 4))
          (Finset.univ : Finset (Fin 3)) D)
          (lvlE G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) D) 1)).card ≤
      4 * 4 + 3 * (phaseChain (lvlGraph G4 (Finset.univ : Finset (Fin 4))
        (Finset.univ : Finset (Fin 3)) D)
        (lvlE G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) D) 1).card ∧
    (∀ j, j < D → 4 * (lvlVerts G4 (Finset.univ : Finset (Fin 4))
      (Finset.univ : Finset (Fin 3)) (j + 1)).card ≤
      (lvlVerts G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) j).card) :=
  contractDisplay_terminate (G := G4) (P := Finset.univ) (E₀ := Finset.univ)
    stop_hPE stop_hP ActivationBdDemo.G4_conn_root

end TerminationDemo

end DLMST