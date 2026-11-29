/-
# The tower picks its own stopping depth

Batch 147 (`PhaseOneMsf`) showed that if the first phase at depth `D` already spans the level, the
level's phase-1 chain is an MSF and the tower closes with that bottom — but `D` was still an
input.  The paper does not get `D` as an input either: the recursion runs until the first phase
at the *current* level spans, i.e. it stops at

  `D = min { d | phase 1 at level d spans }`,

and at every smaller level the first phase does **not** span, which is exactly the
non-degeneracy `hnext` of batch 142 (`MinDepth`) that derives the activation below `D` from
connectivity.

This file packs that up:

* `spans_iff_compCountOn_eq_one` — spanning the level's vertex set is the same as having a single
  instance component (the converse of batch 147's `compCountOn_eq_one_of_spanning`; the image of
  `compOn` is a singleton `{S}` and every `u ∈ P` lies in its own component, forcing `S = P`… via
  `card_le_one`);
* `two_le_compCountOn_of_not_spans` — the complement form `2 ≤ c` used as `hnext`;
* `mst_main_phase1_find` — if **some** depth has a spanning first phase, then there is an MSF with
  `|F| ≤ |P| - 1`; the depth is `Nat.find`, activation below it is derived, and the only
  process-side premise left is the mere existence of a spanning level (`hspanEx` — the paper's
  termination of the phase chain);
* `contractDisplay_phase1_find` — the whole four-conjunct display with that self-chosen depth;
* `PhaseStopFindDemo` — `G4` instantiated, where `hspanEx` is `⟨1, G4_hspan_one⟩`.
-/
import DLMST.PhaseOneMsf

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

open Classical

/-! ## Spanning ⟺ one component -/

/-- One instance component is the same as spanning the vertex set. -/
theorem spans_iff_compCountOn_eq_one {P : Finset V} {F : Finset E} (hP : P.Nonempty) :
    (∀ u ∈ P, ∀ w ∈ P, Conn G F u w) ↔ compCountOn G P F = 1 := by
  constructor
  · exact compCountOn_eq_one_of_spanning hP
  · intro h u hu w hw
    have hcard1 : (P.image (compOn G P F)).card = 1 := h
    have heq := Finset.card_le_one.mp (le_of_eq hcard1) (compOn G P F u)
      (Finset.mem_image.mpr ⟨u, hu, rfl⟩) (compOn G P F w) (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
    have hu' : u ∈ compOn G P F w := by
      rw [← heq]
      exact mem_compOn.mpr ⟨hu, Conn.refl u⟩
    exact (mem_compOn.mp hu').2.symm

/-- The complement form: if `F` does not span `P`, there are at least two components. -/
theorem two_le_compCountOn_of_not_spans {P : Finset V} {F : Finset E} (hP : P.Nonempty)
    (h : ¬ ∀ u ∈ P, ∀ w ∈ P, Conn G F u w) : 2 ≤ compCountOn G P F := by
  have h1 : 1 ≤ compCountOn G P F := Finset.card_pos.mpr (hP.image _)
  rcases Nat.lt_or_ge (compCountOn G P F) 2 with h2 | h2
  · exfalso
    apply h
    have hc : compCountOn G P F = 1 := by omega
    exact (spans_iff_compCountOn_eq_one hP).mpr hc
  · exact h2

/-! ## The self-chosen stopping depth -/

/-- **The tower stops at the first spanning level.**  If some depth's first phase spans
(`hspanEx`), the tower runs to `D = Nat.find hspanEx`: below `D` the first phase does not span, so
`hnext` holds and activation is derived from connectivity; at `D` the phase-1 chain is the level's
MSF (batch 147) and the display closes. -/
theorem mst_main_phase1_find {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hspanEx : ∃ D, ∀ u ∈ lvlVerts G P E₀ D, ∀ w ∈ lvlVerts G P E₀ D,
      Conn (lvlGraph G P E₀ D) (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1) u w) :
    ∃ F, IsMSFOf G E₀ F ∧ F.card ≤ P.card - 1 := by
  let D := Nat.find hspanEx
  have hspec : ∀ u ∈ lvlVerts G P E₀ D, ∀ w ∈ lvlVerts G P E₀ D,
      Conn (lvlGraph G P E₀ D) (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1) u w :=
    Nat.find_spec hspanEx
  have hnext : ∀ d, d < D → 2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
      (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1) := by
    intro d hd
    exact two_le_compCountOn_of_not_spans (Finset.card_pos.mp (lvlVerts_pos hP d)) (Nat.find_min hspanEx hd)
  exact mst_main_phase1_span D hPE hP
    (tower_hact_bd_of_root_conn hPE D hconn (hc_of_phase1 D hnext)) hspec

/-- **The whole four-conjunct display at the self-chosen depth**: MSF, weight telescope ending in
the level's phase-1 chain, the `4|P| + 3|B|` cardinality bound with `B` that chain, and the
per-level quartering below `D`. -/
theorem contractDisplay_phase1_find {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hspanEx : ∃ D, ∀ u ∈ lvlVerts G P E₀ D, ∀ w ∈ lvlVerts G P E₀ D,
      Conn (lvlGraph G P E₀ D) (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1) u w) :
    ∃ D, IsMSFOf G E₀
        (answer G P E₀ D (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1)) ∧
      wsum G (answer G P E₀ D (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1)) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) +
          wsum G (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1) ∧
      3 * (answer G P E₀ D (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1)).card ≤
        4 * P.card + 3 * (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1).card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) := by
  let D := Nat.find hspanEx
  have hspec : ∀ u ∈ lvlVerts G P E₀ D, ∀ w ∈ lvlVerts G P E₀ D,
      Conn (lvlGraph G P E₀ D) (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1) u w :=
    Nat.find_spec hspanEx
  have hnext : ∀ d, d < D → 2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
      (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1) := by
    intro d hd
    exact two_le_compCountOn_of_not_spans (Finset.card_pos.mp (lvlVerts_pos hP d)) (Nat.find_min hspanEx hd)
  exact ⟨D, contractDisplay_bottom (G := G) hPE hP D
    (tower_hact_bd_of_root_conn hPE D hconn (hc_of_phase1 D hnext)) _
    (phaseChain_one_msf_of_spanning (G := lvlGraph G P E₀ D) (P := lvlVerts G P E₀ D)
      (S := lvlE G P E₀ D) (lvl_hPE hPE D) (lvlVerts_pos hP D) hspec)⟩

/-! ## The demo on `G4` -/

namespace PhaseStopFindDemo

/-- On `G4` a spanning level exists (`1`, where the vertex set collapses to one point). -/
theorem G4_spanEx : ∃ D, ∀ u ∈ lvlVerts G4 (Finset.univ : Finset (Fin 4))
      (Finset.univ : Finset (Fin 3)) D,
    ∀ w ∈ lvlVerts G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) D,
    Conn (lvlGraph G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) D)
      (phaseChain (lvlGraph G4 (Finset.univ : Finset (Fin 4))
        (Finset.univ : Finset (Fin 3)) D)
        (lvlE G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) D) 1) u w :=
  ⟨1, PhaseOneDemo.G4_hspan_one⟩

/-- **The self-stopping interface fires on `G4`**: an MSF with at most three edges, no stopping
depth supplied. -/
theorem G4_find : ∃ F, IsMSFOf G4 (Finset.univ : Finset (Fin 3)) F
    ∧ F.card ≤ (Finset.univ : Finset (Fin 4)).card - 1 :=
  mst_main_phase1_find stop_hPE stop_hP ActivationBdDemo.G4_conn_root G4_spanEx

/-- The four-conjunct display with the depth chosen by `Nat.find`. -/
theorem G4_display_find : ∃ D, IsMSFOf G4 (Finset.univ : Finset (Fin 3))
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
  contractDisplay_phase1_find (G := G4) (P := Finset.univ) (E₀ := Finset.univ)
    stop_hPE stop_hP ActivationBdDemo.G4_conn_root G4_spanEx

end PhaseStopFindDemo

end DLMST