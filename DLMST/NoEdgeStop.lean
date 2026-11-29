/-
# A second stopping condition: the level has no edges

`ContractDisplayStop.contractDisplay_stop` stops when the depth-`D` instance has at most one
vertex (`hstop`).  That is the paper's bottom (`isMSFOf_empty_of_card_le_one`: a one-vertex
instance has only loops).  But the tower's splice `tower_sound_bd` accepts *any* MSF of the
level-`D` instance as its bottom, and an instance with **no edges** has the empty MSF
unconditionally — even with many isolated vertices, where `hstop` fails.

So the display closes under the weaker stopping condition

  `hnoE : lvlE G P E₀ D = ∅`   (the recursion has no edges left to scan),

which is a genuinely different bottom: on `StopWitness.G4` at `D = 1` both conditions hold
(`lvlE 1 = ∅` because the two-phase forest already connects all four vertices), but the no-edge
condition also covers edgeless levels with several vertices, which `hstop` cannot.

Everything else (weight telescope, `4/3` output bound, per-level quartering) never used `hstop`,
so the rest of the display is unchanged.
-/
import DLMST.MinDepth

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

open Classical

/-! ## The edgeless bottom -/

set_option linter.unusedSectionVars false in
/-- **An edgeless instance's MSF is empty**: there is no spanning obligation and no forest can have
positive weight. -/
theorem isMSFOf_empty_edges (G : WGraph V E) :
    IsMSFOf G (∅ : Finset E) (∅ : Finset E) := by
  refine ⟨⟨IsForest.empty, Finset.empty_subset _, ?_⟩, ?_⟩
  · intro e he
    exact absurd he (Finset.notMem_empty e)
  · intro T' hT'
    have hempty : T' = ∅ := by
      rw [← Finset.subset_empty]
      exact hT'.2.1
    rw [hempty]

/-- **§4 stops on an edgeless level and is correct.**  `tower_msf_of_stop` with the bottom
`isMSFOf_empty_of_card_le_one` replaced by the unconditional `isMSFOf_empty_edges`. -/
theorem tower_msf_of_stop_noE {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hnoE : lvlE G P E₀ D = ∅) :
    IsMSFOf G E₀ (answer G P E₀ D ∅) := by
  refine tower_sound_bd hPE hP D hact D le_rfl ∅ ?_
  rw [hnoE]
  exact isMSFOf_empty_edges (lvlGraph G P E₀ D)

/-- **§4's display with the edgeless stopping condition**: the four conjuncts of
`contractDisplay_stop` with `hstop` replaced by `hnoE`.  The telescope, the `4/3` bound and the
quartering never used the stopping hypothesis. -/
theorem contractDisplay_stop_noE {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hnoE : lvlE G P E₀ D = ∅) :
    IsMSFOf G E₀ (answer G P E₀ D ∅) ∧
      wsum G (answer G P E₀ D ∅) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) ∧
      3 * (answer G P E₀ D ∅).card ≤ 4 * P.card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) :=
  ⟨tower_msf_of_stop_noE hPE hP D hact hnoE,
    by
      rw [tower_wsum (G := G) (P := P) (E₀ := E₀) D ∅ (Finset.empty_subset _)]
      simp [wsum],
    answer_card_le_third_bd hPE D hact (le_refl D),
    fun j hj => four_mul_lvlVerts_succ_le_bd (G := G) (P := P) (E₀ := E₀) hPE D hact hj⟩

/-- **The edgeless display with activation derived from connectivity**: `ActivationBd`'s premises
and the no-edge stop, with no activation hypothesis at all. -/
theorem contractDisplay_stop_noE_conn {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hnext : ∀ d : ℕ, d < D →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1))
    (hnoE : lvlE G P E₀ D = ∅) :
    IsMSFOf G E₀ (answer G P E₀ D ∅) ∧
      wsum G (answer G P E₀ D ∅) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) ∧
      3 * (answer G P E₀ D ∅).card ≤ 4 * P.card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) :=
  contractDisplay_stop_noE hPE hP D
    (tower_hact_bd_of_root_conn hPE D hconn (hc_of_phase1 D hnext)) hnoE

/-! ## The demo on `StopWitness.G4` -/

namespace NoEdgeStopDemo

/-- At depth `1` the level's edge set is empty: the two-phase forest already connects `0,1,2,3`,
so no edge crosses it. -/
theorem G4_lvlE_one_nil :
    lvlE G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1 = ∅ := by
  rw [show lvlE G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1
      = crossE G4 (phaseChain G4 (Finset.univ : Finset (Fin 3)) 2)
          (Finset.univ : Finset (Fin 3)) from rfl,
    phaseChain_two]
  refine Finset.eq_empty_of_forall_notMem ?_
  intro e he
  rw [mem_crossE] at he
  exact he.2 (conn_final (G4.src e) (G4.dst e))

/-- **The edgeless display fires on `G4`**: same four conjuncts as the `hstop` display, with the
no-edge stop. -/
theorem G4_display_noE :
    IsMSFOf G4 (Finset.univ : Finset (Fin 3))
        (answer G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1 ∅) ∧
      wsum G4 (answer G4 (Finset.univ : Finset (Fin 4))
          (Finset.univ : Finset (Fin 3)) 1 ∅) =
        Finset.sum (Finset.range 1) (fun j => wsum G4 (lvlForest G4
          (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) j)) ∧
      3 * (answer G4 (Finset.univ : Finset (Fin 4))
        (Finset.univ : Finset (Fin 3)) 1 ∅).card ≤ 4 * 4 ∧
      (∀ j, j < 1 → 4 * (lvlVerts G4 (Finset.univ : Finset (Fin 4))
        (Finset.univ : Finset (Fin 3)) (j + 1)).card ≤
        (lvlVerts G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) j).card) :=
  contractDisplay_stop_noE_conn (G := G4) (P := Finset.univ) (E₀ := Finset.univ)
    stop_hPE stop_hP 1 ActivationBdDemo.G4_conn_root MinDepthDemo.G4_hnext G4_lvlE_one_nil

/-- The MSF reached by the edgeless display is again `{0, 1, 2}`. -/
theorem G4_display_noE_msf :
    IsMSFOf G4 (Finset.univ : Finset (Fin 3)) ({0, 1, 2} : Finset (Fin 3)) := by
  have h := G4_display_noE.1
  rwa [stop_witness_answer] at h

end NoEdgeStopDemo

end DLMST