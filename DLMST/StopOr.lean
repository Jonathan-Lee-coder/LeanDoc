/-
# The disjunctive stopping condition

`ContractDisplayStop.contractDisplay_stop` stops when the depth-`D` instance has at most one
vertex, `NoEdgeStop.contractDisplay_stop_noE` when it has no edges.  Neither implies the other in
general: `hstop` may hold with edges left (self-loops at the single representative), and `hnoE`
holds on the edgeless two-vertex instance where `hstop` fails.  So the tower's bottom interface
is really the **disjunction**

  `hor : |V_D| ≤ 1 ∨ lvlE G P E₀ D = ∅`.

This batch joins the two bottoms (`tower_msf_of_stop_or`, `contractDisplay_stop_or`,
`contractDisplay_stop_or_conn`) and machine-checks both branches on instances:

* `StopOrDemo.Flat2` (two isolated vertices, no edges, `D = 0`) satisfies **only** the second
  disjunct (`flat_not_hstop` + `flat_hnoE`);
* `StopOrDemo.G4_display_or` runs the first disjunct on `StopWitness.G4` at depth `1`.
-/
import DLMST.NoEdgeStop

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

open Classical

/-! ## Zero-level projections -/

/-- At depth `0` the vertex set is the instance's vertex set. -/
theorem lvlVerts_zero (G : WGraph V E) (P : Finset V) (E₀ : Finset E) :
    lvlVerts G P E₀ 0 = P := rfl

/-- At depth `0` the admissible edge set is the instance's edge set. -/
theorem lvlE_zero (G : WGraph V E) (P : Finset V) (E₀ : Finset E) :
    lvlE G P E₀ 0 = E₀ := rfl

/-! ## Joining the two bottoms -/

/-- **§4 stops on either bottom and is correct.**  `tower_msf_of_stop` and
`tower_msf_of_stop_noE` are the two branches of the same disjunctive stopping premise. -/
theorem tower_msf_of_stop_or {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hor : (lvlVerts G P E₀ D).card ≤ 1 ∨ lvlE G P E₀ D = ∅) :
    IsMSFOf G E₀ (answer G P E₀ D ∅) :=
  hor.elim (tower_msf_of_stop hPE hP D hact) (tower_msf_of_stop_noE hPE hP D hact)

/-- **§4's display with the disjunctive stopping condition**: all four conjuncts follow from the
same premises as `contractDisplay_stop`, with `hstop` replaced by `hor`. -/
theorem contractDisplay_stop_or {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hor : (lvlVerts G P E₀ D).card ≤ 1 ∨ lvlE G P E₀ D = ∅) :
    IsMSFOf G E₀ (answer G P E₀ D ∅) ∧
      wsum G (answer G P E₀ D ∅) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) ∧
      3 * (answer G P E₀ D ∅).card ≤ 4 * P.card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) :=
  ⟨tower_msf_of_stop_or hPE hP D hact hor,
    by
      rw [tower_wsum (G := G) (P := P) (E₀ := E₀) D ∅ (Finset.empty_subset _)]
      simp [wsum],
    answer_card_le_third_bd hPE D hact (le_refl D),
    fun j hj => four_mul_lvlVerts_succ_le_bd (G := G) (P := P) (E₀ := E₀) hPE D hact hj⟩

/-- **The disjunctive display with activation derived from connectivity**: no activation
hypothesis, only `hconn`, the first-phase non-degeneracy `hnext` and `hor`. -/
theorem contractDisplay_stop_or_conn {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hnext : ∀ d : ℕ, d < D →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1))
    (hor : (lvlVerts G P E₀ D).card ≤ 1 ∨ lvlE G P E₀ D = ∅) :
    IsMSFOf G E₀ (answer G P E₀ D ∅) ∧
      wsum G (answer G P E₀ D ∅) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) ∧
      3 * (answer G P E₀ D ∅).card ≤ 4 * P.card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) :=
  contractDisplay_stop_or hPE hP D
    (tower_hact_bd_of_root_conn hPE D hconn (hc_of_phase1 D hnext)) hor

/-! ## Both branches on instances -/

namespace StopOrDemo

/-- Two isolated vertices and no edges. -/
def Flat2 : WGraph (Fin 2) (Fin 0) where
  endpoints e := Fin.elim0 e
  weight e := Fin.elim0 e

theorem flat_hPE :
    ∀ e ∈ (Finset.univ : Finset (Fin 0)),
      Flat2.src e ∈ (Finset.univ : Finset (Fin 2)) ∧
        Flat2.dst e ∈ (Finset.univ : Finset (Fin 2)) :=
  fun e _ => Fin.elim0 e

theorem flat_hact :
    ∀ (d i : ℕ), d < 0 → i < 2 →
      ∀ v ∈ lvlVerts Flat2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 0)) d,
      ∃ e ∈ lvlE Flat2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 0)) d,
        leaves (lvlGraph Flat2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 0)) d)
          (phaseChain
            (lvlGraph Flat2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 0)) d)
            (lvlE Flat2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 0)) d) i) v e :=
  fun d _ hd => absurd hd (Nat.not_lt_zero d)

/-- The edgeless level: `lvlE` at depth `0` is the instance's (empty) edge set. -/
theorem flat_hnoE :
    lvlE Flat2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 0)) 0 = ∅ := by
  rw [lvlE_zero]
  simp

/-- `hstop` **fails** on `Flat2` at depth `0`: the vertex set keeps both isolated vertices. -/
theorem flat_not_hstop :
    ¬ (lvlVerts Flat2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 0)) 0).card
        ≤ 1 := by
  rw [lvlVerts_zero]
  decide

/-- The disjunctive display fires through the **second** branch alone. -/
theorem flat_display :
    IsMSFOf Flat2 (Finset.univ : Finset (Fin 0))
        (answer Flat2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 0)) 0 ∅) ∧
      wsum Flat2
          (answer Flat2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 0)) 0 ∅) =
        Finset.sum (Finset.range 0)
          (fun j => wsum Flat2
            (lvlForest Flat2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 0)) j)) ∧
      3 * (answer Flat2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 0)) 0 ∅).card
        ≤ 4 * (Finset.univ : Finset (Fin 2)).card ∧
      (∀ j, j < 0 →
        4 * (lvlVerts Flat2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 0))
              (j + 1)).card
          ≤ (lvlVerts Flat2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 0))
              j).card) :=
  contractDisplay_stop_or (G := Flat2) (P := Finset.univ) (E₀ := Finset.univ)
    flat_hPE (by simp) 0 flat_hact (Or.inr flat_hnoE)

/-- On `Flat2` the answer is the empty MSF. -/
theorem flat_msf : IsMSFOf Flat2 (Finset.univ : Finset (Fin 0)) ∅ :=
  flat_display.1

/-- On `Flat2` the output bound holds (`0 ≤ 8`). -/
theorem flat_bound :
    3 * (answer Flat2 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 0)) 0 ∅).card
      ≤ 4 * (Finset.univ : Finset (Fin 2)).card :=
  flat_display.2.2.1

/-- The **first** branch on `StopWitness.G4` at depth `1`: `|V_1| ≤ 1`. -/
theorem G4_display_or :
    IsMSFOf G4 (Finset.univ : Finset (Fin 3))
        (answer G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1 ∅) ∧
      wsum G4 (answer G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1 ∅) =
        Finset.sum (Finset.range 1)
          (fun j => wsum G4
            (lvlForest G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) j)) ∧
      3 * (answer G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1 ∅).card
        ≤ 4 * (Finset.univ : Finset (Fin 4)).card ∧
      (∀ j, j < 1 →
        4 * (lvlVerts G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
              (j + 1)).card
          ≤ (lvlVerts G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
              j).card) :=
  contractDisplay_stop_or_conn (G := G4) (P := Finset.univ) (E₀ := Finset.univ)
    stop_hPE stop_hP 1 ActivationBdDemo.G4_conn_root MinDepthDemo.G4_hnext (Or.inl stop_hstop)

end StopOrDemo

end DLMST