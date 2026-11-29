/-
# The display with an arbitrary bottom: no stopping premise at all

`ContractDisplayStop.contractDisplay_stop` produces the four conjuncts (MSF, weight telescope,
`4/3` output bound, per-level quartering) from a stopping condition at depth `D`;
`StopMain.mst_main_any` removed the stopping premise for the MSF and `4/3` conjuncts by *producing*
the bottom MSF (`GeneralReturn.exists_isMSFOf`).

This batch does the same for the whole display, with an explicit arbitrary bottom `B`:

* `answer_card_le_third_bd_add` — `3|answer D B| ≤ 4|P| + 3|B|` (the `B`-terms are inherited);
* `contractDisplay_bottom` — the four conjuncts with bottom `B` handed in (`tower_sound_bd`'s
  interface; weight telescope and quartering unchanged, the `4/3` bound carries `3|B|`);
* `contractDisplay_bottom_exists` — the same with `B` produced, so the display has **no stopping
  premise**: only `hPE`, `hP` and the bounded activation `hact`;
* `contractDisplay_bottom_conn` / `_conn_exists` — activation derived from instance connectivity
  (`hconn`) plus the first-phase non-degeneracy `hnext` (batches 141–142);
* `mst_main_conn` / `mst_main_conn_three_fourths` — the top-level `∃ F` interfaces with no
  stopping premise, activation derived from connectivity;
* witnesses on `StopWitness.G4`.
-/
import DLMST.StopMain

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

/-! ## The size bound with a bottom -/

/-- **`4/3` plus the bottom**: the answer's edge count is bounded by `4|P|/3` plus the bottom's. -/
theorem answer_card_le_third_bd_add {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    {d : ℕ} (hd : d ≤ D) (B : Finset E) (hB : B ⊆ lvlE G P E₀ d) :
    3 * (answer G P E₀ d B).card ≤ 4 * P.card + 3 * B.card := by
  rw [tower_card (G := G) (P := P) (E₀ := E₀) d B hB]
  have hsum := three_mul_sum_lvlForest_le_bd (G := G) (P := P) (E₀ := E₀) hPE D hact hd
  ring_nf
  ring_nf at hsum
  linarith

/-! ## The display with a bottom -/

/-- **The four conjuncts with an arbitrary bottom MSF `B`** (`tower_sound_bd`'s interface). -/
theorem contractDisplay_bottom {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (B : Finset E)
    (hB : IsMSFOf (lvlGraph G P E₀ D) (lvlE G P E₀ D) B) :
    IsMSFOf G E₀ (answer G P E₀ D B) ∧
      wsum G (answer G P E₀ D B) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) + wsum G B ∧
      3 * (answer G P E₀ D B).card ≤ 4 * P.card + 3 * B.card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) :=
  ⟨tower_sound_bd hPE hP D hact D le_rfl B hB,
    tower_wsum (G := G) (P := P) (E₀ := E₀) D B hB.1.2.1,
    answer_card_le_third_bd_add hPE D hact (le_refl D) B hB.1.2.1,
    fun _ hj => four_mul_lvlVerts_succ_le_bd (G := G) (P := P) (E₀ := E₀) hPE D hact hj⟩

/-- **The display with the bottom produced** (`exists_isMSFOf`): no stopping premise. -/
theorem contractDisplay_bottom_exists {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e) :
    ∃ B : Finset E,
      IsMSFOf G E₀ (answer G P E₀ D B) ∧
      wsum G (answer G P E₀ D B) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) + wsum G B ∧
      3 * (answer G P E₀ D B).card ≤ 4 * P.card + 3 * B.card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) := by
  obtain ⟨B, hB⟩ := exists_isMSFOf (G := lvlGraph G P E₀ D) (S := lvlE G P E₀ D)
  exact ⟨B, contractDisplay_bottom hPE hP D hact B hB⟩

/-! ## Activation derived from connectivity -/

/-- The display with a bottom, activation derived from `hconn` + `hnext`. -/
theorem contractDisplay_bottom_conn {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hnext : ∀ d : ℕ, d < D →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1))
    (B : Finset E)
    (hB : IsMSFOf (lvlGraph G P E₀ D) (lvlE G P E₀ D) B) :
    IsMSFOf G E₀ (answer G P E₀ D B) ∧
      wsum G (answer G P E₀ D B) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) + wsum G B ∧
      3 * (answer G P E₀ D B).card ≤ 4 * P.card + 3 * B.card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) :=
  contractDisplay_bottom hPE hP D
    (tower_hact_bd_of_root_conn hPE D hconn (hc_of_phase1 D hnext)) B hB

/-- The display with the bottom produced, activation derived from `hconn` + `hnext`. -/
theorem contractDisplay_bottom_conn_exists {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hnext : ∀ d : ℕ, d < D →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1)) :
    ∃ B : Finset E,
      IsMSFOf G E₀ (answer G P E₀ D B) ∧
      wsum G (answer G P E₀ D B) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) + wsum G B ∧
      3 * (answer G P E₀ D B).card ≤ 4 * P.card + 3 * B.card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) := by
  obtain ⟨B, hB⟩ := exists_isMSFOf (G := lvlGraph G P E₀ D) (S := lvlE G P E₀ D)
  exact ⟨B, contractDisplay_bottom_conn hPE hP D hconn hnext B hB⟩

/-! ## The top-level interface with no stopping premise -/

/-- **`∃ F, IsMSFOf G E₀ F ∧ |F| ≤ |P| − 1`, with activation derived from connectivity** (no
stopping condition anywhere). -/
theorem mst_main_conn (G : WGraph V E) (P : Finset V) (E₀ : Finset E) (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hnext : ∀ d : ℕ, d < D →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1)) :
    ∃ F : Finset E, IsMSFOf G E₀ F ∧ F.card ≤ P.card - 1 :=
  mst_main_any G P E₀ D hPE hP
    (tower_hact_bd_of_root_conn hPE D hconn (hc_of_phase1 D hnext))

/-- The same at the paper's `4/3`. -/
theorem mst_main_conn_three_fourths (G : WGraph V E) (P : Finset V) (E₀ : Finset E) (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hnext : ∀ d : ℕ, d < D →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1)) :
    ∃ F : Finset E, IsMSFOf G E₀ F ∧ 3 * F.card ≤ 4 * P.card :=
  mst_main_any_three_fourths G P E₀ D hPE hP
    (tower_hact_bd_of_root_conn hPE D hconn (hc_of_phase1 D hnext))

/-! ## Witnesses on `StopWitness.G4` -/

namespace DisplayBottomDemo

/-- **The whole display with no stopping premise on `G4`**: bottom produced, activation from
connectivity at `D = 1`. -/
theorem G4_display_bottom :
    ∃ B : Finset (Fin 3),
      IsMSFOf G4 (Finset.univ : Finset (Fin 3))
          (answer G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1 B) ∧
      wsum G4 (answer G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1 B) =
        Finset.sum (Finset.range 1)
          (fun j => wsum G4
            (lvlForest G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) j)) +
          wsum G4 B ∧
      3 * (answer G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1 B).card
        ≤ 4 * (Finset.univ : Finset (Fin 4)).card + 3 * B.card ∧
      (∀ j, j < 1 →
        4 * (lvlVerts G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
              (j + 1)).card
          ≤ (lvlVerts G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
              j).card) :=
  contractDisplay_bottom_conn_exists (G := G4) (P := Finset.univ) (E₀ := Finset.univ) (D := 1)
    stop_hPE stop_hP ActivationBdDemo.G4_conn_root MinDepthDemo.G4_hnext

/-- The top-level `∃ F` interface on `G4`, no stopping premise: `3|F| ≤ 16`. -/
theorem main_G4_noStop :
    ∃ F : Finset (Fin 3),
      IsMSFOf G4 (Finset.univ : Finset (Fin 3)) F
        ∧ 3 * F.card ≤ 4 * (Finset.univ : Finset (Fin 4)).card :=
  mst_main_conn_three_fourths (G := G4) (P := Finset.univ) (E₀ := Finset.univ) (D := 1)
    stop_hPE stop_hP ActivationBdDemo.G4_conn_root MinDepthDemo.G4_hnext

/-- The same with the `|P| − 1` conclusion. -/
theorem main_G4_noStop_sub :
    ∃ F : Finset (Fin 3),
      IsMSFOf G4 (Finset.univ : Finset (Fin 3)) F
        ∧ F.card ≤ (Finset.univ : Finset (Fin 4)).card - 1 :=
  mst_main_conn (G := G4) (P := Finset.univ) (E₀ := Finset.univ) (D := 1)
    stop_hPE stop_hP ActivationBdDemo.G4_conn_root MinDepthDemo.G4_hnext

end DisplayBottomDemo

end DLMST