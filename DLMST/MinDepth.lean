/-
# The non-generation premise, read off one phase

`ActivationBd` reduced the stopping display's premises to instance connectivity plus the per-level
counts `hc : ∀ d < D, ∀ i < 2, 2 ≤ compCountOn (level d) (phaseChain i)`.  The count at `i = 0`
is the level's vertex count and the count at `i = 1` is what the first Borůvka phase leaves
behind.  This module shows **both follow from the single premise**

  `hnext : ∀ d < D, 2 ≤ compCountOn (lvlGraph d) (lvlVerts d) (phaseChain (lvlE d) 1)`,

i.e. *the first phase does not collapse the level*: the `i = 1` case is `hnext` itself, and the
`i = 0` case follows because the empty forest has at least as many components as any forest
(more edges only merge).  The latter is the component-count monotonicity
`compCountOn_le_of_subset`, proved here by the natural surjection from the coarser forest's
components onto the finer one's.

The resulting interface — connectivity plus "the next level exists" plus `hstop` — is the
structural version of §4's recursion: the levels above the stopping depth are exactly those that
still have work to do.
-/
import DLMST.ActivationBd

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

open Classical

/-! ## More edges only merge components -/

/-- **Component-count monotonicity**: if `F ⊆ F'`, then `F'` has at most as many instance
components as `F`.  Proof by the component map: an `F'`-component is a union of `F`-components, so
sending each `F'`-component to the `F`-component of a chosen vertex of it is injective. -/
theorem compCountOn_le_of_subset {G : WGraph V E} {P : Finset V} {F F' : Finset E}
    (h : F ⊆ F') : compCountOn G P F' ≤ compCountOn G P F := by
  rw [compCountOn, compCountOn]
  classical
  let f : Finset V → Finset V := fun S =>
    if hS : ∃ v, v ∈ P ∧ compOn G P F' v = S then compOn G P F (Classical.choose hS) else ∅
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro S hS
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hS
    have hex : ∃ w, w ∈ P ∧ compOn G P F' w = compOn G P F' v := ⟨v, hv, rfl⟩
    have hfv : f (compOn G P F' v) = compOn G P F (Classical.choose hex) := by
      simp only [f, dite_eq_left hex]
    rw [hfv]
    exact Finset.mem_image.mpr ⟨Classical.choose hex, (Classical.choose_spec hex).1, rfl⟩
  · intro S hS T hT hfg
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hT
    have hex_v : ∃ x, x ∈ P ∧ compOn G P F' x = compOn G P F' v := ⟨v, hv, rfl⟩
    have hex_w : ∃ x, x ∈ P ∧ compOn G P F' x = compOn G P F' w := ⟨w, hw, rfl⟩
    have hfv : f (compOn G P F' v) = compOn G P F (Classical.choose hex_v) := by
      simp only [f, dite_eq_left hex_v]
    have hfw : f (compOn G P F' w) = compOn G P F (Classical.choose hex_w) := by
      simp only [f, dite_eq_left hex_w]
    rw [hfv, hfw] at hfg
    have hspec_v := Classical.choose_spec hex_v
    have hspec_w := Classical.choose_spec hex_w
    have hm : Classical.choose hex_w ∈ compOn G P F (Classical.choose hex_v) := by
      rw [hfg]
      exact mem_compOn.mpr ⟨hspec_w.1, Conn.refl _⟩
    have hconnF : Conn G F (Classical.choose hex_v) (Classical.choose hex_w) :=
      (mem_compOn.mp hm).2
    have hconnF' : Conn G F' (Classical.choose hex_v) (Classical.choose hex_w) :=
      Conn.mono h hconnF
    have heq : compOn G P F' (Classical.choose hex_v) = compOn G P F' (Classical.choose hex_w) :=
      compOn_congr (G := G) (P := P) (F := F') hconnF'
    calc compOn G P F' v = compOn G P F' (Classical.choose hex_v) := hspec_v.2.symm
      _ = compOn G P F' (Classical.choose hex_w) := heq
      _ = compOn G P F' w := hspec_w.2

/-! ## Both phases from the first one -/

/-- **`hc` from the first phase alone.**  If the first phase leaves at least two instance
components at every activated level, then so does each phase start: the second phase directly,
the first because the empty forest has at least as many components (`compCountOn_le_of_subset`
against `phaseChain 1 ⊇ ∅`). -/
theorem hc_of_phase1 {G : WGraph V E} {P : Finset V} {E₀ : Finset E} (D : ℕ)
    (hnext : ∀ d : ℕ, d < D →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1)) :
    ∀ (d i : ℕ), d < D → i < 2 →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) := by
  intro d i hd hi
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl
  · have hmono := compCountOn_le_of_subset (G := lvlGraph G P E₀ d) (P := lvlVerts G P E₀ d)
      (F := (∅ : Finset E)) (F' := phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1)
      (Finset.empty_subset _)
    rw [show phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 0 = (∅ : Finset E) from rfl]
    exact le_trans (hnext d hd) hmono
  · exact hnext d hd

/-- **The level is not collapsed**: from `hnext`, every activated level has at least two vertices
(the empty forest's count is the level's vertex count). -/
theorem two_le_lvlVerts_card_of_phase1 {G : WGraph V E} {P : Finset V} {E₀ : Finset E} (D : ℕ)
    (hnext : ∀ d : ℕ, d < D →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1))
    {d : ℕ} (hd : d < D) : 2 ≤ (lvlVerts G P E₀ d).card := by
  have hmono := compCountOn_le_of_subset (G := lvlGraph G P E₀ d) (P := lvlVerts G P E₀ d)
    (F := (∅ : Finset E)) (F' := phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1)
    (Finset.empty_subset _)
  rw [← compCountOn_empty (G := lvlGraph G P E₀ d) (P := lvlVerts G P E₀ d)]
  exact le_trans (hnext d hd) hmono

/-! ## The display with the phase-one premise -/

/-- **§4's display, with the non-generation premise stated on the first phase only.** -/
theorem contractDisplay_stop_phase1 {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hnext : ∀ d : ℕ, d < D →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1))
    (hstop : (lvlVerts G P E₀ D).card ≤ 1) :
    IsMSFOf G E₀ (answer G P E₀ D ∅) ∧
      wsum G (answer G P E₀ D ∅) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) ∧
      3 * (answer G P E₀ D ∅).card ≤ 4 * P.card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) :=
  contractDisplay_stop_conn hPE hP D hconn (hc_of_phase1 D hnext) hstop

/-- The depth-budget form of `contractDisplay_stop_phase1`. -/
theorem contractDisplay_stop_phase1_of_pow {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hnext : ∀ d : ℕ, d < D →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1))
    (hd : P.card ≤ 4 ^ D) :
    IsMSFOf G E₀ (answer G P E₀ D ∅) ∧
      wsum G (answer G P E₀ D ∅) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) ∧
      3 * (answer G P E₀ D ∅).card ≤ 4 * P.card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) :=
  contractDisplay_stop_conn_of_pow hPE hP D hconn (hc_of_phase1 D hnext) hd

/-- **§4 stops and is correct**, with the first-phase premise: the spliced answer is an MSF. -/
theorem tower_msf_of_stop_phase1 {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hnext : ∀ d : ℕ, d < D →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1))
    (hstop : (lvlVerts G P E₀ D).card ≤ 1) :
    IsMSFOf G E₀ (answer G P E₀ D ∅) :=
  (contractDisplay_stop_phase1 hPE hP D hconn hnext hstop).1

/-! ## The demo: `StopWitness.G4` with the first-phase premise -/

namespace MinDepthDemo

/-- At the only activated level, the first phase leaves the two pairs, hence two components. -/
theorem G4_hnext : ∀ d : ℕ, d < 1 →
    2 ≤ compCountOn (lvlGraph G4 (Finset.univ : Finset (Fin 4))
        (Finset.univ : Finset (Fin 3)) d)
      (lvlVerts G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) d)
      (phaseChain (lvlGraph G4 (Finset.univ : Finset (Fin 4))
        (Finset.univ : Finset (Fin 3)) d)
        (lvlE G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) d) 1) := by
  intro d hd
  have hd0 : d = 0 := by omega
  subst hd0
  change 2 ≤ compCountOn G4 (Finset.univ : Finset (Fin 4))
    (phaseChain G4 (Finset.univ : Finset (Fin 3)) 1)
  rw [phaseChain_one, ActivationBdDemo.G4_compCountOn_pair]

/-- The activated level is not collapsed: four vertices. -/
theorem G4_two_le_card : 2 ≤ (lvlVerts G4 (Finset.univ : Finset (Fin 4))
    (Finset.univ : Finset (Fin 3)) 0).card :=
  two_le_lvlVerts_card_of_phase1 (G := G4) (P := Finset.univ) (E₀ := Finset.univ) 1 G4_hnext
    (by omega)

/-- **The display with the minimal premise set**: connectivity, first-phase non-collapse, and the
stop.  Four conjuncts, all on `G4`. -/
theorem G4_display_phase1 :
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
  contractDisplay_stop_phase1 (G := G4) (P := Finset.univ) (E₀ := Finset.univ)
    stop_hPE stop_hP 1 ActivationBdDemo.G4_conn_root G4_hnext
    stop_hstop

/-- The MSF at the end of the minimal-premise display is the concrete tree `{0, 1, 2}`. -/
theorem G4_display_phase1_msf :
    IsMSFOf G4 (Finset.univ : Finset (Fin 3)) ({0, 1, 2} : Finset (Fin 3)) := by
  have h := G4_display_phase1.1
  rwa [stop_witness_answer] at h

end MinDepthDemo

end DLMST