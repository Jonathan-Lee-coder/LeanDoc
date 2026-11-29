/-
# The disjunctive stopping interface at the top level

`Main.mst_main_stop` (the satisfiable stopping form of §4) returns `∃ F, IsMSFOf G E₀ F ∧
|F| ≤ |P| − 1` under `hstop : |V_D| ≤ 1`; `StopFourThirds.mst_main_stop_three_fourths` turns it
into the paper's `3|F| ≤ 4|P|`.  `StopOr` joined the two bottoms (`hstop` and the edgeless
`hnoE`) into one disjunctive premise `hor`.

This batch carries that join up to the top-level interface, and adds the fully generic bottom:

* `msf_card_le_sub_one` — any `IsMSFOf` on `E₀` has at most `|P| − 1` edges (the generic form of
  `tower_msf_of_stop_card`, which only needed forest-ness + endpoints in `P`);
* `mst_main_stop_or` / `mst_main_stop_or_three_fourths` — `mst_main_stop` and
  `mst_main_stop_three_fourths` with `hstop` replaced by `hor`;
* `mst_main_stop_noE` / `mst_main_stop_noE_three_fourths` — the second branch alone;
* `mst_main_stop_or_conn` / `mst_main_stop_bottom` — activation derived from connectivity, resp.
  an arbitrary bottom MSF `hB` at depth `D` (`tower_sound_bd`'s real interface);
* witnesses on `StopOrDemo.Flat2` (second branch only, `D = 0`) and on `StopWitness.G4`
  (`Or.inl stop_hstop`).
-/
import DLMST.StopOr

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

/-! ## The generic cardinality bound -/

/-- **Any MSF of a nonempty instance has at most `|P| − 1` edges.**  Only forest-ness and the
endpoints-in-`P` condition are used; `tower_msf_of_stop_card` is this lemma at the tower's answer. -/
theorem msf_card_le_sub_one {G : WGraph V E} {P : Finset V} {E₀ : Finset E} {F : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (h : IsMSFOf G E₀ F) :
    F.card ≤ P.card - 1 :=
  card_le_card_sub_one_of_isForest_of_ends h.1.1 (fun e he => hPE e (h.1.2.1 he)) hP

/-- The tower's answer under the disjunctive stop has at most `|P| − 1` edges. -/
theorem answer_card_le_sub_one_of_stop_or {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hor : (lvlVerts G P E₀ D).card ≤ 1 ∨ lvlE G P E₀ D = ∅) :
    (answer G P E₀ D ∅).card ≤ P.card - 1 :=
  msf_card_le_sub_one hPE hP (tower_msf_of_stop_or hPE hP D hact hor)

/-! ## The top-level interface -/

/-- **`mst_main_stop` with the disjunctive stop.** -/
theorem mst_main_stop_or (G : WGraph V E) (P : Finset V) (E₀ : Finset E) (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hor : (lvlVerts G P E₀ D).card ≤ 1 ∨ lvlE G P E₀ D = ∅) :
    ∃ F : Finset E, IsMSFOf G E₀ F ∧ F.card ≤ P.card - 1 :=
  ⟨answer G P E₀ D ∅, tower_msf_of_stop_or hPE hP D hact hor,
    answer_card_le_sub_one_of_stop_or hPE hP D hact hor⟩

/-- **`mst_main_stop_three_fourths` with the disjunctive stop.** -/
theorem mst_main_stop_or_three_fourths (G : WGraph V E) (P : Finset V) (E₀ : Finset E) (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hor : (lvlVerts G P E₀ D).card ≤ 1 ∨ lvlE G P E₀ D = ∅) :
    ∃ F : Finset E, IsMSFOf G E₀ F ∧ 3 * F.card ≤ 4 * P.card := by
  obtain ⟨F, hmsf, hcard⟩ := mst_main_stop_or G P E₀ D hPE hP hact hor
  exact ⟨F, hmsf, by omega⟩

/-- **The edgeless branch alone at the top level.** -/
theorem mst_main_stop_noE (G : WGraph V E) (P : Finset V) (E₀ : Finset E) (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hnoE : lvlE G P E₀ D = ∅) :
    ∃ F : Finset E, IsMSFOf G E₀ F ∧ F.card ≤ P.card - 1 :=
  mst_main_stop_or G P E₀ D hPE hP hact (Or.inr hnoE)

/-- **The edgeless branch alone at `4/3`.** -/
theorem mst_main_stop_noE_three_fourths (G : WGraph V E) (P : Finset V) (E₀ : Finset E) (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hnoE : lvlE G P E₀ D = ∅) :
    ∃ F : Finset E, IsMSFOf G E₀ F ∧ 3 * F.card ≤ 4 * P.card :=
  mst_main_stop_or_three_fourths G P E₀ D hPE hP hact (Or.inr hnoE)

/-- **The disjunctive interface with activation derived from connectivity** (`hconn` plus the
first-phase non-degeneracy `hnext`), at `4/3`. -/
theorem mst_main_stop_or_conn (G : WGraph V E) (P : Finset V) (E₀ : Finset E) (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hnext : ∀ d : ℕ, d < D →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1))
    (hor : (lvlVerts G P E₀ D).card ≤ 1 ∨ lvlE G P E₀ D = ∅) :
    ∃ F : Finset E, IsMSFOf G E₀ F ∧ 3 * F.card ≤ 4 * P.card :=
  mst_main_stop_or_three_fourths G P E₀ D hPE hP
    (tower_hact_bd_of_root_conn hPE D hconn (hc_of_phase1 D hnext)) hor

/-- **An arbitrary bottom MSF at depth `D`** (`tower_sound_bd`'s real interface): no stopping
premise at all, just an `IsMSFOf` of the level-`D` instance handed in. -/
theorem mst_main_stop_bottom (G : WGraph V E) (P : Finset V) (E₀ : Finset E) (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (B : Finset E)
    (hB : IsMSFOf (lvlGraph G P E₀ D) (lvlE G P E₀ D) B) :
    ∃ F : Finset E, IsMSFOf G E₀ F ∧ F.card ≤ P.card - 1 :=
  ⟨answer G P E₀ D B, tower_sound_bd hPE hP D hact D le_rfl B hB,
    msf_card_le_sub_one hPE hP (tower_sound_bd hPE hP D hact D le_rfl B hB)⟩

/-- **No stopping premise at all**: bounded activation on an instance suffices.  Every edge set has
an MSF (`GeneralReturn.exists_isMSFOf`), so the arbitrary bottom of `mst_main_stop_bottom` can be
produced rather than assumed. -/
theorem mst_main_any (G : WGraph V E) (P : Finset V) (E₀ : Finset E) (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e) :
    ∃ F : Finset E, IsMSFOf G E₀ F ∧ F.card ≤ P.card - 1 := by
  obtain ⟨B, hB⟩ := exists_isMSFOf (G := lvlGraph G P E₀ D) (S := lvlE G P E₀ D)
  exact mst_main_stop_bottom G P E₀ D hPE hP hact B hB

/-- The same at the paper's `4/3`. -/
theorem mst_main_any_three_fourths (G : WGraph V E) (P : Finset V) (E₀ : Finset E) (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e) :
    ∃ F : Finset E, IsMSFOf G E₀ F ∧ 3 * F.card ≤ 4 * P.card := by
  obtain ⟨F, hmsf, hcard⟩ := mst_main_any G P E₀ D hPE hP hact
  exact ⟨F, hmsf, by omega⟩

/-! ## Witnesses -/

namespace StopMainDemo

/-- The second branch at the top level: `Flat2` at `D = 0` (two isolated vertices, no edges). -/
theorem main_flat_sub :
    ∃ F : Finset (Fin 0),
      IsMSFOf StopOrDemo.Flat2 (Finset.univ : Finset (Fin 0)) F
        ∧ F.card ≤ (Finset.univ : Finset (Fin 2)).card - 1 :=
  mst_main_stop_noE (G := StopOrDemo.Flat2) (P := Finset.univ) (E₀ := Finset.univ) 0
    StopOrDemo.flat_hPE (by simp) StopOrDemo.flat_hact StopOrDemo.flat_hnoE

/-- The second branch at `4/3`: `0 ≤ 8`. -/
theorem main_flat_three :
    ∃ F : Finset (Fin 0),
      IsMSFOf StopOrDemo.Flat2 (Finset.univ : Finset (Fin 0)) F
        ∧ 3 * F.card ≤ 4 * (Finset.univ : Finset (Fin 2)).card :=
  mst_main_stop_noE_three_fourths (G := StopOrDemo.Flat2) (P := Finset.univ) (E₀ := Finset.univ) 0
    StopOrDemo.flat_hPE (by simp) StopOrDemo.flat_hact StopOrDemo.flat_hnoE

/-- The arbitrary-bottom interface on `Flat2`: the empty set is the bottom MSF, `D = 0`. -/
theorem main_flat_bottom :
    ∃ F : Finset (Fin 0),
      IsMSFOf StopOrDemo.Flat2 (Finset.univ : Finset (Fin 0)) F
        ∧ F.card ≤ (Finset.univ : Finset (Fin 2)).card - 1 :=
  mst_main_stop_bottom (G := StopOrDemo.Flat2) (P := Finset.univ) (E₀ := Finset.univ) 0
    StopOrDemo.flat_hPE (by simp) StopOrDemo.flat_hact ∅
    (isMSFOf_empty_edges StopOrDemo.Flat2)

/-- The first branch at the top level: `G4` at `D = 1`, with activation derived from
connectivity, conclusion `3|F| ≤ 16`. -/
theorem main_G4_three :
    ∃ F : Finset (Fin 3),
      IsMSFOf G4 (Finset.univ : Finset (Fin 3)) F
        ∧ 3 * F.card ≤ 4 * (Finset.univ : Finset (Fin 4)).card :=
  mst_main_stop_or_conn (G := G4) (P := Finset.univ) (E₀ := Finset.univ) 1
    stop_hPE stop_hP ActivationBdDemo.G4_conn_root MinDepthDemo.G4_hnext (Or.inl stop_hstop)

/-- **No stopping premise on `G4`**: only connectivity + first-phase non-degeneracy at `D = 1`,
conclusion `∃ F, 3|F| ≤ 16`. -/
theorem main_G4_any :
    ∃ F : Finset (Fin 3),
      IsMSFOf G4 (Finset.univ : Finset (Fin 3)) F
        ∧ 3 * F.card ≤ 4 * (Finset.univ : Finset (Fin 4)).card :=
  mst_main_any_three_fourths (G := G4) (P := Finset.univ) (E₀ := Finset.univ) 1
    stop_hPE stop_hP
    (tower_hact_bd_of_root_conn stop_hPE 1 ActivationBdDemo.G4_conn_root
      (hc_of_phase1 1 MinDepthDemo.G4_hnext))

end StopMainDemo

end DLMST