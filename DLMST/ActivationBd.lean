/-
# Activation below the stopping depth, from connectivity

`Tower.tower_hact_of_lvl_connOn` derives the tower's per-level activation from two structural
inputs: each level's instance connects its own vertices, and each phase starts with at least two
instance components.  `Tower.lvl_connOn_of_root_conn` derives the per-level connectivity from the
*root* instance's connectivity.  Both are stated for activation at **every** depth, which is why
they could only feed the (now abolished, 第 243 批) vacuous `tower_terminates`/`contractDisplay`
interface.

This module states them for the depths `d < D` that the stopping interface actually uses, and
feeds the result into `ContractDisplayStop.contractDisplay_stop`: the activation hypothesis is now
**derived**, not assumed, from

  `hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w`   (the instance is connected),
  `hc    : ∀ d < D, ∀ i < 2, 2 ≤ compCountOn (level d) (phaseChain … i)`
                                                (no phase starts on a connected instance),

plus the two bookkeeping premises `hPE` and `hstop`.  The connectivity premise is exactly what a
correctness proof of the contraction recursion has to produce (`lvl_connOn_of_root_conn` does the
induction: contraction preserves connectivity of the representatives, `lvl_conn_succ`).

The demo instantiates the display on `StopWitness.G4` (four vertices, three edges, `D = 1`),
replacing that file's by-hand `stop_hact` evaluation with `G4_conn_root` + `G4_hc` and reusing
`stop_hstop`: the display's four conjuncts hold on the concrete instance.
-/
import DLMST.ContractDisplayStop
import DLMST.StopWitness

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

open Classical

/-! ## Bounded versions of the activation lemmas -/

/-- **Bounded activation from per-level connectivity**: only the levels below `D` are asked to
produce leaves.  `Tower.tower_hact_of_lvl_connOn` with its level quantifier restricted. -/
theorem tower_hact_bd_of_lvl_connOn {G : WGraph V E} {P : Finset V} {E₀ : Finset E} (D : ℕ)
    (hconn : ∀ d : ℕ, d < D → ∀ u ∈ lvlVerts G P E₀ d, ∀ w ∈ lvlVerts G P E₀ d,
      Conn (lvlGraph G P E₀ d) (lvlE G P E₀ d) u w)
    (hc : ∀ (d i : ℕ), d < D → i < 2 →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i)) :
    ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e :=
  fun d i hd hi =>
    hact_of_connOn_E₀ 2 (G := lvlGraph G P E₀ d) (P := lvlVerts G P E₀ d) (E₀ := lvlE G P E₀ d)
      (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d)) (hconn d hd) (fun i hi => hc d i hd hi) i hi

/-- **Bounded per-level connectivity, from root connectivity only.**  Contraction preserves
connectivity (`lvl_conn_succ`), so every level above the stopping depth connects its own
vertices. -/
theorem lvl_connOn_bd_of_root_conn {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (D : ℕ)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    ∀ d : ℕ, d < D → ∀ u ∈ lvlVerts G P E₀ d, ∀ w ∈ lvlVerts G P E₀ d,
      Conn (lvlGraph G P E₀ d) (lvlE G P E₀ d) u w :=
  fun d _ => lvl_connOn_of_root_conn hPE hconn d

/-- **Bounded activation from root connectivity**: the two inputs are the instance's connectivity
and the per-level component counts, both only below the stopping depth. -/
theorem tower_hact_bd_of_root_conn {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (D : ℕ)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hc : ∀ (d i : ℕ), d < D → i < 2 →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i)) :
    ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e :=
  tower_hact_bd_of_lvl_connOn D (lvl_connOn_bd_of_root_conn hPE D hconn) hc

/-! ## The stopping display with derived activation -/

/-- **§4's display with the activation derived from connectivity.**  `contractDisplay_stop`'s
`hact` is replaced by the instance's connectivity above the stopping depth and the per-level
non-generation counts. -/
theorem contractDisplay_stop_conn {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hc : ∀ (d i : ℕ), d < D → i < 2 →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i))
    (hstop : (lvlVerts G P E₀ D).card ≤ 1) :
    IsMSFOf G E₀ (answer G P E₀ D ∅) ∧
      wsum G (answer G P E₀ D ∅) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) ∧
      3 * (answer G P E₀ D ∅).card ≤ 4 * P.card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) :=
  contractDisplay_stop hPE hP D (tower_hact_bd_of_root_conn hPE D hconn hc) hstop

/-- **The depth-budget form**: `hstop` is derived from `|P| ≤ 4^D` by the bounded measure. -/
theorem contractDisplay_stop_conn_of_pow {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hc : ∀ (d i : ℕ), d < D → i < 2 →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i))
    (hd : P.card ≤ 4 ^ D) :
    IsMSFOf G E₀ (answer G P E₀ D ∅) ∧
      wsum G (answer G P E₀ D ∅) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) ∧
      3 * (answer G P E₀ D ∅).card ≤ 4 * P.card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) :=
  contractDisplay_stop_of_pow hPE hP D (tower_hact_bd_of_root_conn hPE D hconn hc) hd

/-- **The headline conclusion alone**: with connectivity and non-generation above `D`, the spliced
answer is an MSF of the instance.  Compare `Tower.tower_sound_conn`, which needs activation at
every depth. -/
theorem tower_msf_of_stop_conn {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hc : ∀ (d i : ℕ), d < D → i < 2 →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i))
    (hstop : (lvlVerts G P E₀ D).card ≤ 1) :
    IsMSFOf G E₀ (answer G P E₀ D ∅) :=
  (contractDisplay_stop_conn hPE hP D hconn hc hstop).1

/-! ## The demo: `StopWitness.G4` with the activation derived -/

namespace ActivationBdDemo

/-- The instance `G4` is connected on its vertex set — the instance's own edges already span it. -/
theorem G4_conn_root : ∀ u ∈ (Finset.univ : Finset (Fin 4)),
    ∀ w ∈ (Finset.univ : Finset (Fin 4)),
      Conn G4 (Finset.univ : Finset (Fin 3)) u w :=
  fun u _ w _ => Conn.mono (Finset.subset_univ _) (conn_final u w)

/-- Inside the first phase forest `{0, 1}` a vertex's component is its pair. -/
theorem G4_compOn_pair (v : Fin 4) :
    compOn G4 (Finset.univ : Finset (Fin 4)) ({0, 1} : Finset (Fin 3)) v =
      Finset.univ.filter (fun x : Fin 4 => pairCode x = pairCode v) := by
  ext x
  rw [mem_compOn, Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ _, ((conn_pair_iff v x).1 h.2).symm⟩,
    fun h => ⟨Finset.mem_univ _, (conn_pair_iff v x).2 h.2.symm⟩⟩

/-- The first phase forest leaves exactly two instance components. -/
theorem G4_compCountOn_pair :
    compCountOn G4 (Finset.univ : Finset (Fin 4)) ({0, 1} : Finset (Fin 3)) = 2 := by
  rw [compCountOn]
  have h : (Finset.univ : Finset (Fin 4)).image
      (compOn G4 (Finset.univ : Finset (Fin 4)) ({0, 1} : Finset (Fin 3)))
      = ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      rw [G4_compOn_pair]
      fin_cases v <;> decide
    · rintro (rfl | rfl)
      · exact ⟨0, by rw [G4_compOn_pair]; decide⟩
      · exact ⟨2, by rw [G4_compOn_pair]; decide⟩
  rw [h]
  decide

/-- **Non-generation at the only activated level**: at level `0` (the instance itself) the empty
forest has four components and the first phase forest two, so both phases start on at least two
components. -/
theorem G4_hc : ∀ (d i : ℕ), d < 1 → i < 2 →
    2 ≤ compCountOn (lvlGraph G4 (Finset.univ : Finset (Fin 4))
        (Finset.univ : Finset (Fin 3)) d)
      (lvlVerts G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) d)
      (phaseChain (lvlGraph G4 (Finset.univ : Finset (Fin 4))
        (Finset.univ : Finset (Fin 3)) d)
        (lvlE G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) d) i) := by
  intro d i hd hi
  have hd0 : d = 0 := by omega
  subst hd0
  have hi' : i = 0 ∨ i = 1 := by omega
  change 2 ≤ compCountOn G4 (Finset.univ : Finset (Fin 4))
    (phaseChain G4 (Finset.univ : Finset (Fin 3)) i)
  rcases hi' with rfl | rfl
  · rw [show phaseChain G4 (Finset.univ : Finset (Fin 3)) 0 = (∅ : Finset (Fin 3)) from rfl,
      compCountOn_empty]
    decide
  · rw [phaseChain_one, G4_compCountOn_pair]

/-- **The display fires on the concrete instance with the activation derived**: MSF, the weight
telescope, the `4/3` bound, and the level quartering, all with `G4`'s connectivity as the only
structural input. -/
theorem G4_display_conn :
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
  contractDisplay_stop_conn (G := G4) (P := Finset.univ) (E₀ := Finset.univ)
    stop_hPE stop_hP 1 G4_conn_root G4_hc stop_hstop

/-- The answer is the three-edge tree, so the display's MSF is the concrete `{0, 1, 2}`. -/
theorem G4_display_conn_msf :
    IsMSFOf G4 (Finset.univ : Finset (Fin 3))
      ({0, 1, 2} : Finset (Fin 3)) := by
  have h := G4_display_conn.1
  rwa [stop_witness_answer] at h

/-- The display's size bound at its sharpest: `3·3 ≤ 4·4`. -/
theorem G4_display_conn_bound : 3 * (3 : ℕ) ≤ 4 * 4 := by
  have h := G4_display_conn.2.2.1
  rw [stop_witness_answer] at h
  have : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  rw [this] at h
  exact h

/-- The work account on the instance: one level (4 vertices, 3 edges) touched once. -/
theorem G4_work : 3 * totalWork (G := G4) (Finset.univ : Finset (Fin 4))
    (Finset.univ : Finset (Fin 3)) 1 ≤ 4 * 4 + 3 * (1 * 3) :=
  contractDisplay_stop_work (G := G4) (P := Finset.univ) (E₀ := Finset.univ) stop_hPE 1
    (tower_hact_bd_of_root_conn stop_hPE 1 G4_conn_root G4_hc)

end ActivationBdDemo

end DLMST