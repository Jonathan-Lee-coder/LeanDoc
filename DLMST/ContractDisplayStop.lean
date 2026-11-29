/-
# §4's display in stopping form

`ContractStrategy.contractDisplay` (abolished in 第 243 批) stated §4's display at a depth `d` with
`|P| ≤ 4^d`, but its activation hypothesis `hact` ranged over **all** depths.
`VacAudit.contractDisplay_hypotheses_false` shows that hypothesis set is unsatisfiable: the level
`d` instance has collapsed to a single vertex, so no level-`d` edge can *leave* a vertex, and
`leaves` cannot be produced.  The theorem was therefore vacuously true and proved nothing about the
recursion; it has been removed from the corpus.

This module closes that gap in the same way `Tower.tower_msf_of_stop` repairs termination: run the
activation only **above the stopping depth**.  The hypothesis set becomes

  `hact : ∀ d < D, ∀ i < 2, …`   (activation only for levels that have not collapsed yet),
  `hstop : |V_D| ≤ 1`            (the depth-`D` instance has one vertex),

which is consistent (`DisplayStopDemo` instantiates it on a one-vertex instance), and the
conclusion is the full display: MSF, the weight telescope, the `3·|answer| ≤ 4·|P|` output bound,
and per-level quartering **only for the activated levels**.

Every ingredient is already machine-checked for an unbounded `hact`
(`Tower.tower_msf_of_stop`, `Tower.tower_wsum`, `Tower.tower_card`,
`ContractStrategy.lvlForest_card_le_lvlVerts`, `ContractStrategy.four_mul_lvlVerts_succ_le`,
`LinearTime.three_mul_sum_lvlVerts_le_bd`); each of those proofs only ever uses activation at the
level where the measure step happens, so the bounded reproofs here are literal restrictions of the
existing arguments.  No new mathematical content is introduced — the point is that the display's
hypothesis set is no longer empty.
-/
import DLMST.LinearTime
import DLMST.ContractStrategy
import DLMST.PortalFixed

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

open Classical

/-! ## The bounded level step -/

/-- **One level of measure charges the child, with activation only above the stopping depth.**
Same proof as `ContractStrategy.four_mul_lvlVerts_succ_le`, which uses `hact` at level `j` only. -/
theorem four_mul_lvlVerts_succ_le_bd {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    {j : ℕ} (hj : j < D) :
    4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card := by
  rw [lvlVerts_succ_chain]
  exact four_mul_repSet_card_le (G := lvlGraph G P E₀ j) (P := lvlVerts G P E₀ j) 2
    (by norm_num) (lvlE G P E₀ j) (phaseChain (lvlGraph G P E₀ j) (lvlE G P E₀ j))
    rfl (fun i => rfl) (lvl_hPE hPE j) (fun i hi => hact j i hj hi)

/-- **The measure forces the bottom, with bounded activation**: `|P| ≤ 4^D` implies the level-`D`
instance has at most one vertex.  Compare `TowerDepth.lvlVerts_card_le_one_of_le_pow`, whose proof
`four_pow_mul_lvlVerts_le` is replaced by the bounded `LinearTime.four_pow_mul_lvlVerts_le_bd`. -/
theorem lvlVerts_card_le_one_of_le_pow_bd {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hd : P.card ≤ 4 ^ D) : (lvlVerts G P E₀ D).card ≤ 1 := by
  have h4 := four_pow_mul_lvlVerts_le_bd (G := G) (P := P) (E₀ := E₀) hPE hP D hact D le_rfl
  have hpow : 0 < 4 ^ D := Nat.pow_pos (by norm_num)
  have hle : 4 ^ D * (lvlVerts G P E₀ D).card ≤ 4 ^ D * 1 := by
    calc 4 ^ D * (lvlVerts G P E₀ D).card ≤ P.card := h4
      _ ≤ 4 ^ D := hd
      _ = 4 ^ D * 1 := (Nat.mul_one _).symm
  exact Nat.le_of_mul_le_mul_left hle hpow

/-! ## The bounded display bounds -/

/-- **The output bound, with bounded activation**: `3·Σ_{j<d}|F_j| ≤ 4·|P|` for `d ≤ D`.
`ContractStrategy.three_mul_sum_lvlForest_le` with `three_mul_sum_lvlVerts_le` replaced by the
bounded `LinearTime.three_mul_sum_lvlVerts_le_bd`. -/
theorem three_mul_sum_lvlForest_le_bd {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    {d : ℕ} (hd : d ≤ D) :
    3 * (Finset.sum (Finset.range d) (fun j => (lvlForest G P E₀ j).card)) ≤ 4 * P.card := by
  have hV := three_mul_sum_lvlVerts_le_bd (G := G) (P := P) (E₀ := E₀) hPE D hact d hd
  have hsum : Finset.sum (Finset.range d) (fun j => (lvlForest G P E₀ j).card) ≤
      Finset.sum (Finset.range d) (fun j => (lvlVerts G P E₀ j).card) :=
    Finset.sum_le_sum fun j _ => lvlForest_card_le_lvlVerts hPE j
  omega

/-- **The terminating answer has `3·|answer| ≤ 4·|P|`, with bounded activation.** -/
theorem answer_card_le_third_bd {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    {d : ℕ} (hd : d ≤ D) : 3 * (answer G P E₀ d ∅).card ≤ 4 * P.card := by
  rw [tower_card (G := G) (P := P) (E₀ := E₀) d ∅ (Finset.empty_subset _),
    Finset.card_empty, Nat.add_zero]
  exact three_mul_sum_lvlForest_le_bd hPE D hact hd

/-! ## The display -/

/-- **§4's display in stopping form.**  If the phases are activated at every level **above** the
stopping depth `D`, and the level-`D` instance has collapsed to a single vertex, then the spliced
answer is an MSF of the instance, its weight is the sum of the activated level forests' weights, it
has at most `4/3` of the instance's vertices in edges, and every activated level quarters the
vertex set.  Unlike the abolished `ContractStrategy.contractDisplay` this hypothesis set is
consistent; see `DisplayStopDemo.loop_display`. -/
theorem contractDisplay_stop {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hstop : (lvlVerts G P E₀ D).card ≤ 1) :
    IsMSFOf G E₀ (answer G P E₀ D ∅) ∧
      wsum G (answer G P E₀ D ∅) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) ∧
      3 * (answer G P E₀ D ∅).card ≤ 4 * P.card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) :=
  ⟨tower_msf_of_stop hPE hP D hact hstop,
    by
      rw [tower_wsum (G := G) (P := P) (E₀ := E₀) D ∅ (Finset.empty_subset _)]
      simp [wsum],
    answer_card_le_third_bd hPE D hact (le_refl D),
    fun j hj => four_mul_lvlVerts_succ_le_bd (G := G) (P := P) (E₀ := E₀) hPE D hact hj⟩

/-- **The depth-budget form**: the stopping hypothesis can be *derived* from `|P| ≤ 4^D` rather
than assumed, by the bounded measure.  This is the stopping analogue of `tower_terminates`. -/
theorem contractDisplay_stop_of_pow {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hd : P.card ≤ 4 ^ D) :
    IsMSFOf G E₀ (answer G P E₀ D ∅) ∧
      wsum G (answer G P E₀ D ∅) =
        Finset.sum (Finset.range D) (fun j => wsum G (lvlForest G P E₀ j)) ∧
      3 * (answer G P E₀ D ∅).card ≤ 4 * P.card ∧
      (∀ j, j < D → 4 * (lvlVerts G P E₀ (j + 1)).card ≤ (lvlVerts G P E₀ j).card) :=
  contractDisplay_stop hPE hP D hact (lvlVerts_card_le_one_of_le_pow_bd hPE hP D hact hd)

/-- **The display's weight read on the levels**: each level forest is weighed by its own level
graph, which is where the summands live. -/
theorem contractDisplay_stop_wsum_lvl {G : WGraph V E} {P : Finset V} {E₀ : Finset E} (D : ℕ) :
    wsum G (answer G P E₀ D ∅) =
      Finset.sum (Finset.range D)
        (fun j => wsum (lvlGraph G P E₀ j) (lvlForest G P E₀ j)) := by
  rw [tower_wsum_lvl (G := G) (P := P) (E₀ := E₀) D ∅ (Finset.empty_subset _), wsum];
  simp

/-- **The display's work account, with bounded activation**: the recursion touches at most
`(4/3)·|P| + D·|E₀|` items down to the stopping depth.  This is §4's cost statement, in the
counting model — no machine is involved. -/
theorem contractDisplay_stop_work {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e) :
    3 * totalWork (G := G) P E₀ D ≤ 4 * P.card + 3 * (D * E₀.card) :=
  tower_work_le_bd hPE D hact (le_refl D)

/-! ## The stopping hypotheses are consistent

The unbounded display's hypotheses are refuted by `VacAudit.contractDisplay_hypotheses_false`; the
stopping display's are not.  The instance below is the one-vertex loop graph of `PortalFixed` with
`D = 0`: activation is vacuous (`d < 0`), and the level-`0` instance is the instance itself, whose
vertex set is a singleton.  So all four conjuncts hold with live conclusions (`3·|answer| ≤ 4`,
the answer is an MSF), on a genuine `WGraph`. -/

namespace DisplayStopDemo

/-- The one-vertex loop graph with `D = 0` has no level to activate. -/
theorem loop_hact :
    ∀ (d i : ℕ), d < 0 → i < 2 → ∀ v ∈ lvlVerts LoopG (Finset.univ : Finset (Fin 1))
      (Finset.univ : Finset (Fin 1)) d,
      ∃ e ∈ lvlE LoopG (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1)) d,
        leaves (lvlGraph LoopG (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1)) d)
          (phaseChain (lvlGraph LoopG (Finset.univ : Finset (Fin 1))
            (Finset.univ : Finset (Fin 1)) d)
            (lvlE LoopG (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1)) d) i) v e :=
  fun d _ hd => absurd hd (Nat.not_lt_zero d)

/-- The level-`0` instance is the instance, so the stopping hypothesis holds for a one-vertex
instance with `D = 0`. -/
theorem loop_hstop : (lvlVerts LoopG (Finset.univ : Finset (Fin 1))
    (Finset.univ : Finset (Fin 1)) 0).card ≤ 1 := by
  simp [lvlVerts, lvlData]

/-- **The display fires with no vauous hypothesis.**  On the one-vertex loop graph at `D = 0` the
stopping display gives an MSF and the `4/3` bound. -/
theorem loop_display :
    IsMSFOf LoopG (Finset.univ : Finset (Fin 1)) (answer LoopG (Finset.univ : Finset (Fin 1))
      (Finset.univ : Finset (Fin 1)) 0 ∅) ∧
      wsum LoopG (answer LoopG (Finset.univ : Finset (Fin 1))
        (Finset.univ : Finset (Fin 1)) 0 ∅) =
        Finset.sum (Finset.range 0) (fun j => wsum LoopG (lvlForest LoopG
          (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1)) j)) ∧
      3 * (answer LoopG (Finset.univ : Finset (Fin 1))
        (Finset.univ : Finset (Fin 1)) 0 ∅).card ≤
        4 * (Finset.univ : Finset (Fin 1)).card ∧
      (∀ j, j < 0 → 4 * (lvlVerts LoopG (Finset.univ : Finset (Fin 1))
        (Finset.univ : Finset (Fin 1)) (j + 1)).card ≤
        (lvlVerts LoopG (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1)) j).card) :=
  contractDisplay_stop (G := LoopG) (P := Finset.univ) (E₀ := Finset.univ)
    (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (by simp) 0 loop_hact loop_hstop

/-- The display's strongest conjunct on this instance, separately: the answer is an MSF. -/
theorem loop_msf : IsMSFOf LoopG (Finset.univ : Finset (Fin 1))
    (answer LoopG (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 1)) 0 ∅) :=
  loop_display.1

/-- The `4/3` output bound, separately, on the same instance. -/
theorem loop_bound : 3 * (answer LoopG (Finset.univ : Finset (Fin 1))
    (Finset.univ : Finset (Fin 1)) 0 ∅).card ≤ 4 := by
  simpa using loop_display.2.2.1

end DisplayStopDemo

end DLMST