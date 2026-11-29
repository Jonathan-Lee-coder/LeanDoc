/-
The §4 result as one theorem: a structure collecting every input the contraction recursion needs,
and a statement producing an MSF of the instance with the `4/3` size bound and the level-forest
weight identity.  The assumptions are data — nothing is hidden in the statement.

**Boundary.**  The unbounded activation field is inconsistent (see `towerInputs_false`): the
measure forces the bottom level to one vertex, where no phase can be active.  The theorems that
consumed it were therefore **abolished in 第 243 批**; only the refutations (`towerInputs_false`,
`mst_main_log_hypotheses_false`, `mst_main_root_conn_hypotheses_false`) remain, plus
`mst_main_stop`, the satisfiable interface: activation is only required above a stopping depth `D`
where the instance has collapsed, and the size bound is the forest bound `|P| - 1`.
-/
import DLMST.ContractStrategy

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

open Classical

/-- Everything the §4 recursion needs from an instance, in one record: endpoints inside `P`, `P`
nonempty, every component of every level has an outgoing edge, and the depth is large enough for the
instance to terminate. -/
structure TowerInputs (G : WGraph V E) (P : Finset V) (E₀ : Finset E) (d : ℕ) : Prop where
  hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P
  hP : 0 < P.card
  hact : ∀ (d i : ℕ), i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
    ∃ e ∈ lvlE G P E₀ d,
      leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e
  hd : P.card ≤ 4 ^ d

/-- **`TowerInputs` is inconsistent.**  Unbounded activation contradicts the measure, so every
theorem conditioned on it was vacuous and has been abolished (第 243 批).  The content lives in
`tower_sound_bd` / `mst_main_stop`, whose assumptions are satisfiable. -/
theorem towerInputs_false (G : WGraph V E) (P : Finset V) (E₀ : Finset E) (d : ℕ)
    (h : TowerInputs G P E₀ d) : False :=
  activated_false_of_pos h.hPE h.hP h.hact

/-- The hypotheses of the abolished `mst_main_log` are inconsistent as well (they include
unbounded activation). -/
theorem mst_main_log_hypotheses_false (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hact : ∀ (d i : ℕ), i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e) :
    False :=
  activated_false_of_pos hPE hP hact

/-- The hypotheses of the abolished `mst_main_root_conn` are inconsistent as well: they derive
activation. -/
theorem mst_main_root_conn_hypotheses_false (G : WGraph V E) (P : Finset V) (E₀ : Finset E)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w)
    (hc : ∀ (d i : ℕ), i < 2 →
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i)) :
    False :=
  root_conn_false_of_pos hPE hP hconn hc

/-- **The satisfiable §4 interface**: the recursion stops at a depth `D` where the instance has at
most one vertex, and activation is required only strictly above `D`.  The answer is an MSF with at
most `|P| - 1` edges.  The `4/3` bound is not claimed: the measure needs the phases at the bottom
level, which cannot exist. -/
theorem mst_main_stop (G : WGraph V E) (P : Finset V) (E₀ : Finset E) (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hstop : (lvlVerts G P E₀ D).card ≤ 1) :
    ∃ F : Finset E, IsMSFOf G E₀ F ∧ F.card ≤ P.card - 1 :=
  ⟨answer G P E₀ D ∅, tower_msf_of_stop hPE hP D hact hstop,
    tower_msf_of_stop_card hPE hP D hact hstop⟩

end DLMST
