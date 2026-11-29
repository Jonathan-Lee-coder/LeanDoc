/-
# The answer is a spanning tree: exact cardinality `|P| - 1`

`IsMSFOf` already includes spanning (`IsSpanningForestOf`'s third conjunct: every non-loop instance
edge has its ends connected in `T`).  On a **connected** instance this upgrades to spanning in the
vertex sense, and then batch 147's counting identity fixes the cardinality:

  `card_eq_card_sub_one_of_isMSFOf_conn` :  `IsMSFOf G E₀ F` ⇒ `|F| = |P| - 1`.

Consequences for the §4 tower (`mst_main_terminate`, `stopData`): the answer is a *spanning tree*
of the instance, its cardinality is exactly `|P| - 1` — so `3|F| ≤ 4|P|` is an immediate
inequality rather than a counting theorem — and the MSF is a tree, not just a forest.

Bookkeeping: still §4-internal; B1's §3.6 interface, B2 and general Lemma 3.7 untouched.
-/
import DLMST.TerminateCount

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

open Classical

/-! ## Transporting connectivity from the instance to its spanning forest -/

set_option linter.unusedSectionVars false in
/-- A spanning forest of `S` connects whatever `S` connects: every `S`-path can be walked in `T`
(non-loop edges by the spanning property, loops by reflexivity). -/
theorem conn_of_spanningForest {S T : Finset E}
    (hspan : ∀ e ∈ S, G.src e ≠ G.dst e → Conn G T (G.src e) (G.dst e)) {u v : V}
    (h : Conn G S u v) : Conn G T u v := by
  induction h with
  | refl => exact Conn.refl _
  | step e he =>
      by_cases hloop : G.src e = G.dst e
      · exact hloop ▸ Conn.refl (G.src e)
      · exact hspan e he hloop
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **On a connected instance every MSF is a spanning tree**: `|F| = |P| - 1`. -/
theorem card_eq_card_sub_one_of_isMSFOf_conn {G : WGraph V E} {P : Finset V} {E₀ F : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) (h : IsMSFOf G E₀ F) :
    F.card = P.card - 1 :=
  card_eq_card_sub_one_of_spanning h.1.1 (fun e he => hPE e (h.1.2.1 he)) hP
    (fun u hu w hw => conn_of_spanningForest h.1.2.2 (hconn u hu w hw))

/-! ## The tower's answer -/

/-- **The tower's MSF is a spanning tree**: `∃F, IsMSFOf · ∧ |F| = |P| - 1`. -/
theorem mst_terminate_tree {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    ∃ F, IsMSFOf G E₀ F ∧ F.card = P.card - 1 :=
  let ⟨F, hF, _⟩ := mst_main_terminate hPE hP hconn
  ⟨F, hF, card_eq_card_sub_one_of_isMSFOf_conn hPE hP hconn hF⟩

/-- **The `4/3` bound is immediate** for the tree: `3(|P| - 1) ≤ 4|P|`. -/
theorem mst_terminate_three {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    ∃ F, IsMSFOf G E₀ F ∧ 3 * F.card ≤ 4 * P.card :=
  let ⟨F, hF, hcard⟩ := mst_terminate_tree hPE hP hconn
  ⟨F, hF, by omega⟩

/-- At the first spanning level the tower's answer is a tree too. -/
theorem stopData_card {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    ∃ D, D ≤ stopDepth P ∧
      IsMSFOf G E₀
        (answer G P E₀ D (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1)) ∧
      (answer G P E₀ D (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1)).card =
        P.card - 1 := by
  obtain ⟨D, hD, hmsf, _⟩ := stopData hPE hP hconn
  exact ⟨D, hD, hmsf, card_eq_card_sub_one_of_isMSFOf_conn hPE hP hconn hmsf⟩

/-! ## The demo on `G4` -/

namespace SpanningTreeDemo

/-- On `G4` the MSF has exactly three edges (`|P| - 1` with `|P| = 4`). -/
theorem G4_tree : ∃ F, IsMSFOf G4 (Finset.univ : Finset (Fin 3)) F
    ∧ F.card = (Finset.univ : Finset (Fin 4)).card - 1 :=
  mst_terminate_tree stop_hPE stop_hP ActivationBdDemo.G4_conn_root

/-- The `4/3` inequality, now from the exact count: `9 ≤ 16`. -/
theorem G4_three : ∃ F, IsMSFOf G4 (Finset.univ : Finset (Fin 3)) F ∧ 3 * F.card ≤ 4 * 4 :=
  mst_terminate_three stop_hPE stop_hP ActivationBdDemo.G4_conn_root

end SpanningTreeDemo

end DLMST