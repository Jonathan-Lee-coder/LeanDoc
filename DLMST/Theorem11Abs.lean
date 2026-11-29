/-
# Theorem 1.1 in §2's own predicates

`mst_theorem_1_1` states the answer as `IsMSFOf G univ` — the *relative* minimum.  §2's headline
predicate is the absolute `IsMSF`, and the paper's sentence is "computes a minimum spanning tree".
This file closes that last terminological gap with no new mathematics:

* `answerMST_isMSF` — the answer is `IsMSF` (via `IsMSFOf.isMSF_of_univ`);
* `answerMST_isSpanningForest` — it is a spanning forest of the whole graph;
* `answerMST_le_wsum` — its weight is `≤` every spanning forest's, i.e. it attains the minimum;
* `answerMST_eq_kruskal` — some Kruskal output has the same weight (`exists_kruskal_msf`).

Premises are only `[Nonempty V]` and connectivity, as in Theorem 1.1.
-/
import DLMST.Theorem11
import DLMST.MsfUnique

namespace DLMST

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **The answer is a minimum spanning forest in §2's absolute sense.** -/
theorem answerMST_isMSF [Nonempty V]
    (hconn : ∀ u v : V, Conn G (Finset.univ : Finset E) u v) :
    IsMSF G (answerMST G (Finset.univ : Finset V) (Finset.univ : Finset E)
      (univ_hPE G) univ_hP (fun u _ w _ => hconn u w)) :=
  IsMSFOf.isMSF_of_univ (G := G) (mst_theorem_1_1 (G := G) hconn).1

/-- **The answer spans the whole graph.** -/
theorem answerMST_isSpanningForest [Nonempty V]
    (hconn : ∀ u v : V, Conn G (Finset.univ : Finset E) u v) :
    IsSpanningForest G (answerMST G (Finset.univ : Finset V) (Finset.univ : Finset E)
      (univ_hPE G) univ_hP (fun u _ w _ => hconn u w)) :=
  (answerMST_isMSF hconn).1

/-- **The answer attains the minimum weight** over all spanning forests. -/
theorem answerMST_le_wsum [Nonempty V]
    (hconn : ∀ u v : V, Conn G (Finset.univ : Finset E) u v)
    {F' : Finset E} (hF' : IsSpanningForest G F') :
    wsum G (answerMST G (Finset.univ : Finset V) (Finset.univ : Finset E)
      (univ_hPE G) univ_hP (fun u _ w _ => hconn u w)) ≤ wsum G F' :=
  (answerMST_isMSF hconn).2 F' hF'

/-- **Kruskal's output has the answer's weight** — `exists_kruskal_msf` plus `msf_wsum_unique`. -/
theorem answerMST_eq_kruskal [Nonempty V]
    (hconn : ∀ u v : V, Conn G (Finset.univ : Finset E) u v) :
    ∃ K : Finset E, IsMSF G K ∧
      wsum G (answerMST G (Finset.univ : Finset V) (Finset.univ : Finset E)
        (univ_hPE G) univ_hP (fun u _ w _ => hconn u w)) = wsum G K := by
  obtain ⟨_, K, _, hK⟩ := exists_kruskal_msf (G := G)
  exact ⟨K, hK, IsMSF.wsum_eq (answerMST_isMSF hconn) hK⟩

/-- **Absolute count form**: the answer has `|V| - 1` edges and `3|F| ≤ 4|V|`. -/
theorem answerMST_card_abs [Nonempty V]
    (hconn : ∀ u v : V, Conn G (Finset.univ : Finset E) u v) :
    (answerMST G (Finset.univ : Finset V) (Finset.univ : Finset E)
        (univ_hPE G) univ_hP (fun u _ w _ => hconn u w)).card = Fintype.card V - 1 ∧
      3 * (answerMST G (Finset.univ : Finset V) (Finset.univ : Finset E)
        (univ_hPE G) univ_hP (fun u _ w _ => hconn u w)).card ≤ 4 * Fintype.card V := by
  have h := mst_theorem_1_1 (G := G) hconn
  exact ⟨h.2.1, h.2.2.1⟩

namespace Theorem11Demo

/-- On `G4`: the §4 answer is an absolute MSF, spanning, of weight three (two light edges plus one of
weight 2), and attains the minimum. -/
theorem G4_answer_isMSF_abs : IsMSF G4
    (answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
      (univ_hPE G4) univ_hP (fun u _ w _ => G4_conn u w)) :=
  answerMST_isMSF (G := G4) G4_conn

theorem G4_answer_le_every : ∀ F' : Finset (Fin 3), IsSpanningForest G4 F' →
    wsum G4 (answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
      (univ_hPE G4) univ_hP (fun u _ w _ => G4_conn u w)) ≤ wsum G4 F' :=
  fun _ hF' => answerMST_le_wsum (G := G4) G4_conn hF'

end Theorem11Demo

end DLMST