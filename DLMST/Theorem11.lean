/-
# Theorem 1.1, at the specification level

The paper's headline is a single sentence: a deterministic linear-time algorithm computes a minimum
spanning tree.  `Algorithm.lean` and `AlgorithmWork.lean` prove its §4 core (an MSF, exactly
`|V| - 1` edges, the `4/3` bound, logarithmic depth, the work bound) but always for an instance
`(P, E₀)` with three premises supplied by the caller.  This file states the top-level theorem once,
with the whole graph as instance — `P = E₀ = univ` — so the only premises left are the two the paper
uses: at least one vertex, and connectivity.

The bundle records, for `F := answerMST G univ univ`:

* `IsMSFOf G univ F` — it is a minimum spanning forest of the graph;
* `|F| = |V| - 1` — it is a tree;
* `3|F| ≤ 4|V|` — the paper's constant;
* `wsum G F = wsum G K` for **every** `IsMSF G K`, in particular Kruskal's output
  (`kruskal_exists`) — the contraction algorithm computes the classical MST, not merely *an* MSF;
* `stopIndex ≤ log₄|V| + 1` and `4^stopIndex ≤ |V|` — logarithmic depth;
* `3·totalWork ≤ 4|V| + 3(log₄|V|+1)|E|` — the work bound at the algorithm's own depth.

Two honest boundaries are unchanged.  B2: `totalWork` counts item touches, so "linear time" here is
that counting model, not a RAM model.  B1: the §3.6 interface is not used — the display's
`CallOut`-based cost account is a separate programme.  And the algorithm is a *specification*: it is
built from `Classical.choice` (`exists_msfof`, `Nat.find`), so this theorem certifies the output, not
an executable running time in the machine's sense.
-/
import DLMST.Algorithm
import DLMST.AlgorithmWork
import DLMST.Greedy

open Classical

namespace DLMST

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- The ambient spanning-forest predicate is the relative one at `univ`. -/
theorem isSpanningForest_univ_iff {F : Finset E} :
    IsSpanningForest G F ↔ IsSpanningForestOf G (Finset.univ : Finset E) F := by
  constructor
  · intro h
    exact ⟨h.1, Finset.subset_univ _, fun e _ hne => h.2 e hne⟩
  · intro h
    exact ⟨h.1, fun e hne => h.2.2 e (Finset.mem_univ e) hne⟩

/-- The instance premises at `P = E₀ = univ`, with no hypotheses. -/
theorem univ_hPE (G : WGraph V E) :
    ∀ e ∈ (Finset.univ : Finset E), G.src e ∈ (Finset.univ : Finset V) ∧
      G.dst e ∈ (Finset.univ : Finset V) :=
  fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩

theorem univ_hP [Nonempty V] : 0 < (Finset.univ : Finset V).card :=
  Finset.card_pos.mpr Finset.univ_nonempty

/-- **The §4 answer has the weight of every MSF** — in particular of Kruskal's, which `Greedy.lean`
produces without an oracle. -/
theorem answerMST_wsum_eq [Nonempty V] {K : Finset E} (hK : IsMSF G K)
    (hconn : ∀ u ∈ (Finset.univ : Finset V), ∀ w ∈ (Finset.univ : Finset V),
      Conn G (Finset.univ : Finset E) u w) :
    wsum G (answerMST G (Finset.univ : Finset V) (Finset.univ : Finset E)
      (univ_hPE G) univ_hP hconn) = wsum G K := by
  have hA := answerMST_isMSFOf G (Finset.univ : Finset V) (Finset.univ : Finset E)
    (univ_hPE G) univ_hP hconn
  have hKu := hK.msfof_univ (G := G)
  refine le_antisymm (hA.2 K ?_) (hKu.2 _ hA.1)
  exact isSpanningForest_univ_iff.mp hK.1

/-- **The §4 answer is an MSF in the ambient sense** when the instance is the whole graph — the
bridge from `IsMSFOf G univ` to §2's `IsMSF`. -/
theorem IsMSFOf.isMSF_of_univ {F : Finset E}
    (h : IsMSFOf G (Finset.univ : Finset E) F) : IsMSF G F :=
  ⟨isSpanningForest_univ_iff.mpr h.1,
    fun F' hF' => h.2 F' (isSpanningForest_univ_iff.mp hF')⟩

/-- Kruskal's listing gives an MSF of the whole graph. -/
theorem exists_kruskal_msf : ∃ (l : List E) (K : Finset E), Sorted G l ∧ IsMSF G K := by
  obtain ⟨l, hl, hK⟩ := kruskal_exists (G := G)
  exact ⟨l, _, hl, hK⟩

/-- **Theorem 1.1, at the specification level.**  On a nonempty connected graph, the §4 algorithm's
output is a minimum spanning tree with the paper's bounds, and its weight is the classical MST
weight (Kruskal). -/
theorem mst_theorem_1_1 [Nonempty V]
    (hconn : ∀ u v : V, Conn G (Finset.univ : Finset E) u v) :
    IsMSFOf G (Finset.univ : Finset E)
        (answerMST G (Finset.univ : Finset V) (Finset.univ : Finset E)
          (univ_hPE G) univ_hP (fun u _ w _ => hconn u w)) ∧
      (answerMST G (Finset.univ : Finset V) (Finset.univ : Finset E)
          (univ_hPE G) univ_hP (fun u _ w _ => hconn u w)).card = Fintype.card V - 1 ∧
      3 * (answerMST G (Finset.univ : Finset V) (Finset.univ : Finset E)
          (univ_hPE G) univ_hP (fun u _ w _ => hconn u w)).card ≤ 4 * Fintype.card V ∧
      (∀ K : Finset E, IsMSF G K →
        wsum G (answerMST G (Finset.univ : Finset V) (Finset.univ : Finset E)
          (univ_hPE G) univ_hP (fun u _ w _ => hconn u w)) = wsum G K) ∧
      stopIndex G (Finset.univ : Finset V) (Finset.univ : Finset E)
          (univ_hPE G) univ_hP (fun u _ w _ => hconn u w) ≤
        Nat.log 4 (Fintype.card V) + 1 ∧
      4 ^ (stopIndex G (Finset.univ : Finset V) (Finset.univ : Finset E)
          (univ_hPE G) univ_hP (fun u _ w _ => hconn u w)) ≤ Fintype.card V ∧
      3 * totalWork (G := G) (Finset.univ : Finset V) (Finset.univ : Finset E)
          (stopIndex G (Finset.univ : Finset V) (Finset.univ : Finset E)
            (univ_hPE G) univ_hP (fun u _ w _ => hconn u w)) ≤
        4 * Fintype.card V + 3 * (Nat.log 4 (Fintype.card V) + 1) * Fintype.card E := by
  have hPE := univ_hPE (G := G)
  have hP := univ_hP (V := V)
  have hc : ∀ u ∈ (Finset.univ : Finset V), ∀ w ∈ (Finset.univ : Finset V),
      Conn G (Finset.univ : Finset E) u w := fun u _ w _ => hconn u w
  refine ⟨answerMST_isMSFOf G _ _ hPE hP hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := answerMST_card G (Finset.univ : Finset V) (Finset.univ : Finset E) hPE hP hc
    simpa only [Finset.card_univ] using h
  · have h := answerMST_three G (Finset.univ : Finset V) (Finset.univ : Finset E) hPE hP hc
    simpa only [Finset.card_univ] using h
  · intro K hK
    exact answerMST_wsum_eq hK hc
  · have h := stopIndex_le_log (G := G) (P := (Finset.univ : Finset V)) (E₀ := (Finset.univ : Finset E)) hPE hP hc
    exact le_trans (by simpa only [Finset.card_univ] using h) (Nat.le_succ _)
  · have h := stopIndex_pow_le (G := G) (P := (Finset.univ : Finset V)) (E₀ := (Finset.univ : Finset E)) hPE hP hc
    simpa only [Finset.card_univ] using h
  · have h := stopIndex_work_stopDepth (G := G) (P := (Finset.univ : Finset V)) (E₀ := (Finset.univ : Finset E))
      hPE hP hc
    simpa only [Finset.card_univ, stopDepth, Nat.mul_assoc] using h

/-! ## The demo on `G4` -/

namespace Theorem11Demo

/-- The §4 answer on `G4` is an MSF in the ambient sense. -/
theorem G4_answer_isMSF :
    IsMSF G4 (answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
      (univ_hPE G4) univ_hP (fun u _ w _ => ActivationBdDemo.G4_conn_root u
        (Finset.mem_univ u) w (Finset.mem_univ w))) :=
  IsMSFOf.isMSF_of_univ
    (answerMST_isMSFOf G4 _ _ _ _ _)

/-- **Its weight is Kruskal's** on `G4`: the two algorithms agree on the witness. -/
theorem G4_wsum_eq_kruskal :
    ∃ K : Finset (Fin 3), IsMSF G4 K ∧
      wsum G4 (answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
        (univ_hPE G4) univ_hP (fun u _ w _ => ActivationBdDemo.G4_conn_root u
          (Finset.mem_univ u) w (Finset.mem_univ w))) = wsum G4 K := by
  obtain ⟨l, hl, hK⟩ := kruskal_exists (G := G4)
  exact ⟨_, hK, answerMST_wsum_eq hK _⟩

end Theorem11Demo

end DLMST