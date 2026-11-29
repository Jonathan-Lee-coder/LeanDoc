/-
# Minimum spanning forests all have the same weight

`IsMSF`/`IsMSFOf` were defined by minimality alone; the classical fact that *every* minimum spanning
forest of a fixed instance has the same total weight was not recorded.  It is two comparisons:

* `IsMSF.wsum_eq` / `IsMSFOf.wsum_eq` — any two MSFs (of the same instance) have equal weight;
* `IsMSFOf.wsum_eq_msf` — the relative and absolute forms agree: an `IsMSFOf G univ` and an `IsMSF`
  of the whole graph weigh the same;
* `msf_wsum_unique` — the weight is a function of the graph, so "the MST weight" is well defined.

This is the "minimum" half of Theorem 1.1 made literal: `answerMST`'s weight (`answerMST_wsum_eq`) is
*the* number, independent of which MSF one compares against.  All of §2, no new premises.
-/
import DLMST.Theorem11G4

namespace DLMST

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **Any two MSFs of a graph weigh the same** — `le_antisymm` of the two minimality clauses. -/
theorem IsMSF.wsum_eq {F F' : Finset E} (h : IsMSF G F) (h' : IsMSF G F') :
    wsum G F = wsum G F' :=
  le_antisymm (h.2 F' h'.1) (h'.2 F h.1)

/-- **Any two MSFs of the same instance weigh the same.** -/
theorem IsMSFOf.wsum_eq {S F F' : Finset E} (h : IsMSFOf G S F) (h' : IsMSFOf G S F') :
    wsum G F = wsum G F' :=
  le_antisymm (h.2 F' h'.1) (h'.2 F h.1)

/-- **The relative and absolute minima agree** on the whole graph. -/
theorem IsMSFOf.wsum_eq_msf {F K : Finset E} (h : IsMSFOf G (Finset.univ : Finset E) F)
    (hK : IsMSF G K) : wsum G F = wsum G K :=
  IsMSFOf.wsum_eq h hK.msfof_univ

/-- **The minimum spanning weight is well defined**: it does not depend on the chosen forest. -/
theorem msf_wsum_unique {K K' : Finset E} (hK : IsMSF G K) (hK' : IsMSF G K') :
    wsum G K = wsum G K' :=
  hK.wsum_eq hK'

/-- **Every MSF attains the minimum**: for any spanning forest `F'` and any MSF `F`, `wsum F ≤ wsum F'`
— stated with the inequality reversed so it reads as "minimum", not just "minimal". -/
theorem IsMSF.le_wsum {F F' : Finset E} (h : IsMSF G F) (h' : IsSpanningForest G F') :
    wsum G F ≤ wsum G F' :=
  h.2 F' h'

/-! ## The demo: `answerMST`'s weight is `G4`'s MST weight -/

namespace MsfUniqueDemo

open Theorem11Demo

/-- The §4 answer and Kruskal's forest, two arbitrary MSFs it agrees with, and all of them coincide in
weight on `G4`. -/
theorem G4_two_msfs_eq {K K' : Finset (Fin 3)} (hK : IsMSF G4 K) (hK' : IsMSF G4 K') :
    wsum G4 K = wsum G4 K' :=
  msf_wsum_unique hK hK'

theorem G4_answer_wsum_unique {K K' : Finset (Fin 3)} (hK : IsMSF G4 K) (hK' : IsMSF G4 K') :
    wsum G4 (answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
        (univ_hPE G4) univ_hP (fun u _ w _ => G4_conn u w)) =
      wsum G4 K ∧
    wsum G4 (answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
        (univ_hPE G4) univ_hP (fun u _ w _ => G4_conn u w)) =
      wsum G4 K' :=
  ⟨answerMST_wsum_eq (G := G4) hK (fun u _ w _ => G4_conn u w),
    answerMST_wsum_eq (G := G4) hK' (fun u _ w _ => G4_conn u w)⟩

end MsfUniqueDemo

end DLMST