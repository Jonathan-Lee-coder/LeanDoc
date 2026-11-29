/-
# `G4`'s stopping depth is exactly `1`

`Algorithm.lean` defines `stopIndex` as the first spanning level and proves it exists, but says
nothing about its value.  This file pins the witness: on `G4` the first phase leaves the two pairs
`{0,1}` and `{2,3}` (`MinDepthDemo.G4_hnext`), so level `0` does **not** span
(`spans_iff_compCountOn_eq_one` turns the two-component count into the negation), while level `1` is
a single contracted vertex and spans (`PhaseOneDemo.G4_hspan_one`).  `Nat.find_eq_iff` then gives

  `stopIndex G4 = 1`.

So the tower on this witness really runs one contraction before stopping — the recursion is not
degenerate at depth zero.  Two corollaries record what the level-1 instance looks like: it has exactly
one vertex (`stop_hstop` plus `lvlVerts_pos`), and the answer at the stop is the whole edge set
(`AlgorithmDemo.G4_answer_card` plus `Finset.eq_of_subset_of_card_le`), i.e. the merged answer
reproduces all three edges from the contracted child.

This is a statement about the *witness*, not a general lower bound: `stopIndex` can be `0` on graphs
whose first phase already spans.  What is machine-checked is that the general definitions and the
counting lemmas of §4 are exercised at a level where the contracted instance is strictly smaller.
-/
import DLMST.Algorithm
import DLMST.PhaseOneMsf
import DLMST.MinDepth

open Classical

namespace DLMST

set_option linter.unusedSectionVars false

namespace StopIndexOne

/-- **Level `0` of `G4` does not span**: the first phase has two components, and a spanning set would
have one. -/
theorem G4_not_span_zero :
    ¬ ∀ u ∈ lvlVerts G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 0,
        ∀ w ∈ lvlVerts G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 0,
          Conn (lvlGraph G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 0)
            (phaseChain (lvlGraph G4 (Finset.univ : Finset (Fin 4))
              (Finset.univ : Finset (Fin 3)) 0)
              (lvlE G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 0) 1)
            u w := by
  intro hsp
  have hne : (lvlVerts G4 (Finset.univ : Finset (Fin 4))
      (Finset.univ : Finset (Fin 3)) 0).Nonempty :=
    Finset.card_pos.mp
      (lvlVerts_pos (G := G4) (P := Finset.univ) (E₀ := Finset.univ) stop_hP 0)
  have hc := (spans_iff_compCountOn_eq_one hne).mp hsp
  have h2 := MinDepthDemo.G4_hnext 0 (by omega)
  omega

/-- **The stopping depth on `G4` is exactly `1`.** -/
theorem G4_stopIndex :
    stopIndex G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
      stop_hPE stop_hP ActivationBdDemo.G4_conn_root = 1 := by
  rw [stopIndex_eq_iff]
  refine ⟨⟨?_, PhaseOneDemo.G4_hspan_one⟩, ?_⟩
  · have hsd : stopDepth (Finset.univ : Finset (Fin 4)) = 2 := by decide
    omega
  · intro m hm h
    have hm0 : m = 0 := by omega
    subst hm0
    exact G4_not_span_zero h.2

/-- The recursion is not degenerate: at least one contraction happens. -/
theorem G4_stopIndex_ne_zero :
    stopIndex G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
      stop_hPE stop_hP ActivationBdDemo.G4_conn_root ≠ 0 := by
  rw [G4_stopIndex]
  norm_num

/-- The contracted instance at the stop has exactly one vertex: `4` collapses to `1` in one level. -/
theorem G4_lvlVerts_one_card :
    (lvlVerts G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1).card = 1 := by
  have hpos := lvlVerts_pos (G := G4) (P := Finset.univ) (E₀ := Finset.univ) stop_hP 1
  have hle : (lvlVerts G4 (Finset.univ : Finset (Fin 4))
      (Finset.univ : Finset (Fin 3)) 1).card ≤ 1 := stop_hstop
  omega

/-- **The answer at the stop is the whole edge set**: the level-1 merge reproduces all three edges. -/
theorem G4_answer_univ :
    answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
      stop_hPE stop_hP ActivationBdDemo.G4_conn_root = Finset.univ := by
  refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
  have hcard := AlgorithmDemo.G4_answer_card
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

/-- The recursion's shape on `G4`: the answer *is* the level-`1` tower with the level-`1` phase chain
as bottom — the three edges are rebuilt by the merge, not returned at depth `0`. -/
theorem G4_answer_at_one :
    answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
        stop_hPE stop_hP ActivationBdDemo.G4_conn_root =
      answer G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1
        (phaseChain (lvlGraph G4 (Finset.univ : Finset (Fin 4))
          (Finset.univ : Finset (Fin 3)) 1)
          (lvlE G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1) 1) := by
  rw [answerMST, G4_stopIndex]

end StopIndexOne

end DLMST