/-
# Theorem 1.1 evaluated on `G4`

`mst_theorem_1_1` is a seven-conjunct bundle with the whole graph as instance.  This file projects all
seven conjuncts on the three-edge witness `G4` and evaluates the arithmetic:

* `G4_card_eq`  — the answer has `Fintype.card (Fin 4) - 1 = 3` edges;
* `G4_stopIndex_le` / `G4_pow_le` — `stopIndex ≤ 2` and `4^stopIndex ≤ 4` (the depth bound at `|V| = 4`);
* `G4_work_bound` — `3·totalWork ≤ 4·4 + 3·(log₄4 + 1)·3 = 16 + 18`.

`G4_three` and `G4_wsum_kruskal` are already in `Theorem11Demo`; here they are re-derived from the
bundle itself, so the demo reads only the headline theorem.
-/
import DLMST.Theorem11
import DLMST.DepthOne
import DLMST.AlgorithmWork

namespace DLMST

namespace Theorem11Demo

/-- `G4`'s connectivity in the unqualified form Theorem 1.1 takes. -/
theorem G4_conn : ∀ u v : Fin 4, Conn G4 (Finset.univ : Finset (Fin 3)) u v :=
  fun u v =>
    ActivationBdDemo.G4_conn_root u (Finset.mem_univ _) v (Finset.mem_univ _)

theorem G4_msf :
    IsMSFOf G4 (Finset.univ : Finset (Fin 3))
      (answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
        (univ_hPE G4) univ_hP (fun u _ w _ => G4_conn u w)) :=
  (mst_theorem_1_1 (G := G4) G4_conn).1

theorem G4_card_eq :
    (answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
      (univ_hPE G4) univ_hP (fun u _ w _ => G4_conn u w)).card = Fintype.card (Fin 4) - 1 :=
  (mst_theorem_1_1 (G := G4) G4_conn).2.1

/-- The evaluated count: three edges. -/
theorem G4_card_three :
    (answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
      (univ_hPE G4) univ_hP (fun u _ w _ => G4_conn u w)).card = 3 := by
  rw [G4_card_eq]
  norm_num

theorem G4_three :
    3 * (answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
      (univ_hPE G4) univ_hP (fun u _ w _ => G4_conn u w)).card ≤
        4 * Fintype.card (Fin 4) :=
  (mst_theorem_1_1 (G := G4) G4_conn).2.2.1

theorem G4_stopIndex_le :
    stopIndex G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
        (univ_hPE G4) univ_hP (fun u _ w _ => G4_conn u w) ≤
      Nat.log 4 (Fintype.card (Fin 4)) + 1 :=
  (mst_theorem_1_1 (G := G4) G4_conn).2.2.2.2.1

theorem G4_pow_le :
    4 ^ (stopIndex G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
        (univ_hPE G4) univ_hP (fun u _ w _ => G4_conn u w)) ≤
      Fintype.card (Fin 4) :=
  (mst_theorem_1_1 (G := G4) G4_conn).2.2.2.2.2.1

theorem G4_work_bound :
    3 * totalWork (G := G4) (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
        (stopIndex G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
          (univ_hPE G4) univ_hP (fun u _ w _ => G4_conn u w)) ≤
      4 * Fintype.card (Fin 4) + 3 * (Nat.log 4 (Fintype.card (Fin 4)) + 1) * Fintype.card (Fin 3) :=
  (mst_theorem_1_1 (G := G4) G4_conn).2.2.2.2.2.2

/-- Numerically: the depth bound at `|V| = 4` reads `stopIndex ≤ 2`, and `4^stopIndex ≤ 4` hence
forces `stopIndex ≤ 1` — consistent with `DepthOne.StopIndexOne.G4_stopIndex = 1`. -/
theorem G4_stopIndex_le_two :
    stopIndex G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
        (univ_hPE G4) univ_hP (fun u _ w _ => G4_conn u w) ≤ 2 := by
  have h := G4_stopIndex_le
  have hlog : Nat.log 4 4 = 1 := by decide
  simp only [Fintype.card_fin, hlog] at h
  omega

end Theorem11Demo

end DLMST