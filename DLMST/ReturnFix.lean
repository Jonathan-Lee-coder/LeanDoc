/-
# The return datum is exactly what the counterexample lacks (batch 131)

`NoReturn.callNoRet_unsupported_not_bad` shows that a consistent history with `hproj` can leave an
unsupported edge non-bad: the staged-Kruskal forests never absorb the child's return, so a projected
edge stays `project` forever.  This file performs the minimal repair on the same instance: keep the
spokes, keep every forest, and merely *insert the child's returned connection* (edge `0`, weight `0`)
into the forest of the round after `e`'s own round.  Then the same unsupported edge `1` becomes
`badFor (1,0)`: its own round is still `project`, and the return flips the next round to `find`.

So the pair (`NoReturn.callNoRet_unsupported_not_bad`, `aug_badFor`) is the machine-checked form of
"the process side needs the child's return, and that return suffices to produce the bad round".
-/
import DLMST.NoReturn

namespace DLMST
open Classical
open DriverWitness
set_option linter.unusedSectionVars false

namespace ReturnFix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : WGraph V E} [LinearOrder E]

/-- **A connection at `p(e)` already forces `find`**, whatever the first three disjuncts do: the
fourth disjunct of §3.1's rule is exactly this connectivity. -/
theorem prefFind_of_conn {σ : V → E} {F : Finset E} {e : E}
    (h : Conn G (belowLe G F (pE G σ e)) (G.src e) (G.dst e)) : prefFind G σ F e :=
  Or.inr (Or.inr (Or.inr h))

/-! ## The augmented history: one forest gains the returned connection -/

/-- The forest of the augmented history: the call's own forest, except that round `(1,1)` — the
round after edge `1`'s own round `(1,0)` — also contains the child's returned connection `0`. -/
noncomputable def augForest (b i : Fin 2) : Finset (Fin 5) :=
  if (1 : Fin 2) = b ∧ (1 : Fin 2) = i then
    insert (0 : Fin 5) (NoReturn.callNoRet.history.forest b i)
  else NoReturn.callNoRet.history.forest b i

/-- The preferred action recomputed on the augmented forests. -/
noncomputable def augPref (e : Fin 5) (b i : Fin 2) : Pref :=
  actOf Gpar (NoReturn.callNoRet.history.spoke b i) (augForest b i) e

/-- The augmented history keeps the spokes and changes only the one forest. -/
noncomputable def augHistory : History (Fin 2) (Fin 5) 2 where
  spoke := NoReturn.callNoRet.history.spoke
  forest := augForest
  pref := augPref

theorem augHistory_consistent : augHistory.Consistent (G := Gpar) := fun _ _ _ => rfl

theorem augForest_one_one :
    augForest (1 : Fin 2) (1 : Fin 2) =
      insert (0 : Fin 5) (NoReturn.callNoRet.history.forest 1 1) := by
  simp [augForest]

theorem augForest_one_zero :
    augForest (1 : Fin 2) (0 : Fin 2) = NoReturn.callNoRet.history.forest 1 0 := by
  simp [augForest]

/-! ## The returned connection does the job -/

theorem weight_zero : Gpar.weight (0 : Fin 5) = 0 := by
  show (((0 : Fin 5) : ℕ) : ℝ) = 0
  norm_num

/-- Thresholding the augmented forest at `0` leaves exactly the returned edge: the call's own forest
is contained in `{4}` (weight `4`), which the threshold `0` discards. -/
theorem belowLe_aug (F : Finset (Fin 5)) (hF : F ⊆ ({4} : Finset (Fin 5))) :
    belowLe Gpar (insert (0 : Fin 5) F) 0 = {0} := by
  have hempty : F.filter (fun g => Gpar.weight g ≤ (0 : ℝ)) = ∅ := by
    simpa [belowLe] using NoReturn.belowLe_empty (θ := (0 : ℝ)) (by norm_num) hF
  show (insert (0 : Fin 5) F).filter (fun g => Gpar.weight g ≤ (0 : ℝ)) = {0}
  rw [Finset.filter_insert, weight_zero, hempty]
  simp

theorem conn_zero : Conn Gpar ({0} : Finset (Fin 5)) (0 : Fin 2) (1 : Fin 2) := by
  have h := conn_of_joins (G := Gpar) (e := (0 : Fin 5)) (F := ({0} : Finset (Fin 5)))
    (v := (0 : Fin 2)) (x := (1 : Fin 2))
    (by simp [joins, Gpar, WGraph.src, WGraph.dst]) (by simp)
  simpa [Gpar, WGraph.src, WGraph.dst] using h

theorem aug_prefFind :
    prefFind Gpar (NoReturn.callNoRet.history.spoke (1 : Fin 2) (1 : Fin 2))
      (augForest (1 : Fin 2) (1 : Fin 2)) (1 : Fin 5) := by
  apply prefFind_of_conn
  rw [augForest_one_one]
  have hpE : pE Gpar (NoReturn.callNoRet.history.spoke (1 : Fin 2) (1 : Fin 2))
      (1 : Fin 5) = 0 := by
    unfold pE pmax
    rw [NoReturn.callNoRet_spoke, NoReturn.callNoRet_spoke, weight_zero]
    exact max_self 0
  rw [hpE]
  rw [belowLe_aug _ (NoReturn.callNoRet_forest_sub 1 1)]
  exact conn_zero

theorem aug_act_find : augPref (1 : Fin 5) (1 : Fin 2) (1 : Fin 2) = Pref.find :=
  actOf_find aug_prefFind

theorem aug_act_project : augPref (1 : Fin 5) (1 : Fin 2) (0 : Fin 2) = Pref.project := by
  unfold augPref
  rw [augForest_one_zero]
  have hp : actOf Gpar (NoReturn.callNoRet.history.spoke 1 0)
      (NoReturn.callNoRet.history.forest 1 0) (1 : Fin 5) = Pref.project := by
    rw [← NoReturn.callNoRet.history_consistent (1 : Fin 5) (1 : Fin 2) (0 : Fin 2)]
    exact NoReturn.callNoRet_pref_project 1 0
  have hnf : ¬ prefFind Gpar (NoReturn.callNoRet.history.spoke 1 0)
      (NoReturn.callNoRet.history.forest 1 0) (1 : Fin 5) := by
    intro hf
    rw [actOf_find hf] at hp
    exact Pref.noConfusion hp
  exact actOf_project hnf

/-- **Edge `1` is now bad at its own round**: `(1,0)` is `project` (unchanged), and the only later
round `(1,1)` is `find` because the returned connection joins the ends at `pE = 0`. -/
theorem aug_badFor :
    augHistory.badFor (1 : Fin 5) ((1 : Fin 2), (0 : Fin 2)) := by
  refine Or.inl ⟨aug_act_project, ?_⟩
  intro j hj
  have hj1 : j = (1 : Fin 2) := by
    apply Fin.ext
    have h1 := j.isLt
    have h0 : (0 : ℕ) < j.val := hj
    omega
  subst hj1
  exact aug_act_find

/-- **The repair, and only the repair**: same instance, same unsupported edge; inserting the child's
return into the next round's forest turns it into a bad round, whereas without the return it is not
(`NoReturn.callNoRet_unsupported_not_bad`). -/
theorem aug_verdict :
    ¬ supported Gpar NoReturn.callNoRet.roundData.F (1 : Fin 5) ∧
      augHistory.badFor (1 : Fin 5) ((1 : Fin 2), (0 : Fin 2)) :=
  ⟨NoReturn.callNoRet_not_supported, aug_badFor⟩

end ReturnFix
end DLMST