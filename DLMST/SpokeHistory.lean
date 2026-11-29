import DLMST.DriverLite
import DLMST.SpokeMono
import DLMST.ForestMono

/-!
# §3.4 inside a driver call: round-start spokes vs the model's spoke table

`DriverLite.history` records the spoke vector `(σ_i)_{i ∈ [t²]}` as `spokeTable` against the call's
**final** kept forest `roundData.F` (`historyOfTable`).  The paper's round-`i` scan, however, reads
spokes against the forest as it is **at the start of the round**, `forestUpTo D (b, i)`.  The two
agree only up to §3.4's update rule, and this file pins the relation with the new monotonicity
machinery of `SpokeMono`:

* `history_spoke_eq_table` — the history's spoke *is* the table entry, by definition.
* `spokeAtStart` — the paper's round-start spoke (lightest representative against `forestUpTo`).
* `spokeAtStart_weight_le_table` — since `forestUpTo ⊆ F`, the round-start spoke is at most the
  table's entry: the model's spoke is the *heavier-of-the-two* side of the modelling gap.
* `spokeAtStart_eq_table_of_notMem` — if the round-start spoke is not inserted during the call
  (it avoids `F`), the two are the *same edge*: §3.4's "keep unless inserted" rule holds across the
  model's final-`F` recomputation.
* `spokeAtStart_weight_le_of_batch_eq` / `spokeAtStart_eq_of_batch_eq` — within one block with
  frozen batches (`B b i = B b j`, provided by `DriverTiming.withBatches`), the round-start spokes
  are monotone in the round index, with the same "keep unless inserted" form.

So the modelling gap is explicit and bounded: the table is what the model uses, the round-start
spoke is the paper's object, and they coincide exactly when nothing relevant was inserted.  The
data-structure cost account and the choice of schedule remain open (B2 / §3.6).
-/

open Classical

namespace DLMST

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **The history's spoke is the table entry** — reading `history = historyOfTable …`. -/
theorem history_spoke_eq_table (R : DriverLite G P E₀ t) (b i : Fin t) (v : V) :
    R.history.spoke b i v =
      spokeTable (G := G) R.B (fun e => e ∉ R.roundData.F) R.quota b i v := rfl

/-- **The paper's round-start spoke**: the lightest representative of the round's batch seen from
`v`, against the forest as it is at the start of round `(b, i)`. -/
noncomputable def spokeAtStart (R : DriverLite G P E₀ t) (b i : Fin t) (v : V) : E :=
  spokeOf (G := G) (R.B b i) (fun e => e ∉ forestUpTo R.roundData (b, i)) R.quota v

/-- **The model's table spoke is at least as heavy as the paper's round-start spoke**: the table is
computed against the final forest `F ⊇ forestUpTo`, so its admissible set is smaller. -/
theorem spokeAtStart_weight_le_table (R : DriverLite G P E₀ t) (b i : Fin t) {v : V}
    (hw : OrderedByWeight G) (hq : 1 ≤ R.quota)
    (hne : (repsAt G (R.B b i) (fun e => e ∉ R.roundData.F) v).Nonempty) :
    G.weight (spokeAtStart R b i v) ≤ G.weight (R.history.spoke b i v) := by
  rw [history_spoke_eq_table]
  show G.weight (spokeAtStart R b i v) ≤
    G.weight (spokeOf (G := G) (R.B b i) (fun e => e ∉ R.roundData.F) R.quota v)
  exact spokeOf_weight_le_of_subset (B := R.B b i)
    (F := forestUpTo R.roundData (b, i)) (F' := R.roundData.F)
    (forestUpTo_sub R.roundData (b, i)) hw hq hne

/-- **§3.4's update rule across the model's recomputation**: if the round-start spoke avoids the
final forest, the table's entry is that very edge. -/
theorem spokeAtStart_eq_table_of_notMem (R : DriverLite G P E₀ t) (b i : Fin t) {v : V}
    (hstay : spokeAtStart R b i v ∉ R.roundData.F) (hq : 1 ≤ R.quota)
    (hne : (repsAt G (R.B b i) (fun e => e ∉ R.roundData.F) v).Nonempty) :
    R.history.spoke b i v = spokeAtStart R b i v := by
  rw [history_spoke_eq_table]
  show spokeOf (G := G) (R.B b i) (fun e => e ∉ R.roundData.F) R.quota v =
    spokeAtStart R b i v
  have hneF := hne
  obtain ⟨e0, he0⟩ := hneF
  obtain ⟨he0B, he0r⟩ := mem_repsAt.mp he0
  have hne_start : (repsAt G (R.B b i) (fun e => e ∉ forestUpTo R.roundData (b, i)) v).Nonempty :=
    repsAt_nonempty_of_adm he0B
      (fun hmem => he0r.2.1 (forestUpTo_sub R.roundData (b, i) hmem))
  have hrepStart : IsRep (other G v)
      (fun e => e ∉ forestUpTo R.roundData (b, i)) (Bv G v (R.B b i))
      (spokeAtStart R b i v) :=
    spokeOf_rep hq hne_start
  have hrepTable : IsRep (other G v) (fun e => e ∉ R.roundData.F) (Bv G v (R.B b i))
      (spokeOf (G := G) (R.B b i) (fun e => e ∉ R.roundData.F) R.quota v) :=
    spokeOf_rep hq hne
  refine le_antisymm ?_ ?_
  · exact spokeOf_le_of_adm_edge (adm := fun e => e ∉ R.roundData.F) hq hne
      hrepStart.1 hstay
  · exact spokeOf_le_of_adm_edge (adm := fun e => e ∉ forestUpTo R.roundData (b, i)) hq
      hne_start hrepTable.1
      (fun hmem => hrepTable.2.1 (forestUpTo_sub R.roundData (b, i) hmem))

/-- **Within a block of frozen batches**, the round-start spokes only get heavier as the round index
grows. -/
theorem spokeAtStart_weight_le_of_batch_eq (R : DriverLite G P E₀ t) {b : Fin t} {i j : Fin t}
    (hij : i ≤ j) (hB : R.B b i = R.B b j) {v : V}
    (hw : OrderedByWeight G) (hq : 1 ≤ R.quota)
    (hne : (repsAt G (R.B b i) (fun e => e ∉ forestUpTo R.roundData (b, j)) v).Nonempty) :
    G.weight (spokeAtStart R b i v) ≤
      G.weight (spokeOf (G := G) (R.B b j)
        (fun e => e ∉ forestUpTo R.roundData (b, j)) R.quota v) := by
  rw [← hB]
  exact spokeOf_weight_le_of_subset (B := R.B b i)
    (F := forestUpTo R.roundData (b, i)) (F' := forestUpTo R.roundData (b, j))
    (CallOut.forestUpTo_mono R.roundData (roundIdx_le_of_le hij)) hw hq hne

/-- **Within a block of frozen batches**, a round-start spoke that was not inserted by the end of
round `j` is unchanged. -/
theorem spokeAtStart_eq_of_batch_eq (R : DriverLite G P E₀ t) {b : Fin t} {i j : Fin t}
    (hij : i ≤ j) (hB : R.B b i = R.B b j) {v : V}
    (hstay : spokeAtStart R b i v ∉ forestUpTo R.roundData (b, j)) (hq : 1 ≤ R.quota)
    (hne : (repsAt G (R.B b i) (fun e => e ∉ forestUpTo R.roundData (b, i)) v).Nonempty) :
    spokeOf (G := G) (R.B b j) (fun e => e ∉ forestUpTo R.roundData (b, j)) R.quota v =
      spokeAtStart R b i v := by
  rw [← hB]
  exact spokeOf_eq_of_adm_mem (B := R.B b i)
    (adm := fun e => e ∉ forestUpTo R.roundData (b, i))
    (adm' := fun e => e ∉ forestUpTo R.roundData (b, j))
    (fun _e he hj => he (CallOut.forestUpTo_mono R.roundData (roundIdx_le_of_le hij) hj))
    hstay hq hne

end DriverLite

end DLMST