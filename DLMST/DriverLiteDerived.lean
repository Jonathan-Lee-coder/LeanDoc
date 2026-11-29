import DLMST.DriverLite
import DLMST.DriverTiming
import DLMST.PerCallCount

/-!
# The lite driver's §3.5/§3.6 numbers, produced from its own data

`PerCallCount` derives §3.6's display and linear work for the *full* driver `DriverCall`, whose
`hsupply` field was machine-refuted (batch 343).  This file repeats the derivation for the lite
driver `DriverLite` (batch 345): the only place supply was used is §3.5's admissibility `hadm`, and
there it is replaced by the honest hypothesis — per-vertex selection nonemptiness
(`hadm_of_selNonempty`), exactly the lite world's real input.

Attribution caveat: the paper does *not* assume this.  It lets a vertex have no admissible incoming
batch edge (spoke `σ = ⊥`) and proves the §3.5 estimates stay correct in that case; `hne` excludes
the `⊥` case, so it is **stronger than the paper**.  The `⊥` branch is encoded (batches 346
`SpokeOpt` / 352 `HistoryOpt`), but the mainline `§3.6` derivation here still consumes `hne` —
moving the mainline onto the `⊥` encoding is not yet written.

Contents, mirroring `PerCallCount` section by section:

* `EvidenceOn` — the instance-local sampling evidence of a lite call (`m := |E₀|`), and
  `EvidenceOn.card_U_le_number_bound[_of_selNonempty]` — §3.5's estimate at the call's own `m`.
* `KidBound` — the p. 24 input data (`hsub`/`hround`/`hblk`), with `hrnd`, `hrnd_cast`, `hrnd_level`.
* `driverStrategyL` and its transport lemmas (`F`/`U`/`sum_kidE`), then the per-call numbers
  `hrnd_strategyL[_cast]`, `herrU_strategyL`, the chain forms, and the capstones
  `display_of_driver_lite`, `work_linear_of_driver_lite`, `driver_display_and_work_lite`.

Nothing here produces geometry (`hconn`/`hlift`/`hspokeW`), `hproj`'s general branch, or the sorting
cost accounting; those remain open.  The constants are still the paper's.
-/

open Classical

namespace DLMST

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 1. The instance-local §3.5 evidence of a lite call -/

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **The sampling evidence of one lite call, local in the instance.**  Same fields as
`DriverLite.Evidence`, but the candidate family, the estimate and Lemma 3.11's count are all on
`E₀`'s edges of each round, so the budget `hlost` is stated with `|E₀|`. -/
structure EvidenceOn (R : DriverLite G P E₀ t) where
  c : (r : Fin t × Fin t) → {e : E // e ∈ E₀ ∧ R.sched e = r} → Pref
  hc : ∀ r, c r ∈ geomFamilyOn (G := G) R.history R.sched E₀ R.eN r
  edge_ok : ∀ e ∈ E₀, ¬ supported G R.roundData.F e →
    R.history.errOf (estOfOn E₀ R.sched c) e (R.sched e)
  hlost : (R.history.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
    (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
      2 * (E₀.card : ℝ) / (t : ℝ)

/-- **§3.5's per-call count with `m := |E₀|` and explicit admissibility.**  `hadm` is what supply
used to provide; the rest is the table history's instance-local estimate. -/
theorem EvidenceOn.card_U_le_number_bound {R : DriverLite G P E₀ t} (Ev : EvidenceOn R)
    (hadm : ∀ (i j : Fin t) (v : V), ∃ e ∈ Bv G v (R.B i j), e ∉ R.roundData.F)
    (ht : 2 ≤ t)
    (agree : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ R.sched e = r}),
      x ∈ sampleSetsOn E₀ ht R.sched (geomFamilyOn (G := G) R.history R.sched E₀ R.eN) r →
      Ev.c (R.sched x.1) ⟨x.1, x.2.1, rfl⟩ = R.history.pref x.1 r.1 r.2) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_tableOn (D := R.roundData) (B := R.B) (k := R.quota) R.hquota hadm
    R.sched R.eN Ev.c Ev.hc ht Ev.edge_ok Ev.hlost agree

/-- **§3.5's per-call count from selection nonemptiness** — the lite world's honest premise. -/
theorem EvidenceOn.card_U_le_number_bound_of_selNonempty {R : DriverLite G P E₀ t}
    (Ev : EvidenceOn R)
    (hne : ∀ (i j : Fin t) (v : V),
      (selAt G (R.B i j) (fun x => x ∉ R.roundData.F) R.quota v).Nonempty)
    (ht : 2 ≤ t)
    (agree : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ R.sched e = r}),
      x ∈ sampleSetsOn E₀ ht R.sched (geomFamilyOn (G := G) R.history R.sched E₀ R.eN) r →
      Ev.c (R.sched x.1) ⟨x.1, x.2.1, rfl⟩ = R.history.pref x.1 r.1 r.2) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  Ev.card_U_le_number_bound (hadm_of_selNonempty R hne) ht agree

end DriverLite

/-! ## 2. The p. 24 input data of one lite call -/

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **The input data of one lite call**: every dispatched edge is retained or lies in a round input /
block input, with the paper's sizes. -/
structure KidBound (R : DriverLite G P E₀ t) where
  roundIn : Fin (t ^ 2) → Finset E
  blkIn : Fin t → Finset E
  hsub : ∀ p : Fin (t ^ 2) × Fin 1,
    R.roundData.inp' p ⊆
      R.roundData.toCall.U ∪ (Finset.univ.biUnion roundIn ∪ Finset.univ.biUnion blkIn)
  hround : ∀ i, (roundIn i).card ≤ 2 * (P.card - 1)
  hblk : ∀ b, (blkIn b).card ≤ (P.card - 1) + (8 * t ^ 3) ^ 2 * P.card

/-- **§3.6's input count for one lite call, at `m = |E₀|` and `n = |P|`.** -/
theorem KidBound.hrnd (R : DriverLite G P E₀ t) (KB : KidBound R) :
    (∑ i, (R.roundData.toCall.kidE i).card) ≤
      (R.roundData.toCall.U).card + 2 * t ^ 2 * (P.card - 1) +
        t * ((P.card - 1) + (8 * t ^ 3) ^ 2 * P.card) :=
  CallOut.RoundData.sum_kidE_le_display_form (D := R.roundData)
    (roundIn := KB.roundIn) (blkIn := KB.blkIn) (r := 8 * t ^ 3) (n := P.card)
    KB.hsub KB.hround KB.hblk

/-- The same count over the reals. -/
theorem KidBound.hrnd_cast (R : DriverLite G P E₀ t) (KB : KidBound R) :
    (((∑ i, (R.roundData.toCall.kidE i).card) : ℕ) : ℝ) ≤
      ((R.roundData.toCall.U).card : ℝ) +
        2 * (t : ℝ) ^ 2 * ((P.card - 1 : ℕ) : ℝ) +
          (t : ℝ) * (((P.card - 1 : ℕ) : ℝ) +
            (8 * (t : ℝ) ^ 3) ^ 2 * (P.card : ℝ)) := by
  exact_mod_cast KB.hrnd R

/-- The level-stamped form: the call's `t` is the level's `t_d = γ(d+1)³`. -/
theorem KidBound.hrnd_level (R : DriverLite G P E₀ t) (KB : KidBound R)
    {γ : ℝ} {d : ℕ} (ht : (t : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    (((∑ i, (R.roundData.toCall.kidE i).card) : ℕ) : ℝ) ≤
      ((R.roundData.toCall.U).card : ℝ) +
        2 * (γ * ((d : ℝ) + 1) ^ 3) ^ 2 * (((P.card - 1 : ℕ) : ℝ)) +
          (γ * ((d : ℝ) + 1) ^ 3) *
            ((((P.card - 1 : ℕ) : ℝ)) +
              (8 * (γ * ((d : ℝ) + 1) ^ 3) ^ 3) ^ 2 * (P.card : ℝ)) := by
  have h := KB.hrnd_cast R
  simpa only [ht] using h

end DriverLite

/-! ## 3. The synthesized lite strategy and its transports -/

namespace DriverLite

section Scheme

variable [Nonempty E] {tOf : Finset V → Finset E → ℕ}

/-- The instance-wise round data of the lite recursion. -/
noncomputable def driverRoundDataL
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) :
    ∀ (P : Finset V) (E₀ : Finset E), CallOut.RoundData G P E₀ (Fin 1) (tOf P E₀) :=
  fun P E₀ => (DL P E₀).roundData

/-- **The synthesized lite strategy**: each instance is answered by its own lite call's round data. -/
noncomputable def driverStrategyL
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) : Strategy G :=
  Strategy.ofRoundDataT tOf (driverRoundDataL DL)

theorem driverStrategyL_wf
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) :
    Strategy.Wf (driverStrategyL DL) :=
  Strategy.ofRoundDataT_wf tOf (driverRoundDataL DL)

theorem driverStrategyL_call
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (P : Finset V) (E₀ : Finset E) :
    (driverStrategyL DL P E₀).2 =
      ((driverRoundDataL DL P E₀).toCall).reindex finProdFinEquiv := rfl

theorem driverStrategyL_F
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (P : Finset V) (E₀ : Finset E) :
    ((driverStrategyL DL P E₀).2).F = ((driverRoundDataL DL P E₀).toCall).F := by
  rw [driverStrategyL_call]
  exact CallOut.reindex_F finProdFinEquiv _

theorem driverStrategyL_U
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (P : Finset V) (E₀ : Finset E) :
    ((driverStrategyL DL P E₀).2).U = ((driverRoundDataL DL P E₀).toCall).U := by
  rw [driverStrategyL_call]
  exact CallOut.reindex_U finProdFinEquiv _

/-- The children's sum of the lite strategy, transported across the `Fin (t²)` reindexing. -/
theorem sum_kidE_driverStrategyL
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (P : Finset V) (E₀ : Finset E) :
    (∑ i, ((driverStrategyL DL P E₀).2.kidE i).card) =
      ∑ i : Fin (tOf P E₀ ^ 2) × Fin 1,
        ((driverRoundDataL DL P E₀).toCall.kidE i).card := by
  show (∑ i : Fin (tOf P E₀ ^ 2 * 1),
      ((CallOut.reindex finProdFinEquiv (driverRoundDataL DL P E₀).toCall).kidE i).card) = _
  exact CallOut.sum_kidE_reindex finProdFinEquiv _

/-- **`hrnd` for the lite strategy**, at the instance's own `t`. -/
theorem hrnd_strategyL
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    (P : Finset V) (E₀ : Finset E) :
    (∑ i, ((driverStrategyL DL P E₀).2.kidE i).card) ≤
      ((driverStrategyL DL P E₀).2.U).card +
        2 * (tOf P E₀) ^ 2 * (P.card - 1) +
          (tOf P E₀) * ((P.card - 1) + (8 * tOf P E₀ ^ 3) ^ 2 * P.card) := by
  have h := (KB P E₀).hrnd (DL P E₀)
  rw [sum_kidE_driverStrategyL DL P E₀, driverStrategyL_U DL P E₀]
  exact h

/-- The same over the reals. -/
theorem hrnd_strategyL_cast
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    (P : Finset V) (E₀ : Finset E) :
    (((∑ i, ((driverStrategyL DL P E₀).2.kidE i).card) : ℕ) : ℝ) ≤
      (((driverStrategyL DL P E₀).2.U).card : ℝ) +
        2 * (tOf P E₀ : ℝ) ^ 2 * ((P.card - 1 : ℕ) : ℝ) +
          (tOf P E₀ : ℝ) * (((P.card - 1 : ℕ) : ℝ) +
            (8 * (tOf P E₀ : ℝ) ^ 3) ^ 2 * (P.card : ℝ)) := by
  exact_mod_cast hrnd_strategyL DL KB P E₀

/-- **`hU` for the lite strategy**, at the instance's own `m = |E₀|` — §3.5's estimate from
selection nonemptiness and query agreement. -/
theorem herrU_strategyL
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), EvidenceOn (DL P E₀))
    (hne : ∀ (P : Finset V) (E₀ : Finset E) (i j : Fin (tOf P E₀)) (v : V),
      (selAt G ((DL P E₀).B i j) (fun x => x ∉ (DL P E₀).roundData.F)
        (DL P E₀).quota v).Nonempty)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).sched e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).sched
        (geomFamilyOn (G := G) (DL P E₀).history (DL P E₀).sched E₀ (DL P E₀).eN) r →
      (EvOn P E₀).c ((DL P E₀).sched x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).history.pref x.1 r.1 r.2)
    (P : Finset V) (E₀ : Finset E) :
    (((driverStrategyL DL P E₀).2.U).card : ℝ) ≤
      10 * ((tOf P E₀ : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) +
        4 * (E₀.card : ℝ) / (tOf P E₀ : ℝ) := by
  have h := (EvOn P E₀).card_U_le_number_bound_of_selNonempty (hne P E₀) (htOf P E₀) (agree P E₀)
  rw [driverStrategyL_U]
  simpa only [mul_assoc, driverRoundDataL] using h

/-! ## 4. Along a root's level chain -/

/-- **`hU` along the chain**, with the level's `t_d = γ(d+1)³`. -/
theorem herrU_chainL
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), EvidenceOn (DL P E₀))
    (hne : ∀ (P : Finset V) (E₀ : Finset E) (i j : Fin (tOf P E₀)) (v : V),
      (selAt G ((DL P E₀).B i j) (fun x => x ∉ (DL P E₀).roundData.F)
        (DL P E₀).quota v).Nonempty)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).sched e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).sched
        (geomFamilyOn (G := G) (DL P E₀).history (DL P E₀).sched E₀ (DL P E₀).eN) r →
      (EvOn P E₀).c ((DL P E₀).sched x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).history.pref x.1 r.1 r.2)
    (P : Finset V) (E₀ : Finset E) {γ : ℝ}
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf DL) d).insts,
      (((driverStrategyL DL a.1 a.2).2.U).card : ℝ) ≤
        10 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 *
            Real.sqrt ((a.2.card : ℝ) * (a.1.card : ℝ))) +
          4 * (a.2.card : ℝ) / (γ * ((d : ℝ) + 1) ^ 3) := by
  intro d a ha
  have h := herrU_strategyL DL EvOn hne htOf agree a.1 a.2
  have htd' := htd d a ha
  simpa only [← htd'] using h

/-- **`hrnd` along the chain**, with the level's `t_d`. -/
theorem hrnd_chainL
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    (P : Finset V) (E₀ : Finset E) {γ : ℝ}
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf DL) d).insts,
      ((∑ i, ((driverStrategyL DL a.1 a.2).2.kidE i).card : ℕ) : ℝ) ≤
        (((driverStrategyL DL a.1 a.2).2.U).card : ℝ) +
          2 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 * (((a.1.card - 1 : ℕ) : ℝ))) +
            (γ * ((d : ℝ) + 1) ^ 3) *
              ((((a.1.card - 1 : ℕ) : ℝ)) +
                (8 * (γ * ((d : ℝ) + 1) ^ 3) ^ 3) ^ 2 * (a.1.card : ℝ)) := by
  intro d a ha
  have h := hrnd_strategyL_cast DL KB a.1 a.2
  have htd' := htd d a ha
  rw [htd'] at h
  simpa only [mul_assoc] using h

/-! ## 5. §3.6 with both numbers derived, for the lite driver -/

/-- **§3.6's display for the lite strategy.**  `herrU` comes from the instance-local evidence and
selection nonemptiness, `hrnd` from the p. 24 input data; only the per-call level identification
`htd` remains. -/
theorem display_of_driver_lite
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), EvidenceOn (DL P E₀))
    (hne : ∀ (P : Finset V) (E₀ : Finset E) (i j : Fin (tOf P E₀)) (v : V),
      (selAt G ((DL P E₀).B i j) (fun x => x ∉ (DL P E₀).roundData.F)
        (DL P E₀).quota v).Nonempty)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).sched e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).sched
        (geomFamilyOn (G := G) (DL P E₀).history (DL P E₀).sched E₀ (DL P E₀).eN) r →
      (EvOn P E₀).c ((DL P E₀).sched x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).history.pref x.1 r.1 r.2)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    (P : Finset V) (E₀ : Finset E) {γ ε : ℝ}
    (hγ1 : 1 ≤ γ) (hε : 0 < ε) (hγε : 16 ≤ ε * γ)
    (hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ((driverStrategyL DL P E₀).2.F.card : ℝ) +
        (((driverStrategyL DL P E₀).2.U).card : ℝ) +
        (((∑ i, ((driverStrategyL DL P E₀).2.kidE i).card) : ℕ) : ℝ) ≤
      ε * (E₀.card : ℝ) +
        (Real.sqrt 2 + γ ^ 2 * 800000 +
            Real.sqrt 2 * ((2 * γ ^ 2 + γ + 64 * γ ^ 7) * ((202 : ℝ) ^ 21 * 2))) *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
  refine display_of_strategy_of_nat_counts P E₀ (driverStrategyL DL) (driverStrategyL_wf DL)
    hγ1 hε hγε ?_ ?_ ?_
  · show (P.card : ℝ) ≤ 2 * (E₀.card : ℝ)
    exact hnm
  · exact fun d _ => herrU_chainL DL EvOn hne htOf agree P E₀ htd d
  · exact fun d _ => hrnd_chainL DL KB P E₀ htd d

/-- **§3.6's total work for the lite strategy.** -/
theorem work_linear_of_driver_lite
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), EvidenceOn (DL P E₀))
    (hne : ∀ (P : Finset V) (E₀ : Finset E) (i j : Fin (tOf P E₀)) (v : V),
      (selAt G ((DL P E₀).B i j) (fun x => x ∉ (DL P E₀).roundData.F)
        (DL P E₀).quota v).Nonempty)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).sched e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).sched
        (geomFamilyOn (G := G) (DL P E₀).history (DL P E₀).sched E₀ (DL P E₀).eN) r →
      (EvOn P E₀).c ((DL P E₀).sched x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).history.pref x.1 r.1 r.2)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    (P : Finset V) (E₀ : Finset E) {γ : ℝ} (hγ16 : 16 ≤ γ)
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ∀ D : ℕ, (∑ d ∈ Finset.range D,
        (((Level.chain P E₀ (driverStrategyL DL) (driverStrategyL_wf DL) d).verts : ℝ) +
          ((Level.chain P E₀ (driverStrategyL DL) (driverStrategyL_wf DL) d).edges : ℝ))) ≤
      4 / 3 * (P.card : ℝ) + 4 / 3 * ((E₀.card : ℝ) +
        (10 * (γ ^ 2 * 40000 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) +
          (64 * γ ^ 7 * ((202 : ℝ) ^ 21 * 2) + 2 * (40000 * γ ^ 2) + 40000 * γ) *
            (P.card : ℝ))) :=
  chain_work_linear_counts P E₀ (driverStrategyL DL) (driverStrategyL_wf DL) hγ16
    (herrU_chainL DL EvOn hne htOf agree P E₀ htd)
    (hrnd_chainL DL KB P E₀ htd)

/-- **Both §3.6 conclusions for the lite strategy**, with both per-call numbers derived from the lite
driver's own data and no supply hypothesis anywhere. -/
theorem driver_display_and_work_lite
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), EvidenceOn (DL P E₀))
    (hne : ∀ (P : Finset V) (E₀ : Finset E) (i j : Fin (tOf P E₀)) (v : V),
      (selAt G ((DL P E₀).B i j) (fun x => x ∉ (DL P E₀).roundData.F)
        (DL P E₀).quota v).Nonempty)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).sched e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).sched
        (geomFamilyOn (G := G) (DL P E₀).history (DL P E₀).sched E₀ (DL P E₀).eN) r →
      (EvOn P E₀).c ((DL P E₀).sched x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).history.pref x.1 r.1 r.2)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (DL P E₀))
    (P : Finset V) (E₀ : Finset E) {γ ε : ℝ}
    (hγ1 : 1 ≤ γ) (hγ16 : 16 ≤ γ) (hε : 0 < ε) (hγε : 16 ≤ ε * γ)
    (hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (driverStrategyL DL)
      (driverStrategyL_wf DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    (((driverStrategyL DL P E₀).2.F.card : ℝ) +
        (((driverStrategyL DL P E₀).2.U).card : ℝ) +
        (((∑ i, ((driverStrategyL DL P E₀).2.kidE i).card) : ℕ) : ℝ) ≤
      ε * (E₀.card : ℝ) +
        (Real.sqrt 2 + γ ^ 2 * 800000 +
            Real.sqrt 2 * ((2 * γ ^ 2 + γ + 64 * γ ^ 7) * ((202 : ℝ) ^ 21 * 2))) *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) ∧
      ∀ D : ℕ, (∑ d ∈ Finset.range D,
        (((Level.chain P E₀ (driverStrategyL DL) (driverStrategyL_wf DL) d).verts : ℝ) +
          ((Level.chain P E₀ (driverStrategyL DL) (driverStrategyL_wf DL) d).edges : ℝ))) ≤
        4 / 3 * (P.card : ℝ) + 4 / 3 * ((E₀.card : ℝ) +
          (10 * (γ ^ 2 * 40000 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) +
            (64 * γ ^ 7 * ((202 : ℝ) ^ 21 * 2) + 2 * (40000 * γ ^ 2) + 40000 * γ) *
              (P.card : ℝ))) :=
  ⟨display_of_driver_lite DL EvOn hne htOf agree KB P E₀ hγ1 hε hγε hnm htd,
    work_linear_of_driver_lite DL EvOn hne htOf agree KB P E₀ hγ16 htd⟩

end Scheme

end DriverLite

end DLMST