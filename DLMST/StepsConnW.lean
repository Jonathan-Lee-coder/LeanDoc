/-
# The child geometry, one threshold condition

Batch 158's `ofPortalConn` still asks, for every `f ∈ S`, that the spokes at `f`'s endpoints lie in `S`
and weigh at most `w e` — four conjuncts per edge.  Two of them are free: `hσS` already says *every*
spoke of the round is in `S`.  What is left is the threshold: every spoke of the round weighs at most
`w e`, a single condition on the vertex map (`∀ x, w (spoke x) ≤ w e`), which is exactly the child
call's filtering assumption (cf. `LiftsLe.exists_of_conn`'s `hσθ`).

* `StepData.ofPortalConnW` — `ofPortalConn` with `hσw : ∀ x, w (spoke x) ≤ w e` instead of `hsp`;
* `DriverCall.stepOfPortalConnW` — the driver-level version;
* `badFor_of_portalConnW`, `evidenceOn_of_portalConnW`,
  `card_U_le_number_bound_of_portalConnW` — the three wrappers.

Honest scope: this only reshapes the geometric premise (`4·|S|` conjuncts → one condition); the
parent-side `hmsf` and the child connectivity are unchanged, and so are B1/B2 and general Lemma 3.7.
-/
import DLMST.StepsConn

namespace DLMST

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace StepData

variable {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-- **A `StepData` from the child's connectivity, with a single spoke-threshold condition.** -/
noncomputable def ofPortalConnW
    (hcons : H.Consistent (G := G)) (hproj : H.pref e b r = Pref.project)
    (hfroz : ∀ i, H.spoke b i = H.spoke b r)
    (hret : ∀ i, ((r.val + 1 : ℕ) ≤ i.val) → F₁ ⊆ H.forest b i)
    (hsub : F₁ ⊆ F) (S : Finset E) (hmsf : IsMSFOf G S F₁)
    (hspoke : ∀ x, incident G x (H.spoke b r x))
    (hσS : ∀ x, H.spoke b r x ∈ S)
    (hσw : ∀ x, G.weight (H.spoke b r x) ≤ G.weight e)
    (hconn : Conn (portalGraph G (H.spoke b r)) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e))) :
    StepData (G := G) H e F F₁ b r :=
  ofPortalConn hcons hproj hfroz hret hsub S hmsf hspoke hσS
    (fun _ _ => ⟨hσS _, hσw _, hσS _, hσw _⟩) hconn

end StepData

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **The driver-level constructor with the single threshold condition.** -/
noncomputable def stepOfPortalConnW (R : DriverCall G P E₀ t) {e : E} {F F₁ : Finset E}
    (hBfroz : ∀ b i j, R.B b i = R.B b j)
    (hproj : R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hret : ∀ i, (((R.sched e).2).val + 1 : ℕ) ≤ i.val →
      F₁ ⊆ R.history.forest (R.sched e).1 i)
    (hsub : F₁ ⊆ F)
    (S : Finset E) (hmsf : IsMSFOf G S F₁)
    (hσS : ∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S)
    (hσw : ∀ x, G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 x) ≤ G.weight e)
    (hconn : Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))) :
    StepData (G := G) R.history e F F₁ (R.sched e).1 (R.sched e).2 :=
  StepData.ofPortalConnW (G := G) (H := R.history)
    R.history_consistent hproj
    (fun i => R.history_spoke_frozen hBfroz (R.sched e).1 i (R.sched e).2)
    hret hsub S hmsf
    (fun x => R.history_spoke_incident (R.sched e).1 (R.sched e).2 x)
    hσS hσw hconn

/-- **The per-edge sentence** — batch 158's `badFor_of_portalObligations` with the per-edge geometry
compressed to the threshold condition. -/
theorem badFor_of_portalConnW (R : DriverCall G P E₀ t)
    (hBfroz : ∀ b i j, R.B b i = R.B b j) (F₁ : E → Finset E)
    (hproj : ∀ e ∈ E₀, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hret : ∀ e ∈ E₀, ∀ i, (((R.sched e).2).val + 1 : ℕ) ≤ i.val →
      F₁ e ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e ∈ E₀, F₁ e ⊆ R.roundData.F)
    (S : E → Finset E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hσS : ∀ e ∈ E₀, ∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S e)
    (hσw : ∀ e ∈ E₀, ∀ x, G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 x) ≤ G.weight e)
    (hconn : ∀ e ∈ E₀, Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      ((S e).filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.history.badFor e (R.sched e) :=
  fun e he hnot =>
    (R.stepOfPortalConnW (F := R.roundData.F) (F₁ := F₁ e) hBfroz (hproj e he) (hret e he)
      (hsub e he) (S e) (hmsf e he) (hσS e he) (hσw e he) (hconn e he)).badFor hnot

/-- **`EvidenceOn` with the compressed child geometry.** -/
noncomputable def evidenceOn_of_portalConnW (R : DriverCall G P E₀ t)
    (hBfroz : ∀ b i j, R.B b i = R.B b j) (F₁ : E → Finset E)
    (hproj : ∀ e ∈ E₀, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hret : ∀ e ∈ E₀, ∀ i, (((R.sched e).2).val + 1 : ℕ) ≤ i.val →
      F₁ e ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e ∈ E₀, F₁ e ⊆ R.roundData.F)
    (S : E → Finset E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hσS : ∀ e ∈ E₀, ∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S e)
    (hσw : ∀ e ∈ E₀, ∀ x, G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 x) ≤ G.weight e)
    (hconn : ∀ e ∈ E₀, Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      ((S e).filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card)
    (hgood : ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    EvidenceOn R :=
  evidenceOn_of_good_schedule_badFor R e₀ hB hP0 hgood
    (badFor_of_portalConnW R hBfroz F₁ hproj hret hsub S hmsf hσS hσw hconn)

/-- **§3.5's per-call bound with the compressed child geometry.** -/
theorem card_U_le_number_bound_of_portalConnW (R : DriverCall G P E₀ t)
    (hBfroz : ∀ b i j, R.B b i = R.B b j) (F₁ : E → Finset E)
    (hproj : ∀ e ∈ E₀, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hret : ∀ e ∈ E₀, ∀ i, (((R.sched e).2).val + 1 : ℕ) ≤ i.val →
      F₁ e ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e ∈ E₀, F₁ e ⊆ R.roundData.F)
    (S : E → Finset E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hσS : ∀ e ∈ E₀, ∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S e)
    (hσw : ∀ e ∈ E₀, ∀ x, G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 x) ≤ G.weight e)
    (hconn : ∀ e ∈ E₀, Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      ((S e).filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card) (ht : 2 ≤ t)
    (hgood : ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_badFor R e₀ hB hP0 ht hgood
    (badFor_of_portalConnW R hBfroz F₁ hproj hret hsub S hmsf hσS hσw hconn)

end DriverCall

end DLMST