/-
# The step data from child connectivity

`StepData` (batch 124) still carries an explicit lifted path `es` and its `hlift`.  Batch 136 showed
`LiftsLe` is exactly portal-graph connectivity at the threshold — so the child's *return* need not be
assumed as data: if the child instance (the portal graph) connects `e`'s two portals within `S.filter
(· ≤ w e)`, a lift exists and can be chosen (`LiftsLe.exists_of_portalConn`).

This file re-packages the per-edge process obligation in that language:

* `StepData.ofPortalConn` — build a `StepData` from connectivity, choosing `es`;
* `DriverCall.stepOfPortalConn` — the driver-level version (`hcons`/`hfroz`/`hspoke` from the
  interface, as in batch 125's `StepData.ofDriver`);
* `badFor_of_portalObligations`, `evidenceOn_of_portalObligations`,
  `card_U_le_number_bound_of_portalObligations` — the batch-125 wrappers with `hlift` replaced by
  (spoke geometry + portal connectivity).

The parent-side `hmsf` and the geometric `hsp` remain premises: `hmsf` is the parent call's own MSF
(the child returns a connection, not a parent forest), and `hsp` says the spokes used inside the child
instance are themselves in `S` and no heavier than `e` — the paper's selection hypothesis.
-/
import DLMST.OneStep
import DLMST.PortalGraph

namespace DLMST

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace StepData

variable {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-- **A `StepData` from the child's connectivity.**  The lifted path is chosen, not given: the only
child-side premise is that the portal graph connects `e`'s two portals inside `S.filter (· ≤ w e)`,
together with the spoke geometry over `S`. -/
noncomputable def ofPortalConn
    (hcons : H.Consistent (G := G)) (hproj : H.pref e b r = Pref.project)
    (hfroz : ∀ i, H.spoke b i = H.spoke b r)
    (hret : ∀ i, ((r.val + 1 : ℕ) ≤ i.val) → F₁ ⊆ H.forest b i)
    (hsub : F₁ ⊆ F) (S : Finset E) (hmsf : IsMSFOf G S F₁)
    (hspoke : ∀ x, incident G x (H.spoke b r x))
    (hσS : ∀ x, H.spoke b r x ∈ S)
    (hsp : ∀ f ∈ S, H.spoke b r (G.src f) ∈ S ∧ G.weight (H.spoke b r (G.src f)) ≤ G.weight e ∧
      H.spoke b r (G.dst f) ∈ S ∧ G.weight (H.spoke b r (G.dst f)) ≤ G.weight e)
    (hconn : Conn (portalGraph G (H.spoke b r)) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e))) :
    StepData (G := G) H e F F₁ b r where
  hcons := hcons
  hproj := hproj
  hfroz := hfroz
  hret := hret
  hsub := hsub
  S := S
  es := (LiftsLe.exists_of_portalConn hconn hsp).choose
  hmsf := hmsf
  hspoke := hspoke
  hlift := (LiftsLe.exists_of_portalConn hconn hsp).choose_spec
  hσS := hσS

/-- **The converse reading**: any `StepData` already gives the child's portal connectivity — this is
`LiftsLe.conn_portal` on its stored lift.  Together with `ofPortalConn` the two premise languages are
inter-derivable (given the spoke geometry `hsp`). -/
theorem portalConn (D : StepData (G := G) H e F F₁ b r) :
    Conn (portalGraph G (H.spoke b r)) (D.S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e)) :=
  D.hlift.conn_portal

end StepData

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **The driver-level constructor**: everything except the lift comes from the interface, and `hlift`
is replaced by the child's portal connectivity plus the spoke geometry over `S`. -/
noncomputable def stepOfPortalConn (R : DriverCall G P E₀ t) {e : E} {F F₁ : Finset E}
    (hBfroz : ∀ b i j, R.B b i = R.B b j)
    (hproj : R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hret : ∀ i, (((R.sched e).2).val + 1 : ℕ) ≤ i.val →
      F₁ ⊆ R.history.forest (R.sched e).1 i)
    (hsub : F₁ ⊆ F)
    (S : Finset E) (hmsf : IsMSFOf G S F₁)
    (hsp : ∀ f ∈ S, R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f) ∈ S ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f) ∈ S ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (hσS : ∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S)
    (hconn : Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))) :
    StepData (G := G) R.history e F F₁ (R.sched e).1 (R.sched e).2 :=
  StepData.ofPortalConn (G := G) (H := R.history)
    R.history_consistent hproj
    (fun i => R.history_spoke_frozen hBfroz (R.sched e).1 i (R.sched e).2)
    hret hsub S hmsf
    (fun x => R.history_spoke_incident (R.sched e).1 (R.sched e).2 x)
    hσS hsp hconn

/-- **The per-edge sentence from connectivity.**  Batch 125's `badFor_of_stepObligations` with the lift
replaced by the child's portal connectivity. -/
theorem badFor_of_portalObligations (R : DriverCall G P E₀ t)
    (hBfroz : ∀ b i j, R.B b i = R.B b j) (F₁ : E → Finset E)
    (hproj : ∀ e ∈ E₀, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hret : ∀ e ∈ E₀, ∀ i, (((R.sched e).2).val + 1 : ℕ) ≤ i.val →
      F₁ e ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e ∈ E₀, F₁ e ⊆ R.roundData.F)
    (S : E → Finset E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hsp : ∀ e ∈ E₀, ∀ f ∈ S e,
      R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f) ∈ S e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f) ∈ S e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (hσS : ∀ e ∈ E₀, ∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S e)
    (hconn : ∀ e ∈ E₀, Conn (portalGraph G (R.history.spoke (R.sched e).1 (R.sched e).2))
      ((S e).filter fun f => G.weight f ≤ G.weight e)
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e))
      (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e))) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.history.badFor e (R.sched e) :=
  fun e he hnot =>
    (R.stepOfPortalConn (F := R.roundData.F) (F₁ := F₁ e) hBfroz (hproj e he) (hret e he)
      (hsub e he) (S e) (hmsf e he) (hsp e he) (hσS e he) (hconn e he)).badFor hnot

/-- **`EvidenceOn` from connectivity per edge.** -/
noncomputable def evidenceOn_of_portalObligations (R : DriverCall G P E₀ t)
    (hBfroz : ∀ b i j, R.B b i = R.B b j) (F₁ : E → Finset E)
    (hproj : ∀ e ∈ E₀, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hret : ∀ e ∈ E₀, ∀ i, (((R.sched e).2).val + 1 : ℕ) ≤ i.val →
      F₁ e ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e ∈ E₀, F₁ e ⊆ R.roundData.F)
    (S : E → Finset E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hsp : ∀ e ∈ E₀, ∀ f ∈ S e,
      R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f) ∈ S e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f) ∈ S e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (hσS : ∀ e ∈ E₀, ∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S e)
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
    (badFor_of_portalObligations R hBfroz F₁ hproj hret hsub S hmsf hsp hσS hconn)

/-- **§3.5's per-call bound from connectivity per edge.** -/
theorem card_U_le_number_bound_of_portalObligations (R : DriverCall G P E₀ t)
    (hBfroz : ∀ b i j, R.B b i = R.B b j) (F₁ : E → Finset E)
    (hproj : ∀ e ∈ E₀, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hret : ∀ e ∈ E₀, ∀ i, (((R.sched e).2).val + 1 : ℕ) ≤ i.val →
      F₁ e ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e ∈ E₀, F₁ e ⊆ R.roundData.F)
    (S : E → Finset E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hsp : ∀ e ∈ E₀, ∀ f ∈ S e,
      R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f) ∈ S e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f) ∈ S e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (hσS : ∀ e ∈ E₀, ∀ x, R.history.spoke (R.sched e).1 (R.sched e).2 x ∈ S e)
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
    (badFor_of_portalObligations R hBfroz F₁ hproj hret hsub S hmsf hsp hσS hconn)

end DriverCall

end DLMST