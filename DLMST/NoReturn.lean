import DLMST.LightVacuous
import DLMST.WitnessSupported

/-!
# Lemma 3.7 needs the child's return: a machine-checked counterexample

第一百二十九批 showed that `hproj` (`e`'s own round prefers `project`) is real algorithmic content.
This file sharpens the boundary in the opposite direction: **even with `hproj`, the driver's history
does not make an unsupported edge bad**, because the model's forests are pure scan prefixes — the
edge that a real recursion would return from the child call at `e`'s round is never incorporated.

The witness is the two-vertex parallel-edge graph `Gpar` (`Fin 5` edges, weights `0 … 4`) with the
**heaviest-first** schedule

  round `0` scans `4`, round `1` scans `3`, round `2` scans `1, 2`, round `3` scans `0`,

so the scan forest is `F = {4}`: every later edge is rejected because its ends `0, 1` are already
joined, and `belowLe F θ = ∅` for `θ < 4`.  Consequences, all machine-checked:

* `preF_sub4` — every scan prefix lies in `{4}`;
* `callNoRet_not_supported` — edge `1` is **not supported** by the returned forest;
* `callNoRet_spoke` / `callNoRet_pref_project` — with the batch `{0}` (quota one), both spokes are
  edge `0`, whose portals are `1` and `0`, and `p(e) = 0`; so the preferred action of `1` is
  `project` **at every round**, in particular at its own round `(1,0)` (`callNoRet_sched_one`);
* `callNoRet_not_badFor` — nonetheless `(1,0)` is **not bad** for `1`: `badProject` needs every
  later round of the block to be `find`, but round `(1,1)` also prefers `project`, and `badFind`
  needs a `find` at `(1,0)`.

So the pure-history semantics (Definition 3.8 + consistency, with forests equal to scan prefixes)
does not entail Lemma 3.7.  What is missing is exactly the child's return: in the paper the projected
edge comes back with a path at the end of its round, every later round of the block sees that path
inside `F≤p(e)` and prefers `find`, and *that* is what makes the slot `badProject`.  This is the
history-level form of boundary B1, and it is why the process side is stated over `StepData`
(第一百二十四批), whose `hret`/`hsub`/`hmsf`/`hlift` are precisely the missing return data.
-/

namespace DLMST

open Classical

open DriverWitness

set_option linter.unusedSectionVars false

namespace NoReturn

/-! ## The schedule and its scans -/

/-- The counterexample's slot map: `4 ↦ 0`, `3 ↦ 1`, `0 ↦ 3`, and `1, 2 ↦ 2`. -/
def slotNoRet : Fin 5 → Fin (2 ^ 2) :=
  fun e => if e = 4 then 0 else if e = 3 then 1 else if e = 0 then 3 else 2

@[simp] theorem slotNoRet_four : slotNoRet (4 : Fin 5) = 0 := by simp [slotNoRet]
@[simp] theorem slotNoRet_three : slotNoRet (3 : Fin 5) = 1 := by simp [slotNoRet]
@[simp] theorem slotNoRet_zero : slotNoRet (0 : Fin 5) = 3 := by simp [slotNoRet]
@[simp] theorem slotNoRet_one : slotNoRet (1 : Fin 5) = 2 := by simp [slotNoRet]
@[simp] theorem slotNoRet_two : slotNoRet (2 : Fin 5) = 2 := by simp [slotNoRet]

/-- The scan of each round. -/
noncomputable def scanNoRet : ℕ → List (Fin 5) :=
  scanOfSlot (t := 2) slotNoRet (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 5))

theorem scanNoRet_nodup (k : ℕ) : (scanNoRet k).Nodup := by
  unfold scanNoRet scanOfSlot
  split
  · exact Finset.sort_nodup _ _
  · exact List.nodup_nil

/-- An edge scanned in round `0` is edge `4`. -/
theorem mem_scan_zero {e : Fin 5} (he : e ∈ scanNoRet 0) : e = 4 := by
  have hslot := scanOfSlot_slot (t := 2) slotNoRet (Finset.univ : Finset (Fin 2))
    (Finset.univ : Finset (Fin 5)) 0 he
  obtain ⟨h, hh⟩ := hslot
  fin_cases e <;> first | rfl | (simp [slotNoRet] at hh)

/-! ## Kruskal bookkeeping -/

/-- **A scanned edge joining two vertices already connected stays out of the accumulator.**  (This is
the general form of "a rejected edge is not inserted"; `Nodup` rules out the same edge being scanned
twice so that the first occurrence is the only one to consider.) -/
theorem not_mem_K_of_conn {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : WGraph V E} [LinearOrder E] {u v : V} :
    ∀ {es : List E} {e : E} {F : Finset E}, es.Nodup → Conn G F u v → e ∈ es → joins G u v e →
      e ∉ F → e ∉ K G es F := by
  intro es
  induction es with
  | nil => intro e F _ _ he _ _; exact absurd he (List.not_mem_nil)
  | cons a as ih =>
    intro e F hnd hF he hj hne hK
    have htail : as.Nodup := (List.nodup_cons.mp hnd).2
    have ha_not : a ∉ as := (List.nodup_cons.mp hnd).1
    have hF' : Conn G (step G F a) u v := Conn.mono (step_subset G F a) hF
    rcases List.mem_cons.mp he with rfl | heas
    · have hends : Conn G F (G.src e) (G.dst e) := by
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hF
        · rw [h1, h2]; exact hF.symm
      rw [K_cons, step_reject G F e hends] at hK
      rcases mem_K_or (G := G) as F hK with hin | hin
      · exact hne hin
      · exact ha_not hin
    · rw [K_cons] at hK
      have hne' : e ∉ step G F a := by
        rcases step_eq_or_conn G F a with ⟨hr, _⟩ | ⟨ha, _⟩
        · rw [hr]; exact hne
        · rw [ha]
          intro hmem
          rcases Finset.mem_insert.mp hmem with hae | hf
          · subst hae; exact ha_not heas
          · exact hne hf
      exact ih htail hF' heas hj hne' hK

/-- **Every scan prefix lies in `{4}`.**  Round `0` scans only `4`; from round `1` on, every scanned
edge joins `0` and `1`, which the accumulator already connects through `4`, so it is rejected. -/
theorem four_mem_K_of_ne_nil {es : List (Fin 5)} (hall : ∀ x ∈ es, x = 4) (hne : es ≠ []) :
    (4 : Fin 5) ∈ K (G := Gpar) es ∅ := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ha : a = 4 := hall a (List.mem_cons_self ..)
  subst ha
  rw [K_cons]
  have hno : ¬ Conn Gpar ∅ (Gpar.src (4 : Fin 5)) (Gpar.dst (4 : Fin 5)) := by
    simpa [Gpar, WGraph.src, WGraph.dst] using DriverWitness.not_conn_empty
  rw [step_accept Gpar ∅ 4 hno]
  exact K_mono (G := Gpar) as (insert (4 : Fin 5) ∅) (Finset.mem_insert_self 4 ∅)

theorem four_mem_preF_one : (4 : Fin 5) ∈ preF (G := Gpar) scanNoRet 1 := by
  rw [preF_succ, preF_zero]
  obtain ⟨k, hk, hmem⟩ := scanOfSlot_cover (t := 2) slotNoRet (Finset.univ : Finset (Fin 2))
    (Finset.univ : Finset (Fin 5)) (Finset.mem_univ (4 : Fin 5))
  obtain ⟨h, hh⟩ := scanOfSlot_slot (t := 2) slotNoRet (Finset.univ : Finset (Fin 2))
    (Finset.univ : Finset (Fin 5)) k hmem
  have hk0 : k = 0 := by
    rw [slotNoRet_four] at hh
    have hv := congrArg Fin.val hh
    simpa using hv.symm
  subst hk0
  exact four_mem_K_of_ne_nil (fun x hx => mem_scan_zero hx) (List.ne_nil_of_mem hmem)

/-- **A scan never keeps an edge of an earlier prefix while re-scanning it**: membership in a prefix
comes from an earlier scan. -/
theorem mem_preF_imp {k : ℕ} {e : Fin 5} (he : e ∈ preF (G := Gpar) scanNoRet k) :
    ∃ j, j < k ∧ e ∈ scanNoRet j := by
  induction k with
  | zero => rw [preF_zero] at he; exact absurd he (by simp)
  | succ k ih =>
    rw [preF_succ] at he
    rcases mem_K_or (G := Gpar) (scanNoRet k) (preF (G := Gpar) scanNoRet k) he with hin | hin
    · obtain ⟨j, hj, hje⟩ := ih hin
      exact ⟨j, Nat.lt_succ_of_lt hj, hje⟩
    · exact ⟨k, Nat.lt_succ_self k, hin⟩

theorem preF_sub4 : ∀ k : ℕ, preF (G := Gpar) scanNoRet k ⊆ ({4} : Finset (Fin 5))
  | 0 => by rw [preF_zero]; exact Finset.empty_subset _
  | k + 1 => by
      intro e he
      rw [preF_succ] at he
      rcases mem_K_or (G := Gpar) (scanNoRet k) (preF (G := Gpar) scanNoRet k) he with hin | hin
      · exact preF_sub4 k hin
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact Finset.mem_singleton.mpr (mem_scan_zero hin)
        · exfalso
          obtain ⟨hh, hslot⟩ := scanOfSlot_slot (t := 2) slotNoRet (Finset.univ : Finset (Fin 2))
            (Finset.univ : Finset (Fin 5)) k hin
          have hne4 : e ≠ 4 := by
            intro h
            subst h
            rw [slotNoRet_four] at hslot
            have hv : (0 : ℕ) = k := by simpa using congrArg Fin.val hslot
            omega
          have hnotpre : e ∉ preF (G := Gpar) scanNoRet k := by
            intro hpre
            obtain ⟨j, hj, hje⟩ := mem_preF_imp hpre
            obtain ⟨hj', hslot'⟩ := scanOfSlot_slot (t := 2) slotNoRet
              (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 5)) j hje
            have hv1 : (slotNoRet e).val = k := by simpa using congrArg Fin.val hslot
            have hv2 : (slotNoRet e).val = j := by simpa using congrArg Fin.val hslot'
            omega
          have hconn : Conn Gpar (preF (G := Gpar) scanNoRet k) (0 : Fin 2) (1 : Fin 2) :=
            conn_of_joins (G := Gpar) (by simp [joins, Gpar, WGraph.src, WGraph.dst])
              (preF_mono (G := Gpar) scanNoRet (by omega : 1 ≤ k) four_mem_preF_one)
          exact not_mem_K_of_conn (G := Gpar) (scanNoRet_nodup k) hconn hin
            (by simp [joins, Gpar, WGraph.src, WGraph.dst]) hnotpre he

/-! ## The graph's weights and the empty threshold -/

theorem weight_four : Gpar.weight (4 : Fin 5) = 4 := by
  show (((4 : Fin 5) : ℕ) : ℝ) = 4
  norm_num

/-- **Below a threshold smaller than `4`, any subset of `{4}` is empty.** -/
theorem belowLe_empty {θ : ℝ} (hθ : θ < 4) {F : Finset (Fin 5)} (hF : F ⊆ ({4} : Finset (Fin 5))) :
    belowLe Gpar F θ = ∅ := by
  refine Finset.not_nonempty_iff_eq_empty.mp ?_
  rintro ⟨g, hg⟩
  rw [belowLe_mem] at hg
  have hg4 : g = 4 := Finset.mem_singleton.mp (hF hg.1)
  rw [hg4, weight_four] at hg
  linarith [hg.2]

/-! ## The counterexample call -/

/-- The witness driver call: instance `(univ, univ)`, `t = 2`, the heavy-first slot map, the batch
`{0}` (all spokes are edge `0`, which the forest never holds), one quota. -/
noncomputable def callNoRet :
    DriverCall Gpar (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 5)) 2 where
  slot := slotNoRet
  Pp := ∅
  hP' := Finset.empty_subset _
  hbudget := by simp
  hends := by intro e _; exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  B := fun _ _ => {0}
  quota := 1
  hquota := le_refl 1
  hsupply := by
    intro _ _ v
    refine ⟨0, ?_, ?_⟩
    · rw [mem_Bv]
      exact ⟨Finset.mem_singleton_self 0, DriverWitness.incident_all v 0⟩
    · intro h0
      have : (0 : Fin 5) ∈ ({4} : Finset (Fin 5)) := preF_sub4 4 h0
      exact absurd this (by decide)

theorem callNoRet_F_sub : callNoRet.roundData.F ⊆ ({4} : Finset (Fin 5)) := by
  rw [DriverCall.roundData_F]
  exact preF_sub4 4

theorem callNoRet_forest_sub (b i : Fin 2) :
    callNoRet.history.forest b i ⊆ ({4} : Finset (Fin 5)) := by
  show forestUpTo callNoRet.roundData (b, i) ⊆ {4}
  intro x hx
  rw [forestUpTo, Finset.mem_biUnion] at hx
  obtain ⟨p, -, hpx⟩ := hx
  exact preF_sub4 _ hpx

/-! ## Spokes and preferred action -/

theorem callNoRet_spoke (b i : Fin 2) (v : Fin 2) : callNoRet.history.spoke b i v = 0 := by
  have hmem := DriverCall.history_spoke_mem_B callNoRet b i v
  exact Finset.mem_singleton.mp hmem

theorem callNoRet_pref_project (b i : Fin 2) :
    callNoRet.history.pref (1 : Fin 5) b i = Pref.project := by
  rw [callNoRet.history_consistent (1 : Fin 5) b i, actOf_project]
  intro hf
  rcases hf with h1 | h2 | h3 | h4
  · exact h1 (by rw [callNoRet_spoke]; exact DriverWitness.incident_all 0 0)
  · exact h2 (by rw [callNoRet_spoke]; exact DriverWitness.incident_all 1 0)
  · rw [portal, portal, callNoRet_spoke, callNoRet_spoke] at h3
    simp [other, Gpar, WGraph.src, WGraph.dst] at h3
  · have hpE : pE Gpar (callNoRet.history.spoke b i) (1 : Fin 5) = 0 := by
      unfold pE pmax
      rw [callNoRet_spoke, callNoRet_spoke]
      show max (Gpar.weight (0 : Fin 5)) (Gpar.weight (0 : Fin 5)) = 0
      show max ((0 : ℝ)) ((0 : ℝ)) = 0
      exact max_self 0
    rw [hpE] at h4
    have hle : belowLe Gpar (callNoRet.history.forest b i) 0 = ∅ :=
      belowLe_empty (by norm_num) (callNoRet_forest_sub b i)
    rw [hle] at h4
    exact DriverWitness.not_conn_empty h4

theorem callNoRet_sched_one :
    callNoRet.sched (1 : Fin 5) = ((1 : Fin 2), (0 : Fin 2)) := by
  apply (roundIdx 2).injective
  rw [DriverCall.sched_slot]
  show (roundIdx 2 ((1 : Fin 2), (0 : Fin 2)) : Fin (2 ^ 2)) = slotNoRet 1
  rw [slotNoRet_one]
  decide

/-- A `project` round followed, in the same block, by another `project` round is not bad. -/
theorem not_bad_of_project_next {t : ℕ} {act : Fin t → Fin t → Pref} {b i : Fin t}
    (hi : (i.val + 1 : ℕ) < t) (h1 : act b i = Pref.project)
    (h2 : act b ⟨i.val + 1, hi⟩ = Pref.project) : ¬ bad act (b, i) := by
  intro hb
  rcases hb with ⟨hp, hall⟩ | ⟨hf, _⟩
  · have hlt : i < (⟨i.val + 1, hi⟩ : Fin t) := by
      show i.val < i.val + 1
      omega
    have hf := hall ⟨i.val + 1, hi⟩ hlt
    rw [h2] at hf
    exact Pref.noConfusion hf
  · rw [h1] at hf
    exact Pref.noConfusion hf

/-! ## The two conclusions -/

/-- Edge `1` is unsupported by the returned forest. -/
theorem callNoRet_not_supported : ¬ supported Gpar callNoRet.roundData.F (1 : Fin 5) := by
  intro hc
  have hle : belowLe Gpar callNoRet.roundData.F (Gpar.weight (1 : Fin 5)) = ∅ :=
    belowLe_empty (θ := Gpar.weight (1 : Fin 5)) (by
      show ((((1 : Fin 5) : ℕ)) : ℝ) < 4
      norm_num) callNoRet_F_sub
  have hc' : Conn Gpar (belowLe Gpar callNoRet.roundData.F (Gpar.weight (1 : Fin 5)))
      (Gpar.src (1 : Fin 5)) (Gpar.dst (1 : Fin 5)) := hc
  rw [hle] at hc'
  exact DriverWitness.not_conn_empty (by simpa [Gpar, WGraph.src, WGraph.dst] using hc')

/-- **The counterexample.**  Edge `1` is unsupported, its own round `(1,0)` prefers `project`, and
yet that round is not bad: the later round `(1,1)` of the same block still prefers `project`. -/
theorem callNoRet_unsupported_not_bad :
    ¬ supported Gpar callNoRet.roundData.F (1 : Fin 5) ∧
      ¬ callNoRet.history.badFor (1 : Fin 5) (callNoRet.sched (1 : Fin 5)) := by
  refine ⟨callNoRet_not_supported, ?_⟩
  rw [callNoRet_sched_one]
  intro hb
  have hb' : bad (callNoRet.history.pref (1 : Fin 5)) (((1 : Fin 2), (0 : Fin 2))) := hb
  exact not_bad_of_project_next (t := 2) (act := callNoRet.history.pref (1 : Fin 5))
    (by decide) (callNoRet_pref_project 1 0) (callNoRet_pref_project 1 1) hb'

end NoReturn

end DLMST