/-
# A spanning first phase is already an MSF

The stopping forms so far hand §4 a bottom `B` that is *given* (`tower_msf_of_stop`,
`tower_msf_of_stop_noE`, and the disjunction of both) or produced abstractly from
`exists_msfof` (`DisplayBottom`).  The paper's actual bottom is different again: if at some depth
`D` the **first** Borůvka phase already spans the level instance, the recursion stops there, and
the chain `phaseChain … 1` *is* the level's MSF.

That is the content of

  `phaseChain_one_msf_of_spanning`  —  `F` forest, ends in `P`, spanning on `P`,
                                       `phaseChain G S 1 ⊆ T ∈ MSF`  ⇒  `phaseChain G S 1 = T`,

where the hypothesis `phaseChain G S 1 ⊆ T` comes from the safety lemma `phaseChain_safe`, and
the equality is by cardinality (`|F| = |P| - 1` for any spanning forest on `P`).  Consequently the
whole display closes with the bottom `phaseChain (lvlGraph D) (lvlE D) 1` — no bottom hypothesis
at all, and no stopping condition on the cardinals:

  `tower_msf_of_phase1_span`, `mst_main_phase1_span`.

The demo checks the lemma on a genuinely non-vacuous instance: the single edge `{0}` on the
two-vertex vertex set `{0,1}` (the first phase of `G4` restricted to its first pair), where
`phaseChain G4 {0} 1 = {0}` and `{0}` is `G4`'s MSF on `{0}`.
-/
import DLMST.InstanceSafety
import DLMST.DisplayBottom

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

open Classical

/-! ## Spanning means one component -/

/-- If `F` spans `P` then every vertex of `P` is in the `F`-component of every other. -/
theorem compOn_eq_of_spanning {P : Finset V} {F : Finset E} {v : V} (hv : v ∈ P)
    (hspan : ∀ u ∈ P, ∀ w ∈ P, Conn G F u w) : compOn G P F v = P := by
  ext x
  rw [mem_compOn]
  exact ⟨fun h => h.1, fun hx => ⟨hx, hspan v hv x hx⟩⟩

/-- A spanning forest on a nonempty `P` leaves exactly one component. -/
theorem compCountOn_eq_one_of_spanning {P : Finset V} {F : Finset E} (hP : P.Nonempty)
    (hspan : ∀ u ∈ P, ∀ w ∈ P, Conn G F u w) : compCountOn G P F = 1 := by
  obtain ⟨v, hv⟩ := hP
  have hmem : P ∈ P.image (compOn G P F) :=
    Finset.mem_image.mpr ⟨v, hv, compOn_eq_of_spanning hv hspan⟩
  have huniq : ∀ S ∈ P.image (compOn G P F), S = P := by
    intro S hS
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
    exact compOn_eq_of_spanning hx hspan
  have himg : P.image (compOn G P F) = {P} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, huniq⟩
  rw [compCountOn, himg, Finset.card_singleton]

/-- **A spanning forest has exactly `|P| - 1` edges**: the instance component identity forces it. -/
theorem card_eq_card_sub_one_of_spanning {P : Finset V} {F : Finset E} (hF : IsForest G F)
    (hPE : ∀ e ∈ F, G.src e ∈ P ∧ G.dst e ∈ P) (hP0 : 0 < P.card)
    (hspan : ∀ u ∈ P, ∀ w ∈ P, Conn G F u w) : F.card = P.card - 1 := by
  have h := card_add_compCountOn (G := G) hF hPE
  have hc := compCountOn_eq_one_of_spanning (Finset.card_pos.mp hP0) hspan
  omega

/-! ## The first phase as an MSF -/

/-- **A first phase that spans is an MSF of the instance.**  `phaseChain G S 1` is a forest
(`isForest_phaseChain`), lies inside some MSF (`phaseChain_safe`), and has the same cardinality
as any spanning forest on `P` — hence it *is* that MSF, and minimum. -/
theorem phaseChain_one_msf_of_spanning {P : Finset V} {S : Finset E}
    (hPE : ∀ e ∈ S, G.src e ∈ P ∧ G.dst e ∈ P) (hP0 : 0 < P.card)
    (hspan : ∀ u ∈ P, ∀ w ∈ P, Conn G (phaseChain G S 1) u w) :
    IsMSFOf G S (phaseChain G S 1) := by
  obtain ⟨T₀, hT₀, hsub⟩ :=
    phaseChain_safe (G := G) (S := S) (F := fun i => phaseChain G S i) rfl (fun _ => rfl) 1
  have hF : IsForest G (phaseChain G S 1) :=
    isForest_phaseChain S (phaseChain G S) 1 rfl (fun _ => rfl)
  have hFcard : (phaseChain G S 1).card = P.card - 1 :=
    card_eq_card_sub_one_of_spanning hF
      (fun e he => hPE e (phaseChain_subset (G := G) S 1 he)) hP0 hspan
  have hTcard : T₀.card = P.card - 1 :=
    card_eq_card_sub_one_of_spanning hT₀.1.1 (fun e he => hPE e (hT₀.1.2.1 he)) hP0
      (fun u hu w hw => Conn.mono hsub (hspan u hu w hw))
  have heq : phaseChain G S 1 = T₀ :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [heq]
  exact hT₀

/-- **§4 stops after a spanning first phase**: the level-`D` bottom is the phase-1 chain of the
level, with no stopping condition and no bottom hypothesis. -/
theorem tower_msf_of_phase1_span {G : WGraph V E} {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card) (D : ℕ)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hspan : ∀ u ∈ lvlVerts G P E₀ D, ∀ w ∈ lvlVerts G P E₀ D,
      Conn (lvlGraph G P E₀ D) (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1) u w) :
    IsMSFOf G E₀ (answer G P E₀ D (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1)) :=
  tower_sound_bd hPE hP D hact D le_rfl _
    (phaseChain_one_msf_of_spanning (G := lvlGraph G P E₀ D) (P := lvlVerts G P E₀ D)
      (S := lvlE G P E₀ D) (lvl_hPE hPE D) (lvlVerts_pos hP D) hspan)

/-- **The top-level interface of the spanning-phase stop**: an MSF of the original instance with
the `|P| - 1` cardinality bound. -/
theorem mst_main_phase1_span {G : WGraph V E} {P : Finset V} {E₀ : Finset E} (D : ℕ)
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hact : ∀ (d i : ℕ), d < D → i < 2 → ∀ v ∈ lvlVerts G P E₀ d,
      ∃ e ∈ lvlE G P E₀ d,
        leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e)
    (hspan : ∀ u ∈ lvlVerts G P E₀ D, ∀ w ∈ lvlVerts G P E₀ D,
      Conn (lvlGraph G P E₀ D) (phaseChain (lvlGraph G P E₀ D) (lvlE G P E₀ D) 1) u w) :
    ∃ F, IsMSFOf G E₀ F ∧ F.card ≤ P.card - 1 :=
  let h := tower_msf_of_phase1_span hPE hP D hact hspan
  ⟨_, h, msf_card_le_sub_one hPE hP h⟩

/-! ## Demos -/

namespace PhaseOneDemo

/-- The first phase of `G4` on the single pair `{0,1}` keeps the edge `{0}`. -/
theorem phaseIn_edge0 :
    phaseIn G4 ({0} : Finset (Fin 3)) (∅ : Finset (Fin 3)) = {0} := by
  ext e
  rw [mem_phaseIn]
  constructor
  · rintro ⟨he, -⟩
    simpa using he
  · intro he
    have he0 : e = 0 := by simpa using he
    subst he0
    exact ⟨by decide, 0, by simp [leaves, conn_empty_iff],
      fun f hf _ => by
        have hf0 : f = 0 := by simpa using hf
        subst hf0
        exact wOrd_refl (G := G4) 0⟩

theorem phaseChain_edge0 : phaseChain G4 ({0} : Finset (Fin 3)) 1 = {0} := by
  show phaseChain G4 ({0} : Finset (Fin 3)) 0
      ∪ phaseIn G4 ({0} : Finset (Fin 3)) (phaseChain G4 ({0} : Finset (Fin 3)) 0) = _
  rw [show phaseChain G4 ({0} : Finset (Fin 3)) 0 = ∅ from rfl, phaseIn_edge0]
  simp

/-- `{0}` spans the two-vertex set `{0,1}`. -/
theorem edge0_span : ∀ u ∈ ({0, 1} : Finset (Fin 4)), ∀ w ∈ ({0, 1} : Finset (Fin 4)),
    Conn G4 (phaseChain G4 ({0} : Finset (Fin 3)) 1) u w := by
  intro u hu w hw
  rw [phaseChain_edge0]
  have hu' : u = 0 ∨ u = 1 := by simpa using hu
  have hw' : w = 0 ∨ w = 1 := by simpa using hw
  rcases hu' with rfl | rfl <;> rcases hw' with rfl | rfl
  · exact Conn.refl 0
  · have h : Conn G4 ({0} : Finset (Fin 3)) (G4.src 0) (G4.dst 0) :=
      Conn.step (0 : Fin 3) (by decide : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)))
    rw [G4_src0, G4_dst0] at h
    exact h
  · have h : Conn G4 ({0} : Finset (Fin 3)) (G4.dst 0) (G4.src 0) :=
      (Conn.step (0 : Fin 3) (by decide : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)))).symm
    rw [G4_src0, G4_dst0] at h
    exact h
  · exact Conn.refl 1

theorem edge0_hPE : ∀ e ∈ ({0} : Finset (Fin 3)),
    G4.src e ∈ ({0, 1} : Finset (Fin 4)) ∧ G4.dst e ∈ ({0, 1} : Finset (Fin 4)) := by
  intro e he
  have he0 : e = 0 := by simpa using he
  subst he0
  exact ⟨by decide, by decide⟩

/-- **Non-vacuous instance of the lemma**: `{0}` is the spanning-forest MSF of `G4[{0}]` on
`{0,1}`. -/
theorem edge0_msf : IsMSFOf G4 ({0} : Finset (Fin 3)) ({0} : Finset (Fin 3)) := by
  have h := phaseChain_one_msf_of_spanning (G := G4) (P := ({0, 1} : Finset (Fin 4)))
    (S := ({0} : Finset (Fin 3))) edge0_hPE (by decide) edge0_span
  rwa [phaseChain_edge0] at h

/-- At depth `1` the level has at most one vertex, so the first phase is trivially spanning. -/
theorem G4_hspan_one : ∀ u ∈ lvlVerts G4 (Finset.univ : Finset (Fin 4))
      (Finset.univ : Finset (Fin 3)) 1,
    ∀ w ∈ lvlVerts G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1,
    Conn (lvlGraph G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1)
      (phaseChain (lvlGraph G4 (Finset.univ : Finset (Fin 4))
        (Finset.univ : Finset (Fin 3)) 1)
        (lvlE G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1) 1) u w := by
  intro u hu w hw
  have huw : u = w := Finset.card_le_one.mp stop_hstop u hu w hw
  subst huw
  exact Conn.refl u

/-- **The spanning-phase stop fires on `G4`**: the level-1 bottom is its own phase-1 chain. -/
theorem G4_phase1_tower :
    IsMSFOf G4 (Finset.univ : Finset (Fin 3))
      (answer G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1
        (phaseChain (lvlGraph G4 (Finset.univ : Finset (Fin 4))
          (Finset.univ : Finset (Fin 3)) 1)
          (lvlE G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 1) 1)) :=
  tower_msf_of_phase1_span (G := G4) (P := Finset.univ) (E₀ := Finset.univ) stop_hPE stop_hP 1
    (tower_hact_bd_of_root_conn stop_hPE 1 ActivationBdDemo.G4_conn_root
      (hc_of_phase1 1 MinDepthDemo.G4_hnext)) G4_hspan_one

/-- The same stop, at the top level: an MSF with the `|P| - 1` bound. -/
theorem G4_phase1_main : ∃ F, IsMSFOf G4 (Finset.univ : Finset (Fin 3)) F
    ∧ F.card ≤ (Finset.univ : Finset (Fin 4)).card - 1 :=
  mst_main_phase1_span (G := G4) (P := Finset.univ) (E₀ := Finset.univ) 1 stop_hPE stop_hP
    (tower_hact_bd_of_root_conn stop_hPE 1 ActivationBdDemo.G4_conn_root
      (hc_of_phase1 1 MinDepthDemo.G4_hnext)) G4_hspan_one

end PhaseOneDemo

end DLMST