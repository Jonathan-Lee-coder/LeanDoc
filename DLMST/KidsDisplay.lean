import DLMST.KidsShrink
import DLMST.LevelWork
import DLMST.DriverLiteDerived

/-!
# §4 at the contracted vertex count: the §3.6 counting layer at `n′ = Σ|kidVᵢ|`

`KidsShrink.lean` showed that the paper's §4 composition (`final.pdf` pp. 27–28) needs the display
*at the contracted vertex count* `n′ = |⋃ᵢ kidVᵢ|` — the result of applying Lemma 3.1 to the graph
`G′`, not to the call's own `P`.  The corpus's §3.6 ledger (`errors_levels_poly_coef`,
`lemma12_bound_extra`) was already parametric in a free `n` and an abstract level vertex series
`nL`; what was missing was the *instance-level* transport of the display's `√(m·n)` from the call's
`P` to the children's contracted total, per recursion level.

This file supplies that transport:

* `CallOut.callVerts O = ⋃ᵢ O.kidV i` — the contracted vertex set of an arbitrary call
  (`Strategy.kidsVerts` is its strategy-specialised form, `kidsVerts_eq_callVerts`);
* `Strategy.levelKids` — the sum of the contracted vertex counts over the level at depth `d` of the
  strategy's chain; `levelKids_zero = |kidsVerts|` at the root;
* `Level.errors_le_verts` / `Level.inputs_le_verts` — §3.6's per-level Cauchy–Schwarz gathering
  against an **arbitrary per-instance vertex series** `nF` (the existing `Level.errors_le_coef` /
  `Level.inputs_le_coef` are the `nF = a.1.card` special cases);
* `display_of_counts_kids` — the abstract §3.6 composition (`errors_levels_poly_coef` +
  `lemma12_bound_extra`) at raw level data `(nL, mL, errL, inL)` with `n := n′`, `m := |E₀|`, and
  `|F| ≤ n′`;
* `Strategy.display_of_strategy_of_calls_kids` — the strategy-level display at `√(|E₀|·n′)`,
  consuming per-instance error/input bounds stated at `kidsVerts`, the halving series
  `levelKids d · 4^d ≤ n′` and the two interface facts `n′ ≤ 2|E₀|`, `|F| ≤ n′`;
* `display_of_strategy_kids_of_counts` — the same from the paper's p. 24 count with `n := n′` in
  natural-number subtraction;
* `card_U_le_number_bound_of_tableOn_n` and the `DriverCall`/`DriverLite` wrappers — §3.5's U-count
  at an **arbitrary** `n` (`hlost` stated at `√(|E₀|·n)`), which is what makes the `herrU` premise
  at `n′` resident.

The two interface facts `n′ ≤ 2|E₀|` and the halving series are consumed, not assumed away: `n′ ≤
|P| ≤ 2|E₀|` follows from `Wf`/`CallOut` (only the per-instance `|P| ≤ 2m` remains a premise), and
the halving series is the geometric decay of `levelKids` (the same Borůvka phase source as
`LinearMain.kidsVerts_halve_of_phases`; the dedup obstruction recorded at batch 438 means it is
stated per chain, not derived from `hshrink` alone).  `|F| ≤ n′` is the paper's "`F` is a spanning
forest of the contracted instance"; the corpus's `CallOut` records only `|F| ≤ |P|`, so it stays an
explicit interface premise here.
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace CallOut

/-- The contracted vertex set of a call: the union of its children's portal sets — the paper's `n′`,
the vertex set of the graph Lemma 3.1 is applied to. -/
def callVerts {ι : Type*} [Fintype ι] (O : CallOut G ι) : Finset V :=
  Finset.univ.biUnion O.kidV

theorem mem_callVerts {ι : Type*} [Fintype ι] {O : CallOut G ι} {v : V} :
    v ∈ O.callVerts ↔ ∃ i, v ∈ O.kidV i := by
  rw [callVerts, Finset.mem_biUnion]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, Finset.mem_univ _, hi⟩⟩

end CallOut

namespace Strategy

/-- The strategy-level contracted vertex set is the call's. -/
theorem kidsVerts_eq_callVerts (S : Strategy G) (P : Finset V) (E₀ : Finset E) :
    kidsVerts S P E₀ = (S P E₀).2.callVerts := rfl

/-- The sum of the contracted vertex counts over the level at depth `d` of the strategy's chain —
the `nL` series of §3.6 in the paper's §4 reading. -/
noncomputable def levelKids (S : Strategy G) (P : Finset V) (E₀ : Finset E) (hS : Wf S)
    (d : ℕ) : ℕ :=
  ∑ a ∈ (Level.chain P E₀ S hS d).insts, (kidsVerts S a.1 a.2).card

theorem levelKids_zero (S : Strategy G) (P : Finset V) (E₀ : Finset E) (hS : Wf S) :
    levelKids S P E₀ hS 0 = (kidsVerts S P E₀).card := by
  simp [levelKids, Level.chain, Level.root]

end Strategy

/-! ## 1. The §3.6 gathering against an arbitrary vertex series -/

/-- **A level's error total against an arbitrary per-instance vertex series.**  Same
Cauchy–Schwarz as `Level.errors_le_coef`, with the `√`'s vertex factor `n_a` replaced by a series
`nF a` (the §4 reading takes `nF a = |callVerts of a|`). -/
theorem Level.errors_le_verts {t K : ℝ} (hK : 0 ≤ K) (ht : 0 < t) (L : Level V E)
    (nF errF : Inst V E → ℕ)
    (h : ∀ a ∈ L.insts, (errF a : ℝ) ≤
      K * (t ^ 2 * Real.sqrt ((a.2.card : ℝ) * (nF a : ℝ))) + 4 * (a.2.card : ℝ) / t) :
    (∑ a ∈ L.insts, (errF a : ℝ)) ≤
      K * (t ^ 2 * Real.sqrt ((L.edges : ℝ) * (∑ a ∈ L.insts, (nF a : ℝ)))) +
        4 * (L.edges : ℝ) / t := by
  have hg := errors_gather_coef (ι := ↥L.insts) (mC := fun a => a.1.2.card)
    (nC := fun a => nF a.1) (errC := fun a => errF a.1) hK ht (fun a => h a.1 a.2)
  have hm : (∑ i : ↥L.insts, (i.1.2.card : ℝ)) = (L.edges : ℝ) := by
    have h1 : (∑ i : ↥L.insts, (i.1.2.card : ℝ)) = ∑ a ∈ L.insts, (a.2.card : ℝ) := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach (s := L.insts) (f := fun a : Inst V E => (a.2.card : ℝ))
    rw [h1, Level.edges, Nat.cast_sum]
  have hn : (∑ i : ↥L.insts, (nF i.1 : ℝ)) = ∑ a ∈ L.insts, (nF a : ℝ) := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (s := L.insts) (f := fun a : Inst V E => (nF a : ℝ))
  have h2 : (∑ i : ↥L.insts, (errF i.1 : ℝ)) = ∑ a ∈ L.insts, (errF a : ℝ) := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (s := L.insts) (f := fun a : Inst V E => (errF a : ℝ))
  rw [hm, hn, h2] at hg
  exact hg

/-- **The per-instance input bound against an arbitrary vertex series**, gathered —
`Level.inputs_le_coef` with `n_a` replaced by `nF a`. -/
theorem Level.inputs_le_verts {c : ℝ} (L : Level V E) (nF errF inF : Inst V E → ℕ)
    (h : ∀ a ∈ L.insts, (inF a : ℝ) ≤ (errF a : ℝ) + c * (nF a : ℝ)) :
    (∑ a ∈ L.insts, (inF a : ℝ)) ≤
      (∑ a ∈ L.insts, (errF a : ℝ)) + c * (∑ a ∈ L.insts, (nF a : ℝ)) := by
  refine le_trans (Finset.sum_le_sum h) (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ## 2. The abstract §3.6 composition at `(n′, m)` -/

/-- **The display with §3.6's raw level data at a free vertex count.**  `errors_levels_poly_coef`
(taking the series `nL/mL/errL/inL` and the decay `nL d·4^d ≤ n′`) and `lemma12_bound_extra`
(turning `|F| ≤ n′`, `n′ ≤ 2m` and the `16m/γ` + `E·n′` rest into the display) composed — the
`n := n′` form of `display_of_callout_poly_coef`, without reference to a call's own `P`. -/
theorem display_of_counts_kids {n' m Fc U SE : ℕ} {γ ε A K : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hγε : 16 ≤ ε * γ) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hnm : (n' : ℝ) ≤ 2 * (m : ℝ)) (hF : (Fc : ℝ) ≤ (n' : ℝ))
    {D : ℕ} {nL mL errL inL : ℕ → ℕ}
    (hn : ∀ i ∈ Finset.range D, (nL i : ℝ) * 4 ^ i ≤ (n' : ℝ))
    (hm : ∀ i ∈ Finset.range D, (mL i : ℝ) ≤ (m : ℝ))
    (herr : ∀ i ∈ Finset.range D, (errL i : ℝ) ≤
      K * ((γ * ((i : ℝ) + 1) ^ 3) ^ 2 * Real.sqrt ((mL i : ℝ) * (nL i : ℝ))) +
        4 * (mL i : ℝ) / (γ * ((i : ℝ) + 1) ^ 3))
    (hin : ∀ i ∈ Finset.range D, (inL i : ℝ) ≤ (errL i : ℝ) +
      A * ((i : ℝ) + 1) ^ 21 * (nL i : ℝ))
    (hU : U ≤ ∑ i ∈ Finset.range D, errL i)
    (hSE : SE ≤ ∑ i ∈ Finset.range D, inL i) :
    (Fc : ℝ) + (U : ℝ) + (SE : ℝ) ≤ ε * (m : ℝ) +
      (Real.sqrt 2 + γ ^ 2 * (80000 * K) + Real.sqrt 2 * (A * ((202 : ℝ) ^ 21 * 2))) *
        Real.sqrt ((m : ℝ) * (n' : ℝ)) := by
  have hrest := errors_levels_poly_coef (n := n') (m := m) hγ hA hK hn hm herr hin
  have hrest' : (U : ℝ) + (SE : ℝ) ≤
      γ ^ 2 * (80000 * K) * Real.sqrt ((m : ℝ) * (n' : ℝ)) + 16 * (m : ℝ) / γ +
        A * ((202 : ℝ) ^ 21 * 2) * (n' : ℝ) := by
    have h1 : (U : ℝ) ≤ (∑ i ∈ Finset.range D, (errL i : ℝ)) := by exact_mod_cast hU
    have h2 : (SE : ℝ) ≤ (∑ i ∈ Finset.range D, (inL i : ℝ)) := by exact_mod_cast hSE
    have h3 : γ ^ 2 * 40000 * K * 2 * Real.sqrt ((m : ℝ) * (n' : ℝ)) =
        γ ^ 2 * (80000 * K) * Real.sqrt ((m : ℝ) * (n' : ℝ)) := by ring
    rw [h3] at hrest
    linarith
  exact lemma12_bound_extra (n := n') (m := m) (Fc := Fc) (U := U) (SE := SE)
    (K := 80000 * K) (E := A * ((202 : ℝ) ^ 21 * 2))
    hγ hε hγε (by positivity) (by positivity) hnm hF hrest'

/-! ## 3. The strategy-level display at the contracted vertex count -/

namespace Strategy

set_option maxHeartbeats 1000000 in
/-- **The strategy's display at `√(|E₀|·n′)`.**  Every call of every level carries `errF`/`inF`
satisfying §3.6's per-instance bounds with the `√` at the call's **contracted** vertex count
`|kidsVerts|`; the root's display follows at `√(|E₀|·n′)` whenever the contracted counts halve
geometrically (`hnK`), `n′ ≤ 2|E₀|` and `|F| ≤ n′`. -/
theorem display_of_strategy_of_calls_kids (P : Finset V) (E₀ : Finset E) (S : Strategy G)
    (hS : Strategy.Wf S)
    {γ ε A K : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hγε : 16 ≤ ε * γ) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hnmK : ((kidsVerts S P E₀).card : ℝ) ≤ 2 * ((S P E₀).2.E₀.card : ℝ))
    (hFkids : (S P E₀).2.F.card ≤ (kidsVerts S P E₀).card)
    (hnK : ∀ d, d ≤ E₀.card →
      ((levelKids S P E₀ hS d : ℕ) : ℝ) * 4 ^ d ≤ ((kidsVerts S P E₀).card : ℝ))
    (errF inF : Inst V E → ℕ)
    (herror : ∀ d, d ≤ E₀.card → ∀ a ∈ (Level.chain P E₀ S hS d).insts,
      (errF a : ℝ) ≤ K * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 *
          Real.sqrt ((a.2.card : ℝ) * ((kidsVerts S a.1 a.2).card : ℝ))) +
        4 * (a.2.card : ℝ) / (γ * ((d : ℝ) + 1) ^ 3))
    (hinF : ∀ d, d ≤ E₀.card → ∀ a ∈ (Level.chain P E₀ S hS d).insts,
      (inF a : ℝ) ≤ (errF a : ℝ) +
        A * ((d : ℝ) + 1) ^ 21 * ((kidsVerts S a.1 a.2).card : ℝ))
    (hUinst : ∀ d, d ≤ E₀.card → ∀ a ∈ (Level.chain P E₀ S hS d).insts,
      ((S a.1 a.2).2.U).card ≤ errF a)
    (hSEinst : ∀ d, d ≤ E₀.card → ∀ a ∈ (Level.chain P E₀ S hS d).insts,
      (∑ i, ((S a.1 a.2).2.kidE i).card) ≤ inF a) :
    ((S P E₀).2.F.card : ℝ) + (((S P E₀).2.U).card : ℝ) +
        ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
      ε * ((S P E₀).2.E₀.card : ℝ) +
        (Real.sqrt 2 + γ ^ 2 * (80000 * K) +
            Real.sqrt 2 * (A * ((202 : ℝ) ^ 21 * 2))) *
          Real.sqrt (((S P E₀).2.E₀.card : ℝ) * ((kidsVerts S P E₀).card : ℝ)) := by
  have hroot : (P, E₀) ∈ (Level.chain P E₀ S hS 0).insts := by
    simp [Level.chain, Level.root]
  refine display_of_counts_kids (n' := (kidsVerts S P E₀).card) (m := (S P E₀).2.E₀.card)
    (Fc := (S P E₀).2.F.card) (U := ((S P E₀).2.U).card)
    (SE := ∑ i, ((S P E₀).2.kidE i).card) hγ hε hγε hA hK hnmK
    (by exact_mod_cast hFkids)
    (D := E₀.card + 1) (nL := levelKids S P E₀ hS)
    (mL := fun d => (Level.chain P E₀ S hS d).edges)
    (errL := fun d => ∑ a ∈ (Level.chain P E₀ S hS d).insts, errF a)
    (inL := fun d => ∑ a ∈ (Level.chain P E₀ S hS d).insts, inF a)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro d hd
    exact hnK d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
  · intro d _
    have h := LevelChain.edges (L := Level.chain P E₀ S hS)
      (LevelChain.chain_step P E₀ S hS) (LevelChain.chain_edges P E₀ S hS) d
    have h' : (Level.chain P E₀ S hS d).edges ≤ (S P E₀).2.E₀.card := by
      calc (Level.chain P E₀ S hS d).edges ≤ E₀.card := h
        _ = (S P E₀).2.E₀.card := by rw [(hS P E₀).2]
    exact_mod_cast h'
  · intro d hd
    rw [Nat.cast_sum, levelKids, Nat.cast_sum]
    exact Level.errors_le_verts (K := K) (t := γ * ((d : ℝ) + 1) ^ 3) hK (by positivity) _
      (fun a => (kidsVerts S a.1 a.2).card) errF
      (fun a ha => herror d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) a ha)
  · intro d hd
    rw [Nat.cast_sum, Nat.cast_sum, levelKids, Nat.cast_sum]
    exact Level.inputs_le_verts (Level.chain P E₀ S hS d) (fun a => (kidsVerts S a.1 a.2).card)
      errF inF (fun a ha => hinF d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) a ha)
  · have hU0 : ((S P E₀).2.U).card ≤ errF (P, E₀) := hUinst 0 (Nat.zero_le _) (P, E₀) hroot
    have h0 : (∑ a ∈ (Level.chain P E₀ S hS 0).insts, errF a) = errF (P, E₀) := by
      simp [Level.chain, Level.root]
    have hle := Finset.single_le_sum
      (f := fun d => ∑ a ∈ (Level.chain P E₀ S hS d).insts, errF a)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos E₀.card))
    calc ((S P E₀).2.U).card ≤ errF (P, E₀) := hU0
      _ = ∑ a ∈ (Level.chain P E₀ S hS 0).insts, errF a := h0.symm
      _ ≤ ∑ d ∈ Finset.range (E₀.card + 1),
            ∑ a ∈ (Level.chain P E₀ S hS d).insts, errF a := hle
  · have hSE0 : (∑ i, ((S P E₀).2.kidE i).card) ≤ inF (P, E₀) :=
      hSEinst 0 (Nat.zero_le _) (P, E₀) hroot
    have h0 : (∑ a ∈ (Level.chain P E₀ S hS 0).insts, inF a) = inF (P, E₀) := by
      simp [Level.chain, Level.root]
    have hle := Finset.single_le_sum
      (f := fun d => ∑ a ∈ (Level.chain P E₀ S hS d).insts, inF a)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos E₀.card))
    calc (∑ i, ((S P E₀).2.kidE i).card) ≤ inF (P, E₀) := hSE0
      _ = ∑ a ∈ (Level.chain P E₀ S hS 0).insts, inF a := h0.symm
      _ ≤ ∑ d ∈ Finset.range (E₀.card + 1),
            ∑ a ∈ (Level.chain P E₀ S hS d).insts, inF a := hle

set_option maxHeartbeats 1000000 in
/-- **The display from the paper's p. 24 count at `n := n′`.**  The §4 reading of the child-input
count: per call of level `d`, `Σ|Eᵢ| ≤ |U| + 2t_d²(n′_a − 1) + t_d((n′_a − 1) + (8t_d³)²n′_a)`
in natural-number subtraction, `n′_a = |kidsVerts|`; `input_poly_of_nat` converts it into the
degree-`21` account at `n′_a`, and the display follows at `√(|E₀|·n′)` with the paper's constant
`√2 + γ²·800000 + √2(2γ²+γ+64γ⁷)·202²¹·2`. -/
theorem display_of_strategy_kids_of_counts (P : Finset V) (E₀ : Finset E) (S : Strategy G)
    (hS : Strategy.Wf S)
    {γ ε : ℝ} (hγ1 : 1 ≤ γ) (hε : 0 < ε) (hγε : 16 ≤ ε * γ)
    (hnmK : ((kidsVerts S P E₀).card : ℝ) ≤ 2 * ((S P E₀).2.E₀.card : ℝ))
    (hFkids : (S P E₀).2.F.card ≤ (kidsVerts S P E₀).card)
    (hnK : ∀ d, d ≤ E₀.card →
      ((levelKids S P E₀ hS d : ℕ) : ℝ) * 4 ^ d ≤ ((kidsVerts S P E₀).card : ℝ))
    (herrU : ∀ d, d ≤ E₀.card → ∀ a ∈ (Level.chain P E₀ S hS d).insts,
      (((S a.1 a.2).2.U).card : ℝ) ≤
        10 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 *
          Real.sqrt ((a.2.card : ℝ) * ((kidsVerts S a.1 a.2).card : ℝ))) +
          4 * (a.2.card : ℝ) / (γ * ((d : ℝ) + 1) ^ 3))
    (hrounds : ∀ d, d ≤ E₀.card → ∀ a ∈ (Level.chain P E₀ S hS d).insts,
      ((∑ i, ((S a.1 a.2).2.kidE i).card : ℕ) : ℝ) ≤
        (((S a.1 a.2).2.U).card : ℝ) +
          2 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 *
            (((kidsVerts S a.1 a.2).card - 1 : ℕ) : ℝ)) +
            (γ * ((d : ℝ) + 1) ^ 3) *
              ((((kidsVerts S a.1 a.2).card - 1 : ℕ) : ℝ) +
                (8 * (γ * ((d : ℝ) + 1) ^ 3) ^ 3) ^ 2 *
                  ((kidsVerts S a.1 a.2).card : ℝ))) :
    ((S P E₀).2.F.card : ℝ) + (((S P E₀).2.U).card : ℝ) +
        ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
      ε * ((S P E₀).2.E₀.card : ℝ) +
        (Real.sqrt 2 + γ ^ 2 * 800000 +
            Real.sqrt 2 * ((2 * γ ^ 2 + γ + 64 * γ ^ 7) * ((202 : ℝ) ^ 21 * 2))) *
          Real.sqrt (((S P E₀).2.E₀.card : ℝ) * ((kidsVerts S P E₀).card : ℝ)) := by
  have hγ0 : (0 : ℝ) < γ := by linarith
  have hA : (0 : ℝ) ≤ 2 * γ ^ 2 + γ + 64 * γ ^ 7 := by
    have h0 : (0 : ℝ) ≤ γ := le_of_lt hγ0
    have h2 : (0 : ℝ) ≤ γ ^ 2 := pow_nonneg h0 2
    have h7 : (0 : ℝ) ≤ γ ^ 7 := pow_nonneg h0 7
    linarith
  have hinF : ∀ d, d ≤ E₀.card → ∀ a ∈ (Level.chain P E₀ S hS d).insts,
      ((∑ i, ((S a.1 a.2).2.kidE i).card : ℕ) : ℝ) ≤
        (((S a.1 a.2).2.U).card : ℝ) +
          (2 * γ ^ 2 + γ + 64 * γ ^ 7) * ((d : ℝ) + 1) ^ 21 *
            ((kidsVerts S a.1 a.2).card : ℝ) := by
    intro d hd a ha
    have h := hrounds d hd a ha
    have hstep := input_poly_of_nat (γ := γ) (B := (d : ℝ) + 1)
      (u := (((kidsVerts S a.1 a.2).card - 1 : ℕ) : ℝ))
      (n := ((kidsVerts S a.1 a.2).card : ℝ))
      hγ1 (by linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d])
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by
        have hcd : (((kidsVerts S a.1 a.2).card - 1 : ℕ) : ℝ) ≤
            ((kidsVerts S a.1 a.2).card : ℝ) :=
          Nat.cast_le.mpr (Nat.sub_le (kidsVerts S a.1 a.2).card 1)
        exact hcd)
    linarith
  have key := display_of_strategy_of_calls_kids P E₀ S hS
    (γ := γ) (ε := ε) (A := 2 * γ ^ 2 + γ + 64 * γ ^ 7) (K := 10)
    hγ0 hε hγε hA (by norm_num) hnmK hFkids hnK
    (fun a => ((S a.1 a.2).2.U).card)
    (fun a => ∑ i, ((S a.1 a.2).2.kidE i).card)
    herrU hinF (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _)
  rw [show γ ^ 2 * (80000 * (10 : ℝ)) = γ ^ 2 * 800000 by norm_num] at key
  exact key

end Strategy

/-! ## 4. §3.5's U-count at an arbitrary vertex count -/

section TableOnKids

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ} {P : Finset V} {E₀ : Finset E}

/-- **§3.5's bound at an arbitrary vertex count `n`.**  Identical to
`card_U_le_number_bound_of_tableOn`, but `hlost` is stated at a free `n ≥ 0` instead of `|P|` —
the §4 reading takes `n := n′ = |callVerts|`.  (`_of_queriesOn` was already `n`-parametric; this is
its table-history front end.) -/
theorem card_U_le_number_bound_of_tableOn_n (D : CallOut.RoundData G P E₀ ι t)
    (B : Fin t → Fin t → Finset E) (k : ℕ) [Nonempty E] (hk : 1 ≤ k)
    (hadm : ∀ (i j : Fin t) (v : V), ∃ e ∈ Bv G v (B i j), e ∉ D.F)
    (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (spokeTable (G := G) B (fun x => x ∉ D.F) k b i)
      (forestUpTo D (b, i)) ≃
        Fin (Fintype.card (Ground G (spokeTable (G := G) B (fun x => x ∉ D.F) k b i)
          (forestUpTo D (b, i)))))
    (c : ∀ r : Fin t × Fin t, {e : E // e ∈ E₀ ∧ slot e = r} → Pref)
    (hc : ∀ r, c r ∈ geomFamilyOn (G := G)
      (historyOfTable D B (fun x => x ∉ D.F) k) slot E₀ (fun b i => eN b i) r)
    (ht : 2 ≤ t)
    (h : ∀ e ∈ E₀, ¬ supported G D.F e →
      (historyOfTable D B (fun x => x ∉ D.F) k).errOf (estOfOn E₀ slot c) e (slot e))
    {n : ℝ} (hn : 0 ≤ n)
    (hlost : ((historyOfTable D B (fun x => x ∉ D.F) k).lostOn E₀ slot : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * n) +
        2 * (E₀.card : ℝ) / (t : ℝ))
    (hagree : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ slot e = r}),
      x ∈ sampleSetsOn E₀ ht slot
        (geomFamilyOn (G := G) (historyOfTable D B (fun x => x ∉ D.F) k) slot E₀
          (fun b i => eN b i)) r →
      c (slot x.1) ⟨x.1, x.2.1, rfl⟩ =
        (historyOfTable D B (fun x => x ∉ D.F) k).pref x.1 r.1 r.2) :
    ((D.toCall.U).card : ℝ) ≤ 10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * n) +
      4 * (E₀.card : ℝ) / (t : ℝ) := by
  set H := historyOfTable D B (fun x => x ∉ D.F) k with hH
  set A := geomFamilyOn (G := G) H slot E₀ (fun b i => eN b i) with hA
  have htr : ∀ r : Fin t × Fin t,
      (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => H.pref x.1 (slot x.1).1 (slot x.1).2) ∈ A r :=
    truth_of_history_slotOn (G := G) H E₀
      (historyOfRoundData_consistent D (spokeTable (G := G) B (fun x => x ∉ D.F) k))
      (isForest_historyOfRoundData D (spokeTable (G := G) B (fun x => x ∉ D.F) k))
      (hFsp_historyOfTable D B k hk hadm) slot (fun b i => eN b i)
  have hest : ∀ r : Fin t × Fin t,
      (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => estOfOn E₀ slot c x.1) ∈ A r :=
    est_of_choiceOn (G := G) H slot E₀ (fun b i => eN b i) c hc
  have hagree' : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ slot e = r}),
      x ∈ sampleSetsOn E₀ ht slot A r →
        estOfOn E₀ slot c x.1 = H.pref x.1 (slot x.1).1 (slot x.1).2 := by
    intro r x hx
    obtain ⟨e', hE, he⟩ := x
    rw [estOfOn_of_mem E₀ slot c hE]
    cases he
    exact hagree (slot e') ⟨e', hE, rfl⟩ hx
  have hmain := CallOut.RoundData.card_U_le_number_bound_of_queriesOn (D := D) H
    (estOfOn E₀ slot c) slot ht (Nat.cast_nonneg _) hn le_rfl A htr hest
    hagree' h hlost
  rw [congrArg Finset.card (CallOut.RoundData.toCall_U_eq D)]
  exact hmain

end TableOnKids

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **The per-call §3.5 count at an arbitrary vertex count** — `EvidenceOn` plus a budget stated at
`√(|E₀|·n)`.  With `n := |callVerts|` this is the `herrU` premise of §4's kids display. -/
theorem EvidenceOn.card_U_le_number_bound_at {R : DriverCall G P E₀ t} (Ev : EvidenceOn R)
    (ht : 2 ≤ t) {n : ℝ} (hn : 0 ≤ n)
    (hlost : (R.history.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * n) +
        2 * (E₀.card : ℝ) / (t : ℝ))
    (agree : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ R.sched e = r}),
      x ∈ sampleSetsOn E₀ ht R.sched (geomFamilyOn (G := G) R.history R.sched E₀ R.eN) r →
      Ev.c (R.sched x.1) ⟨x.1, x.2.1, rfl⟩ = R.history.pref x.1 r.1 r.2) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * n) +
        4 * (E₀.card : ℝ) / (t : ℝ) := by
  have hadm : ∀ (i j : Fin t) (v : V), ∃ e ∈ Bv G v (R.B i j), e ∉ R.roundData.F := by
    intro i j v
    obtain ⟨e, he, hne⟩ := R.hsupply i j v
    exact ⟨e, he, by rw [roundData_F]; exact hne⟩
  exact card_U_le_number_bound_of_tableOn_n R.roundData R.B R.quota R.hquota hadm R.sched R.eN
    Ev.c Ev.hc ht Ev.edge_ok hn hlost agree

/-- **The per-call §3.5 count at the contracted vertex count** — `card_U_le_number_bound_at` at
`n := |callVerts|`. -/
theorem EvidenceOn.card_U_le_number_bound_kids {R : DriverCall G P E₀ t} (Ev : EvidenceOn R)
    (ht : 2 ≤ t)
    (hlostKids : (R.history.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
        Real.sqrt ((E₀.card : ℝ) * ((R.roundData.toCall.callVerts).card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ))
    (agree : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ R.sched e = r}),
      x ∈ sampleSetsOn E₀ ht R.sched (geomFamilyOn (G := G) R.history R.sched E₀ R.eN) r →
      Ev.c (R.sched x.1) ⟨x.1, x.2.1, rfl⟩ = R.history.pref x.1 r.1 r.2) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * ((R.roundData.toCall.callVerts).card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  Ev.card_U_le_number_bound_at ht (Nat.cast_nonneg _) hlostKids agree

end DriverCall

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **The lite call's §3.5 count at an arbitrary vertex count** — `DriverLite.EvidenceOn` plus a
budget stated at `√(|E₀|·n)`. -/
theorem EvidenceOn.card_U_le_number_bound_at {R : DriverLite G P E₀ t} (Ev : EvidenceOn R)
    (hadm : ∀ (i j : Fin t) (v : V), ∃ e ∈ Bv G v (R.B i j), e ∉ R.roundData.F)
    (ht : 2 ≤ t) {n : ℝ} (hn : 0 ≤ n)
    (hlost : (R.history.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * n) +
        2 * (E₀.card : ℝ) / (t : ℝ))
    (agree : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ R.sched e = r}),
      x ∈ sampleSetsOn E₀ ht R.sched (geomFamilyOn (G := G) R.history R.sched E₀ R.eN) r →
      Ev.c (R.sched x.1) ⟨x.1, x.2.1, rfl⟩ = R.history.pref x.1 r.1 r.2) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * n) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_tableOn_n (D := R.roundData) (B := R.B) (k := R.quota) R.hquota hadm
    R.sched R.eN Ev.c Ev.hc ht Ev.edge_ok hn hlost agree

/-- **The lite call's §3.5 count at its contracted vertex count** — the `_at` form at
`n := |callVerts|`, i.e. the `herrU` premise of §4's kids display for lite calls. -/
theorem EvidenceOn.card_U_le_number_bound_kids {R : DriverLite G P E₀ t} (Ev : EvidenceOn R)
    (hadm : ∀ (i j : Fin t) (v : V), ∃ e ∈ Bv G v (R.B i j), e ∉ R.roundData.F)
    (ht : 2 ≤ t)
    (hlostKids : (R.history.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
        Real.sqrt ((E₀.card : ℝ) * ((R.roundData.toCall.callVerts).card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ))
    (agree : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ R.sched e = r}),
      x ∈ sampleSetsOn E₀ ht R.sched (geomFamilyOn (G := G) R.history R.sched E₀ R.eN) r →
      Ev.c (R.sched x.1) ⟨x.1, x.2.1, rfl⟩ = R.history.pref x.1 r.1 r.2) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * ((R.roundData.toCall.callVerts).card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  Ev.card_U_le_number_bound_at hadm ht (Nat.cast_nonneg _) hlostKids agree

end DriverLite

end DLMST
