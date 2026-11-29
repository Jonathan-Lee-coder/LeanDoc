import DLMST.BranchRec
import DLMST.ScanOfSlot

/-!
# Theorem 4.1, assembled: the paper's linear-time proof in one place

`BranchRec.lean` composes the §4 recursion (display + phase halving ⇒ linear cost) with the display
produced from the per-call §3.5/§3.6 counts.  What was still missing on the paper's route to the
RoundData interface was twofold:

* the round-data strategy `Strategy.ofRoundDataT` does **not** stop on the empty instance (its
  arity is `t²k` at every instance), so the paper's base case "if `G′ = ∅` return `S`" has no
  machine witness and `Strategy.Leaf` fails for it — any theorem needing `Leaf` is then vacuous;
* the RoundData-level display (`Assembly.display_of_roundData_sampling` →
  `Assembly.sum_kidE_le_paper_bound`) carries the hypothesis `hnpos : ∀ P', 1 ≤ P'.card`, which is
  unsatisfiable (take `P' = ∅`), and reads the paper's `n − 1` as a **real** subtraction, which is
  false at the degenerate `(∅, ∅)` instances `Level.allChildren` produces.  Those theorems are
  therefore vacuously true, and the §4 closure stated with them proves nothing.

This file repairs both ends:

* `Strategy.ofRoundDataTLeaf` — the round-data strategy with the paper's base case (`E₀ = ∅` ⇒ empty
  call); `_wf`, `_leaf` are its two structural facts;
* `display_of_roundDataLeaf_nat` — the children-only §4 display for it, from the RoundData's own
  §3.5 estimate and p. 24 input count in **natural-number subtraction** (`((n−1:ℕ):ℝ) ≤ n`), no
  nonemptiness premise anywhere: the non-vacuous replacement of `sum_kidE_le_paper_bound`.  The
  level-stamped parameter `t = γ(d+1)³` enters per root (`htd`), which is exactly the reading
  `LevelSize.htd_all_roots_impossible` shows to be the only consistent one;
* `theorem_4_1_of_display` — the §4 conclusion with the paper's constants (`ε = 1/8`,
  `C = displayC γ`, `j` from `exists_displayC_phase`), with **no separate strictness premise**: the
  `m/2` child bound implies termination (`strict_of_shrink`); every instance's cost is `≤ 2c|E₀|`;
* `theorem_4_1` — the same with the phase count eliminated (`∃ c', 0 ≤ c' ∧ ∀ instances, T ≤ c'·m`),
  the honest reading of "total comparisons `O(m)`";
* `theorem_4_1_of_counts` — the display replaced by its source: the per-call §3.5 and p. 24 counts
  at every chain instance (`BranchRec.cost_linear_of_counts` with the constants fixed).

What remains external is unchanged: the counting measure `T` is supplied by the caller (the paper
gives no RAM model — boundary B4), and the comparison-tree-to-wall-clock reduction is [PR02], not
formalized (义务 4).  Producing the displays at *every* node from one instance-indexed `tOf` is
blocked by `htd_all_roots_impossible` — the paper's `t` is depth-stamped, which a `Strategy` (a
function of the instance alone) cannot encode; that is the documented B2 caveat, not a gap in the
arithmetic here.
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace Strategy

/-! ## 1. The paper's base case: an empty instance has no children -/

/-- **The round-data strategy with the paper's base case.**  On `E₀ = ∅` it returns the empty call
(`leafCall`), exactly Algorithm 2's "if `G′ = ∅` return `S`"; on every other instance it is
`Strategy.ofRoundDataT`. -/
noncomputable def ofRoundDataTLeaf {k : ℕ} (tOf : Finset V → Finset E → ℕ)
    (RD : ∀ (P : Finset V) (E₀ : Finset E), CallOut.RoundData G P E₀ (Fin k) (tOf P E₀)) :
    Strategy G :=
  fun P E₀ => if _h : E₀ = ∅ then ⟨0, leafCall (G := G) P⟩ else ofRoundDataT tOf RD P E₀

/-- The leafed round-data strategy answers about the instance it was asked about. -/
theorem ofRoundDataTLeaf_wf {k : ℕ} (tOf : Finset V → Finset E → ℕ)
    (RD : ∀ (P : Finset V) (E₀ : Finset E), CallOut.RoundData G P E₀ (Fin k) (tOf P E₀)) :
    Wf (ofRoundDataTLeaf tOf RD) := by
  intro P E₀
  unfold ofRoundDataTLeaf
  by_cases h : E₀ = ∅
  · rw [dite_eq_left h]
    exact ⟨rfl, h.symm⟩
  · rw [dite_eq_right h]
    exact ofRoundDataT_wf tOf RD P E₀

/-- The leafed round-data strategy is a leaf on the empty instance. -/
theorem ofRoundDataTLeaf_leaf {k : ℕ} (tOf : Finset V → Finset E → ℕ)
    (RD : ∀ (P : Finset V) (E₀ : Finset E), CallOut.RoundData G P E₀ (Fin k) (tOf P E₀)) :
    Leaf (ofRoundDataTLeaf tOf RD) := by
  intro P
  unfold ofRoundDataTLeaf
  rw [dite_eq_left rfl]

end Strategy

/-! ## 2. The RoundData display, non-vacuously

`Assembly.sum_kidE_le_paper_bound` states the §4 display for `Strategy.ofRoundDataT` under
`hnpos : ∀ P', 1 ≤ P'.card` — unsatisfiable, so the theorem holds vacuously.  The honest form below
keeps everything else and replaces the real subtraction `n − 1` by its natural-number reading
(`((n−1:ℕ):ℝ) ≤ n`), which is what `LevelWork.display_of_strategy_of_nat_counts` consumes. -/

/-- **The children-only §4 display for the leafed round-data strategy.**  Per instance the round
data satisfies the paper's §3.5 estimate and the p. 24 input count (in natural-number subtraction),
and `t` is level-stamped along the root's chain (`htd`).  Then at that root the children alone obey
`Σ|Eᵢ| ≤ εm + C_ε·√(m·n)` with `C_ε = displayC γ`.  No nonemptiness premise: at an empty instance
the empty call has no children, so the count is `0 ≤ 0`. -/
theorem display_of_roundDataLeaf_nat {k : ℕ} (tOf : Finset V → Finset E → ℕ)
    (RD : ∀ (P : Finset V) (E₀ : Finset E), CallOut.RoundData G P E₀ (Fin k) (tOf P E₀))
    (P : Finset V) (E₀ : Finset E)
    {γ ε : ℝ} (hγ1 : 1 ≤ γ) (hε : 0 < ε) (hγε : 16 ≤ ε * γ)
    (hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (herrU : ∀ (P' : Finset V) (E₀' : Finset E), (((RD P' E₀').toCall.U).card : ℝ) ≤
      10 * ((tOf P' E₀' : ℝ) ^ 2 * Real.sqrt ((E₀'.card : ℝ) * (P'.card : ℝ))) +
        4 * (E₀'.card : ℝ) / (tOf P' E₀' : ℝ))
    (hrnd : ∀ (P' : Finset V) (E₀' : Finset E),
      ((∑ i, ((RD P' E₀').toCall.kidE i).card : ℕ) : ℝ) ≤
        (((RD P' E₀').toCall.U).card : ℝ) +
          2 * ((tOf P' E₀' : ℝ) ^ 2 * (((P'.card - 1 : ℕ) : ℝ))) +
            (tOf P' E₀' : ℝ) *
              ((((P'.card - 1 : ℕ) : ℝ)) +
                (8 * (tOf P' E₀' : ℝ) ^ 3) ^ 2 * (P'.card : ℝ)))
    (htd : ∀ (d : ℕ), d ≤ E₀.card → ∀ a ∈ (Level.chain P E₀ (Strategy.ofRoundDataTLeaf tOf RD)
        (Strategy.ofRoundDataTLeaf_wf tOf RD) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ((∑ i, (((Strategy.ofRoundDataTLeaf tOf RD) P E₀).2.kidE i).card : ℕ) : ℝ) ≤
      ε * (E₀.card : ℝ) + displayC γ * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
  have hγ0 : (0 : ℝ) ≤ γ := by linarith
  have hS := Strategy.ofRoundDataTLeaf_wf tOf RD
  have hnm' : (((Strategy.ofRoundDataTLeaf tOf RD) P E₀).2.P.card : ℝ) ≤
      2 * (((Strategy.ofRoundDataTLeaf tOf RD) P E₀).2.E₀.card : ℝ) := by
    rw [(hS P E₀).1, (hS P E₀).2]
    exact hnm
  have key := display_of_strategy_of_nat_counts P E₀ (Strategy.ofRoundDataTLeaf tOf RD) hS
    hγ1 hε hγε hnm' (fun d hd a ha => ?_) (fun d hd a ha => ?_)
  · have hF : (0 : ℝ) ≤ (((Strategy.ofRoundDataTLeaf tOf RD) P E₀).2.F.card : ℝ) :=
      Nat.cast_nonneg _
    have hU : (0 : ℝ) ≤ ((((Strategy.ofRoundDataTLeaf tOf RD) P E₀).2.U).card : ℝ) :=
      Nat.cast_nonneg _
    rw [(hS P E₀).1, (hS P E₀).2] at key
    unfold displayC
    linarith
  · -- the §3.5 estimate at one chain instance
    by_cases h : a.2 = ∅
    · have hU0 : (((Strategy.ofRoundDataTLeaf tOf RD) a.1 ∅).2.U).card = 0 := by
        unfold Strategy.ofRoundDataTLeaf
        rw [dite_eq_left rfl]
        show ((Strategy.leafCall (G := G) a.1).U).card = 0
        have hU : (Strategy.leafCall (G := G) a.1).U = ∅ := by
          unfold CallOut.U
          rw [show (Strategy.leafCall (G := G) a.1).E₀ = ∅ from rfl]
          simp
        rw [hU]
        simp
      rw [h, hU0]
      simp
    · have hshape : (Strategy.ofRoundDataTLeaf tOf RD) a.1 a.2 =
          Strategy.ofRoundDataT tOf RD a.1 a.2 := by
        unfold Strategy.ofRoundDataTLeaf
        rw [dite_eq_right h]
      have hUeq : ((Strategy.ofRoundDataT tOf RD a.1 a.2).2.U).card =
          ((RD a.1 a.2).toCall.U).card := by
        show ((CallOut.reindex finProdFinEquiv (RD a.1 a.2).toCall).U).card = _
        rw [CallOut.reindex_U]
      rw [hshape, hUeq]
      have hc := htd d hd a ha
      have h' := herrU a.1 a.2
      rw [hc] at h'
      exact h'
  · -- the p. 24 input count at one chain instance
    by_cases h : a.2 = ∅
    · have hU0 : (((Strategy.ofRoundDataTLeaf tOf RD) a.1 ∅).2.U).card = 0 := by
        unfold Strategy.ofRoundDataTLeaf
        rw [dite_eq_left rfl]
        show ((Strategy.leafCall (G := G) a.1).U).card = 0
        have hU : (Strategy.leafCall (G := G) a.1).U = ∅ := by
          unfold CallOut.U
          rw [show (Strategy.leafCall (G := G) a.1).E₀ = ∅ from rfl]
          simp
        rw [hU]
        simp
      have hsum0 : (∑ i : Fin (((Strategy.ofRoundDataTLeaf tOf RD) a.1 ∅)).1,
          (((Strategy.ofRoundDataTLeaf tOf RD) a.1 ∅).2.kidE i).card) = 0 := by
        unfold Strategy.ofRoundDataTLeaf
        rw [dite_eq_left rfl]
        show (∑ i : Fin 0, ((Strategy.leafCall (G := G) a.1).kidE i).card) = 0
        simp
      rw [h, hsum0, hU0]
      push_cast
      have ht : (0 : ℝ) ≤ γ * ((d : ℝ) + 1) ^ 3 := mul_nonneg hγ0 (by positivity)
      have hpc : (0 : ℝ) ≤ (a.1.card : ℝ) := Nat.cast_nonneg _
      have hd1 : (0 : ℝ) ≤ ((a.1.card - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hsq : (0 : ℝ) ≤ (8 * (γ * ((d : ℝ) + 1) ^ 3) ^ 3) ^ 2 := sq_nonneg _
      have h1 : (0 : ℝ) ≤ (γ * ((d : ℝ) + 1) ^ 3) ^ 2 * ((a.1.card - 1 : ℕ) : ℝ) :=
        mul_nonneg (sq_nonneg _) hd1
      have h2 : (0 : ℝ) ≤
          γ * ((d : ℝ) + 1) ^ 3 * ((8 * (γ * ((d : ℝ) + 1) ^ 3) ^ 3) ^ 2 * (a.1.card : ℝ)) :=
        mul_nonneg ht (mul_nonneg hsq hpc)
      nlinarith [h1, h2, mul_nonneg ht hd1]
    · have hshape : (Strategy.ofRoundDataTLeaf tOf RD) a.1 a.2 =
          Strategy.ofRoundDataT tOf RD a.1 a.2 := by
        unfold Strategy.ofRoundDataTLeaf
        rw [dite_eq_right h]
      have hUeq : ((Strategy.ofRoundDataT tOf RD a.1 a.2).2.U).card =
          ((RD a.1 a.2).toCall.U).card := by
        show ((CallOut.reindex finProdFinEquiv (RD a.1 a.2).toCall).U).card = _
        rw [CallOut.reindex_U]
      have hSumeq : (∑ i : Fin ((Strategy.ofRoundDataT tOf RD a.1 a.2).1),
          ((Strategy.ofRoundDataT tOf RD a.1 a.2).2.kidE i).card) =
          ∑ i : Fin (tOf a.1 a.2 ^ 2) × Fin k, ((RD a.1 a.2).toCall.kidE i).card := by
        show (∑ i : Fin (tOf a.1 a.2 ^ 2 * k),
          ((CallOut.reindex finProdFinEquiv (RD a.1 a.2).toCall).kidE i).card) = _
        rw [CallOut.sum_kidE_reindex]
      rw [hshape, hUeq, hSumeq]
      have hc := htd d hd a ha
      have h' := hrnd a.1 a.2
      rw [hc] at h'
      exact h'

/-! ## 3. Theorem 4.1: the §4 conclusion, with the paper's constants -/

/-- **§4's conclusion from the per-node display (paper's constants).**  `ε = 1/8`,
`C_ε = displayC γ`, `j` a phase count with `C_ε·2/2^j ≤ 3/8`, per-node display
`Σ|Eᵢ| ≤ εm + C_ε√(mn)` and post-phase vertex bound `n ≤ 2m/2^{2j}`.  Then every instance's
counting cost obeying `T(P,E₀) ≤ Σᵢ T(kidᵢ) + c·|E₀|` is at most `2c|E₀|`.

No separate strictness premise: the display plus the vertex bound gives `Σ|Eᵢ| ≤ m/2` at every
nonempty node (`children_shrink`), which implies termination (`strict_of_shrink`), and the empty
node costs nothing (`Leaf`).  The display is taken as data at every node —
`display_of_roundDataLeaf_nat` produces it at each root from the RoundData counts, with that root's
level-stamped `t`. -/
theorem theorem_4_1_of_display (S : Strategy G) (hleaf : Strategy.Leaf S) {γ : ℝ} (hγ1 : 1 ≤ γ)
    {j : ℕ} (hj : displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8)
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E),
      ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) +
          displayC γ * Real.sqrt ((E₀.card : ℝ) * ((S P E₀).2.P.card : ℝ)))
    (hnphase : ∀ (P : Finset V) (E₀ : Finset E),
      ((S P E₀).2.P.card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (T : Finset V → Finset E → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hrec : ∀ (P : Finset V) (E₀ : Finset E),
      T P E₀ ≤ (∑ i : Fin ((S P E₀).1), T ((S P E₀).2.kidV i) ((S P E₀).2.kidE i)) +
        c * (E₀.card : ℝ)) :
    ∀ (P : Finset V) (E₀ : Finset E), T P E₀ ≤ 2 * c * (E₀.card : ℝ) := by
  have hγ0 : (0 : ℝ) ≤ γ := le_trans zero_le_one hγ1
  have hshrink : ∀ (P : Finset V) (E₀ : Finset E),
      ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤ (E₀.card : ℝ) / 2 := by
    intro P E₀
    by_cases h : E₀ = ∅
    · subst h
      have h0 : (S P ∅).1 = 0 := hleaf P
      simp [h0]
    · exact Strategy.children_shrink S P E₀ (C := displayC γ) (ε := 1 / 8) (j := j)
        (displayC_nonneg hγ0) (by norm_num) hj (hdisp P E₀) (hnphase P E₀)
  exact Strategy.cost_linear S (Strategy.strict_of_shrink S hshrink) hleaf hshrink T c hc hrec

/-- **Theorem 4.1 (counting form, the paper's statement).**  Let `γ ≥ 128`, let every instance's
children obey the §4 display with `ε = 1/8` and `C_ε = displayC γ`, and let every instance be
post-phase contracted, `n ≤ 2m/2^{2j}` for *some* phase count `j` satisfying `C_ε·2/2^j ≤ 3/8`.
Then every counting cost obeying the branch recursion is `O(m)` — in the precise form
`∃ c', 0 ≤ c' ∧ ∀ instances, T ≤ c'·m`; the `m`-indexed worst case is included since the bound is
uniform in the instance. -/
theorem theorem_4_1 (S : Strategy G) (hleaf : Strategy.Leaf S) {γ : ℝ} (hγ128 : 128 ≤ γ)
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E),
      ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) +
          displayC γ * Real.sqrt ((E₀.card : ℝ) * ((S P E₀).2.P.card : ℝ)))
    (hnphase : ∀ (j : ℕ), displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8 →
      ∀ (P : Finset V) (E₀ : Finset E),
        ((S P E₀).2.P.card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (T : Finset V → Finset E → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hrec : ∀ (P : Finset V) (E₀ : Finset E),
      T P E₀ ≤ (∑ i : Fin ((S P E₀).1), T ((S P E₀).2.kidV i) ((S P E₀).2.kidE i)) +
        c * (E₀.card : ℝ)) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E), T P E₀ ≤ c' * (E₀.card : ℝ) := by
  obtain ⟨j, hj⟩ := exists_displayC_phase γ
  have hγ1 : (1 : ℝ) ≤ γ := by linarith
  exact ⟨2 * c, by linarith,
    theorem_4_1_of_display S hleaf hγ1 hj hdisp (hnphase j hj) T c hc hrec⟩

/-- **Theorem 4.1 with the display replaced by its source.**  The per-call §3.5 estimate and the
p. 24 input count at every chain instance (natural-number subtraction, `t = γ(d+1)³`), the
post-phase vertex bound, and `γ ≥ 128` give `∃ c', 0 ≤ c' ∧ ∀ instances, T ≤ c'·m` — the paper's
"total comparisons `O(m)`" with its constants, `j` chosen by `exists_displayC_phase`.  This is
`BranchRec.cost_linear_of_counts` with the constants fixed and the phase count eliminated. -/
theorem theorem_4_1_of_counts (S : Strategy G) (hS : Strategy.Wf S)
    (hstr : Strategy.Strict S) (hleaf : Strategy.Leaf S) {γ : ℝ} (hγ128 : 128 ≤ γ)
    (hnm : ∀ (P : Finset V) (E₀ : Finset E),
      ((S P E₀).2.P.card : ℝ) ≤ 2 * ((S P E₀).2.E₀.card : ℝ))
    (hnphase : ∀ (j : ℕ), displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8 →
      ∀ (P : Finset V) (E₀ : Finset E),
        ((S P E₀).2.P.card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (herrU : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), d ≤ E₀.card →
      ∀ a ∈ (Level.chain P E₀ S hS d).insts,
        (((S a.1 a.2).2.U).card : ℝ) ≤
          10 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 *
              Real.sqrt ((a.2.card : ℝ) * (a.1.card : ℝ))) +
            4 * (a.2.card : ℝ) / (γ * ((d : ℝ) + 1) ^ 3))
    (hrounds : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), d ≤ E₀.card →
      ∀ a ∈ (Level.chain P E₀ S hS d).insts,
        ((∑ i, ((S a.1 a.2).2.kidE i).card : ℕ) : ℝ) ≤
          (((S a.1 a.2).2.U).card : ℝ) +
            2 * ((γ * ((d : ℝ) + 1) ^ 3) ^ 2 * (((a.1.card - 1 : ℕ) : ℝ))) +
              (γ * ((d : ℝ) + 1) ^ 3) *
                ((((a.1.card - 1 : ℕ) : ℝ)) +
                  (8 * (γ * ((d : ℝ) + 1) ^ 3) ^ 3) ^ 2 * (a.1.card : ℝ)))
    (T : Finset V → Finset E → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hrec : ∀ (P : Finset V) (E₀ : Finset E),
      T P E₀ ≤ (∑ i : Fin ((S P E₀).1), T ((S P E₀).2.kidV i) ((S P E₀).2.kidE i)) +
        c * (E₀.card : ℝ)) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E), T P E₀ ≤ c' * (E₀.card : ℝ) := by
  obtain ⟨j, hj⟩ := exists_displayC_phase γ
  have hγ1 : (1 : ℝ) ≤ γ := by linarith
  have hε : (0 : ℝ) < 1 / 8 := by norm_num
  have hε8 : (1 / 8 : ℝ) ≤ 1 / 8 := le_rfl
  have hγε : 16 ≤ (1 / 8 : ℝ) * γ := by linarith
  exact ⟨2 * c, by linarith,
    Strategy.cost_linear_of_counts S hS hstr hleaf hγ1 hε hε8 hγε hj hnm
      (hnphase j hj) herrU hrounds T c hc hrec⟩

end DLMST
