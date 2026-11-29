import DLMST.Theorem41

/-!
# The counting measure `T`, defined and executable

`Theorem41.theorem_4_1` takes its counting cost `T : Finset V → Finset E → ℝ` as a parameter, with
the branch recursion `hrec : T ≤ Σ T(kidᵢ) + c·|E₀|` an input.  This file closes that gap on the
paper's route: it *defines* the cost functional by structural recursion on the remaining depth and
applies Theorem 4.1 to it, with no recursion hypothesis left as an assumption.

* `costFN S k D` — fuel-bounded cost functional: at depth `0` it is `0`; at depth `D+1` it is
  `k·|E₀| + Σᵢ costFN S k D (kidᵢ)`.  `k` is the model's per-edge-per-call comparison constant; the
  paper only needs `O(m)` per call (§3.6 gives a concrete `c`), so every `k` is legitimate and the
  final constant is `2k`.  The recursion is `Nat.rec` with a *function motive*, so the two defining
  equations are `rfl` (`costFN_zero`/`costFN_succ`).
* `costFN_stab` — fuel saturation: once `D ≥ |E₀|` the value stops moving.  This uses `Leaf` (empty
  instance has arity `0`) and `Strict` (children are strictly smaller), and is what makes the
  fuel an artefact: `treeCost S k P E₀ := costFN S k E₀.card P E₀` is the depth-exact recursion,
  independent of any fuel choice (`costFN_eq_of_card_le`).
* `treeCost_eq` — the depth-exact defining equation at a nonempty instance
  (`treeCost = k·|E₀| + Σᵢ treeCost(kidᵢ)`), `treeCost_empty` (`0` on `∅`), `treeCost_ge`
  (`k·|E₀| ≤ treeCost`: one level is really counted), `treeCost_zero` (the `k = 0` cost functional
  vanishes identically — the recursion is not accidentally multiplicative).
* `treeCost_rec` — the branch recursion `hrec` of Theorem 4.1, **proved** for `treeCost` with
  `c = k`, and `theorem_4_1_cost` — Theorem 4.1 applied to it: under the §4 display and phase
  bound, `∃ c', 0 ≤ c' ∧ ∀ instances, treeCost ≤ c'·m`.  The only remaining inputs are the two
  display hypotheses (supplied per node by `Theorem41.display_of_roundDataLeaf_nat`) — nothing
  about `T` itself.
* `treeCost_ofSlotLeaf_ge` — the definition instantiated on the corpus's leafed scan strategy
  (`Strategy.ofSlotLeaf`, which is `Wf`/`Strict`/`Leaf`): at every nonempty instance it really
  charges the level.

Honesty notes: `k·|E₀|` is the *modelled* per-call cost (an upper bound on the paper's `c·m`), not
the paper's actual comparison count — the paper has no RAM model (boundary B4), and building the
count from §3.6/§3.5 data is the `hdisp` input, not part of `T`.  The [PR02] comparison-tree
reduction stays external (义务 4).
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 1. The cost functional, by fuel -/

/-- **Fuel-bounded cost**: `k·|E₀|` per call plus the children's costs, `D` levels deep. -/
def costFN (S : Strategy G) (k : ℕ) : ℕ → Finset V → Finset E → ℕ :=
  Nat.rec (fun _ _ => 0)
    (fun _ ih => fun P E₀ =>
      k * E₀.card + ∑ i : Fin ((S P E₀).1), ih ((S P E₀).2.kidV i) ((S P E₀).2.kidE i))

@[simp] theorem costFN_zero (S : Strategy G) (k : ℕ) (P : Finset V) (E₀ : Finset E) :
    costFN S k 0 P E₀ = 0 := rfl

@[simp] theorem costFN_succ (S : Strategy G) (k : ℕ) (D : ℕ) (P : Finset V) (E₀ : Finset E) :
    costFN S k (D + 1) P E₀ = k * E₀.card +
      ∑ i : Fin ((S P E₀).1),
        costFN S k D ((S P E₀).2.kidV i) ((S P E₀).2.kidE i) := rfl

/-- A leaf instance has arity `0`, so every sum over its children is emptily `0`. -/
theorem sum_univ_leaf (S : Strategy G) (hleaf : Strategy.Leaf S) (P : Finset V)
    {M : Type*} [AddCommMonoid M] (f : Fin ((S P ∅).1) → M) :
    ∑ i, f i = 0 := by
  have h0 : IsEmpty (Fin ((S P ∅).1)) := by
    rw [hleaf P]
    exact ⟨fun i => Fin.elim0 i⟩
  rw [show (Finset.univ : Finset (Fin ((S P ∅).1))) = ∅ from
    Finset.univ_eq_empty_iff.mpr h0]
  exact Finset.sum_empty

/-- At an edge-free instance the cost is `0` at every fuel (the arity is `0`). -/
theorem costFN_empty (S : Strategy G) (hleaf : Strategy.Leaf S) (k : ℕ) :
    ∀ (D : ℕ) (P : Finset V), costFN S k D P ∅ = 0 := by
  intro D
  induction D with
  | zero => intro P; rw [costFN_zero]
  | succ D _ =>
    intro P
    rw [costFN_succ, Finset.card_empty, Nat.mul_zero, Nat.zero_add,
      sum_univ_leaf S hleaf P
        (fun i => costFN S k D ((S P ∅).2.kidV i) ((S P ∅).2.kidE i))]

/-- **Fuel saturation**: beyond the instance's own size the value is stable. -/
theorem costFN_stab (S : Strategy G) (hstr : Strategy.Strict S) (hleaf : Strategy.Leaf S)
    (k : ℕ) :
    ∀ (D : ℕ) (P : Finset V) (E₀ : Finset E), E₀.card ≤ D →
      costFN S k D P E₀ = costFN S k (D + 1) P E₀ := by
  intro D
  induction D with
  | zero =>
    intro P E₀ h0
    have hempty : E₀ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h0)
    subst hempty
    rw [costFN_zero, costFN_succ, Finset.card_empty, Nat.mul_zero, Nat.zero_add,
      sum_univ_leaf S hleaf P
        (fun i => costFN S k 0 ((S P ∅).2.kidV i) ((S P ∅).2.kidE i))]
  | succ D ih =>
    intro P E₀ hle
    rw [costFN_succ (D := D), costFN_succ (D := D + 1), Nat.add_left_cancel_iff]
    by_cases hE : E₀ = ∅
    · subst hE
      rw [sum_univ_leaf S hleaf P
          (fun i => costFN S k D ((S P ∅).2.kidV i) ((S P ∅).2.kidE i)),
        sum_univ_leaf S hleaf P
          (fun i => costFN S k (D + 1) ((S P ∅).2.kidV i) ((S P ∅).2.kidE i))]
    · refine Finset.sum_congr rfl ?_
      intro i _
      exact ih _ _ (Nat.lt_succ_iff.mp
        (lt_of_lt_of_le (hstr P E₀ (Finset.ne_empty_iff_nonempty.mp hE) i) hle))

/-- **Fuel independence**: any fuel at least the instance size gives the same value. -/
theorem costFN_eq_of_card_le (S : Strategy G) (hstr : Strategy.Strict S)
    (hleaf : Strategy.Leaf S) (k : ℕ) {P : Finset V} {E₀ : Finset E} {d : ℕ}
    (hd : E₀.card ≤ d) :
    costFN S k d P E₀ = costFN S k E₀.card P E₀ := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih => exact (costFN_stab S hstr hleaf k d P E₀ hd).symm.trans ih

/-! ## 2. The depth-exact cost `treeCost` -/

/-- **The counting cost functional of a strategy**: `k` units per edge per call, recursively
through the call tree, with the paper's base case (empty instance, `Leaf`). -/
def treeCost (S : Strategy G) (k : ℕ) (P : Finset V) (E₀ : Finset E) : ℕ :=
  costFN S k E₀.card P E₀

/-- **The defining equation at a nonempty instance.** -/
theorem treeCost_eq (S : Strategy G) (hstr : Strategy.Strict S) (hleaf : Strategy.Leaf S)
    (k : ℕ) {P : Finset V} {E₀ : Finset E} (hP : E₀.Nonempty) :
    treeCost S k P E₀ = k * E₀.card +
      ∑ i : Fin ((S P E₀).1),
        treeCost S k ((S P E₀).2.kidV i) ((S P E₀).2.kidE i) := by
  obtain ⟨m', hm'⟩ : ∃ m', E₀.card = m' + 1 :=
    ⟨E₀.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr hP)).symm⟩
  unfold treeCost
  rw [hm', costFN_succ, hm', Nat.add_left_cancel_iff]
  refine Finset.sum_congr rfl ?_
  intro i _
  have h := hstr P E₀ hP i
  rw [hm'] at h
  exact costFN_eq_of_card_le S hstr hleaf k (Nat.lt_succ_iff.mp h)

/-- The empty instance costs nothing. -/
theorem treeCost_empty (S : Strategy G) (k : ℕ) (P : Finset V) :
    treeCost S k P ∅ = 0 := by
  simp [treeCost]

/-- **One level is really charged**: the cost is at least `k·|E₀|` — the recursion is not
degenerate (in particular `treeCost` is positive at a nonempty instance with `k > 0`). -/
theorem treeCost_ge (S : Strategy G) (hstr : Strategy.Strict S) (hleaf : Strategy.Leaf S)
    (k : ℕ) {P : Finset V} {E₀ : Finset E} (hP : E₀.Nonempty) :
    k * E₀.card ≤ treeCost S k P E₀ := by
  rw [treeCost_eq S hstr hleaf k hP]
  exact Nat.le_add_right _ _

/-- With `k = 0` the functional is identically `0` — no hidden recursive slack. -/
theorem treeCost_zero (S : Strategy G) (P : Finset V) (E₀ : Finset E) :
    treeCost S 0 P E₀ = 0 := by
  have key : ∀ (D : ℕ) (P : Finset V) (E₀ : Finset E), costFN S 0 D P E₀ = 0 := by
    intro D
    induction D with
    | zero => intro P E₀; rw [costFN_zero]
    | succ D ih =>
      intro P E₀
      rw [costFN_succ]
      simp only [Nat.zero_mul, Nat.zero_add]
      exact Finset.sum_eq_zero (fun i _ => ih _ _)
  exact key E₀.card P E₀

/-! ## 3. The branch recursion, proved — and Theorem 4.1 applied

Nothing about `T` is an assumption here: `treeCost_rec` is Theorem 4.1's `hrec` with `c = k`,
proved from the defining equation; `theorem_4_1_cost` is Theorem 4.1 with `T := treeCost`. -/

/-- **The branch recursion** `T ≤ Σ T(kidᵢ) + c·|E₀|` for `treeCost`, with `c = k`. -/
theorem treeCost_rec (S : Strategy G) (hstr : Strategy.Strict S) (hleaf : Strategy.Leaf S)
    (k : ℕ) :
    ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost S k P E₀ : ℕ) : ℝ) ≤
        (∑ i : Fin ((S P E₀).1),
          ((treeCost S k ((S P E₀).2.kidV i) ((S P E₀).2.kidE i) : ℕ) : ℝ)) +
          (k : ℝ) * (E₀.card : ℝ) := by
  intro P E₀
  by_cases h : E₀ = ∅
  · subst h
    have h0 : treeCost S k P ∅ = 0 := treeCost_empty S k P
    have hsum : (∑ i : Fin ((S P ∅).1),
        ((treeCost S k ((S P ∅).2.kidV i) ((S P ∅).2.kidE i) : ℕ) : ℝ)) = 0 :=
      sum_univ_leaf S hleaf P
        (fun i => ((treeCost S k ((S P ∅).2.kidV i) ((S P ∅).2.kidE i) : ℕ) : ℝ))
    rw [h0, hsum]
    simp
  · have hP : E₀.Nonempty := Finset.ne_empty_iff_nonempty.mp h
    have hcast : ((treeCost S k P E₀ : ℕ) : ℝ) = (k : ℝ) * (E₀.card : ℝ) +
        ∑ i : Fin ((S P E₀).1),
          ((treeCost S k ((S P E₀).2.kidV i) ((S P E₀).2.kidE i) : ℕ) : ℝ) := by
      rw [treeCost_eq S hstr hleaf k hP]
      push_cast
      ring
    rw [hcast]
    linarith

/-- **Theorem 4.1, end-to-end on the defined cost.**  Under the §4 display and phase bound (which
`Theorem41.display_of_roundDataLeaf_nat` supplies at each root from the RoundData counts), the
*defined* counting cost obeys `treeCost ≤ c'·m` uniformly: `∃ c', 0 ≤ c' ∧ ∀ instances,
treeCost S k P E₀ ≤ c'·|E₀|`.  No recursion hypothesis is left. -/
theorem theorem_4_1_cost (S : Strategy G) (hleaf : Strategy.Leaf S) (hstr : Strategy.Strict S)
    {γ : ℝ} (hγ128 : 128 ≤ γ)
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E),
      ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) +
          displayC γ * Real.sqrt ((E₀.card : ℝ) * ((S P E₀).2.P.card : ℝ)))
    (hnphase : ∀ (j : ℕ), displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8 →
      ∀ (P : Finset V) (E₀ : Finset E),
        ((S P E₀).2.P.card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (k : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧
      ∀ (P : Finset V) (E₀ : Finset E), ((treeCost S k P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  theorem_4_1 S hleaf hγ128 hdisp hnphase (fun P E₀ => ((treeCost S k P E₀ : ℕ) : ℝ))
    (k : ℝ) (Nat.cast_nonneg k) (treeCost_rec S hstr hleaf k)

/-! ## 4. Instantiation: the definition computes on the corpus's leafed scan strategy -/

/-- The cost functional applied to `Strategy.ofSlotLeaf` (the schedule-induced strategy with the
paper's base case) charges at least one level at every nonempty instance — the definition is
non-vacuous on a strategy the corpus already verifies (`Wf`/`Strict`/`Leaf`). -/
theorem treeCost_ofSlotLeaf_ge {t : ℕ} (slot : E → Fin (t ^ 2))
    (Pp : Finset V → Finset E → Finset V)
    (hP' : ∀ (P : Finset V) (E₀ : Finset E), Pp P E₀ ⊆ P)
    (hbudget : ∀ (P : Finset V) (E₀ : Finset E),
      4 * (Fintype.card (Fin (t ^ 2)) * (Pp P E₀).card) ≤ P.card)
    (hends : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → G.src e ∈ P ∧ G.dst e ∈ P)
    (hnoloop : ∀ (_P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → G.src e ≠ G.dst e)
    (k : ℕ) (P : Finset V) (E₀ : Finset E) (hP : E₀.Nonempty) :
    k * E₀.card ≤ treeCost (Strategy.ofSlotLeaf slot Pp hP' hbudget hends) k P E₀ :=
  treeCost_ge _
    (Strategy.ofSlotLeaf_strict slot Pp hP' hbudget hends hnoloop)
    (Strategy.ofSlotLeaf_leaf slot Pp hP' hbudget hends) k hP

end DLMST
