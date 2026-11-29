import DLMST.KidsShrink
import DLMST.BoruvkaHalving

/-!
# §4: the linear-time assembly (Theorem 4.1)

`KidsShrink.lean` reduced Theorem 4.1 to two per-node premises: the display at the contracted
vertex count `n′ = |kidsVerts|`, and the halving `n′ ≤ n/2^{2j}` relative to the call's own `n`.
This file supplies the halving from **Borůvka's phases** and states the headline.

* `Strategy.kidsVerts_halve_of_phases` — the paper's `n′ ≤ n/2^k`: a per-instance family of phase
  forests (`F P E₀ i` = forest after `i` phases at instance `(P, E₀)`) with component count starting
  `≤ |P|` and the contracted vertex count `n′` bounded by the component count after `2j` phases,
  through the machine-checked `compCount_pow_halves` (`2^K·compCount ≤ compCount₀`);
* `linear_time_of_phases` — Theorem 4.1 in its paper shape: `∃ c', ∀ P E₀, T ≤ c'·|E₀|`, with
  `c' = 2k`, the display at `n′` as the Lemma-3.1 input, and the halving discharged structurally;
* `linear_time` — the same with the halving as a direct premise.

Remaining inputs, exactly where the paper has them:

* the **display at `n′`** is Lemma 3.1 (the certificate) applied to the contracted graph — in the
  corpus this is the §3.5/§3.6 comparison-count layer; the present file consumes its conclusion as
  `hdisp`, as the paper's §4 does;
* the **bridge** `n′ ≤ compCount(phase forest after k steps)`: the corpus's `Strategy` keeps a
  single vertex type `V` (`kidV ⊆ P`, no contraction), so the identification "contracted graph =
  phase forest quotient" is explicit (`hbridge`), while the *counting* half — `k` phases divide the
  component count by `2^k` — is fully machine-checked (`BoruvkaHalving`);
* `n ≤ 2m` is supplied by `hnm` (`Section36.card_le_two_mul_of_no_isolated` at the graph level,
  `Strategy.ofSlotLeaf_hnm` at the strategy level).

With these, the executable cost `treeCost` (batch 437) is `≤ 2k·|E₀|` **at every instance** — the
paper's Theorem 4.1 with its constant, not merely an asymptotic.
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace Strategy

/-- **Borůvka supplies the contracted halving** `n′ ≤ n/2^{2j}`: with the phase-forest family
`F P E₀ i` (after `i` phases at instance `(P, E₀)`), component count starting `≤ |P|` and the
contracted vertex count `n′` bounded by the component count after `2j ≤ K` phases, the halving
premise of `children_shrink_kids` holds. -/
theorem kidsVerts_halve_of_phases (S : Strategy G) (hS : Wf S) {K j : ℕ} (hjK : 2 * j ≤ K)
    (F A : (Finset V) → (Finset E) → ℕ → Finset E)
    (hF0 : ∀ (P : Finset V) (E₀ : Finset E), F P E₀ 0 = ∅)
    (hstep : ∀ (P : Finset V) (E₀ : Finset E) (i : ℕ),
      F P E₀ (i + 1) = F P E₀ i ∪ A P E₀ i)
    (hph : ∀ (P : Finset V) (E₀ : Finset E) (i : ℕ), i < K → BorPhase G (F P E₀ i) (A P E₀ i))
    (hcover : ∀ (P : Finset V) (E₀ : Finset E) (i : ℕ), i < K →
      ∀ C ∈ Finset.univ.image (comp G (F P E₀ i)),
        ∃ e ∈ A P E₀ i,
          comp G (F P E₀ i) (G.src e) = C ∨ comp G (F P E₀ i) (G.dst e) = C)
    (hcomp0 : ∀ (P : Finset V) (E₀ : Finset E), compCount G (F P E₀ 0) ≤ P.card)
    (hbridge : ∀ (P : Finset V) (E₀ : Finset E),
      (kidsVerts S P E₀).card ≤ compCount G (F P E₀ (2 * j))) :
    ∀ (P : Finset V) (E₀ : Finset E),
      ((kidsVerts S P E₀).card : ℝ) ≤ ((S P E₀).2.P.card : ℝ) / (2 : ℝ) ^ (2 * j) := by
  intro P E₀
  have hF0' : IsForest G (F P E₀ 0) := by
    rw [hF0 P E₀]
    exact IsForest.empty
  have hchain : 2 ^ (2 * j) * compCount G (F P E₀ (2 * j)) ≤ compCount G (F P E₀ 0) :=
    compCount_pow_halves K (F P E₀) (A P E₀) hF0' (hstep P E₀) (hph P E₀)
      (hcover P E₀) hjK
  have hnat : (kidsVerts S P E₀).card * 2 ^ (2 * j) ≤ P.card := by
    have h1 : (kidsVerts S P E₀).card * 2 ^ (2 * j) ≤
        2 ^ (2 * j) * compCount G (F P E₀ (2 * j)) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (hbridge P E₀)
    exact le_trans h1 (le_trans hchain (hcomp0 P E₀))
  have hcast : ((kidsVerts S P E₀).card : ℝ) * (2 : ℝ) ^ (2 * j) ≤ (P.card : ℝ) := by
    have h3 : (((kidsVerts S P E₀).card * 2 ^ (2 * j) : ℕ) : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast hnat
    push_cast at h3
    exact h3
  rw [le_div_iff₀ (by positivity)]
  rw [(hS P E₀).1]
  exact hcast

end Strategy

/-- **Theorem 4.1 with the halving as a premise.**  Display at the contracted vertex count
(Lemma 3.1 on the contracted graph), halving `n′ ≤ n/2^{2j}`, `n ≤ 2m`: every instance's executable
cost is `≤ 2k·|E₀|`. -/
theorem linear_time (S : Strategy G) (hS : Strategy.Wf S) (hstr : Strategy.Strict S)
    (hleaf : Strategy.Leaf S) {γ : ℝ} (hγ128 : 128 ≤ γ) {j : ℕ}
    (hj : displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8)
    (hnm : ∀ (P : Finset V) (E₀ : Finset E),
      ((S P E₀).2.P.card : ℝ) ≤ 2 * ((S P E₀).2.E₀.card : ℝ))
    (hhalve : ∀ (P : Finset V) (E₀ : Finset E),
      ((Strategy.kidsVerts S P E₀).card : ℝ) ≤ ((S P E₀).2.P.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E),
      ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + displayC γ *
          Real.sqrt ((E₀.card : ℝ) * ((Strategy.kidsVerts S P E₀).card : ℝ)))
    (k : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost S k P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  ⟨2 * (k : ℝ), by positivity, fun P E₀ =>
    treeCost_le_two_mul_kids S hS hstr hleaf hγ128 hj hnm hhalve hdisp k P E₀⟩

/-- **Theorem 4.1 in the paper's shape, halving from Borůvka.**  All §4 inputs are per-node facts:
the display at the contracted count, the phase-forest halving (`kidsVerts_halve_of_phases`), `n ≤ 2m`.
Then the executable cost of the strategy's run is `≤ 2k·m` on every instance. -/
theorem linear_time_of_phases (S : Strategy G) (hS : Strategy.Wf S) (hstr : Strategy.Strict S)
    (hleaf : Strategy.Leaf S) {γ : ℝ} (hγ128 : 128 ≤ γ) {j : ℕ}
    (hj : displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8) {K : ℕ} (hjK : 2 * j ≤ K)
    (hnm : ∀ (P : Finset V) (E₀ : Finset E),
      ((S P E₀).2.P.card : ℝ) ≤ 2 * ((S P E₀).2.E₀.card : ℝ))
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E),
      ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + displayC γ *
          Real.sqrt ((E₀.card : ℝ) * ((Strategy.kidsVerts S P E₀).card : ℝ)))
    (F A : (Finset V) → (Finset E) → ℕ → Finset E)
    (hF0 : ∀ (P : Finset V) (E₀ : Finset E), F P E₀ 0 = ∅)
    (hstep : ∀ (P : Finset V) (E₀ : Finset E) (i : ℕ),
      F P E₀ (i + 1) = F P E₀ i ∪ A P E₀ i)
    (hph : ∀ (P : Finset V) (E₀ : Finset E) (i : ℕ), i < K → BorPhase G (F P E₀ i) (A P E₀ i))
    (hcover : ∀ (P : Finset V) (E₀ : Finset E) (i : ℕ), i < K →
      ∀ C ∈ Finset.univ.image (comp G (F P E₀ i)),
        ∃ e ∈ A P E₀ i,
          comp G (F P E₀ i) (G.src e) = C ∨ comp G (F P E₀ i) (G.dst e) = C)
    (hcomp0 : ∀ (P : Finset V) (E₀ : Finset E), compCount G (F P E₀ 0) ≤ P.card)
    (hbridge : ∀ (P : Finset V) (E₀ : Finset E),
      (Strategy.kidsVerts S P E₀).card ≤ compCount G (F P E₀ (2 * j)))
    (k : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost S k P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  linear_time S hS hstr hleaf hγ128 hj hnm
    (Strategy.kidsVerts_halve_of_phases S hS hjK F A hF0 hstep hph hcover hcomp0 hbridge)
    hdisp k

end DLMST
