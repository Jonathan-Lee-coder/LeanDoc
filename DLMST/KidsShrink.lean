import DLMST.ExecCost

/-!
# §4, paper-faithful: the display uses the *contracted* vertex count

The paper's Theorem 4.1 proof (`final.pdf`, pp. 27–28) composes two facts at each MSF call:

1. the certificate run on the *contracted* graph `G′` (after `k` Borůvka steps) displays
   `|F| + |U(F)| + Σ|Eᵢ| ≤ (1/8)m + C_{1/8}·√(m·n′)`, where **`n′ = |V(G′)|` is the contracted
   vertex count** — this is Lemma 3.1 applied to `G′`, not to the call's own graph;
2. the halving `n′ ≤ n/2^k`, with `n` the call's *own* vertex count, and `n ≤ 2m`.

The corpus's §4 composition (`CostLinear.children_shrink` with `BranchRec.kidE_display_of_counts`)
instead reads the display's vertex count as the call's own `P`, which forces the premise
`|P| ≤ 2m/2^{2j}` at every node — a strictly stronger and unsatisfiable requirement at instances
whose own vertex count is near `2m`.  The present file restores the paper's reading.

* `kidsVerts S P E₀ = ⋃ᵢ kidVᵢ` — the call's contracted vertex set (the portal set of the
  certificate's round-calls), the paper's `n′`;
* `kidsVerts_subset_P`, `kidsVerts_card_le_P` — `n′ ≤ n` from `CallOut.hkidV` (with `Wf`);
* `kidsVerts_card_le_sum`, `kidsVerts_quarter` — `4·n′ ≤ n` outright from `CallOut.hshrink`
  (`4·Σ|kidVᵢ| ≤ |P|`): the halving side at `k = 2` is a *field of the call structure*, not a
  hypothesis;
* `display_imp_display_P` — the direction that holds: display at `n′` implies display at any
  superset of `n′` (`√` monotone).  (The converse fails, which is exactly why the corpus's
  own-`n` display cannot feed `children_shrink_kids` and the §4 chain needs the paper's pairing.)
* `children_shrink_kids` — display at `n′` + halving `n′ ≤ n/2^{2j}` + `n ≤ 2m`
  (`Bookkeeping.closure`) give `Σ|Eᵢ| ≤ m/2`;
* `cost_linear_of_counts_kids` — the whole §4 chain on these premises;
* `treeCost_le_two_mul_kids` — the executable cost of `ExecCost` is `≤ 2k·m` at every instance.

`LinearTime.lean` supplies the halving `n′ ≤ n/2^{2j}` from the *machine-checked* component-count
halving of `BoruvkaHalving` through a structural bridge (`n′` is bounded by the number of
components of the phase forest).
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace Strategy

/-- The contracted vertex set of a call: the union of the children's vertex sets (`n′`). -/
def kidsVerts (S : Strategy G) (P : Finset V) (E₀ : Finset E) : Finset V :=
  Finset.univ.biUnion fun i : Fin ((S P E₀).1) => (S P E₀).2.kidV i

theorem mem_kidsVerts {S : Strategy G} {P : Finset V} {E₀ : Finset E} {v : V} :
    v ∈ kidsVerts S P E₀ ↔ ∃ i, v ∈ (S P E₀).2.kidV i := by
  rw [kidsVerts, Finset.mem_biUnion]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, Finset.mem_univ _, hi⟩⟩

theorem kidsVerts_subset_P (S : Strategy G) (hS : Wf S) (P : Finset V) (E₀ : Finset E) :
    kidsVerts S P E₀ ⊆ P := by
  intro v hv
  obtain ⟨i, hi⟩ := mem_kidsVerts.mp hv
  rw [← (hS P E₀).1]
  exact (S P E₀).2.hkidV i hi

theorem kidsVerts_card_le_P (S : Strategy G) (hS : Wf S) (P : Finset V) (E₀ : Finset E) :
    (kidsVerts S P E₀).card ≤ P.card :=
  Finset.card_le_card (kidsVerts_subset_P S hS P E₀)

theorem kidsVerts_card_le_sum (S : Strategy G) (P : Finset V) (E₀ : Finset E) :
    (kidsVerts S P E₀).card ≤ ∑ i : Fin ((S P E₀).1), ((S P E₀).2.kidV i).card :=
  Finset.card_biUnion_le

/-- **The halving side is a field of the call structure at `k = 2`**: the children's total vertex
budget `4·Σ|kidVᵢ| ≤ |P|` (`CallOut.hshrink`) already forces `4·n′ ≤ n`.  So `n′ ≤ n/2^{2j}` is
free at `j = 1`; larger `j` (needed only to absorb the constant `C`) is what Borůvka's phases
supply (`LinearTime.lean`). -/
theorem kidsVerts_quarter (S : Strategy G) (P : Finset V) (E₀ : Finset E)
    (hshrink : 4 * (∑ i : Fin ((S P E₀).1), ((S P E₀).2.kidV i).card) ≤ P.card) :
    4 * (kidsVerts S P E₀).card ≤ P.card :=
  le_trans (Nat.mul_le_mul_left 4 (kidsVerts_card_le_sum S P E₀)) hshrink

/-- **The valid implication between the two displays.**  The display at the contracted vertex count
is the stronger statement: it implies the display at any superset — in particular at the call's own
`P` (`kidsVerts ⊆ P`).  The converse fails, so the corpus's own-`n` display cannot be re-indexed to
`n′`; `children_shrink_kids` must consume the display at `n′` directly. -/
theorem display_imp_display_P (S : Strategy G) (hS : Wf S) (P : Finset V) (E₀ : Finset E)
    {C ε : ℝ} (hC : 0 ≤ C)
    (hdisp : ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
      ε * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * ((kidsVerts S P E₀).card : ℝ))) :
    ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
      ε * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) := by
  have hm0 : (0 : ℝ) ≤ (E₀.card : ℝ) := Nat.cast_nonneg _
  have hcast : ((kidsVerts S P E₀).card : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast kidsVerts_card_le_P S hS P E₀
  have hprod : (E₀.card : ℝ) * ((kidsVerts S P E₀).card : ℝ) ≤
      (E₀.card : ℝ) * (P.card : ℝ) :=
    mul_le_mul_of_nonneg_left hcast hm0
  have hCs : C * Real.sqrt ((E₀.card : ℝ) * ((kidsVerts S P E₀).card : ℝ)) ≤
      C * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) hC
  linarith

/-- **§4's `m/2` shrink, in the paper's reading.**  Display at the contracted vertex count
(`Σ|Eᵢ| ≤ εm + C√(m·n′)`), the halving `n′ ≤ n/2^{2j}` relative to the call's own `n`, and
`n ≤ 2m` give `Σ|Eᵢ| ≤ m/8 + C√(m·2m/2^{2j}) ≤ m/2` (`Bookkeeping.closure`). -/
theorem children_shrink_kids (S : Strategy G) (P : Finset V) (E₀ : Finset E)
    {C ε : ℝ} {j : ℕ} (hC : 0 ≤ C) (hε : ε ≤ 1 / 8)
    (hj : C * 2 / (2 : ℝ) ^ j ≤ 3 / 8)
    (hnm : ((S P E₀).2.P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (hdisp : ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
      ε * (E₀.card : ℝ) + C * Real.sqrt ((E₀.card : ℝ) * ((kidsVerts S P E₀).card : ℝ)))
    (hhalve : ((kidsVerts S P E₀).card : ℝ) ≤
      ((S P E₀).2.P.card : ℝ) / (2 : ℝ) ^ (2 * j)) :
    ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤ (E₀.card : ℝ) / 2 := by
  have hm0 : (0 : ℝ) ≤ (E₀.card : ℝ) := Nat.cast_nonneg _
  have hhalve' : ((kidsVerts S P E₀).card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j) :=
    le_trans hhalve
      (div_le_div_of_nonneg_right hnm (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * j)))
  have hprod : (E₀.card : ℝ) * ((kidsVerts S P E₀).card : ℝ) ≤
      (E₀.card : ℝ) * (2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j)) :=
    mul_le_mul_of_nonneg_left hhalve' hm0
  have hsqrt := Real.sqrt_le_sqrt hprod
  have hCsqrt : C * Real.sqrt ((E₀.card : ℝ) * ((kidsVerts S P E₀).card : ℝ)) ≤
      C * Real.sqrt ((E₀.card : ℝ) * (2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j))) :=
    mul_le_mul_of_nonneg_left hsqrt hC
  have hεm : ε * (E₀.card : ℝ) ≤ (1 / 8 : ℝ) * (E₀.card : ℝ) :=
    mul_le_mul_of_nonneg_right hε hm0
  have hcl := closure E₀.card C j hC hj
  linarith

/-- **§4 on the paper's premises.**  Per-node display at the contracted vertex count, the halving
`n′ ≤ n/2^{2j}`, `n ≤ 2m` — every counting cost obeying the branch recursion is `≤ 2c·m` on every
instance. -/
theorem cost_linear_of_counts_kids (S : Strategy G) (hS : Wf S) (hstr : Strict S) (hleaf : Leaf S)
    {γ ε : ℝ} (hγ1 : 1 ≤ γ) (hε8 : ε ≤ 1 / 8) {j : ℕ}
    (hj : displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8)
    (hnm : ∀ (P : Finset V) (E₀ : Finset E),
      ((S P E₀).2.P.card : ℝ) ≤ 2 * ((S P E₀).2.E₀.card : ℝ))
    (hhalve : ∀ (P : Finset V) (E₀ : Finset E),
      ((kidsVerts S P E₀).card : ℝ) ≤ ((S P E₀).2.P.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E),
      ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        ε * (E₀.card : ℝ) + displayC γ *
          Real.sqrt ((E₀.card : ℝ) * ((kidsVerts S P E₀).card : ℝ)))
    (T : Finset V → Finset E → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hrec : ∀ (P : Finset V) (E₀ : Finset E),
      T P E₀ ≤ (∑ i : Fin ((S P E₀).1), T ((S P E₀).2.kidV i) ((S P E₀).2.kidE i)) +
        c * (E₀.card : ℝ)) :
    ∀ (P : Finset V) (E₀ : Finset E), T P E₀ ≤ 2 * c * (E₀.card : ℝ) := by
  have hγ0 : (0 : ℝ) ≤ γ := le_trans zero_le_one hγ1
  have hnm' : ∀ (P : Finset V) (E₀ : Finset E),
      ((S P E₀).2.P.card : ℝ) ≤ 2 * (E₀.card : ℝ) := by
    intro P E₀
    have h := hnm P E₀
    rwa [(hS P E₀).2] at h
  exact cost_linear S hstr hleaf
    (fun P E₀ => children_shrink_kids S P E₀ (displayC_nonneg hγ0) hε8 hj
      (hnm' P E₀) (hdisp P E₀) (hhalve P E₀))
    T c hc hrec

end Strategy

/-- **Total comparisons `≤ 2k·m`, uniformly** — Theorem 4.1's linear bound on the executable cost
of `ExecCost`, on the paper's premises. -/
theorem treeCost_le_two_mul_kids (S : Strategy G) (hS : Strategy.Wf S)
    (hstr : Strategy.Strict S) (hleaf : Strategy.Leaf S) {γ : ℝ} (hγ128 : 128 ≤ γ)
    {j : ℕ} (hj : displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8)
    (hnm : ∀ (P : Finset V) (E₀ : Finset E),
      ((S P E₀).2.P.card : ℝ) ≤ 2 * ((S P E₀).2.E₀.card : ℝ))
    (hhalve : ∀ (P : Finset V) (E₀ : Finset E),
      ((Strategy.kidsVerts S P E₀).card : ℝ) ≤ ((S P E₀).2.P.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (hdisp : ∀ (P : Finset V) (E₀ : Finset E),
      ((∑ i, ((S P E₀).2.kidE i).card : ℕ) : ℝ) ≤
        (1 / 8 : ℝ) * (E₀.card : ℝ) + displayC γ *
          Real.sqrt ((E₀.card : ℝ) * ((Strategy.kidsVerts S P E₀).card : ℝ)))
    (k : ℕ) :
    ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost S k P E₀ : ℕ) : ℝ) ≤ 2 * (k : ℝ) * (E₀.card : ℝ) := by
  have hγ1 : (1 : ℝ) ≤ γ := by linarith
  exact Strategy.cost_linear_of_counts_kids S hS hstr hleaf hγ1 le_rfl hj hnm hhalve
    hdisp (fun P E₀ => ((treeCost S k P E₀ : ℕ) : ℝ)) (k : ℝ)
    (Nat.cast_nonneg k) (treeCost_rec S hstr hleaf k)

end DLMST
