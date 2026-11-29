import DLMST.Spokes
import DLMST.RoundScan

/-!
# §3.4's spoke update, at the level of the minimum representative

`Spokes.lean` computes the batch spoke `spokeOf B adm k v` as the minimum of `selAt` (the `k` lightest
*tie-broken* representatives) and proves its local properties.  What §3.4 actually relies on when the
forest grows — that spokes only get heavier, and that a spoke which is still admissible does not move
— was not available, because `spokeOf` was only related to `selAt`, not to the representative set.

This file supplies that:

* `spokeOf_eq_min'` — the spoke *is* the lightest representative `(repsAt …).min'`; the quota cut is
  irrelevant below `k` for the minimum (`minRep_mem_selAt`: the minimum lies in the first `k`).
* `spokeOf_le_of_rep` — the spoke is at most every representative (not only every selected edge).
* `spokeOf_le_of_adm` / `spokeOf_weight_le_of_subset` — shrinking the admissible set (equivalently,
  growing the forest `F` in `adm = (· ∉ F)`) can only make the spoke heavier:
  `w(σ_F) ≤ w(σ_{F'})` for `F ⊆ F'`.
* `spokeOf_eq_of_adm_mem` — if the old spoke is still admissible, the new one is the *same edge*:
  the update rule "keep the spoke unless it was inserted" is a theorem, not an assumption.
* `spokeOf_preF_eq_of_mem` / `spokeOf_weight_le_preF` — the within-round instance, with the prefix
  forests `preF sc j ⊆ preF sc k` of the Kruskal scan.
* The table forms `spokeTable_…`, i.e. the same statements for the paper's vector `(σ_i)_{i ∈ [t²]}`.

Not formalised: the *data structure* that performs these updates within the paper's comparison /
query budget (`Finset.sort` is kernel-opaque; the sorting-cost account is the open B2 item), nor
which round updates which spoke (§3.6's schedule; `History`/`ProcChain` territory).
-/

namespace DLMST
open Classical
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [LinearOrder E] {G : WGraph V E}

/-! ## 1. Representatives under a shrunken admissible set -/

/-- `IsRep` is monotone in the admissible set: a representative for the stronger predicate is one for
the weaker. -/
theorem IsRep.of_adm' {ι : Type*} {grp : E → ι} {adm adm' : E → Prop} (h : ∀ e, adm' e → adm e)
    {U : Finset E} {e : E} (he : IsRep grp adm U e) (ha : adm' e) :
    IsRep grp adm' U e :=
  ⟨he.1, ha, fun f hf hfg hfa => he.2.2 f hf hfg (h f hfa)⟩

/-- An admissible batch edge at `v` makes the representative set nonempty. -/
theorem repsAt_nonempty_of_adm {B : Finset E} {adm : E → Prop} {v : V} {e : E}
    (heB : e ∈ Bv G v B) (ha : adm e) :
    (repsAt G B adm v).Nonempty := by
  obtain ⟨r, hrep, -⟩ := exists_rep (grp := other G v) heB ha
  exact ⟨r, mem_repsAt.mpr ⟨hrep.1, hrep⟩⟩

/-! ## 2. The spoke is the minimum representative -/

/-- **The minimum representative lies in the first `k` selected ones** (`1 ≤ k`): it is the head of
the sorted representative list, hence survives the cut. -/
theorem minRep_mem_selAt {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V}
    (hk : 1 ≤ k) (h : (repsAt G B adm v).Nonempty) :
    (repsAt G B adm v).min' h ∈ selAt G B adm k v := by
  classical
  set s := repsAt G B adm v with hs
  have hlen : 0 < (s.sort (fun a b : E => a ≤ b)).length := by
    rw [Finset.length_sort]
    exact Finset.card_pos.mpr h
  have hne : (s.sort (fun a b : E => a ≤ b)) ≠ [] := by
    intro hh
    rw [hh] at hlen
    exact Nat.lt_irrefl 0 hlen
  have hhead : (s.sort (fun a b : E => a ≤ b)).head hne = s.min' h := by
    rw [List.head_eq_getElem_zero hne, Finset.sorted_zero_eq_min']
  have hmem : s.min' h ∈ s.sort (fun a b : E => a ≤ b) := by
    rw [← hhead]
    exact List.head_mem hne
  rw [mem_selAt]
  show s.min' h ∈ (s.sort (fun a b : E => a ≤ b)).take k
  rw [List.mem_take_iff_idxOf_lt hmem]
  have hz : (s.sort (fun a b : E => a ≤ b)).idxOf (s.min' h) = 0 := by
    rw [List.idxOf_eq_zero_iff_head_eq hne]
    exact hhead
  rw [hz]
  omega

/-- **The spoke is the lightest representative** — the quota cut after `k` does not change the
minimum (for `1 ≤ k`). -/
theorem spokeOf_eq_min' {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V} [Nonempty E]
    (hk : 1 ≤ k) (h : (repsAt G B adm v).Nonempty) :
    spokeOf (G := G) B adm k v = (repsAt G B adm v).min' h := by
  have hne : (selAt G B adm k v).Nonempty := selAt_nonempty hk h
  unfold spokeOf
  rw [dite_eq_left hne]
  refine le_antisymm (Finset.min'_le _ _ (minRep_mem_selAt hk h)) ?_
  have hmem : (selAt G B adm k v).min' hne ∈ repsAt G B adm v := by
    have hrep : IsRep (other G v) adm (Bv G v B) ((selAt G B adm k v).min' hne) :=
      (batchSpec_selAt G B adm k).rep v _ (Finset.min'_mem _ _)
    exact mem_repsAt.mpr ⟨hrep.1, hrep⟩
  exact Finset.min'_le _ _ hmem

/-- The spoke is a representative. -/
theorem spokeOf_rep {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V} [Nonempty E]
    (hk : 1 ≤ k) (h : (repsAt G B adm v).Nonempty) :
    IsRep (other G v) adm (Bv G v B) (spokeOf (G := G) B adm k v) := by
  have hne : (selAt G B adm k v).Nonempty := selAt_nonempty hk h
  have hsel : spokeOf (G := G) B adm k v ∈ selAt G B adm k v := by
    unfold spokeOf
    rw [dite_eq_left hne]
    exact Finset.min'_mem _ _
  exact (batchSpec_selAt G B adm k).rep v _ hsel

/-- **The spoke is at most every representative** — not only every selected edge. -/
theorem spokeOf_le_of_rep {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V} [Nonempty E]
    (hk : 1 ≤ k) (h : (repsAt G B adm v).Nonempty) {e : E}
    (he : e ∈ repsAt G B adm v) :
    spokeOf (G := G) B adm k v ≤ e := by
  rw [spokeOf_eq_min' hk h]
  exact Finset.min'_le _ _ he

/-! ## 3. Shrinking the admissible set only raises the spoke -/

/-- **The spoke is at most every admissible batch edge at `v`** (not only every representative): an
admissible edge is above its group's representative, which is above the minimum. -/
theorem spokeOf_le_of_adm_edge {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V} [Nonempty E]
    (hk : 1 ≤ k) (hne : (repsAt G B adm v).Nonempty) {f : E}
    (hfB : f ∈ Bv G v B) (hfa : adm f) :
    spokeOf (G := G) B adm k v ≤ f := by
  obtain ⟨r, hrep, hgrp⟩ := exists_rep (grp := other G v) hfB hfa
  have hle : r ≤ f := hrep.2.2 f hfB hgrp.symm hfa
  exact le_trans (spokeOf_le_of_rep hk hne (mem_repsAt.mpr ⟨hrep.1, hrep⟩)) hle

/-- **`spokeOf` is antitone in the admissible set** (as an element of the linear order). -/
theorem spokeOf_le_of_adm {B : Finset E} {adm adm' : E → Prop} {k : ℕ} {v : V} [Nonempty E]
    (hsub : ∀ e, adm' e → adm e) (hk : 1 ≤ k)
    (hne' : (repsAt G B adm' v).Nonempty) :
    spokeOf (G := G) B adm k v ≤ spokeOf (G := G) B adm' k v := by
  have hrep' : IsRep (other G v) adm' (Bv G v B) (spokeOf (G := G) B adm' k v) :=
    spokeOf_rep hk hne'
  have hne : (repsAt G B adm v).Nonempty :=
    repsAt_nonempty_of_adm hrep'.1 (hsub _ hrep'.2.1)
  exact spokeOf_le_of_adm_edge hk hne hrep'.1 (hsub _ hrep'.2.1)

/-- **Spokes only get heavier as the forest grows**: `F ⊆ F'` gives
`w(σ_F(v)) ≤ w(σ_{F'}(v))`.  This is the weight form §3.4 uses when edges are inserted into the
round's accumulator. -/
theorem spokeOf_weight_le_of_subset {B : Finset E} {F F' : Finset E} {k : ℕ} {v : V} [Nonempty E]
    (hFF' : F ⊆ F') (hw : OrderedByWeight G) (hk : 1 ≤ k)
    (hne : (repsAt G B (fun e => e ∉ F') v).Nonempty) :
    G.weight (spokeOf (G := G) B (fun e => e ∉ F) k v) ≤
      G.weight (spokeOf (G := G) B (fun e => e ∉ F') k v) :=
  hw _ _ (spokeOf_le_of_adm (B := B) (adm := fun e => e ∉ F) (adm' := fun e => e ∉ F')
    (fun _e he hF => he (hFF' hF)) hk hne)

/-- **The update rule**: if the old spoke is still admissible, the new spoke is the same edge.  So
"keep the spoke unless it was inserted" is a theorem. -/
theorem spokeOf_eq_of_adm_mem {B : Finset E} {adm adm' : E → Prop} {k : ℕ} {v : V} [Nonempty E]
    (hsub : ∀ e, adm' e → adm e) (hstay : adm' (spokeOf (G := G) B adm k v))
    (hk : 1 ≤ k) (hne : (repsAt G B adm v).Nonempty) :
    spokeOf (G := G) B adm' k v = spokeOf (G := G) B adm k v := by
  have hrep : IsRep (other G v) adm (Bv G v B) (spokeOf (G := G) B adm k v) :=
    spokeOf_rep hk hne
  have hrep' : IsRep (other G v) adm' (Bv G v B) (spokeOf (G := G) B adm' k v) :=
    spokeOf_rep hk (repsAt_nonempty_of_adm hrep.1 hstay)
  have hne' : (repsAt G B adm' v).Nonempty := repsAt_nonempty_of_adm hrep.1 hstay
  refine le_antisymm ?_ ?_
  · exact spokeOf_le_of_adm_edge (adm := adm') hk hne' hrep.1 hstay
  · exact spokeOf_le_of_adm_edge (adm := adm) hk hne hrep'.1 (hsub _ hrep'.2.1)

/-! ## 4. The paper's spoke vector `(σ_i)_{i ∈ [t²]}` -/

variable {t : ℕ}

/-- **The table's spokes only get heavier as the forest grows.** -/
theorem spokeTable_weight_le_of_subset (B : Fin t → Fin t → Finset E) {F F' : Finset E}
    {k : ℕ} {i j : Fin t} {v : V} [Nonempty E]
    (hFF' : F ⊆ F') (hw : OrderedByWeight G) (hk : 1 ≤ k)
    (hne : (repsAt G (B i j) (fun e => e ∉ F') v).Nonempty) :
    G.weight (spokeTable (G := G) B (fun e => e ∉ F) k i j v) ≤
      G.weight (spokeTable (G := G) B (fun e => e ∉ F') k i j v) :=
  spokeOf_weight_le_of_subset (B := B i j) hFF' hw hk hne

/-- **The table's update rule**: a still-admissible spoke does not move. -/
theorem spokeTable_eq_of_adm_mem (B : Fin t → Fin t → Finset E) {F F' : Finset E}
    {k : ℕ} {i j : Fin t} {v : V} [Nonempty E]
    (hFF' : F ⊆ F')
    (hstay : spokeTable (G := G) B (fun e => e ∉ F) k i j v ∉ F')
    (hk : 1 ≤ k) (hne : (repsAt G (B i j) (fun e => e ∉ F) v).Nonempty) :
    spokeTable (G := G) B (fun e => e ∉ F') k i j v =
      spokeTable (G := G) B (fun e => e ∉ F) k i j v :=
  spokeOf_eq_of_adm_mem (B := B i j) (adm := fun e => e ∉ F) (adm' := fun e => e ∉ F')
    (fun _e he hF => he (hFF' hF)) hstay hk hne

/-! ## 5. Within a round: the Kruskal prefix forests -/

/-- **§3.4 inside a round**: the prefix forests of a scan grow (`preF sc j ⊆ preF sc k`), so the
spoke taken against the later prefix is at least as heavy. -/
theorem spokeOf_weight_le_preF (sc : ℕ → List E) {B : Finset E}
    {j k q : ℕ} {v : V} [Nonempty E]
    (hjk : j ≤ k) (hw : OrderedByWeight G) (hq : 1 ≤ q)
    (hne : (repsAt G B (fun e => e ∉ preF (G := G) sc k) v).Nonempty) :
    G.weight (spokeOf (G := G) B (fun e => e ∉ preF (G := G) sc j) q v) ≤
      G.weight (spokeOf (G := G) B (fun e => e ∉ preF (G := G) sc k) q v) :=
  spokeOf_weight_le_of_subset (B := B) (F := preF (G := G) sc j) (F' := preF (G := G) sc k)
    (preF_mono sc hjk) hw hq hne

/-- **§3.4 inside a round, update form**: a spoke that was not inserted by the scan step
(`∉ preF sc k`) is unchanged. -/
theorem spokeOf_preF_eq_of_mem (sc : ℕ → List E) {B : Finset E} {j k q : ℕ} {v : V} [Nonempty E]
    (hjk : j ≤ k)
    (hstay : spokeOf (G := G) B (fun e => e ∉ preF (G := G) sc j) q v ∉ preF (G := G) sc k)
    (hq : 1 ≤ q) (hne : (repsAt G B (fun e => e ∉ preF (G := G) sc j) v).Nonempty) :
    spokeOf (G := G) B (fun e => e ∉ preF (G := G) sc k) q v =
      spokeOf (G := G) B (fun e => e ∉ preF (G := G) sc j) q v :=
  spokeOf_eq_of_adm_mem (B := B) (adm := fun e => e ∉ preF (G := G) sc j)
    (adm' := fun e => e ∉ preF (G := G) sc k)
    (fun _e he hj => he (preF_mono sc hjk hj)) hstay hq hne

end DLMST