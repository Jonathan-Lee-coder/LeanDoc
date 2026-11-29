/-
# 第一百九十一批：`MSF(G[F ∪ D])` 与 `MSF(G[S ∪ D])` 同权（KruskalWeight）

第 184 批留下「`G[F ∪ D]` 与 `G[S ∪ D]` 的 MSF 同权」这个记账缺口（约 40–80 行）。本批把它补成定理：

* `roundUpdate_msf_weight_eq` — `G[preF sc k ∪ 批次]` 的任一 MSF 都等于 `preF sc (k+1)` 的权重；
* `roundUpdate_msf_weight_le` — 反过来，`preF sc (k+1)` 不重于该实例的任一生成森林；
* **`msf_weight_eq_of_union`** — `MSF(G[F ∪ D])` 与 `MSF(G[S ∪ D])` 同权（两者都同于 `preF sc (k+1)`；
  `S ∪ D` 经 `scannedUpTo_succ` 化为 `scannedUpTo sc (k+1)`）；
* **`terminal_msf_weight_eq`** — 扫完全部边后，`univ` 的任一 MSF 与 `preF sc K` 同权；
* `G4` 两条运行例。

诚实口径：这只是**权重**层面的同权（MSF 集合本身可以不同，见第 181 批）；扫描仍带 `hround`／`hband`
数据前提，驱动轮次（B1/B7）未写；B2 不变。
-/
import DLMST.KruskalProcess
import DLMST.KruskalUnique

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **轮更新实例的任一 MSF 等于新森林的权重。** -/
theorem roundUpdate_msf_weight_eq (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    (k : ℕ) {T' : Finset E}
    (hT' : IsMSFOf G (preF (G := G) sc k ∪ (sc k).toFinset) T') :
    wsum G T' = wsum G (preF (G := G) sc (k + 1)) :=
  IsMSFOf.wsum_antisymm hT' (roundUpdate_paper (G := G) sc hround hband k)

/-- **新森林不重于轮更新实例的任一生成森林。** -/
theorem roundUpdate_msf_weight_le (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    (k : ℕ) {T' : Finset E}
    (hT' : IsSpanningForestOf G (preF (G := G) sc k ∪ (sc k).toFinset) T') :
    wsum G (preF (G := G) sc (k + 1)) ≤ wsum G T' :=
  IsMSFOf.wsum_le (roundUpdate_paper (G := G) sc hround hband k) hT'

/-- **`MSF(G[F ∪ D])` 与 `MSF(G[S ∪ D])` 同权**（同一轮 `S = scannedUpTo sc k`、`F = preF sc k`）。 -/
theorem msf_weight_eq_of_union (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    (k : ℕ) {T₁ T₂ : Finset E}
    (h₁ : IsMSFOf G (preF (G := G) sc k ∪ (sc k).toFinset) T₁)
    (h₂ : IsMSFOf G (scannedUpTo sc k ∪ (sc k).toFinset) T₂) :
    wsum G T₁ = wsum G T₂ := by
  have e₁ : wsum G T₁ = wsum G (preF (G := G) sc (k + 1)) :=
    IsMSFOf.wsum_antisymm h₁ (roundUpdate_paper (G := G) sc hround hband k)
  have hM : IsMSFOf G (scannedUpTo sc k ∪ (sc k).toFinset) (preF (G := G) sc (k + 1)) := by
    rw [← scannedUpTo_succ, roundUpdate_eq (G := G) sc k]
    exact roundUpdate_MSFOf (G := G) sc hround hband k
  have e₂ : wsum G T₂ = wsum G (preF (G := G) sc (k + 1)) :=
    IsMSFOf.wsum_antisymm h₂ hM
  rw [e₁, e₂]

/-- **扫描终点的同权**：扫完全部边后，`univ` 的任一 MSF 与 `preF sc K` 同权。 -/
theorem terminal_msf_weight_eq (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    {K : ℕ} (hfull : scannedUpTo sc K = Finset.univ) {T : Finset E}
    (hT : IsMSFOf G (Finset.univ : Finset E) T) :
    wsum G T = wsum G (preF (G := G) sc K) :=
  IsMSFOf.wsum_antisymm hT (scan_msf_of_scanned_univ (G := G) sc hround hband hfull)

/-- **运行例 `G4`**：`K [0,1,2] ∅` 与 `preF scG4T 1` 同权（都是 `∅ ∪ {0,1,2}` 的 MSF）。 -/
theorem demo_G4_weight_eq :
    wsum G4 (K G4 [0, 1, 2] ∅) = wsum G4 (preF (G := G4) scG4T 1) := by
  have hband : ∀ i j, i < j → ∀ a ∈ scG4T i, ∀ b ∈ scG4T j, G4.weight a ≤ G4.weight b :=
    hband_of_threshold (G := G4) (fun i => 2 * (i : ℝ)) scG4T
      scG4T_θ_mono scG4T_lo scG4T_hi
  refine roundUpdate_msf_weight_eq (G := G4) scG4T scG4T_round hband 0 ?_
  have h0 : preF (G := G4) scG4T 0 = ∅ := preF_zero (G := G4) scG4T
  have hs : (scG4T 0).toFinset = ([0, 1, 2] : List (Fin 3)).toFinset := by
    simp [scG4T]
  rw [h0, Finset.empty_union, hs]
  exact isMSFOf_K [0, 1, 2] sorted_G4_012

/-- **运行例 `G4`**：`univ` 的任一 MSF 与 `preF scG4T 1` 同权。 -/
theorem demo_G4_terminal_weight {T : Finset (Fin 3)} (hT : IsMSFOf G4 (Finset.univ : Finset (Fin 3)) T) :
    wsum G4 T = wsum G4 (preF (G := G4) scG4T 1) := by
  have hband : ∀ i j, i < j → ∀ a ∈ scG4T i, ∀ b ∈ scG4T j, G4.weight a ≤ G4.weight b :=
    hband_of_threshold (G := G4) (fun i => 2 * (i : ℝ)) scG4T
      scG4T_θ_mono scG4T_lo scG4T_hi
  exact terminal_msf_weight_eq (G := G4) scG4T scG4T_round hband scannedUpTo_scG4T_one hT

end DLMST