/-
# 第一百八十三批：未支持边只在未扫处（KruskalUnsupp）

第 182 批证明扫描森林支持前 `k` 轮扫过的每条边。把这句话取补，就是 §3.2 记账的形态：
**更新后森林的未支持集 `U(F)` 只可能落在尚未扫描的边上**。本批机检：

* `supported_mono`（沿用第 125 批 `ProjectRule`）— `F ⊆ F'` 保持支持（轻边集随森林单调）；
* `preF_supported_mono` / **`preF_supported_of_scanned_le`** — 第 `j` 轮的支持跨到任何后来的 `k ≥ j`；
* **`unsupp_subset_compl`** — `unsupp (preF sc k) ⊆ univ \ scannedUpTo sc k`；
* `card_unsupp_le` — 计数形态：`|U(preF sc k)| ≤ |E| − |前 k 轮所扫|`；
* **`unsupp_eq_empty_of_scanned_univ`** — 扫完全部边后 `U = ∅`（本文 §3.3 证书的终态）；
* `G4` 运行例。

诚实口径：这是「扫描层 `U`」——`unsupp` 对**全边集**取未支持者，本批说明扫完之后它清空；
但 §3.4 驱动的 `U` 还含子调用归还前不可及的边，那部分不在本批（B1/B7）。B1/B2 不变。
-/
import DLMST.KruskalCertify
import DLMST.ProjectRule

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **支持跨轮保持**：`preF` 单调，故第 `j` 轮的支持在第 `k ≥ j` 轮仍成立。 -/
theorem preF_supported_mono (sc : ℕ → List E) {j k : ℕ} (hjk : j ≤ k) {e : E}
    (he : supported G (preF (G := G) sc j) e) :
    supported G (preF (G := G) sc k) e :=
  supported_mono (preF_mono sc hjk) he

/-- **扫过的边一直被支持**：第 `j` 轮扫过的边，在任何 `k ≥ j` 的森林里都被支持。 -/
theorem preF_supported_of_scanned_le (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    {j k : ℕ} (hjk : j ≤ k) {e : E} (he : e ∈ scannedUpTo sc j) :
    supported G (preF (G := G) sc k) e :=
  preF_supported_mono sc hjk (preF_supported_of_scanned sc hround hband he)

/-- **`U` 只落在未扫处**：前 `k` 轮之后的未支持边都在未扫描的补集里。 -/
theorem unsupp_subset_compl (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b) (k : ℕ) :
    unsupp G (preF (G := G) sc k) ⊆ (Finset.univ : Finset E) \ scannedUpTo sc k := by
  intro e he
  rw [mem_unsupp] at he
  exact Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ e, fun hsc => he (preF_supported_of_scanned sc hround hband hsc)⟩

/-- **计数形态**：`|U(preF sc k)| ≤ |E| − |前 k 轮所扫边数|`。 -/
theorem card_unsupp_le (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b) (k : ℕ) :
    (unsupp G (preF (G := G) sc k)).card ≤ Fintype.card E - (scannedUpTo sc k).card := by
  have h := Finset.card_le_card (unsupp_subset_compl sc hround hband k)
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at h
  exact h

/-- **扫完全部边后 `U = ∅`**：证书的终态。 -/
theorem unsupp_eq_empty_of_scanned_univ (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    {k : ℕ} (hU : scannedUpTo sc k = (Finset.univ : Finset E)) :
    unsupp G (preF (G := G) sc k) = ∅ := by
  have h := unsupp_inter_scanned_empty sc hround hband k
  rwa [hU, Finset.inter_univ] at h

/-- **运行例 `G4`**：单轮扫完全部边，未支持集为空。 -/
theorem demo_G4_unsupp_empty : unsupp G4 (K G4 [0, 1, 2] ∅) = ∅ := by
  have hu : ([0, 1, 2] : List (Fin 3)).toFinset = (Finset.univ : Finset (Fin 3)) := by decide
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_unsupp] at he
  exact he (by rw [hu] at *; exact demo_G4_supported e)

end DLMST