/-
# 第一百八十二批：森林为所扫边集作保（KruskalCertify）

§3.3 用「森林 `F` 是它由之构造的边集的证书」：被扫过的每条边都由 `F` 的轻边连通。这条在
第 177 批之后是 Fact 2.5（`IsMSFOf.supported_of`）加一句自明的事实——边自己在自己的轻边集里
（`supported_of_mem`，`Filtering.lean`）。本批把它接到扫描与轮更新上：

* **`K_supported_of_mem`** — 排序扫描的 `K G l ∅` 支持 `l` 的每条边；
* **`preF_supported_of_scanned`** — 各轮有序 + 分带 ⟹ `preF sc k` 支持前 `k` 轮扫过的每条边；
* **`preF_supported_of_threshold`** — 同上，分带换成阈值窗口；
* **`batch_supported_of_round`** — 本轮更新后的森林支持本轮批次 `sc k`；
* `unsupp_inter_scanned_empty` / `unsupp_inter_round_empty` — 相应改写为 §1.2 的 `U(F)`：
  前 `k` 轮扫过的边（本轮批次）与更新后森林的未支持集**不相交**；
* `G4` 运行例：全边集都被支持。

诚实口径：这说的是「已扫集的边不被 `U` 记」，即 §3.2 更新后 `U(F) ∩ D = ∅` 的扫描层形态；
未支持边只可能来自**未扫**的边或驱动的其它来源。驱动仍要自选批次与门户，B1/B2 不变。
-/
import DLMST.KruskalRound

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **扫描森林支持它扫过的每条边**：`K G l ∅` 是 `l` 的 MSF，边 `e ∈ l` 由 `l` 的轻边连通，
故由 MSF 的轻边连通（Fact 2.5）。 -/
theorem K_supported_of_mem (l : List E) (hsorted : Sorted G l) {e : E}
    (he : e ∈ l.toFinset) : supported G (K G l ∅) e :=
  IsMSFOf.supported_of (isMSFOf_K l hsorted) (supported_of_mem he)

/-- **分带扫描的 `preF` 为前 `k` 轮所扫边集作保。** -/
theorem preF_supported_of_scanned (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    {k : ℕ} {e : E} (he : e ∈ scannedUpTo sc k) : supported G (preF (G := G) sc k) e :=
  IsMSFOf.supported_of (isMSFOf_preF_sorted sc hround hband k) (supported_of_mem he)

/-- **阈值窗口版的证书**：分带由窗口推出，其余相同。 -/
theorem preF_supported_of_threshold (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (θ : ℕ → ℝ) (hmono : ∀ i j, i ≤ j → θ i ≤ θ j)
    (hlo : ∀ i, ∀ a ∈ sc i, θ i ≤ G.weight a)
    (hhi : ∀ i, ∀ a ∈ sc i, G.weight a ≤ θ (i + 1))
    {k : ℕ} {e : E} (he : e ∈ scannedUpTo sc k) : supported G (preF (G := G) sc k) e :=
  IsMSFOf.supported_of
    (isMSFOf_preF_threshold sc hround θ hmono hlo hhi k) (supported_of_mem he)

/-- **轮更新后的森林支持本轮批次。** -/
theorem batch_supported_of_round (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    (k : ℕ) {e : E} (he : e ∈ (sc k).toFinset) :
    supported G (K G (sc k) (preF (G := G) sc k)) e := by
  have hmem : e ∈ scannedUpTo sc (k + 1) :=
    List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega),
        List.mem_toFinset.mp (show e ∈ (sc k).toFinset from he)⟩)
  exact IsMSFOf.supported_of (roundUpdate_MSFOf sc hround hband k) (supported_of_mem hmem)

/-- **前 `k` 轮扫过的边不与更新后森林的 `U` 相交**（§3.2 的 `U(F) ∩ D = ∅`，扫描层）。 -/
theorem unsupp_inter_scanned_empty (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b) (k : ℕ) :
    unsupp G (preF (G := G) sc k) ∩ scannedUpTo sc k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [Finset.mem_inter, mem_unsupp] at he
  exact he.1 (preF_supported_of_scanned sc hround hband he.2)

/-- **本轮批次不与更新后森林的 `U` 相交。** -/
theorem unsupp_inter_round_empty (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b) (k : ℕ) :
    unsupp G (K G (sc k) (preF (G := G) sc k)) ∩ (sc k).toFinset = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [Finset.mem_inter, mem_unsupp] at he
  exact he.1 (batch_supported_of_round sc hround hband k he.2)

/-- **运行例 `G4`**：单轮扫全边集，全边集都被 `K` 支持。 -/
theorem demo_G4_supported : ∀ e : Fin 3, supported G4 (K G4 [0, 1, 2] ∅) e := by
  intro e
  refine K_supported_of_mem [0, 1, 2] sorted_G4_012 ?_
  have hu : ([0, 1, 2] : List (Fin 3)).toFinset = (Finset.univ : Finset (Fin 3)) := by decide
  rw [hu]
  exact Finset.mem_univ e

/-- **运行例 `G4`**：全边集都支持后，`U` 与全边集不相交。 -/
theorem demo_G4_unsupp_inter_empty :
    unsupp G4 (K G4 [0, 1, 2] ∅) ∩ (Finset.univ : Finset (Fin 3)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [Finset.mem_inter, mem_unsupp] at he
  exact he.1 (demo_G4_supported e)

end DLMST