/-
# 第一百八十八批：轻边分量一致——支持的等价（KruskalBelow）

Fact 2.5（第 43 批 `IsMSFOf.below_span`）只说一个方向：`G[S]` 在阈值 `θ` 上连通 ⟹ `MSF(G[S])`
在同一阈值上连通。反方向平凡（`T≤θ ⊆ S≤θ`），合起来是**轻边分量逐阈值完全一致**。本批机检：

* `belowLe_subset`／`belowLe_conn_mono` — 阈值子集的单调性；
* **`IsMSFOf.below_span_iff`** — `Conn (S≤θ) u v ↔ Conn (T≤θ) u v`（Fact 2.5 的等价形态）；
* **`IsMSFOf.supported_iff`** — `supported G S e ↔ supported G T e`：MSF 与实例在各阈值上的
  支持完全相同（`θ = w(e)` 的特例）；
* **`preF_supported_iff`** — 分带扫描的 `preF sc k` 与已扫集 `scannedUpTo sc k` 支持完全一致：
  §3.2 的「`F` 是它所由构造的边集的证书」的**双向**形态；
* `K_supported_iff` — 单列表版本；
* `G4` 运行例。

诚实口径：这是分量/支持的等价，不是权重等价；`G[F ∪ D]` 与 `G[S ∪ D]` 的 MSF **同权**还需
「加同一 `D` 后分量仍一致」一步（约 100–200 行），未写。B1/B2 不变。
-/
import DLMST.KruskalAbsorb

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **阈值子集随边集单调**：`T ⊆ S` 时 `T≤θ ⊆ S≤θ`。 -/
theorem belowLe_subset_of_subset {S T : Finset E} (h : T ⊆ S) (θ : ℝ) :
    belowLe G T θ ⊆ belowLe G S θ :=
  Finset.filter_subset_filter _ h

/-- 阈值子集上的连通性随边集单调。 -/
theorem belowLe_conn_mono {S T : Finset E} (h : T ⊆ S) {θ : ℝ} {u v : V}
    (hc : Conn G (belowLe G T θ) u v) : Conn G (belowLe G S θ) u v :=
  Conn.mono (belowLe_subset_of_subset h θ) hc

/-- **轻边分量一致**（Fact 2.5 的等价形态）：MSF 与实例在每个阈值上连通同样的点对。 -/
theorem IsMSFOf.below_span_iff {S T : Finset E} (hT : IsMSFOf G S T) {θ : ℝ} {u v : V} :
    Conn G (belowLe G S θ) u v ↔ Conn G (belowLe G T θ) u v :=
  ⟨fun h => IsMSFOf.below_span hT h, fun h => belowLe_conn_mono hT.1.2.1 h⟩

/-- **支持的等价**：MSF 与实例在各阈值（这里是 `w(e)`）上的支持完全相同。 -/
theorem IsMSFOf.supported_iff {S T : Finset E} (hT : IsMSFOf G S T) {e : E} :
    supported G S e ↔ supported G T e :=
  IsMSFOf.below_span_iff hT

/-- **`preF` 与其已扫集支持一致**：§3.2 证书的双向形态。 -/
theorem preF_supported_iff (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    (k : ℕ) {e : E} :
    supported G (preF (G := G) sc k) e ↔ supported G (scannedUpTo sc k) e :=
  (IsMSFOf.supported_iff (isMSFOf_preF_sorted sc hround hband k)).symm

/-- **扫描森林与所扫列表支持一致**。 -/
theorem K_supported_iff (l : List E) (hsorted : Sorted G l) {e : E} :
    supported G (K G l ∅) e ↔ supported G l.toFinset e :=
  (IsMSFOf.supported_iff (isMSFOf_K l hsorted)).symm

/-- **运行例 `G4`**：全边集上的支持等价于 `K` 上的支持。 -/
theorem demo_G4_supported_iff {e : Fin 3} :
    supported G4 (K G4 [0, 1, 2] ∅) e ↔ supported G4 (Finset.univ : Finset (Fin 3)) e := by
  have hu : ([0, 1, 2] : List (Fin 3)).toFinset = (Finset.univ : Finset (Fin 3)) := by decide
  rw [← hu]
  exact K_supported_iff [0, 1, 2] sorted_G4_012

end DLMST