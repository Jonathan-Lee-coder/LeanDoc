/-
# 第一百九十批：扫描过程的端到端装配（KruskalProcess）

第 176–189 批把 Algorithm 1 的每一块都单独机检了：前缀是所扫边集的 MSF、轮更新 `F ← MSF(G[F ∪ D])`
的支撑集与最优性、证书 `U(F) ∩ 已扫 = ∅`。本批把它们**串成一个过程**：

* `scannedUpTo_zero` — 前 0 轮什么也没扫；
* **`scan_msf_of_scanned_univ`** — 扫完全部边时 `preF sc K` 是全图 `univ` 上的 MSF；
* **`scan_unsupp_empty_of_scanned_univ`** — 同条件下 `U(preF sc K) = ∅`（Kruskal 证书在扫描终点的形态）；
* **`scan_process`** — 三合一：终点的 MSF、终点的空未支持集、以及**每一轮都是
  `preF sc (k+1) = MSF(G[preF sc k ∪ 批次 k])`**（论文 `F ← MSF(G[F ∪ D])` 的逐轮形态）；
* `scannedUpTo_scG4T_one` + `demo_G4_process` — `G4` 上单轮扫完全部边，过程结论落地。

诚实口径：这仍是**扫描层**过程——轮次表 `sc` 与分带性 `hband` 是数据前提。论文里轮次由驱动
（选 `D`、门户、子返回）产生，那一段（B1/B7）仍未写；B2 不变。
-/
import DLMST.KruskalUnion

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **前 0 轮未扫任何边。** -/
theorem scannedUpTo_zero (sc : ℕ → List E) : scannedUpTo sc 0 = (∅ : Finset E) := by
  show ((List.range 0).flatMap sc).toFinset = ∅
  simp

/-- **扫完全部边 ⟹ `preF sc K` 是全图 MSF。** -/
theorem scan_msf_of_scanned_univ (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    {K : ℕ} (hfull : scannedUpTo sc K = Finset.univ) :
    IsMSFOf G (Finset.univ : Finset E) (preF (G := G) sc K) := by
  have h := isMSFOf_preF_sorted (G := G) sc hround hband K
  rwa [hfull] at h

/-- **扫完全部边 ⟹ 终点森林未支持集为空**（第 185 批证书的扫描终点形态）。 -/
theorem scan_unsupp_empty_of_scanned_univ (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    {K : ℕ} (hfull : scannedUpTo sc K = Finset.univ) :
    unsupp G (preF (G := G) sc K) = ∅ := by
  rw [preF_eq_K_flat (G := G) sc K]
  refine K_unsupp_empty ((List.range K).flatMap sc)
    (Sorted.flatMap_range (G := G) sc hround hband K) ?_
  intro e
  have h : e ∈ scannedUpTo sc K := by rw [hfull]; exact Finset.mem_univ e
  exact List.mem_toFinset.mp (show e ∈ ((List.range K).flatMap sc).toFinset from h)

/-- **扫描过程三合一**：逐轮是 `MSF(G[F ∪ D])`，终点是全图 MSF 且 `U = ∅`。 -/
theorem scan_process (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    {K : ℕ} (hfull : scannedUpTo sc K = Finset.univ) :
    IsMSFOf G (Finset.univ : Finset E) (preF (G := G) sc K) ∧
      unsupp G (preF (G := G) sc K) = ∅ ∧
      (∀ k, k < K →
        IsMSFOf G (preF (G := G) sc k ∪ (sc k).toFinset) (preF (G := G) sc (k + 1))) :=
  ⟨scan_msf_of_scanned_univ (G := G) sc hround hband hfull,
    scan_unsupp_empty_of_scanned_univ (G := G) sc hround hband hfull,
    fun k _ => roundUpdate_paper (G := G) sc hround hband k⟩

/-- **`G4` 上第 1 轮已扫完全部边。** -/
theorem scannedUpTo_scG4T_one : scannedUpTo scG4T 1 = (Finset.univ : Finset (Fin 3)) := by
  rw [scannedUpTo_succ, scannedUpTo_zero, Finset.empty_union]
  show (scG4T 0).toFinset = Finset.univ
  decide

/-- **运行例 `G4`**：单轮扫完全部边，终点 MSF 且 `U = ∅`。 -/
theorem demo_G4_process :
    IsMSFOf G4 (Finset.univ : Finset (Fin 3)) (preF (G := G4) scG4T 1) ∧
      unsupp G4 (preF (G := G4) scG4T 1) = ∅ := by
  have hband : ∀ i j, i < j → ∀ a ∈ scG4T i, ∀ b ∈ scG4T j, G4.weight a ≤ G4.weight b :=
    hband_of_threshold (G := G4) (fun i => 2 * (i : ℝ)) scG4T
      scG4T_θ_mono scG4T_lo scG4T_hi
  exact ⟨scan_msf_of_scanned_univ (G := G4) scG4T scG4T_round hband scannedUpTo_scG4T_one,
    scan_unsupp_empty_of_scanned_univ (G := G4) scG4T scG4T_round hband scannedUpTo_scG4T_one⟩

end DLMST