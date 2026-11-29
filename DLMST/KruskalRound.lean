/-
# 第一百八十批：Algorithm 1 的轮更新 = 跨带续扫（KruskalRound）

论文 Algorithm 1 每轮做 `F ← MSF(G[F ∪ D])`（§3.4 亦然）。第 176–179 批已把「排序扫描 ⟹ `preF`
是所扫边集的 MSF」机检；本批把该更新本身落成定理：

* `roundUpdate_eq` — `preF sc (k+1) = K G (sc k) (preF sc k)`（`preF_succ` 的论文形状：新森林就是
  **从旧森林出发**扫本轮批次）；
* `roundUpdate_mono` — 旧森林 ⊆ 新森林（`K_mono`：更新只加边）；
* `roundUpdate_forest` — 新森林仍是森林（`isForest_K` + `isForest_preF`）；
* **`roundUpdate_MSFOf`** — 各轮有序且分带时，`K G (sc k) (preF sc k)` 是前 `k+1` 轮所扫边集的
  MSF（第 178 批 `isMSFOf_preF_sorted` 经 `roundUpdate_eq` 改写）；
* **`roundUpdate_threshold`** — 阈值窗口版（第 179 批 `hband_of_threshold`）；
* `G4` 运行例：`k = 0` 的更新在 `scG4T` 上落地。

诚实口径：这仍是**扫描层**的账：`MSF(G[F ∪ D])` 被实现为「从 `F` 起续扫 `D`」（论文的
`MSF` 是完整的递归子调用 Algorithm 2；本层用一次有序续扫兑现同一「exact MSF」契约），
且其最优性沿用第 178/179 批的分带/阈值前提；驱动如何选择 `D`（槽位、门户、子返回）与
`hlift` 的联合产出不在本批。B1/B2 不变。
-/
import DLMST.KruskalThreshold

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **轮更新就是续扫**：第 `k+1` 轮的森林是从旧森林出发扫第 `k` 轮批次的结果。 -/
theorem roundUpdate_eq (sc : ℕ → List E) (k : ℕ) :
    preF (G := G) sc (k + 1) = K G (sc k) (preF (G := G) sc k) :=
  preF_succ sc k

/-- 更新只加边：旧森林包含于新森林。 -/
theorem roundUpdate_mono (sc : ℕ → List E) (k : ℕ) :
    preF (G := G) sc k ⊆ K G (sc k) (preF (G := G) sc k) :=
  K_mono (sc k) (preF (G := G) sc k)

/-- 更新后的集合仍是森林。 -/
theorem roundUpdate_forest (sc : ℕ → List E) (k : ℕ) :
    IsForest G (K G (sc k) (preF (G := G) sc k)) :=
  isForest_K (sc k) (isForest_preF sc k)

/-- **Algorithm 1 的`F ← MSF(G[F ∪ D])`（分带扫描版）**：从旧森林出发扫第 `k` 轮批次，
所得森林是前 `k+1` 轮所扫边集的 MSF。 -/
theorem roundUpdate_MSFOf (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b) (k : ℕ) :
    IsMSFOf G (scannedUpTo sc (k + 1)) (K G (sc k) (preF (G := G) sc k)) := by
  rw [← roundUpdate_eq]
  exact isMSFOf_preF_sorted sc hround hband (k + 1)

/-- 阈值窗口版的轮更新。 -/
theorem roundUpdate_threshold (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (θ : ℕ → ℝ) (hmono : ∀ i j, i ≤ j → θ i ≤ θ j)
    (hlo : ∀ i, ∀ a ∈ sc i, θ i ≤ G.weight a)
    (hhi : ∀ i, ∀ a ∈ sc i, G.weight a ≤ θ (i + 1)) (k : ℕ) :
    IsMSFOf G (scannedUpTo sc (k + 1)) (K G (sc k) (preF (G := G) sc k)) :=
  roundUpdate_MSFOf sc hround (hband_of_threshold θ sc hmono hlo hhi) k

/-- **运行例 `G4`**：第 0 轮的更新（`preF 0 = ∅`，扫 `[0,1,2]`）给出全边集的 MSF。 -/
theorem demo_G4_round :
    IsMSFOf G4 (Finset.univ : Finset (Fin 3))
      (K G4 [0, 1, 2] (preF (G := G4) scG4T 0)) := by
  have h := roundUpdate_threshold (G := G4) scG4T scG4T_round (fun i => 2 * (i : ℝ))
    scG4T_θ_mono scG4T_lo scG4T_hi 0
  have h0 : preF (G := G4) scG4T 0 = ∅ := preF_zero (G := G4) scG4T
  rw [h0] at h
  rw [h0]
  have hs1 : scannedUpTo scG4T 1 = ([0, 1, 2] : List (Fin 3)).toFinset := by
    simp [scannedUpTo, scG4T]
  have hs2 : ([0, 1, 2] : List (Fin 3)).toFinset = (Finset.univ : Finset (Fin 3)) := by
    decide
  exact (hs1.trans hs2) ▸ h

end DLMST