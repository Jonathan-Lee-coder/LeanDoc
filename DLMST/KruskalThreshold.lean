/-
# 第一百七十九批：阈值分带——轮间的权重次序由窗口给出（KruskalThreshold）

第 178 批的 `hband`（`i < j` 时第 `i` 轮的每条都不重于第 `j` 轮的每条）在论文里不是假设：
§3.4 的 `D` 集按权取阈，第 `i` 轮只扫落在窗口 `[θ i, θ (i+1)]` 内的边。本批把这个窗口结构写出来，
证明它**蕴含**分带，从而第 178 批的整段合成在阈值数据上无条件成立：

* `hband_of_threshold` — `θ` 单增、每轮边落在 `[θ i, θ (i+1)]` 内 ⟹ 分带；
* **`isMSFOf_preF_threshold`** — 各轮有序 + 阈值窗口 ⟹ `preF sc k` 是 `scannedUpTo sc k` 的 MSF；
* `G4` 运行例：`θ i = 2i`、单轮 `[0,1,2]`（权重 `1,1,2` 落在 `[0,2]`）。

诚实口径：这把第 178 批的 `hband` 换成了更接近论文的窗口条件（仍以 `hlo`/`hhi` 形式对每轮陈述，
即「该轮扫的每条都落在窗口内」——这是驱动扫描表的定义性事实，未从 `scanOfSlot` 的排序过程逐条推出）。
B1/B2 不变。
-/
import DLMST.KruskalBanded

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **阈值窗口蕴含分带**：`θ` 单增、第 `i` 轮的边都在 `[θ i, θ (i+1)]` 内 ⟹ 轮次间逐对不增。 -/
theorem hband_of_threshold (θ : ℕ → ℝ) (sc : ℕ → List E)
    (hmono : ∀ i j, i ≤ j → θ i ≤ θ j)
    (hlo : ∀ i, ∀ a ∈ sc i, θ i ≤ G.weight a)
    (hhi : ∀ i, ∀ a ∈ sc i, G.weight a ≤ θ (i + 1)) :
    ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b := by
  intro i j hij a ha b hb
  calc G.weight a ≤ θ (i + 1) := hhi i a ha
    _ ≤ θ j := hmono (i + 1) j (by omega)
    _ ≤ G.weight b := hlo j b hb

/-- **阈值扫描的 `preF` 是所扫边集的 MSF**：第 178 批的合成，分带由窗口推出。 -/
theorem isMSFOf_preF_threshold (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (θ : ℕ → ℝ) (hmono : ∀ i j, i ≤ j → θ i ≤ θ j)
    (hlo : ∀ i, ∀ a ∈ sc i, θ i ≤ G.weight a)
    (hhi : ∀ i, ∀ a ∈ sc i, G.weight a ≤ θ (i + 1)) (k : ℕ) :
    IsMSFOf G (scannedUpTo sc k) (preF (G := G) sc k) :=
  isMSFOf_preF_sorted sc hround (hband_of_threshold θ sc hmono hlo hhi) k

/-- 运行例用的扫描表：第 0 轮扫 `[0,1,2]`，其余轮为空。 -/
def scG4T : ℕ → List (Fin 3) := fun k => if k = 0 then [0, 1, 2] else []

/-- 运行例扫描表逐轮有序。 -/
theorem scG4T_round : ∀ k, Sorted G4 (scG4T k) := by
  intro k
  by_cases hk : k = 0
  · subst hk
    simpa [scG4T] using sorted_G4_012
  · change Sorted G4 (if k = 0 then [0, 1, 2] else [])
    split
    · rename_i h; exact absurd h hk
    · exact Sorted.nil

/-- 运行例阈值 `θ i = 2i` 单增。 -/
theorem scG4T_θ_mono : ∀ i j : ℕ, i ≤ j → 2 * (i : ℝ) ≤ 2 * (j : ℝ) := by
  intro i j hij
  have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  linarith

/-- 运行例的窗口下界：第 `i` 轮边不轻于 `θ i = 2i`。 -/
theorem scG4T_lo : ∀ i, ∀ a ∈ scG4T i, 2 * (i : ℝ) ≤ G4.weight a := by
  intro i a ha
  by_cases hi : i = 0
  · subst hi
    have h0 : (0 : ℝ) ≤ G4.weight a := by
      fin_cases a <;> simp [G4_w0, G4_w1, G4_w2]
    norm_num
    exact h0
  · simp [scG4T, hi] at ha

/-- 运行例的窗口上界：第 `i` 轮边不重于 `θ (i+1) = 2(i+1)`。 -/
theorem scG4T_hi : ∀ i, ∀ a ∈ scG4T i, G4.weight a ≤ 2 * ((i + 1 : ℕ) : ℝ) := by
  intro i a ha
  by_cases hi : i = 0
  · subst hi
    have hle : G4.weight a ≤ (2 : ℝ) := by
      fin_cases a <;> norm_num [G4_w0, G4_w1, G4_w2]
    norm_num
    exact hle
  · simp [scG4T, hi] at ha

/-- **运行例 `G4`**：窗口 `θ i = 2i`，单轮 `[0,1,2]`（权重 `1,1,2`）落在 `[0,2]`，
`preF` 是全边集的 MSF。 -/
theorem demo_G4_threshold :
    IsMSFOf G4 (Finset.univ : Finset (Fin 3)) (preF (G := G4) scG4T 1) := by
  have h := isMSFOf_preF_threshold scG4T scG4T_round (fun i => 2 * (i : ℝ))
    scG4T_θ_mono scG4T_lo scG4T_hi 1
  have hs1 : scannedUpTo scG4T 1 = ([0, 1, 2] : List (Fin 3)).toFinset := by
    simp [scannedUpTo, scG4T]
  have hs2 : ([0, 1, 2] : List (Fin 3)).toFinset = (Finset.univ : Finset (Fin 3)) := by
    decide
  exact (hs1.trans hs2) ▸ h

end DLMST