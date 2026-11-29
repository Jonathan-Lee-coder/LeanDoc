/-
# 第一百九十三批：驱动的轮次（`scanOfSlot`）接上扫描过程（ScanBridge）

第 176–192 批的扫描过程（`scan_process`）以「轮次表 `sc` + 各轮有序 `hround` + 轮间分带 `hband`」为数据前提。
驱动侧（第 60 批前后）已经有真实的轮次表：`scanOfSlot slot P E₀ k` 把实例边按**调度槽**分轮、
轮内**按环境序排序**。本批把桥搭上：

* `sorted_of_pairwise_le` — `List.Pairwise (· ≤ ·)` + 环境序保权（`a ≤ b → w a ≤ w b`）⟹ `Sorted G`；
* **`scanOfSlot_sorted`** — `Finset.pairwise_sort` 给出 `hround`；
* **`hband_of_slot_mono`** — 槽号随权重单调（`w e < w f → slot e ≤ slot f`）⟹ 轮间分带 `hband`；
* **`scannedUpTo_scanOfSlot`** — 扫完 `t²` 轮恰覆盖整个实例 `E₀`（`scanOfSlot_sub` + `scanOfSlot_cover`）；
* **`scanOfSlot_process`** — 于是 `scan_process` 在驱动轮次上**无扫描侧前提**地落地：
  `E₀ = univ` 时终点是全图 MSF、`U = ∅`、每轮是 `F ← MSF(G[F ∪ D])`；
* `G4_hord` + `demo_G4_slot_process` — `G4` 上任意槽映射（`t = 1`）运行。

诚实口径：这是**扫描侧**的装配。闸门在：驱动如何**选** `slot`（哪一轮放哪条边、槽号随权重单调），
以及 §3.6 的子调用接口（B1/B7）——前者在本文件里是 `hmono`／`hord` 前提，后者仍未写。B2 不变。
-/
import DLMST.ScanOfSlot
import DLMST.KruskalProcess

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **Pairwise 版有序到 `Sorted`**：环境序保权时，`Pairwise (· ≤ ·)` 就是 `Sorted G`。 -/
theorem sorted_of_pairwise_le {l : List E} (hp : l.Pairwise (· ≤ ·))
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f) : Sorted G l := by
  induction l with
  | nil =>
    intro as a bs h
    exact absurd h (by simp)
  | cons c cs ih =>
    cases hp with
    | cons hhead htail =>
      intro as a bs h b hb
      cases as with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hord c b (hhead b hb)
      | cons d as' =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact ih htail as' a bs h.2 b hb

/-- **驱动轮次的每轮有序**：轮内按环境序排序 + 环境序保权。 -/
theorem scanOfSlot_sorted {t : ℕ} (slot : E → Fin (t ^ 2)) (P : Finset V) (E₀ : Finset E)
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f) :
    ∀ k, Sorted G (scanOfSlot slot P E₀ k) := by
  intro k
  unfold scanOfSlot
  split
  · exact sorted_of_pairwise_le (G := G) (Finset.pairwise_sort _ _) hord
  · exact Sorted.nil

/-- **轮间分带由槽号单调给出**：更重的边不会落在更早的轮次。 -/
theorem hband_of_slot_mono {t : ℕ} (slot : E → Fin (t ^ 2)) (P : Finset V) (E₀ : Finset E)
    (hmono : ∀ e f : E, G.weight e < G.weight f → slot e ≤ slot f) :
    ∀ i j, i < j → ∀ a ∈ scanOfSlot slot P E₀ i, ∀ b ∈ scanOfSlot slot P E₀ j,
      G.weight a ≤ G.weight b := by
  intro i j hij a ha b hb
  obtain ⟨hi, hsa⟩ := scanOfSlot_slot slot P E₀ i ha
  obtain ⟨hj, hsb⟩ := scanOfSlot_slot slot P E₀ j hb
  by_contra hlt
  have hba : G.weight b < G.weight a := lt_of_not_ge hlt
  have hle : slot b ≤ slot a := hmono b a hba
  rw [hsb, hsa] at hle
  have hv : j ≤ i := hle
  omega

/-- **扫完 `t²` 轮恰覆盖整个实例。** -/
theorem scannedUpTo_scanOfSlot {t : ℕ} (slot : E → Fin (t ^ 2)) (P : Finset V) (E₀ : Finset E) :
    scannedUpTo (scanOfSlot slot P E₀) (t ^ 2) = E₀ := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro e he
    obtain ⟨k, -, hek⟩ :=
      List.mem_flatMap.mp (List.mem_toFinset.mp
        (show e ∈ ((List.range (t ^ 2)).flatMap (scanOfSlot slot P E₀)).toFinset from he))
    exact scanOfSlot_sub slot P E₀ k hek
  · intro e he
    obtain ⟨k, hk, hek⟩ := scanOfSlot_cover slot P E₀ he
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hek⟩)

/-- **驱动轮次上的扫描过程**：`E₀ = univ` 时，`scan_process` 的三项结论无扫描侧前提成立。 -/
theorem scanOfSlot_process {t : ℕ} (slot : E → Fin (t ^ 2))
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f)
    (hmono : ∀ e f : E, G.weight e < G.weight f → slot e ≤ slot f) (P : Finset V) :
    IsMSFOf G (Finset.univ : Finset E)
        (preF (G := G) (scanOfSlot slot P (Finset.univ : Finset E)) (t ^ 2)) ∧
      unsupp G (preF (G := G) (scanOfSlot slot P (Finset.univ : Finset E)) (t ^ 2)) = ∅ ∧
      (∀ k, k < t ^ 2 → IsMSFOf G
        (preF (G := G) (scanOfSlot slot P (Finset.univ : Finset E)) k ∪
          (scanOfSlot slot P (Finset.univ : Finset E) k).toFinset)
        (preF (G := G) (scanOfSlot slot P (Finset.univ : Finset E)) (k + 1))) := by
  have hfull : scannedUpTo (scanOfSlot slot P (Finset.univ : Finset E)) (t ^ 2)
      = Finset.univ :=
    scannedUpTo_scanOfSlot slot P Finset.univ
  exact scan_process (G := G) (scanOfSlot slot P (Finset.univ : Finset E))
    (scanOfSlot_sorted slot P Finset.univ hord)
    (hband_of_slot_mono slot P Finset.univ hmono) hfull

/-- **`G4` 的环境序保权**：`0 ↦ 1`、`1 ↦ 1`、`2 ↦ 2` 单调。 -/
theorem G4_hord : ∀ e f : Fin 3, e ≤ f → G4.weight e ≤ G4.weight f := by
  intro e f hef
  have h : (e : ℕ) ≤ (f : ℕ) := hef
  fin_cases e <;> fin_cases f <;> norm_num [G4_w0, G4_w1, G4_w2] at *

/-- **运行例 `G4`**：`t = 1`，任意槽映射（只有一个槽），过程三项结论成立。 -/
theorem demo_G4_slot_process (slot : Fin 3 → Fin (1 ^ 2)) :
    IsMSFOf G4 (Finset.univ : Finset (Fin 3))
        (preF (G := G4) (scanOfSlot slot (Finset.univ : Finset (Fin 4))
          (Finset.univ : Finset (Fin 3))) (1 ^ 2)) ∧
      unsupp G4 (preF (G := G4) (scanOfSlot slot (Finset.univ : Finset (Fin 4))
        (Finset.univ : Finset (Fin 3))) (1 ^ 2)) = ∅ := by
  have hmono : ∀ e f : Fin 3, G4.weight e < G4.weight f → slot e ≤ slot f := by
    intro e f _
    exact Fin.le_def.mpr (by
      have h1 := (slot e).isLt
      have h2 := (slot f).isLt
      omega)
  have h := scanOfSlot_process (G := G4) slot G4_hord hmono
    (Finset.univ : Finset (Fin 4))
  exact ⟨h.1, h.2.1⟩

end DLMST