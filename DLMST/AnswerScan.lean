/-
# 第一百九十二批：§4 的答案与 §3 的扫描／Kruskal 同权（AnswerScan）

§3.6–§3.7 的显示层与 §4 的塔是论文的两半。第 152 批的 `answerMST` 已有机检规格（MSF、恰 `|P|−1` 边、
`4/3`），第 11 批的 `answerMST_wsum_eq` 只对 `P = E₀ = univ` 与**绝对** `IsMSF` 陈述。本批把两半接起来：

* **`answerMST_wsum_eq_rel`** — 一般实例 `(P, E₀)` 上，答案与 `E₀` 的任一 MSF 同权（相对口径）；
* **`answerMST_wsum_eq_scan`** — 扫完全部边时，答案的权重 = §3 扫描终点森林 `preF sc K` 的权重；
* **`answerMST_wsum_eq_kruskal`** — 答案的权重 = 任一覆盖全图的排序扫描 `K G l ∅` 的权重；
* **`scan_wsum_eq_kruskal`** — 扫描终点与 Kruskal 输出同权（两者都是 `univ` 的 MSF）；
* `G4` 运行例：`answerMST` 与 `preF scG4T 1` 同权。

诚实口径：这只统一**权重**（MST 权重良定义，第 161 批）；`answerMST` 的过程由 §4 塔运行，扫描由
`sc` 数据运行，两者**不是**同一个过程（B1：§3.6 与 §4 的接口仍未接上）；B2 不变。
-/
import DLMST.Algorithm
import DLMST.KruskalWeight
import DLMST.Theorem11

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **相对口径**：一般实例 `(P, E₀)` 上，§4 的答案与 `E₀` 的任一 MSF 同权。 -/
theorem answerMST_wsum_eq_rel {P : Finset V} {E₀ : Finset E}
    (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) {T : Finset E} (hT : IsMSFOf G E₀ T) :
    wsum G (answerMST G P E₀ hPE hP hconn) = wsum G T :=
  IsMSFOf.wsum_antisymm (answerMST_isMSFOf G P E₀ hPE hP hconn) hT

/-- **§4 答案与 §3 扫描终点同权**（全图实例 `E₀ = univ`，扫描覆盖全部边）。 -/
theorem answerMST_wsum_eq_scan (P : Finset V)
    (hPE : ∀ e ∈ (Finset.univ : Finset E), G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G (Finset.univ : Finset E) u w)
    (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    {N : ℕ} (hfull : scannedUpTo sc N = Finset.univ) :
    wsum G (answerMST G P Finset.univ hPE hP hconn) = wsum G (preF (G := G) sc N) :=
  IsMSFOf.wsum_antisymm (answerMST_isMSFOf G P Finset.univ hPE hP hconn)
    (scan_msf_of_scanned_univ (G := G) sc hround hband hfull)

/-- **§4 答案与 Kruskal 输出同权**（任一覆盖全图的排序列表）。 -/
theorem answerMST_wsum_eq_kruskal (P : Finset V)
    (hPE : ∀ e ∈ (Finset.univ : Finset E), G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G (Finset.univ : Finset E) u w)
    (l : List E) (hl : Sorted G l) (hfull : ∀ e : E, e ∈ l) :
    wsum G (answerMST G P Finset.univ hPE hP hconn) = wsum G (K G l ∅) := by
  have hu : l.toFinset = (Finset.univ : Finset E) :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (hfull x)
  have hK : IsMSFOf G (Finset.univ : Finset E) (K G l ∅) := by
    rw [← hu]
    exact isMSFOf_K l hl
  exact IsMSFOf.wsum_antisymm (answerMST_isMSFOf G P Finset.univ hPE hP hconn) hK

/-- **扫描终点与 Kruskal 输出同权**：两者都是 `univ` 的 MSF。 -/
theorem scan_wsum_eq_kruskal (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b)
    {N : ℕ} (hfull : scannedUpTo sc N = Finset.univ)
    (l : List E) (hl : Sorted G l) (hlfull : ∀ e : E, e ∈ l) :
    wsum G (preF (G := G) sc N) = wsum G (K G l ∅) := by
  have hu : l.toFinset = (Finset.univ : Finset E) :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (hlfull x)
  have hK : IsMSFOf G (Finset.univ : Finset E) (K G l ∅) := by
    rw [← hu]
    exact isMSFOf_K l hl
  exact IsMSFOf.wsum_antisymm (scan_msf_of_scanned_univ (G := G) sc hround hband hfull) hK

/-- **运行例 `G4`**：§4 的答案与扫描终点 `preF scG4T 1` 同权。 -/
theorem demo_G4_answer_scan :
    wsum G4 (answerMST G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
      stop_hPE stop_hP ActivationBdDemo.G4_conn_root) = wsum G4 (preF (G := G4) scG4T 1) := by
  have hband : ∀ i j, i < j → ∀ a ∈ scG4T i, ∀ b ∈ scG4T j, G4.weight a ≤ G4.weight b :=
    hband_of_threshold (G := G4) (fun i => 2 * (i : ℝ)) scG4T
      scG4T_θ_mono scG4T_lo scG4T_hi
  exact answerMST_wsum_eq_scan (G := G4) (Finset.univ : Finset (Fin 4)) stop_hPE stop_hP
    ActivationBdDemo.G4_conn_root scG4T scG4T_round hband scannedUpTo_scG4T_one

end DLMST