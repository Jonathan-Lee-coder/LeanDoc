import DLMST.Algorithm
import DLMST.TowerDepth

/-!
# 第一百五十四批：算法对象的量化规格——工作量、对数深度

第 152 批把 §4 收成 `stopIndex`／`answerMST`，规格只有「MSF、恰 `|P|−1` 边、`4/3`」；第 150
批的计数界 `3·totalWork ≤ 4|P| + 3·D·|E₀|` 与第 141 批的激活机制当时还是以 `D` 为参数的定理。
本批把它们接到算法自己的深度 `stopIndex` 上：

* `stopIndex_hnext`／`stopIndex_hact`：停机前的每层第一相不跨连（`Nat.find` 最小性），
  激活由此推出——不再有任何以 `D` 为自由参数的假设；
* `stopIndex_work`：`3·totalWork(stopIndex) ≤ 4|P| + 3·stopIndex·|E₀|`；
* `stopIndex_work_stopDepth`：把 `stopIndex` 换成上界 `log₄|P| + 1`；
* `stopIndex_count`／`stopIndex_pow_le`／`stopIndex_le_log`：停机层的四分收缩
  `4^stopIndex·|V_stop| ≤ |P|`，因而 `4^stopIndex ≤ |P|`、`stopIndex ≤ log₄|P|`；
* `answerMST_spec_work`：五条规格合一（MSF、树、深度 ≤ `stopDepth`、`4^深度 ≤ |P|`、工作量界）。

边界（记账，重要）：`totalWork` 是**条目触碰计数模型**，不是 RAM 模型——「线性时间」在这里的
含义是「`(4/3)|P| + 3(log₄|P|+1)|E₀|` 次触碰」（B2 不变）。§3.6 接口（B1）与一般 Lemma 3.7 不变。
-/
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

namespace DLMST

open Classical

variable {G : WGraph V E} {P : Finset V} {E₀ : Finset E}

/-- **停机前每层的第一相都不跨连**（`Nat.find` 的最小性）。 -/
theorem stopIndex_hnext (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    ∀ d < stopIndex G P E₀ hPE hP hconn,
      2 ≤ compCountOn (lvlGraph G P E₀ d) (lvlVerts G P E₀ d)
        (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1) := by
  intro d hd
  have hnot := Nat.find_min (stopEx G P E₀ hPE hP hconn) hd
  have hns : ¬ ∀ u ∈ lvlVerts G P E₀ d, ∀ w ∈ lvlVerts G P E₀ d,
      Conn (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) 1) u w :=
    fun hsp => hnot ⟨le_trans (le_of_lt hd) (stopIndex_le G P E₀ hPE hP hconn), hsp⟩
  exact two_le_compCountOn_of_not_spans (Finset.card_pos.mp (lvlVerts_pos hP d)) hns

/-- **停机前的激活由连通性推出**：没有自由深度参数。 -/
theorem stopIndex_hact (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    ∀ (d i : ℕ), d < stopIndex G P E₀ hPE hP hconn → i < 2 →
      ∀ v ∈ lvlVerts G P E₀ d,
        ∃ e ∈ lvlE G P E₀ d,
          leaves (lvlGraph G P E₀ d) (phaseChain (lvlGraph G P E₀ d) (lvlE G P E₀ d) i) v e :=
  tower_hact_bd_of_root_conn hPE _ hconn (hc_of_phase1 _ (stopIndex_hnext hPE hP hconn))

/-- **工作量界，落在算法自己的深度上**。 -/
theorem stopIndex_work (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    3 * totalWork (G := G) P E₀ (stopIndex G P E₀ hPE hP hconn) ≤
      4 * P.card + 3 * (stopIndex G P E₀ hPE hP hconn * E₀.card) :=
  tower_work_le_bd hPE _ (stopIndex_hact hPE hP hconn) le_rfl

/-- **工作量界，用深度上界**：`3·totalWork ≤ 4|P| + 3·(log₄|P|+1)·|E₀|`。 -/
theorem stopIndex_work_stopDepth (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    3 * totalWork (G := G) P E₀ (stopIndex G P E₀ hPE hP hconn) ≤
      4 * P.card + 3 * (stopDepth P * E₀.card) := by
  have h1 := stopIndex_work (G := G) (P := P) (E₀ := E₀) hPE hP hconn
  have h2 : stopIndex G P E₀ hPE hP hconn * E₀.card ≤ stopDepth P * E₀.card :=
    Nat.mul_le_mul_right _ (stopIndex_le G P E₀ hPE hP hconn)
  omega

/-- **停机层仍满足四分收缩**：`4^stopIndex·|V_stop| ≤ |P|`。 -/
theorem stopIndex_count (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    4 ^ (stopIndex G P E₀ hPE hP hconn) *
        (lvlVerts G P E₀ (stopIndex G P E₀ hPE hP hconn)).card ≤ P.card :=
  four_pow_mul_lvlVerts_le_of_lt hPE (stopIndex_hact hPE hP hconn) _ le_rfl

/-- **对数深度**：`4^stopIndex ≤ |P|`。 -/
theorem stopIndex_pow_le (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    4 ^ (stopIndex G P E₀ hPE hP hconn) ≤ P.card := by
  have hc := stopIndex_count (G := G) (P := P) (E₀ := E₀) hPE hP hconn
  have hpos : 0 < (lvlVerts G P E₀ (stopIndex G P E₀ hPE hP hconn)).card :=
    lvlVerts_pos hP _
  calc 4 ^ (stopIndex G P E₀ hPE hP hconn)
      = 4 ^ (stopIndex G P E₀ hPE hP hconn) * 1 := (Nat.mul_one _).symm
    _ ≤ 4 ^ (stopIndex G P E₀ hPE hP hconn) *
          (lvlVerts G P E₀ (stopIndex G P E₀ hPE hP hconn)).card :=
        Nat.mul_le_mul_left _ hpos
    _ ≤ P.card := hc

/-- **`stopIndex ≤ log₄|P|`**（由 `4^stopIndex ≤ |P|`）。 -/
theorem stopIndex_le_log (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    stopIndex G P E₀ hPE hP hconn ≤ Nat.log 4 P.card :=
  Nat.le_log_of_pow_le (by norm_num) (stopIndex_pow_le hPE hP hconn)

/-- **五条规格合一**：MSF、恰 `|P|−1` 边、深度 ≤ `log₄|P|+1`、`4^深度 ≤ |P|`、工作量界。 -/
theorem answerMST_spec_work (hPE : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP : 0 < P.card)
    (hconn : ∀ u ∈ P, ∀ w ∈ P, Conn G E₀ u w) :
    IsMSFOf G E₀ (answerMST G P E₀ hPE hP hconn) ∧
      (answerMST G P E₀ hPE hP hconn).card = P.card - 1 ∧
      stopIndex G P E₀ hPE hP hconn ≤ stopDepth P ∧
      4 ^ (stopIndex G P E₀ hPE hP hconn) ≤ P.card ∧
      3 * totalWork (G := G) P E₀ (stopIndex G P E₀ hPE hP hconn) ≤
        4 * P.card + 3 * (stopDepth P * E₀.card) :=
  ⟨answerMST_isMSFOf G P E₀ hPE hP hconn,
    answerMST_card G P E₀ hPE hP hconn,
    stopIndex_le G P E₀ hPE hP hconn,
    stopIndex_pow_le hPE hP hconn,
    stopIndex_work_stopDepth hPE hP hconn⟩

namespace AlgorithmWorkDemo

/-- `G4` 上：工作量 ≤ `16 + 3·(2·3)`（`stopDepth univ = 2`）。 -/
theorem G4_work :
    3 * totalWork (G := G4) (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
        (stopIndex G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
          stop_hPE stop_hP ActivationBdDemo.G4_conn_root) ≤ 4 * 4 + 3 * (2 * 3) := by
  have h := stopIndex_work_stopDepth (G := G4) (P := Finset.univ) (E₀ := Finset.univ)
    stop_hPE stop_hP ActivationBdDemo.G4_conn_root
  have hsd : stopDepth (Finset.univ : Finset (Fin 4)) = 2 := by decide
  simp only [Finset.card_univ, Fintype.card_fin, hsd] at h
  exact h

/-- `G4` 上：`4^stopIndex ≤ 4`。 -/
theorem G4_pow :
    4 ^ (stopIndex G4 (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3))
        stop_hPE stop_hP ActivationBdDemo.G4_conn_root) ≤ 4 := by
  have h := stopIndex_pow_le (G := G4) (P := Finset.univ) (E₀ := Finset.univ)
    stop_hPE stop_hP ActivationBdDemo.G4_conn_root
  simpa only [Finset.card_univ, Fintype.card_fin] using h

end AlgorithmWorkDemo

end DLMST