/-
# 第四百三十三批：全算法计数账（DrvRam）

② 把第 432 批「每份调用的扫描账单」沿 §3.6 递归的各层求和。B 预算用 348 批的
`work_linear_of_driver_lite`（§3.6 的工作量线性界）作入口，计数账用 432 批的
`DriverLite.scan_cost_le`（每份调用 `≤ 4|E₀| + |V|·log₂|V|`）与 `scan_cost_le_logStar`。

* `scanBill`／`callBill`（单实例/按实例的扫描轨迹代价）、`callBill_le_verts`（`P = ∅` 时账单为 0，
  否则 `|P| ≥ 1`）——把每份账单摊到**顶点**上，层和即可用 `verts`／`edges` 计量；
* `level_bill_le`／`level_bill_le_logStar`：`Σ_{a∈insts} 账单 ≤ 4·edges + K·verts`；
* `family_bill_le`／`family_bill_le_logStar`：对 `Finset.range D` 逐层求和 `≤ (4+K)·Σ(verts+edges)`；
* `family_bill_real_le`／`_logStar`：给定实数层和界 `B`，计数账 `≤ (4+K)·B`；
* `whole_algo_bill_log2`／`whole_algo_bill_logStar`：以 348 批的 `work_linear_of_driver_lite`
  为 `B` 的实例，得到全算法计数账。

**边界（诚实）**：本批的记账是「环境顶点型 `V` 上的并查集」计数模型（**自建实现层**；论文无并查集）：每份调用的并查集
账单确实含 `|V|·log₂|V|` 项（`rankBudget` 的上限是环境 `|V|`，`initLSS` 处 `rankUsed = 0`），
因此逐层求和后总量是 `(4 + |V|log₂|V|) × §3.6 工作量` 的量级。**口径（诚实）**：论文没有并查集，
只数比较与成功测试，线性经 [PR02] 归约；本层是自建的可选实现记账，其 log 因子是实现选择的产物，
不构成论文线性证明的一环。若要收紧计数账，需把每份调用的并查集建在子实例的顶点子类型上（`LSS ↾ P_a`），本批
未建该层（诚实记为未写项，非替代方案）。常数未优化；`MassInv` 由 432 批 `initLSS` 在扫描
层落地；义务 4 按约定排除。

机检结果：`lake env lean` 通过，无 `sorry`。
-/
import DLMST.ScanUF
import DLMST.DriverLiteDerived

namespace DLMST

open Session

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  [Nonempty E] {G : WGraph V E}

namespace AlgoBill

/-- 一份驱动实例的扫描轨迹代价（第 432 批的 `scanTrace`，从 `initLSS` 出发）。 -/
noncomputable def scanBill {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverLite G P E₀ t) : ℕ :=
  (scanTrace G (initLSS (V := V)) R.flat).2.cost

/-- 按实例的账单（实例自带其驱动）。 -/
noncomputable def callBill {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (a : Inst V E) : ℕ :=
  scanBill (DL a.1 a.2)

/-- **单份账单（`log₂` 形）**：`≤ 4|E₀| + |V|·log₂|V|`。 -/
theorem scanBill_le {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverLite G P E₀ t) :
    scanBill R ≤ 4 * E₀.card + Fintype.card V * Nat.log2 (Fintype.card V) :=
  DriverLite.scan_cost_le R

/-- **单份账单（`log*` 形）**。 -/
theorem scanBill_le_logStar {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverLite G P E₀ t) :
    scanBill R
      ≤ 4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
        + 3 * E₀.card * (2 * lgStar (Fintype.card V) + 3) :=
  DriverLite.scan_cost_le_logStar R

/-- 按实例的账单（`log₂` 形）。 -/
theorem callBill_le {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) (a : Inst V E) :
    callBill DL a ≤ 4 * a.2.card + Fintype.card V * Nat.log2 (Fintype.card V) :=
  scanBill_le (DL a.1 a.2)

/-- 按实例的账单（`log*` 形）。 -/
theorem callBill_le_logStar {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) (a : Inst V E) :
    callBill DL a
      ≤ 4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
        + 3 * a.2.card * (2 * lgStar (Fintype.card V) + 3) :=
  scanBill_le_logStar (DL a.1 a.2)


/-- 空端口集实例的账单为零：此时 `E₀ = ∅`（`hends`），扫空表代价 0。 -/
theorem callBill_eq_zero_of_empty {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    {a : Inst V E} (hP : a.1 = ∅) : callBill DL a = 0 := by
  have hE : a.2 = ∅ := by
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have h := (DL a.1 a.2).hends e he
    rw [hP] at h
    exact Finset.notMem_empty (G.src e) h.1
  have hflat : (DL a.1 a.2).flat = [] := by
    apply List.length_eq_zero_iff.mp
    rw [DriverLite.flat_length, hE, Finset.card_empty]
  show scanBill (DL a.1 a.2) = 0
  unfold scanBill
  rw [hflat]
  rfl

/-- **账单摊到顶点**：`≤ 4|E₀| + |V|log₂|V|·|P|`（`P = ∅` 时两边都是 0）。 -/
theorem callBill_le_verts {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) (a : Inst V E) :
    callBill DL a
      ≤ 4 * a.2.card + Fintype.card V * Nat.log2 (Fintype.card V) * a.1.card := by
  by_cases hP : a.1 = ∅
  · rw [callBill_eq_zero_of_empty DL hP, hP]
    simp
  · have hpos : 0 < a.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP)
    have h1 : 1 ≤ a.1.card := hpos
    have h := callBill_le DL a
    have hmul : Fintype.card V * Nat.log2 (Fintype.card V) * 1
        ≤ Fintype.card V * Nat.log2 (Fintype.card V) * a.1.card :=
      Nat.mul_le_mul_left _ h1
    rw [Nat.mul_one] at hmul
    omega

/-- **账单摊到顶点（`log*` 形）**。 -/
theorem callBill_le_verts_logStar {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) (a : Inst V E) :
    callBill DL a
      ≤ 4 * Fintype.card V * (lgStar (Fintype.card V) + 1) * a.1.card
        + 3 * (2 * lgStar (Fintype.card V) + 3) * a.2.card := by
  by_cases hP : a.1 = ∅
  · rw [callBill_eq_zero_of_empty DL hP, hP]
    simp
  · have hpos : 0 < a.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP)
    have h1 : 1 ≤ a.1.card := hpos
    have h := callBill_le_logStar DL a
    have hmul : 4 * Fintype.card V * (lgStar (Fintype.card V) + 1) * 1
        ≤ 4 * Fintype.card V * (lgStar (Fintype.card V) + 1) * a.1.card :=
      Nat.mul_le_mul_left _ h1
    rw [Nat.mul_one] at hmul
    have e : 3 * a.2.card * (2 * lgStar (Fintype.card V) + 3)
        = 3 * (2 * lgStar (Fintype.card V) + 3) * a.2.card := by ring
    omega

/-- 层的账单和：`≤ 4·edges + K·verts`。 -/
theorem level_bill_le {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) (L : Level V E) :
    L.insts.sum (fun a => callBill DL a)
      ≤ 4 * L.edges + Fintype.card V * Nat.log2 (Fintype.card V) * L.verts := by
  have h := Finset.sum_le_sum (fun a (_ : a ∈ L.insts) => callBill_le_verts DL a)
  have hsum : L.insts.sum
        (fun a => 4 * a.2.card + Fintype.card V * Nat.log2 (Fintype.card V) * a.1.card)
      = 4 * L.edges + Fintype.card V * Nat.log2 (Fintype.card V) * L.verts := by
    unfold Level.edges Level.verts
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rwa [hsum] at h

/-- 层的账单和（`log*` 形）。 -/
theorem level_bill_le_logStar {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) (L : Level V E) :
    L.insts.sum (fun a => callBill DL a)
      ≤ 4 * Fintype.card V * (lgStar (Fintype.card V) + 1) * L.verts
        + 3 * (2 * lgStar (Fintype.card V) + 3) * L.edges := by
  have h := Finset.sum_le_sum (fun a (_ : a ∈ L.insts) => callBill_le_verts_logStar DL a)
  have hsum : L.insts.sum
        (fun a => 4 * Fintype.card V * (lgStar (Fintype.card V) + 1) * a.1.card
          + 3 * (2 * lgStar (Fintype.card V) + 3) * a.2.card)
      = 4 * Fintype.card V * (lgStar (Fintype.card V) + 1) * L.verts
        + 3 * (2 * lgStar (Fintype.card V) + 3) * L.edges := by
    unfold Level.edges Level.verts
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rwa [hsum] at h

/-- 逐层求和的账单账：`≤ (4+K)·Σ(verts+edges)`。 -/
theorem family_bill_le {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (Ls : ℕ → Level V E) (D : ℕ) :
    (∑ d ∈ Finset.range D, (Ls d).insts.sum (fun a => callBill DL a))
      ≤ (4 + Fintype.card V * Nat.log2 (Fintype.card V)) *
          ∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges) := by
  have h := Finset.sum_le_sum (fun d (_ : d ∈ Finset.range D) => level_bill_le DL (Ls d))
  have hstep : ∀ d ∈ Finset.range D,
      4 * (Ls d).edges + Fintype.card V * Nat.log2 (Fintype.card V) * (Ls d).verts
        ≤ (4 + Fintype.card V * Nat.log2 (Fintype.card V)) *
            ((Ls d).verts + (Ls d).edges) := by
    intro d _
    have e : (4 + Fintype.card V * Nat.log2 (Fintype.card V)) *
          ((Ls d).verts + (Ls d).edges)
        = 4 * (Ls d).verts + 4 * (Ls d).edges
          + Fintype.card V * Nat.log2 (Fintype.card V) * (Ls d).verts
          + Fintype.card V * Nat.log2 (Fintype.card V) * (Ls d).edges := by
      ring
    rw [e]
    omega
  have h2 := Finset.sum_le_sum hstep
  have h3 : (∑ d ∈ Finset.range D,
        (4 + Fintype.card V * Nat.log2 (Fintype.card V)) *
          ((Ls d).verts + (Ls d).edges))
      = (4 + Fintype.card V * Nat.log2 (Fintype.card V)) *
          ∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges) := by
    rw [Finset.mul_sum]
  have := le_trans h h2
  rwa [h3] at this

/-- 逐层求和的账单账（`log*` 形）：`≤ (4n(L*+1) + 3(2L*+3))·Σ(verts+edges)`。 -/
theorem family_bill_le_logStar {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (Ls : ℕ → Level V E) (D : ℕ) :
    (∑ d ∈ Finset.range D, (Ls d).insts.sum (fun a => callBill DL a))
      ≤ (4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
          + 3 * (2 * lgStar (Fintype.card V) + 3)) *
          ∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges) := by
  have h := Finset.sum_le_sum (fun d (_ : d ∈ Finset.range D) => level_bill_le_logStar DL (Ls d))
  have hstep : ∀ d ∈ Finset.range D,
      4 * Fintype.card V * (lgStar (Fintype.card V) + 1) * (Ls d).verts
        + 3 * (2 * lgStar (Fintype.card V) + 3) * (Ls d).edges
        ≤ (4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
            + 3 * (2 * lgStar (Fintype.card V) + 3)) *
            ((Ls d).verts + (Ls d).edges) := by
    intro d _
    have e : (4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
          + 3 * (2 * lgStar (Fintype.card V) + 3)) *
          ((Ls d).verts + (Ls d).edges)
        = 4 * Fintype.card V * (lgStar (Fintype.card V) + 1) * (Ls d).verts
          + 4 * Fintype.card V * (lgStar (Fintype.card V) + 1) * (Ls d).edges
          + 3 * (2 * lgStar (Fintype.card V) + 3) * (Ls d).verts
          + 3 * (2 * lgStar (Fintype.card V) + 3) * (Ls d).edges := by
      ring
    rw [e]
    omega
  have h2 := Finset.sum_le_sum hstep
  have h3 : (∑ d ∈ Finset.range D,
        (4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
          + 3 * (2 * lgStar (Fintype.card V) + 3)) *
          ((Ls d).verts + (Ls d).edges))
      = (4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
          + 3 * (2 * lgStar (Fintype.card V) + 3)) *
          ∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges) := by
    rw [Finset.mul_sum]
  have := le_trans h h2
  rwa [h3] at this

/-- **实数版**：给定层和界 `B`，计数账 `≤ (4+K)·B`。 -/
theorem family_bill_real_le {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (Ls : ℕ → Level V E) (D : ℕ) {B : ℝ}
    (hW : (∑ d ∈ Finset.range D, (((Ls d).verts : ℝ) + ((Ls d).edges : ℝ))) ≤ B) :
    ((∑ d ∈ Finset.range D, (Ls d).insts.sum (fun a => callBill DL a) : ℕ) : ℝ)
      ≤ (4 + (Fintype.card V : ℝ) * (Nat.log2 (Fintype.card V) : ℝ)) * B := by
  have h := family_bill_le DL Ls D
  have hcast : ((∑ d ∈ Finset.range D, (Ls d).insts.sum (fun a => callBill DL a) : ℕ) : ℝ)
      ≤ ((4 + Fintype.card V * Nat.log2 (Fintype.card V)) *
          ∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges) : ℕ) := by
    exact_mod_cast h
  have hmul : (((4 + Fintype.card V * Nat.log2 (Fintype.card V)) *
        (∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges)) : ℕ) : ℝ)
      = (4 + (Fintype.card V : ℝ) * (Nat.log2 (Fintype.card V) : ℝ)) *
        (∑ d ∈ Finset.range D, (((Ls d).verts : ℝ) + ((Ls d).edges : ℝ))) := by
    push_cast
    ring
  have hB : (∑ d ∈ Finset.range D, (((Ls d).verts : ℝ) + ((Ls d).edges : ℝ))) ≤ B := hW
  have hnonneg : (0 : ℝ) ≤ 4 + (Fintype.card V : ℝ) * (Nat.log2 (Fintype.card V) : ℝ) := by
    positivity
  calc ((∑ d ∈ Finset.range D, (Ls d).insts.sum (fun a => callBill DL a) : ℕ) : ℝ)
      ≤ ((4 + Fintype.card V * Nat.log2 (Fintype.card V)) *
          ∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges) : ℕ) := hcast
    _ = (4 + (Fintype.card V : ℝ) * (Nat.log2 (Fintype.card V) : ℝ)) *
        (∑ d ∈ Finset.range D, (((Ls d).verts : ℝ) + ((Ls d).edges : ℝ))) := hmul
    _ ≤ (4 + (Fintype.card V : ℝ) * (Nat.log2 (Fintype.card V) : ℝ)) * B :=
        mul_le_mul_of_nonneg_left hB hnonneg

/-- **实数版（`log*` 形）**。 -/
theorem family_bill_real_le_logStar {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (Ls : ℕ → Level V E) (D : ℕ) {B : ℝ}
    (hW : (∑ d ∈ Finset.range D, (((Ls d).verts : ℝ) + ((Ls d).edges : ℝ))) ≤ B) :
    ((∑ d ∈ Finset.range D, (Ls d).insts.sum (fun a => callBill DL a) : ℕ) : ℝ)
      ≤ ((4 * (Fintype.card V : ℝ) * ((lgStar (Fintype.card V) : ℝ) + 1)
          + 3 * (2 * (lgStar (Fintype.card V) : ℝ) + 3))) * B := by
  have h := family_bill_le_logStar DL Ls D
  have hcast : ((∑ d ∈ Finset.range D, (Ls d).insts.sum (fun a => callBill DL a) : ℕ) : ℝ)
      ≤ ((4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
          + 3 * (2 * lgStar (Fintype.card V) + 3)) *
          ∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges) : ℕ) := by
    exact_mod_cast h
  have hmul : (((4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
        + 3 * (2 * lgStar (Fintype.card V) + 3)) *
        (∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges)) : ℕ) : ℝ)
      = (4 * (Fintype.card V : ℝ) * ((lgStar (Fintype.card V) : ℝ) + 1)
          + 3 * (2 * (lgStar (Fintype.card V) : ℝ) + 3)) *
        (∑ d ∈ Finset.range D, (((Ls d).verts : ℝ) + ((Ls d).edges : ℝ))) := by
    push_cast
    ring
  have hnonneg : (0 : ℝ) ≤ 4 * (Fintype.card V : ℝ) * ((lgStar (Fintype.card V) : ℝ) + 1)
      + 3 * (2 * (lgStar (Fintype.card V) : ℝ) + 3) := by
    positivity
  calc ((∑ d ∈ Finset.range D, (Ls d).insts.sum (fun a => callBill DL a) : ℕ) : ℝ)
      ≤ ((4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
          + 3 * (2 * lgStar (Fintype.card V) + 3)) *
          ∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges) : ℕ) := hcast
    _ = (4 * (Fintype.card V : ℝ) * ((lgStar (Fintype.card V) : ℝ) + 1)
          + 3 * (2 * (lgStar (Fintype.card V) : ℝ) + 3)) *
        (∑ d ∈ Finset.range D, (((Ls d).verts : ℝ) + ((Ls d).edges : ℝ))) := hmul
    _ ≤ (4 * (Fintype.card V : ℝ) * ((lgStar (Fintype.card V) : ℝ) + 1)
          + 3 * (2 * (lgStar (Fintype.card V) : ℝ) + 3)) * B :=
        mul_le_mul_of_nonneg_left hW hnonneg

end AlgoBill

end DLMST

/-! ## 全算法接口：以 §3.6 工作量线性界（第 348 批）为 `B` -/

namespace DLMST

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  [Nonempty E] {G : WGraph V E}

namespace AlgoBill

variable {tOf : Finset V → Finset E → ℕ}

/-- **全算法计数账（`log₂` 形）**：驱动策略各层的扫描账单总和
`≤ (4 + |V|log₂|V|) × §3.6 的工作量线性界`。 -/
theorem whole_algo_bill_log2
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), DriverLite.EvidenceOn (DL P E₀))
    (hne : ∀ (P : Finset V) (E₀ : Finset E) (i j : Fin (tOf P E₀)) (v : V),
      (selAt G ((DL P E₀).B i j) (fun x => x ∉ (DL P E₀).roundData.F)
        (DL P E₀).quota v).Nonempty)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).sched e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).sched
        (geomFamilyOn (G := G) (DL P E₀).history (DL P E₀).sched E₀ (DL P E₀).eN) r →
      (EvOn P E₀).c ((DL P E₀).sched x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).history.pref x.1 r.1 r.2)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), DriverLite.KidBound (DL P E₀))
    (P : Finset V) (E₀ : Finset E) {γ : ℝ} (hγ16 : 16 ≤ γ)
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (DriverLite.driverStrategyL DL)
      (DriverLite.driverStrategyL_wf DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ∀ D : ℕ, ((∑ d ∈ Finset.range D,
        (Level.chain P E₀ (DriverLite.driverStrategyL DL)
          (DriverLite.driverStrategyL_wf DL) d).insts.sum (fun a => callBill DL a) : ℕ) : ℝ) ≤
      (4 + (Fintype.card V : ℝ) * (Nat.log2 (Fintype.card V) : ℝ)) *
        (4 / 3 * (P.card : ℝ) + 4 / 3 * ((E₀.card : ℝ) +
          (10 * (γ ^ 2 * 40000 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) +
            (64 * γ ^ 7 * ((202 : ℝ) ^ 21 * 2) + 2 * (40000 * γ ^ 2) + 40000 * γ) *
              (P.card : ℝ)))) := by
  intro D
  exact family_bill_real_le DL
    (fun d => Level.chain P E₀ (DriverLite.driverStrategyL DL)
      (DriverLite.driverStrategyL_wf DL) d) D
    (DriverLite.work_linear_of_driver_lite DL EvOn hne htOf agree KB P E₀ hγ16 htd D)

/-- **全算法计数账（`log*` 形）**：同上，常数换成 `4n(L*+1) + 3(2L*+3)`。 -/
theorem whole_algo_bill_logStar
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), DriverLite.EvidenceOn (DL P E₀))
    (hne : ∀ (P : Finset V) (E₀ : Finset E) (i j : Fin (tOf P E₀)) (v : V),
      (selAt G ((DL P E₀).B i j) (fun x => x ∉ (DL P E₀).roundData.F)
        (DL P E₀).quota v).Nonempty)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).sched e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).sched
        (geomFamilyOn (G := G) (DL P E₀).history (DL P E₀).sched E₀ (DL P E₀).eN) r →
      (EvOn P E₀).c ((DL P E₀).sched x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).history.pref x.1 r.1 r.2)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), DriverLite.KidBound (DL P E₀))
    (P : Finset V) (E₀ : Finset E) {γ : ℝ} (hγ16 : 16 ≤ γ)
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (DriverLite.driverStrategyL DL)
      (DriverLite.driverStrategyL_wf DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ∀ D : ℕ, ((∑ d ∈ Finset.range D,
        (Level.chain P E₀ (DriverLite.driverStrategyL DL)
          (DriverLite.driverStrategyL_wf DL) d).insts.sum (fun a => callBill DL a) : ℕ) : ℝ) ≤
      (4 * (Fintype.card V : ℝ) * ((lgStar (Fintype.card V) : ℝ) + 1)
        + 3 * (2 * (lgStar (Fintype.card V) : ℝ) + 3)) *
        (4 / 3 * (P.card : ℝ) + 4 / 3 * ((E₀.card : ℝ) +
          (10 * (γ ^ 2 * 40000 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) +
            (64 * γ ^ 7 * ((202 : ℝ) ^ 21 * 2) + 2 * (40000 * γ ^ 2) + 40000 * γ) *
              (P.card : ℝ)))) := by
  intro D
  exact family_bill_real_le_logStar DL
    (fun d => Level.chain P E₀ (DriverLite.driverStrategyL DL)
      (DriverLite.driverStrategyL_wf DL) d) D
    (DriverLite.work_linear_of_driver_lite DL EvOn hne htOf agree KB P E₀ hγ16 htd D)

end AlgoBill

/-! ## 非空洞实例：自环图上的单份账单 -/

namespace DrvRamDemo

/-- `Gloop` 上的单份账单：`≤ 4·1 + 1·0 = 4`。 -/
theorem demo_scanBill :
    AlgoBill.scanBill (G := Gloop) (P := Finset.univ) (E₀ := Finset.univ) (t := 1) exLite ≤ 4 := by
  have h := AlgoBill.scanBill_le (G := Gloop) (P := Finset.univ) (E₀ := Finset.univ) (t := 1) exLite
  simpa using h

/-- `log*` 形的同一账单：`≤ 4 + 9 = 13`（`lgStar 1 = 0`）。 -/
theorem demo_scanBill_logStar :
    AlgoBill.scanBill (G := Gloop) (P := Finset.univ) (E₀ := Finset.univ) (t := 1) exLite ≤ 13 := by
  have h := AlgoBill.scanBill_le_logStar (G := Gloop) (P := Finset.univ) (E₀ := Finset.univ)
    (t := 1) exLite
  have h0 : lgStar 1 = 0 := by decide
  have hc : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
  rw [hc, h0] at h
  simpa using h

/-- 层账单实例：`Level.root` 上 `≤ 4·1 + 1·0·1 = 4`（`V = E = Fin 1`）。 -/
theorem demo_level_bill {tOf : Finset (Fin 1) → Finset (Fin 1) → ℕ}
    (DL : ∀ (P : Finset (Fin 1)) (E₀ : Finset (Fin 1)), DriverLite Gloop P E₀ (tOf P E₀)) :
    (Level.root (Finset.univ) (Finset.univ) : Level (Fin 1) (Fin 1)).insts.sum
        (fun a => AlgoBill.callBill DL a) ≤ 4 := by
  have h := AlgoBill.level_bill_le DL
    (Level.root (Finset.univ) (Finset.univ) : Level (Fin 1) (Fin 1))
  have he : (Level.root (Finset.univ) (Finset.univ) : Level (Fin 1) (Fin 1)).edges = 1 := by
    simp [Level.edges, Level.root]
  rw [he] at h
  simpa using h

end DrvRamDemo

end DLMST
