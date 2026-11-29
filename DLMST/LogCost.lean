import DLMST.ScanMergeCost

/-!
# 第三百五十八批：账单显式成 `Nat.log2`

第三五六／三五七批的账单带参数 `d`（前提 `m ≤ 2^d`）。本批把 `d` 明确取成 `⌈log₂ m⌉`
（精确地说 `Nat.log2 m + 1`，对 `m = 0` 也成立）：

* `le_two_pow_log2_succ`：`m ≤ 2^(log2 m + 1)`（`Nat.lt_pow_succ_log_self`）；
* `msortW_snd_log2`：`(msortW l).2 ≤ (log2 |l| + 1) · |l|`；
* `scanMTot_le_log2`：`t²` 轮总排序比较 `≤ (log2 m + 1) · m`；
* `scanMTot_le_log2_real`：同一账单在 `ℝ` 里的形状（供工作量估计使用）。

**边界（诚实）**：仍是单位代价比较模型；`⌈log₂⌉` 取的是 `log2 + 1`（`m` 为 2 的幂时多算一层，
不收紧）；驱动层换用未做。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-- `m ≤ 2^(log2 m + 1)`。 -/
theorem le_two_pow_log2_succ (m : ℕ) : m ≤ 2 ^ (Nat.log2 m + 1) := by
  rw [Nat.log2_eq_log_two]
  exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m)

/-- **归并排序的显式账单**：`cost ≤ (log2 |l| + 1) · |l|`。 -/
theorem msortW_snd_log2 (l : List E) :
    (msortW (G := G) l).2 ≤ (Nat.log2 l.length + 1) * l.length :=
  msortW_snd_le_pow (G := G) (Nat.log2 l.length + 1) l (le_two_pow_log2_succ _)

/-- **扫描的总排序账单**：`≤ (log2 m + 1) · m`，`m = |E₀|`。 -/
theorem scanMTot_le_log2 (slot : E → Fin (t ^ 2)) (E₀ : Finset E) :
    scanMTot (G := G) slot E₀ ≤ (Nat.log2 E₀.card + 1) * E₀.card :=
  scanMTot_le (G := G) slot E₀ (Nat.log2 E₀.card + 1) (le_two_pow_log2_succ _)

/-- 同一账单在 `ℝ` 中的形状。 -/
theorem scanMTot_le_log2_real (slot : E → Fin (t ^ 2)) (E₀ : Finset E) :
    (scanMTot (G := G) slot E₀ : ℝ) ≤
      ((Nat.log2 E₀.card + 1 : ℕ) : ℝ) * (E₀.card : ℝ) :=
  by exact_mod_cast scanMTot_le_log2 slot E₀

/-- 运行例：`|E₀| = 3` 时总账单 `≤ (log2 3 + 1)·3 = 6`。 -/
theorem scanMTot_log2_demo (G' : WGraph (Fin 2) (Fin 3)) (slot : Fin 3 → Fin (2 ^ 2)) :
    scanMTot (G := G') (t := 2) slot (Finset.univ : Finset (Fin 3)) ≤ 6 := by
  have := scanMTot_le_log2 (G := G') (t := 2) slot (Finset.univ : Finset (Fin 3))
  simpa using this

end DLMST