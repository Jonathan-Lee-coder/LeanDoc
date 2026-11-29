import DLMST.AugConservative

/-!
# 第 256 批：空返回下的谓词保持——`badFor` 与 `lostOn` 不变

第 255 批证了空返回表恢复原森林与原动作（配一致性即原 `pref`）。本批把它推到场次判定层：

* `augAll_badFor_empty`／`augCross_badFor_empty`：空返回增广史的 `badFor` 与原史**等价**
  （逐对解开 `pref` 的 `funext`，再展开 `badFor`）。
* `augAll_lostOn_empty`／`augCross_lostOn_empty`：`lostOn`（坏轮边数）**相等**——
  `Finset.filter_congr` 逐边换 `badFor`。
* `DriverCall.augHist_empty_lostOn`／`augCrossHist_empty_lostOn`：驱动层包装的同一等式。

**边界**：这是「增广包含原模型」的最后一块谓词层拼图；增广在返回非空时如何改变
`lostOn`（`hlost` 的解析估计）仍不在本批。B1 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace History

variable {t : ℕ} {H : History V E t}

/-- **空返回下 `badFor` 保持**（块内统一增广）：逐对是等价。 -/
theorem augAll_badFor_empty (H : History V E t) (hc : H.Consistent (G := G)) (e : E)
    (p : Fin t × Fin t) :
    (H.augAll (G := G) (fun _ => (∅ : Finset E))).badFor e p ↔ H.badFor e p := by
  have h : (H.augAll (G := G) (fun _ => (∅ : Finset E))).pref e = H.pref e := by
    funext b i
    exact augAll_empty_pref_consistent H hc e b i
  unfold History.badFor
  rw [h]

/-- **空返回下 `badFor` 保持**（跨块增广）。 -/
theorem augCross_badFor_empty (H : History V E t) (hc : H.Consistent (G := G)) (e : E)
    (p : Fin t × Fin t) :
    (H.augCross (G := G) (fun _ => (∅ : Finset E))).badFor e p ↔ H.badFor e p := by
  have h : (H.augCross (G := G) (fun _ => (∅ : Finset E))).pref e = H.pref e := by
    funext b i
    exact augCross_empty_pref_consistent H hc e b i
  unfold History.badFor
  rw [h]

/-- **空返回下 `lostOn` 不变**（块内统一增广）。 -/
theorem augAll_lostOn_empty (H : History V E t) (hc : H.Consistent (G := G))
    (E₀ : Finset E) (ρ : Sched E t) :
    (H.augAll (G := G) (fun _ => (∅ : Finset E))).lostOn E₀ ρ = H.lostOn E₀ ρ := by
  unfold History.lostOn
  congr 1
  exact Finset.filter_congr fun e _ => augAll_badFor_empty H hc e (ρ e)

/-- **空返回下 `lostOn` 不变**（跨块增广）。 -/
theorem augCross_lostOn_empty (H : History V E t) (hc : H.Consistent (G := G))
    (E₀ : Finset E) (ρ : Sched E t) :
    (H.augCross (G := G) (fun _ => (∅ : Finset E))).lostOn E₀ ρ = H.lostOn E₀ ρ := by
  unfold History.lostOn
  congr 1
  exact Finset.filter_congr fun e _ => augCross_badFor_empty H hc e (ρ e)

end History

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **驱动层**：块内统一增广取空返回表时，坏轮边数与原史相同。 -/
theorem augHist_empty_lostOn (R : DriverCall G P E₀ t)
    (hc : R.history.Consistent (G := G)) :
    ((R.augHist (G := G) (fun _ => (∅ : Finset E))).lostOn E₀ R.sched)
      = R.history.lostOn E₀ R.sched :=
  History.augAll_lostOn_empty R.history hc E₀ R.sched

/-- **驱动层**：跨块增广取空返回表时，坏轮边数与原史相同。 -/
theorem augCrossHist_empty_lostOn (R : DriverCall G P E₀ t)
    (hc : R.history.Consistent (G := G)) :
    ((R.augCrossHist (G := G) (fun _ => (∅ : Finset E))).lostOn E₀ R.sched)
      = R.history.lostOn E₀ R.sched :=
  History.augCross_lostOn_empty R.history hc E₀ R.sched

end DriverCall

end DLMST