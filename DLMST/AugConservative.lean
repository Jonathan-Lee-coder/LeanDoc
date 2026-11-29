import DLMST.AugCrossDriver

/-!
# 第 255 批：增广的保守性——空返回恢复原史，已含返回被吸收

增广模型（第 250｜253 批）必须**包含**原来的历史模型，否则它是对论文的替换而非细化。本批机检：

* `augAll_empty_forest`／`augAll_empty_pref`：块内统一增广取空返回表时，森林不变、
  动作就是原状态的 `actOf`——配上 `H.Consistent` 即原史的 `pref`（`augAll_empty_pref_consistent`）。
* `augCross_empty_forest`／`augCross_empty_pref`：跨块版同。
* `augAll_forest_eq_of_sub`：若更早各轮的返回已在该轮森林内，则并集被吸收（该轮森林不变）。
* `augCross_forest_eq_of_sub`：跨块版同（`∀ q, roundIdx q < roundIdx (b,i) → Ret q ⊆ H.forest b i`）。

**边界**：吸收只给**逐轮森林**的等式；增广历史的整体等式（`pref` 在块内多轮上重算）不做
（在返回非空时本就不应相等）。B1（真正子调用）不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace History

variable {t : ℕ} {H : History V E t}

/-- **空返回不改变森林**（块内统一增广）。 -/
theorem augAll_empty_forest (H : History V E t) (b i : Fin t) :
    (H.augAll (G := G) (fun _ => (∅ : Finset E))).forest b i = H.forest b i := by
  simp [augAll]

/-- **空返回的动作就是原状态的 `actOf`**（块内统一增广）。 -/
theorem augAll_empty_pref (H : History V E t) (e : E) (b i : Fin t) :
    (H.augAll (G := G) (fun _ => (∅ : Finset E))).pref e b i
      = actOf G (H.spoke b i) (H.forest b i) e := by
  simp [augAll]

/-- 配上一致性，空返回增广的 `pref` 就是原史的动作。 -/
theorem augAll_empty_pref_consistent (H : History V E t) (hc : H.Consistent (G := G))
    (e : E) (b i : Fin t) :
    (H.augAll (G := G) (fun _ => (∅ : Finset E))).pref e b i = H.pref e b i := by
  rw [augAll_empty_pref, ← hc e b i]

/-- **空返回不改变森林**（跨块增广）。 -/
theorem augCross_empty_forest (H : History V E t) (b i : Fin t) :
    (H.augCross (G := G) (fun _ => (∅ : Finset E))).forest b i = H.forest b i := by
  simp [augCross]

/-- **空返回的动作就是原状态的 `actOf`**（跨块增广）。 -/
theorem augCross_empty_pref (H : History V E t) (e : E) (b i : Fin t) :
    (H.augCross (G := G) (fun _ => (∅ : Finset E))).pref e b i
      = actOf G (H.spoke b i) (H.forest b i) e := by
  simp [augCross]

/-- 配上一致性，空返回跨块增广的 `pref` 就是原史的动作。 -/
theorem augCross_empty_pref_consistent (H : History V E t) (hc : H.Consistent (G := G))
    (e : E) (b i : Fin t) :
    (H.augCross (G := G) (fun _ => (∅ : Finset E))).pref e b i = H.pref e b i := by
  rw [augCross_empty_pref, ← hc e b i]

/-- **已含的返回被吸收**（块内）：更早各轮的返回都落在该轮森林内时，并集无变化。 -/
theorem augAll_forest_eq_of_sub (H : History V E t) (Ret : Fin t → Finset E) (b i : Fin t)
    (hle : ∀ r : Fin t, r < i → Ret r ⊆ H.forest b i) :
    (H.augAll (G := G) Ret).forest b i = H.forest b i := by
  simp only [augAll]
  exact Finset.union_eq_left.mpr fun x hx => by
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨r, hr, hxr⟩ := hx
    exact hle r hr hxr

/-- **已含的返回被吸收**（跨块）：扁平轮序上更早各轮的返回都在该轮森林内时，并集无变化。 -/
theorem augCross_forest_eq_of_sub (H : History V E t) (Ret : Fin t × Fin t → Finset E)
    (b i : Fin t)
    (hle : ∀ q : Fin t × Fin t, roundIdx t q < roundIdx t (b, i) → Ret q ⊆ H.forest b i) :
    (H.augCross (G := G) Ret).forest b i = H.forest b i := by
  simp only [augCross]
  exact Finset.union_eq_left.mpr fun x hx => by
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨q, hq, hxq⟩ := hx
    exact hle q hq hxq

end History

end DLMST