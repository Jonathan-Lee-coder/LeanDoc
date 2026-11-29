import DLMST.SpokeOpt

/-!
# 第三百五十二批：`HistoryOpt`——辐条缺失作为一等情形的历史

第三百四十六批把「缺失辐条」在**动作**层一等化（`prefFindOpt`／`actOfOpt`／`actOf_iff_opt`／
`actOf_dummy_indep`），但记下的边界是 `HistoryOpt` 本身未建。本批补上结构层：

* `IsSpokeOpt`：`Option` 辐条族下的「某端辐条是 `g`」；
* `HistoryOpt`：`spoke : … → V → Option E`、`forest`、`pref` 三件套，`Consistent` 用 `actOfOpt`；
* `encode`：把 `Option` 史按默认族 `d` 编成全 `E` 值的 `History`（`getD`），
  `encode_consistent` 与论文一致性的搬运：默认边须非入射、`some` 须入射，则
  `Option` 一致性 ⟹ 编码后的一致性（`actOf_iff_opt`）；
* `encode_hFsp`：唯一多出的条件是 **`⊥ ∉ F` 的忠实转写**——缺辐条处的默认边不进森林
  （`d v ∉ H.forest b i`）；此时 `hFsp` 照搬。这不是编码代价，正是论文的「缺失辐条不在森林里」；
* `ofHistory`：任全 `E` 值史按 `some` 升为 `Option` 史，`ofHistory_encode` 是 `rfl`（哑元不出现），
  `ofHistory_consistent`（辐条全入射）与 `ofHistory_hFsp`（`IsSpokeOpt (some ·) ↔ IsSpoke`）随之；
* 非空见证：`Gloop` 上「处处 `none`」的 `Option` 史一致且满足 `hFsp`——缺失辐条不是空谈。

**边界（诚实）**：这是结构/动作层；驱动层下游（显示式、§3.5 计数）仍走全 `E` 值 `History`，
`pE` 在缺辐条时对哑元的依赖未消（用它的定理都带 `hspoke`）；几何产出、`hproj` 一般分支、
`hBfroz`／`hret`／`hsub`、B6、排序代价、均摊、Lemma 3.7 过程侧与义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- 「某端辐条是 `g`」，`Option` 版本：`none` 不是任何边。 -/
def IsSpokeOpt (σ : V → Option E) (x : E) : Prop := ∃ u : V, σ u = some x

/-- **Definition 3.8 的 `Option` 版本**：辐条可以缺失（`none`），森林与前缀照旧。 -/
structure HistoryOpt (V E : Type*) (t : ℕ) where
  spoke : Fin t → Fin t → V → Option E
  forest : Fin t → Fin t → Finset E
  pref : E → Fin t → Fin t → Pref

namespace HistoryOpt

variable {t : ℕ}

/-- `Option` 史的一致性：动作就是 `actOfOpt` 给出的。 -/
def Consistent (H : HistoryOpt V E t) : Prop :=
  ∀ e (b i : Fin t), H.pref e b i = actOfOpt G (H.spoke b i) (H.forest b i) e

/-- `Option` 史的 `hFsp`：森林里没有 `some` 辐条。 -/
def hFsp (H : HistoryOpt V E t) : Prop :=
  ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpokeOpt (H.spoke b i) g

/-- 按默认族 `d` 把 `Option` 史编码成全 `E` 值的历史（缺处填非入射默认边）。 -/
def encode (H : HistoryOpt V E t) (d : V → E) : History V E t where
  spoke := fun b i v => (H.spoke b i v).getD (d v)
  forest := H.forest
  pref := H.pref

/-- **一致性搬运**：`some` 处入射、`none` 处默认边非入射，则编码后的一致性成立。 -/
theorem encode_consistent (H : HistoryOpt V E t) (hcons : H.Consistent (G := G)) (d : V → E)
    (hd : ∀ (b i : Fin t) (v : V), H.spoke b i v = none → ¬ incident G v (d v))
    (hs : ∀ (b i : Fin t) (v : V) (a : E), H.spoke b i v = some a → incident G v a) :
    (H.encode d).Consistent (G := G) := by
  intro e b i
  show H.pref e b i = actOf G (fun v => (H.spoke b i v).getD (d v)) (H.forest b i) e
  rw [hcons e b i, actOf_iff_opt (H.spoke b i) d (hd b i) (hs b i)]

/-- **`hFsp` 搬运**：`⊥ ∉ F` 的转写是「缺处默认边不进森林」；此条件下 `hFsp` 照搬。 -/
theorem encode_hFsp (H : HistoryOpt V E t) (d : V → E)
    (hdF : ∀ (b i : Fin t) (v : V), H.spoke b i v = none → d v ∉ H.forest b i)
    (h : H.hFsp) :
    ∀ (b i : Fin t) (g : E), g ∈ (H.encode d).forest b i →
      ¬ IsSpoke ((H.encode d).spoke b i) g := by
  intro b i g hg ⟨u, hu⟩
  change (H.spoke b i u).getD (d u) = g at hu
  cases hsp : H.spoke b i u with
  | none =>
    have hdg : d u = g := by simpa [hsp] using hu
    exact hdF b i u hsp (hdg ▸ hg)
  | some a =>
    have hag : a = g := by simpa [hsp] using hu
    exact h b i a (hag ▸ hg) ⟨u, hsp⟩

/-- 任全 `E` 值史按 `some` 升为 `Option` 史。 -/
def ofHistory (H : History V E t) : HistoryOpt V E t where
  spoke := fun b i v => some (H.spoke b i v)
  forest := H.forest
  pref := H.pref

/-- 上升后再编码回到原史：`none` 从未出现，默认族不被读取。 -/
theorem ofHistory_encode (H : History V E t) (d : V → E) : (ofHistory H).encode d = H := rfl

/-- **一致性上升**：辐条全入射时，全 `E` 值史的一致性给出 `Option` 史的一致性。 -/
theorem ofHistory_consistent (H : History V E t) (hcons : H.Consistent (G := G))
    (hin : ∀ (b i : Fin t) (v : V), incident G v (H.spoke b i v)) :
    (ofHistory H).Consistent (G := G) := by
  intro e b i
  show H.pref e b i = actOfOpt G (fun v => some (H.spoke b i v)) (H.forest b i) e
  rw [hcons e b i, actOf_some_iff (hin b i)]

/-- `some` 编码的辐条谓词与原谓词一致。 -/
theorem isSpokeOpt_some_iff {σ : V → E} {g : E} :
    IsSpokeOpt (fun v => some (σ v)) g ↔ IsSpoke σ g := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, Option.some.inj hu⟩
  · rintro ⟨u, hgu⟩
    exact ⟨u, congrArg some hgu⟩

/-- **`hFsp` 上升**：`some` 编码不改变「森林里没有辐条」。 -/
theorem ofHistory_hFsp (H : History V E t)
    (h : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g) :
    (ofHistory H).hFsp := by
  intro b i g hg hsp
  exact h b i g hg (isSpokeOpt_some_iff.mp hsp)

/-! ## Non-vacuity: a history whose spokes are all missing -/

/-- `Gloop` 上「处处无辐条、森林为空、动作 `find`」的 `Option` 史。 -/
def exOpt : HistoryOpt (Fin 1) (Fin 1) 1 where
  spoke := fun _ _ _ => none
  forest := fun _ _ => ∅
  pref := fun _ _ _ => Pref.find

/-- 该史是一致的：两端都无辐条，第一条规则直接给出 `find`。 -/
theorem exOpt_consistent : exOpt.Consistent (G := Gloop) := by
  intro e b i
  show Pref.find = actOfOpt Gloop (fun _ => none) ∅ e
  unfold actOfOpt prefFindOpt
  simp

/-- 该史满足 `hFsp`（森林为空）。 -/
theorem exOpt_hFsp : exOpt.hFsp := by
  intro b i g hg
  exact absurd hg (by simp [exOpt])

/-- **非空性**：缺失辐条的一致性史确实存在。 -/
theorem exOpt_consistent_and_hFsp :
    exOpt.Consistent (G := Gloop) ∧ exOpt.hFsp :=
  ⟨exOpt_consistent, exOpt_hFsp⟩

end HistoryOpt

end DLMST