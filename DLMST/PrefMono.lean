/-
PrefMono.lean —— 第 240 批：偏好动作单调性的常备工具（`prefFind` 对森林单调）

§3.3 的原句「块内 preferred action 是 project 前缀 + find 后缀」在 `Rounds.lean` 已有调度形态
（`monoRow_of_connImproves`）。本批把它的两条更基本的成分抽成常备引理，便于任意历史直接使用：

* `prefFind_mono`：生长森林不破坏 `prefFind`——前三项与 `F` 无关，第四项经 `belowLe_subset`
  与 `Conn.mono` 保持；
* `prefFind_mono_of_le`／`actOf_find_of_le`：块内（辐条冻结 + 森林生长）`find` 沿轮次保持；
* `monoRow_pref`：只要逐对给出「辐条相等 + 森林包含」，就得到整行的 `MonoRow`——与
  `monoRow_of_connImproves` 互补（后者从连通性出发，本批从历史字段出发）；
* `HZ_row_all_project`：`HZ` 上该行恒为 `project`（`not_prefFindZ`），前提也由 rfl 满足。

B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPHFs

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open Classical

noncomputable section

namespace PrefMono

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : WGraph V E}
  [LinearOrder E] {t : ℕ} {H : History V E t} {e : E} {b : Fin t}

/-- 生长森林不破坏 `prefFind`：它关于 `F` 单调。 -/
theorem prefFind_mono {σ : V → E} {F F' : Finset E} (hFF : F ⊆ F') {e : E}
    (h : prefFind G σ F e) : prefFind G σ F' e := by
  obtain h1 | h2 | h3 | h4 := h
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (h4.mono (belowLe_subset hFF _))))

/-- 块内：辐条冻结 + 森林生长 ⟹ `prefFind` 沿轮次保持。 -/
theorem prefFind_mono_of_le {i j : Fin t}
    (hspoke : H.spoke b i = H.spoke b j) (hforest : H.forest b i ⊆ H.forest b j)
    (h : prefFind G (H.spoke b i) (H.forest b i) e) :
    prefFind G (H.spoke b j) (H.forest b j) e := by
  rw [hspoke] at h
  exact prefFind_mono hforest h

/-- 「先 project 后 find」的等价形式：早轮的 `find` 在晚轮仍成立。 -/
theorem actOf_find_of_le {i j : Fin t}
    (hspoke : H.spoke b i = H.spoke b j) (hforest : H.forest b i ⊆ H.forest b j)
    (h : actOf G (H.spoke b i) (H.forest b i) e = Pref.find) :
    actOf G (H.spoke b j) (H.forest b j) e = Pref.find :=
  actOf_find (prefFind_mono_of_le hspoke hforest (prefFind_of_actOf_find h))

/-- 只从历史字段（辐条相等 + 森林包含）得到整行 `MonoRow`。 -/
theorem monoRow_pref
    (hspoke : ∀ i j : Fin t, i ≤ j → H.spoke b i = H.spoke b j)
    (hforest : ∀ i j : Fin t, i ≤ j → H.forest b i ⊆ H.forest b j) :
    MonoRow (fun _ i => actOf G (H.spoke b i) (H.forest b i) e) :=
  fun _ i j hij hf => actOf_find_of_le (hspoke i j hij) (hforest i j hij) hf

namespace PrefMonoDemo

open StepPHFs

/-- `HZ` 的该行恒为 `project`：`not_prefFindZ` 对所有槽位都适用（历史是常值的）。 -/
theorem HZ_row_all_project (i : Fin 2) :
    actOf GZ (HZ.spoke (0 : Fin 2) i) (HZ.forest (0 : Fin 2) i) (0 : Fin 4) = Pref.project := by
  refine actOf_project ?_
  show ¬ prefFind GZ σZ FZ (0 : Fin 4)
  exact not_prefFindZ

/-- `HZ` 的 `MonoRow` 前提逐对由 rfl 与自反包含给出。 -/
theorem HZ_monoRow :
    MonoRow (fun _ i => actOf GZ (HZ.spoke (0 : Fin 2) i) (HZ.forest (0 : Fin 2) i) (0 : Fin 4)) :=
  monoRow_pref (G := GZ) (H := HZ) (b := 0) (e := 0)
    (fun _ _ _ => rfl) (fun _ _ _ => le_refl FZ)

end PrefMonoDemo

end PrefMono

end

end DLMST