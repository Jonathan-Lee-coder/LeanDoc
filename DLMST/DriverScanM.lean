import DLMST.ScanMergeEquiv
import DLMST.DriverLite

/-!
# 第三百六十一批：驱动的扫描表换用可执行归并扫描（`DriverLite.scM`）

第 360 批证明了逐轮列表相等。本批把它接到驱动结构上：

* `DriverLite.scM R : ℕ → List E := scanMFinN R.slot E₀`——同样的轮次表，但每轮用可执行归并排序；
* `scM_eq_sc`：`hord`（环境序保权）+ `hinj`（权重互异）⟹ 与 `R.sc` 逐轮相等；
* 于是 `R.sc` 的三项接口逐个转移：`scM_sub`（是本实例的边）、`scM_cover`（`t²` 轮内全覆盖）、
  `scM_sorted`（每轮按权有序，`mergeW_sorted` 链）；
* `scM_process` 的森林侧：`preF`／`scannedUpTo` 全等（`preF_scM_eq`／`scannedUpTo_scM_eq`），
  第 193 批的过程结论原样可用；
* `clsM`／`clsM_total`：批次诱导分类在 `scM` 上仍是全函数（`E₀` 上）。

**边界（诚实）**：这是**接口等价**，不重证驱动的下游（`roundData`／`history` 仍由 `R.sc` 定义；
逐轮相等意味着 `R.scM` 可直接代入任何只依赖 `sc` 成员性的推导，但「全部下游定理逐字搬迁」
未做——现有下游定理的陈述里出现的是 `R.sc`）。代价仍是比较计数（B2 无 RAM 模型）；`hord`／`hinj`
是前提。§3.6 子调用（B1/B7）不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  [Nonempty E] {G : WGraph V E} {P : Finset V} {E₀ : Finset E} {t : ℕ}

namespace DriverLite

/-- 可执行的轮次表：与 `sc` 相同分槽，但每轮用归并排序。 -/
noncomputable def scM (R : DriverLite G P E₀ t) : ℕ → List E :=
  scanMFinN (G := G) R.slot E₀

/-- **逐轮相等**：环境序保权 + 权重互异。 -/
theorem scM_eq_sc (R : DriverLite G P E₀ t)
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f)
    (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) (k : ℕ) :
    R.scM k = R.sc k := by
  unfold scM sc
  exact scanMFinN_eq_scanOfSlot R.slot P E₀ hord hinj k

/-- `scM` 的边仍是本实例的边。 -/
theorem scM_sub (R : DriverLite G P E₀ t)
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f)
    (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) {k : ℕ} {e : E}
    (he : e ∈ R.scM k) : e ∈ E₀ := by
  rw [R.scM_eq_sc hord hinj k] at he
  exact R.sc_sub he

/-- `scM` 在 `t²` 轮内覆盖整个实例。 -/
theorem scM_cover (R : DriverLite G P E₀ t)
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f)
    (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) {e : E} (he : e ∈ E₀) :
    ∃ k, k < t ^ 2 ∧ e ∈ R.scM k := by
  obtain ⟨k, hk, hm⟩ := R.sc_cover he
  refine ⟨k, hk, ?_⟩
  rw [R.scM_eq_sc hord hinj k]
  exact hm

/-- `scM` 的每一轮按权有序（与 `sc` 不同，这里不依赖 `hord`）。 -/
theorem scM_sorted (R : DriverLite G P E₀ t) (k : ℕ) : Sorted G (R.scM k) := by
  unfold scM scanMFinN
  by_cases hk : k < t ^ 2
  · rw [dite_eq_left hk]
    exact sorted_of_sortedL _ (msortW_sorted _)
  · rw [dite_eq_right hk]
    intro as a bs h
    exact absurd h (by simp)

/-- `scM` 与 `sc` 给相同的前缀森林。 -/
theorem preF_scM_eq (R : DriverLite G P E₀ t)
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f)
    (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) (N : ℕ) :
    preF (G := G) R.scM N = preF (G := G) R.sc N :=
  preF_congr fun k _ => R.scM_eq_sc hord hinj k

/-- `scM` 与 `sc` 扫过相同的边集。 -/
theorem scannedUpTo_scM_eq (R : DriverLite G P E₀ t)
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f)
    (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) (N : ℕ) :
    scannedUpTo R.scM N = scannedUpTo R.sc N :=
  scannedUpTo_congr fun k _ => R.scM_eq_sc hord hinj k

/-- `scM` 诱导的批次分类（同 `cls` 的形状）。 -/
noncomputable def clsM (R : DriverLite G P E₀ t) : E → Option (Fin (t ^ 2) × Fin 1) :=
  fun e => (Strategy.clsOf R.scM t e).map (fun r => (r, 0))

/-- `scM` 上的分类在 `E₀` 上仍是全函数。 -/
theorem clsM_total (R : DriverLite G P E₀ t)
    (hord : ∀ e f : E, e ≤ f → G.weight e ≤ G.weight f)
    (hinj : ∀ a b : E, G.weight a = G.weight b → a = b) {e : E} (he : e ∈ E₀) :
    ∃ p : Fin (t ^ 2) × Fin 1, R.clsM e = some p := by
  obtain ⟨k, hk, hmem⟩ := R.scM_cover hord hinj he
  have hex : ∃ k, k < t ^ 2 ∧ e ∈ R.scM k := ⟨k, hk, hmem⟩
  have hsome : ∃ p : Fin (t ^ 2), Strategy.clsOf R.scM t e = some p := by
    unfold Strategy.clsOf
    rw [dite_eq_left hex]
    exact ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hsome
  refine ⟨(p, 0), ?_⟩
  rw [clsM, hp]
  rfl

end DriverLite

end

end DLMST