import DLMST.DriverLite

/-!
# 第四百八十九批：总族前提空真——`DL : ∀ P E₀, DriverLite G P E₀ (tOf P E₀)` 不可满足

第四百八十八批把 487 的全局无界 `htd` 空真替换为逐实例 `hdisp` 前提，并宣称 `_disp` 收尾
非空真。本批机检一个**更底层**的空真：收尾面的总族前提

`DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)`

本身在 `E` 非空时**无居民**（任何 `tOf`）。

原因在 `DriverLite.hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P`：驱动结构要求实例的每条边
两端都落在**调用自己的点集** `P` 上（论文成立——每次调用都在子图上运行；`RoundData.ofScan`
同样以 `hends` 为参数）。但 `DL` 作为**全函数**必须也在非法实例 `(P = ∅, E₀ = {e})` 上取值，
那里 `hends` 要求 `G.src e ∈ ∅`：不可能。

* `no_lite_of_src_not_mem`：`G.src e ∉ P` 而 `e ∈ E₀` 的实例上任何轮数的 `DriverLite` 都不存在；
* `no_lite_empty_P`：`(∅, {e})` 上无驱动；
* `no_total_family`：`E` 非空时 `∀ P E₀, DriverLite G P E₀ (tOf P E₀)` 无居民；
* `no_total_family_exists`：`∃ tOf, …` 亦不可满足。

**结论**：全库 **31 个文件、104 处**（`grep "∀ (P : Finset V) (E₀ : Finset E), DriverLite"`）
把 `DL` 绑成总族的表面，在 `E` 非空时**都是空真**——包括 488 的 `_disp`／`_blockSplitCum_disp`、
479 的三个 `_linearAdm`、`theorem_4_1_driver_opt` 及驱动收尾的全部下游。488 的「非空真」只在
`htd` 层成立；`DL` 层仍空真。487 与 489 是两个独立的空真：487 在 `htd`（层级打包），489 在
`DL`（实例打包）。

**这不是数学错误而是打包方式**：论文的驱动只定义在调用会真正遇到的实例（子图、端点闭合）上，
把 `DL` 写成全函数是过强的类型。诚实修复（第四百九十批 `S4DriverFix`）：

1. 局部族 `DL : ∀ P E₀, EndsIn G P E₀ → DriverLite G P E₀ (tOf P E₀)`（`EndsIn` 就是
   `hends` 的显式化；可满足，`Gloop` 上有具体居民）；
2. 非法实例用 481 的全拒调用补齐成总 `Strategy`（`driverLeafCompat`），`Wf` 逐点成立；
3. 收尾面 `theorem_4_1_driver_ownP_disp_compat` 的 `hdisp`／`hAdmPres` 只在
   `Adm ∧ EndsIn` 实例上要求——这两层都逐实例可满足，并在 `Gloop` 上机检了端点级非空见证
   （`demo_disp_gloop`）。

**边界（诚实）**：`EndsIn` 只是 `hends` 的显式化；论文调用还要求 `P` 恰是 `E₀` 的点集（无孤立
点由 `Adm` 另行陈述）。`hdisp` 的逐实例推导（§3.5 证据＋`KB`＋子调用数据）仍是建模输入，本批
不动；`DriverCall`（带供给的旧结构）同样含 `hends`，343 批已判其在叶子边实例上空，此处不重复。
义务 4 不动。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

/-- **端点不在点集上的实例无驱动**：`hends` 要求实例的每条边两端都在调用点集里；`P` 缺一个
端点时，任何轮数下都不存在 `DriverLite`。 -/
theorem no_lite_of_src_not_mem {P : Finset V} {E₀ : Finset E} {e : E} (t : ℕ)
    (he : e ∈ E₀) (h : G.src e ∉ P) : ¬ Nonempty (DriverLite G P E₀ t) := by
  rintro ⟨R⟩
  exact h (R.hends e he).1

/-- **`P = ∅` 而 `E₀` 含边的实例无驱动**（取 `E₀` 的一条边，其源点不在 `∅`）。 -/
theorem no_lite_empty_P (t : ℕ) {e : E} :
    ¬ Nonempty (DriverLite G (∅ : Finset V) ({e} : Finset E) t) :=
  no_lite_of_src_not_mem t (Finset.mem_singleton_self e) (Finset.notMem_empty (G.src e))

/-- **总族不可满足**：`E` 非空时，任何 `tOf` 下 `∀ P E₀, DriverLite G P E₀ (tOf P E₀)` 都
没有居民——这是全库驱动收尾面 `DL` 前提的类型。 -/
theorem no_total_family [Nonempty E] (tOf : Finset V → Finset E → ℕ) :
    ¬ Nonempty (∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) := by
  rintro ⟨DL⟩
  obtain ⟨e⟩ := ‹Nonempty E›
  exact no_lite_empty_P (tOf ∅ {e}) ⟨DL ∅ {e}⟩

/-- **存在形式的同一判决**：不存在使总族可满足的 `tOf`。 -/
theorem no_total_family_exists [Nonempty E] :
    ¬ ∃ tOf : Finset V → Finset E → ℕ,
        Nonempty (∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) := by
  rintro ⟨tOf, h⟩
  exact no_total_family tOf h

end DriverLite

end DLMST
