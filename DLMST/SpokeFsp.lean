import DLMST.DriverCall
import DLMST.SpokeAvoid

/-!
# 第三百四十四批：`hFsp` 的忠实接口——只需「辐条避 `F`」，不要总供给

第三百四十三批机检了驱动结构的 `hsupply`（逐轮逐顶点有批次外的入射边）在叶子实例上不可满足；
它的用途之一是推出 `hFsp`（森林里没有辐条）。本批把这条用途**解耦**：

* `hFsp_of_spokes_notMem`（第 155 批已有，本批复用）：森林 ⊆ `F` ∧ 辐条 ∉ `F` ⟹ `hFsp`；
* `spokeTable_notMem_of_nonempty`：选择非空处的辐条表条目 ∉ `F`（选择性判据，不查批次供给）；
* `DriverCall.history_hFsp_of_spokeNotMem`：**忠实接口**——把「辐条（作为 `E` 的元素）不在 `F` 里」
  直接作为假设。这是论文 `⊥ ∉ F` 在「辐条必须是 `E` 的元素」这一编码下的忠实转写：
  论文的缺失辐条是 `⊥`（不是边），形式化里只能是某个边，于是要求它避开 `F` 是编码代价，
  不是算法要求；
* `DriverCall.history_hFsp_of_selNonempty`：若每轮每顶点的选择非空（这正是第 341 批可执行表
  桥接里出现的假设），则辐条表避开 `F`，故 `hFsp`——默认值 `dflt` 不影响 `hFsp`。

**边界（诚实）**：本批只解除 `hFsp` 对总供给的依赖；`hsupply` 在 §3.5 计数里还有一处
（抽样需要对每个顶点存在**可用的**候选，`hadm`），那里仍是前提。忠实重建（把「辐条缺失」升为
一等情形、`hFsp` 条件式化）在计数侧的改动尚未写；`hproj`、`hret`／`hsub`、`hBfroz`、排序代价、
均摊、义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- 选择非空处的辐条表条目避开 `F`（不查批次供给）。 -/
theorem spokeTable_notMem_of_nonempty {t : ℕ} (B : Fin t → Fin t → Finset E) (F : Finset E)
    (k : ℕ) [Nonempty E] (i j : Fin t) (v : V)
    (hne : (selAt G (B i j) (fun x => x ∉ F) k v).Nonempty) :
    spokeTable (G := G) B (fun x => x ∉ F) k i j v ∉ F :=
  selAt_adm (adm := fun x => x ∉ F)
    (spokeTable_mem (G := G) B (fun x => x ∉ F) k i j v hne)

namespace DriverCall

variable [Nonempty E] {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverCall G P E₀ t)

/-- **`hFsp` 的忠实接口**：辐条不在 `F` 里即可（`⊥ ∉ F` 的编码转写），不要批次供给。 -/
theorem history_hFsp_of_spokeNotMem
    (hspoke : ∀ (b i : Fin t) (v : V), R.history.spoke b i v ∉ R.roundData.F) :
    ∀ (b i : Fin t) (g : E), g ∈ R.history.forest b i →
      ¬ IsSpoke (R.history.spoke b i) g :=
  hFsp_of_spokes_notMem R.history R.roundData.F
    (fun b i => by
      show forestUpTo R.roundData (b, i) ⊆ R.roundData.F
      exact forestUpTo_sub R.roundData (b, i)) hspoke

/-- 选择非空（第 341 批桥接的假设）⟹ `hFsp`——可执行表的默认值不影响森林侧。 -/
theorem history_hFsp_of_selNonempty
    (hne : ∀ (i j : Fin t) (v : V),
      (selAt G (R.B i j) (fun x => x ∉ R.roundData.F) R.quota v).Nonempty) :
    ∀ (b i : Fin t) (g : E), g ∈ R.history.forest b i →
      ¬ IsSpoke (R.history.spoke b i) g := by
  refine history_hFsp_of_spokeNotMem R (fun b i v => ?_)
  show spokeTable (G := G) R.B (fun x => x ∉ R.roundData.F) R.quota b i v ∉ R.roundData.F
  exact spokeTable_notMem_of_nonempty R.B R.roundData.F R.quota b i v (hne b i v)

end DriverCall

end DLMST