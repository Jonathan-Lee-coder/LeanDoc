import DLMST.ForestMono

/-!
# 第 128 批：辐条不重于 `e` 的选择集来源

投影判据（第 125 批）与几何化义务（第 126、127 批）里还剩一条几何前提：「`e` 两端的辐条
都不重于 `e`」（`hwu`／`hwv`）。本批把它落到**选择集成员条件**上：

* `history_spoke_weight_le_of_mem`：若 `e` 本身在本轮批次的选择集 `selAt` 里（在该端点处），
  则表历史在该端点的辐条不重于 `e`——辐条是 `selAt` 的最小元（`spokeOf_le` + 权序
  `OrderedByWeight`）。

**第 243 批废除**：本批原先的封装 `badFor_of_selObligations`／`evidenceOn_of_selObligations`／
`card_U_le_number_bound_of_selObligations` 已删除（同因：几何/成员前提迫使全 `supported`，
每边前提不可满足，见 `VacAudit.selObligations_unsupp_false`）。保留的是选择集成员引理。

**口径记账（选择集是截断的）**：论文里辐条是本轮批次 `B(v)` 里的最轻边，于是「`e` ∈ 本轮批次
⟹ 辐条 ≤ `e`」直接成立；本形式化里辐条是选择集 `selAt`（按「另一端」分组、每组取最轻、再取最轻
的 `quota` 个）的最小元，故需要的成员前提是 `e ∈ selAt` 而非更弱的 `e ∈ B`。这不是论文论证的
缺口——`e ∈ B` 推出辐条 ≤ `e` 需要「选择集包含 `e` 所代表的组」，而在批次按重量扫描的次序里，
`e` 在自己的轮次被扫描时正是该组的最轻代表——但该推理依赖轮内扫描次序，当前驱动模型没有记录
轮内次序，故本批只到「成员条件」为止。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **选择集成员 ⟹ 辐条不重于 `e`。** 辐条是 `selAt` 的最小元。 -/
theorem history_spoke_weight_le_of_mem (R : DriverCall G P E₀ t) (hw : OrderedByWeight G)
    {b i : Fin t} {v : V} {e : E}
    (he : e ∈ selAt G (R.B b i) (fun f => f ∉ R.roundData.F) R.quota v) :
    G.weight (R.history.spoke b i v) ≤ G.weight e := by
  change G.weight (spokeTable (G := G) R.B (fun f => f ∉ R.roundData.F) R.quota b i v) ≤
    G.weight e
  exact spokeOf_weight_le (G := G) hw ⟨e, he⟩ he

end DriverCall

end DLMST