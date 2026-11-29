/-
# 第一百六十六批：Lemma 3.2 的最后一个非算法前提——按权重排序的边序存在（WeightOrder）

第 163–165 批把 §3.2 的计数、辐条与 `SpokeSpec` 全部接到真实批量对象上，但 `batch_at_vertex`／
`batch_supported_or_project` 仍带着 `hw : OrderedByWeight G`（「环境边序与权重相容」）。论文的算法
本来就用一条**权重优先、同权按固定序破 tie** 的边序（§3.3「using the fixed edge order to break weight
ties」），`Boruvka.lean` 的 `wOrd` 正是这种序。本批把「存在性」机检：

* `wkey` —— 边到字典序键 `ℝ ×ₗ Fin |E|`：`(w(e), 枚举下标)`；
* `wkey_injective` —— 键单射（第二分量是等价）；
* `weightOrder` —— 沿 `wkey` 拉回的线性序（`LinearOrder.lift'`）；
* `weightOrder_le_iff` —— 该序的 `≤` 就是键的字典序（定义即得）；
* `weightOrder_weight_le` —— 字典序 `≤` 蕴含 `w(a) ≤ w(b)`：这正是 `OrderedByWeight` 的全部内容；
* `weightOrder_orderedByWeight` —— **`OrderedByWeight G` 在 `weightOrder G` 下成立**；
* `exists_orderedByWeight` —— 对任意带权图，存在使 `OrderedByWeight` 成立的边序（前提可满足）；
* `weightOrder_wOrd_iff` —— 在该序下 `wOrd G a b ↔ a ≤ b`：`Selection.lean` 的 `IsRep`「取最小」
  用的序与 `wOrd` 完全重合，即「按权重取最轻、同权按固定序」；
* `G4_orderedByWeight` —— 运行例 `G4`（权重 1,1,2 随边下标不减）在**环境序**下就满足前提。

诚实口径：本批证明的是**前提可满足**以及**算法所需边序的存在与实现**（`weightOrder` 可构造、无选择公理
之外的假设）。它**没有**把 `hw` 从既有定理的语句中删掉——环境 `LinearOrder E` 是库使用者在实例化
`WGraph` 时选定的，若选 `weightOrder G`，则 `weightOrder_orderedByWeight` 直接给出该前提；这一步是
**建模约定**，不是数学内容。§3.2 的其余接口（`BatchSpec`、`SpokeSpec`）与 B1/B2、一般 Lemma 3.7 不变。
-/
import DLMST.StopWitness
import DLMST.SpokeProv

namespace DLMST

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : WGraph V E}

/-- **权重键**：`w(e)` 在前、固定枚举下标破 tie，取字典序。 -/
noncomputable def wkey (G : WGraph V E) (e : E) : ℝ ×ₗ Fin (Fintype.card E) :=
  toLex (G.weight e, Fintype.equivFin E e)

theorem wkey_injective (G : WGraph V E) : Function.Injective (wkey G) := by
  intro a b h
  have h' : (G.weight a, Fintype.equivFin E a) = (G.weight b, Fintype.equivFin E b) :=
    toLex.injective h
  exact (Fintype.equivFin E).injective (Prod.mk.inj h').2

/-- **按权重优先、同权按下标破 tie 的边序**。 -/
noncomputable def weightOrder (G : WGraph V E) : LinearOrder E :=
  LinearOrder.lift' (wkey G) (wkey_injective G)

/-- 该序的 `≤` 就是键的字典序。 -/
theorem weightOrder_le_iff (G : WGraph V E) (a b : E) :
    (letI := weightOrder G; a ≤ b) ↔ wkey G a ≤ wkey G b := Iff.rfl

/-- 键的字典序展开。 -/
theorem wkey_le_iff (G : WGraph V E) (a b : E) :
    wkey G a ≤ wkey G b ↔ G.weight a < G.weight b ∨
      (G.weight a = G.weight b ∧ Fintype.equivFin E a ≤ Fintype.equivFin E b) := by
  unfold wkey
  exact Prod.Lex.toLex_le_toLex

/-- 字典序 `≤` 的两个分支都给出权重 `≤`。 -/
theorem weightOrder_weight_le (G : WGraph V E) {a b : E}
    (h : letI := weightOrder G; a ≤ b) : G.weight a ≤ G.weight b := by
  have h' : wkey G a ≤ wkey G b := h
  rw [wkey_le_iff] at h'
  rcases h' with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- **`OrderedByWeight` 在 `weightOrder` 下成立**：这就是「按权重取最轻」的序。 -/
theorem weightOrder_orderedByWeight (G : WGraph V E) :
    @OrderedByWeight V E (weightOrder G) G :=
  fun _ _ h => weightOrder_weight_le G h

/-- **前提可满足**：任意带权图都有使 `OrderedByWeight` 成立的边序。 -/
theorem exists_orderedByWeight (G : WGraph V E) :
    ∃ lo : LinearOrder E, @OrderedByWeight V E lo G :=
  ⟨weightOrder G, weightOrder_orderedByWeight G⟩

/-- **把前提接到环境序上**：若库使用者把 `E` 的线性序取成 `weightOrder G`（建模约定），
`OrderedByWeight G` 就是定理而非前提。 -/
theorem orderedByWeight_of_order_eq (lo : LinearOrder E) (h : lo = weightOrder G) :
    @OrderedByWeight V E lo G :=
  h.symm ▸ weightOrder_orderedByWeight G

/-- **与 `wOrd` 重合**：在 `weightOrder` 下，`Boruvka.lean` 的权重优先序 `wOrd` 恰是环境序本身，
于是 `Selection.lean` 的 `IsRep`（按环境序取最小）就是「按权重取最轻、同权按固定序」。 -/
theorem weightOrder_wOrd_iff (G : WGraph V E) (a b : E) :
    @wOrd V E (weightOrder G) G a b ↔ (letI := weightOrder G; a ≤ b) := by
  constructor
  · rintro (hlt | ⟨heq, hle⟩)
    · rw [weightOrder_le_iff]
      exact (wkey_le_iff G a b).mpr (Or.inl hlt)
    · exact hle
  · intro hle
    have h' : wkey G a ≤ wkey G b := hle
    rw [wkey_le_iff] at h'
    rcases h' with hlt | ⟨heq, _⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hle⟩

/-- 运行例 `G4`：权重 `1,1,2` 随边下标不减，环境序本身就满足前提。 -/
theorem G4_orderedByWeight : @OrderedByWeight (Fin 4) (Fin 3) inferInstance G4 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [G4]

end DLMST