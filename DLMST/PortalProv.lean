/-
# 第一百六十三批：§3.2 门户选择在真实批次对象上的实例（PortalProv）

`Portals.portal_bound` 是对任意集合族 `S : α → Finset α` 的纯计数定理；`Batch.lean` 则把 §3.2 的
批量对象落实：`BatchSpec` 是选择程序的保证，`Sv G v sel` 是 `v` 的已选代表所达的邻点集，
`card_Sv` 证明 `|Sv| = |sel v|`（每个群最多一个代表）。此前两者**没有接上**——`Portals.lean`
结尾自记「未形式化：`S` 确实来自批量代表……」。本文件把门户计数接批量对象：

* `sv_card_ge` — 满配额顶点的 `Sv` 满足 `portal_bound` 的规模前提 `r² ≤ |Sv|`；
* `sv_portal_bound` — 于是存在门户集 `P` 覆盖**每个**满配额 `Sv`（`Sv ∩ P ≠ ∅`），且 `r·|P| ≤ 2|V|`；
* `exists_cnd_of_portals` — 与 `Batch.lean` 的 `exists_cnd` 组装：每个满配额顶点都有一条被选中的
  批量边打到门户上（即 `SpokeSpec` 的候选辐条存在性）。

唯一的新数值前提是 `k` 与半径的关系 `r² ≤ k`——论文里 `k = r²`，`hrk` 就是它。

记账：`portal_bound` 的命题是「存在一个同时覆盖全部族的门户集」，比论文逐族「选第一个入 `Sv` 的门户」
更强；`SpokeSpec` 的另两条（候选取轻得新辐条、`incident`）不在本文件，仍是接口。
-/
import DLMST.Batch
import DLMST.Portals

namespace DLMST

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {B : Finset E} {adm : E → Prop} {k r : ℕ} {sel : V → Finset E}

/-- **满配额顶点的 `Sv` 不小子 `r²`**：`|Sv| = |sel v| = k ≥ r²`。 -/
theorem sv_card_ge (hsel : BatchSpec G B adm k sel) (hrk : r * r ≤ k) :
    ∀ v ∈ (Finset.univ : Finset V).filter (fun v => (sel v).card = k),
      r * r ≤ (Sv G v sel).card := by
  intro v hv
  rw [card_Sv hsel v, (Finset.mem_filter.mp hv).2]
  exact hrk

/-- **门户覆盖的批量形式**（Lemma 3.2 第二句，接在真实 `Sv` 上）：`portal_bound` 作用在满配额
顶点族与 `Sv` 上，得到覆盖每个满配额 `Sv` 的门户集 `P`，且 `r·|P| ≤ 2n`。 -/
theorem sv_portal_bound (hsel : BatchSpec G B adm k sel) (hr : 0 < r) (hrk : r * r ≤ k) :
    ∃ P : Finset V,
      (∀ v, (sel v).card = k → ∃ x ∈ Sv G v sel, x ∈ P) ∧
      r * P.card ≤ 2 * Fintype.card V := by
  obtain ⟨P, hcov, hcard⟩ :=
    portal_bound (𝓢 := (Finset.univ : Finset V).filter (fun v => (sel v).card = k))
      (S := fun v => Sv G v sel) (r := r) hr (sv_card_ge hsel hrk)
  refine ⟨P, fun v hv => ?_, hcard⟩
  obtain ⟨x, hx⟩ := hcov v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
  exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩

/-- **候选辐条来自门户覆盖**：与 `exists_cnd` 组装——每个满配额顶点都有一条选中的批量边端在
门户上。这正是 `SpokeSpec` 第一条的批量层形式。 -/
theorem exists_cnd_of_portals (hsel : BatchSpec G B adm k sel) (hr : 0 < r) (hrk : r * r ≤ k) :
    ∃ P : Finset V,
      (∀ v, (sel v).card = k → ∃ f ∈ sel v, other G v f ∈ P) ∧
      r * P.card ≤ 2 * Fintype.card V := by
  obtain ⟨P, hcov, hcard⟩ := sv_portal_bound hsel hr hrk
  refine ⟨P, fun v hv => exists_cnd hsel P ?_ v hv, hcard⟩
  intro v hkSv
  have h1 : (Sv G v sel).card ≤ k := (card_Sv hsel v).trans_le (hsel.card_le v)
  have h2 : (Sv G v sel).card = k := le_antisymm h1 hkSv
  exact hcov v (by rw [← card_Sv hsel v]; exact h2)

end DLMST