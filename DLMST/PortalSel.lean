/-
# 第一百六十五批：真实选择上的门户界与 §3.6 层顶点衰减（PortalSel）

`BatchSel.batchSpec_selAt` 证明具体选择函数 `selAt`（取排序后代表的前 `k` 条）**无条件**满足
`BatchSpec`。于是第 163 批的门户界不再需要 `BatchSpec` 作为输入：

* `level_child_bound_selAt` — 取半径 `r = 8t³`、配额 `k = r²`，实际选择 `selAt` 上存在门户集 `P`
  覆盖每个满配额顶点的 `Sv`，且 `8t³·|P| ≤ 2|V|`；
* `child_vertices_le` — 该预算蕴含论文 §3.6 的层顶点衰减：`t²` 个子实例各带 `≤ t·|P|` 个门户时
  合计 `t²·t·|P| ≤ |V|/4`（实数形式，与 `Section36.children_vertices_le` 的算术一致）；
* `declared_card_selAt` — `|D| ≤ kn` 在 `selAt` 上同样无条件；
* `demo_G4_level` — 在 4 顶点见证上取 `t = 1`：预算变成 `8|P| ≤ 8`，即 `|P| ≤ 1`。

诚实口径：这是 §3.2 的**选择与门户**接上 §3.6 的**层计数**；「子实例确实由这些门户组成」（`hukid`、
逐调用记账）仍按既有接口给定，`t`、`k` 的数值关系由调用者按论文 `r = 8t³`、`k = r²` 代入。B1/B2 与
一般 Lemma 3.7 不变。
-/
import DLMST.SpokeProv
import DLMST.BatchSel

namespace DLMST

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {B : Finset E} {adm : E → Prop} {k : ℕ}

/-- **`|D| ≤ kn` 对真实选择无条件成立。 -/
theorem declared_card_selAt (B : Finset E) (adm : E → Prop) (k : ℕ) :
    (Dcl (selAt G B adm k)).card ≤ k * Fintype.card V :=
  card_Dcl_le (batchSpec_selAt G B adm k)

/-- **`r = 8t³`、`k = r²` 上的门户界（真实选择）**：存在门户集 `P` 覆盖每个满配额顶点的 `Sv`，
且预算 `8t³·|P| ≤ 2|V|`。 -/
theorem level_child_bound_selAt (t : ℕ) (ht : 0 < t) (B : Finset E) (adm : E → Prop) :
    ∃ P : Finset V,
      (∀ v, (selAt G B adm ((8 * t ^ 3) * (8 * t ^ 3)) v).card = 8 * t ^ 3 * (8 * t ^ 3) →
        ∃ x ∈ Sv G v (selAt G B adm ((8 * t ^ 3) * (8 * t ^ 3))), x ∈ P) ∧
        8 * t ^ 3 * P.card ≤ 2 * Fintype.card V := by
  have hr : 0 < 8 * t ^ 3 := Nat.mul_pos (by norm_num) (Nat.pow_pos ht)
  exact sv_portal_bound (G := G) (B := B) (adm := adm)
    (sel := selAt G B adm ((8 * t ^ 3) * (8 * t ^ 3)))
    (k := (8 * t ^ 3) * (8 * t ^ 3)) (r := 8 * t ^ 3)
    (batchSpec_selAt G B adm _) hr (le_refl _)

/-- **§3.6 的层顶点衰减**：`t²` 个子实例、每个带 `≤ t·|P|` 个门户，合计 `≤ |V|/4`。 -/
theorem child_vertices_le (t : ℕ) (P : Finset V)
    (hbudget : 8 * t ^ 3 * P.card ≤ 2 * Fintype.card V) :
    (t : ℝ) ^ 2 * ((t : ℝ) * (P.card : ℝ)) ≤ (Fintype.card V : ℝ) / 4 := by
  have h' : (8 : ℝ) * (t : ℝ) ^ 3 * (P.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
    exact_mod_cast hbudget
  calc (t : ℝ) ^ 2 * ((t : ℝ) * (P.card : ℝ))
      = (t : ℝ) ^ 3 * (P.card : ℝ) := by ring
    _ ≤ (Fintype.card V : ℝ) / 4 := by nlinarith

/-- **两条合起来**：真实选择的门户预算 ⟹ 层顶点衰减。 -/
theorem level_decay_selAt (t : ℕ) (ht : 0 < t) (B : Finset E) (adm : E → Prop) :
    ∃ P : Finset V,
      (∀ v, (selAt G B adm ((8 * t ^ 3) * (8 * t ^ 3)) v).card = 8 * t ^ 3 * (8 * t ^ 3) →
        ∃ x ∈ Sv G v (selAt G B adm ((8 * t ^ 3) * (8 * t ^ 3))), x ∈ P) ∧
        8 * t ^ 3 * P.card ≤ 2 * Fintype.card V ∧
          (t : ℝ) ^ 2 * ((t : ℝ) * (P.card : ℝ)) ≤ (Fintype.card V : ℝ) / 4 := by
  obtain ⟨P, hcov, hbudget⟩ := level_child_bound_selAt (G := G) t ht B adm
  exact ⟨P, hcov, hbudget, child_vertices_le t P hbudget⟩

/-- 4 顶点见证、`t = 1`：数值上 `k = 64`、预算 `8|P| ≤ 8`（即 `|P| ≤ 1`），层界为 `|P| ≤ 1`。 -/
theorem demo_G4_level :
    ∃ P : Finset (Fin 4),
      (∀ v, (selAt G4 (Finset.univ : Finset (Fin 3)) (fun (_ : Fin 3) => True) ((8 * 1 ^ 3) * (8 * 1 ^ 3)) v).card =
          (8 * 1 ^ 3) * (8 * 1 ^ 3) →
        ∃ x ∈ Sv G4 v (selAt G4 (Finset.univ : Finset (Fin 3)) (fun (_ : Fin 3) => True) ((8 * 1 ^ 3) * (8 * 1 ^ 3))), x ∈ P) ∧
      8 * P.card ≤ 2 * Fintype.card (Fin 4) ∧
        (1 : ℝ) ^ 2 * ((1 : ℝ) * (P.card : ℝ)) ≤ (Fintype.card (Fin 4) : ℝ) / 4 :=
  level_decay_selAt (G := G4) (E := Fin 3) (B := Finset.univ) (adm := fun (_ : Fin 3) => True) 1 (by norm_num)

end DLMST