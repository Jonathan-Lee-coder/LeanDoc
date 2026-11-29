import DLMST.KidData

/-!
# 第四百五十七批：批次规模界 `|cbatch r| ≤ 2(n−1)` 不是算法事实——机检反驳

`KidData.kidBoundOfBatches` 把 p. 24 的逐轮输入界当成**批次规模界**使用：
`hcard : ∀ p, (cbatch E₀ slot p).card ≤ 2 * (P.card − 1)`，其中
`cbatch E₀ slot p = E₀.filter (slot · = p)` 是**派发到该轮的实例边**。本批做两件事：

1. **结构事实**：各轮批次是 `E₀` 的划分，故 `Σ_p |cbatch p| = |E₀|`
   （`sum_card_cbatch`）。于是 `hcard` 蕴含 `|E₀| ≤ t²·2(n−1)`（`card_le_of_batch_card_bound`）
   ——它是一条**调度约束**，不是可推出的计数。
2. **机检反驳**：两条顶点、五条平行边、`t = 1`（单轮）的实例上该轮批次恰是全部 5 条边，
   超过 `2(n−1) = 2`（`cbatch_gt_two_mul_pred`）。因此 `hcard` 对合法实例不成立，
   `kidBoundOfBatches` 的假设面**不可满足**于该实例。

**论文口径（核对 `final.pdf` p. 24）**：论文的 `2(n−1)` 是**精确 MSF 调用输入**的界——
「每次调用以旧森林与子森林为输入，各至多 `n_c − 1` 条」，即 `roundIn i ⊆ Fold ∪ Fnew i`。
这与「派发到该轮的批次」是两个对象：批次含非森林边，规模可达 `|E₀|`。
论文式的接口已经机检存在（`KidBoundCall.ofForests`：由两片森林的容器关系推出两张数字表），
本层未编码的是 §3.6 的覆盖声明「被派发的轮边 ∈ 保留集 ∪ ⋃(MSF 调用输入)」——驱动模型不记录
逐轮 MSF 调用，故这是**建模缺口**而非算术缺口。

**边界（诚实）**：`kidBoundOfBatches`／`kidBoundOfInp` 本身仍是正确的条件定理（前提真则有结论）；
本批只反驳「`hcard` 是算法事实」这一读法，并用 `ofForests` 指明论文口径的替代。义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {E : Type*} [Fintype E] [DecidableEq E] {t : ℕ}

/-- **各轮批次划分 `E₀`**：`Σ_p |cbatch p| = |E₀|`（`slot` 把每条边送进恰好一个槽位）。 -/
theorem sum_card_cbatch (E₀ : Finset E) (slot : E → Fin (t ^ 2)) :
    (∑ p : Fin (t ^ 2), (cbatch E₀ slot p).card) = E₀.card := by
  have := Finset.card_eq_sum_card_fiberwise (s := E₀)
    (t := (Finset.univ : Finset (Fin (t ^ 2)))) (f := slot) (fun e _ => Finset.mem_univ _)
  simpa [cbatch] using this.symm

/-- **逐轮规模界是调度约束**：若每轮批次 ≤ `2(n−1)`，则 `|E₀| ≤ t²·2(n−1)`。
反过来说，任何 `|E₀| > t²·2(n−1)` 的实例都不可能满足 `hcard`。 -/
theorem card_le_of_batch_card_bound (E₀ : Finset E) (slot : E → Fin (t ^ 2)) {n : ℕ}
    (h : ∀ p : Fin (t ^ 2), (cbatch E₀ slot p).card ≤ 2 * (n - 1)) :
    E₀.card ≤ t ^ 2 * (2 * (n - 1)) := by
  rw [← sum_card_cbatch E₀ slot]
  calc (∑ p : Fin (t ^ 2), (cbatch E₀ slot p).card)
      ≤ ∑ _p : Fin (t ^ 2), 2 * (n - 1) := Finset.sum_le_sum (fun p _ => h p)
    _ = t ^ 2 * (2 * (n - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ## 反驳实例：两条顶点、五条平行边、单轮 -/

/-- 两条顶点之间的五条平行边（权重 = 下标），单轮调度 `t = 1` 的合法实例图。 -/
noncomputable def ceG : WGraph (Fin 2) (Fin 5) where
  endpoints _ := (0, 1)
  weight e := ((e : ℕ) : ℝ)

/-- **单轮批次 = 全部 5 条边，超过 `2(n−1) = 2`**：逐轮批次规模界对合法实例不成立
（该轮接收所有平行边）。 -/
theorem cbatch_gt_two_mul_pred :
    2 * ((Finset.univ : Finset (Fin 2)).card - 1) <
      (cbatch (t := 1) (Finset.univ : Finset (Fin 5)) (fun _ => (0 : Fin 1)) (0 : Fin 1)).card := by
  have hc : (cbatch (t := 1) (Finset.univ : Finset (Fin 5)) (fun _ => (0 : Fin 1))
      (0 : Fin 1)).card = 5 := by
    unfold cbatch
    simp
  rw [hc]
  norm_num

/-- 反驳实例是合法实例数据：`ceG` 的每条边两端都在 `P = univ : Finset (Fin 2)` 中
（`DriverCall.hends` 的形状）。 -/
theorem ceG_hends : ∀ e ∈ (Finset.univ : Finset (Fin 5)),
    ceG.src e ∈ (Finset.univ : Finset (Fin 2)) ∧
      ceG.dst e ∈ (Finset.univ : Finset (Fin 2)) := by
  intro e _
  simp [WGraph.src, WGraph.dst, ceG]

/-- **逐轮规模界不是调度可推出的性质**：在 `Fin 2` 顶点、`Fin 5` 平行边、`t = 1`
的实例上（`P = E₀ = univ`、`slot` 唯一），`|cbatch 0| = 5` 而 `2(|P|−1) = 2`。
因此 `KidData` 的 `hcard` 前提在这一合法实例上失败。 -/
theorem hcard_not_derivable :
    ¬ (∀ (P : Finset (Fin 2)) (E₀ : Finset (Fin 5)) (slot : Fin 5 → Fin 1) (p : Fin 1),
        (cbatch (t := 1) E₀ slot p).card ≤ 2 * (P.card - 1)) := by
  intro h
  have hb := h Finset.univ Finset.univ (fun _ => 0) 0
  have h5 : (cbatch (t := 1) (Finset.univ : Finset (Fin 5)) (fun _ => (0 : Fin 1))
      (0 : Fin 1)).card = 5 := by
    unfold cbatch
    simp
  rw [h5] at hb
  norm_num at hb

end DLMST
