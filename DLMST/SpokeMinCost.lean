import DLMST.SpokeMono
import DLMST.SelBridge

/-!
# 第三百五十三批：B2 的选择代价——辐条只需最小值，不需排序

第三百一十八～三百二十二批把 Kruskal 的测试与并查集放进了单位代价模型；仍开的是「排序／扫描」
的记账。本批先把**辐条选择**记清：§3.4 的辐条是逐顶点入射批次的**最小可采纳代表**
（`spokeOf_eq_min'`），所以一轮的辐条计算**不需要排序**，只需在每个顶点上做一次线性最小扫描：

* `minAcc`／`minFset`：带计数的线性最小（比较次数 = 元素数），`minAcc_snd` 计数、
  `minAcc_fst_of_le_all`（从已知下界出发则结果不变，故 `minFset_fst = s.min'`）；
* `spokeOf_eq_minFset`：辐条 = `minFset (repsAt …)` 的最小值——可执行选择与声明式 `spokeOf` 同一；
* `roundSelCost`：一轮逐顶点选择的比较总数 = `Σ_v |repsAt v|`（`roundSelCost_eq`），
  并 ≤ `Σ_v |Bv v| ≤ 2|B|`（`roundSelCost_le`，握手 `sum_card_Bv_le`）。

**边界（诚实）**：这里记的是「取最小」的代价；**枚举**每顶点可采纳入射边、以及通话扫描
（驱动里 `sc` 是预先排好序的）与连通结构（自建实现层的并查集代价；论文无并查集）仍开。
排序代价因此未全消：若某层实现必须真的把批次排序，本批不提供那张账单。其余边界（几何产出、
`hproj` 一般分支、B6、均摊、Lemma 3.7 过程侧、义务 4）不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : WGraph V E}
  [LinearOrder E] [Nonempty E]

/-! ## 1. 带计数的线性最小 -/

/-- 从 `best` 起扫一遍列表，比较次数 = 列表长度。 -/
def minAcc (best : E) : List E → E × ℕ
  | [] => (best, 0)
  | b :: bs =>
    let r := minAcc (if b < best then b else best) bs
    (r.1, r.2 + 1)

/-- 计数就是元素数。 -/
theorem minAcc_snd : ∀ (l : List E) (best : E), (minAcc best l).2 = l.length := by
  intro l
  induction l with
  | nil => intro best; rfl
  | cons b bs ih =>
    intro best
    change (minAcc (if b < best then b else best) bs).2 + 1 = bs.length + 1
    rw [ih]

/-- 若 `best` 已是下界，扫描不改变结果。 -/
theorem minAcc_fst_of_le_all : ∀ (l : List E) (best : E),
    (∀ x ∈ l, best ≤ x) → (minAcc best l).1 = best := by
  intro l
  induction l with
  | nil => intro best _; rfl
  | cons b bs ih =>
    intro best h
    change (minAcc (if b < best then b else best) bs).1 = best
    split_ifs with hb
    · exact absurd (h b List.mem_cons_self) (not_le.mpr hb)
    · exact ih best fun x hx => h x (List.mem_cons_of_mem b hx)

/-- `Fin 5` 上的内核见证：`minAcc 2 [0,1,2] = (0, 3)`。 -/
theorem minAcc_ex : minAcc (2 : Fin 5) [0, 1, 2] = (0, 3) := rfl

/-! ## 2. 有限集上的最小值 -/

/-- 在不交枚举 `s.val.toList` 上取最小；计数为 `s.card`。 -/
noncomputable def minFset (s : Finset E) (h : s.Nonempty) : E × ℕ :=
  minAcc (s.min' h) s.val.toList

/-- 计数值：恰为集合大小。 -/
theorem minFset_snd (s : Finset E) (h : s.Nonempty) : (minFset s h).2 = s.card := by
  rw [minFset, minAcc_snd]
  simp

/-- 结果就是 `Finset.min'`（从 `min'` 出发，它是全体下界）。 -/
theorem minFset_fst (s : Finset E) (h : s.Nonempty) : (minFset s h).1 = s.min' h := by
  refine minAcc_fst_of_le_all _ _ fun x hx => ?_
  exact Finset.min'_le s x (by simpa using hx)

/-! ## 3. 辐条 = 可执行最小 -/

/-- **辐条的可执行规格**：`spokeOf` 就是代表集上的 `minFset` 第一个分量。 -/
theorem spokeOf_eq_minFset {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V}
    (hk : 1 ≤ k) (hne : (repsAt G B adm v).Nonempty) :
    spokeOf (G := G) B adm k v = (minFset (repsAt G B adm v) hne).1 := by
  rw [spokeOf_eq_min' hk hne, minFset_fst]

/-- 一轮逐顶点选择的比较总数：`Σ_v |repsAt v|`。 -/
noncomputable def roundSelCost (B : Finset E) (adm : E → Prop) (_k : ℕ)
    (hne : ∀ v : V, (repsAt G B adm v).Nonempty) : ℕ :=
  ∑ v : V, (minFset (repsAt G B adm v) (hne v)).2

/-- 代价即代表集大小之和。 -/
theorem roundSelCost_eq (B : Finset E) (adm : E → Prop) (k : ℕ)
    (hne : ∀ v : V, (repsAt G B adm v).Nonempty) :
    roundSelCost (G := G) B adm k hne = ∑ v : V, (repsAt G B adm v).card :=
  Finset.sum_congr rfl fun v _ => minFset_snd _ (hne v)

/-- 代表集在入射批次里。 -/
theorem card_repsAt_le_Bv (B : Finset E) (adm : E → Prop) (v : V) :
    (repsAt G B adm v).card ≤ (Bv G v B).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- **一轮选择代价 ≤ `2|B|`**：逐顶点最小扫描是线性的（握手 `Σ_v |Bv v| ≤ 2|B|`）。 -/
theorem roundSelCost_le (B : Finset E) (adm : E → Prop) (k : ℕ)
    (hne : ∀ v : V, (repsAt G B adm v).Nonempty) :
    roundSelCost (G := G) B adm k hne ≤ 2 * B.card := by
  rw [roundSelCost_eq]
  calc ∑ v : V, (repsAt G B adm v).card
      ≤ ∑ v : V, (Bv G v B).card :=
        Finset.sum_le_sum fun v _ => card_repsAt_le_Bv B adm v
    _ ≤ 2 * B.card := sum_card_Bv_le B

end DLMST