import DLMST.DriverCall
import DLMST.KruskalSpan
import DLMST.Path

/-!
# 第三百四十三批：驱动结构的总供给假设在「叶子边」实例上可反驳（B6 边界的机检记录）

`DriverCall.hsupply` 要求每一轮、每个顶点都有**批次内的入射边不在前缀森林里**——即辐条总存在。
论文不要求这一点：`prefFind` 的「辐条缺失」情形正是为无辐条顶点准备的。本批机检该结构的
模型限制：

* `Path.exists_incident_head`：任何路径的首边在起点处入射（空路径除外）；
* `mem_preF_of_unique_incident`：若 `g` 是顶点 `v` 的**唯一**入射边且非自环，则凡扫过 `g`
  的前缀森林必含 `g`——生成森林要么加入 `g`，要么其连通路径的第一步就得用 `g`（唯一性）；
* `DriverCall.false_of_unique_incident`：于是只要实例里存在这样的叶子边（`g ∈ E₀`、`g` 是 `v`
  在整张图上的唯一入射边、非自环），**该结构在该实例上没有元素**（`Fin t` 非空时）；
* `no_driverCall_Gtree2`：两顶点一边的树上，`DriverCall Gtree2 univ univ 1` 不可居留。

**边界（诚实）**：这是**反驳记录**，不是替代方案——它说明「总供给」是驱动层强加于算法的
建模假设，B6 的「一般调度」在该结构下不能覆盖含叶子边的实例；忠实于论文的做法是把「辐条
缺失」当作一等情形（`prefFind` 已区分），去掉总供给后重建驱动层（`hFsp` 则需改为条件式：
在辐条存在处避免森林）。该重建尚未写（约 300 行，接口涉及 `history_hFsp`／`hsupply` 的全部
消费端）。`hproj`、`hret`／`hsub`、排序代价、均摊、义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- 路径的首边在起点处入射（空路径除外）。 -/
theorem Path.exists_incident_head {u v : V} {es : List E} (p : Path G u es v) :
    es = [] ∨ ∃ e ∈ es, incident G u e := by
  cases p with
  | nil => exact Or.inl rfl
  | fwd e hs hd rest => exact Or.inr ⟨e, List.mem_cons_self, Or.inl hs⟩
  | bwd e hd hs rest => exact Or.inr ⟨e, List.mem_cons_self, Or.inr hd⟩

/-- **唯一入射边必在前缀森林里**：`g` 是 `v` 的唯一入射边、非自环，且被 `t²` 轮扫到。 -/
theorem mem_preF_of_unique_incident (sc : ℕ → List E) (t : ℕ) {v : V} {g : E}
    (hmem : g ∈ scannedUpTo sc (t ^ 2)) (hloop : G.src g ≠ G.dst g)
    (hinc : incident G v g) (huniq : ∀ e : E, incident G v e → e = g) :
    g ∈ preF (G := G) sc (t ^ 2) := by
  have hconn := (isSpanningForestOf_preF (G := G) sc (t ^ 2)).2.2 g hmem hloop
  rcases hinc with hsrc | hdst
  · obtain ⟨es, p, hes⟩ := path_of_conn hconn
    rw [hsrc] at p
    rcases Path.exists_incident_head p with hnil | ⟨e, hees, hin⟩
    · rw [hnil] at p
      cases p
      exact absurd hsrc hloop
    · have heg : e = g := huniq e hin
      rw [← heg]
      exact hes e hees
  · obtain ⟨es, p, hes⟩ := path_of_conn hconn.symm
    rw [hdst] at p
    rcases Path.exists_incident_head p with hnil | ⟨e, hees, hin⟩
    · rw [hnil] at p
      cases p
      exact absurd hdst.symm hloop
    · have heg : e = g := huniq e hin
      rw [← heg]
      exact hes e hees

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **总供给假设的机检反驳**：实例含「叶子边」（`v` 在整张图上的唯一入射边 `g`，非自环，`g ∈ E₀`）
时，`DriverCall` 结构为空（`t ≥ 1`）。 -/
theorem false_of_unique_incident (R : DriverCall G P E₀ t) (i j : Fin t) {v : V} {g : E}
    (hg0 : g ∈ E₀) (hloop : G.src g ≠ G.dst g)
    (huniq : ∀ e : E, incident G v e → e = g) : False := by
  obtain ⟨e, he, hout⟩ := R.hsupply i j v
  have hince : incident G v e := (mem_Bv.mp he).2
  have heg : e = g := huniq e hince
  have hsc : g ∈ scannedUpTo R.sc (t ^ 2) := by
    obtain ⟨k, hk, hm⟩ := scanOfSlot_cover R.slot P E₀ hg0
    show g ∈ ((List.range (t ^ 2)).flatMap R.sc).toFinset
    rw [List.mem_toFinset, List.mem_flatMap]
    exact ⟨k, List.mem_range.mpr hk, hm⟩
  have hpre : g ∈ preF (G := G) R.sc (t ^ 2) :=
    mem_preF_of_unique_incident R.sc t hsc hloop (heg ▸ hince) huniq
  exact hout (heg ▸ hpre)

end DriverCall

/-- 两顶点一边的树（唯一一条边连接两个不同顶点）。 -/
def Gtree2 : WGraph (Fin 2) (Fin 1) where
  endpoints _ := (0, 1)
  weight _ := 0

/-- **具体反驳**：这棵树上不存在 `DriverCall`（`t = 1`）。 -/
theorem no_driverCall_Gtree2 :
    ¬ Nonempty (DriverCall Gtree2 (Finset.univ : Finset (Fin 2))
      (Finset.univ : Finset (Fin 1)) 1) := by
  rintro ⟨R⟩
  exact R.false_of_unique_incident (0 : Fin 1) (0 : Fin 1) (v := 0) (g := 0)
    (Finset.mem_univ _) (by decide) (fun e _ => Subsingleton.elim e 0)

end DLMST