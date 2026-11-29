import DLMST.AugCausal

/-!
# 第 261 批：增广森林一般不再是森林——`geomFamily` 不能直接延伸到增广史

第 249 批只机检了增广史的**卫生条件**（不越界、`hFsp`），没有说增广森林还是森林——
本批把这一点**定性**：一般不是。

* `not_isForest_insert_of_conn`：若 `e ∉ F` 且 `F` 已连通 `e` 的两端，则 `insert e F`
  不是森林（`IsForest.bridge` 的直接推论；甚至不需要 `F` 本身是森林）。
* `Gpar2`：两顶点、两条平行边 `0,1` 的图；平行边对在同一顶点对上构成环。
* `not_isForest_pair`：`{0,1}` 不是 `Gpar2` 的森林——两个单边集 `{0}`、`{1}` 各自是。
* `aug_not_isForest`：存在 `t=2` 的历史、轮次 `0`、返回 `{1}`，使第 `0` 轮森林 `{0}`
  是森林、返回 `{1}` 是森林，但增广后 `{0} ∪ {1}` 不是森林。

**结论（边界收紧）**：增广模型在森林性上扩大了模型——`geomFamily`／`truth_of_history`
一类**逐轮森林**的定理不能原样搬到增广史；计数路线（`all_misOn` + 真值估计，第 252／254 批）
不经过这层，故不受影响。B1 不变。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **加了「已连通端点的非环边」就不是森林**。 -/
theorem not_isForest_insert_of_conn {F : Finset E} {e : E}
    (he : e ∉ F) (hc : Conn G F (G.src e) (G.dst e)) :
    ¬ IsForest G (insert e F) := by
  intro h
  have hbr := IsForest.bridge h (Finset.mem_insert_self e F)
  rw [Finset.erase_insert he] at hbr
  exact hbr hc

/-- 两顶点、两条平行边 `0,1`。 -/
def Gpar2 : WGraph (Fin 2) (Fin 2) where
  endpoints _ := (0, 1)
  weight _ := 0

@[simp] theorem Gpar2_src (e : Fin 2) : Gpar2.src e = 0 := rfl
@[simp] theorem Gpar2_dst (e : Fin 2) : Gpar2.dst e = 1 := rfl
@[simp] theorem Gpar2_w (e : Fin 2) : Gpar2.weight e = 0 := rfl

/-- 单平行边集是森林（非环、另一条边不在集内）。 -/
theorem isForest_single (e : Fin 2) : IsForest Gpar2 ({e} : Finset (Fin 2)) := by
  refine IsForest.add IsForest.empty ?_ ?_
  · rw [Gpar2_src, Gpar2_dst]
    decide
  · intro h
    have h01 := conn_empty_eq h
    rw [Gpar2_src, Gpar2_dst] at h01
    exact absurd h01 (by decide)

/-- 两条平行边一起不是森林。 -/
theorem not_isForest_pair : ¬ IsForest Gpar2 ({0, 1} : Finset (Fin 2)) := by
  have h := not_isForest_insert_of_conn (G := Gpar2) (F := ({1} : Finset (Fin 2)))
    (e := (0 : Fin 2)) (by decide) ?_
  · exact h
  · show Conn Gpar2 ({1} : Finset (Fin 2)) 0 1
    exact Conn.step (1 : Fin 2) (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)))

/-- 见证历史：每轮森林都是 `{0}`，动作恒为 `project`。 -/
def Hpar2 : History (Fin 2) (Fin 2) 2 where
  spoke := fun _ _ _ => 0
  forest := fun _ _ => {0}
  pref := fun _ _ _ => Pref.project

/-- 第 `0` 轮森林并入返回 `{1}` 得 `{0,1}`。 -/
theorem aug_forest_Hpar2 :
    (Hpar2.aug (G := Gpar2) 0 ({1} : Finset (Fin 2))).forest 0 1 = {0, 1} := by
  simp [History.aug, Hpar2]

/-- **结论：增广把森林变成非森林**（逐轮森林性不延伸到增广史）。 -/
theorem aug_not_isForest :
    ∃ (H : History (Fin 2) (Fin 2) 2) (r : Fin 2) (F₁ : Finset (Fin 2)) (b i : Fin 2),
      IsForest Gpar2 (H.forest b i) ∧ IsForest Gpar2 F₁ ∧ r < i ∧
        ¬ IsForest Gpar2 ((H.aug (G := Gpar2) r F₁).forest b i) := by
  refine ⟨Hpar2, 0, {1}, 0, 1, isForest_single 0, isForest_single 1, by decide, ?_⟩
  rw [aug_forest_Hpar2]
  exact not_isForest_pair

end DLMST