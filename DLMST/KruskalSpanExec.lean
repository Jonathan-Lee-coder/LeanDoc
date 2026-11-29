import DLMST.UFCompress

/-!
# 第三百二十七批：B2 第十块——可执行折叠的生成性（KruskalSpanExec）

第一百七十六批已在**非可执行**的 `K` 累加器口径下机检过「Kruskal 前缀是所扫边集的生成森林」。
本批对第 324–326 批的**可执行折叠** `kfold`/`kruskal`（父函数 + 接受边集）复证同一件事，
补上执行接口所需的另一半：

* **`kfold_subset`**：折叠只增不减，初集 `F ⊆` 终集；
* **`kfold_spanning`**：边表里每条非自环边 `e ∈ l`，终集都连通 `src e` 与 `dst e`
  （接受时它是新边本身；丢弃时由「根同 ⟹ 已连通」给出；旧边由归纳假设 + 单调性）；
* **`kruskal_spanning`**：从 `id, ∅` 出发的版本；
* **`kruskal_spanning_forest`**：合起来——`kruskal G l` 是边表 `l` 的**生成森林**
  （`IsSpanningForestOn G l`）。

诚实边界：这是「对边表生成」，不是「对 `G` 全部边生成」（`IsSpanningForest G F` 要求连起
`E` 的所有非自环边，需把边表取成 `Finset.univ`；且 `IsMSFOf` 的权重最小性属于交换论证，
第 176 批与本批都未覆盖）。义务 4 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- 折叠只增不减。 -/
theorem kfold_subset (G : WGraph V E) :
    ∀ (l : List E) (p : V → V) (F : Finset E), F ⊆ (kfold G l p F).2 := by
  intro l
  induction l with
  | nil => intro p F; exact Finset.Subset.refl F
  | cons a as ih =>
    intro p F
    by_cases hs : findOf p (G.src a) = findOf p (G.dst a)
    · rw [kfold, ite_eq_left hs]
      exact ih p F
    · rw [kfold, ite_eq_right hs]
      exact (Finset.subset_insert a F).trans (ih _ (insert a F))

/-- **生成性**：边表里每条非自环边，终集都连通其两端。 -/
theorem kfold_spanning (G : WGraph V E) :
    ∀ (l : List E) (p : V → V) (F : Finset E), OrbitAcyclic p →
      (∀ u v, Conn G F u v ↔ findOf p u = findOf p v) →
      ∀ e ∈ l, G.src e ≠ G.dst e → Conn G (kfold G l p F).2 (G.src e) (G.dst e) := by
  intro l
  induction l with
  | nil =>
    intro p F _ _ e he
    simp at he
  | cons a as ih =>
    intro p F hp hinv e he hloop
    by_cases hs : findOf p (G.src a) = findOf p (G.dst a)
    · rw [kfold, ite_eq_left hs]
      rcases List.mem_cons.mp he with rfl | he'
      · exact Conn.mono (kfold_subset G as p F) ((hinv _ _).mpr hs)
      · exact ih p F hp hinv e he' hloop
    · rw [kfold, ite_eq_right hs]
      obtain ⟨hac', hnew⟩ := kfold_step_inv G hp hinv hs
      rcases List.mem_cons.mp he with hae | he'
      · rw [hae] at *
        exact Conn.mono (kfold_subset G as _ (insert a F))
          (Conn.step a (Finset.mem_insert_self a F))
      · exact ih _ _ hac' hnew e he' hloop

/-- 从 `id, ∅` 出发的生成性。 -/
theorem kruskal_spanning (G : WGraph V E) (l : List E) (e : E) (he : e ∈ l)
    (hloop : G.src e ≠ G.dst e) :
    Conn G (kruskal G l).2 (G.src e) (G.dst e) := by
  refine kfold_spanning G l id ∅ orbitAcyclic_id ?_ e he hloop
  intro x y
  constructor
  · intro h; rw [conn_empty_eq h, findOf_id]
  · intro h
    rw [findOf_id, findOf_id] at h
    rw [h]
    exact Conn.refl y

/-- 边表 `l` 上的生成森林。 -/
def IsSpanningForestOn (G : WGraph V E) (l : List E) (F : Finset E) : Prop :=
  IsForest G F ∧ ∀ e ∈ l, G.src e ≠ G.dst e → Conn G F (G.src e) (G.dst e)

/-- **`kruskal G l` 是边表 `l` 的生成森林**。 -/
theorem kruskal_spanning_forest (G : WGraph V E) (l : List E) :
    IsSpanningForestOn G l (kruskal G l).2 :=
  ⟨kruskal_forest G l, fun e he hloop => kruskal_spanning G l e he hloop⟩

/-! ## 见证：两点平行边 -/

theorem kruskal_Gp2_card : (kruskal Gp2 [0, 1]).2.card = 1 := by decide

/-- 第二条平行边也被连起（尽管它被丢弃）。 -/
theorem kruskal_Gp2_span1 : Conn Gp2 (kruskal Gp2 [0, 1]).2 (Gp2.src 1) (Gp2.dst 1) :=
  kruskal_spanning Gp2 [0, 1] 1 (List.mem_cons_of_mem _ List.mem_cons_self) (by decide)

end DLMST