import DLMST.Greedy
import DLMST.KruskalSpanExec

/-!
# 第三百二十八批：可执行 Kruskal 折叠的输出**就是** `K` 累加器（故在有序全表上是 MSF）

第 325–327 批把第 124 批的 `StepData.hmsf` 里那句「`F ← MSF(G[F ∪ D])`」在**可执行表示**里拆成了
森林 + 连通接口 + 跨越性；但权重最小性仍只在第 176 批的 `preF`／`Greedy` 的 `K` 累加器上，
与可执行的 `kfold`／`kruskal`（父函数 + 接受边集）还没有对过账。本批把两者**逐轮相等**地接上：

* `kfold_eq_K`：在任意不变式状态（父函数 `p` 与边集 `F` 的根同 ⟺ 连通）上，`kfold` 的接受边集
  等于 `K` 累加器：拒绝分支用 `step_reject`，接受分支用 `step_accept` + `kfold_step_inv`；
* `kruskal_eq_K`：`(kruskal G l).2 = K G l ∅`（`id`／空集的特例）；
* **`kruskal_isMSF`**：`l` 为 `G` 的全部边的有序表 ⟹ `IsMSF G (kruskal G l).2`。
  交换论证不需要重写——它由 `Greedy.kruskal_correct` 承担，本批只证明可执行折叠与 `K` 同一。

**诚实边界**：这只覆盖「单次静态排序扫描」这一句（论文每轮的 `MSF(G[F ∪ D])` 是一次
exact MSF 子调用，本层用贪心扫描兑现它；`Sorted` 对并列权重不作要求）。驱动循环（轮／批／
门户接线，B1/B6/B8）、路径压缩的均摊计数（自建层）、`selAt` 的可执行化（权重是 `ℝ`，判定性
另需参数）仍不在本批；单位代价 RAM 模型未写。B3 维持废除/驳斥，义务 4 按用户指示排除。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **可执行折叠 = `K` 累加器**：在不含父函数的不变式上，`kfold` 接受的边集恰是 `K` 的扫描结果。 -/
theorem kfold_eq_K (G : WGraph V E) :
    ∀ (l : List E) (p : V → V) (F : Finset E), OrbitAcyclic p →
      (∀ u v, Conn G F u v ↔ findOf p u = findOf p v) →
      (kfold G l p F).2 = K G l F := by
  intro l
  induction l with
  | nil => intro p F _ _; rfl
  | cons e es ih =>
      intro p F hp hinv
      by_cases hs : findOf p (G.src e) = findOf p (G.dst e)
      · have hcon : Conn G F (G.src e) (G.dst e) := (hinv _ _).mpr hs
        rw [kfold, ite_eq_left hs, K_cons, step_reject G F e hcon]
        exact ih p F hp hinv
      · have hcon : ¬ Conn G F (G.src e) (G.dst e) := fun h => hs ((hinv _ _).mp h)
        rw [kfold, ite_eq_right hs, K_cons, step_accept G F e hcon]
        obtain ⟨hac', hnew⟩ := kfold_step_inv G hp hinv hs
        exact ih _ _ hac' hnew

/-- **从 `id`／空集出发的可执行 Kruskal = `K`**。 -/
theorem kruskal_eq_K (G : WGraph V E) (l : List E) : (kruskal G l).2 = K G l ∅ := by
  refine kfold_eq_K G l id ∅ orbitAcyclic_id ?_
  intro u v
  constructor
  · intro h; rw [conn_empty_eq h, findOf_id]
  · intro h
    rw [findOf_id, findOf_id] at h
    exact h ▸ Conn.refl u

/-- **可执行 Kruskal 在有序全表上输出最小生成森林**：交换论证由 `Greedy.kruskal_correct` 承担，
本批只补「可执行折叠与 `K` 同一」这一步。 -/
theorem kruskal_isMSF (G : WGraph V E) (l : List E) (hsorted : Sorted G l)
    (hfull : ∀ e : E, e ∈ l) : IsMSF G (kruskal G l).2 := by
  rw [kruskal_eq_K]
  exact kruskal_correct l hsorted hfull

/-- **运行例 `Gp2`**：可执行折叠在两平行边上接受一条边（= `K` 的结果，也是 `MSF`）。 -/
theorem kruskal_Gp2_eq_K : (kruskal Gp2 [0, 1]).2 = K Gp2 [0, 1] ∅ :=
  kruskal_eq_K Gp2 [0, 1]

/-- **运行例 `Gp2`**：`kruskal` 在两条权 0 的平行边上直接产出 `MSF`（经 `K` 与交换论证）。 -/
theorem kruskal_Gp2_isMSF : IsMSF Gp2 (kruskal Gp2 [0, 1]).2 := by
  refine kruskal_isMSF Gp2 [0, 1] ?_ ?_
  · intro as a bs _ b _
    show Gp2.weight a ≤ Gp2.weight b
    exact le_refl 0
  · intro e
    have : e = 0 ∨ e = 1 := by revert e; decide
    rcases this with rfl | rfl <;> simp

end DLMST
