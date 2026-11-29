import DLMST.SubgraphMSF
import DLMST.KruskalMsfOf
import DLMST.ChildCallObj

/-!
# 第三百三十一批：子图 Kruskal 与 `K` 累加器对接，`KidAnswer` 的 `msf` 由代码产出

第三百三十批给出「子图上的可执行 Kruskal 输出是 `G[S]` 的 MSF」。本批把它与两条既有路线
逐项对账，并把 `KidAnswer` 的 `hmsf` 一项整体改成**可执行代码的产物**：

* **`image_K_subgraph`**：`(K (subgraph G S) l F).image val = K G (l.map val) (F.image val)`——
  子图上的 `K` 累加器与在 `G` 上按映射后列表的 `K` 累加器逐轮一致（每步的接受/拒绝由
  `conn_subgraph` 对齐）；
* **`kruskal_image_eq_K`**：`(kruskal (subgraph G S) l).2.image val = K G (l.map val) ∅`；
* **`isMSFOf_kruskal_image'`**：与第 177 批 `isMSFOf_K` 的**耦合检查**——若 `l` 覆盖 `S`
  （`(l.map val).toFinset = S`），则第三百三十批的 `isMSFOf_kruskal_image` 的输出也可由
  既有 `isMSFOf_K` 得到（两条独立证明得出同一结论）；
* **`KidAnswer.ofKruskal`**：子调用合同 `KidAnswer` 的 `msf` 字段取
  `isMSFOf_kruskal_image` 的产物（不再假设），`F₁ := kruskal` 的输出；其余三项
  （`σS`／`conn`／`spokeW`）仍是派发/几何事实数据。
* **`KidAnswer.ofKruskal_F₁`**：该合同的返回森林恰是 `K G (l.map val) ∅`——把第 124 批
  `StepData` 里那句「`F ← MSF(G[F ∪ D])`」的可执行值写成了等式。

**诚实边界**：`σS`／`conn`／`spokeW` 的产生（子方递归过程与父方派发几何）仍未形式化，
是 B1(i) 的剩余缺口；`hproj` 仍是 B8 的算法义务。义务 4 按用户指示排除；B3 维持废除/驳斥。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **子图 `K` 与 `G` 上 `K` 逐轮一致**：按 `Subtype.val` 映射后的列表与像集，接受/拒绝同步。 -/
theorem image_K_subgraph (S : Finset E) :
    ∀ (l : List (SubE S)) (F : Finset (SubE S)),
      (K (subgraph G S) l F).image Subtype.val =
        K G (l.map Subtype.val) (F.image Subtype.val) := by
  intro l
  induction l with
  | nil => intro F; rfl
  | cons e l ih =>
      intro F
      rw [K_cons, List.map_cons, K_cons]
      by_cases hc : Conn (subgraph G S) F ((subgraph G S).src e) ((subgraph G S).dst e)
      · rw [step_reject _ _ _ hc]
        have hcG : Conn G (F.image Subtype.val) (G.src e.1) (G.dst e.1) :=
          (conn_subgraph S F _ _).mp hc
        rw [step_reject _ _ _ hcG]
        exact ih F
      · rw [step_accept _ _ _ hc]
        have hcG : ¬ Conn G (F.image Subtype.val) (G.src e.1) (G.dst e.1) :=
          fun h => hc ((conn_subgraph S F _ _).mpr h)
        rw [step_accept _ _ _ hcG]
        rw [← Finset.image_insert]
        exact ih (insert e F)

/-- **可执行 Kruskal 的输出 = `K` 累加器**（子图经映射记法）。 -/
theorem kruskal_image_eq_K (S : Finset E) (l : List (SubE S)) :
    (kruskal (subgraph G S) l).2.image Subtype.val = K G (l.map Subtype.val) ∅ := by
  classical
  rw [kruskal_eq_K]
  exact image_K_subgraph S l ∅

/-- 排序性沿 `Subtype.val` 映射转移。 -/
theorem Sorted.map_image_val (S : Finset E) :
    ∀ (l : List (SubE S)), Sorted (subgraph G S) l → Sorted G (l.map Subtype.val) := by
  intro l
  induction l with
  | nil =>
      intro _ as a bs hsplit
      simp at hsplit
  | cons e l ih =>
      intro h
      have htail : Sorted (subgraph G S) l := by
        intro as a bs hsplit b hb
        exact h (e :: as) a bs (by rw [List.cons_append, hsplit]) b hb
      refine Sorted.cons e.1 (l.map Subtype.val) (ih htail) ?_
      intro b hb
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      exact h [] e l rfl b' hb'

/-- **与第 177 批 `isMSFOf_K` 的耦合检查**：子图 Kruskal 的输出是**所扫边集**
`(l.map val).toFinset` 的 MSF——由既有相对 Kruskal 定理独立得出同一结论。 -/
theorem isMSFOf_kruskal_image' (S : Finset E) (l : List (SubE S))
    (hsorted : Sorted (subgraph G S) l) :
    IsMSFOf G (l.map Subtype.val).toFinset
      ((kruskal (subgraph G S) l).2.image Subtype.val) := by
  rw [kruskal_image_eq_K]
  exact isMSFOf_K (l.map Subtype.val) (Sorted.map_image_val S l hsorted)

/-- 覆盖版：边表映射后恰为 `S` 时，输出是 `G[S]` 的 MSF（与第三百三十批独立同结论）。 -/
theorem isMSFOf_kruskal_cover {T : Finset E} (S : Finset E) (l : List (SubE T))
    (hsorted : Sorted (subgraph G T) l) (hcover : (l.map Subtype.val).toFinset = S) :
    IsMSFOf G S ((kruskal (subgraph G T) l).2.image Subtype.val) := by
  rw [← hcover]
  exact isMSFOf_kruskal_image' T l hsorted

namespace KidAnswer

variable {t : ℕ} {H : History V E t} {e : E} {b r : Fin t}

/-- **子合同由代码产出 `msf`**：`F₁` 是子实例有序边表上 `kruskal` 的输出，`msf` 是第三百三十批
的 `isMSFOf_kruskal_image`；其余三项是派发/几何事实。 -/
noncomputable def ofKruskal (S : Finset E) (l : List (SubE S))
    (hsorted : Sorted (subgraph G S) l) (hfull : ∀ x, x ∈ l)
    (σS : ∀ x, H.spoke b r x ∈ S)
    (conn : Conn (portalGraph G (H.spoke b r)) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e)))
    (spokeW : ∀ f ∈ S, G.weight (H.spoke b r (G.src f)) ≤ G.weight e ∧
      G.weight (H.spoke b r (G.dst f)) ≤ G.weight e) :
    KidAnswer G H e (b, r) where
  S := S
  F₁ := (kruskal (subgraph G S) l).2.image Subtype.val
  msf := isMSFOf_kruskal_image S l hsorted hfull
  σS := σS
  conn := conn
  spokeW := spokeW

/-- **子方返回森林即 `K` 的值**：`F₁ = K G (l.map val) ∅`。 -/
theorem ofKruskal_F₁ (S : Finset E) (l : List (SubE S))
    (hsorted : Sorted (subgraph G S) l) (hfull : ∀ x, x ∈ l)
    (σS : ∀ x, H.spoke b r x ∈ S)
    (conn : Conn (portalGraph G (H.spoke b r)) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e)))
    (spokeW : ∀ f ∈ S, G.weight (H.spoke b r (G.src f)) ≤ G.weight e ∧
      G.weight (H.spoke b r (G.dst f)) ≤ G.weight e) :
    (ofKruskal (G := G) (H := H) (e := e) (b := b) (r := r) S l hsorted hfull σS conn
      spokeW).F₁ = K G (l.map Subtype.val) ∅ :=
  kruskal_image_eq_K S l

end KidAnswer

end DLMST