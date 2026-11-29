import DLMST.KruskalMSF
import DLMST.LightSpan

/-!
# 第三百三十批：子实例即子图——`MSF(G[S])` 由**同一可执行 Kruskal** 在 `G[S]` 上跑出

B1(i) 的剩余缺口是「子调用产出合同」。合同里最实质的一项 `hmsf : IsMSFOf G S F₁` 说的是
「`F₁` 是边诱导子图 `G[S]` 的最小生成森林」——本批把 `G[S]` 做成真正的图（边类型是
`SubE S := {e // e ∈ S}` 的子图 `subgraph G S`），并证明：

* `conn_subgraph` / `isForest_image` / `isForest_of_image` / `wsum_image`：连通、森林、权和在
  `G` 与子图之间沿 `Subtype.val` 与 `Finset.image` 精确对应；
* **`isSpanningForestOf_image_iff`** / **`isMSFOf_image_iff`**：
  `IsSpanningForest (subgraph G S) T ↔ IsSpanningForestOf G S (T.image val)`，
  `IsMSF (subgraph G S) T ↔ IsMSFOf G S (T.image val)`（最小性靠把任意 `T' ⊆ S` 提升成
  子图森林 `T'ᵗ`，见 `T'.attach`）；
* **`isMSFOf_kruskal_image`**：对子实例的完整有序边表跑第三百二十八批的 `kruskal`，其输出
  **就是** `G[S]` 的 MSF——与第 245 批用 `exists_isMSFOf` 非构造地取 MSF 不同，这里是
  **同一段算法代码**在子图上执行；
* **`exists_isMSFOf_exec`**：`IsMSFOf G S ·` 的存在性由运行算法重新证出（原先 `exists_msfof`
  是极大像论证），作为与旧证明的耦合检查；`Gp2` 上给出显式边表的运行例。

**诚实边界**：这补的是「子方的森林是它实例的 MSF」这一项由代码产出；子合同的其余三项
（`σS` 辐条落点、门户阈值连通 `conn`、逐 `S` 权界 `spokeW`）属于父方派发/几何事实与子方
递归过程，尚未由运行产出；`hproj` 仍是 B8 的算法义务。义务 4 按用户指示排除；B3 维持废除/驳斥。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- 子实例的边类型。 -/
abbrev SubE (S : Finset E) := {e : E // e ∈ S}

/-- **边诱导子图** `G[S]`：端点与权重沿 `Subtype.val` 继承。 -/
noncomputable def subgraph (G : WGraph V E) (S : Finset E) : WGraph V (SubE S) where
  endpoints e := (G.src e.1, G.dst e.1)
  weight e := G.weight e.1

theorem subgraph_src (S : Finset E) (e : SubE S) : (subgraph G S).src e = G.src e.1 := rfl
theorem subgraph_dst (S : Finset E) (e : SubE S) : (subgraph G S).dst e = G.dst e.1 := rfl
theorem subgraph_weight (S : Finset E) (e : SubE S) :
    (subgraph G S).weight e = G.weight e.1 := rfl

/-- **连通性沿子图对应**：子图里的连通 ⟺ 把边集映回 `G` 后的连通。 -/
theorem conn_subgraph (S : Finset E) (T : Finset (SubE S)) (u v : V) :
    Conn (subgraph G S) T u v ↔ Conn G (T.image Subtype.val) u v := by
  constructor
  · intro h
    induction h with
    | refl => exact Conn.refl _
    | step e he => exact Conn.step e.1 (Finset.mem_image_of_mem _ he)
    | symm _ ih => exact Conn.symm ih
    | trans _ _ ih1 ih2 => exact Conn.trans ih1 ih2
  · intro h
    induction h with
    | refl => exact Conn.refl _
    | step e he =>
        obtain ⟨e', he', hval⟩ := Finset.mem_image.mp he
        subst hval
        exact Conn.step e' he'
    | symm _ ih => exact Conn.symm ih
    | trans _ _ ih1 ih2 => exact Conn.trans ih1 ih2

/-- **森林性沿子图对应（正）**：子图森林的像在 `G` 中是森林。 -/
theorem isForest_image (S : Finset E) (T : Finset (SubE S)) :
    IsForest (subgraph G S) T → IsForest G (T.image Subtype.val) := by
  intro h
  induction h with
  | empty => simpa using (IsForest.empty : IsForest G (∅ : Finset E))
  | @add F e _ he hnot ih =>
      have himg : (insert e F).image Subtype.val = insert e.1 (F.image Subtype.val) :=
        Finset.image_insert ..
      rw [himg]
      refine IsForest.add (F := F.image Subtype.val) (e := e.1) ih he ?_
      intro hc
      exact hnot ((conn_subgraph S F (G.src e.1) (G.dst e.1)).mpr hc)

/-- **森林性沿子图对应（反）**：像在 `G` 中是森林 ⟹ 子图边集是森林。按最大元归纳，
最大边的像在像集里是桥（`IsForest.bridge`），故它不能闭合子图里的环路。 -/
theorem isForest_of_image (S : Finset E) :
    ∀ (T : Finset (SubE S)), IsForest G (T.image Subtype.val) → IsForest (subgraph G S) T := by
  intro T
  refine Finset.induction_on_max
    (motive := fun s => IsForest G (s.image Subtype.val) → IsForest (subgraph G S) s) T ?_ ?_
  · intro _; exact IsForest.empty
  · intro a s hlt ih hF
    have himg : (insert a s).image Subtype.val = insert a.1 (s.image Subtype.val) :=
      Finset.image_insert ..
    rw [himg] at hF
    have hsF : IsForest G (s.image Subtype.val) :=
      IsForest.hereditary hF _ (Finset.subset_insert _ _)
    have hna : a.1 ∉ s.image Subtype.val := by
      intro hmem
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hmem
      exact (ne_of_lt (hlt b hb)) (Subtype.ext hbe)
    refine IsForest.add (ih hsF) ?_ ?_
    · show G.src a.1 ≠ G.dst a.1
      exact IsForest.src_ne_dst hF a.1 (Finset.mem_insert_self a.1 (s.image Subtype.val))
    · intro hc
      have hcG : Conn G (s.image Subtype.val) (G.src a.1) (G.dst a.1) :=
        (conn_subgraph S s (G.src a.1) (G.dst a.1)).mp hc
      have hna' := IsForest.bridge hF (Finset.mem_insert_self a.1 (s.image Subtype.val))
      refine hna' (Conn.mono ?_ hcG)
      intro x hx
      rw [Finset.mem_erase]
      exact ⟨fun hxa => hna (hxa ▸ hx), Finset.mem_insert_of_mem hx⟩

/-- **权和在子图与像上一致**。 -/
theorem wsum_image (S : Finset E) (T : Finset (SubE S)) :
    wsum G (T.image Subtype.val) = wsum (subgraph G S) T := by
  unfold wsum
  rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
  rfl

/-- **生成森林沿子图对应**。 -/
theorem isSpanningForestOf_image_iff (S : Finset E) (T : Finset (SubE S)) :
    IsSpanningForest (subgraph G S) T ↔ IsSpanningForestOf G S (T.image Subtype.val) := by
  constructor
  · rintro ⟨hf, hspan⟩
    refine ⟨isForest_image S T hf, ?_, ?_⟩
    · intro f hf'
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hf'
      exact e.2
    · intro e he hne
      exact (conn_subgraph S T (G.src e) (G.dst e)).mp
        (hspan ⟨e, he⟩ (by show G.src e ≠ G.dst e; exact hne))
  · rintro ⟨hfor, hsub, hspan⟩
    refine ⟨isForest_of_image S T hfor, ?_⟩
    intro e hne
    refine (conn_subgraph S T _ _).mpr (hspan e.1 e.2 ?_)
    show G.src e.1 ≠ G.dst e.1
    exact hne

/-- **最小性沿子图对应**：任意 `T' ⊆ S` 的提升 `T'' := T'.attach` 是子图的生成森林，反之亦然。 -/
theorem isMSFOf_image_iff (S : Finset E) (T : Finset (SubE S)) :
    IsMSF (subgraph G S) T ↔ IsMSFOf G S (T.image Subtype.val) := by
  constructor
  · rintro ⟨hsp, hmin⟩
    refine ⟨(isSpanningForestOf_image_iff S T).mp hsp, fun T' hT' => ?_⟩
    let T'' : Finset (SubE S) :=
      T'.attach.image (fun x => (⟨x.1, hT'.2.1 x.2⟩ : SubE S))
    have himg : T''.image Subtype.val = T' := by
      unfold T''
      rw [Finset.image_image]
      show T'.attach.image (fun x : {x // x ∈ T'} => x.1) = T'
      exact Finset.attach_image_val
    have hsp'' : IsSpanningForest (subgraph G S) T'' := by
      rw [isSpanningForestOf_image_iff, himg]
      exact hT'
    rw [wsum_image S T]
    rw [← himg, wsum_image S T'']
    exact hmin T'' hsp''
  · rintro ⟨hsp, hmin⟩
    refine ⟨(isSpanningForestOf_image_iff S T).mpr hsp, fun T'' hT'' => ?_⟩
    have hIm : IsSpanningForestOf G S (T''.image Subtype.val) :=
      (isSpanningForestOf_image_iff S T'').mp hT''
    rw [← wsum_image S T, ← wsum_image S T'']
    exact hmin _ hIm

/-- **可执行产出**：对子实例 `S` 的完整有序边表运行第三百二十八批的 `kruskal`，输出即 `G[S]`
的 MSF。与 `exists_isMSFOf` 的非构造选取不同，这里跑的是同一段算法代码。 -/
theorem isMSFOf_kruskal_image (S : Finset E) (l : List (SubE S))
    (hsorted : Sorted (subgraph G S) l) (hfull : ∀ e, e ∈ l) :
    IsMSFOf G S ((kruskal (subgraph G S) l).2.image Subtype.val) :=
  (isMSFOf_image_iff S _).mp (kruskal_isMSF (subgraph G S) l hsorted hfull)

/-- **存在性由运行重新证出**：`IsMSFOf G S ·` 真的可达（与 `exists_msfof` 的极大像论证互为
耦合检查）。 -/
theorem exists_isMSFOf_exec (S : Finset E) : ∃ T, IsMSFOf G S T := by
  classical
  obtain ⟨l, hsorted, hmem⟩ := exists_listing (G := subgraph G S) Finset.univ
  exact ⟨_, isMSFOf_kruskal_image S l hsorted (fun e => (hmem e).mpr (Finset.mem_univ e))⟩

/-- **运行例 `Gp2`**：子实例取全部两条平行边，显式有序边表 `[⟨0,_⟩, ⟨1,_⟩]`（权 0），
可执行 Kruskal 的输出是 `Gp2` 全实例的 MSF。 -/
theorem kruskal_demo_Gp2 :
    IsMSFOf Gp2 (Finset.univ : Finset (Fin 2))
      ((kruskal (subgraph Gp2 (Finset.univ : Finset (Fin 2)))
        ([⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩] :
          List (SubE (Finset.univ : Finset (Fin 2))))).2.image Subtype.val) := by
  refine isMSFOf_kruskal_image _ _ ?_ ?_
  · intro as a bs _ b _
    show Gp2.weight a.1 ≤ Gp2.weight b.1
    exact le_refl 0
  · intro e
    rcases e with ⟨e, _⟩
    have h : e = 0 ∨ e = 1 := by revert e; decide
    rcases h with rfl | rfl <;> simp

end DLMST