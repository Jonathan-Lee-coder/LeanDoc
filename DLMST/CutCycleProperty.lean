/-
# 第二百四十一批：Fact 2.2／2.3 的逐字形式——割性质与环性质（CutCycleProperty）

`Exchange.lean` 里的 `msf_lightest_bridge`／`not_msf_of_lighter` 是**相对**版：先取定 `T` 的一条树边
`f`，再说「`T - f` 分不开的边不轻于 `f`」。论文 Fact 2.2／2.3 是**全局**版：跨割最轻的边在 MSF 里、
环上最重的边不在 MSF 里。本批把两者对到全局形式（权重互异即论文的「distinct weights」约定）：

* `mem_of_cut_least` — **Fact 2.2（严格版）**：`e` 两端被 `S` 分开、且 `e` 严格轻于每条跨割边，
  则 `e` 属于**每个** MSF。证明：任取 MSF `T`，若 `e ∉ T`，`T` 连 `e` 两端，路上必有跨割边 `g ∈ T`
  （`crossing`），删 `g` 换 `e` 仍是生成森林（`isSpanningForest_exchange`）且总重严格变小
  （`wsum_exchange`），与最小性矛盾；
* `exists_msf_mem_of_cut_least` — **Fact 2.2（带并列版）**：只假设「不严格重于任何跨割边」时，
  结论退为「**某个** MSF 含 `e`」——权重并列下唯一性本身不成立，这是论文并列约定的机器可见边界；
* `not_mem_of_cycle_heaviest` — **Fact 2.3（严格版）**：若 `e` 的两端被一条**不含 `e`** 且每条边都
  严格轻于 `e` 的路径相连（即 `e` 是其所在环的最重边），则 `e` 不属于任何 MSF。证明：若 `e ∈ T`，
  `T - e` 分不开 `e` 两端（`IsForest.bridge`），轻路径必跨过这个割，取跨边 `f`（`f` 在路径上、严格
  更轻），删 `e` 换 `f` 仍是生成森林且更轻，与最小性矛盾。

诚实口径：仍以「路径/割证书」代替 `IsCycle` 谓词（仓库没有环的归纳定义），Fact 2.4（收缩性质）
涉及收缩图上的 MSF 理论，仍未写。判决仍是「可信，未确认」。
-/
import DLMST.Exchange
import DLMST.Path
import DLMST.Tree

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Fact 2.2（严格版）**：若 `e` 跨割 `(S, V∖S)` 且严格轻于每条其它跨割边，则 `e` 属于每个 MSF。 -/
theorem mem_of_cut_least {G : WGraph V E} {S : Set V} {T : Finset E} {e : E}
    (hT : IsMSF G T) (hs : G.src e ∈ S) (hd : G.dst e ∉ S)
    (hmin : ∀ f : E, f ≠ e →
      ((G.src f ∈ S ∧ G.dst f ∉ S) ∨ (G.src f ∉ S ∧ G.dst f ∈ S)) →
      G.weight e < G.weight f) :
    e ∈ T := by
  classical
  by_contra hnot
  obtain ⟨⟨hTf, hTsp⟩, hTmin⟩ := hT
  have hne : G.src e ≠ G.dst e := fun h => hd (h ▸ hs)
  obtain ⟨es0, p0, hmem0⟩ := path_of_conn (hTsp e hne)
  obtain ⟨es, p, hmem, hf⟩ := hTf.exists_consecFree_trail es0 p0 hmem0
  obtain ⟨g, hg, hcr⟩ := crossing p S hs hd
  have hgT : g ∈ T := hmem g hg
  have hge : g ≠ e := fun h => hnot (h ▸ hgT)
  have hlt : G.weight e < G.weight g := hmin g hge hcr
  have hsep : ¬ Conn G (T.erase g) (G.src e) (G.dst e) := hTf.sep_of_mem_trail p hmem hf hg
  have hspan : IsSpanningForest G (insert e (T.erase g)) :=
    isSpanningForest_exchange ⟨hTf, hTsp⟩ hgT hsep
  have hle := hTmin _ hspan
  rw [wsum_exchange hgT (not_mem_of_not_conn hsep)] at hle
  linarith

/-- **Fact 2.2（带并列版）**：只假设 `e` 不严格重于任何其它跨割边，则**某个** MSF 含 `e`。
（权重并列时「属于每个 MSF」不成立，这是论文并列约定的机器可见边界。） -/
theorem exists_msf_mem_of_cut_least {G : WGraph V E} {S : Set V} {T : Finset E} {e : E}
    (hT : IsMSF G T) (hs : G.src e ∈ S) (hd : G.dst e ∉ S)
    (hmin : ∀ f : E, f ≠ e →
      ((G.src f ∈ S ∧ G.dst f ∉ S) ∨ (G.src f ∉ S ∧ G.dst f ∈ S)) →
      G.weight e ≤ G.weight f) :
    ∃ T', IsMSF G T' ∧ e ∈ T' := by
  classical
  by_cases heT : e ∈ T
  · exact ⟨T, hT, heT⟩
  · obtain ⟨⟨hTf, hTsp⟩, hTmin⟩ := hT
    have hne : G.src e ≠ G.dst e := fun h => hd (h ▸ hs)
    obtain ⟨es0, p0, hmem0⟩ := path_of_conn (hTsp e hne)
    obtain ⟨es, p, hmem, hf⟩ := hTf.exists_consecFree_trail es0 p0 hmem0
    obtain ⟨g, hg, hcr⟩ := crossing p S hs hd
    have hgT : g ∈ T := hmem g hg
    have hge : g ≠ e := fun h => heT (h ▸ hgT)
    have hle : G.weight e ≤ G.weight g := hmin g hge hcr
    have hsep : ¬ Conn G (T.erase g) (G.src e) (G.dst e) := hTf.sep_of_mem_trail p hmem hf hg
    exact ⟨insert e (T.erase g), isMSF_exchange ⟨⟨hTf, hTsp⟩, hTmin⟩ hgT hsep hle,
      Finset.mem_insert_self e _⟩

/-- **Fact 2.3（严格版）**：若 `e` 的两端被一条不含 `e`、每条边都严格轻于 `e` 的路径相连，
则 `e` 不属于任何 MSF（`e` 是所在环的最重边）。 -/
theorem not_mem_of_cycle_heaviest {G : WGraph V E} {T : Finset E} {e : E} {es : List E}
    (hT : IsMSF G T) (hne : G.src e ≠ G.dst e)
    (p : Path G (G.src e) es (G.dst e)) (he : e ∉ es)
    (hlt : ∀ f ∈ es, G.weight f < G.weight e) :
    e ∉ T := by
  classical
  intro heT
  obtain ⟨⟨hTf, hTsp⟩, hTmin⟩ := hT
  have hsep : ¬ Conn G (T.erase e) (G.src e) (G.dst e) := hTf.bridge heT
  obtain ⟨f, hfes, hcr⟩ :=
    crossing p {x : V | Conn G (T.erase e) (G.src e) x} (Conn.refl _) hsep
  have hsep' : ¬ Conn G (T.erase e) (G.src f) (G.dst f) := by
    intro hc
    rcases hcr with ⟨hsin, hdout⟩ | ⟨hsin, hdout⟩
    · exact hdout (hsin.trans hc)
    · exact hsin (hdout.trans hc.symm)
  have hspan : IsSpanningForest G (insert f (T.erase e)) :=
    isSpanningForest_exchange ⟨hTf, hTsp⟩ heT hsep'
  have hle := hTmin _ hspan
  rw [wsum_exchange heT (not_mem_of_not_conn hsep')] at hle
  have hw := hlt f hfes
  linarith

end

end DLMST