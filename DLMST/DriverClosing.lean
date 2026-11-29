import DLMST.KidLifts
import DLMST.StepChild

/-!
# 第三百四十批：驱动级收口——从削减后的装配直到 `badFor`／`EvidenceOn`／§3.5 计数界

第 337／339 批的 `childCertsOfKruskalOfLifts` 已把 `ChildCerts` 的输入削到
`hBS`／`hlift`／`hspokeW`／`hproj`／`hBfroz`／`hret`／`hsub`；第 127／208 批的消费端
（`badFor_of_childCerts`、`evidenceOn_of_childCerts`、`card_U_le_number_bound_of_childCerts`）
只用 `ChildCerts`。本批把两端**机检复合**：

* `DriverCall.badFor_of_kruskalOfLifts`：七项输入 ⟹ 每条未被支持的实例边都是坏轮；
* `DriverCall.evidenceOn_of_kruskalOfLifts`：再加 `hB`／`hP0`／对数-丢边界，得到 `EvidenceOn`；
* `DriverCall.card_U_le_number_bound_of_kruskalOfLifts`：再加 `t ≥ 2`，得到 §3.5 的
  `10t²√(|E₀||P|) + 4|E₀|/t` 界。

于是 `B1(i)` 的「孩子证书 → 逐边判决 → 计数」链在驱动层是**一条复合定理**，剩余前提只有
几何（`hlift`／`hspokeW`）、返回未到（`hproj`）、冻结（`hBfroz`）、保持与包含
（`hret`／`hsub`）、批次含于实例（`hBS`），以及 §3.5 的对数-丢边界与 `hB`／`hP0`。

**边界（诚实）**：本批是复合，不新增几何内容；B6 一般调度、`spokeTable` 全可执行、排序
代价、均摊与义务 4（按指示不做）不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable [Nonempty E] {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverCall G P E₀ t)

/-- **七项输入 ⟹ 逐边坏轮**：第 337／339 批的装配直接喂第 127 批的消费端。 -/
theorem badFor_of_kruskalOfLifts
    (S : E → Finset E)
    (hBS : ∀ e, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (hlift : ∀ e, ∃ es : List E,
      LiftsLe G (R.history.spoke (R.sched e).1 (R.sched e).2) (S e) (G.weight e)
        (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e)) es
        (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hspokeW : ∀ e, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (hproj : ∀ e, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hBfroz : ∀ (b : Fin t) (i j : Fin t), R.B b i = R.B b j)
    (hret : ∀ e i, ((R.sched e).2.val + 1 : ℕ) ≤ i.val →
      kidForest G S e ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e, kidForest G S e ⊆ R.roundData.F) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.history.badFor e (R.sched e) :=
  badFor_of_childCerts R
    (childCertsOfKruskalOfLifts R S hBS hlift hspokeW hproj hBfroz hret hsub)

/-- **七项输入 ＋ §3.5 对数-丢边界 ⟹ `EvidenceOn`**。 -/
noncomputable def evidenceOn_of_kruskalOfLifts
    (S : E → Finset E)
    (hBS : ∀ e, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (hlift : ∀ e, ∃ es : List E,
      LiftsLe G (R.history.spoke (R.sched e).1 (R.sched e).2) (S e) (G.weight e)
        (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e)) es
        (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hspokeW : ∀ e, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (hproj : ∀ e, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hBfroz : ∀ (b : Fin t) (i j : Fin t), R.B b i = R.B b j)
    (hret : ∀ e i, ((R.sched e).2.val + 1 : ℕ) ≤ i.val →
      kidForest G S e ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e, kidForest G S e ⊆ R.roundData.F)
    (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card)
    (hgood : ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    EvidenceOn R :=
  evidenceOn_of_childCerts R
    (childCertsOfKruskalOfLifts R S hBS hlift hspokeW hproj hBfroz hret hsub)
    e₀ hB hP0 hgood

/-- **七项输入 ＋ `t ≥ 2` ＋ 对数-丢边界 ⟹ §3.5 的计数界**。 -/
theorem card_U_le_number_bound_of_kruskalOfLifts
    (S : E → Finset E)
    (hBS : ∀ e, R.B (R.sched e).1 (R.sched e).2 ⊆ S e)
    (hlift : ∀ e, ∃ es : List E,
      LiftsLe G (R.history.spoke (R.sched e).1 (R.sched e).2) (S e) (G.weight e)
        (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.src e)) es
        (portal G (R.history.spoke (R.sched e).1 (R.sched e).2) (G.dst e)))
    (hspokeW : ∀ e, ∀ f ∈ S e,
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.src f)) ≤ G.weight e ∧
      G.weight (R.history.spoke (R.sched e).1 (R.sched e).2 (G.dst f)) ≤ G.weight e)
    (hproj : ∀ e, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hBfroz : ∀ (b : Fin t) (i j : Fin t), R.B b i = R.B b j)
    (hret : ∀ e i, ((R.sched e).2.val + 1 : ℕ) ≤ i.val →
      kidForest G S e ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e, kidForest G S e ⊆ R.roundData.F)
    (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card) (ht : 2 ≤ t)
    (hgood : ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_childCerts R
    (childCertsOfKruskalOfLifts R S hBS hlift hspokeW hproj hBfroz hret hsub)
    e₀ hB hP0 ht hgood

end DriverCall

end DLMST