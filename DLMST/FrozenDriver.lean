import DLMST.BatchData

/-!
# 第四百五十四批：块内冻结驱动——`hfroz` 从表面消去

第四百五十三批的批次数据表面还留着 `hfroz`（块内辐条冻结：`spoke b i = spoke b r`）。论文 §3.3
里辐条在一轮内是**算一次、整块复用**的，所以正确的做法是把「冻结」写进驱动构造而不是当成假设：

* `DriverLite.frozen` —— 把第 `b` 轮每个槽位的批次都换成 `B b 0`（`0 < t`）；槽位映射、门户集、
  边集与配额照抄，故 `sc`／`roundData`／`schedOpt`（从而策略树与 `treeCost` 的计数）**定义相等**；
* `frozen_spoke_eq` —— 冻结驱动的辐条对第二下标**定义相等**（`rfl`）：`hfroz` 不再是假设；
* `DriverLite.frozen_badFor_of_batchData` —— 批次数据表面（去掉 `hfroz`）在冻结驱动上给出 `hbad`；
* `treeCost_driverLeaf_frozen` —— `treeCost (driverLeaf (frozen DL)) = treeCost (driverLeaf DL)`
  （`rfl`）：冻结不改变被计数的策略树；
* `LeafDriver.theorem_4_1_driver_ownP_batchFrozen` —— Theorem 4.1 的冻结表面：唯一的变化是
  辐条从第 0 槽读出（这正是 §3.3 的语义），其余表面与第四百五十三批相同。

**边界（诚实）**：冻结是构造（不是论文内容的替代）：它把「本轮辐条 = 轮首辐条」变成定义。
`hlost` 等辐条相关的几何前提现在陈述在冻结驱动上（即论文的轮首辐条向量上），这与 §3.3 的语义
一致；`spk`、`hbB`、子递归数据、`htOf`／`KB`／`hnP`／`htd` 与义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **块内冻结驱动**：第 `b` 轮的每个槽位都用批次 `B b 0`（`0 < t`）。 -/
noncomputable def frozen (R : DriverLite G P E₀ t) (h0 : 0 < t) : DriverLite G P E₀ t where
  slot := R.slot
  Pp := R.Pp
  hP' := R.hP'
  hbudget := R.hbudget
  hends := R.hends
  B := fun b _ => R.B b ⟨0, h0⟩
  quota := R.quota
  hquota := R.hquota

/-- 冻结不改变逐轮数据（槽位映射照抄）。 -/
theorem frozen_roundData (R : DriverLite G P E₀ t) (h0 : 0 < t) :
    (frozen R h0).roundData = R.roundData := rfl

/-- 冻结不改变调度。 -/
theorem frozen_schedOpt (R : DriverLite G P E₀ t) (h0 : 0 < t) :
    (frozen R h0).schedOpt = R.schedOpt := rfl

/-- **`hfroz` 在冻结驱动上是定理**：辐条对块内槽位下标定义相等。 -/
theorem frozen_spoke_eq (R : DriverLite G P E₀ t) (h0 : 0 < t) (b i j : Fin t) (v : V) :
    (frozen R h0).historyOpt.spoke b i v = (frozen R h0).historyOpt.spoke b j v := rfl

/-- **`hbad`（冻结版批次数据表面）**：第四百五十三批的表面去掉 `hfroz`。 -/
theorem frozen_badFor_of_batchData (R : DriverLite G P E₀ t) (h0 : 0 < t)
    (hw : OrderedByWeight G)
    (spk : ∀ e ∈ E₀, ∃ a c : E,
      (frozen R h0).historyOpt.spoke ((frozen R h0).schedOpt e).1
        ((frozen R h0).schedOpt e).2 (G.src e) = some a ∧
      (frozen R h0).historyOpt.spoke ((frozen R h0).schedOpt e).1
        ((frozen R h0).schedOpt e).2 (G.dst e) = some c ∧
      other G (G.src e) a ≠ other G (G.dst e) c)
    (hbB : ∀ e ∈ E₀, e ∈ (frozen R h0).B ((frozen R h0).schedOpt e).1
      ((frozen R h0).schedOpt e).2)
    (F₁ : E → Finset E)
    (hret : ∀ e ∈ E₀, ∀ i, ((((frozen R h0).schedOpt e).2).val + 1 : ℕ) ≤ i.val →
      F₁ e ⊆ (frozen R h0).historyOpt.forest ((frozen R h0).schedOpt e).1 i)
    (hsub : ∀ e ∈ E₀, F₁ e ⊆ (frozen R h0).roundData.F)
    (S : E → Finset E) (es : E → List E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hσS : ∀ e ∈ E₀, ∀ x g,
      (frozen R h0).historyOpt.spoke ((frozen R h0).schedOpt e).1
        ((frozen R h0).schedOpt e).2 x = some g → g ∈ S e)
    (hlift : ∀ e ∈ E₀, Path G (portalOpt G ((frozen R h0).historyOpt.spoke
      ((frozen R h0).schedOpt e).1 ((frozen R h0).schedOpt e).2) (G.src e)) (es e)
      (portalOpt G ((frozen R h0).historyOpt.spoke ((frozen R h0).schedOpt e).1
      ((frozen R h0).schedOpt e).2) (G.dst e)))
    (hliftmem : ∀ e ∈ E₀, ∀ g ∈ es e, g ∈ S e ∧ G.weight g ≤ G.weight e) :
    ∀ e ∈ E₀, ¬ supported G (frozen R h0).roundData.F e →
      (frozen R h0).historyOpt.badFor e ((frozen R h0).schedOpt e) :=
  badFor_of_batchData (frozen R h0) hw spk hbB F₁
    (fun e _ i => funext (fun v => frozen_spoke_eq R h0 ((frozen R h0).schedOpt e).1 i
      ((frozen R h0).schedOpt e).2 v)) hret hsub S es hmsf hσS hlift hliftmem

namespace LeafDriver

/-- **冻结不改变策略树**：`driverLeaf` 只读逐轮数据，故两个驱动的 `treeCost` 定义相等。 -/
theorem treeCost_driverLeaf_frozen {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) (h0 : ∀ P E₀, 0 < tOf P E₀)
    (kn : ℕ) (P : Finset V) (E₀ : Finset E) :
    treeCost (driverLeaf (fun P E₀ => frozen (DL P E₀) (h0 P E₀))) kn P E₀ =
      treeCost (driverLeaf DL) kn P E₀ := rfl

end LeafDriver

/-- 驱动的冻结版本（由 `2 ≤ t` 给出 `0 < t`）。 -/
noncomputable def frozenOf {tOf : Finset V → Finset E → ℕ}
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀) :
    ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀) :=
  fun P E₀ => frozen (DL P E₀) (lt_of_lt_of_le (by norm_num) (htOf P E₀))

end DriverLite
namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（冻结表面）**：辐条按 §3.3 从轮首槽位读出（`frozenOf`），`hfroz` 已作为定理；
其余表面同第四百五十三批（`hbB` 里的批次即冻结批次 `B b 0`）。 -/
theorem theorem_4_1_driver_ownP_batchFrozen
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((frozenOf (tOf := tOf) DL htOf P E₀).historyOpt.lostOn E₀
        (frozenOf (tOf := tOf) DL htOf P E₀).schedOpt : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (hw : ∀ (P : Finset V) (E₀ : Finset E), OrderedByWeight G)
    (spk : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∃ a c : E,
      (frozenOf (tOf := tOf) DL htOf P E₀).historyOpt.spoke
        ((frozenOf (tOf := tOf) DL htOf P E₀).schedOpt e).1
        ((frozenOf (tOf := tOf) DL htOf P E₀).schedOpt e).2 (G.src e) = some a ∧
      (frozenOf (tOf := tOf) DL htOf P E₀).historyOpt.spoke
        ((frozenOf (tOf := tOf) DL htOf P E₀).schedOpt e).1
        ((frozenOf (tOf := tOf) DL htOf P E₀).schedOpt e).2 (G.dst e) = some c ∧
      other G (G.src e) a ≠ other G (G.dst e) c)
    (hbB : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      e ∈ (frozenOf (tOf := tOf) DL htOf P E₀).B
        ((frozenOf (tOf := tOf) DL htOf P E₀).schedOpt e).1
        ((frozenOf (tOf := tOf) DL htOf P E₀).schedOpt e).2)
    (F₁ : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (hret : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ i,
      (((frozenOf (tOf := tOf) DL htOf P E₀).schedOpt e).2).val + 1 ≤ i.val →
        F₁ P E₀ e ⊆ (frozenOf (tOf := tOf) DL htOf P E₀).historyOpt.forest
          ((frozenOf (tOf := tOf) DL htOf P E₀).schedOpt e).1 i)
    (hsub : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      F₁ P E₀ e ⊆ (frozenOf (tOf := tOf) DL htOf P E₀).roundData.F)
    (S : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (es : ∀ (P : Finset V) (E₀ : Finset E), E → List E)
    (hmsf : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      IsMSFOf G (S P E₀ e) (F₁ P E₀ e))
    (hσS : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ x g,
      (frozenOf (tOf := tOf) DL htOf P E₀).historyOpt.spoke
        ((frozenOf (tOf := tOf) DL htOf P E₀).schedOpt e).1
        ((frozenOf (tOf := tOf) DL htOf P E₀).schedOpt e).2 x = some g → g ∈ S P E₀ e)
    (hlift : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      Path G (portalOpt G ((frozenOf (tOf := tOf) DL htOf P E₀).historyOpt.spoke
        ((frozenOf (tOf := tOf) DL htOf P E₀).schedOpt e).1
        ((frozenOf (tOf := tOf) DL htOf P E₀).schedOpt e).2) (G.src e)) (es P E₀ e)
        (portalOpt G ((frozenOf (tOf := tOf) DL htOf P E₀).historyOpt.spoke
        ((frozenOf (tOf := tOf) DL htOf P E₀).schedOpt e).1
        ((frozenOf (tOf := tOf) DL htOf P E₀).schedOpt e).2) (G.dst e)))
    (hliftmem : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ g ∈ es P E₀ e,
      g ∈ S P E₀ e ∧ G.weight g ≤ G.weight e)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (frozenOf (tOf := tOf) DL htOf P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ) {j : ℕ}
    (hj : displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8)
    (hnP : ∀ (P : Finset V) (E₀ : Finset E),
      (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL (frozenOf (tOf := tOf) DL htOf))
      (driverStrategyL_wf_opt (frozenOf (tOf := tOf) DL htOf)) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost (driverLeaf (frozenOf (tOf := tOf) DL htOf)) kn P E₀ : ℕ) : ℝ) ≤
        c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_badFor (frozenOf (tOf := tOf) DL htOf) hlost
    (fun P E₀ =>
      frozen_badFor_of_batchData (DL P E₀)
        (lt_of_lt_of_le (by norm_num) (htOf P E₀)) (hw P E₀) (spk P E₀) (hbB P E₀)
        (F₁ P E₀) (hret P E₀) (hsub P E₀) (S P E₀) (es P E₀) (hmsf P E₀) (hσS P E₀)
        (hlift P E₀) (hliftmem P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
