/-
# 第四百六十六批：§3.2 辐条更新动态的块累积模型（HistoryCum）

论文 §3.2 末段规定辐条的更新是「取候选与当前辐条中较轻者」（`σ ← min(σ, candidate)`），
因此块 `b` 各轮所见辐条 = 至多 `b` 各块批次候选的累积最小值：辐条**只换更轻的**
（跨块权重不增）、**有则恒有**（存在性单调）。四百六十三至四百六十五批的 find 支表面上，
`hsome` 与 `hspokeW` 一直是已命名输入，正是缺这一动力学。

第四百六十七批把该动力学的**定义与基本性质**放进了 `OptCount`（§3b：`cumSet`／`cumSpoke`／
`mem_cumSet`／`cumSet_mono`／`cumSpoke_mem`／`cumSpoke_none_iff`／`cumSpoke_some_of_nonempty`／
`cumSpoke_exists_of_le`（`hsome` 的机制）／`cumSpoke_weight_le`（`hspokeW` 的机制）／
`cumSpoke_incident`／`cumSpoke_notMem`），并把驱动史 `DriverLite.historyOpt` 的辐条换成
`cumSpoke`（块的函数，块内自然冻结）。本文件保留需要批次事实的两条**权重界**：

* `cumSpoke_weight_le_of_selAt` —— 累积辐条不重于本块选择集里的边（`selAt` 成员）；
* `cumSpoke_weight_le_of_batch` —— 累积辐条不重于本块批次里的可采纳入射边
  （`f ∈ B b i`、入射、`adm f`）——`hWle` 在累积模型下的机制。

**边界（诚实）**：累积模型的候选取每轮的 `spokeOfOpt`（该轮批次的最小代表），
故累积最小值 = 「所见的最轻候选」，与论文的「只换更轻的」一致到可观察层面
（配额截断不影响最小值，见第 453 批 `spokeOfOpt_eq_min'`）。义务 4 不变。
-/
import DLMST.FindConn

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **累积辐条不重于本块选择集里的边**：`selAt` 成员之上有其代表（即 `spokeOfOpt` 的
取值），累积最小值又取其轻。 -/
theorem cumSpoke_weight_le_of_selAt {B : Fin t → Fin t → Finset E} {adm : E → Prop} {k : ℕ}
    (hw : OrderedByWeight G) {b i : Fin t} {v : V} {e g : E}
    (he : e ∈ selAt G (B b i) adm k v)
    (hg : cumSpoke (G := G) B adm k b v = some g) : G.weight g ≤ G.weight e := by
  have hne : (selAt G (B b i) adm k v).Nonempty := ⟨e, he⟩
  obtain ⟨a, ha⟩ : ∃ a, spokeOfOpt (G := G) (B b i) adm k v = some a := by
    unfold spokeOfOpt
    rw [dif_pos hne]
    exact ⟨_, rfl⟩
  have hamem : a ∈ cumSet (G := G) B adm k b v :=
    mem_cumSet.mpr ⟨(b, i), le_rfl, ha⟩
  have hga : g ≤ a := by
    unfold cumSpoke at hg
    by_cases hcn : (cumSet (G := G) B adm k b v).Nonempty
    · rw [dif_pos hcn] at hg
      have hgg : g = (cumSet (G := G) B adm k b v).min' hcn := (Option.some.inj hg).symm
      rw [hgg]
      exact Finset.min'_le _ _ hamem
    · rw [dif_neg hcn] at hg
      exact absurd hg (by simp)
  exact le_trans (hw _ _ hga) (spokeOfOpt_weight_le_of_mem (G := G) hw ha he)

/-- **累积辐条不重于本块批次里的可采纳入射边**（`hWle` 的累积模型机制）：
可采纳边之上有其代表，代表之上有本块辐条，累积最小值又取其上。 -/
theorem cumSpoke_weight_le_of_batch {B : Fin t → Fin t → Finset E} {adm : E → Prop} {k : ℕ}
    (hw : OrderedByWeight G) (hk : 1 ≤ k)
    {b i : Fin t} {v : V} {f : E} (hfB : f ∈ B b i) (hfi : incident G v f) (hfa : adm f)
    {g : E} (hg : cumSpoke (G := G) B adm k b v = some g) :
    G.weight g ≤ G.weight f := by
  have hbv : f ∈ Bv G v (B b i) := mem_Bv.mpr ⟨hfB, hfi⟩
  obtain ⟨r, hrep, -⟩ := exists_rep (grp := other G v) hbv hfa
  have hne : (repsAt G (B b i) adm v).Nonempty := ⟨r, mem_repsAt.mpr ⟨hrep.1, hrep⟩⟩
  have hselne : (selAt G (B b i) adm k v).Nonempty := selAt_nonempty hk hne
  obtain ⟨a, ha⟩ : ∃ a, spokeOfOpt (G := G) (B b i) adm k v = some a := by
    unfold spokeOfOpt
    rw [dif_pos hselne]
    exact ⟨_, rfl⟩
  have hamem : a ∈ cumSet (G := G) B adm k b v :=
    mem_cumSet.mpr ⟨(b, i), le_rfl, ha⟩
  have haf : a ≤ f := spokeOfOpt_le_of_adm_edge (G := G) hk hne hbv hfa ha
  have hga : g ≤ a := by
    unfold cumSpoke at hg
    by_cases hcn : (cumSet (G := G) B adm k b v).Nonempty
    · rw [dif_pos hcn] at hg
      have hgg : g = (cumSet (G := G) B adm k b v).min' hcn := (Option.some.inj hg).symm
      rw [hgg]
      exact Finset.min'_le _ _ hamem
    · rw [dif_neg hcn] at hg
      exact absurd hg (by simp)
  exact le_trans (hw _ _ hga) (hw _ _ haf)

end DLMST
