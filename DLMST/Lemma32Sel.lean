/-
# 第一百六十七批：Lemma 3.2 在真实选择 `selAt` 上（Lemma32Sel）

第 164 批的 `exists_spoke_dichotomy` 与 `lemma_3_2_counts` 仍把 `BatchSpec` 当输入（`sel` 的规格）。
`BatchSel.batchSpec_selAt` 已证明具体选择 `selAt` **无条件**满足 `BatchSpec`；本批把 Lemma 3.2 整条
落到它上面，于是只剩算法自己的数据（批次 `B`、允许谓词 `adm`、MSF `F₁`）与论文的数值关系 `k = r²`：

* `lemma_3_2_counts_selAt` — `SpokeSpec`、`|D| ≤ kn`、`r·|P| ≤ 2n` 三者同时成立，**无 `sel` 规格前提**；
* `exists_spoke_dichotomy_selAt` — 逐边二择一（被支持，或两端有辐条且 `p(e) ≤ w(e)`），门户集由
  覆盖构造，前提只剩 `hw`（第 166 批已证可满足）、`hDec`、`hT₁`、`e ∈ B`、`adm e` 与 `k = r²`；
* `lemma_3_2_selAt` — 上一条把 `D := F ∪ Dcl sel` 吸收进 `hT₁` 的形式（不再需要 `hDec`）；
* `demo_G4_lemma32` — 在运行例 `G4` 上实例化：`B = univ`、`adm = True`、`k = r = 1`、`F = ∅`、
  `D = univ`、`F₁ = {0,1,2}`（`MinDepthDemo.G4_display_phase1_msf`），前提全部由已有机检事实提供。

诚实口径：`hw` 仍是语句前提（第 166 批给出可满足性与构造，未删除）；`SpokeSpec` 的 `σ` 仍取「本层
候选」这一最弱更新（第 164 批口径）；B1/B2 与一般 Lemma 3.7 不变。
-/
import DLMST.WeightOrder
import DLMST.MinDepth

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  [Nonempty E] {G : WGraph V E}

/-- **Lemma 3.2 的两条计数在真实选择上**：`sel := selAt` 时 `SpokeSpec`、`|D| ≤ kn`、`r·|P| ≤ 2n`
同时成立，无需 `BatchSpec` 前提。 -/
theorem lemma_3_2_counts_selAt (B : Finset E) (adm : E → Prop) (k r : ℕ)
    (hr : 0 < r) (hrk : r * r ≤ k) :
    ∃ (P : Finset V) (cnd σ : V → E),
      SpokeSpec G (selAt G B adm k) k P cnd σ ∧
        (Dcl (selAt G B adm k)).card ≤ k * Fintype.card V ∧
          r * P.card ≤ 2 * Fintype.card V :=
  lemma_3_2_counts (batchSpec_selAt G B adm k) hr hrk

/-- **逐边二择一（真实选择版）**：门户集与辐条由覆盖构造；前提只剩 `hw`、`hDec`、`hT₁`、
`e ∈ B`、`adm e` 与 `k = r²`。 -/
theorem exists_spoke_dichotomy_selAt (hw : OrderedByWeight G) (B : Finset E) (adm : E → Prop)
    (k r : ℕ) (hr : 0 < r) (hrk : r * r ≤ k)
    {F F₁ D : Finset E} (hDec : Dcl (selAt G B adm k) ⊆ D)
    (hT₁ : IsMSFOf G (F ∪ D) F₁) (e : E) (heB : e ∈ B) (hadm : adm e) :
    ∃ (P : Finset V) (σ : V → E),
      r * P.card ≤ 2 * Fintype.card V ∧
        (supported G F₁ e ∨
          (incident G (G.src e) (σ (G.src e)) ∧ incident G (G.dst e) (σ (G.dst e)) ∧
            pmax G σ (G.src e) (G.dst e) ≤ G.weight e)) :=
  exists_spoke_dichotomy hw (batchSpec_selAt G B adm k) hr hrk hDec hT₁ e heB hadm

/-- **Lemma 3.2（真实选择、`hDec` 吸收进 `hT₁`）**：每个允许的批次边要么被 `F₁ : MSF(G[F ∪ Dcl])`
支持，要么两端有真正辐条且投影有效。 -/
theorem lemma_3_2_selAt (hw : OrderedByWeight G) (B : Finset E) (adm : E → Prop)
    (k r : ℕ) (hr : 0 < r) (hrk : r * r ≤ k)
    {F F₁ : Finset E} (hT₁ : IsMSFOf G (F ∪ Dcl (selAt G B adm k)) F₁)
    (e : E) (heB : e ∈ B) (hadm : adm e) :
    ∃ (P : Finset V) (σ : V → E),
      r * P.card ≤ 2 * Fintype.card V ∧
        (supported G F₁ e ∨
          (incident G (G.src e) (σ (G.src e)) ∧ incident G (G.dst e) (σ (G.dst e)) ∧
            pmax G σ (G.src e) (G.dst e) ≤ G.weight e)) :=
  exists_spoke_dichotomy_selAt (hw := hw) (B := B) (adm := adm) (k := k) (r := r) hr hrk
    (F := F) (D := Dcl (selAt G B adm k)) (F₁ := F₁)
    (Finset.Subset.refl _) hT₁ e heB hadm

/-- **运行例 `G4` 上的 Lemma 3.2**：`B = univ`、`adm = True`、`k = r = 1`、`F = ∅`、`D = univ`、
`F₁ = {0,1,2}`，前提（`hw`、`hT₁`）都由已有机检事实提供，结论非空真。 -/
theorem demo_G4_lemma32 :
    ∃ (P : Finset (Fin 4)) (σ : Fin 4 → Fin 3),
      1 * P.card ≤ 2 * Fintype.card (Fin 4) ∧
        (supported G4 ({0, 1, 2} : Finset (Fin 3)) (0 : Fin 3) ∨
          (incident G4 (G4.src 0) (σ (G4.src 0)) ∧ incident G4 (G4.dst 0) (σ (G4.dst 0)) ∧
            pmax G4 σ (G4.src 0) (G4.dst 0) ≤ G4.weight 0)) :=
  exists_spoke_dichotomy_selAt (G := G4) (hw := G4_orderedByWeight)
    (B := (Finset.univ : Finset (Fin 3))) (adm := fun (_ : Fin 3) => True)
    (k := 1) (r := 1) (by norm_num) (by norm_num)
    (D := (Finset.univ : Finset (Fin 3))) (F := ∅) (F₁ := ({0, 1, 2} : Finset (Fin 3)))
    (Finset.subset_univ _)
    (by simpa only [Finset.empty_union] using MinDepthDemo.G4_display_phase1_msf)
    (0 : Fin 3) (Finset.mem_univ _) trivial

end DLMST