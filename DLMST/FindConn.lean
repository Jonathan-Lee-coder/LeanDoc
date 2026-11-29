/-
# 第四百六十五批：`hspokeConn` 由扫描支持导出（FindConn）

第四百六十四批的 find 支表面上还剩 `hspokeConn`（后一个 `find` 轮的辐条门户在 `F≤p` 中连通）。
本批把它消去：辐条取自某一轮的**批次** `B c j`，而 `B c j = E₀.filter ·`（块批次驱动），故辐条
`g ∈ E₀`；`E₀` 的每条边都在某一轮被扫描（`scanOfSlot_cover`），扫描森林支持它扫过的每条边
（`preF_supported_of_scanned_le`）——于是 `g` 在 `roundData.F` 的 `≤w(g)` 轻边里连通。把这条连通性
经 `joins_of_other` 平移到端点 `u` 与门户 `portalOpt σ u`，再用 `hspokeW`（`w(g) ≤ p(e)`）抬到
阈值 `p(e)`，正是 `hspokeConn` 的形状。

* `conn_portal_of_conn` —— 关联边的端点连通 ⟹ 端点与门户连通（阈值只升不降）；
* `blockBatch_spoke_mem_E₀` —— 批次辐条属于 `E₀`（`selAt ⊆ Bv ⊆ B c j = E₀.filter ·`）；
* `blockBatch_supported_of_spoke` —— 批次辐条被 `roundData.F` 支持（`scanOfSlot_cover` +
  `preF_supported_of_scanned_le`）；
* `blockBatch_hspokeConn_of_ord` —— `hspokeConn` 由 `hord`（`OrderedByWeight`）+
  `hmono`（权重严格升 ⟹ 槽位不减）+ `hsome` + `hspokeW` 导出；
* `blockBatch_badFor_SB_findConnDerived`／`LeafDriver.theorem_4_1_driver_ownP_blockFindConnDerived`
  —— 表面上的 `hspokeConn` 换成 `hmono`（槽位单调）。

**边界（诚实）**：`hmono` 是论文 §3.4 调度条件「权序与槽位序相容」（`rankSlot` 构造即满足，
`ScanBridge.exists_scanOfSlot_process` 一族已机检其可满足性），本驱动把它作为 `slot` 字段的
相容性前提；`hsome`／`hspokeW`（辐条存在、逐轮不重）仍是 §3.2 辐条更新动态的输入（未建模）。
链上的支持引理（`KruskalUnsupp` 一族）在 `[Nonempty E]` 下机检；本批的定理因此带 `[Nonempty E]`
（`E` 空时 `E₀ = ∅`，结论平凡——这是该实例参数的唯一代价，如实记录）。义务 4 不变。

**更正（第 482 批）**：`[Nonempty E]` 是段变量残留（Kruskal 支持链未被证明使用它），已拆除；
本文件的定理不再带实例参数。
-/
import DLMST.FindWle
import DLMST.ScanBridge
import DLMST.KruskalUnsupp

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## 1. 端点连通平移到门户 -/

section Portal

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **端点连通 ⟹ 端点与门户连通**：`g` 关联于 `u`、`σ u = some g`、`g` 的两端在 `F≤θ` 连通，
且 `w(g) ≤ θ` ⟹ `u` 与 `portalOpt σ u` 在 `F≤θ` 连通。 -/
theorem conn_portal_of_conn {F : Finset E} {θ : ℝ} {σ : V → Option E} {g : E} {u : V}
    (hinc : incident G u g) (hconn : Conn G (belowLe G F (G.weight g)) (G.src g) (G.dst g))
    (hu : σ u = some g) (hW : G.weight g ≤ θ) :
    Conn G (belowLe G F θ) u (portalOpt G σ u) := by
  rw [portalOpt_of_some hu]
  have hc : Conn G (belowLe G F (G.weight g)) u (other G u g) := by
    rcases hinc with hsrc | hdst
    · rw [other_src hsrc, ← hsrc]; exact hconn
    · rw [other_dst hdst, ← hdst]; exact hconn.symm
  exact conn_belowLe_mono F (G.weight g) θ hW hc

end Portal

/-! ## 2. 批次辐条：`E₀` 成员与扫描支持 -/

namespace DriverLite

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **批次辐条属于 `E₀`**：`selAt ⊆ Bv ⊆ B c j = E₀.filter ·`。 -/
theorem blockBatch_spoke_mem_E₀ (R : DriverLite G P E₀ t) {c j : Fin t} {v : V} {g : E}
    (hg : (blockBatch R).historyOpt.spoke c j v = some g) : g ∈ E₀ := by
  obtain ⟨p, -, hp⟩ := mem_cumSet.mp (cumSpoke_mem (by simpa using hg))
  have hsel : g ∈ selAt G ((blockBatch R).B p.1 p.2)
      (fun x => x ∉ (blockBatch R).roundData.F) (blockBatch R).quota v :=
    spokeOfOpt_mem (G := G) hp
  have hbv : g ∈ Bv G v ((blockBatch R).B p.1 p.2) :=
    (batchSpec_selAt G ((blockBatch R).B p.1 p.2)
      (fun x => x ∉ (blockBatch R).roundData.F) (blockBatch R).quota).sel_sub v hsel
  exact (Finset.mem_filter.mp (mem_Bv.mp hbv).1).1

/-- **批次辐条被扫描森林支持**：辐条在 `E₀` 里，被某一轮扫到；`preF_supported_of_scanned_le`
给出它在 `roundData.F` 的 `≤w g` 轻边里连通。 -/
theorem blockBatch_supported_of_spoke (R : DriverLite G P E₀ t) (hord : OrderedByWeight G)
    (hmono : ∀ e f : E, G.weight e < G.weight f → R.slot e ≤ R.slot f)
    {c j : Fin t} {v : V} {g : E}
    (hg : (blockBatch R).historyOpt.spoke c j v = some g) :
    supported G (blockBatch R).roundData.F g := by
  have hmemE : g ∈ E₀ := blockBatch_spoke_mem_E₀ R hg
  obtain ⟨k, hk, hmem⟩ := scanOfSlot_cover R.slot R.Pp E₀ hmemE
  have hround : ∀ i, Sorted G ((blockBatch R).sc i) :=
    fun i => scanOfSlot_sorted R.slot R.Pp E₀ hord i
  have hband : ∀ i j', i < j' → ∀ a ∈ (blockBatch R).sc i, ∀ b ∈ (blockBatch R).sc j',
      G.weight a ≤ G.weight b :=
    hband_of_slot_mono R.slot R.Pp E₀ hmono
  have hsupp : supported G (preF (G := G) (blockBatch R).sc (t ^ 2)) g :=
    preF_supported_of_scanned_le (blockBatch R).sc hround hband (j := k + 1) (k := t ^ 2)
      (by omega)
      (by
        rw [scannedUpTo_succ]
        exact Finset.mem_union_right _
          (List.mem_toFinset.mpr (show g ∈ (blockBatch R).sc k from hmem)))
  rw [roundData_F]
  exact hsupp

/-- **`hspokeConn` 导出**：后一个 `find` 轮的两端辐条门户在 `F≤p(e)` 中连通——只需
`hord` + `hmono`（槽位与权序相容）+ `hsome` + `hspokeW`。 -/
theorem blockBatch_hspokeConn_of_ord (R : DriverLite G P E₀ t) (hord : OrderedByWeight G)
    (hmono : ∀ e f : E, G.weight e < G.weight f → R.slot e ≤ R.slot f)
    (hsome : ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      (blockBatch R).historyOpt.spoke c j (G.src e) ≠ none ∧
        (blockBatch R).historyOpt.spoke c j (G.dst e) ≠ none)
    (hspokeW : ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      (∀ g : E, (blockBatch R).historyOpt.spoke c j (G.src e) = some g →
        G.weight g ≤ pEOpt G ((blockBatch R).historyOpt.spoke
          ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e) ∧
      (∀ g : E, (blockBatch R).historyOpt.spoke c j (G.dst e) = some g →
        G.weight g ≤ pEOpt G ((blockBatch R).historyOpt.spoke
          ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e)) :
    ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      Conn G (belowLe G (blockBatch R).roundData.F
          (pEOpt G ((blockBatch R).historyOpt.spoke
            ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e))
        (G.src e) (portalOpt G ((blockBatch R).historyOpt.spoke c j) (G.src e)) ∧
      Conn G (belowLe G (blockBatch R).roundData.F
          (pEOpt G ((blockBatch R).historyOpt.spoke
            ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e))
        (G.dst e) (portalOpt G ((blockBatch R).historyOpt.spoke c j) (G.dst e)) := by
  intro e he c j hlt hp
  obtain ⟨hWs, hWd⟩ := hspokeW e he c j hlt hp
  obtain ⟨hss, hsd⟩ := hsome e he c j hlt hp
  refine ⟨?_, ?_⟩
  · cases hg : (blockBatch R).historyOpt.spoke c j (G.src e) with
    | none => exact absurd hg hss
    | some g =>
      exact conn_portal_of_conn (cumSpoke_incident (G := G) (by simpa using hg))
        (blockBatch_supported_of_spoke R hord hmono hg) hg (hWs g hg)
  · cases hg : (blockBatch R).historyOpt.spoke c j (G.dst e) with
    | none => exact absurd hg hsd
    | some g =>
      exact conn_portal_of_conn (cumSpoke_incident (G := G) (by simpa using hg))
        (blockBatch_supported_of_spoke R hord hmono hg) hg (hWd g hg)

end DriverLite

/-! ## 3. `hbad` 的 find 支表面（`hspokeConn` 消去版） -/

namespace DriverLite

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **`hbad` 的 find 支表面（`hspokeConn` 消去版）**：`hspokeConn` 由
`hord` + `hmono` + `hsome` + `hspokeW` 导出。 -/
theorem blockBatch_badFor_SB_findConnDerived (R : DriverLite G P E₀ t) (h0 : 0 < t)
    (hw : OrderedByWeight G)
    (hmono : ∀ e f : E, G.weight e < G.weight f → R.slot e ≤ R.slot f)
    (spk : ∀ e ∈ E₀, ∃ a c : E,
      (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 (G.src e) = some a ∧
      (blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2 (G.dst e) = some c)
    (F₁ : E → Finset E)
    (hnext : ∀ e ∈ E₀, F₁ e ⊆ nextForestL (blockBatch R) e)
    (S : E → Finset E) (es : E → List E)
    (hmsf : ∀ e ∈ E₀, IsMSFOf G (S e) (F₁ e))
    (hSB : ∀ e ∈ E₀,
      ∀ p : Fin t × Fin t, p.1 ≤ ((blockBatch R).schedOpt e).1 →
      (blockBatch R).B p.1 p.2 ⊆ S e)
    (hlift : ∀ e ∈ E₀, Path G (portalOpt G ((blockBatch R).historyOpt.spoke
      ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) (G.src e)) (es e)
      (portalOpt G ((blockBatch R).historyOpt.spoke ((blockBatch R).schedOpt e).1
        ((blockBatch R).schedOpt e).2) (G.dst e)))
    (hliftmem : ∀ e ∈ E₀, ∀ g ∈ es e, g ∈ S e ∧ G.weight g ≤ G.weight e)
    (hsome : ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      (blockBatch R).historyOpt.spoke c j (G.src e) ≠ none ∧
        (blockBatch R).historyOpt.spoke c j (G.dst e) ≠ none)
    (hspokeW : ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      (∀ g : E, (blockBatch R).historyOpt.spoke c j (G.src e) = some g →
        G.weight g ≤ pEOpt G ((blockBatch R).historyOpt.spoke
          ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e) ∧
      (∀ g : E, (blockBatch R).historyOpt.spoke c j (G.dst e) = some g →
        G.weight g ≤ pEOpt G ((blockBatch R).historyOpt.spoke
          ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e)) :
    ∀ e ∈ E₀, ¬ supported G (blockBatch R).roundData.F e →
      (blockBatch R).historyOpt.badFor e ((blockBatch R).schedOpt e) :=
  blockBatch_badFor_SB_findWle R h0 hw spk F₁ hnext S es hmsf hSB hlift hliftmem
    hsome hspokeW
    (blockBatch_hspokeConn_of_ord R hw hmono hsome hspokeW)

end DriverLite

/-! ## 4. Theorem 4.1 的 find 支（`hspokeConn` 消去） -/

namespace DriverLite

namespace LeafDriver

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（`hspokeConn` 消去版）**：表面上的 `hspokeConn` 换成 `hmono`
（论文 §3.4 的调度条件「权严格升 ⟹ 槽位不减」）；其余与 `findWle` 版相同。 -/
theorem theorem_4_1_driver_ownP_blockFindConnDerived
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((blockBatch (DL P E₀)).historyOpt.lostOn E₀ (blockBatch (DL P E₀)).schedOpt : ℝ) *
          Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (hw : OrderedByWeight G)
    (hmono : ∀ (P : Finset V) (E₀ : Finset E) (e f : E), G.weight e < G.weight f →
      (DL P E₀).slot e ≤ (DL P E₀).slot f)
    (spk : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∃ a c : E,
      (blockBatch (DL P E₀)).historyOpt.spoke ((blockBatch (DL P E₀)).schedOpt e).1
        ((blockBatch (DL P E₀)).schedOpt e).2 (G.src e) = some a ∧
      (blockBatch (DL P E₀)).historyOpt.spoke ((blockBatch (DL P E₀)).schedOpt e).1
        ((blockBatch (DL P E₀)).schedOpt e).2 (G.dst e) = some c)
    (F₁ : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (hnext : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      F₁ P E₀ e ⊆ nextForestL (blockBatch (DL P E₀)) e)
    (S : ∀ (P : Finset V) (E₀ : Finset E), E → Finset E)
    (es : ∀ (P : Finset V) (E₀ : Finset E), E → List E)
    (hmsf : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      IsMSFOf G (S P E₀ e) (F₁ P E₀ e))
    (hSB : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ∀ p : Fin (tOf P E₀) × Fin (tOf P E₀), p.1 ≤ ((blockBatch (DL P E₀)).schedOpt e).1 →
        (blockBatch (DL P E₀)).B p.1 p.2 ⊆ S P E₀ e)
    (hlift : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      Path G (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
        ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2)
        (G.src e)) (es P E₀ e)
        (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
          ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2)
          (G.dst e)))
    (hliftmem : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ g ∈ es P E₀ e,
      g ∈ S P E₀ e ∧ G.weight g ≤ G.weight e)
    (hsome : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ c j : Fin (tOf P E₀),
      ((blockBatch (DL P E₀)).schedOpt e).1 < c →
      (blockBatch (DL P E₀)).historyOpt.pref e c j = Pref.find →
      (blockBatch (DL P E₀)).historyOpt.spoke c j (G.src e) ≠ none ∧
        (blockBatch (DL P E₀)).historyOpt.spoke c j (G.dst e) ≠ none)
    (hspokeW : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ c j : Fin (tOf P E₀),
      ((blockBatch (DL P E₀)).schedOpt e).1 < c →
      (blockBatch (DL P E₀)).historyOpt.pref e c j = Pref.find →
      (∀ g : E, (blockBatch (DL P E₀)).historyOpt.spoke c j (G.src e) = some g →
        G.weight g ≤ pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
          ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e) ∧
      (∀ g : E, (blockBatch (DL P E₀)).historyOpt.spoke c j (G.dst e) = some g →
        G.weight g ≤ pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
          ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), KidBound (blockBatch (DL P E₀)))
    {γ : ℝ} (hγ128 : 128 ≤ γ) {j : ℕ}
    (hj : displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8)
    (hnP : ∀ (P : Finset V) (E₀ : Finset E),
      (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), ∀ a ∈ (Level.chain P E₀
      (driverStrategyL (fun P E₀ => blockBatch (DL P E₀)))
      (driverStrategyL_wf_opt (fun P E₀ => blockBatch (DL P E₀))) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost (driverLeaf (fun P E₀ => blockBatch (DL P E₀))) kn P E₀ : ℕ) : ℝ) ≤
        c' * (E₀.card : ℝ) :=
  theorem_4_1_driver_ownP_blockFindWle DL hlost hw spk F₁ hnext S es hmsf hSB hlift hliftmem
    hsome hspokeW
    (fun P E₀ => blockBatch_hspokeConn_of_ord (DL P E₀) hw (hmono P E₀) (hsome P E₀)
      (hspokeW P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
