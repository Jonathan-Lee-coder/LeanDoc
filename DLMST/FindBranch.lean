/-
# 第四百六十批：Lemma 3.7 的 find 支（FindBranch）

第四百五十八／四百五十九批把 Theorem 4.1 表面的 Lemma 3.7 分派压到了 `hfind`（`find` 支）。
本批把 `hfind` 换成**论文自己的 find 支论证**（Lemma 3.7 证明第二段）：

1. **好轮里的 `find` 之后还有 `find`**：`find` 轮非坏 ⟹ 不是「最后一个含 `find` 的块」，
   故存在更后的块里某个轮取 `find`（`exists_later_find_of_not_badFind`，纯组合）；
2. **门户走步**：一个顶点的辐条（若存在且关联）落在 `F₁` 且不重于 `W` ⟹ 该顶点与它的门户在
   `F≤W` 里连通（`conn_portalOpt_self`）；
3. **二分证书**：在后一个 `find` 轮上，论文的「要么门户重合、要么 `F≤p` 连通」给出
   `F₁≤W` 连通（`conn_of_cert`）；
4. **组装**：`find` + 好轮 + 上述证书 + `W ≤ w(e)` ⟹ `F₁` 支持 `e`；与 `¬supported` 矛盾
   （`conn_of_find_cert`、`badFor_of_find`）——这就是 `hfind` 的论文式证明；
5. **驱动层表面**：`badFor_of_find_driver`（`pEOpt` 版本）、`blockBatch_badFor_SB_find`、
   `LeafDriver.theorem_4_1_driver_ownP_blockFind`——`hfind` 从表面消失，换成
   「`hWle`（Lemma 3.2 第二支：`p(e) ≤ w(e)`）+ `hcert`（后一个 `find` 轮的证书）」。

**边界（诚实）**：`hcert` 是论文 find 支的逐轮输入（「在那一轮，要么辐条在公共门户相交，要么
`F≤p(e′)` 连通 `u′,v′`；辐条由批次处理产生并并入 `F`」）——本层把它作为已命名前提，与 `hbs`／
`hspokeW` 一族同级；`hWle` 是 Lemma 3.2 第二支（`¬supported` 时辐条不轻于边）。
**更正（第四百六十三批）**：本模块的 find 支证书要求「后一个 `find` 轮的辐条 ∈ `roundData.F`」；
但驱动的辐条按 `adm = (· ∉ D.F)` 选取，`spoke_notMem_F` 机检其反面，故此强读法对本驱动
**不可满足**（`spoke_in_F_conflict`）。论文原文要的是「辐条门户在 `F≤p` 中连通」（Fact 2.5）。
修正版见 `FindBranch4.lean`（`conn_of_cert_conn` 一族、`*_blockFindConn`），主线以修正版为准；
本模块的定理只在「后无 `find` 轮」的退化情形下可实例化（此时前提空真、结论由 `badFind` 给出）。

-/
import DLMST.NextForest

namespace DLMST

/-! ## 1. 好轮中的 `find` 之后还有 `find` -/

/-- **好 `find` 轮的后继**：`find` 轮若不是坏轮（即不是「最后一个含 `find` 的块」里的轮），
则它的块之后还有块存在 `find` 轮。 -/
theorem exists_later_find_of_not_badFind {t : ℕ} {act : Fin t → Fin t → Pref} {b r : Fin t}
    (hfind : act b r = Pref.find) (hgood : ¬ badFind act b r) :
    ∃ c j : Fin t, b < c ∧ act c j = Pref.find := by
  by_contra h
  have h' : ∀ c j : Fin t, b < c → act c j ≠ Pref.find := by
    intro c j hc he
    exact h ⟨c, j, hc, he⟩
  refine hgood ⟨hfind, ?_⟩
  intro c hc j
  cases hj : act c j with
  | find => exact absurd hj (h' c j hc)
  | project => rfl

/-! ## 2. 门户走步与二分证书 -/

section Portal

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **门户走步**：辐条 `some g` 关联于 `u` 且 `g ∈ F₁`、`w(g) ≤ W` ⟹ `u` 与它的门户在
`F≤W` 里连通；缺失辐条时门户就是它自己（零长走步）。 -/
theorem conn_portalOpt_self {F₁ : Finset E} {W : ℝ} {σ : V → Option E} {u : V}
    (hinc : ∀ g : E, σ u = some g → incident G u g)
    (hmem : ∀ g : E, σ u = some g → g ∈ F₁)
    (hW : ∀ g : E, σ u = some g → G.weight g ≤ W) :
    Conn G (belowLe G F₁ W) u (portalOpt G σ u) := by
  cases h : σ u with
  | none =>
    rw [portalOpt_of_none h]
    exact Conn.refl u
  | some g =>
    rw [portalOpt_of_some h]
    exact conn_of_joins (joins_of_other (hinc g h) rfl)
      (belowLe_mem.mpr ⟨hmem g h, hW g h⟩)

/-- **二分证书 ⟹ 连通**（论文 Lemma 3.7 find 支的核心）：在后一个 `find` 轮上，若门户重合或
`F′≤W` 已连通两端，且辐条关联、落在 `F₁`、不重于 `W`，`F′ ⊆ F₁`，则 `F₁≤W` 连通两端。 -/
theorem conn_of_cert {F₁ F' : Finset E} {W : ℝ} {σ' : V → Option E} {e : E}
    (hdich : portalOpt G σ' (G.src e) = portalOpt G σ' (G.dst e) ∨
      Conn G (belowLe G F' W) (G.src e) (G.dst e))
    (hinc₁ : ∀ g : E, σ' (G.src e) = some g → incident G (G.src e) g)
    (hinc₂ : ∀ g : E, σ' (G.dst e) = some g → incident G (G.dst e) g)
    (hmem₁ : ∀ g : E, σ' (G.src e) = some g → g ∈ F₁)
    (hmem₂ : ∀ g : E, σ' (G.dst e) = some g → g ∈ F₁)
    (hW₁ : ∀ g : E, σ' (G.src e) = some g → G.weight g ≤ W)
    (hW₂ : ∀ g : E, σ' (G.dst e) = some g → G.weight g ≤ W)
    (hFsub : F' ⊆ F₁) :
    Conn G (belowLe G F₁ W) (G.src e) (G.dst e) := by
  rcases hdich with heq | hconn
  · have h1 := conn_portalOpt_self hinc₁ hmem₁ hW₁
    have h2 := conn_portalOpt_self hinc₂ hmem₂ hW₂
    rw [heq] at h1
    exact h1.trans h2.symm
  · exact hconn.mono (belowLe_subset hFsub W)

/-- **find 支 ⟹ 连通**：好轮里出现 `find` 时，后一个 `find` 轮上的证书给出 `F₁≤W` 连通。 -/
theorem conn_of_find_cert {t : ℕ} {act : Fin t → Fin t → Pref} {b r : Fin t}
    {e : E} {W : ℝ} {F₁ : Finset E} {σAt : Fin t → Fin t → V → Option E}
    {FAt : Fin t → Fin t → Finset E}
    (hfind : act b r = Pref.find) (hgood : ¬ bad act (b, r))
    (hcert : ∀ c j : Fin t, b < c → act c j = Pref.find →
      (portalOpt G (σAt c j) (G.src e) = portalOpt G (σAt c j) (G.dst e) ∨
        Conn G (belowLe G (FAt c j) W) (G.src e) (G.dst e)) ∧
      (∀ g : E, σAt c j (G.src e) = some g →
        incident G (G.src e) g ∧ g ∈ F₁ ∧ G.weight g ≤ W) ∧
      (∀ g : E, σAt c j (G.dst e) = some g →
        incident G (G.dst e) g ∧ g ∈ F₁ ∧ G.weight g ≤ W) ∧
      FAt c j ⊆ F₁) :
    Conn G (belowLe G F₁ W) (G.src e) (G.dst e) := by
  have hbf : ¬ badFind act b r := fun h => hgood (Or.inr h)
  obtain ⟨c, j, hbc, hfcj⟩ := exists_later_find_of_not_badFind hfind hbf
  obtain ⟨hdich, h₁, h₂, hFsub⟩ := hcert c j hbc hfcj
  exact conn_of_cert hdich
    (fun g h => (h₁ g h).1) (fun g h => (h₂ g h).1)
    (fun g h => (h₁ g h).2.1) (fun g h => (h₂ g h).2.1)
    (fun g h => (h₁ g h).2.2) (fun g h => (h₂ g h).2.2) hFsub

/-- **`hfind` 的论文式证明**：`find` 轮 + 好轮 + 证书 + `W ≤ w(e)` ⟹ `F₁` 支持 `e`；
与 `¬supported` 矛盾，故该轮必坏。 -/
theorem badFor_of_find {t : ℕ} {act : Fin t → Fin t → Pref} {b r : Fin t}
    {e : E} {W : ℝ} {F₁ : Finset E} {σAt : Fin t → Fin t → V → Option E}
    {FAt : Fin t → Fin t → Finset E}
    (hfind : act b r = Pref.find) (hWle : W ≤ G.weight e)
    (hnot : ¬ supported G F₁ e)
    (hcert : ∀ c j : Fin t, b < c → act c j = Pref.find →
      (portalOpt G (σAt c j) (G.src e) = portalOpt G (σAt c j) (G.dst e) ∨
        Conn G (belowLe G (FAt c j) W) (G.src e) (G.dst e)) ∧
      (∀ g : E, σAt c j (G.src e) = some g →
        incident G (G.src e) g ∧ g ∈ F₁ ∧ G.weight g ≤ W) ∧
      (∀ g : E, σAt c j (G.dst e) = some g →
        incident G (G.dst e) g ∧ g ∈ F₁ ∧ G.weight g ≤ W) ∧
      FAt c j ⊆ F₁) :
    bad act (b, r) := by
  by_contra hgood
  have hconn := conn_of_find_cert hfind hgood hcert
  exact hnot (conn_belowLe_mono F₁ W (G.weight e) hWle hconn)

end Portal

/-! ## 3. 驱动层表面 -/

namespace DriverLite

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **驱动层的 find 支**：`hfind` 由「`p(e) ≤ w(e)`（Lemma 3.2 第二支）+ 后一个 `find` 轮的
证书」给出。 -/
theorem badFor_of_find_driver (R : DriverLite G P E₀ t) {e : E}
    (hWle : pEOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) e ≤
      G.weight e)
    (hnot : ¬ supported G R.roundData.F e)
    (hcert : ∀ c j : Fin t, (R.schedOpt e).1 < c →
      R.historyOpt.pref e c j = Pref.find →
      (portalOpt G (R.historyOpt.spoke c j) (G.src e) =
          portalOpt G (R.historyOpt.spoke c j) (G.dst e) ∨
        Conn G (belowLe G (R.historyOpt.forest c j)
          (pEOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) e))
          (G.src e) (G.dst e)) ∧
      (∀ g : E, R.historyOpt.spoke c j (G.src e) = some g →
        incident G (G.src e) g ∧ g ∈ R.roundData.F ∧
          G.weight g ≤
            pEOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) e) ∧
      (∀ g : E, R.historyOpt.spoke c j (G.dst e) = some g →
        incident G (G.dst e) g ∧ g ∈ R.roundData.F ∧
          G.weight g ≤
            pEOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) e) ∧
      R.historyOpt.forest c j ⊆ R.roundData.F) :
    R.historyOpt.pref e (R.schedOpt e).1 (R.schedOpt e).2 = Pref.find →
      R.historyOpt.badFor e (R.schedOpt e) := by
  intro hp
  exact badFor_of_find (act := fun c j => R.historyOpt.pref e c j)
    (σAt := fun c j => R.historyOpt.spoke c j)
    (FAt := fun c j => R.historyOpt.forest c j) hp hWle hnot hcert

/-- **`hbad` 的 find 支表面（块批次驱动）**：`hfind` 被 `hWle` + `hcert` 取代。 -/
theorem blockBatch_badFor_SB_find (R : DriverLite G P E₀ t) (h0 : 0 < t)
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
    (hWle : ∀ e ∈ E₀, pEOpt G ((blockBatch R).historyOpt.spoke
      ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e ≤ G.weight e)
    (hcert : ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      (portalOpt G ((blockBatch R).historyOpt.spoke c j) (G.src e) =
          portalOpt G ((blockBatch R).historyOpt.spoke c j) (G.dst e) ∨
        Conn G (belowLe G ((blockBatch R).historyOpt.forest c j)
          (pEOpt G ((blockBatch R).historyOpt.spoke
            ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e))
          (G.src e) (G.dst e)) ∧
      (∀ g : E, (blockBatch R).historyOpt.spoke c j (G.src e) = some g →
        incident G (G.src e) g ∧ g ∈ (blockBatch R).roundData.F ∧
          G.weight g ≤ pEOpt G ((blockBatch R).historyOpt.spoke
            ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e) ∧
      (∀ g : E, (blockBatch R).historyOpt.spoke c j (G.dst e) = some g →
        incident G (G.dst e) g ∧ g ∈ (blockBatch R).roundData.F ∧
          G.weight g ≤ pEOpt G ((blockBatch R).historyOpt.spoke
            ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e) ∧
      (blockBatch R).historyOpt.forest c j ⊆ (blockBatch R).roundData.F) :
    ∀ e ∈ E₀, ¬ supported G (blockBatch R).roundData.F e →
      (blockBatch R).historyOpt.badFor e ((blockBatch R).schedOpt e) :=
  blockBatch_badFor_SB_next R h0 F₁ hnext S es hmsf hSB hlift hliftmem
    (fun e he hnot hp => badFor_of_find_driver (blockBatch R) (hWle e he) hnot (hcert e he) hp)

end DriverLite

namespace DriverLite

namespace LeafDriver

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（find 支表面）**：`hfind` 由 `hWle`（Lemma 3.2 第二支）与 `hcert`
（后一个 `find` 轮的证书）给出——表面只剩论文自己的 find 支论证。 -/
theorem theorem_4_1_driver_ownP_blockFind
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (hlost : ∀ (P : Finset V) (E₀ : Finset E),
      ((blockBatch (DL P E₀)).historyOpt.lostOn E₀ (blockBatch (DL P E₀)).schedOpt : ℝ) *
          Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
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
    (hWle : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
        ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e ≤
        G.weight e)
    (hcert : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ c j : Fin (tOf P E₀),
      ((blockBatch (DL P E₀)).schedOpt e).1 < c →
      (blockBatch (DL P E₀)).historyOpt.pref e c j = Pref.find →
      (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke c j) (G.src e) =
          portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke c j) (G.dst e) ∨
        Conn G (belowLe G ((blockBatch (DL P E₀)).historyOpt.forest c j)
          (pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
            ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e))
          (G.src e) (G.dst e)) ∧
      (∀ g : E, (blockBatch (DL P E₀)).historyOpt.spoke c j (G.src e) = some g →
        incident G (G.src e) g ∧ g ∈ (blockBatch (DL P E₀)).roundData.F ∧
          G.weight g ≤ pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
            ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e) ∧
      (∀ g : E, (blockBatch (DL P E₀)).historyOpt.spoke c j (G.dst e) = some g →
        incident G (G.dst e) g ∧ g ∈ (blockBatch (DL P E₀)).roundData.F ∧
          G.weight g ≤ pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
            ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e) ∧
      (blockBatch (DL P E₀)).historyOpt.forest c j ⊆ (blockBatch (DL P E₀)).roundData.F)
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
  theorem_4_1_driver_ownP_badFor (fun P E₀ => blockBatch (DL P E₀)) hlost
    (fun P E₀ => blockBatch_badFor_SB_find (DL P E₀)
      (lt_of_lt_of_le (by norm_num) (htOf P E₀)) (F₁ P E₀) (hnext P E₀)
      (S P E₀) (es P E₀) (hmsf P E₀) (hSB P E₀) (hlift P E₀) (hliftmem P E₀)
      (hWle P E₀) (hcert P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
