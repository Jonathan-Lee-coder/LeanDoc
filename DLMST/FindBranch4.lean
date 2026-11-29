/-
# 第四百六十三批：find 支证书的建模更正（FindBranch4）

第四百五十九～四百六十二批的 find 支证书要求「后一个 `find` 轮的辐条属于 `roundData.F`」
（`hspokeF` 的第一合取）。本批机检该前提**不可满足**：驱动的辐条按 `adm = (· ∉ D.F)` 选取
（`historyOptOfTable` 的定义），故 `historyOpt_hFsp` 给出「辐条 ∉ 森林」，于是
`spoke c j v = some g → g ∉ R.roundData.F`（`spoke_notMem_F`），与「`g ∈ roundData.F`」直接矛盾
（`spoke_in_F_conflict`）。

论文原文（Lemma 3.7 第二段 + Fact 2.5）要的是**连通**而不是边隶属：辐条是它所在块的候选
代表边，落在该块的 `D` 里；块末 `F := MSF(G[F∪D])` 让辐条两端在 `F≤w(σ)` 中连通。本批按此更正：

1. `conn_of_cert_conn`：证书的辐条条件改为「顶点与它自己的门户在 `F₁≤W` 中连通」；
2. `conn_of_find_cert_conn`／`badFor_of_find_conn`：`find` 支的组装（连通式）；
3. `badFor_of_find_driver_conn`／`badFor_of_find_driver4`／`blockBatch_badFor_SB_findConn`／
   `LeafDriver.theorem_4_1_driver_ownP_blockFindConn`：驱动层表面 = `hWle`（Lemma 3.2 第二支）
   + `hsome`（后轮辐条存在）+ `hspokeW`（`p(e′)` 只降）+ `hspokeConn`（辐条门户在 `F≤p` 中连通）。

第四百五十九～四百六十二批的 `hspokeF`（边隶属强读法）**记为空前提**：本批给出机检反驳，
其真值取法不再进入主线。
-/
import DLMST.FindBranch3

namespace DLMST

/-! ## 1. 连通式走步证书 -/

section Portal

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **二分证书 ⟹ 连通（连通式）**：后一个 `find` 轮上「门户重合 ∨ `F′≤W` 连通两端」，且两端各自
与自己的门户在 `F₁≤W` 中连通、`F′ ⊆ F₁` ⟹ `F₁≤W` 连通两端。（`conn_of_cert` 的连通版推广。） -/
theorem conn_of_cert_conn {F₁ F' : Finset E} {W : ℝ} {σ' : V → Option E} {e : E}
    (hdich : portalOpt G σ' (G.src e) = portalOpt G σ' (G.dst e) ∨
      Conn G (belowLe G F' W) (G.src e) (G.dst e))
    (h₁ : Conn G (belowLe G F₁ W) (G.src e) (portalOpt G σ' (G.src e)))
    (h₂ : Conn G (belowLe G F₁ W) (G.dst e) (portalOpt G σ' (G.dst e)))
    (hFsub : F' ⊆ F₁) :
    Conn G (belowLe G F₁ W) (G.src e) (G.dst e) := by
  rcases hdich with heq | hconn
  · rw [← heq] at h₂
    exact h₁.trans h₂.symm
  · exact hconn.mono (belowLe_subset hFsub W)

/-- **find 支 ⟹ 连通（连通式）**：好轮里出现 `find` 时，后一个 `find` 轮上的连通式证书给出
`F₁≤W` 连通。 -/
theorem conn_of_find_cert_conn {t : ℕ} {act : Fin t → Fin t → Pref} {b r : Fin t}
    {e : E} {W : ℝ} {F₁ : Finset E} {σAt : Fin t → Fin t → V → Option E}
    {FAt : Fin t → Fin t → Finset E}
    (hfind : act b r = Pref.find) (hgood : ¬ bad act (b, r))
    (hcert : ∀ c j : Fin t, b < c → act c j = Pref.find →
      (portalOpt G (σAt c j) (G.src e) = portalOpt G (σAt c j) (G.dst e) ∨
        Conn G (belowLe G (FAt c j) W) (G.src e) (G.dst e)) ∧
      Conn G (belowLe G F₁ W) (G.src e) (portalOpt G (σAt c j) (G.src e)) ∧
      Conn G (belowLe G F₁ W) (G.dst e) (portalOpt G (σAt c j) (G.dst e)) ∧
      FAt c j ⊆ F₁) :
    Conn G (belowLe G F₁ W) (G.src e) (G.dst e) := by
  obtain ⟨c, j, hbc, hfcj⟩ := exists_later_find_of_not_badFind hfind (fun h => hgood (Or.inr h))
  obtain ⟨hdich, h₁, h₂, hFsub⟩ := hcert c j hbc hfcj
  exact conn_of_cert_conn hdich h₁ h₂ hFsub

/-- **`hfind` 的论文式证明（连通式）**：`find` 轮 + 好轮 + 连通式证书 + `W ≤ w(e)` ⟹ `F₁` 支持 `e`；
与 `¬supported` 矛盾，故该轮必坏。 -/
theorem badFor_of_find_conn {t : ℕ} {act : Fin t → Fin t → Pref} {b r : Fin t}
    {e : E} {W : ℝ} {F₁ : Finset E} {σAt : Fin t → Fin t → V → Option E}
    {FAt : Fin t → Fin t → Finset E}
    (hfind : act b r = Pref.find) (hWle : W ≤ G.weight e)
    (hnot : ¬ supported G F₁ e)
    (hcert : ∀ c j : Fin t, b < c → act c j = Pref.find →
      (portalOpt G (σAt c j) (G.src e) = portalOpt G (σAt c j) (G.dst e) ∨
        Conn G (belowLe G (FAt c j) W) (G.src e) (G.dst e)) ∧
      Conn G (belowLe G F₁ W) (G.src e) (portalOpt G (σAt c j) (G.src e)) ∧
      Conn G (belowLe G F₁ W) (G.dst e) (portalOpt G (σAt c j) (G.dst e)) ∧
      FAt c j ⊆ F₁) :
    bad act (b, r) := by
  by_contra hgood
  have hconn := conn_of_find_cert_conn hfind hgood hcert
  exact hnot (conn_belowLe_mono F₁ W (G.weight e) hWle hconn)

end Portal

/-! ## 2. 驱动层：反驳与连通式表面 -/

namespace DriverLite

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **反驳**：驱动的辐条永不落在 `roundData.F` 里（`adm = · ∉ D.F` 的构造事实）。 -/
theorem spoke_notMem_F (R : DriverLite G P E₀ t) {c j : Fin t} {v : V} {g : E}
    (h : R.historyOpt.spoke c j v = some g) : g ∉ R.roundData.F :=
  cumSpoke_notMem (G := G) (by simpa using h)

/-- **459–462 的 `hspokeF` 第一合取不可满足**——辐条存在与「辐条 ∈ `F`」直接冲突。 -/
theorem spoke_in_F_conflict (R : DriverLite G P E₀ t) {c j : Fin t} {v : V} {g : E}
    (hs : R.historyOpt.spoke c j v = some g) (hF : g ∈ R.roundData.F) : False :=
  spoke_notMem_F R hs hF

/-- **驱动层的 find 支（连通式）**：`hfind` 由「`p(e) ≤ w(e)`（Lemma 3.2 第二支）+ 后一个 `find`
轮的连通式证书」给出。 -/
theorem badFor_of_find_driver_conn (R : DriverLite G P E₀ t) {e : E}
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
      Conn G (belowLe G R.roundData.F
          (pEOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) e))
        (G.src e) (portalOpt G (R.historyOpt.spoke c j) (G.src e)) ∧
      Conn G (belowLe G R.roundData.F
          (pEOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) e))
        (G.dst e) (portalOpt G (R.historyOpt.spoke c j) (G.dst e))) :
    R.historyOpt.pref e (R.schedOpt e).1 (R.schedOpt e).2 = Pref.find →
      R.historyOpt.badFor e (R.schedOpt e) := by
  intro hp
  exact badFor_of_find_conn (act := fun c j => R.historyOpt.pref e c j)
    (σAt := fun c j => R.historyOpt.spoke c j)
    (FAt := fun c j => R.historyOpt.forest c j) hp hWle hnot
    (fun c j hlt hf =>
      ⟨(hcert c j hlt hf).1, (hcert c j hlt hf).2.1, (hcert c j hlt hf).2.2,
        forest_sub_roundData R c j⟩)

/-- **驱动层的 find 支（导出式）**：证书的二分由 `dichotomy_driver` + 辐条权重界导出，
连通条件由 `hspokeConn` 给；表面只剩论文的三件逐轮事实。 -/
theorem badFor_of_find_driver4 (R : DriverLite G P E₀ t) {e : E}
    (hWle : pEOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) e ≤
      G.weight e)
    (hnot : ¬ supported G R.roundData.F e)
    (hsome : ∀ c j : Fin t, (R.schedOpt e).1 < c →
      R.historyOpt.pref e c j = Pref.find →
      R.historyOpt.spoke c j (G.src e) ≠ none ∧ R.historyOpt.spoke c j (G.dst e) ≠ none)
    (hspokeW : ∀ c j : Fin t, (R.schedOpt e).1 < c →
      R.historyOpt.pref e c j = Pref.find →
      (∀ g : E, R.historyOpt.spoke c j (G.src e) = some g →
        G.weight g ≤
          pEOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) e) ∧
      (∀ g : E, R.historyOpt.spoke c j (G.dst e) = some g →
        G.weight g ≤
          pEOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) e))
    (hspokeConn : ∀ c j : Fin t, (R.schedOpt e).1 < c →
      R.historyOpt.pref e c j = Pref.find →
      Conn G (belowLe G R.roundData.F
          (pEOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) e))
        (G.src e) (portalOpt G (R.historyOpt.spoke c j) (G.src e)) ∧
      Conn G (belowLe G R.roundData.F
          (pEOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) e))
        (G.dst e) (portalOpt G (R.historyOpt.spoke c j) (G.dst e))) :
    R.historyOpt.pref e (R.schedOpt e).1 (R.schedOpt e).2 = Pref.find →
      R.historyOpt.badFor e (R.schedOpt e) :=
  badFor_of_find_driver_conn R hWle hnot (fun c j hlt hp =>
    ⟨dichotomy_driver R hp (hsome c j hlt hp).1 (hsome c j hlt hp).2
        (fun a ha => (hspokeW c j hlt hp).1 a ha)
        (fun b hb => (hspokeW c j hlt hp).2 b hb),
      (hspokeConn c j hlt hp).1, (hspokeConn c j hlt hp).2⟩)

/-- **`hbad` 的 find 支表面（块批次驱动，连通式）**。 -/
theorem blockBatch_badFor_SB_findConn (R : DriverLite G P E₀ t) (h0 : 0 < t)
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
    (hWle : ∀ e ∈ E₀, ¬ supported G (blockBatch R).roundData.F e →
      pEOpt G ((blockBatch R).historyOpt.spoke
        ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e ≤ G.weight e)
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
          ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e))
    (hspokeConn : ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      Conn G (belowLe G (blockBatch R).roundData.F
          (pEOpt G ((blockBatch R).historyOpt.spoke
            ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e))
        (G.src e) (portalOpt G ((blockBatch R).historyOpt.spoke c j) (G.src e)) ∧
      Conn G (belowLe G (blockBatch R).roundData.F
          (pEOpt G ((blockBatch R).historyOpt.spoke
            ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e))
        (G.dst e) (portalOpt G ((blockBatch R).historyOpt.spoke c j) (G.dst e))) :
    ∀ e ∈ E₀, ¬ supported G (blockBatch R).roundData.F e →
      (blockBatch R).historyOpt.badFor e ((blockBatch R).schedOpt e) :=
  blockBatch_badFor_SB_next R h0 F₁ hnext S es hmsf hSB hlift hliftmem
    (fun e he hnot hp => badFor_of_find_driver4 (blockBatch R) (hWle e he hnot) hnot
      (hsome e he) (hspokeW e he) (hspokeConn e he) hp)

end DriverLite

/-! ## 3. Theorem 4.1 的 find 支（连通式表面） -/

namespace DriverLite

namespace LeafDriver

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（连通式 find 支）**：`hcert` 只剩论文自己的三件逐轮事实
（`hsome`／`hspokeW`（`p` 只降）／`hspokeConn`（辐条门户在 `F≤p` 中连通））。 -/
theorem theorem_4_1_driver_ownP_blockFindConn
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
      ¬ supported G (blockBatch (DL P E₀)).roundData.F e →
      pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
        ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e ≤
        G.weight e)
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
    (hspokeConn : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ →
      ∀ c j : Fin (tOf P E₀), ((blockBatch (DL P E₀)).schedOpt e).1 < c →
      (blockBatch (DL P E₀)).historyOpt.pref e c j = Pref.find →
      Conn G (belowLe G (blockBatch (DL P E₀)).roundData.F
          (pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
            ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e))
        (G.src e) (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke c j) (G.src e)) ∧
      Conn G (belowLe G (blockBatch (DL P E₀)).roundData.F
          (pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
            ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e))
        (G.dst e) (portalOpt G ((blockBatch (DL P E₀)).historyOpt.spoke c j) (G.dst e)))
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
    (fun P E₀ => blockBatch_badFor_SB_findConn (DL P E₀)
      (lt_of_lt_of_le (by norm_num) (htOf P E₀)) (F₁ P E₀) (hnext P E₀)
      (S P E₀) (es P E₀) (hmsf P E₀) (hSB P E₀) (hlift P E₀) (hliftmem P E₀)
      (hWle P E₀) (hsome P E₀) (hspokeW P E₀) (hspokeConn P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
