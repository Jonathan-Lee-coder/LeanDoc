/-
# 第四百六十一批：find 支证书内部结构消去（FindBranch2）

第四百六十批把 `hfind` 换成 `hWle` + `hcert`，其中 `hcert` 有四个合取支：
（i）「门户重合 ∨ `F′≤W` 连通」；（ii）辐条关联、在 `roundData.F`、不重于 `W`（源端）；
（iii）同（目的端）；（iv）`forest ⊆ roundData.F`。本批把 (i) 与 (ii)(iii) 里的**关联性**导出：

* `prefFindOpt_of_actOpt_find`：`actOfOpt = find` ⟹ `prefFindOpt`（漏掉方向）；
* `dichotomy_of_find`：(i) 由 `pref = find` + 两端辐条都存在 + 辐条不重于 `W` 推出——
  这正是 `prefFindOpt` 展开后的第四支（`none` 两支被「都存在」杀掉）；
* `DriverLite.spoke_incident`：驱动史的辐条关联性**无条件**成立（`spokeTableOpt_incident`，
  辐条取自 `selAt`，`selAt` 本身就是按端点分组选的）；
* `badFor_of_find_driver2`：find 支证书缩减为「两端辐条都存在的轮」+「辐条落在 `roundData.F`
  且不重于 `W`」+「`forest ⊆ roundData.F`」三件论文逐轮事实；
* `blockBatch_badFor_SB_find2`／`LeafDriver.theorem_4_1_driver_ownP_blockFind2`：表面同步收紧。

**边界（诚实）**：`hsome`（后一个 `find` 轮两端辐条都存在）是论文 find 支的隐含读法（该轮的
`find` 由「辐条重合」或「`F≤p` 连通」给出，缺辐条的平凡分支不在论文论证内），保留为已命名前提；
`hspokeF`（辐条在 `roundData.F` 且不重于 `pEOpt`）与 `hforest`（前缀森林 ⊆ 调用森林的后继）
不变。义务 4 不变。
**更正（第四百六十三批）**：本模块的 find 支证书要求「后一个 `find` 轮的辐条 ∈ `roundData.F`」；
但驱动的辐条按 `adm = (· ∉ D.F)` 选取，`spoke_notMem_F` 机检其反面，故此强读法对本驱动
**不可满足**（`spoke_in_F_conflict`）。论文原文要的是「辐条门户在 `F≤p` 中连通」（Fact 2.5）。
修正版见 `FindBranch4.lean`（`conn_of_cert_conn` 一族、`*_blockFindConn`），主线以修正版为准；
本模块的定理只在「后无 `find` 轮」的退化情形下可实例化（此时前提空真、结论由 `badFind` 给出）。

-/
import DLMST.FindBranch

namespace DLMST

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 1. `actOfOpt = find` 推出 `prefFindOpt` -/

/-- **漏掉的方向**：动作取 `find` ⟹ `prefFindOpt` 成立。 -/
theorem prefFindOpt_of_actOpt_find {σ : V → Option E} {F : Finset E} {e : E}
    (h : actOfOpt G σ F e = Pref.find) : prefFindOpt G σ F e := by
  by_contra hno
  rw [actOfOpt_project hno] at h
  exact Pref.noConfusion h

/-- **find 支的二分**：两端辐条都存在且不重于 `W` 时，`find` 动作给出「门户重合」或
「`F≤W` 连通」。 -/
theorem dichotomy_of_find {σ : V → Option E} {F : Finset E} {e : E} {W : ℝ}
    (hfind : actOfOpt G σ F e = Pref.find)
    (hs : σ (G.src e) ≠ none) (hd : σ (G.dst e) ≠ none)
    (hW₀ : ∀ a : E, σ (G.src e) = some a → G.weight a ≤ W)
    (hW₁ : ∀ b : E, σ (G.dst e) = some b → G.weight b ≤ W) :
    portalOpt G σ (G.src e) = portalOpt G σ (G.dst e) ∨
      Conn G (belowLe G F W) (G.src e) (G.dst e) := by
  have hp := prefFindOpt_of_actOpt_find hfind
  unfold prefFindOpt at hp
  cases h1 : σ (G.src e) with
  | none => exact absurd h1 hs
  | some a =>
    cases h2 : σ (G.dst e) with
    | none => exact absurd h2 hd
    | some b =>
      rcases hp with h | h | ⟨a', ha', b', hb', hrest⟩
      · exact absurd h (by rw [h1]; simp)
      · exact absurd h (by rw [h2]; simp)
      · -- 第四支：门户或连通
        have hae : a' = a := (Option.some.inj (h1 ▸ ha')).symm
        have hbe : b' = b := (Option.some.inj (h2 ▸ hb')).symm
        subst hae
        subst hbe
        rcases hrest with heq | hconn
        · refine Or.inl ?_
          rw [portalOpt_of_some h1, portalOpt_of_some h2]
          exact heq
        · refine Or.inr ?_
          exact conn_belowLe_mono F (max (G.weight a') (G.weight b')) W
            (max_le (hW₀ a' h1) (hW₁ b' h2)) hconn

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **辐条关联性无条件成立**（`spokeTableOpt_incident`）：驱动史的辐条总是关联于所在顶点。 -/
theorem spoke_incident (R : DriverLite G P E₀ t) (c j : Fin t) (v : V) {g : E}
    (h : R.historyOpt.spoke c j v = some g) : incident G v g :=
  cumSpoke_incident (G := G) (by simpa using h)

/-- **二分在驱动史内**：`pref = find` 与辐条数据给出「门户重合 ∨ `F≤W` 连通」。 -/
theorem dichotomy_driver (R : DriverLite G P E₀ t) {e : E} {c j : Fin t} {W : ℝ}
    (hpref : R.historyOpt.pref e c j = Pref.find)
    (hs : R.historyOpt.spoke c j (G.src e) ≠ none)
    (hd : R.historyOpt.spoke c j (G.dst e) ≠ none)
    (hW₀ : ∀ a : E, R.historyOpt.spoke c j (G.src e) = some a → G.weight a ≤ W)
    (hW₁ : ∀ b : E, R.historyOpt.spoke c j (G.dst e) = some b → G.weight b ≤ W) :
    portalOpt G (R.historyOpt.spoke c j) (G.src e) =
        portalOpt G (R.historyOpt.spoke c j) (G.dst e) ∨
      Conn G (belowLe G (R.historyOpt.forest c j) W) (G.src e) (G.dst e) := by
  have hcons := historyOpt_consistent R e c j
  rw [hcons] at hpref
  exact dichotomy_of_find hpref hs hd hW₀ hW₁

/-- **find 支证书（收敛版）**：`hcert` 的二分与关联性导出，只剩三件论文逐轮事实。 -/
theorem badFor_of_find_driver2 (R : DriverLite G P E₀ t) {e : E}
    (hWle : pEOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) e ≤
      G.weight e)
    (hnot : ¬ supported G R.roundData.F e)
    (hsome : ∀ c j : Fin t, (R.schedOpt e).1 < c →
      R.historyOpt.pref e c j = Pref.find →
      R.historyOpt.spoke c j (G.src e) ≠ none ∧ R.historyOpt.spoke c j (G.dst e) ≠ none)
    (hspokeF : ∀ c j : Fin t, (R.schedOpt e).1 < c →
      R.historyOpt.pref e c j = Pref.find →
      (∀ g : E, R.historyOpt.spoke c j (G.src e) = some g →
        g ∈ R.roundData.F ∧ G.weight g ≤
          pEOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) e) ∧
      (∀ g : E, R.historyOpt.spoke c j (G.dst e) = some g →
        g ∈ R.roundData.F ∧ G.weight g ≤
          pEOpt G (R.historyOpt.spoke (R.schedOpt e).1 (R.schedOpt e).2) e))
    (hforest : ∀ c j : Fin t, (R.schedOpt e).1 < c →
      R.historyOpt.pref e c j = Pref.find → R.historyOpt.forest c j ⊆ R.roundData.F) :
    R.historyOpt.pref e (R.schedOpt e).1 (R.schedOpt e).2 = Pref.find →
      R.historyOpt.badFor e (R.schedOpt e) :=
  badFor_of_find_driver R hWle hnot
    (fun c j hlt hp =>
      ⟨dichotomy_driver R hp (hsome c j hlt hp).1 (hsome c j hlt hp).2
          (fun a ha => ((hspokeF c j hlt hp).1 a ha).2)
          (fun b hb => ((hspokeF c j hlt hp).2 b hb).2),
       fun g hg => ⟨spoke_incident R c j _ hg, (hspokeF c j hlt hp).1 g hg⟩,
       fun g hg => ⟨spoke_incident R c j _ hg, (hspokeF c j hlt hp).2 g hg⟩,
       hforest c j hlt hp⟩)

/-- **`hbad` 的 find 支表面（收敛版）**。 -/
theorem blockBatch_badFor_SB_find2 (R : DriverLite G P E₀ t) (h0 : 0 < t)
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
    (hsome : ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      (blockBatch R).historyOpt.spoke c j (G.src e) ≠ none ∧
        (blockBatch R).historyOpt.spoke c j (G.dst e) ≠ none)
    (hspokeF : ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      (∀ g : E, (blockBatch R).historyOpt.spoke c j (G.src e) = some g →
        g ∈ (blockBatch R).roundData.F ∧
          G.weight g ≤ pEOpt G ((blockBatch R).historyOpt.spoke
            ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e) ∧
      (∀ g : E, (blockBatch R).historyOpt.spoke c j (G.dst e) = some g →
        g ∈ (blockBatch R).roundData.F ∧
          G.weight g ≤ pEOpt G ((blockBatch R).historyOpt.spoke
            ((blockBatch R).schedOpt e).1 ((blockBatch R).schedOpt e).2) e))
    (hforest : ∀ e ∈ E₀, ∀ c j : Fin t, ((blockBatch R).schedOpt e).1 < c →
      (blockBatch R).historyOpt.pref e c j = Pref.find →
      (blockBatch R).historyOpt.forest c j ⊆ (blockBatch R).roundData.F) :
    ∀ e ∈ E₀, ¬ supported G (blockBatch R).roundData.F e →
      (blockBatch R).historyOpt.badFor e ((blockBatch R).schedOpt e) :=
  blockBatch_badFor_SB_next R h0 F₁ hnext S es hmsf hSB hlift hliftmem
    (fun e he hnot hp => badFor_of_find_driver2 (blockBatch R) (hWle e he) hnot
      (hsome e he) (hspokeF e he) (hforest e he) hp)

end DriverLite

namespace DriverLite

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-- **Theorem 4.1（find 支证书收敛版）**：`hcert` 只剩 `hsome`／`hspokeF`／`hforest`
三件论文逐轮事实。 -/
theorem theorem_4_1_driver_ownP_blockFind2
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
    (hsome : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ c j : Fin (tOf P E₀),
      ((blockBatch (DL P E₀)).schedOpt e).1 < c →
      (blockBatch (DL P E₀)).historyOpt.pref e c j = Pref.find →
      (blockBatch (DL P E₀)).historyOpt.spoke c j (G.src e) ≠ none ∧
        (blockBatch (DL P E₀)).historyOpt.spoke c j (G.dst e) ≠ none)
    (hspokeF : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ c j : Fin (tOf P E₀),
      ((blockBatch (DL P E₀)).schedOpt e).1 < c →
      (blockBatch (DL P E₀)).historyOpt.pref e c j = Pref.find →
      (∀ g : E, (blockBatch (DL P E₀)).historyOpt.spoke c j (G.src e) = some g →
        g ∈ (blockBatch (DL P E₀)).roundData.F ∧
          G.weight g ≤ pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
            ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e) ∧
      (∀ g : E, (blockBatch (DL P E₀)).historyOpt.spoke c j (G.dst e) = some g →
        g ∈ (blockBatch (DL P E₀)).roundData.F ∧
          G.weight g ≤ pEOpt G ((blockBatch (DL P E₀)).historyOpt.spoke
            ((blockBatch (DL P E₀)).schedOpt e).1 ((blockBatch (DL P E₀)).schedOpt e).2) e))
    (hforest : ∀ (P : Finset V) (E₀ : Finset E) (e : E), e ∈ E₀ → ∀ c j : Fin (tOf P E₀),
      ((blockBatch (DL P E₀)).schedOpt e).1 < c →
      (blockBatch (DL P E₀)).historyOpt.pref e c j = Pref.find →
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
    (fun P E₀ => blockBatch_badFor_SB_find2 (DL P E₀)
      (lt_of_lt_of_le (by norm_num) (htOf P E₀)) (F₁ P E₀) (hnext P E₀)
      (S P E₀) (es P E₀) (hmsf P E₀) (hSB P E₀) (hlift P E₀) (hliftmem P E₀)
      (hWle P E₀) (hsome P E₀) (hspokeF P E₀) (hforest P E₀))
    htOf KB hγ128 hj hnP htd kn

end LeafDriver

end DriverLite

end DLMST
