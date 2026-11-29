import DLMST.DriverGeneral

/-!
# 第一百三十五批：子返回的一般存在性（项目 ③）

第 133／134 批把 `StepData` 的两项子实例字段 `hmsf`／`hlift` 在具体见证上落实（`S = F₁` 与
`S = F ∪ B ⊋ F₁`），但都只是**实例**。本文件回答一般性问题「子返回是否必然存在」，把答案拆成两条
机检定理与一条机检障碍：

* **`exists_isMSFOf`**（`hmsf` 侧的一般存在）：对**任意**边集 `S`，`G[S]` 上存在最小生成森林。
  构造与 `Path.lean` 的 `msf_exists` 同构：先用 `exists_spanningForestOf` 得一个生成森林，
  再在「`S` 的所有生成森林」这个有限族上取 `wsum` 最小元（`Set.exists_min_image`）。
  并给出与全图版本的耦合：`isSpanningForestOf_univ`／`isMSFOf_univ` 说明
  `IsMSFOf G univ T ↔ IsMSF T`，于是 `msfOf_exists_univ` 是 `msf_exists` 的 `S = univ` 重述。
* **`LiftsLe.of_path`**（`hlift` 侧的一般存在）：把图中一条**显式走道** `Path G a fes b` 逐边提升成
  `LiftsLe`——每条走道边的两端 `aᵢ, aᵢ₊₁` 的辐条就是提升步的端点，前提只是「走道边在 `S` 内、不重于
  `θ`」以及「所有辐条在 `S` 内、不重于 `θ`」。`LiftsLe.of_conn` 是它的 `Conn` 版本（经 `path_of_conn`），
  于是**只要子实例在阈值 `θ` 上连通两个端口，返回路径就存在**（`LiftsLe.exists_of_conn`）。
  `LiftsLe.conn` 给出反向：任何提升路径都经 `LiftsLe.walk` 化成阈值集合上的连通性，故两条合起来是
  **返回存在 ⟺ 端口在阈值上连通**。这正是论文 Claim 3.6 里「子递归支持投影边 ⟺ 返回后连通」，
  而不必把子实例重建为第二张图。
* **`LiftsLe.append`**（走道的拼接）与 **`LiftsLe.mono`**（`S`、`θ` 的单调性）：两段提升路径可接成一段，
  且把 `S` 放大、把阈值抬高不会破坏提升。
* **障碍**：`LiftsLe.eq_nil_of_empty`——`S = ∅` 时唯一的提升是空路径（`q = r`、`es = []`）。
  因此「子返回必然存在」不能是无条件的：它的唯一内容就是**子实例在阈值上的连通性**。

边界（记账）：本文件证明的是「连通 ⟹ 返回存在」，**没有**证明论文递归本身保证该连通性（那是
§3.2–§3.3 的调度与批次内容，B1／B7 的接口错位不变）；`LiftsLe` 仍是「从父方读出」的提升路径，
不是子调用返回的森林本体。
-/

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : WGraph V E}
  [LinearOrder E]

/-! ## 提升路径的代数 -/

/-- **两段提升路径可拼接**：使第一段的终点成为第二段的起点，边表取拼接。 -/
theorem LiftsLe.append {S : Finset E} {θ : ℝ} {σ : V → E} {q r r' : V} {ls ls' : List E}
    (h1 : LiftsLe G σ S θ q ls r) (h2 : LiftsLe G σ S θ r ls' r') :
    LiftsLe G σ S θ q (ls ++ ls') r' := by
  induction h1 with
  | nil => simpa using h2
  | @step q p r a b f es hportal hS hw rest ih =>
      exact LiftsLe.step hportal hS hw (ih h2)

/-- **放大 `S`、抬高阈值不破坏提升。** -/
theorem LiftsLe.mono {S S' : Finset E} {θ θ' : ℝ} {σ : V → E} {q r : V} {ls : List E}
    (h : LiftsLe G σ S θ q ls r) (hS : S ⊆ S') (hθ : θ ≤ θ') :
    LiftsLe G σ S' θ' q ls r := by
  induction h with
  | nil => exact LiftsLe.nil
  | @step q p r a b f es hportal hSm hw rest ih =>
      exact LiftsLe.step hportal ⟨hS hSm.1, hS hSm.2.1, hS hSm.2.2⟩
        ⟨le_trans hw.1 hθ, le_trans hw.2.1 hθ, le_trans hw.2.2 hθ⟩ ih

/-! ## 从显式走道 / 连通性造出提升路径 -/

/-- **走道提升**（Claim 3.6 的「读回」半边）。一条从 `a` 到 `b` 的显式走道 `Path G a fes b`，
若走道边都在 `S` 内且不重于 `θ`，所有辐条也在 `S` 内且不重于 `θ`，则 `fes` 就是端口
`portal a → portal b` 的一条提升路径：走道第 `i` 条边 `f` 的两端就是提升步的两个顶点。 -/
theorem LiftsLe.of_path {S : Finset E} {θ : ℝ} {σ : V → E} {a b : V} {fes : List E}
    (p : Path G a fes b) (hS : ∀ f ∈ fes, f ∈ S) (hw : ∀ f ∈ fes, G.weight f ≤ θ)
    (hσS : ∀ x, σ x ∈ S) (hσθ : ∀ x, G.weight (σ x) ≤ θ) :
    LiftsLe G σ S θ (portal G σ a) fes (portal G σ b) := by
  induction p with
  | nil => exact LiftsLe.nil
  | @fwd u v w es e hs hd rest ih =>
      refine LiftsLe.step (q := portal G σ u) (p := portal G σ v) (r := portal G σ w)
        (a := u) (b := v) (f := e) (es := es) ⟨rfl, rfl, Or.inl ⟨hs, hd⟩⟩
        ⟨hS e (List.mem_cons_self), hσS u, hσS v⟩
        ⟨hw e (List.mem_cons_self), hσθ u, hσθ v⟩ ?_
      exact ih (fun f hf => hS f (List.mem_cons_of_mem e hf))
        (fun f hf => hw f (List.mem_cons_of_mem e hf))
  | @bwd u v w es e hd hs rest ih =>
      refine LiftsLe.step (q := portal G σ u) (p := portal G σ v) (r := portal G σ w)
        (a := u) (b := v) (f := e) (es := es) ⟨rfl, rfl, Or.inr ⟨hs, hd⟩⟩
        ⟨hS e (List.mem_cons_self), hσS u, hσS v⟩
        ⟨hw e (List.mem_cons_self), hσθ u, hσθ v⟩ ?_
      exact ih (fun f hf => hS f (List.mem_cons_of_mem e hf))
        (fun f hf => hw f (List.mem_cons_of_mem e hf))

/-- **连通性提升**：子实例在阈值 `θ` 上把 `u` 与 `v` 连通（用 `S.filter (· ≤ θ)` 表达），则存在一条
从 `portal u` 到 `portal v` 的提升路径。这是「子返回必然存在」的精确一般形式：返回的唯一前提是
**子实例在阈值上的连通性**。 -/
theorem LiftsLe.exists_of_conn {S : Finset E} {θ : ℝ} {σ : V → E} {u v : V}
    (h : Conn G (S.filter fun e => G.weight e ≤ θ) u v)
    (hσS : ∀ x, σ x ∈ S) (hσθ : ∀ x, G.weight (σ x) ≤ θ) :
    ∃ es : List E, LiftsLe G σ S θ (portal G σ u) es (portal G σ v) := by
  obtain ⟨fes, p, hmem⟩ := path_of_conn h
  exact ⟨fes, LiftsLe.of_path p
    (fun f hf => (Finset.mem_filter.mp (hmem f hf)).1)
    (fun f hf => (Finset.mem_filter.mp (hmem f hf)).2) hσS hσθ⟩

/-- **必要性**：任何提升路径都给出阈值集合上的一条走道（`LiftsLe.walk`），因而是 `S.filter (· ≤ θ)`
上的连通性。与 `LiftsLe.exists_of_conn` 合起来：**返回路径存在 ⟺ 子实例在阈值上连通两个端口**。 -/
theorem LiftsLe.conn {S : Finset E} {θ : ℝ} {σ : V → E} {q r : V} {es : List E}
    (h : LiftsLe G σ S θ q es r) (hsp : ∀ x, incident G x (σ x)) :
    Conn G (S.filter fun e => G.weight e ≤ θ) q r := by
  obtain ⟨gs, p, hmem⟩ := h.walk hsp
  exact conn_of_path p (fun g hg => Finset.mem_filter.mpr (hmem g hg))

/-- **障碍**：`S = ∅` 时唯一的提升是空路径。因此「子返回必然存在」不能无条件成立。 -/
theorem LiftsLe.eq_nil_of_empty {θ : ℝ} {σ : V → E} {q r : V} {es : List E}
    (h : LiftsLe G σ ∅ θ q es r) : q = r ∧ es = [] := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | step hportal hS hw rest => exact absurd hS.1 (by simp)

/-! ## 子实例 MSF 的一般存在 -/

/-- **`G[S]` 的最小生成森林必然存在**：与 `msf_exists` 同构——先取一个生成森林，再在有限的
生成森林族上最小化 `wsum`。 -/
theorem exists_isMSFOf (S : Finset E) : ∃ T, IsMSFOf G S T := by
  classical
  obtain ⟨T₀, hT₀⟩ := exists_spanningForestOf (G := G) S
  obtain ⟨T, hTmem, hTmin⟩ :=
    Set.exists_min_image {T' : Finset E | IsSpanningForestOf G S T'}
      (wsum G) (Set.Finite.subset Set.finite_univ (Set.subset_univ _)) ⟨T₀, hT₀⟩
  exact ⟨T, hTmem, fun T' hT' => hTmin T' hT'⟩

/-- `S = univ` 时 `IsSpanningForestOf` 与全图版本的 `IsSpanningForest` 相同。 -/
theorem isSpanningForestOf_univ {T : Finset E} :
    IsSpanningForestOf G Finset.univ T ↔ IsSpanningForest G T := by
  constructor
  · rintro ⟨hf, -, hsp⟩
    exact ⟨hf, fun e hne => hsp e (Finset.mem_univ e) hne⟩
  · rintro ⟨hf, hsp⟩
    exact ⟨hf, Finset.subset_univ T, fun e _ hne => hsp e hne⟩

/-- `S = univ` 时 `IsMSFOf` 与全图版本的 `IsMSF` 相同（耦合检查）。 -/
theorem isMSFOf_univ {T : Finset E} : IsMSFOf G Finset.univ T ↔ IsMSF G T := by
  unfold IsMSFOf IsMSF
  constructor
  · rintro ⟨hsp, hmin⟩
    exact ⟨isSpanningForestOf_univ.mp hsp,
      fun T' hT' => hmin T' (isSpanningForestOf_univ.mpr hT')⟩
  · rintro ⟨hsp, hmin⟩
    exact ⟨isSpanningForestOf_univ.mpr hsp,
      fun T' hT' => hmin T' (isSpanningForestOf_univ.mp hT')⟩

/-- `msf_exists` 的 `S = univ` 重述：全图的最小生成森林也是 `IsMSFOf`。 -/
theorem msfOf_exists_univ : ∃ T, IsMSFOf G Finset.univ T :=
  msf_exists.imp fun _ h => isMSFOf_univ.mpr h

/-! ## 见证图上的非空性 -/

namespace GeneralReturn

open DriverGeneral

/-- 在第 134 批的见证图上（`S = univ`、阈值 200、端口 `2 → 3`），走道提升给出**具体**的返回路径：
边 0（2–3，权 1）一步到底。 -/
theorem return_exists_G :
    ∃ es : List (Fin 7),
      LiftsLe DriverGeneral.GG DriverGeneral.σGG Finset.univ (200 : ℝ)
        (portal DriverGeneral.GG DriverGeneral.σGG 2) es
        (portal DriverGeneral.GG DriverGeneral.σGG 3) := by
  have hconn : Conn DriverGeneral.GG
      ((Finset.univ : Finset (Fin 7)).filter
        fun e => DriverGeneral.GG.weight e ≤ 200) 2 3 := by
    rw [← DriverGeneral.src_zero, ← DriverGeneral.dst_zero]
    exact Conn.step 0 (by norm_num [DriverGeneral.w_zero])
  refine LiftsLe.exists_of_conn hconn ?_ ?_
  · intro x
    exact Finset.mem_univ (DriverGeneral.σGG x)
  · intro x
    fin_cases x <;>
      simp [DriverGeneral.σGG, DriverGeneral.w_four, DriverGeneral.w_five,
        DriverGeneral.w_six] <;> norm_num

/-- 一般存在性在同一见证图上非空：`G[{0,1,3,4,5,6}]` 的最小生成森林存在（不必给出具体值）。 -/
theorem msf_exists_G :
    ∃ T : Finset (Fin 7), IsMSFOf DriverGeneral.GG {0, 1, 3, 4, 5, 6} T :=
  exists_isMSFOf _

/-- 空集障碍在见证意义上的特例：不存在从端口 2 到端口 1 的非空提升（`S = ∅`）。 -/
theorem no_lift_from_empty {es : List (Fin 7)} {θ : ℝ}
    (h : LiftsLe DriverGeneral.GG DriverGeneral.σGG ∅ θ
      (portal DriverGeneral.GG DriverGeneral.σGG 2) es
      (portal DriverGeneral.GG DriverGeneral.σGG 0)) : False := by
  obtain ⟨hqr, hes⟩ := LiftsLe.eq_nil_of_empty h
  rw [DriverGeneral.portal_2, DriverGeneral.portal_0] at hqr
  exact absurd hqr (by decide)

end GeneralReturn

end DLMST