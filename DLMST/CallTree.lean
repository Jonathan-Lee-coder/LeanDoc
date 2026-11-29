import DLMST.StepChild

/-!
# 第 307 批：T3——调用树骨架（良基、深度界、代价合成、逐节点坏轮装配）

第 124–133／209／244–245 批把「每边一份孩子证书 ⟹ 逐边坏轮」做到了数据层；
孩子证书（子实例 MSF、门户阈值连通、辐条界）仍是**前提**。本批给出承载这些证书的
**调用树**对象与三条结构性定理：

* `CallTree`：每个节点带一次调用 `(P, E₀, R)`、孩子返回 `F₁ : E → Finset E`、
  逐边孩子证书 `ChildCerts`，以及孩子调用列表。
* `WF`（孩子的实例严格变小）⟹ **深度 ≤ |E₀| + 1**（`WF.height_le`）：规模递降
  是停机度量（与第 299 批 `branchB_card_lt`、`BranchRec.child_shrink_of_counts` 同源）。
* `Half`（每节点的孩子规模总和 ≤ `|E₀|/2`）与每调用代价 `≤ c|E₀|` ⟹
  **树总代价 ≤ 2c|E₀|**（`Half.total_le`）——把 §4 的分支递推在树上直接做掉。
* `AllBadFor`：每个节点的逐边坏轮由该节点自己的孩子证书给出（`allBadFor`，结构归纳，
  无条件成立）——即「证书树」上每一层都不需要外加坏轮假设。

**边界（诚实）**：孩子证书里的 `hmsf`／`hT`／`hconn`／`hspokeW` 仍由节点携带，
**不是**从孩子的运行结果推出来的；「子调用返回 MSF／门户连通」的产出过程属 B1 其余
（约 300–500 行）。`Half` 的数值来源是 §3.6（`BranchRec` 已在策略层证明），本批只把它
当作树的形状条件。`hproj` 仍是算法义务（B8）；B2 不变。
-/

namespace DLMST
open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
  [LinearOrder E] {G : WGraph V E}

/-- 调用树：一次调用 + 它的孩子返回 `F₁` + 逐边孩子证书 + 孩子调用列表。 -/
inductive CallTree (G : WGraph V E) : Type _ where
  | node (t : ℕ) (P : Finset V) (E₀ : Finset E) (R : DriverCall G P E₀ t)
      (F₁ : E → Finset E)
      (certs : ChildCerts G R.history R.roundData.F F₁ E₀ R.sched)
      (kids : List (CallTree G)) : CallTree G

namespace CallTree

/-- 节点实例的边数。 -/
def Ecard : CallTree G → ℕ
  | node _ _ E₀ _ _ _ _ => E₀.card

/-- 节点的孩子列表。 -/
def kids : CallTree G → List (CallTree G)
  | node _ _ _ _ _ _ ks => ks

/-- 树高。 -/
def height : CallTree G → ℕ
  | node _ _ _ _ _ _ ks => 1 + ks.foldr (fun k acc => max k.height acc) 0

/-- 良基形状：每个孩子的实例严格更小。 -/
def WF : CallTree G → Prop
  | node _ _ E₀ _ _ _ ks => ∀ k ∈ ks, WF k ∧ k.Ecard < E₀.card

/-- 分支形状：每个节点的孩子规模总和 ≤ `|E₀|/2`。 -/
def Half : CallTree G → Prop
  | node _ _ E₀ _ _ _ ks =>
      ((ks.map Ecard).sum : ℝ) ≤ (E₀.card : ℝ) / 2 ∧ ∀ k ∈ ks, Half k

/-- 树的总计数代价：节点代价 ＋ 孩子子树代价。 -/
noncomputable def totalCost (f : Finset V → Finset E → ℝ) : CallTree G → ℝ
  | node _ P E₀ _ _ _ ks => f P E₀ + (ks.map (totalCost f)).sum

/-- 每个节点的逐边坏轮结论（孩子证书给定即成立）。 -/
def AllBadFor : CallTree G → Prop
  | node _ _ E₀ R _ _ ks =>
      (∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.history.badFor e (R.sched e)) ∧
        ∀ k ∈ ks, AllBadFor k

/-- **深度由规模递降界定**：孩子严格变小 ⟹ 树高 ≤ `|E₀| + 1`。 -/
theorem WF.height_le : ∀ x : CallTree G, x.WF → x.height ≤ x.Ecard + 1
  | node _ _ E₀ _ _ _ ks, h => by
    rw [WF] at h
    have hfold : ∀ l : List (CallTree G), (∀ k ∈ l, k.height ≤ E₀.card) →
        l.foldr (fun k acc => max k.height acc) 0 ≤ E₀.card := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
          intro hl
          rw [List.foldr_cons]
          have ha : a.height ≤ E₀.card := hl a (List.mem_cons_self)
          have hl' : ∀ k ∈ l, k.height ≤ E₀.card :=
            fun k hk => hl k (List.mem_cons_of_mem a hk)
          have ih' := ih hl'
          omega
    have hk : ∀ k ∈ ks, k.height ≤ E₀.card := by
      intro k hk
      have h1 := (h k hk).1.height_le
      have h2 := (h k hk).2
      omega
    rw [height, Ecard]
    have := hfold ks hk
    omega

/-- 孩子代价总和 ≤ 孩子规模总和的 `2c` 倍。 -/
theorem map_totalCost_sum_le (f : Finset V → Finset E → ℝ) {c : ℝ} :
    ∀ (l : List (CallTree G)),
      (∀ k ∈ l, totalCost f k ≤ 2 * c * (k.Ecard : ℝ)) →
      (l.map (totalCost f)).sum ≤ 2 * c * ((l.map Ecard).sum : ℝ) := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
      intro hl
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      have ha : totalCost f a ≤ 2 * c * (a.Ecard : ℝ) := hl a (List.mem_cons_self)
      have hl' : ∀ k ∈ l, totalCost f k ≤ 2 * c * (k.Ecard : ℝ) :=
        fun k hk => hl k (List.mem_cons_of_mem a hk)
      have ih' := ih hl'
      have hcast : ((a.Ecard : ℝ) + ((l.map Ecard).sum : ℝ)) =
          ((a.Ecard + (l.map Ecard).sum : ℕ) : ℝ) := by push_cast; ring
      rw [← hcast]
      linarith

/-- **代价合成**：每调用 `≤ c|E₀|` 且孩子规模总和 `≤ |E₀|/2` ⟹ 树总代价 `≤ 2c|E₀|`。 -/
theorem Half.total_le (f : Finset V → Finset E → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ (P : Finset V) (E₀ : Finset E), f P E₀ ≤ c * (E₀.card : ℝ)) :
    ∀ x : CallTree G, x.Half → x.totalCost f ≤ 2 * c * (x.Ecard : ℝ)
  | node _ P E₀ _ _ _ ks, h => by
    rw [Half] at h
    obtain ⟨hsum, hkid⟩ := h
    have hkids : ∀ k ∈ ks, totalCost f k ≤ 2 * c * (k.Ecard : ℝ) :=
      fun k hk => Half.total_le f hc hf k (hkid k hk)
    have hkidle := map_totalCost_sum_le f ks hkids
    have hstep : 2 * c * ((ks.map Ecard).sum : ℝ) ≤ 2 * c * ((E₀.card : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have hf' := hf P E₀
    rw [totalCost, Ecard]
    linarith

/-- 单节点坏轮：由该节点携带的孩子证书直接给出。 -/
theorem node_badFor (t : ℕ) (P : Finset V) (E₀ : Finset E) (R : DriverCall G P E₀ t)
    (F₁ : E → Finset E) (certs : ChildCerts G R.history R.roundData.F F₁ E₀ R.sched)
    (_ks : List (CallTree G)) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.history.badFor e (R.sched e) :=
  DriverCall.badFor_of_childCerts R certs

/-- **证书树上每一层都不需外加坏轮假设**：结构归纳。 -/
theorem allBadFor : ∀ x : CallTree G, x.AllBadFor
  | node _ _ E₀ R F₁ certs ks => by
    rw [AllBadFor]
    exact ⟨node_badFor _ _ E₀ R F₁ certs ks, fun k _ => allBadFor k⟩

end CallTree

end DLMST