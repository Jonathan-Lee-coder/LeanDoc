import DLMST.S4AdmPresGap

/-!
# 第四百九十七批：按层索引的递归——层级计数推导的结构层

第四百九十四批把 `hdisp` 从「论文的两条层级计数」推出，但那两条计数本身仍是输入。
第四百八十七批机检了「实例自身的 `tOf` 等式版」不可满足：同一实例在母根的深度 1 与自身根的
深度 0 上要求两个不同的 `tOf`。**根因是模型索引**：`Strategy` 只按实例 `(P, E₀)` 索引，
而论文的算法按**层**索引——第 `d` 层的每个调用都以 `t_d = γ(d+1)³` 轮运行，与实例在别处出现
的深度无关。本批给出按层索引的结构层：

* `StrategyL`——`(d : ℕ) → (P) → (E₀) → Sigma N, CallOut G (Fin N)`，附带 `Wf`／`Strict`／`Leaf`
  的逐层版本（`d` 全称量化）；
* `Level.nextL`／`Level.subchainL`——从实例 `(P, E₀)` 在**全局层 `d0`** 出发的子树各级：
  第 `k` 级用 `SL (d0 + k)`；
* `Step.subchainL_step`——每一对相邻级是一个递归步（`Step.ofCalls`，对调用族无策略假设）；
* `LevelChain` 的两个收缩引理（`verts`／`edges`）已对任意 `L : ℕ → Level` 成立，
  故本批只补 `subchainL` 版的根值与次层边等式 `subchainL_edges_succ`。

**诚实边界**：①本批只给结构层，计数推导（把 `herrU`／`hrounds` 从 `EvidenceOn`／`KidBound`
推出）在下一批；②`subchainL` 与第四百九十四批的平坦 `Level.chain` 不同——平坦链无法表达
「同一实例在不同深度用不同 `t`」，这正是 487 批空真的来源；两者在端点上不互相蕴含；
③`StrategyL.Wf` 是逐层全称，非全局打包；④义务 4 不动。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 1. 按层索引的策略 -/

/-- **按层索引的策略**：第 `d` 层对每个实例给出的调用（论文的 `t_d = γ(d+1)³` 轮由层号决定，
不由实例决定）。 -/
abbrev StrategyL (G : WGraph V E) : Type _ :=
  (d : ℕ) → (P : Finset V) → (E₀ : Finset E) → Sigma fun N : ℕ => CallOut G (Fin N)

namespace StrategyL

/-- 每一层的调用都回答它被告知的实例。 -/
def Wf (SL : StrategyL G) : Prop :=
  ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), (SL d P E₀).2.P = P ∧ (SL d P E₀).2.E₀ = E₀

/-- **逐层严格下降**：每个非空实例的孩子边数严格更少（与层号无关）。 -/
def Strict (SL : StrategyL G) : Prop :=
  ∀ (d : ℕ) (P : Finset V) (E₀ : Finset E), E₀.Nonempty →
    ∀ i, ((SL d P E₀).2.kidE i).card < E₀.card

/-- **逐层叶条件**：每层的空实例无孩子。 -/
def Leaf (SL : StrategyL G) : Prop :=
  ∀ (d : ℕ) (P : Finset V), (SL d P ∅).1 = 0

end StrategyL

/-! ## 2. 按层索引的链 -/

namespace Level

/-- 第 `d` 层的孩子级（按层索引版 `Level.next`）。 -/
noncomputable def nextL (A : Level V E) (SL : StrategyL G) (hSL : StrategyL.Wf SL) (d : ℕ) :
    Level V E :=
  allChildren A (fun a => SL d a.val.1 a.val.2) (fun a => (hSL d a.val.1 a.val.2).2)

/-- **从 `(P, E₀)` 在全局层 `d0` 出发的子树各级**：第 `k` 级是深度 `d0 + k` 上的调用级。
平坦的 `Level.chain` 无法表达「同一实例在不同深度用不同调用」，这是按层索引的要点。 -/
noncomputable def subchainL (SL : StrategyL G) (hSL : StrategyL.Wf SL) (d0 : ℕ)
    (P : Finset V) (E₀ : Finset E) : ℕ → Level V E
  | 0 => root P E₀
  | k + 1 => (subchainL SL hSL d0 P E₀ k).nextL SL hSL (d0 + k)

/-- 第 0 级就是根实例。 -/
theorem subchainL_zero (SL : StrategyL G) (hSL : StrategyL.Wf SL) (d0 : ℕ)
    (P : Finset V) (E₀ : Finset E) :
    subchainL SL hSL d0 P E₀ 0 = root P E₀ := rfl

end Level

namespace Step

/-- **每对相邻级都是一个递归步**（按层索引版 `Step.next`）：`Step.ofCalls` 对任意调用族成立，
不需要全局策略。 -/
theorem subchainL_step (SL : StrategyL G) (hSL : StrategyL.Wf SL) (d0 : ℕ)
    (P : Finset V) (E₀ : Finset E) :
    ∀ k, Step (Level.subchainL SL hSL d0 P E₀ k)
      (Level.subchainL SL hSL d0 P E₀ (k + 1)) :=
  fun k => Step.ofCalls _
    (fun a => SL (d0 + k) a.val.1 a.val.2)
    (fun a => (hSL (d0 + k) a.val.1 a.val.2).1)
    (fun a => (hSL (d0 + k) a.val.1 a.val.2).2)

end Step

namespace LevelChain

/-- 按层索引链的根顶点总数。 -/
theorem subchainL_verts (SL : StrategyL G) (hSL : StrategyL.Wf SL) (d0 : ℕ)
    (P : Finset V) (E₀ : Finset E) :
    (Level.subchainL SL hSL d0 P E₀ 0).verts = P.card := rfl

/-- 按层索引链的根边总数。 -/
theorem subchainL_edges (SL : StrategyL G) (hSL : StrategyL.Wf SL) (d0 : ℕ)
    (P : Finset V) (E₀ : Finset E) :
    (Level.subchainL SL hSL d0 P E₀ 0).edges = E₀.card := rfl

/-- **按层索引链的次层边等式**：第 `k+1` 级的边总数等于第 `k` 级各调用孩子边数之和
（`chain_edges_succ` 的按层索引版）。 -/
theorem subchainL_edges_succ (SL : StrategyL G) (hSL : StrategyL.Wf SL) (d0 : ℕ)
    (P : Finset V) (E₀ : Finset E) (k : ℕ) :
    (Level.subchainL SL hSL d0 P E₀ (k + 1)).edges =
      ∑ a ∈ (Level.subchainL SL hSL d0 P E₀ k).insts,
        ∑ i, ((SL (d0 + k) a.1 a.2).2.kidE i).card := by
  classical
  set A := Level.subchainL SL hSL d0 P E₀ k
  have hunion : (Level.subchainL SL hSL d0 P E₀ (k + 1)).insts.biUnion (·.2) =
      A.insts.attach.biUnion
        (fun a => Finset.univ.biUnion (fun i => ((SL (d0 + k) a.val.1 a.val.2).2.kidE i))) := by
    simp only [Level.subchainL, Level.nextL, Level.allChildren, Finset.biUnion_biUnion,
      Finset.image_biUnion]
    rfl
  have hstep : (Level.subchainL SL hSL d0 P E₀ (k + 1)).edges =
      ((Level.subchainL SL hSL d0 P E₀ (k + 1)).insts.biUnion (·.2)).card := by
    rw [Level.edges]
    exact (Finset.card_biUnion (fun a ha b hb hab =>
      (Level.subchainL SL hSL d0 P E₀ (k + 1)).edisj a ha b hb hab)).symm
  have houter : ∀ a ∈ A.insts.attach, ∀ b ∈ A.insts.attach, a ≠ b →
      Disjoint (Finset.univ.biUnion (fun i => ((SL (d0 + k) a.val.1 a.val.2).2.kidE i)))
        (Finset.univ.biUnion (fun i => ((SL (d0 + k) b.val.1 b.val.2).2.kidE i))) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr (fun e hea heb => ?_)
    obtain ⟨i, -, hei⟩ := Finset.mem_biUnion.mp hea
    obtain ⟨j, -, hej⟩ := Finset.mem_biUnion.mp heb
    have h1 : e ∈ a.val.2 :=
      (hSL (d0 + k) a.val.1 a.val.2).2 ▸ ((SL (d0 + k) a.val.1 a.val.2).2.hkidE i hei)
    have h2 : e ∈ b.val.2 :=
      (hSL (d0 + k) b.val.1 b.val.2).2 ▸ ((SL (d0 + k) b.val.1 b.val.2).2.hkidE j hej)
    exact (Finset.disjoint_left.mp (A.edisj a.val a.property b.val b.property
      (fun h => hab (Subtype.ext h)))) h1 h2
  rw [hstep, hunion, Finset.card_biUnion houter]
  have hconv : (∑ u ∈ A.insts.attach,
        (Finset.univ.biUnion (fun i => ((SL (d0 + k) u.val.1 u.val.2).2.kidE i))).card)
      = ∑ a ∈ A.insts,
        (Finset.univ.biUnion (fun i => ((SL (d0 + k) a.1 a.2).2.kidE i))).card :=
    Finset.sum_attach (s := A.insts)
      (f := fun a : Inst V E =>
        (Finset.univ.biUnion (fun i => ((SL (d0 + k) a.1 a.2).2.kidE i))).card)
  rw [hconv]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact Finset.card_biUnion (fun i _ j _ hij => (SL (d0 + k) a.1 a.2).2.hkidEdisj i j hij)

/-- **按层索引链的层间边收缩**：在 `Strict` 下每个孩子的边数严格更少，故第 `k` 级的每个实例
至多 `|E₀| - k` 条边（`chain_edges_le_card` 的按层索引版）。 -/
theorem subchainL_edges_le_card (SL : StrategyL G) (hSL : StrategyL.Wf SL)
    (hstr : StrategyL.Strict SL) (d0 : ℕ) (P : Finset V) (E₀ : Finset E) (k : ℕ) :
    ∀ b ∈ (Level.subchainL SL hSL d0 P E₀ k).insts, b.2.card ≤ E₀.card - k := by
  induction k with
  | zero =>
      intro b hb
      simp only [Level.subchainL, Level.root, Finset.mem_singleton] at hb
      rw [hb]
      simp
  | succ k ih =>
      intro b hb
      show b.2.card ≤ E₀.card - (k + 1)
      simp only [Level.subchainL, Level.nextL, Level.allChildren] at hb
      obtain ⟨a, -, hb'⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨i, -, hbval⟩ := Finset.mem_image.mp hb'
      have ha := ih a.val a.property
      have hsub : (SL (d0 + k) a.val.1 a.val.2).2.kidE i ⊆ a.val.2 :=
        Finset.Subset.trans ((SL (d0 + k) a.val.1 a.val.2).2.hkidE i)
          (hSL (d0 + k) a.val.1 a.val.2).2.le
      have hgoal : ((SL (d0 + k) a.val.1 a.val.2).2.kidE i).card ≤ E₀.card - (k + 1) := by
        by_cases hne : a.val.2.Nonempty
        · have hlt : ((SL (d0 + k) a.val.1 a.val.2).2.kidE i).card < a.val.2.card :=
            hstr (d0 + k) a.val.1 a.val.2 hne i
          omega
        · have hnk : ¬ ((SL (d0 + k) a.val.1 a.val.2).2.kidE i).Nonempty := fun h =>
            hne ⟨_, hsub h.choose_spec⟩
          rw [Finset.not_nonempty_iff_eq_empty.mp hnk]
          simp
      rw [← hbval]
      exact hgoal

end LevelChain

end DLMST
