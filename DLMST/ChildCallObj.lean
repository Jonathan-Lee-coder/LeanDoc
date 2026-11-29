import DLMST.CallTree
import DLMST.StepPReturn

/-!
# 第 315 批：B1(i) 子调用对象——`KidAnswer` 与证书组装

`ChildCerts`（第 124 批）的字段分三类：

1. **历史事实**（`hcons`／`hproj`／`hfroz`／`hret`）——父历史自己的性质；
2. **派发包含**（`hsub : F₁ e ⊆ F`）——父方对派发的检查；
3. **子调用返回**（`S`／`F₁`／`hmsf`／`hspoke`／`hσS`／`T`／`hT`／`hconn`／`hspokeW`）。

本批把第 3 类收成**子调用对象** `KidAnswer`：子实例 `S`、返回森林 `F₁`、`IsMSFOf G S F₁`
（父亲不能再弱化——见 `return_not_determined_by_instance`）、辐条归属 `σS`、门户阈值连通
`conn`、逐 `S` 辐条权界 `spokeW`。`T`／`hT`（门户图的 MSF 与其最小性）**不再是数据**：
由 `exists_isMSFOf` 选择出来（`ofKidAnswers`），因此 `ChildCerts` 的数据被真正削减。

机检结果：

1. **`KidAnswer`**／`ChildCerts.ofKidAnswers`：历史事实 + 每边 `KidAnswer` ⟹ `ChildCerts`
   （`T`／`hT` 由存在性导出，不是假设）；
2. **`DriverCall.childCertsOfAnswers`**：实例化——`hcons` 由 `history_consistent` 导出、
   `hspoke` 由 `history_spoke_incident` 导出，只余 `hproj`／`hfroz`／`hret`／`hsub`；
3. **`DriverCall.badFor_of_kidAnswers`**：逐边坏轮结论直接消费 `KidAnswer`；
4. **`CallTree.nodeOfAnswers`**：调用树节点由 `KidAnswer` 家族构造，`AllBadFor` 在其上成立；
5. **`return_not_determined_by_instance`**：同一子实例 `{0}` 上 `{0}` 是 MSF、`∅` 不是——
   子方必须**产出** MSF 见证，父亲不能从实例推出返回（机检反驳）。

**边界（诚实）**：`KidAnswer` 是子调用的**合同**（子方保证：我的森林是我实例的 MSF，且门户阈值
连通、辐条在实例里、权不超过 `w(e)`）。合同本身的**产出**——子调用在其实例上递归运行并返回
满足合同的 `F₁`——需要递归过程对象与增广史（`hproj` 仍是 B8 的算法义务），尚未写出；
`KidAnswer` 使缺口恰好变成一个「子调用返回其合同」的归纳假设，约 300–500 行。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
  [LinearOrder E] {G : WGraph V E}

/-- **一次子调用的返回合同**（逐边）：子实例 `S`、返回森林 `F₁`、`F₁` 是 `S` 的 MSF、
辐条落在 `S` 里、门户图在阈值 `w(e)` 上连接 `e` 的两端、且 `S` 内每条边两端的辐条不重于
`w(e)`。 -/
structure KidAnswer {t : ℕ} (G : WGraph V E) (H : History V E t) (e : E)
    (p : Fin t × Fin t) where
  S : Finset E
  F₁ : Finset E
  msf : IsMSFOf G S F₁
  σS : ∀ x, H.spoke p.1 p.2 x ∈ S
  conn : Conn (portalGraph G (H.spoke p.1 p.2))
    (S.filter fun f => G.weight f ≤ G.weight e)
    (portal G (H.spoke p.1 p.2) (G.src e)) (portal G (H.spoke p.1 p.2) (G.dst e))
  spokeW : ∀ f ∈ S, G.weight (H.spoke p.1 p.2 (G.src f)) ≤ G.weight e ∧
    G.weight (H.spoke p.1 p.2 (G.dst f)) ≤ G.weight e

namespace ChildCerts

/-- **Assemble `ChildCerts` from per-edge child answers.**  The portal MSF `T` and its optimality
are *derived* (from `exists_isMSFOf`), not assumed — the data are exactly the history facts, the
dispatch containment, and the children's contracts. -/
noncomputable def ofKidAnswers {t : ℕ} {H : History V E t} {F : Finset E} {E₀ : Finset E}
    {sched : E → Fin t × Fin t}
    (K : ∀ e : E, KidAnswer G H e (sched e))
    (hcons : H.Consistent (G := G))
    (hproj : ∀ e, H.pref e (sched e).1 (sched e).2 = Pref.project)
    (hfroz : ∀ e i, H.spoke (sched e).1 i = H.spoke (sched e).1 (sched e).2)
    (hret : ∀ e i, ((sched e).2.val + 1 : ℕ) ≤ i.val →
      (K e).F₁ ⊆ H.forest (sched e).1 i)
    (hsub : ∀ e, (K e).F₁ ⊆ F)
    (hspoke : ∀ e x, incident G x (H.spoke (sched e).1 (sched e).2 x)) :
    ChildCerts G H F (fun e => (K e).F₁) E₀ sched where
  hcons := hcons
  hproj := hproj
  hfroz := hfroz
  hret := hret
  hsub := hsub
  S := fun e => (K e).S
  hmsf := fun e => (K e).msf
  hspoke := hspoke
  hσS := fun e x => (K e).σS x
  T := fun e => Classical.choose
    (exists_isMSFOf (G := portalGraph G (H.spoke (sched e).1 (sched e).2)) (K e).S)
  hT := fun e => Classical.choose_spec
    (exists_isMSFOf (G := portalGraph G (H.spoke (sched e).1 (sched e).2)) (K e).S)
  hconn := fun e _ => (K e).conn
  hspokeW := fun e _ => (K e).spokeW

end ChildCerts

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverCall G P E₀ t)

/-- **Driver-level assembly**: the consistency of the history and spoke incidence are derived from
the driver, so only `hproj`／`hfroz`／`hret`／`hsub` and the children's contracts remain. -/
noncomputable def childCertsOfAnswers
    (K : ∀ e : E, KidAnswer G R.history e (R.sched e))
    (hproj : ∀ e, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hfroz : ∀ e i, R.history.spoke (R.sched e).1 i =
      R.history.spoke (R.sched e).1 (R.sched e).2)
    (hret : ∀ e i, ((R.sched e).2.val + 1 : ℕ) ≤ i.val →
      (K e).F₁ ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e, (K e).F₁ ⊆ R.roundData.F) :
    ChildCerts G R.history R.roundData.F (fun e => (K e).F₁) E₀ R.sched :=
  ChildCerts.ofKidAnswers K R.history_consistent hproj hfroz hret hsub
    (fun e x => R.history_spoke_incident (R.sched e).1 (R.sched e).2 x)

/-- **Per-edge bad rounds from the children's contracts.** -/
theorem badFor_of_kidAnswers
    (K : ∀ e : E, KidAnswer G R.history e (R.sched e))
    (hproj : ∀ e, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hfroz : ∀ e i, R.history.spoke (R.sched e).1 i =
      R.history.spoke (R.sched e).1 (R.sched e).2)
    (hret : ∀ e i, ((R.sched e).2.val + 1 : ℕ) ≤ i.val →
      (K e).F₁ ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e, (K e).F₁ ⊆ R.roundData.F) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.history.badFor e (R.sched e) :=
  badFor_of_childCerts R (R.childCertsOfAnswers K hproj hfroz hret hsub)

end DriverCall

namespace CallTree

/-- **A tree node from the children's contracts**: the node's `ChildCerts` are assembled, not
carried as an extra hypothesis. -/
noncomputable def nodeOfAnswers (t : ℕ) (P : Finset V) (E₀ : Finset E)
    (R : DriverCall G P E₀ t)
    (K : ∀ e : E, KidAnswer G R.history e (R.sched e))
    (hproj : ∀ e, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hfroz : ∀ e i, R.history.spoke (R.sched e).1 i =
      R.history.spoke (R.sched e).1 (R.sched e).2)
    (hret : ∀ e i, ((R.sched e).2.val + 1 : ℕ) ≤ i.val →
      (K e).F₁ ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e, (K e).F₁ ⊆ R.roundData.F)
    (ks : List (CallTree G)) : CallTree G :=
  CallTree.node t P E₀ R (fun e => (K e).F₁)
    (R.childCertsOfAnswers K hproj hfroz hret hsub) ks

/-- The constructed node satisfies `AllBadFor` at its own level. -/
theorem nodeOfAnswers_allBadFor (t : ℕ) (P : Finset V) (E₀ : Finset E)
    (R : DriverCall G P E₀ t)
    (K : ∀ e : E, KidAnswer G R.history e (R.sched e))
    (hproj : ∀ e, R.history.pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hfroz : ∀ e i, R.history.spoke (R.sched e).1 i =
      R.history.spoke (R.sched e).1 (R.sched e).2)
    (hret : ∀ e i, ((R.sched e).2.val + 1 : ℕ) ≤ i.val →
      (K e).F₁ ⊆ R.history.forest (R.sched e).1 i)
    (hsub : ∀ e, (K e).F₁ ⊆ R.roundData.F)
    (ks : List (CallTree G)) (hks : ∀ k ∈ ks, k.AllBadFor) :
    (nodeOfAnswers t P E₀ R K hproj hfroz hret hsub ks).AllBadFor := by
  rw [nodeOfAnswers]
  rw [AllBadFor]
  exact ⟨DriverCall.badFor_of_kidAnswers R K hproj hfroz hret hsub, fun k hk => hks k hk⟩

end CallTree

/-! ## The child's return is not a function of its instance

A two-edge path `0—1—2`: on the instance `{0}` the forest `{0}` is an MSF but `∅` is not.  So the
parent cannot read the child's return off `S`; `KidAnswer.msf` is genuinely a returned certificate. -/

/-- Three vertices, two path edges `0: 0—1`, `1: 1—2`, weight `0`. -/
def Gpath3 : WGraph (Fin 3) (Fin 2) where
  endpoints e := if e = 0 then (0, 1) else (1, 2)
  weight _ := 0

@[simp] theorem Gpath3_src0 : Gpath3.src (0 : Fin 2) = 0 := by simp [WGraph.src, Gpath3]
@[simp] theorem Gpath3_dst0 : Gpath3.dst (0 : Fin 2) = 1 := by simp [WGraph.dst, Gpath3]
@[simp] theorem Gpath3_w (e : Fin 2) : Gpath3.weight e = 0 := rfl

theorem Gpath3_forest_single : IsForest Gpath3 ({(0 : Fin 2)} : Finset (Fin 2)) := by
  refine IsForest.add IsForest.empty ?_ ?_
  · rw [Gpath3_src0, Gpath3_dst0]
    decide
  · intro h
    have h01 := conn_empty_eq h
    rw [Gpath3_src0, Gpath3_dst0] at h01
    exact absurd h01 (by decide)

/-- **The empty forest is not spanning on a nonempty instance**: the parent cannot infer the
child's answer from `S` alone. -/
theorem return_not_determined_by_instance :
    IsMSFOf Gpath3 ({(0 : Fin 2)} : Finset (Fin 2)) ({(0 : Fin 2)} : Finset (Fin 2)) ∧
      ¬ IsMSFOf Gpath3 ({(0 : Fin 2)} : Finset (Fin 2)) (∅ : Finset (Fin 2)) := by
  constructor
  · exact IsMSFOf.self_of_forest Gpath3_forest_single
  · intro h
    obtain ⟨⟨_, _, hspan⟩, _⟩ := h
    have hne : Gpath3.src (0 : Fin 2) ≠ Gpath3.dst (0 : Fin 2) := by
      rw [Gpath3_src0, Gpath3_dst0]
      decide
    have hc := hspan (0 : Fin 2) (by simp) hne
    have heq := conn_empty_eq hc
    rw [Gpath3_src0, Gpath3_dst0] at heq
    exact absurd heq (by decide)

end DLMST