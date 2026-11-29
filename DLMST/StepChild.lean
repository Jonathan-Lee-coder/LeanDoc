/-
StepChild.lean —— 第 208 批：真组装——`StepData` 的最后一项算法数据由子证书供给

第 124 批把 Lemma 3.7 的逐边义务压到 `StepData`；第 125–127 批依次把 `hproj`、`hσS`、
`hret`/`hsub` 推出；第 207 批证明提升链 `es ⊆ T` 可以由子证书（子方 MSF + 门户图阈值
连通 + 逐 `S` 辐条界）构造。本批把这条链**装进结构**：

1. **`StepData.ofChildConn`**：`StepData` 的其余十项照给，`es`／`hlift` 换成子证书
   `hT : IsMSFOf (portalGraph G σ) (S) T`、门户阈值连通 `hconn`、逐 `S` 辐条界 `hspokeW`；
   `es` 由 `liftsLe_of_childConnW` 产出。于是 `StepData` 不再有「提升路径」这种路径型
   数据——它被子调用的返回（MSF + 连接 + 辐条界）完全替换。
2. **`StepData.ofChildConnNoMSF`**：连子方 MSF 都可以省掉（走第 136 批
   `LiftsLe.exists_of_portalConn`）——`hconn + hσS + hspokeW` 已足够。
3. **`ChildCerts`**：把「每边一份的孩子证书」打包成结构（`StepData` 减去 `es`/`hlift`，
   加上子方 MSF `T`、门户连通、辐条界），`ChildCerts.toStep` 逐边组装 `StepData`。
4. **`DriverCall` 三条包装**：`badFor_of_childCerts`／`evidenceOn_of_childCerts`／
   `card_U_le_number_bound_of_childCerts` 与第 124 批的 `_of_steps` 一一对应，只是逐边输入
   从 `StepData` 换成 `ChildCerts`。

诚实边界：`hconn`（子实例在阈值上连通）正是论文递归的**输出**，在本模型里仍是前提——
真实子调用产出它的过程未写（B1 其余）；`ChildCerts` 的其余字段中，父方 `hmsf` 在
第 176–190 批的 Kruskal 前缀里可构造，几何辐条界见第 128 批，但一份**完整的**
`ChildCerts` 实例（含父方历史与 `hconn`）仍需真实驱动 + 子调用，故本批不附见证；
B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.ChildConnW
import DLMST.OneStep

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ### 1. 从子证书组装一层数据 -/

namespace StepData

variable {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-- **`StepData` 的 `es`／`hlift` 由子证书产出**：其余十项照给；子方 MSF `T` +
门户图在阈值 `w(e)` 上的连通 + 逐 `S` 辐条界 ⟹ 一层数据齐备（经典选择取见证）。 -/
noncomputable def ofChildConn
    (hcons : H.Consistent (G := G)) (hproj : H.pref e b r = Pref.project)
    (hfroz : ∀ i, H.spoke b i = H.spoke b r)
    (hret : ∀ i, ((r.val + 1 : ℕ) ≤ i.val) → F₁ ⊆ H.forest b i)
    (hsub : F₁ ⊆ F) (S : Finset E) (hmsf : IsMSFOf G S F₁)
    (hspoke : ∀ x, incident G x (H.spoke b r x)) (hσS : ∀ x, H.spoke b r x ∈ S)
    (T : Finset E) (hT : IsMSFOf (portalGraph G (H.spoke b r)) S T)
    (hconn : Conn (portalGraph G (H.spoke b r)) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e)))
    (hspokeW : ∀ f ∈ S, G.weight (H.spoke b r (G.src f)) ≤ G.weight e ∧
      G.weight (H.spoke b r (G.dst f)) ≤ G.weight e) :
    StepData (G := G) H e F F₁ b r :=
  let hex := liftsLe_of_childConnW (θ := G.weight e) hT hconn hσS hspokeW
  { hcons := hcons, hproj := hproj, hfroz := hfroz, hret := hret, hsub := hsub
    S := S, es := Classical.choose hex, hmsf := hmsf, hspoke := hspoke
    hlift := (Classical.choose_spec hex).2, hσS := hσS }

/-- **不需要子方 MSF 的版本**：门户阈值连通 + 辐条归属 + 逐 `S` 辐条界即够。 -/
noncomputable def ofChildConnNoMSF
    (hcons : H.Consistent (G := G)) (hproj : H.pref e b r = Pref.project)
    (hfroz : ∀ i, H.spoke b i = H.spoke b r)
    (hret : ∀ i, ((r.val + 1 : ℕ) ≤ i.val) → F₁ ⊆ H.forest b i)
    (hsub : F₁ ⊆ F) (S : Finset E) (hmsf : IsMSFOf G S F₁)
    (hspoke : ∀ x, incident G x (H.spoke b r x)) (hσS : ∀ x, H.spoke b r x ∈ S)
    (hconn : Conn (portalGraph G (H.spoke b r)) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e)))
    (hspokeW : ∀ f ∈ S, G.weight (H.spoke b r (G.src f)) ≤ G.weight e ∧
      G.weight (H.spoke b r (G.dst f)) ≤ G.weight e) :
    StepData (G := G) H e F F₁ b r :=
  let hex := LiftsLe.exists_of_portalConn hconn
    (fun f hf => ⟨hσS _, (hspokeW f hf).1, hσS _, (hspokeW f hf).2⟩)
  { hcons := hcons, hproj := hproj, hfroz := hfroz, hret := hret, hsub := hsub
    S := S, es := Classical.choose hex, hmsf := hmsf, hspoke := hspoke
    hlift := Classical.choose_spec hex, hσS := hσS }

end StepData

/-! ### 2. 每边一份孩子证书的打包 -/

/-- **逐边孩子证书**：`StepData` 去掉 `es`／`hlift`，换成子方 MSF `T`、门户阈值连通与
逐 `S` 辐条界——即「子调用返回了什么」的直接记录。 -/
structure ChildCerts {t : ℕ} (G : WGraph V E) (H : History V E t) (F : Finset E)
    (F₁ : E → Finset E) (E₀ : Finset E) (sched : E → Fin t × Fin t) where
  hcons : H.Consistent (G := G)
  hproj : ∀ e, H.pref e (sched e).1 (sched e).2 = Pref.project
  hfroz : ∀ e i, H.spoke (sched e).1 i = H.spoke (sched e).1 (sched e).2
  hret : ∀ e i, ((sched e).2.val + 1 : ℕ) ≤ i.val → F₁ e ⊆ H.forest (sched e).1 i
  hsub : ∀ e, F₁ e ⊆ F
  S : E → Finset E
  hmsf : ∀ e, IsMSFOf G (S e) (F₁ e)
  hspoke : ∀ e x, incident G x (H.spoke (sched e).1 (sched e).2 x)
  hσS : ∀ e x, H.spoke (sched e).1 (sched e).2 x ∈ S e
  T : E → Finset E
  hT : ∀ e, IsMSFOf (portalGraph G (H.spoke (sched e).1 (sched e).2)) (S e) (T e)
  hconn : ∀ e ∈ E₀, Conn (portalGraph G (H.spoke (sched e).1 (sched e).2))
    ((S e).filter fun f => G.weight f ≤ G.weight e)
    (portal G (H.spoke (sched e).1 (sched e).2) (G.src e))
    (portal G (H.spoke (sched e).1 (sched e).2) (G.dst e))
  hspokeW : ∀ e ∈ E₀, ∀ f ∈ S e,
    G.weight (H.spoke (sched e).1 (sched e).2 (G.src f)) ≤ G.weight e ∧
    G.weight (H.spoke (sched e).1 (sched e).2 (G.dst f)) ≤ G.weight e

/-- 逐边把 `ChildCerts` 装成 `StepData`。 -/
def ChildCerts.toStep {t : ℕ} {H : History V E t} {F : Finset E} {F₁ : E → Finset E}
    {E₀ : Finset E} {sched : E → Fin t × Fin t}
    (K : ChildCerts G H F F₁ E₀ sched) (e : E) (he : e ∈ E₀) :
    StepData (G := G) H e F (F₁ e) (sched e).1 (sched e).2 :=
  StepData.ofChildConn K.hcons (K.hproj e) (K.hfroz e) (K.hret e) (K.hsub e)
    (K.S e) (K.hmsf e) (K.hspoke e) (K.hσS e) (K.T e) (K.hT e) (K.hconn e he) (K.hspokeW e he)

/-! ### 3. `DriverCall` 层三条包装（与第 124 批一一对应） -/

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **逐边孩子证书 ⟹ 逐边坏轮**（第 124 批 `badFor_of_stepsOn` 的子证书版）。 -/
theorem badFor_of_childCerts (R : DriverCall G P E₀ t) {F₁ : E → Finset E}
    (K : ChildCerts G R.history R.roundData.F F₁ E₀ R.sched) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → R.history.badFor e (R.sched e) :=
  badFor_of_stepsOn R F₁ (fun e he => K.toStep e he)

/-- **`EvidenceOn` from per-edge child certificates.** -/
noncomputable def evidenceOn_of_childCerts (R : DriverCall G P E₀ t) {F₁ : E → Finset E}
    (K : ChildCerts G R.history R.roundData.F F₁ E₀ R.sched)
    (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card)
    (hgood : ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    EvidenceOn R :=
  evidenceOn_of_steps R F₁ (fun e he => K.toStep e he) e₀ hB hP0 hgood

/-- **§3.5's per-call bound from per-edge child certificates.** -/
theorem card_U_le_number_bound_of_childCerts (R : DriverCall G P E₀ t) {F₁ : E → Finset E}
    (K : ChildCerts G R.history R.roundData.F F₁ E₀ R.sched)
    (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card) (ht : 2 ≤ t)
    (hgood : ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ R.sched : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_steps R F₁ (fun e he => K.toStep e he) e₀ hB hP0 ht hgood

end DriverCall

end

end DLMST