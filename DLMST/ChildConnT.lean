/-
ChildConnT.lean —— 第 212 批：辐条界放宽到子方 MSF `T`（而非全 `S`）

第 207 批的 `liftsLe_of_childConnW` 要求逐 `S` 辐条界。观察：`path_of_conn` 给出的门户走道
`fes` 落在 `T.filter (· ≤ θ)` 内（`IsMSFOf.below_span`），因此提升链的每一步只需 `es` 内边的
辐条界——而 `es ⊆ T`。于是把前提从「`S` 每条边」放宽到「`T` 每条边」。

* `LiftsLe.of_portalPathOn`：`of_portalPath` 的走道边版本（`hsp` 只对 `fes` 的成员要求）；
* `liftsLe_of_childConnT`：`hT` + `hconn` + 逐 `T` 辐条界 ⟹ `∃ es ⊆ T`；
* `StepData.ofChildConnT`：同 `StepData.ofChildConn`，辐条界换成逐 `T`。

诚实边界：这是**放宽充分接口**，不改变 B1 其余（子调用返回的产出过程仍没建模）；
第 212 批的见证文件 `ChildConnTDemo` 在 `GeneralWitness.stepW` 的一般分支上给出非空实例化，
那里全 `S` 界不可满足（`e` 自身与重辐条边在 `S` 中），而逐 `T` 界可满足（`T = {l}`）。
-/
import DLMST.ChildConnW
import DLMST.OneStep

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **`of_portalPath` 的走道边版本**：辐条界只对走道 `fes` 的成员要求。 -/
theorem LiftsLe.of_portalPathOn {S : Finset E} {θ : ℝ} {σ : V → E} {u v : V} {fes : List E}
    (pth : Path (portalGraph G σ) u fes v)
    (hpath : ∀ f ∈ fes, f ∈ S.filter fun e => G.weight e ≤ θ)
    (hsp : ∀ f ∈ fes, σ (G.src f) ∈ S ∧ G.weight (σ (G.src f)) ≤ θ ∧
      σ (G.dst f) ∈ S ∧ G.weight (σ (G.dst f)) ≤ θ) :
    LiftsLe G σ S θ u fes v := by
  induction pth with
  | nil => exact LiftsLe.nil
  | @fwd u v w es e hs hd rest ih =>
      have ha := (Finset.mem_filter.mp (hpath e (List.mem_cons_self))).1
      have hw := (Finset.mem_filter.mp (hpath e (List.mem_cons_self))).2
      have hsp' := hsp e (List.mem_cons_self)
      refine LiftsLe.step (q := u) (p := v) (r := w) (a := G.src e) (b := G.dst e)
        (f := e) (es := es)
        ⟨show portal G σ (G.src e) = u from hs, show portal G σ (G.dst e) = v from hd,
          Or.inl ⟨rfl, rfl⟩⟩
        ⟨ha, hsp'.1, hsp'.2.2.1⟩ ⟨hw, hsp'.2.1, hsp'.2.2.2⟩ ?_
      exact ih (fun f hf => hpath f (List.mem_cons_of_mem e hf))
        (fun f hf => hsp f (List.mem_cons_of_mem e hf))
  | @bwd u v w es e hd hs rest ih =>
      have ha := (Finset.mem_filter.mp (hpath e (List.mem_cons_self))).1
      have hw := (Finset.mem_filter.mp (hpath e (List.mem_cons_self))).2
      have hsp' := hsp e (List.mem_cons_self)
      refine LiftsLe.step (q := u) (p := v) (r := w) (a := G.dst e) (b := G.src e)
        (f := e) (es := es)
        ⟨show portal G σ (G.dst e) = u from hd, show portal G σ (G.src e) = v from hs,
          Or.inr ⟨rfl, rfl⟩⟩
        ⟨ha, hsp'.2.2.1, hsp'.1⟩ ⟨hw, hsp'.2.2.2, hsp'.2.1⟩ ?_
      exact ih (fun f hf => hpath f (List.mem_cons_of_mem e hf))
        (fun f hf => hsp f (List.mem_cons_of_mem e hf))

/-- **子证书 ⟹ 提升链（逐 `T` 辐条界）**：与第 207 批 `liftsLe_of_childConnW` 同结论，
辐条界只需对子方 MSF `T` 的边成立（走道边都落在 `T` 内）。 -/
theorem liftsLe_of_childConnT {S T : Finset E} {σ : V → E} {θ : ℝ} {u v : V}
    (hT : IsMSFOf (portalGraph G σ) S T)
    (hconn : Conn (portalGraph G σ) (S.filter fun f => G.weight f ≤ θ) u v)
    (hspT : ∀ f ∈ T, σ (G.src f) ∈ S ∧ G.weight (σ (G.src f)) ≤ θ ∧
      σ (G.dst f) ∈ S ∧ G.weight (σ (G.dst f)) ≤ θ) :
    ∃ es : List E, (∀ f ∈ es, f ∈ T) ∧ LiftsLe G σ S θ u es v := by
  have hTS : T ⊆ S := hT.1.2.1
  obtain ⟨fes, pth, hmem⟩ := path_of_conn (IsMSFOf.below_span hT hconn)
  refine ⟨fes, ?_, ?_⟩
  · intro f hf
    exact (Finset.mem_filter.mp (hmem f hf)).1
  · refine LiftsLe.of_portalPathOn pth ?_ ?_
    · intro f hf
      have h1 := Finset.mem_filter.mp (hmem f hf)
      exact Finset.mem_filter.mpr ⟨hTS h1.1, h1.2⟩
    · intro f hf
      exact hspT f (Finset.mem_filter.mp (hmem f hf)).1

namespace StepData

variable {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-- **`StepData` 的 `es`/`hlift` 由逐 `T` 的孩子证书组装**：`StepData.ofChildConn` 的放宽版。 -/
noncomputable def ofChildConnT
    (hcons : H.Consistent (G := G)) (hproj : H.pref e b r = Pref.project)
    (hfroz : ∀ i, H.spoke b i = H.spoke b r)
    (hret : ∀ i, ((r.val + 1 : ℕ) ≤ i.val) → F₁ ⊆ H.forest b i)
    (hsub : F₁ ⊆ F) (S : Finset E) (hmsf : IsMSFOf G S F₁)
    (hspoke : ∀ x, incident G x (H.spoke b r x)) (hσS : ∀ x, H.spoke b r x ∈ S)
    (T : Finset E) (hT : IsMSFOf (portalGraph G (H.spoke b r)) S T)
    (hconn : Conn (portalGraph G (H.spoke b r)) (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e)))
    (hspT : ∀ f ∈ T, H.spoke b r (G.src f) ∈ S ∧
      G.weight (H.spoke b r (G.src f)) ≤ G.weight e ∧
      H.spoke b r (G.dst f) ∈ S ∧ G.weight (H.spoke b r (G.dst f)) ≤ G.weight e) :
    StepData (G := G) H e F F₁ b r :=
  let hex := liftsLe_of_childConnT (θ := G.weight e) hT hconn hspT
  { hcons := hcons, hproj := hproj, hfroz := hfroz, hret := hret, hsub := hsub
    S := S, es := Classical.choose hex, hmsf := hmsf, hspoke := hspoke
    hlift := (Classical.choose_spec hex).2, hσS := hσS }

end StepData

end

end DLMST