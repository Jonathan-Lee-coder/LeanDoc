/-
StepPCSharp.lean —— 第 230 批：`hFs` 把返回集 `C` 钉死（GZ 见证上的锐性）

227 批的 `demoZ` 取 `C = {e0}`。自然的追问是：`C` 能否换成别的边（返回集是否被接口隐性钉死）？
本批给出**否定**答案并机检其机制——在 `GZ` 上，只要 `hFs` 成立，任何 `StepDataP` 的返回集
必然恰为 `{e0}`：

* `hFs` 把 `F₁` 压进 `HZ.forest 0 0 = FZ = {e0, e1, e2}`；`hCσ` 又把 `C` 内每条边两端点的辐条
  压进 `F₁`。而 `σZ` 的取值里只有 `σZ 0 = 1`、`σZ 1 = 2` 落在 `FZ`（`σZ 2 = σZ 3 = 3 ∉ FZ`），
  所以 `C` 中边的两个端点都只能在 `{0,1}` 里——`GZ` 里这样的边只有 `e0 = 0–1`；
* `C` 还非空：若 `C = ∅`，`hconn` 就退化成空森林上的连通，迫使两个门户相等，而 `π(0) = 2 ≠ 3 = π(1)`。

于是 `demoZ_C_forced : D.C = {e0}`。配合 227 批的存在性，这如实报告：在 `GZ` 这一见证上
`C` 没有自由度；要让 `C` 换边需要更大的见证（辐条取值与边下标不再共用同一有限集的构造），
留待后续批次。B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.SupportCalc

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open Classical

noncomputable section

namespace StepPCSharp

open StepPHFs

/-- **`C` 中的边只能是 `e0`**：`hFs` 加 `hCσ` 把两端点限制在 `{0,1}` 内。 -/
theorem mem_C_forced {F F₁ : Finset (Fin 4)}
    (D : StepDataP (G := GZ) HZ (0 : Fin 4) F F₁ (0 : Fin 2) (0 : Fin 2))
    (hFs : F₁ ⊆ HZ.forest (0 : Fin 2) 0) {f : Fin 4} (hf : f ∈ D.C) : f = 0 := by
  have hFsZ : F₁ ⊆ FZ := hFs
  obtain ⟨h1, -, h3, -⟩ := D.hCσ f hf
  have h1' : σZ (GZ.src f) ∈ FZ := hFsZ h1
  have h3' : σZ (GZ.dst f) ∈ FZ := hFsZ h3
  fin_cases f
  · rfl
  · change σZ (GZ.dst (1 : Fin 4)) ∈ FZ at h3'
    rw [StepPHFs.GZ_dst1, StepPHFs.σZ_2] at h3'
    exact absurd h3' (by decide)
  · change σZ (GZ.dst (2 : Fin 4)) ∈ FZ at h3'
    rw [StepPHFs.GZ_dst2, StepPHFs.σZ_3] at h3'
    exact absurd h3' (by decide)
  · change σZ (GZ.dst (3 : Fin 4)) ∈ FZ at h3'
    rw [StepPHFs.GZ_dst3, StepPHFs.σZ_3] at h3'
    exact absurd h3' (by decide)

/-- **返回集被钉死**：`GZ` 上任何满足 `hFs` 的 `StepDataP` 都有 `C = {e0}`。 -/
theorem demoZ_C_forced {F F₁ : Finset (Fin 4)}
    (D : StepDataP (G := GZ) HZ (0 : Fin 4) F F₁ (0 : Fin 2) (0 : Fin 2))
    (hFs : F₁ ⊆ HZ.forest (0 : Fin 2) 0) : D.C = ({0} : Finset (Fin 4)) := by
  have hsub : ∀ f ∈ D.C, f = 0 := fun f hf => mem_C_forced D hFs hf
  have hne : D.C.Nonempty := by
    by_contra hempty
    have hC0 : D.C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    have hconn := D.hconn
    rw [hC0, belowLe_empty_gen] at hconn
    have heq := conn_empty_iff.mp hconn
    change portal GZ σZ (0 : Fin 4) = portal GZ σZ (1 : Fin 4) at heq
    rw [StepPHFs.portalZ_0, StepPHFs.portalZ_1] at heq
    exact absurd heq (by decide)
  ext f
  constructor
  · intro hf
    rw [Finset.mem_singleton]
    exact hsub f hf
  · intro hf
    rw [Finset.mem_singleton] at hf
    subst hf
    obtain ⟨g, hg⟩ := hne
    rw [hsub g hg] at hg
    exact hg

/-- 227 批的 `demoZ` 与此一致：它的 `C` 已是 `{e0}`。 -/
theorem demoZ_C_eq : StepPHFs.demoZ.C = ({0} : Finset (Fin 4)) := rfl

/-- 同义重述：在 `GZ` 上不存在「`hFs` 成立且返回集不是 `{e0}`」的 `StepDataP`。 -/
theorem no_alt_C {F F₁ : Finset (Fin 4)}
    (D : StepDataP (G := GZ) HZ (0 : Fin 4) F F₁ (0 : Fin 2) (0 : Fin 2))
    (hFs : F₁ ⊆ HZ.forest (0 : Fin 2) 0) :
    D.C ≠ ({1} : Finset (Fin 4)) := by
  intro hC
  have h := demoZ_C_forced D hFs
  rw [h] at hC
  exact absurd hC (by decide)

end StepPCSharp

end

end DLMST