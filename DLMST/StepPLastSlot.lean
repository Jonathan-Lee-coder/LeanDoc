/-
StepPLastSlot.lean —— 第 238 批：槽位机制的一般形式（末槽构造器 + 首槽必然包含）

237 批在 GZ 上发现：`hret` 是返回森林的槽位约束——首槽迫使 `F₁` 落进后续槽的森林，
末槽则空真。本批把两侧都写成与实例无关的命题：

* `StepDataP.ofLastSlot`：历史写成 `History V E (n+1)`、槽位取 `Fin.last n` 时，`hret` 自动
  成立，于是只需一致性、末槽动作、块内辐条冻结与 `C` 侧的辐条/连通数据即可拼出
  `StepDataP`——237 批 `demoZC` 的抽象形式；
* `StepDataP.subset_next_of_first`：`t = n+2` 时首槽 `(0 : Fin (n+2))` 上的任何 `StepDataP`
  都有 `F₁ ⊆ H.forest b 1`——230 批 `hFs` 的一般来源；
* `demoZC_via_last`：237 批的 `demoZC` 是 `ofLastSlot` 的应用（返回集一致）；
* `Z_hFs_via_general`：237 批的 `Z_hFs_at_first_slot` 是 `subset_next_of_first` 在 `n = 0`
  的实例。

这样 B1 组装侧不必再为槽位约束写实例专用引理：末槽放开一切，首槽把 `F₁` 钉进下一槽森林。
B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPZFree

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

namespace StepPLastSlot

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : WGraph V E}
  [LinearOrder E]

/-- **末槽构造器**：`t = n+1`、槽位 `Fin.last n` 时 `hret` 空真，其余数据照收。 -/
noncomputable def StepDataP.ofLastSlot {n : ℕ} {H : History V E (n + 1)} (b : Fin (n + 1))
    (e : E) {F F₁ C : Finset E}
    (hcons : H.Consistent (G := G))
    (hproj : H.pref e b (Fin.last n) = Pref.project)
    (hspokeC : ∀ i, H.spoke b i = H.spoke b (Fin.last n))
    (hsub : F₁ ⊆ F)
    (hinc : ∀ x, incident G x (H.spoke b (Fin.last n) x))
    (hCF : C ⊆ F₁)
    (hCσ : ∀ f ∈ C, H.spoke b (Fin.last n) (G.src f) ∈ F₁ ∧
      G.weight (H.spoke b (Fin.last n) (G.src f)) ≤ max (G.weight e) (pE G (H.spoke b (Fin.last n)) e) ∧
      H.spoke b (Fin.last n) (G.dst f) ∈ F₁ ∧
      G.weight (H.spoke b (Fin.last n) (G.dst f)) ≤ max (G.weight e) (pE G (H.spoke b (Fin.last n)) e))
    (heσ : H.spoke b (Fin.last n) (G.src e) ∈ F₁ ∧
      G.weight (H.spoke b (Fin.last n) (G.src e)) ≤ max (G.weight e) (pE G (H.spoke b (Fin.last n)) e) ∧
      H.spoke b (Fin.last n) (G.dst e) ∈ F₁ ∧
      G.weight (H.spoke b (Fin.last n) (G.dst e)) ≤ max (G.weight e) (pE G (H.spoke b (Fin.last n)) e))
    (hconn : Conn (portalGraph G (H.spoke b (Fin.last n)))
      (belowLe G C (G.weight e))
      (portal G (H.spoke b (Fin.last n)) (G.src e))
      (portal G (H.spoke b (Fin.last n)) (G.dst e))) :
    StepDataP (G := G) H e F F₁ b (Fin.last n) where
  hcons := hcons
  hproj := hproj
  hfroz := hspokeC
  hret := fun i hi => by
    have := i.isLt
    simp [Fin.last] at hi
    omega
  hsub := hsub
  C := C
  hinc := hinc
  hCF := hCF
  hCσ := hCσ
  heσ := heσ
  hconn := hconn

/-- **首槽必然包含**：`t = n+2` 时首槽 `0` 上的任何 `StepDataP` 都有 `F₁ ⊆ H.forest b 1`。 -/
theorem StepDataP.subset_next_of_first {n : ℕ} {H : History V E (n + 2)}
    {e : E} {F F₁ : Finset E} {b : Fin (n + 2)}
    (D : StepDataP (G := G) H e F F₁ b (0 : Fin (n + 2))) :
    F₁ ⊆ H.forest b (1 : Fin (n + 2)) :=
  D.hret (1 : Fin (n + 2)) (by norm_num)

namespace LastSlotDemo

open StepPHFs StepPZFree

/-- 末槽动作（`Fin.last 1` 形式）：`HZ` 各槽动作一致。 -/
theorem HZ_pref_last_last :
    HZ.pref (0 : Fin 4) (0 : Fin 2) (Fin.last 1) = Pref.project := by
  show actOf GZ σZ FZ (0 : Fin 4) = Pref.project
  exact actOf_project not_prefFindZ

/-- 237 批 `demoZC` 是 `ofLastSlot` 的应用：返回集一致。 -/
theorem demoZC_via_last (C : Finset (Fin 4)) (hne : C.Nonempty) :
    (StepDataP.ofLastSlot (G := GZ) (H := HZ) (n := 1) 0 (0 : Fin 4) (F := Finset.univ)
      (F₁ := Finset.univ) (C := C) HZ_consistent HZ_pref_last_last (fun _ => rfl)
      (le_refl Finset.univ) incZ (fun _ _ => Finset.mem_univ _)
      (fun f _ => Z_hCσ_any f) (Z_hCσ_any 0) (Z_hconn_any C hne)).C = (demoZC C hne).C :=
  rfl

/-- 237 批 `Z_hFs_at_first_slot` 是首槽必然包含在 `n = 0` 的实例。 -/
theorem Z_hFs_via_general {F F₁ : Finset (Fin 4)}
    (D : StepDataP (G := GZ) HZ (0 : Fin 4) F F₁ (0 : Fin 2) (0 : Fin 2)) :
    F₁ ⊆ FZ := by
  have h := StepPLastSlot.StepDataP.subset_next_of_first (n := 0) D
  change F₁ ⊆ FZ at h
  exact h

end LastSlotDemo

end StepPLastSlot

end

end DLMST