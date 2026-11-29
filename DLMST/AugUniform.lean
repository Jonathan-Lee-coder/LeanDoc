import DLMST.AugHygiene

/-!
# 第 250 批：统一增广史——每轮一份子返回，`hret` 按构造成立

第 248／249 批的 `History.aug` 只并入**一份**返回 `F₁`（单边视角）。论文的递归里每个批次
（轮）都有自己的子调用与返回，故本批把模型改成**每轮一份返回** `Ret : Fin t → Finset E`：

* `History.augAll H Ret`：块内第 `i` 轮的森林 = 原森林 ∪ 「更早各轮（`r < i`）的返回」；
  辐条不变，动作按增广状态重算。
* `augAll_consistent`：按定义成立。
* `augAll_ret_mem`：`r < i` 时 `Ret r` 落在第 `i` 轮的森林里——于是**对任意边**，
  `e` 所在轮 `(sched e).2` 之后所有轮次的森林都含 `Ret (sched e).2`；`hret` 不再是数据，
  按构造成立（`augAll_hret`）。
* `augAll_forest_sub`／`augAll_hFsp`：若每份返回 ⊆ `F` 且原史森林内、`F` 内无辐条，
  增广史仍不越界、仍满足 `hFsp`（第 249 批的多返回版）。
* `StepData.ofPortalMSFAll`：在统一增广史里产出 `StepData`——唯一时序输入是
  「`F₁ ⊆ Ret (e 的轮)`」，`hret` 由 `augAll_ret_mem` 给出。

**边界**：返回只在**同一块内**向后传播（跨块传播未写）；并集仍不保森林性；`hproj` 现在
是关于增广史的陈述（算法义务 B8），模型依旧没有「子调用」对象本身（B1 的剩余接线）。

本文件不改动任何既有定义，只新增结构函数与引理。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace History

variable {t : ℕ}

/-- **统一增广史**：第 `i` 轮森林并入「更早各轮」的返回 `Ret r`（`r < i`）；辐条不变，
动作按增广状态重算。 -/
noncomputable def augAll (H : History V E t) (Ret : Fin t → Finset E) : History V E t where
  spoke := H.spoke
  forest b i := H.forest b i ∪
    (Finset.univ.filter (fun r : Fin t => r < i)).biUnion Ret
  pref e b i :=
    actOf G (H.spoke b i) (H.forest b i ∪
      (Finset.univ.filter (fun r : Fin t => r < i)).biUnion Ret) e

/-- 统一增广史一致：动作按构造就是增广状态的 `actOf`。 -/
theorem augAll_consistent (H : History V E t) (Ret : Fin t → Finset E) :
    (H.augAll (G := G) Ret).Consistent (G := G) :=
  fun _ _ _ => rfl

/-- 原森林被增广森林包含。 -/
theorem augAll_forest_le (H : History V E t) (Ret : Fin t → Finset E) (b i : Fin t) :
    H.forest b i ⊆ (H.augAll (G := G) Ret).forest b i := by
  simp [augAll]

/-- **更早轮次的返回落在该轮森林里**：`r < i` 时 `Ret r ⊆ (augAll Ret).forest b i`。 -/
theorem augAll_ret_mem (H : History V E t) (Ret : Fin t → Finset E) {r i : Fin t} (hri : r < i)
    (b : Fin t) : Ret r ⊆ (H.augAll (G := G) Ret).forest b i := by
  intro x hx
  simp only [augAll, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact Or.inr ⟨r, hri, hx⟩

/-- **`hret` 按构造成立**：边落在一轮之后，该轮返回就在之后每一轮的森林里。 -/
theorem augAll_hret (H : History V E t) (Ret : Fin t → Finset E) {r : Fin t}
    (b : Fin t) :
    ∀ i : Fin t, (r.val + 1 : ℕ) ≤ i.val →
      Ret r ⊆ (H.augAll (G := G) Ret).forest b i :=
  fun _ hi => augAll_ret_mem H Ret (Fin.lt_def.mpr hi) b

/-- 辐条不动。 -/
theorem augAll_spoke (H : History V E t) (Ret : Fin t → Finset E) (b i : Fin t) :
    (H.augAll (G := G) Ret).spoke b i = H.spoke b i := rfl

/-- **统一增广不越界**：原每轮森林 ⊆ `F`、每份返回 ⊆ `F` 时，增广森林仍 ⊆ `F`。 -/
theorem augAll_forest_sub (H : History V E t) (Ret : Fin t → Finset E) {F : Finset E}
    (hHF : ∀ b i, H.forest b i ⊆ F) (hRet : ∀ r, Ret r ⊆ F) (b i : Fin t) :
    (H.augAll (G := G) Ret).forest b i ⊆ F := by
  intro x hx
  simp only [augAll, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and] at hx
  rcases hx with h1 | ⟨r, -, hr⟩
  · exact hHF b i h1
  · exact hRet r hr

/-- **统一增广保持 `hFsp`**：原史森林内、`F` 内无辐条且每份返回 ⊆ `F` 时，增广史 `hFsp`。 -/
theorem augAll_hFsp (H : History V E t) (Ret : Fin t → Finset E) {F : Finset E}
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g)
    (hav : ∀ (b i : Fin t) (g : E), g ∈ F → ¬ IsSpoke (H.spoke b i) g)
    (hRet : ∀ r, Ret r ⊆ F) :
    ∀ (b i : Fin t) (g : E), g ∈ (H.augAll (G := G) Ret).forest b i →
      ¬ IsSpoke ((H.augAll (G := G) Ret).spoke b i) g := by
  intro b i g hg
  show ¬ IsSpoke (H.spoke b i) g
  simp only [augAll, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and] at hg
  rcases hg with h1 | ⟨r, -, hr⟩
  · exact hFsp b i g h1
  · exact hav b i g (hRet r hr)

end History

namespace StepData

variable {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-- **统一增广史里的 `StepData`**：`hcons` 由 `augAll_consistent`，`hret` 由 `augAll_hret`
（前提 `F₁ ⊆ Ret r`，`r` 为 `e` 的轮次），`hproj`／`hfroz`／`hspoke`／`hσS` 是对增广史的
（算法）数据，`hsub`／`hmsf`／门户连通／辐条界照给。 -/
noncomputable def ofPortalMSFAll (Ret : Fin t → Finset E) (S : Finset E)
    (hproj : (H.augAll (G := G) Ret).pref e b r = Pref.project)
    (hfroz : ∀ i, (H.augAll (G := G) Ret).spoke b i = (H.augAll (G := G) Ret).spoke b r)
    (hsub : F₁ ⊆ F)
    (hspoke : ∀ x, incident G x ((H.augAll (G := G) Ret).spoke b r x))
    (hmsf : IsMSFOf G S F₁)
    (hσS : ∀ x, (H.augAll (G := G) Ret).spoke b r x ∈ S)
    (hconn : Conn (portalGraph G ((H.augAll (G := G) Ret).spoke b r))
      (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G ((H.augAll (G := G) Ret).spoke b r) (G.src e))
      (portal G ((H.augAll (G := G) Ret).spoke b r) (G.dst e)))
    (hspokeW : ∀ f ∈ S, G.weight ((H.augAll (G := G) Ret).spoke b r (G.src f)) ≤ G.weight e ∧
      G.weight ((H.augAll (G := G) Ret).spoke b r (G.dst f)) ≤ G.weight e)
    (hRet : F₁ ⊆ Ret r) :
    StepData (G := G) (H.augAll (G := G) Ret) e F F₁ b r :=
  StepData.ofPortalMSF (H := H.augAll (G := G) Ret) (G := G) (F₁ := F₁) S
    (History.augAll_consistent H Ret)
    hproj hfroz
    (fun i hi => hRet.trans (H.augAll_hret Ret b i hi))
    hsub hspoke hmsf hσS hconn hspokeW

end StepData

end DLMST