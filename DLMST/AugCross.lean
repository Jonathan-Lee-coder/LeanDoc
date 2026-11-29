import DLMST.AugDriver

/-!
# 第 253 批：跨块统一增广史——返回沿扁平轮序传播

第 250／251 批的统一增广 `augAll` 只在**同一块内**向后传播（`r < i` 用同块的 `Fin t` 比较）。
论文的递归按**扁平轮序**（块优先、块内轮次在后）推进：一个返回影响其后**所有**轮（含后面的块）。
本批把模型改成跨块：

* `roundIdx_lt_of_val_lt`：同块内 `i.val < j.val` ⟹ `roundIdx t (b,i) < roundIdx t (b,j)`
  （`roundIdx` 是块优先的重编号）；
* `History.augCross H Ret`：`Ret : Fin t × Fin t → Finset E` 是**逐轮**返回；第 `(b,i)` 轮的
  森林 = 原森林 ∪ 所有更早轮（`roundIdx r < roundIdx (b,i)`）的返回；
* `augCross_consistent`（定义成立）、`augCross_ret_mem`（更早轮的返回落在该轮森林里）——
  于是 `hret` 对同块后续轮由 `augCross_ret_mem` ＋ `roundIdx_lt_of_val_lt` 推出；
* `augCross_forest_sub`／`augCross_hFsp`：每份返回 ⊆ `F` 时卫生条件照旧；
* `StepData.ofPortalMSFCross`：跨块增广史里的 `StepData`，唯一时序输入 `F₁ ⊆ Ret (e 的轮)`。

**边界**：仍无真正子调用对象（B1）；并集不保森林性；`hproj`（B8）是对增广史的算法义务；
第 252 批的计数接线可逐字照搬（它只要求历史与 `F`／`sched`），但本批不再重复。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **同块内的轮序是扁平轮序**：`i.val < j.val` ⟹ `roundIdx t (b,i) < roundIdx t (b,j)`。 -/
theorem roundIdx_lt_of_val_lt {t : ℕ} {b i j : Fin t} (h : i.val < j.val) :
    roundIdx t (b, i) < roundIdx t (b, j) := by
  show ((roundIdx t (b, i) : ℕ) < (roundIdx t (b, j) : ℕ))
  have h' : (i : ℕ) + t * (b : ℕ) < (j : ℕ) + t * (b : ℕ) :=
    Nat.add_lt_add_right h _
  simpa [roundIdx] using h'

namespace History

variable {t : ℕ}

/-- **跨块统一增广史**：第 `(b,i)` 轮的森林并入扁平轮序上更早各轮的返回；辐条不变，
动作重算。 -/
noncomputable def augCross (H : History V E t) (Ret : Fin t × Fin t → Finset E) : History V E t where
  spoke := H.spoke
  forest b i := H.forest b i ∪
    (Finset.univ.filter (fun r : Fin t × Fin t => roundIdx t r < roundIdx t (b, i))).biUnion Ret
  pref e b i :=
    actOf G (H.spoke b i) (H.forest b i ∪
      (Finset.univ.filter (fun r : Fin t × Fin t => roundIdx t r < roundIdx t (b, i))).biUnion Ret) e

/-- 跨块增广史一致。 -/
theorem augCross_consistent (H : History V E t) (Ret : Fin t × Fin t → Finset E) :
    (H.augCross (G := G) Ret).Consistent (G := G) :=
  fun _ _ _ => rfl

/-- 原森林被包含。 -/
theorem augCross_forest_le (H : History V E t) (Ret : Fin t × Fin t → Finset E) (b i : Fin t) :
    H.forest b i ⊆ (H.augCross (G := G) Ret).forest b i := by
  simp [augCross]

/-- **更早轮的返回落在该轮森林里**（扁平轮序）。 -/
theorem augCross_ret_mem (H : History V E t) (Ret : Fin t × Fin t → Finset E)
    (q : Fin t × Fin t) (b i : Fin t) (hq : roundIdx t q < roundIdx t (b, i)) :
    Ret q ⊆ (H.augCross (G := G) Ret).forest b i := by
  intro x hx
  simp only [augCross, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact Or.inr ⟨q, hq, hx⟩

/-- 辐条不动。 -/
theorem augCross_spoke (H : History V E t) (Ret : Fin t × Fin t → Finset E) (b i : Fin t) :
    (H.augCross (G := G) Ret).spoke b i = H.spoke b i := rfl

/-- **跨块增广不越界**：原每轮森林 ⊆ `F`、每份返回 ⊆ `F` ⟹ 增广森林 ⊆ `F`。 -/
theorem augCross_forest_sub (H : History V E t) (Ret : Fin t × Fin t → Finset E) {F : Finset E}
    (hHF : ∀ b i, H.forest b i ⊆ F) (hRet : ∀ q, Ret q ⊆ F) (b i : Fin t) :
    (H.augCross (G := G) Ret).forest b i ⊆ F := by
  intro x hx
  simp only [augCross, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and] at hx
  rcases hx with h1 | ⟨q, -, hq⟩
  · exact hHF b i h1
  · exact hRet q hq

/-- **跨块增广保持 `hFsp`**：原森林内、`F` 内无辐条、每份返回 ⊆ `F`。 -/
theorem augCross_hFsp (H : History V E t) (Ret : Fin t × Fin t → Finset E) {F : Finset E}
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g)
    (hav : ∀ (b i : Fin t) (g : E), g ∈ F → ¬ IsSpoke (H.spoke b i) g)
    (hRet : ∀ q, Ret q ⊆ F) :
    ∀ (b i : Fin t) (g : E), g ∈ (H.augCross (G := G) Ret).forest b i →
      ¬ IsSpoke ((H.augCross (G := G) Ret).spoke b i) g := by
  intro b i g hg
  show ¬ IsSpoke (H.spoke b i) g
  simp only [augCross, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and] at hg
  rcases hg with h1 | ⟨q, -, hq⟩
  · exact hFsp b i g h1
  · exact hav b i g (hRet q hq)

end History

namespace StepData

variable {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-- **跨块增广史里的 `StepData`**：`hret` 由 `augCross_ret_mem` ＋ `roundIdx_lt_of_val_lt`，
`hcons` 由 `augCross_consistent`，唯一时序输入 `F₁ ⊆ Ret (b,r)`（`(b,r)` 为 `e` 的轮次）。 -/
noncomputable def ofPortalMSFCross (Ret : Fin t × Fin t → Finset E) (S : Finset E)
    (hproj : (H.augCross (G := G) Ret).pref e b r = Pref.project)
    (hfroz : ∀ i, (H.augCross (G := G) Ret).spoke b i = (H.augCross (G := G) Ret).spoke b r)
    (hsub : F₁ ⊆ F)
    (hspoke : ∀ x, incident G x ((H.augCross (G := G) Ret).spoke b r x))
    (hmsf : IsMSFOf G S F₁)
    (hσS : ∀ x, (H.augCross (G := G) Ret).spoke b r x ∈ S)
    (hconn : Conn (portalGraph G ((H.augCross (G := G) Ret).spoke b r))
      (S.filter fun f => G.weight f ≤ G.weight e)
      (portal G ((H.augCross (G := G) Ret).spoke b r) (G.src e))
      (portal G ((H.augCross (G := G) Ret).spoke b r) (G.dst e)))
    (hspokeW : ∀ f ∈ S, G.weight ((H.augCross (G := G) Ret).spoke b r (G.src f)) ≤ G.weight e ∧
      G.weight ((H.augCross (G := G) Ret).spoke b r (G.dst f)) ≤ G.weight e)
    (hRet : F₁ ⊆ Ret (b, r)) :
    StepData (G := G) (H.augCross (G := G) Ret) e F F₁ b r :=
  StepData.ofPortalMSF (H := H.augCross (G := G) Ret) (G := G) (F₁ := F₁) S
    (History.augCross_consistent H Ret)
    hproj hfroz
    (fun i hi =>
      hRet.trans (H.augCross_ret_mem Ret (b, r) b i
        (roundIdx_lt_of_val_lt (by omega))))
    hsub hspoke hmsf hσS hconn hspokeW

end StepData

end DLMST