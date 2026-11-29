import DLMST.AugUniform

/-!
# 第 251 批：驱动层的统一增广史——每边端局落在**同一个**历史里

第 248 批的增广是单边视角（每条边一份 `F₁`，各自增广），所以 `badFor_aug` 只给出**逐边各自
历史**里的坏轮。第 250 批的统一增广史 `augAll` 让**每轮**一份返回 `Ret r`，于是同一个增广史
对所有边都成立——本批把它接到驱动层：

* `DriverCall.augHist R Ret`：调用的统一增广史；`augHist_consistent` 按定义。
* `augHist_hFsp`／`augHist_forest_sub_F`：每份返回 ⊆ `roundData.F` 时，增广史保持 `hFsp`
  （由 `history_hFsp` 与 `history_avoids_F`）且不越界。
* `PortalStep.toStepDataAll`：第 247 批的每边打包 → 统一增广史里的 `StepData`；唯一时序输入
  `F₁ ⊆ Ret (e 的轮)`，`hret` 由 `augAll_hret`，`hproj` 是对增广史的算法陈述。
* `badFor_of_augSteps`：**同一个**统一增广史对所有不支持边都满足 `badFor`——这是第 248 批
  逐边增广给不出的形状。

**边界**：`badFor` 现在落在 `augHist` 上，而不是 `R.history` 上；§3.5 的 `U`／`lostOn` 链与
`Evidence` 仍按 `R.history` 计算（在增广史上重跑整条链未写），故这仍不是论文算法的端到端证明，
而是「返回可统一表示」的一步（B1）。返回仅在块内传播；并集不保森林性。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **调用的统一增广史**：每轮一份返回 `Ret r`，更早轮次的返回进入之后的森林。 -/
noncomputable def augHist (R : DriverCall G P E₀ t) (Ret : Fin t → Finset E) :
    History V E t :=
  R.history.augAll (G := G) Ret

theorem augHist_consistent (R : DriverCall G P E₀ t) (Ret : Fin t → Finset E) :
    (R.augHist (G := G) Ret).Consistent (G := G) :=
  History.augAll_consistent (G := G) R.history Ret

/-- 增广史的辐条就是原史的辐条。 -/
theorem augHist_spoke (R : DriverCall G P E₀ t) (Ret : Fin t → Finset E) (b i : Fin t) :
    (R.augHist (G := G) Ret).spoke b i = R.history.spoke b i := rfl

/-- **统一增广史保持 `hFsp`**：每份返回 ⊆ `roundData.F` 即可（原史由 `history_hFsp`，
调用森林内无辐条由 `history_avoids_F`）。 -/
theorem augHist_hFsp (R : DriverCall G P E₀ t) (Ret : Fin t → Finset E)
    (hRet : ∀ r, Ret r ⊆ R.roundData.F) :
    ∀ (b i : Fin t) (g : E), g ∈ (R.augHist (G := G) Ret).forest b i →
      ¬ IsSpoke ((R.augHist (G := G) Ret).spoke b i) g :=
  History.augAll_hFsp (G := G) (H := R.history) (F := R.roundData.F) Ret
    (fun b i g hg => R.history_hFsp b i g hg)
    (fun b i _ hg => R.history_avoids_F b i hg) hRet

/-- **统一增广史不越界**：每份返回 ⊆ `roundData.F` 时增广森林仍在调用森林内。 -/
theorem augHist_forest_sub_F (R : DriverCall G P E₀ t) (Ret : Fin t → Finset E)
    (hRet : ∀ r, Ret r ⊆ R.roundData.F) (b i : Fin t) :
    (R.augHist (G := G) Ret).forest b i ⊆ R.roundData.F :=
  History.augAll_forest_sub (G := G) (H := R.history) (Ret := Ret) (F := R.roundData.F)
    (hHF := fun b i => R.history_forest_sub_F b i) hRet b i

end DriverCall

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-- **每边打包 → 统一增广史里的 `StepData`**：`hret` 由 `augAll_hret` 与 `F₁ ⊆ Ret (e 的轮)`
给出；`hfroz`／`hspoke`／`hσS`／门户连通／辐条界都从原史转来（辐条逐点不变）。 -/
noncomputable def PortalStep.toStepDataAll {e : E} (D : PortalStep (G := G) R e)
    (Ret : Fin t → Finset E)
    (hproj : (R.augHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hRetF : D.F₁ ⊆ Ret (R.sched e).2) :
    StepData (G := G) (R.augHist (G := G) Ret) e R.roundData.F D.F₁
      (R.sched e).1 (R.sched e).2 :=
  StepData.ofPortalMSFAll (G := G) (H := R.history) Ret D.S hproj D.froz D.sub
    (fun x => R.history_spoke_incident (R.sched e).1 (R.sched e).2 x)
    D.msf D.σS D.conn D.spokeW hRetF

/-- **同一增广史里的坏轮**：给定每份返回包含该边的 `F₁`，不支持边在**统一**增广史里坏轮。 -/
theorem PortalStep.badFor_all {e : E} (D : PortalStep (G := G) R e)
    (Ret : Fin t → Finset E)
    (hproj : (R.augHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2 = Pref.project)
    (hRetF : D.F₁ ⊆ Ret (R.sched e).2)
    (hnot : ¬ supported G R.roundData.F e) :
    (R.augHist (G := G) Ret).badFor e (R.sched e) :=
  (D.toStepDataAll Ret hproj hRetF).badFor hnot

/-- **统一端局**：一份返回表 `Ret` + 逐边 `PortalStep`（`F₁ ⊆ Ret (e 的轮)`）+ 逐边投影陈述，
则**同一个**统一增广史对所有不支持边满足 `badFor`。 -/
theorem badFor_of_augSteps (R : DriverCall G P E₀ t) (Ret : Fin t → Finset E)
    (D : ∀ e : E, PortalStep (G := G) R e)
    (hproj : ∀ e : E, (R.augHist (G := G) Ret).pref e (R.sched e).1 (R.sched e).2
      = Pref.project)
    (hRetF : ∀ e : E, (D e).F₁ ⊆ Ret (R.sched e).2) :
    ∀ e ∈ E₀, ¬ supported G R.roundData.F e → (R.augHist (G := G) Ret).badFor e (R.sched e) :=
  fun e _ hnot => (D e).badFor_all Ret (hproj e) (hRetF e) hnot

end DriverCall

end DLMST