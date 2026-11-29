/-
StepPMSFSharp.lean —— 第 236 批：MSF 路线严格弱于原接口（StepPMSFSharp）

233 批的 `ofMSF` 把「子调用返回一份 MSF」变成产出 `StepDataP` 的充分条件。本批机检它**不是
必要条件**：

* `msf_route_forest`：`ofMSF` 所需的 `IsMSFOf` 前提自带「`T` 是森林」（`IsMSFOf → IsSpanningForestOf → IsForest`）；
* `pair_not_forest`：GY 上 `C = {e1,e2}` 不是森林——两条边在门户图里都是 `2–3`（平行像），
  删去一条后另一条仍连其两端，违反 `IsForest.bridge`；
* `no_msf_of_pair`：因此不存在以 `{e1,e2}` 为 MSF 的子实例 `S`；
* `pair_feasible`：但原接口照样可实现 `C = {e1,e2}`（232 批 `demoYC`）；
* `msf_route_sharp`：两者并存——接口可实现、MSF 路线产不出。

结论：论文「子调用返回 MSF」是充分但非必要的证书；接口允许返回**平行门户像**（同一门户对的
两条边），这类返回集不在任何 MSF 的像里。与 123 批（链路线是充分证书）同类的诚实边界。
B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPPin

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

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

namespace StepDataP

/-- **MSF 路线的返回边集必是森林**：`ofMSF` 的 `IsMSFOf` 前提里已经含有这一点。 -/
theorem msf_route_forest {S T : Finset E}
    (h : IsMSFOf (portalGraph G (H.spoke b r)) S T) :
    IsForest (portalGraph G (H.spoke b r)) T :=
  h.1.1

end StepDataP

namespace MSFSharpDemo

open StepPFlex StepPAnyC StepPCSharp StepPHFs

/-- GY 上 `{e1,e2}` **不是**门户图森林：两条边都是 `2–3`，删去 `e1` 后 `e2` 仍连其两端。 -/
theorem pair_not_forest : ¬ IsForest (portalGraph GY StepPHFs.σZ) ({1, 2} : Finset (Fin 4)) := by
  intro hF
  have hbr := hF.bridge (by decide : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)))
  have hcalc : (({1, 2} : Finset (Fin 4)).erase 1) = ({2} : Finset (Fin 4)) := by decide
  rw [hcalc, src_portalGraph, dst_portalGraph, GY_src1, GY_dst1, portalY_0, portalY_2] at hbr
  apply hbr
  have h := Conn.step (G := portalGraph GY StepPHFs.σZ) (2 : Fin 4)
    (Finset.mem_singleton_self (2 : Fin 4))
  rw [src_portalGraph, dst_portalGraph, GY_src2, GY_dst2, portalY_1, portalY_3] at h
  exact Conn.symm h

/-- 不存在以 `{e1,e2}` 为 MSF 的子实例。 -/
theorem no_msf_of_pair :
    ¬ ∃ S : Finset (Fin 4), IsMSFOf (portalGraph GY StepPHFs.σZ) S {1, 2} := by
  rintro ⟨S, hS⟩
  exact pair_not_forest hS.1.1

/-- 但原接口可实现 `C = {e1,e2}`（`demoYC`，232 批）。 -/
theorem pair_feasible :
    Feasible GY HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2) ({1, 2} : Finset (Fin 4)) :=
  ⟨demoYC {1, 2} (by decide), rfl⟩

/-- **尖锐性**：`{e1,e2}` 接口可实现，但没有 MSF 见证。 -/
theorem msf_route_sharp :
    Feasible GY HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2) ({1, 2} : Finset (Fin 4)) ∧
    ¬ ∃ S : Finset (Fin 4), IsMSFOf (portalGraph GY StepPHFs.σZ) S {1, 2} :=
  ⟨pair_feasible, no_msf_of_pair⟩

end MSFSharpDemo

end

end DLMST