/-
StepPNecessity.lean —— 第 225 批：`hFs` 是充分的，但不必要（支持状态与 `hFs` 相互独立）

第 221 批：`StepDataP` + `hFs` ⟹ `pE < w(e)`；第 224 批：`hFs` ⟹ `supported`。本批用第 218／222 批
的两个见证说明 `hFs` **不是**支持的必要条件——两个见证的槽位 `(0,0)` 森林都为空（`hFs` 失效），
但 `GC` 上被跟踪边被支持、`GQ` 上不被支持：

* `PortalChildDemo.HC_not_hFs`：`{0,1,3} ⊄ HC.forest 0 0 = ∅`；
* `PortalChildDemo.demoP_supported_no_hFs`：`demoP` 的边被支持且 `hFs` 失效；
* `StepPBoundary.exists_supported_no_hFs`：把上条打包成存在命题；
* `StepPBoundary.hFs_independent`：`hFs` 在支持/不支持两侧都失效——支持状态不能由 `hFs` 决定。

开放：是否存在**满足 `hFs`** 的 `StepDataP` 见证（第 221 批只说明它必须 `pE < w(e)`）——这与论文
递归里「子返回合入槽位森林」的产出过程挂钩（B1／B7），仍为显式假设。B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPSynthesis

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

namespace PortalChildDemo

/-- `HC` 的槽位 `(0,0)` 森林为空，`hFs` 失效：`{0,1,3} ⊄ ∅`。 -/
theorem HC_not_hFs : ¬ ({0, 1, 3} : Finset (Fin 4)) ⊆ HC.forest 0 0 := by
  show ¬ ({0, 1, 3} : Finset (Fin 4)) ⊆ (∅ : Finset (Fin 4))
  decide

/-- `hFs` 不是支持的必要条件：`demoP` 的边被支持而 `hFs` 失效。 -/
theorem demoP_supported_no_hFs :
    supported GC {0, 1, 3} 2 ∧ ¬ ({0, 1, 3} : Finset (Fin 4)) ⊆ HC.forest 0 0 :=
  ⟨demoP_supported, HC_not_hFs⟩

end PortalChildDemo

namespace StepPBoundary

/-- 打包：存在 `StepDataP`，其边被支持而 `hFs` 失效。 -/
theorem exists_supported_no_hFs :
    ∃ (H : History (Fin 4) (Fin 4) 1)
      (_D : StepDataP (G := PortalChildDemo.GC) H 2 {0, 1, 3} {0, 1, 3} 0 0),
      supported PortalChildDemo.GC {0, 1, 3} 2 ∧
        ¬ ({0, 1, 3} : Finset (Fin 4)) ⊆ H.forest 0 0 :=
  ⟨PortalChildDemo.HC, PortalChildDemo.demoP, PortalChildDemo.demoP_supported_no_hFs⟩

/-- **`hFs` 与支持状态相互独立**：两侧见证（`GC` 被支持／`GQ` 不被支持）的 `hFs` 都失效。 -/
theorem hFs_independent :
    (∃ (H : History (Fin 4) (Fin 4) 1)
      (_D : StepDataP (G := PortalChildDemo.GC) H 2 {0, 1, 3} {0, 1, 3} 0 0),
      supported PortalChildDemo.GC {0, 1, 3} 2 ∧
        ¬ ({0, 1, 3} : Finset (Fin 4)) ⊆ H.forest 0 0) ∧
    (∃ (H : History (Fin 4) (Fin 4) 2)
      (_D : StepDataP (G := StepPDemo.GQ) H 0 {1, 2, 3} {1, 2, 3} 0 0),
      ¬ supported StepPDemo.GQ {1, 2, 3} 0 ∧
        ¬ ({1, 2, 3} : Finset (Fin 4)) ⊆ H.forest 0 0) :=
  ⟨exists_supported_no_hFs,
    ⟨StepPDemo.QH, StepPDemo.demoQ,
      ⟨StepPDemo.demoQ_unsupp, StepPDemo.demoQ_not_hFs⟩⟩⟩

end StepPBoundary

end

end DLMST