import DLMST.TraceLevel
import DLMST.PhaseLSS

/-!
# 第四百一十二批：查找不动根（RootStable）

Tarjan 充电需要「压缩把点挂到当时的根上，树只会合并」：所以**一次查找不改变任何点的根**
（查找只是一条链上的父指针重写，链首仍是同一个根）。本批机检：

* **`PSS.rootO_compress`**：`rootO (S.compress x) v = rootO S v`
  （`compressChain_shortcut` 给出快捷关系、`Shortcut.rootO_eq` 收口）；
* **`LSS.find_rootO`**：双层状态上一次查找不动根；
* **`LSS.runFind_rootO`**：一串查找不动根（对列表归纳）。

实例：平坦态 `flat_find_root`／`flat_run_root`（根恒为自身）。

**边界（诚实）**：本批是「查找不动根」这一条；**合并侧的根迁移公式**
（`rootO (linkP p a b) v` 等于 `a` 当根是 `b`、否则不变）**未写**（需要 `linkP`
的轨道追踪）；「压缩目标树大小逐次翻倍」的跨时间计数与 `idx` 核计（`O(m α)`）仍未写；
无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 一次压缩（全链）不动任何点的根。 -/
theorem PSS.rootO_compress (S : PSS V) (x v : V) :
    rootO (S.compress x).p (S.compress x).ac v = rootO S.p S.ac v := by
  show rootO (compressChain S.p S.ac x) (S.compress x).ac v = rootO S.p S.ac v
  exact Shortcut.rootO_eq (compressChain_shortcut S.ac x) S.ac (S.compress x).ac v

/-- 双层状态上一次查找不动根。 -/
theorem LSS.find_rootO (L : LSS V) (x v : V) :
    rootO (L.find x).p (L.find x).acp v = rootO L.p L.acp v := by
  have h := Shortcut.rootO_eq (compressChain_shortcut L.acp x) L.acp (L.find x).acp v
  simpa [LSS.find_p] using h

/-- 一串查找不动根。 -/
theorem LSS.runFind_rootO (L : LSS V) (l : List V) (v : V) :
    rootO (L.runFind l).p (L.runFind l).acp v = rootO L.p L.acp v := by
  induction l generalizing L with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (L.find x)).trans (L.find_rootO x v)

end Session

/-! ## 非空实例 -/

namespace RootStableDemo

open Session

/-- 平坦态一次查找不动根。 -/
theorem flat_find_root (x v : Fin 2) :
    rootO (LSSDemo.flatLSS.find x).p (LSSDemo.flatLSS.find x).acp v
      = rootO LSSDemo.flatLSS.p LSSDemo.flatLSS.acp v :=
  LSS.find_rootO LSSDemo.flatLSS x v

/-- 平坦态一串查找不动根。 -/
theorem flat_run_root (v : Fin 2) :
    rootO (LSSDemo.flatLSS.runFind [0, 1]).p (LSSDemo.flatLSS.runFind [0, 1]).acp v
      = rootO LSSDemo.flatLSS.p LSSDemo.flatLSS.acp v :=
  LSS.runFind_rootO LSSDemo.flatLSS [0, 1] v

end RootStableDemo

end DLMST
