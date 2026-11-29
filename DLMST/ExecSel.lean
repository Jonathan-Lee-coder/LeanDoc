import DLMST.ChildListing
import DLMST.SelBridge
import DLMST.DriverCanon

/-!
# 第三百三十八批：选择的**可执行**版本——`adm` 可判定时的 `repsAtD`／`sortRepsD`／`selAtD`

第 305 批的 `selAt`（排序截断）是 `noncomputable`：其过滤谓词 `IsRep` 的可判定性取
`Classical`，因此 §3.2 的选择只能作为**声明**而非可执行代码。本批把可判定性显式化：

* `instDecidableIncident`：`incident` 定义在 `def` 后面，类型类检索不会展开它，故显式注册
  由 `DecidableEq V` 计算出的判定实例——`BvD` 因此是可执行的 `def`（声明版 `Bv` 仍是
  `noncomputable`）；
* `repsAtD`／`sortRepsD`／`selAtD`：在 `[DecidablePred adm]` 下与声明版本同体的
  **可计算定义**（`def`，不是 `noncomputable def`）；
* `repsAtD_eq_repsAt`／`sortRepsD_eq_sortReps`／`selAtD_eq_selAt`：与声明版本相等
  （可判定性实例不影响结果，`Finset.filter_inst_congr`）；于是第 290–305 批关于
  `selAt` 的一切语义结论（`selAt_eq_selAnswer`、`selAt_eq_selRec`、计数）都适用于可执行版本；
* 驱动层的 `adm` 是 `admF R.roundData.F`（即 `e ∉ F`）——**天然可判定**（`Finset` 成员
  判定取反），故 `DriverCall.selAtD_B` 直接把驱动的声明选择换成可执行选择；
* 具体见证：`Gpar4` 上 `repsAtD` 的成员资格由内核求值（`decide`：`0` 是代表、`1` 不是）。

**边界（诚实）**：`Finset.sort` 在内核不可归约（其可判定相等走 `Bool` 反射），所以
`selAtD` 的整集等式不能靠 `decide` 直接求值，只能给成员资格/桥接引理；辐条 `spokeOf`
在空选择上取 `Classical.arbitrary`（非可执行默认值），所以**整条** `spokeTable` 仍不可
执行；要闭合需要把「空选择」情形由供给（`hsupply`）排除并给出显式默认元素。`selAt` 的
排序比较数未计账（第 292 批的 `selRec` 才带代价）；`hconn`／`hspokeW`／`hproj`／`hret`／
`hsub`／`hBfroz` 与 B2 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- `incident` 的可判定性（`DecidableEq V` 计算得到）：类型类检索不展开普通 `def`，
所以要显式注册，否则 `filter` 会退回 `Classical`。 -/
instance instDecidableIncident (G₁ : WGraph V E) (v : V) (e : E) :
    Decidable (incident G₁ v e) :=
  inferInstanceAs (Decidable (G₁.src e = v ∨ G₁.dst e = v))

/-- 两个可判定性实例给出的过滤结果相同（实例只是证明无关的判定数据）。 -/
theorem Finset.filter_inst_congr {α : Type*} (s : Finset α) (p : α → Prop)
    (h₁ h₂ : DecidablePred p) :
    @Finset.filter α p h₁ s = @Finset.filter α p h₂ s := by
  ext a
  simp only [Finset.mem_filter]

/-- 可执行的逐顶点入射集。 -/
def BvD (G : WGraph V E) (v : V) (B : Finset E) : Finset E :=
  B.filter fun e => incident G v e

theorem BvD_eq_Bv (v : V) (B : Finset E) : BvD G v B = Bv G v B := by
  unfold BvD Bv
  exact Finset.filter_inst_congr B (fun e => incident G v e) _ _

/-- `IsRep` 在 `adm` 可判定时本身可判定。 -/
instance instDecidableIsRep (v : V) (adm : E → Prop) [DecidablePred adm]
    (U : Finset E) (e : E) : Decidable (IsRep (other G v) adm U e) := by
  unfold IsRep
  infer_instance

/-- 可执行的代表集：`adm` 可判定时用它的判定实例过滤。 -/
def repsAtD (G : WGraph V E) (B : Finset E) (adm : E → Prop) [DecidablePred adm]
    (v : V) : Finset E :=
  (BvD G v B).filter (fun e => IsRep (other G v) adm (BvD G v B) e)

/-- 可执行的代表序列（同一环境序排序）。 -/
def sortRepsD (G : WGraph V E) (B : Finset E) (adm : E → Prop) [DecidablePred adm]
    (v : V) : List E :=
  (repsAtD G B adm v).sort (fun a b : E => a ≤ b)

/-- 可执行的逐顶点选择：`k` 个最轻代表。 -/
def selAtD (G : WGraph V E) (B : Finset E) (adm : E → Prop) [DecidablePred adm]
    (k : ℕ) (v : V) : Finset E :=
  (sortRepsD G B adm v).take k |>.toFinset

theorem repsAtD_eq_repsAt (B : Finset E) (adm : E → Prop) [DecidablePred adm] (v : V) :
    repsAtD G B adm v = repsAt G B adm v := by
  unfold repsAtD repsAt
  rw [BvD_eq_Bv]
  exact Finset.filter_inst_congr (Bv G v B)
    (fun e => IsRep (other G v) adm (Bv G v B) e) _ _

theorem sortRepsD_eq_sortReps (B : Finset E) (adm : E → Prop) [DecidablePred adm] (v : V) :
    sortRepsD G B adm v = sortReps G B adm v := by
  unfold sortRepsD sortReps
  rw [repsAtD_eq_repsAt]

theorem selAtD_eq_selAt (B : Finset E) (adm : E → Prop) [DecidablePred adm] (k : ℕ) (v : V) :
    selAtD G B adm k v = selAt G B adm k v := by
  unfold selAtD selAt
  rw [sortRepsD_eq_sortReps]

/-- 驱动器的 `adm`：不在给定森林里。 -/
abbrev admF (F' : Finset E) : E → Prop := fun e => e ∉ F'

/-- `admF` 可执行地可判定（`Finset` 成员判定取反）。 -/
@[instance_reducible]
def instDecidablePredAdmF (F' : Finset E) : DecidablePred (admF F') :=
  fun e => inferInstanceAs (Decidable (e ∉ F'))

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverCall G P E₀ t)

/-- 驱动层：声明的辐条选择 = 可执行的辐条选择。 -/
theorem selAtD_B (b i : Fin t) (v : V) :
    selAtD G (R.B b i) (admF R.roundData.F) R.quota v =
      selAt G (R.B b i) (admF R.roundData.F) R.quota v :=
  selAtD_eq_selAt ..

end DriverCall

end

/-! ## 内核求值见证 -/

/-- `Gpar4` 上可执行代表集求值：最轻代表 `0` 属于它。 -/
theorem repsAtD_Gpar4_mem0 :
    (0 : Fin 4) ∈ repsAtD Gpar4 (Finset.univ : Finset (Fin 4)) (fun _ => True)
      (0 : Fin 2) := by
  decide

/-- `Gpar4` 上可执行代表集求值：次轻的 `1` 不是代表（被 `0` 压过）。 -/
theorem repsAtD_Gpar4_not_mem1 :
    ¬ ((1 : Fin 4) ∈ repsAtD Gpar4 (Finset.univ : Finset (Fin 4)) (fun _ => True)
      (0 : Fin 2)) := by
  decide

end DLMST