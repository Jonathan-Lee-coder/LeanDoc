import DLMST.Spokes
import DLMST.ExecSel

/-!
# 第三百四十一批：辐条表的**可执行**版本——显式默认边、与声明版逐点相等

第 338 批让 §3.2 的选择可执行；但辐条 `spokeOf` 在空选择上取 `Classical.arbitrary`，
整条 `spokeTable` 因此仍是 `noncomputable`。本批把默认值显式化（论文里空选择处 `σ = ⊥`）：

* `spokeOfD`：`selAtD` 的最小元，空选择时取**输入**的默认边 `dflt`（普通 `def`，可编译）；
* `spokeOfD_eq_spokeOf`：选择非空时与声明版相等——默认值不被使用，判定实例无关；
* `spokeOfD_mem`／`spokeOfD_le`／`spokeOfD_incident`／`spokeOfD_weight_le`：四条性质经桥接转移；
* `spokeTableD`：显式默认族 `dflt : V → E` 的可执行辐条表；`spokeTableD_eq_spokeTable`：
  供给（逐点非空）下与声明表**逐点相等**；
* 驱动层：`history_spoke_eq_spokeOfD`（历史辐条 = 可执行辐条）与
  `history_spokeTable_eq_spokeTableD`（历史辐条向量 = 可执行表的一行）。

**边界（诚实）**：本批去掉的是「`Classical.arbitrary` 默认值」这一非可计算成分，默认值
改为显式输入；但 (i) 等式定理仍需「选择非空」供给本身是**假设**（由 `selAt_nonempty_of_adm`
一类的数据导出，本批不产出几何内容）；(ii) `selAtD` 内含 `Finset.sort`，内核不可归约，
故 `spokeOfD` 不能靠 `decide` 求值（可编译执行，形式内容为 `def` 而非 `noncomputable def`）；
(iii) 排序比较数与 §3.4 的辐条更新记账仍未计代价；`hconn`／`hlift`／`hspokeW` 等 §3.6 义务不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [LinearOrder E] {G : WGraph V E}

/-- 可执行辐条：`selAtD` 的最小元；空选择时取显式默认边（论文的 `⊥`）。 -/
def spokeOfD (B : Finset E) (adm : E → Prop) [DecidablePred adm] (k : ℕ) (dflt : E)
    (v : V) : E :=
  if h : (selAtD G B adm k v).Nonempty then (selAtD G B adm k v).min' h else dflt

/-- 选择非空时，显式默认不影响结果：可执行辐条 = 声明辐条。 -/
theorem spokeOfD_eq_spokeOf {B : Finset E} {adm : E → Prop} [DecidablePred adm] {k : ℕ}
    {v : V} [Nonempty E] (hne : (selAt G B adm k v).Nonempty) (dflt : E) :
    spokeOfD (G := G) B adm k dflt v = spokeOf (G := G) B adm k v := by
  have hne' : (selAtD G B adm k v).Nonempty := by rwa [selAtD_eq_selAt]
  have hmemR : (selAt G B adm k v).min' hne ∈ selAtD G B adm k v := by
    rw [selAtD_eq_selAt]
    exact Finset.min'_mem _ _
  have hmemL : (selAtD G B adm k v).min' hne' ∈ selAt G B adm k v := by
    rw [← selAtD_eq_selAt]
    exact Finset.min'_mem _ _
  unfold spokeOfD spokeOf
  rw [dite_eq_left hne', dite_eq_left hne]
  exact le_antisymm (Finset.min'_le _ _ hmemR) (Finset.min'_le _ _ hmemL)

theorem spokeOfD_mem {B : Finset E} {adm : E → Prop} [DecidablePred adm] {k : ℕ} {v : V}
    [Nonempty E] (hne : (selAt G B adm k v).Nonempty) (dflt : E) :
    spokeOfD (G := G) B adm k dflt v ∈ selAt G B adm k v := by
  rw [spokeOfD_eq_spokeOf hne dflt]
  exact spokeOf_mem hne

theorem spokeOfD_le {B : Finset E} {adm : E → Prop} [DecidablePred adm] {k : ℕ} {v : V}
    [Nonempty E] (hne : (selAt G B adm k v).Nonempty) (dflt : E) {e : E}
    (he : e ∈ selAt G B adm k v) :
    spokeOfD (G := G) B adm k dflt v ≤ e := by
  rw [spokeOfD_eq_spokeOf hne dflt]
  exact spokeOf_le hne he

theorem spokeOfD_incident {B : Finset E} {adm : E → Prop} [DecidablePred adm] {k : ℕ} {v : V}
    [Nonempty E] (hne : (selAt G B adm k v).Nonempty) (dflt : E) :
    incident G v (spokeOfD (G := G) B adm k dflt v) := by
  rw [spokeOfD_eq_spokeOf hne dflt]
  exact spokeOf_incident hne

theorem spokeOfD_weight_le {B : Finset E} {adm : E → Prop} [DecidablePred adm] {k : ℕ} {v : V}
    [Nonempty E] (hw : OrderedByWeight G) (hne : (selAt G B adm k v).Nonempty) (dflt : E)
    {e : E} (he : e ∈ selAt G B adm k v) :
    G.weight (spokeOfD (G := G) B adm k dflt v) ≤ G.weight e := by
  rw [spokeOfD_eq_spokeOf hne dflt]
  exact spokeOf_weight_le hw hne he

/-- 可执行辐条向量表：默认族 `dflt : V → E` 显式给出（论文的 `⊥` 由调用方选定）。 -/
def spokeTableD {t : ℕ} (B : Fin t → Fin t → Finset E) (adm : E → Prop) [DecidablePred adm]
    (k : ℕ) (dflt : V → E) : Fin t → Fin t → V → E :=
  fun i j v => spokeOfD (G := G) (B i j) adm k (dflt v) v

/-- 供给（逐点非空）下，可执行表与声明表逐点相等——默认值不被使用。 -/
theorem spokeTableD_eq_spokeTable {t : ℕ} (B : Fin t → Fin t → Finset E) (adm : E → Prop)
    [DecidablePred adm] (k : ℕ) (dflt : V → E) [Nonempty E]
    (hne : ∀ (i j : Fin t) (v : V), (selAt G (B i j) adm k v).Nonempty) :
    spokeTableD (G := G) B adm k dflt = spokeTable (G := G) B adm k := by
  funext i j v
  exact spokeOfD_eq_spokeOf (hne i j v) (dflt v)

/-- 可执行表的条目属于该轮选择（供给下）。 -/
theorem spokeTableD_mem {t : ℕ} (B : Fin t → Fin t → Finset E) (adm : E → Prop)
    [DecidablePred adm] (k : ℕ) (dflt : V → E) [Nonempty E]
    (hne : ∀ (i j : Fin t) (v : V), (selAt G (B i j) adm k v).Nonempty)
    (i j : Fin t) (v : V) :
    spokeTableD (G := G) B adm k dflt i j v ∈ selAt G (B i j) adm k v :=
  spokeOfD_mem (hne i j v) (dflt v)

namespace DriverCall

variable [Nonempty E] {P : Finset V} {E₀ : Finset E} {t : ℕ} (R : DriverCall G P E₀ t)

/-- 驱动层：历史辐条就是可执行辐条（选择非空处，默认族任意）。 -/
theorem history_spoke_eq_spokeOfD (dflt : V → E) (b i : Fin t) (v : V)
    (hne : (selAt G (R.B b i) (admF R.roundData.F) R.quota v).Nonempty) :
    R.history.spoke b i v =
      spokeOfD (G := G) (R.B b i) (admF R.roundData.F) R.quota (dflt v) v := by
  show spokeOf (G := G) (R.B b i) (fun e => e ∉ R.roundData.F) R.quota v =
    spokeOfD (G := G) (R.B b i) (admF R.roundData.F) R.quota (dflt v) v
  rw [← spokeOfD_eq_spokeOf hne (dflt v)]

/-- 驱动层：历史辐条向量就是可执行表在该 `(block, round)` 的一行。 -/
theorem history_spokeTable_eq_spokeTableD (dflt : V → E) (b i : Fin t)
    (hne : ∀ v, (selAt G (R.B b i) (admF R.roundData.F) R.quota v).Nonempty) :
    R.history.spoke b i =
      spokeTableD (G := G) R.B (admF R.roundData.F) R.quota dflt b i := by
  funext v
  rw [history_spoke_eq_spokeOfD R dflt b i v (hne v)]
  rfl

end DriverCall

end DLMST