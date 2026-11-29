import DLMST.LSS

/-!
# 第四百零四批：证明无关性与运行模拟（TwoLayerSim）

第 403 批的 `LSS` 与投影 `LSS.toPSS` 是同一份数据（`p`、`sz`）的两种包装；但两者的
无环性**证明项不同**（`compressChain` 的 `ac` 参数参与 `dep`/`rootO`/`chainSet`），
所以状态相等不能直接 `rfl`。本批证明无环性**证明无关**，并把第 400 批的秩账搬到 `LSS`：

* **`dep_congr`**：`dep p hac x = dep p hac' x`（两者都是「首次不动点」的最小性，
  互相用 `dep_min`／`dep_fix` 排除严格大小，`omega` 收口——不碰 `Nat.find` 内部）；
* **`rootO_congr`**：`rootO p hac x = rootO p hac' x`（`dep_congr` 后 `rfl`）；
* **`chainSet_congr`**／**`compressChain_congr`**：链集与全链压缩对证明无关
  （`mem_chainSet` 逐点化 + `rootO_congr`）；
* **`dep_congr_p`**／`compress_congr_aux`：跨 `p` 的运输（`subst` 后回到同一 `p`）；
* **`runCompress_p_sz_congr`**：`S.p = T.p`、`S.sz = T.sz` ⟹ 一串查找后的 `p`/`sz`
  仍相同（对列表归纳，步进处用 `compress_congr_aux`）；
* **`costFind_congr_p`／`costRun_congr_p`**：**代价只看 `p`**（`dep` 只用 `p`），
  `S.p = T.p` ⟹ 单次与一串查找的代价相同；
* `LSS.costFind`／`LSS.costRun`（直接跑在 `LSS` 上）与 **`LSS.costRun_eq`**
  （`L.costRun l = costRun L.toPSS l`——两条运行是同一笔账）；
* **`LSS.runFind_cost`**：**`L.costRun l ≤ 2m + |V|·log₂|V|`**——第 400 批账本落到
  双层状态上（`f`/`sz` 的冻结森林不变量全程在 `LSS` 里陪跑）；
* **`LSS.runFind_p_sz`**：`runFind` 与 `runCompress L.toPSS` 的 `p`/`sz` 一致。

**边界（诚实）**：本批打通「双层状态上的查找串」的账；**合并段的运行时对接**
（`LSS.link` 与 `PSS.link` 的账、`runPhaseRank` 在 `LSS` 上重启）**未写**；
`idx` 沿层记账与 `T(m,r)` 会合仍未写；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 无环性证明无关 -/

/-- `dep` 与无环性证明无关（首次不动点最小性）。 -/
theorem dep_congr {p : V → V} (hac hac' : OrbitAcyclic p) (x : V) :
    dep p hac x = dep p hac' x := by
  have h1 : dep p hac x ≤ dep p hac' x := by
    by_contra hlt
    exact dep_min hac x (by omega) (dep_fix hac' x)
  have h2 : dep p hac' x ≤ dep p hac x := by
    by_contra hlt
    exact dep_min hac' x (by omega) (dep_fix hac x)
  omega

/-- 根与无环性证明无关。 -/
theorem rootO_congr {p : V → V} (hac hac' : OrbitAcyclic p) (x : V) :
    rootO p hac x = rootO p hac' x := by
  show orbit p (dep p hac x) x = orbit p (dep p hac' x) x
  rw [dep_congr hac hac' x]

/-- 链集与无环性证明无关。 -/
theorem chainSet_congr {p : V → V} (hac hac' : OrbitAcyclic p) (x : V) :
    chainSet p hac x = chainSet p hac' x := by
  ext z
  constructor
  · intro hz
    obtain ⟨k, hk, hkv⟩ := (mem_chainSet hac x z).mp hz
    exact (mem_chainSet hac' x z).mpr
      ⟨k, by rw [← dep_congr hac hac' x]; exact hk, hkv⟩
  · intro hz
    obtain ⟨k, hk, hkv⟩ := (mem_chainSet hac' x z).mp hz
    exact (mem_chainSet hac x z).mpr
      ⟨k, by rw [dep_congr hac hac' x]; exact hk, hkv⟩

/-- 全链压缩与无环性证明无关。 -/
theorem compressChain_congr {p : V → V} (hac hac' : OrbitAcyclic p) (x : V) :
    compressChain p hac x = compressChain p hac' x := by
  funext z
  show (if z ∈ chainSet p hac x then rootO p hac x else p z)
      = (if z ∈ chainSet p hac' x then rootO p hac' x else p z)
  rw [chainSet_congr hac hac' x, rootO_congr hac hac' x]

/-- 跨 `p` 的 `dep` 运输。 -/
theorem dep_congr_p {p q : V → V} (hpq : p = q) (hac : OrbitAcyclic p)
    (hac' : OrbitAcyclic q) (x : V) : dep p hac x = dep q hac' x := by
  subst hpq
  exact dep_congr hac hac' x

/-- 跨 `p` 的压缩运输。 -/
theorem compress_congr_aux {p q : V → V} (hpq : p = q) (hac : OrbitAcyclic p)
    (hac' : OrbitAcyclic q) (x : V) :
    compressChain p hac x = compressChain q hac' x := by
  subst hpq
  exact compressChain_congr hac hac' x

/-! ## 运行对 `p` 的一致性 -/

/-- 一串查找的 `p`/`sz` 只取决于起始 `p`/`sz`。 -/
theorem runCompress_p_sz_congr {S T : PSS V} (hp : S.p = T.p) (hs : S.sz = T.sz)
    (l : List V) :
    (runCompress S l).p = (runCompress T l).p ∧
    (runCompress S l).sz = (runCompress T l).sz := by
  induction l generalizing S T with
  | nil =>
    exact ⟨by simpa [runCompress] using hp, by simpa [runCompress] using hs⟩
  | cons x xs ih =>
    have hp' : (S.compress x).p = (T.compress x).p := by
      simpa [PSS.compress] using compress_congr_aux hp S.ac T.ac x
    have hs' : (S.compress x).sz = (T.compress x).sz := by
      simpa [PSS.compress] using hs
    simpa [runCompress] using ih hp' hs'

/-- 单次查找代价只看 `p`。 -/
theorem costFind_congr_p {S T : PSS V} (hp : S.p = T.p) (x : V) :
    costFind S x = costFind T x := by
  show dep S.p S.ac x + 1 = dep T.p T.ac x + 1
  exact congrArg (· + 1) (dep_congr_p hp S.ac T.ac x)

/-- 一串查找代价只看 `p`。 -/
theorem costRun_congr_p {S T : PSS V} (hp : S.p = T.p) (l : List V) :
    costRun S l = costRun T l := by
  induction l generalizing S T with
  | nil => simp [costRun]
  | cons x xs ih =>
    have hp' : (S.compress x).p = (T.compress x).p := by
      simpa [PSS.compress] using compress_congr_aux hp S.ac T.ac x
    show costFind S x + costRun (S.compress x) xs
        = costFind T x + costRun (T.compress x) xs
    rw [costFind_congr_p hp x, ih hp']

/-- 查找串后 `p`/`sz` 与投影 `PSS` 的运行一致。 -/
theorem LSS.runFind_p_sz (L : LSS V) (l : List V) :
    (L.runFind l).p = (runCompress L.toPSS l).p ∧
    (L.runFind l).sz = (runCompress L.toPSS l).sz := by
  induction l generalizing L with
  | nil =>
    exact ⟨by simp [LSS.runFind, runCompress, LSS.toPSS],
           by simp [LSS.runFind, runCompress, LSS.toPSS]⟩
  | cons x xs ih =>
    have hp : ((L.find x).toPSS).p = ((L.toPSS).compress x).p := by
      simp [LSS.toPSS, LSS.find, PSS.compress]
    have hsz : ((L.find x).toPSS).sz = ((L.toPSS).compress x).sz := by
      simp [LSS.toPSS, LSS.find, PSS.compress]
    obtain ⟨hb1, hb2⟩ :=
      runCompress_p_sz_congr (S := (L.find x).toPSS) (T := (L.toPSS).compress x) hp hsz xs
    obtain ⟨h1, h2⟩ := ih (L.find x)
    refine ⟨?_, ?_⟩
    · simpa [LSS.runFind, runCompress] using h1.trans hb1
    · simpa [LSS.runFind, runCompress] using h2.trans hb2

/-! ## 账本落到 `LSS` -/

/-- `LSS` 上的一次查找代价。 -/
noncomputable def LSS.costFind (L : LSS V) (x : V) : ℕ := dep L.p L.acp x + 1

/-- `LSS` 上一串查找的总代价（状态随查找推进）。 -/
noncomputable def LSS.costRun (L : LSS V) : List V → ℕ
  | [] => 0
  | x :: xs => L.costFind x + (L.find x).costRun xs

/-- `LSS` 的运行与投影 `PSS` 的运行是同一笔账。 -/
theorem LSS.costRun_eq (L : LSS V) (l : List V) :
    L.costRun l = Session.costRun L.toPSS l := by
  induction l generalizing L with
  | nil => simp [LSS.costRun, Session.costRun]
  | cons x xs ih =>
    have h1 : L.costFind x = Session.costFind L.toPSS x := by
      show dep L.p L.acp x + 1 = dep L.toPSS.p L.toPSS.ac x + 1
      exact congrArg (· + 1) (dep_congr_p (by simp [LSS.toPSS]) L.acp L.toPSS.ac x)
    have h2 : (L.find x).costRun xs = Session.costRun ((L.toPSS).compress x) xs := by
      rw [ih (L.find x)]
      exact costRun_congr_p (by simp [LSS.toPSS, LSS.find, PSS.compress]) xs
    show L.costFind x + (L.find x).costRun xs
        = Session.costFind L.toPSS x + Session.costRun (L.toPSS.compress x) xs
    rw [h1, h2]

/-- **双层状态上的总账**：`m` 次查找 `≤ 2m + |V|·log₂|V|`。 -/
theorem LSS.runFind_cost (L : LSS V) (l : List V) :
    L.costRun l ≤ 2 * l.length + Fintype.card V * Nat.log2 (Fintype.card V) := by
  rw [LSS.costRun_eq L l]
  exact run_cost_le L.toPSS l

end Session

/-! ## 非空实例：`Fin 2` 平坦双层状态 -/

namespace TwoLayerSimDemo

open Session

/-- 空查找串代价为 0。 -/
theorem flatLSS_cost_nil : LSSDemo.flatLSS.costRun [] = 0 := rfl

/-- `[0, 1]` 两次查找的总账（`≤ 2·2 + 2`）。 -/
theorem flatLSS_ledger :
    LSSDemo.flatLSS.costRun [0, 1]
      ≤ 2 * ([0, 1] : List (Fin 2)).length
        + Fintype.card (Fin 2) * Nat.log2 (Fintype.card (Fin 2)) :=
  LSS.runFind_cost LSSDemo.flatLSS [0, 1]

end TwoLayerSimDemo

end DLMST
