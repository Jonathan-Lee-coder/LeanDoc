import DLMST.TwoLayer
import DLMST.RankGrad

/-!
# 第四百零三批：双层运行状态 `LSS`（TwoLayerState）

第 402 批证了快捷关系在两种操作下存活；本批把**三个不变量打包成运行状态**：

* **`LSS`** = 冻结合并森林 `f`（无环、`SizeInv f sz`、`MassInv f sz`）＋ 快捷指针 `p`
  （`Shortcut f p`）。`p` 的无环性由 `Shortcut.acyclic` 机械导出（`LSS.acp`）；
* **`LSS.find`**：只把 `p` 换成全链压缩 `compressChain p acp x`——`f`、`sz`、两个
  规模不变量一步不动（`MassInv` 挂在冻结森林上，压缩不碰它——这正是第 398 批
  `mass_compress_fails` 给出的教训）；
* **`LSS.link`**：按大小合并——`f := linkP f a b`、`sz := sizeLink sz a b`（`SizeInv`
  由 `sizeLink_linkP_sizeInv`、`MassInv` 由 `MassInv_linkP` 承接），`p := linkP p a b`
  （快捷层由 `Shortcut.linkP` 承接）；
* `LSS.toPSS`：把快捷层投影成第 390 批的 `PSS`（`SizeInv p sz` 由
  `sizeInv_of_shortcut` 传输）——于是第 400/401 批的秩账可直接在这个投影上运行；
* 访问式（`find_p`／`find_f`／`find_sz`／`link_p`／`link_f`／`link_sz`／`toPSS_p`／
  `toPSS_sz`）与 `runFind`（一串查找的状态推进）＋`runFind_f_sz`（`f`、`sz` 全程不动）；
* 非空实例 `flatLSS`（`Fin 2` 平坦层）：`MassInv` 机检（`flat_mass`），合并 `1 ↦ 0`
  后三不变量同时成立（`flatLSS_link_*` 与 `flatLSS_link_mass`）。

**边界（诚实）**：`LSS` 的 `find`/`link` 只是**状态迁移**；「`LSS.runFind` 与
`runCompress L.toPSS` 的 `p`/`sz` 一致」这条模拟引理需要 `dep` 与压缩对无环性**证明
无关**（`dep_congr` 一族），**未写**（下一批）；`idx` 沿层记账与 `T(m,r)` 会合仍未写；
义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 双层运行状态：冻结森林（无环＋两个规模不变量）＋快捷指针。 -/
structure LSS (V : Type*) [Fintype V] where
  f : V → V
  acf : OrbitAcyclic f
  sz : V → ℕ
  sinv : SizeInv f sz
  mass : MassInv f sz
  p : V → V
  hsc : Shortcut f p

/-- 快捷层的无环性（机械导出）。 -/
theorem LSS.acp (L : LSS V) : OrbitAcyclic L.p := Shortcut.acyclic L.hsc L.acf

/-- 查找：只压缩快捷层，冻结森林与规模表不动。 -/
noncomputable def LSS.find (L : LSS V) (x : V) : LSS V :=
  ⟨L.f, L.acf, L.sz, L.sinv, L.mass,
    compressChain L.p L.acp x,
    shortcut_compressChain L.hsc L.acf L.acp x⟩

/-- 按大小合并：两层同时转挂；三个不变量分别承接。 -/
noncomputable def LSS.link (L : LSS V) (a b : V) (ha : L.f a = a) (hb : L.f b = b)
    (hab : a ≠ b) (hle : L.sz b ≤ L.sz a) (hcard : L.sz a + L.sz b ≤ Fintype.card V) :
    LSS V :=
  ⟨linkP L.f a b, linkAcyclic L.acf ha hab, sizeLink L.sz a b,
    sizeLink_linkP_sizeInv L.sinv ha hb hab hle hcard,
    MassInv_linkP L.mass ha hb hab,
    linkP L.p a b,
    Shortcut.linkP L.hsc hb hab⟩

/-- 把快捷层投影成 `PSS`（第 400/401 批的秩账在它上面运行）。 -/
def LSS.toPSS (L : LSS V) : PSS V :=
  ⟨L.p, L.acp, L.sz, sizeInv_of_shortcut L.hsc L.acf L.sinv⟩

/-! ## 访问式 -/

theorem LSS.find_p (L : LSS V) (x : V) :
    (L.find x).p = compressChain L.p L.acp x := rfl

theorem LSS.find_f (L : LSS V) (x : V) : (L.find x).f = L.f := rfl

theorem LSS.find_sz (L : LSS V) (x : V) : (L.find x).sz = L.sz := rfl

theorem LSS.link_p (L : LSS V) (a b : V) (ha : L.f a = a) (hb : L.f b = b)
    (hab : a ≠ b) (hle : L.sz b ≤ L.sz a) (hcard : L.sz a + L.sz b ≤ Fintype.card V) :
    (L.link a b ha hb hab hle hcard).p = linkP L.p a b := rfl

theorem LSS.link_f (L : LSS V) (a b : V) (ha : L.f a = a) (hb : L.f b = b)
    (hab : a ≠ b) (hle : L.sz b ≤ L.sz a) (hcard : L.sz a + L.sz b ≤ Fintype.card V) :
    (L.link a b ha hb hab hle hcard).f = linkP L.f a b := rfl

theorem LSS.link_sz (L : LSS V) (a b : V) (ha : L.f a = a) (hb : L.f b = b)
    (hab : a ≠ b) (hle : L.sz b ≤ L.sz a) (hcard : L.sz a + L.sz b ≤ Fintype.card V) :
    (L.link a b ha hb hab hle hcard).sz = sizeLink L.sz a b := rfl

theorem LSS.toPSS_p (L : LSS V) : L.toPSS.p = L.p := rfl

theorem LSS.toPSS_sz (L : LSS V) : L.toPSS.sz = L.sz := rfl

/-! ## 一串查找：`f` 与 `sz` 全程不动 -/

/-- 按序执行一串查找（状态随查找推进）。 -/
noncomputable def LSS.runFind (L : LSS V) : List V → LSS V
  | [] => L
  | x :: xs => (L.find x).runFind xs

theorem LSS.runFind_f (L : LSS V) (l : List V) : (L.runFind l).f = L.f := by
  induction l generalizing L with
  | nil => rfl
  | cons x xs ih => exact (ih (L.find x)).trans (LSS.find_f L x)

theorem LSS.runFind_sz (L : LSS V) (l : List V) : (L.runFind l).sz = L.sz := by
  induction l generalizing L with
  | nil => rfl
  | cons x xs ih => exact (ih (L.find x)).trans (LSS.find_sz L x)

end Session

/-! ## 非空实例：`Fin 2` 平坦层 -/

namespace LSSDemo

open Session

/-- 平坦层满足子树语义：`desc = {v}`，规模全 1。 -/
theorem flat_mass : MassInv SizeLevDemo.flatP SizeLevDemo.flatS := by
  intro v
  have hsingle : desc SizeLevDemo.flatP v = {v} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨?_, ?_⟩
    · rw [mem_desc]
      exact ⟨0, rfl⟩
    · intro w hw
      rw [mem_desc] at hw
      obtain ⟨k, hk⟩ := hw
      have hfix : orbit SizeLevDemo.flatP k w = w :=
        orbit_of_fix SizeLevDemo.flatP rfl k
      exact hfix.symm.trans hk
  rw [hsingle, Finset.card_singleton]
  simp [SizeLevDemo.flatS]

/-- 平坦双层状态。 -/
def flatLSS : LSS (Fin 2) :=
  ⟨SizeLevDemo.flatP, SizeLevDemo.flatAcyclic, SizeLevDemo.flatS, SizeLevDemo.flatInv,
    flat_mass, SizeLevDemo.flatP, Shortcut.of_eq rfl⟩

/-- 查找后规模表不动。 -/
theorem flatLSS_find_sz : (flatLSS.find 0).sz = SizeLevDemo.flatS := rfl

/-- 合并 `1 ↦ 0` 后的规模表。 -/
theorem flatLSS_link_sz :
    (flatLSS.link 0 1 rfl rfl (by decide) (by decide) (by decide)).sz
      = sizeLink SizeLevDemo.flatS 0 1 := rfl

/-- 合并后子树语义仍成立（`MassInv` 承接的实例面）。 -/
theorem flatLSS_link_mass :
    MassInv (linkP SizeLevDemo.flatP 0 1) (sizeLink SizeLevDemo.flatS 0 1) :=
  (flatLSS.link 0 1 rfl rfl (by decide) (by decide) (by decide)).mass

/-- 合并后快捷层仍是快捷层（`Shortcut` 承接的实例面）。 -/
theorem flatLSS_link_sc :
    Shortcut (linkP SizeLevDemo.flatP 0 1) (linkP SizeLevDemo.flatP 0 1) :=
  (flatLSS.link 0 1 rfl rfl (by decide) (by decide) (by decide)).hsc

end LSSDemo

end DLMST
