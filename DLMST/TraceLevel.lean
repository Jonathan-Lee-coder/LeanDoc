import DLMST.LSSRun
import DLMST.LevelWindow

/-!
# 第四百一十一批：轨迹上每点的规模与层只升（TraceLevel）

Tarjan 充电的**时间方向**骨架：一次查找不动 `sz`，一次合并只让被挂根的规模变大；
所以**每个顶点自己的规模（从而层）沿整条轨迹单调不减**。本批机检：

* **`sizeLink_self_le`**：`sz v ≤ sizeLink sz a b v`（只有 `v = a` 之支变长）；
* `sizeLink_pos`：规模表逐点 ≥ 1 在合并后保持；
* **`lev_mono_table`**：**跨规模表**的层单调（`sz ≤ sz'` 逐点 ⟹ `lev sz v ≤ lev sz' v`；
  第 387 批 `lev_mono` 只处理同一表的两个点，这里是两个表的同一个点）；
* **`lev_sizeLink_ge`**：合并不降任何点的层；
* **`LTrace.sz_mono`**／**`LTrace.lev_mono`**：沿任意轨迹（查找串＋合并）逐点规模与层不减；
* **`LTrace.lev_between`**：每个点的层全程夹在 `[lev 初, log* |V|]` 内。

实例：`flat_trace_lev`（空轨迹）；**`demo_lev_strict`**（平坦态上合并 `1 ↦ 0` 后，
点 `0` 的层从 `0` **真的升到** `1`——非空洞）。

**边界（诚实）**：本批是「层只升」的**跨状态**版本（时间骨架），不是 Tarjan 的
`idx` 充电本体：把「层不变的访问摊到索引上」的核计（`T(m,r)` 递推）仍未写；
第 400 批已机检排除两条自然猜想；无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 合并只让被挂根的规模变大。 -/
theorem sizeLink_self_le (sz : V → ℕ) (a b v : V) : sz v ≤ sizeLink sz a b v := by
  by_cases h : v = a
  · subst h
    rw [sizeLink_a]
    exact Nat.le_add_right _ _
  · simp [sizeLink, h]

/-- 合并保持「逐点 ≥ 1」。 -/
theorem sizeLink_pos {sz : V → ℕ} (hpos : ∀ u, 1 ≤ sz u) (a b : V) :
    ∀ u, 1 ≤ sizeLink sz a b u :=
  fun u => le_trans (hpos u) (sizeLink_self_le sz a b u)

/-- **跨规模表的层单调**：逐点 `sz ≤ sz'` ⟹ 同一点的层不减。 -/
theorem lev_mono_table {sz sz' : V → ℕ} (h : ∀ u, sz u ≤ sz' u) (hpos : ∀ u, 1 ≤ sz u)
    (v : V) : lev sz v ≤ lev sz' v := by
  have hm : lev sz v ≤ sz v := lev_le sz v
  have hk : lev sz v ≤ sz' v := le_trans hm (h v)
  have hP : tpow (lev sz v) ≤ sz' v := le_trans (lev_spec (hpos v)) (h v)
  exact Nat.le_findGreatest hk hP

/-- 合并不降任何点的层。 -/
theorem lev_sizeLink_ge {sz : V → ℕ} (hpos : ∀ u, 1 ≤ sz u) (a b v : V) :
    lev sz v ≤ lev (sizeLink sz a b) v :=
  lev_mono_table (fun u => sizeLink_self_le sz a b u) hpos v

/-- 轨迹上每点的规模只增。 -/
theorem LTrace.sz_mono {L L' : LSS V} (t : LTrace L L') :
    ∀ v, L.sz v ≤ L'.sz v := by
  induction t with
  | nil L => intro v; exact le_rfl
  | finds L l rest ih =>
    intro v
    have h1 : L.sz v ≤ (L.runFind l).sz v := by rw [LSS.runFind_sz]
    exact le_trans h1 (ih v)
  | links L a b ha hb hab hle hcard rest ih =>
    intro v
    have h1 : L.sz v ≤ (L.link a b ha hb hab hle hcard).sz v := by
      rw [LSS.link_sz]
      exact sizeLink_self_le L.sz a b v
    exact le_trans h1 (ih v)

/-- 轨迹上每点的层只升。 -/
theorem LTrace.lev_mono {L L' : LSS V} (t : LTrace L L') :
    ∀ v, lev L.sz v ≤ lev L'.sz v := by
  induction t with
  | nil L => intro v; exact le_rfl
  | finds L l rest ih =>
    intro v
    have h1 : lev L.sz v = lev (L.runFind l).sz v := by rw [LSS.runFind_sz]
    rw [h1]
    exact ih v
  | links L a b ha hb hab hle hcard rest ih =>
    intro v
    have h1 : lev L.sz v ≤ lev (L.link a b ha hb hab hle hcard).sz v := by
      rw [LSS.link_sz]
      exact lev_sizeLink_ge (fun u => L.sinv.pos u) a b v
    exact le_trans h1 (ih v)

/-- 每个点的层沿整条轨迹只升，且终态仍 ≤ `log* |V|`。 -/
theorem LTrace.lev_between {L L' : LSS V} (t : LTrace L L') (v : V) :
    lev L.sz v ≤ lev L'.sz v ∧ lev L'.sz v ≤ lgStar (Fintype.card V) :=
  ⟨t.lev_mono v, L'.toPSS.lev_le v⟩

end Session

/-! ## 非空实例 -/

namespace TraceLevelDemo

open Session

/-- 空轨迹上的层夹逼。 -/
theorem flat_trace_lev (v : Fin 2) :
    lev LSSDemo.flatLSS.sz v ≤ lev LSSDemo.flatLSS.sz v ∧
      lev LSSDemo.flatLSS.sz v ≤ lgStar (Fintype.card (Fin 2)) :=
  LTrace.lev_between (LTrace.nil LSSDemo.flatLSS) v

/-- 平坦态上合并 `1 ↦ 0` 后，点 `0` 的层从 `0` 真升到 `1`。 -/
theorem demo_lev_strict :
    lev LSSDemo.flatLSS.sz (0 : Fin 2) <
      lev (LSSDemo.flatLSS.link 0 1 LSSRunDemo.flat_root0 LSSRunDemo.flat_root1
        LSSRunDemo.flat_ne LSSRunDemo.flat_le LSSRunDemo.flat_card).sz (0 : Fin 2) := by
  have h1 : lev LSSDemo.flatLSS.sz (0 : Fin 2) = 0 :=
    lev_eq_of (v := (0 : Fin 2)) (k := 0) (by decide) (by decide)
  have hfun : (LSSDemo.flatLSS.link 0 1 LSSRunDemo.flat_root0 LSSRunDemo.flat_root1
      LSSRunDemo.flat_ne LSSRunDemo.flat_le LSSRunDemo.flat_card).sz
      = fun z : Fin 2 => if z = 0 then 2 else 1 := by
    rw [LSS.link_sz]
    funext z
    fin_cases z
    · show (if (0 : Fin 2) = 0 then SizeLevDemo.flatS 0 + SizeLevDemo.flatS 1
        else SizeLevDemo.flatS 0) = 2
      rw [if_pos rfl]
      rfl
    · show (if (1 : Fin 2) = 0 then SizeLevDemo.flatS 0 + SizeLevDemo.flatS 1
        else SizeLevDemo.flatS 1) = 1
      rw [if_neg (by decide)]
      rfl
  have h2 : lev (LSSDemo.flatLSS.link 0 1 LSSRunDemo.flat_root0 LSSRunDemo.flat_root1
      LSSRunDemo.flat_ne LSSRunDemo.flat_le LSSRunDemo.flat_card).sz (0 : Fin 2) = 1 := by
    rw [hfun]
    exact lev_eq_of (v := (0 : Fin 2)) (k := 1) (by decide) (by decide)
  rw [h1, h2]
  exact Nat.zero_lt_one

/-- 合并轨迹的层单调（`≤` 形，供上例的严格性对照）。 -/
theorem demo_trace_mono (v : Fin 2) :
    lev LSSDemo.flatLSS.sz v ≤
      lev (LSSDemo.flatLSS.link 0 1 LSSRunDemo.flat_root0 LSSRunDemo.flat_root1
        LSSRunDemo.flat_ne LSSRunDemo.flat_le LSSRunDemo.flat_card).sz v :=
  LTrace.lev_mono
    (LTrace.links LSSDemo.flatLSS 0 1 LSSRunDemo.flat_root0 LSSRunDemo.flat_root1
      LSSRunDemo.flat_ne LSSRunDemo.flat_le LSSRunDemo.flat_card
      (LTrace.nil _)) v

end TraceLevelDemo

end DLMST
