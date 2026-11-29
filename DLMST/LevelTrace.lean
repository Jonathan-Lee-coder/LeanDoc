import DLMST.IdxTrace
import DLMST.MassRoots
import DLMST.LevelFn

/-!
# 第四百二十二批：层函数沿轨迹不减、根的层计数（LevelTrace）

第 421 批把 Tarjan `idx` 推到轨迹层；本批处理它的「底座」**层函数 `lev`**（塔阈值
层），并给出 α 记账真正需要的**计数引理**：

* **`lev_mono_of_le`**：两函数版层单调（`sz u ≤ sz' w` 且 `1 ≤ sz u` ⟹
  `lev sz u ≤ lev sz' w`）；
* **`PSS.szp_le_card`**：任意状态、任意点，**父的规模 ≤ `|V|`**（根处 `card_le`，
  非根处 `sz_orbit_le_root`——第 421 批 `prk_le_card` 的规模版）；
* **`PSS.level_compress_ge`／`PSS.level_link_ge`／`PSS.level_runCompress_ge`**：
  压缩与合并不降任何点的父层；**`LSS.level_find_ge`／`LSS.level_runFind_ge`**、
  **`LTrace.level_nondec`**：任意交错轨迹上**父层不减**；
* **`LTrace.level_le_lgStar`**：末态父层 ≤ `log* |V|`；
* **`roots_level_card_mul_le`**：`tpow k · #{根 : sz ≥ tpow k} ≤ |V|`——根的后代
  划分（第 397 批 `roots_sum_eq`）＋每个计数根的 `desc` 不少于 `tpow k`；
  **`roots_level_card_le_div`**：`#{根 : sz ≥ tpow k} ≤ |V| / tpow k`。

实例（`Fin 8` 链 `2→1→0`）：**`demo_ld_level_before = 1`**（旧父 `1` 规模 `2`）、
**`demo_ld_level_after = 2`**（新父 `0` 规模 `8`）——一次有效压缩使父层从 1 升到 2
（`demo_level_strict`）；`demo_level_nondec`、`demo_level_le_lgStar`；
`demo_roots_level = 1`（根集 `{0}` 中规模 ≥ `tpow 2 = 4` 者恰 1 个）与两条计数界。

**边界（诚实）**：这是 α 记账的**层单调 + 根的层计数**；把「同层扫描的压缩次数」
按层逐个折算成 `O(m α)` 的**分摊 telescoping**（每次查找代价 ≤ `1 +` 层势增量的
α 折算）仍未写；本批不含 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **两函数版层单调**：规模不减 ⟹ 层不减。 -/
theorem lev_mono_of_le {sz sz' : V → ℕ} {u w : V} (h : sz u ≤ sz' w) (h1 : 1 ≤ sz u) :
    lev sz u ≤ lev sz' w := by
  have hP : tpow (lev sz u) ≤ sz' w := le_trans (lev_spec h1) h
  have hk : lev sz u ≤ sz' w := le_trans (lev_le sz u) h
  exact Nat.le_findGreatest hk hP

/-- 任意状态、任意点：父的规模 ≤ `|V|`。 -/
theorem PSS.szp_le_card (S : PSS V) (v : V) : S.sz (S.p v) ≤ Fintype.card V := by
  by_cases hp : S.p v = v
  · rw [hp]
    exact S.inv.card_le v hp
  · have hdep : 1 ≤ dep S.p S.ac v := by
      have := dep_ne_zero_of_nonfix S.ac hp
      omega
    have h := sz_orbit_le_root S.inv S.ac v (k := 1) hdep
    rw [orbit_one] at h
    exact le_trans h (S.inv.card_le _ (rootO_fix S.ac v))

/-- **全链压缩不降父层**。 -/
theorem PSS.level_compress_ge (S : PSS V) (x v : V) :
    lev S.sz (S.p v) ≤ lev (S.compress x).sz ((S.compress x).p v) := by
  refine lev_mono_of_le (sz := S.sz) (sz' := (S.compress x).sz) ?_ (S.inv.pos (S.p v))
  show S.sz (S.p v) ≤ S.sz ((S.compress x).p v)
  by_cases hmem : v ∈ chainSet S.p S.ac x
  · by_cases hne : S.p v = rootO S.p S.ac x
    · rw [PSS.compress_p_mem S hmem, ← hne]
    · obtain ⟨k, hk, rfl⟩ := (mem_chainSet S.ac x v).mp hmem
      rw [PSS.compress_p_mem S hmem]
      have hp : S.p (orbit S.p k x) = orbit S.p (k + 1) x := (orbit_succ S.p k x).symm
      rw [hp]
      exact sz_orbit_le_root S.inv S.ac x (k := k + 1) (by omega)
  · rw [S.compress_p_not_mem hmem]

/-- **按大小合并不降父层**。 -/
theorem PSS.level_link_ge (S : PSS V) (a b : V) (ha : S.p a = a) (hb : S.p b = b)
    (hab : a ≠ b) (hle : S.sz b ≤ S.sz a) (hcard : S.sz a + S.sz b ≤ Fintype.card V) (v : V) :
    lev S.sz (S.p v) ≤ lev (S.link a b ha hb hab hle hcard).sz
      ((S.link a b ha hb hab hle hcard).p v) := by
  refine lev_mono_of_le (sz := S.sz) (sz' := (S.link a b ha hb hab hle hcard).sz)
    ?_ (S.inv.pos (S.p v))
  show S.sz (S.p v) ≤ sizeLink S.sz a b (linkP S.p a b v)
  by_cases hvb : v = b
  · rw [hvb, linkP_b, hb, sizeLink_a]
    omega
  · rw [linkP_of_ne hvb]
    exact sizeLink_self_le S.sz a b (S.p v)

/-- **一串全链查找不降父层**。 -/
theorem PSS.level_runCompress_ge (S : PSS V) (l : List V) (v : V) :
    lev S.sz (S.p v) ≤ lev (runCompress S l).sz ((runCompress S l).p v) := by
  induction l generalizing S with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (S.level_compress_ge x v) (ih (S.compress x))

/-- **双层查找步不降父层**。 -/
theorem LSS.level_find_ge (L : LSS V) (x v : V) :
    lev L.sz (L.p v) ≤ lev (L.find x).sz ((L.find x).p v) := by
  have h := PSS.level_compress_ge L.toPSS x v
  have hp := LSS.find_toPSS_p L x
  have hs := LSS.find_toPSS_sz L x
  rw [show (L.find x).p = (L.toPSS.compress x).p from hp,
    show (L.find x).sz = (L.toPSS.compress x).sz from hs]
  exact h

/-- **一串双层查找不降父层**。 -/
theorem LSS.level_runFind_ge (L : LSS V) (l : List V) (v : V) :
    lev L.sz (L.p v) ≤ lev (L.runFind l).sz ((L.runFind l).p v) := by
  induction l generalizing L with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (LSS.level_find_ge L x v) (ih (L.find x))

/-- **整条交错轨迹上父层不减**。 -/
theorem LTrace.level_nondec {L L' : LSS V} (T : LTrace L L') (v : V) :
    lev L.sz (L.p v) ≤ lev L'.sz (L'.p v) := by
  induction T generalizing v with
  | nil L => exact le_rfl
  | finds L l rest ih => exact le_trans (LSS.level_runFind_ge L l v) (ih v)
  | links L a b ha hb hab hle hcard rest ih =>
    have hap : L.p a = a := LSS.p_fix_of_f_root L ha
    have hbp : L.p b = b := LSS.p_fix_of_f_root L hb
    have hstep : lev L.sz (L.p v) ≤ lev (L.link a b ha hb hab hle hcard).sz
        ((L.link a b ha hb hab hle hcard).p v) := by
      have h := PSS.level_link_ge L.toPSS a b hap hbp hab hle hcard v
      rw [show (L.link a b ha hb hab hle hcard).p
            = (L.toPSS.link a b hap hbp hab hle hcard).p from rfl,
          show (L.link a b ha hb hab hle hcard).sz
            = (L.toPSS.link a b hap hbp hab hle hcard).sz from rfl]
      exact h
    exact le_trans hstep (ih v)

/-- **末态父层封顶 `log* |V|`**。 -/
theorem LTrace.level_le_lgStar {L L' : LSS V} (_T : LTrace L L') (v : V) :
    lev L'.sz (L'.p v) ≤ lgStar (Fintype.card V) :=
  lev_le_lgStar (L'.toPSS.inv.pos (L'.p v)) (PSS.szp_le_card L'.toPSS v)

/-- **根的层计数**：`tpow k · #{根 : sz ≥ tpow k} ≤ |V|`。 -/
theorem roots_level_card_mul_le {p : V → V} {sz : V → ℕ} (_hac : OrbitAcyclic p)
    (hmass : MassInv p sz) (k : ℕ) :
    tpow k * ((roots p).filter (fun v => tpow k ≤ sz v)).card ≤ Fintype.card V := by
  have hpd : (↑((roots p).filter (fun v => tpow k ≤ sz v)) : Set V).PairwiseDisjoint (desc p) := by
    intro a ha b hb hne
    have ha' : p a = a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have hb' : p b = b := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    exact desc_disjoint_roots ha' hb' hne
  calc tpow k * ((roots p).filter (fun v => tpow k ≤ sz v)).card
      = ((roots p).filter (fun v => tpow k ≤ sz v)).sum (fun _ => tpow k) := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ((roots p).filter (fun v => tpow k ≤ sz v)).sum sz :=
        Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
    _ = (((roots p).filter (fun v => tpow k ≤ sz v)).biUnion (desc p)).card := by
        rw [Finset.card_biUnion hpd]
        exact Finset.sum_congr rfl (fun v _ => hmass v)
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- **根的层计数（除法形）**：`#{根 : sz ≥ tpow k} ≤ |V| / tpow k`。 -/
theorem roots_level_card_le_div {p : V → V} {sz : V → ℕ} (hac : OrbitAcyclic p)
    (hmass : MassInv p sz) (k : ℕ) :
    ((roots p).filter (fun v => tpow k ≤ sz v)).card ≤ Fintype.card V / tpow k := by
  rw [Nat.le_div_iff_mul_le (tpow_pos k), Nat.mul_comm]
  exact roots_level_card_mul_le hac hmass k

end Session

/-! ## 实例：`Fin 8` 链上的层增长与根的层计数 -/

namespace LevelTraceDemo

open Session

/-- 压缩前点 `2` 的父层：旧父 `1` 规模 `2`，层 1。 -/
theorem demo_ld_level_before :
    lev ChainTraceDemo.LD.sz (ChainTraceDemo.LD.p (2 : Fin 8)) = 1 := by
  rw [show ChainTraceDemo.LD.p (2 : Fin 8) = 1 from ChainTraceDemo.pD_two]
  exact lev_eq_of (sz := ChainTraceDemo.szD) (v := 1) (k := 1) (by decide) (by decide)

/-- 压缩后点 `2` 的父层：新父 `0` 规模 `8`，层 2。 -/
theorem demo_ld_level_after :
    lev (ChainTraceDemo.LD.runFind [2]).sz
      ((ChainTraceDemo.LD.runFind [2]).p (2 : Fin 8)) = 2 := by
  rw [show (ChainTraceDemo.LD.runFind [2]).p (2 : Fin 8) = 0
    from ChainTraceDemo.demo_find_p_two]
  exact lev_eq_of (sz := ChainTraceDemo.szD) (v := 0) (k := 2) (by decide) (by decide)

/-- **有效压缩使父层严格上升**（`1 → 2`）。 -/
theorem demo_level_strict :
    lev ChainTraceDemo.LD.sz (ChainTraceDemo.LD.p (2 : Fin 8))
      < lev (ChainTraceDemo.LD.runFind [2]).sz
          ((ChainTraceDemo.LD.runFind [2]).p (2 : Fin 8)) := by
  rw [demo_ld_level_before, demo_ld_level_after]
  omega

/-- 轨迹层父层不减的实例。 -/
theorem demo_level_nondec :
    lev ChainTraceDemo.LD.sz (ChainTraceDemo.LD.p (2 : Fin 8))
      ≤ lev (ChainTraceDemo.LD.runFind [2]).sz
          ((ChainTraceDemo.LD.runFind [2]).p (2 : Fin 8)) :=
  ChainTraceDemo.tD.level_nondec 2

/-- 末态父层封顶 `log* 8`。 -/
theorem demo_level_le_lgStar :
    lev (ChainTraceDemo.LD.runFind [2]).sz
        ((ChainTraceDemo.LD.runFind [2]).p (2 : Fin 8)) ≤ lgStar (Fintype.card (Fin 8)) :=
  ChainTraceDemo.tD.level_le_lgStar 2

/-- 根集 `{0}` 中规模 ≥ `tpow 2 = 4` 者恰 1 个。 -/
theorem demo_roots_level :
    ((roots ChainTraceDemo.pD).filter (fun v => tpow 2 ≤ ChainTraceDemo.szD v)).card = 1 := by
  decide

/-- 计数界（乘法形）：`4 · 1 ≤ 8`。 -/
theorem demo_roots_level_le :
    tpow 2 * ((roots ChainTraceDemo.pD).filter
      (fun v => tpow 2 ≤ ChainTraceDemo.szD v)).card ≤ Fintype.card (Fin 8) :=
  roots_level_card_mul_le ChainTraceDemo.pD_acyclic ChainTraceDemo.pD_mass 2

/-- 计数界（除法形）：`1 ≤ 8 / 4`。 -/
theorem demo_roots_level_div :
    ((roots ChainTraceDemo.pD).filter (fun v => tpow 2 ≤ ChainTraceDemo.szD v)).card
      ≤ Fintype.card (Fin 8) / tpow 2 :=
  roots_level_card_le_div ChainTraceDemo.pD_acyclic ChainTraceDemo.pD_mass 2

end LevelTraceDemo

end DLMST
