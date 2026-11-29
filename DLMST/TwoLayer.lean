import DLMST.Shortcut

/-!
# 第四百零二批：双层运行不变式——快捷层在两操作下存活（TwoLayer）

第 399 批给了双层模型的结构（`Shortcut f p`：`p` 的每一步都是 `f` 的 ≥1 步上坡），
本批证明**运行**所需的保持性：冻结森林 `f` 只被合并改动、快捷指针 `p` 被合并与压缩
改动，而 `p` 始终是 `f` 的快捷层。

* **`exists_orbit_rootO_of_ne`**：无环 `f` 下，非根点 `v ≠ rootO f v` 沿 `f` 的轨道
  **≥1 步**走到根（`k = dep`、`dep ≠ 0`）；
* **`fix_of_rootO_self`**：`rootO p v = v` ⟹ `p v = v`（`dep = 0` 或首次不动点处
  无环性）；
* **`Shortcut.linkP`**：`Shortcut f p`、`f b = b`、`a ≠ b` ⟹
  **`Shortcut (linkP f a b) (linkP p a b)`**——合并同时改两层，快捷关系仍成立。
  证明按 `p v` 是否等于 `b`（是否一步直达被改挂的根）分支：直达者取 `f`-轨道**首次
  命中** `b`（`Nat.find`）作见证（前缀与连接后一致——`orbit_link_shadow`），非直达者
  的整个 `k`-前缀不碰 `b`，影子直通；
* **`Shortcut.p_fix_of_f_root`**：`f`-根 `a`（`f a = a`）在快捷层也是根
  （`p a = a`：`rootO f a = a`（`dep = 0`）＋`Shortcut.rootO_eq`＋`fix_of_rootO_self`）
  ——合并 `PSS` 层需要 `p a = a`、`p b = b` 的机械来源；
* **`shortcut_compressChain`**：`Shortcut f p`、`f` 无环、`p` 无环 ⟹
  **`Shortcut f (compressChain p hp x)`**——全链压缩只改写 `p`，`f` 一步不动；
  链上点须 `f`-走 ≥1 步到根（由 `Shortcut.rootO_eq` 把 `p`-根换成 `f`-根，
  再用 `exists_orbit_rootO_of_ne`），链外点原见证不变；
* 非空实例（`Fin 2` 平坦层）：`flat_sc`、**`flat_link_sc`**（合并保持）、
  `flat_p_fix`（`f`-根即 `p`-根）、`flat_compress_sc`（压缩保持）。

**边界（诚实）**：本批只证**关系层**的保持；带两个不变量的运行状态 `LSS`
（`SizeInv f sz`＋`MassInv f sz`＋`Shortcut f p` 打包，`find`/`link` 一步状态迁移）
**未写**（下一批）；`idx` 沿层的记账与 `T(m,r)` 会合仍未写；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 两种基本事实：到根 ≥1 步；根即不动点 -/

/-- 非根点沿无环 `f` 走 **≥1 步**到根。 -/
theorem exists_orbit_rootO_of_ne {f : V → V} (hf : OrbitAcyclic f) {v : V}
    (hne : v ≠ rootO f hf v) : ∃ k, 1 ≤ k ∧ orbit f k v = rootO f hf v := by
  refine ⟨dep f hf v, ?_, orbit_eq_rootO hf le_rfl⟩
  by_contra h0
  have hd : dep f hf v = 0 := by omega
  have hroot : rootO f hf v = v := by
    show orbit f (dep f hf v) v = v
    rw [hd]
    rfl
  exact hne hroot.symm

/-- `p` 的根等于 `v` 自身 ⟹ `v` 是 `p` 的不动点。 -/
theorem fix_of_rootO_self {p : V → V} (hp : OrbitAcyclic p) {v : V}
    (h : rootO p hp v = v) : p v = v := by
  have hd := dep_fix hp v
  have hrv : orbit p (dep p hp v) v = v := h
  rw [hrv] at hd
  exact hd

/-! ## 合并保持快捷层 -/

/-- **合并同时改两层，快捷关系存活**：`Shortcut f p` ⟹ `Shortcut (linkP f a b) (linkP p a b)`。 -/
theorem Shortcut.linkP {f p : V → V} (hs : Shortcut f p) {a b : V}
    (hb : f b = b) (hab : a ≠ b) :
    Shortcut (linkP f a b) (linkP p a b) := by
  intro v
  by_cases hvb : v = b
  · subst hvb
    exact ⟨1, le_rfl, by rw [orbit_one, linkP_b, linkP_b]⟩
  · obtain ⟨k, hk, hkf⟩ := hs v
    rw [linkP_of_ne hvb]
    by_cases hpb : p v = b
    · -- `p v` 一步直达被改挂的根 `b`：取 `f`-轨道首次命中 `b`
      have hex : ∃ i, orbit f i v = b := ⟨k, hkf.trans hpb⟩
      have hjle : Nat.find hex ≤ k := Nat.find_min' hex (hkf.trans hpb)
      have hj1 : 1 ≤ Nat.find hex := by
        by_contra h0
        have h0' : Nat.find hex = 0 := by omega
        have hspec := Nat.find_spec hex
        rw [h0'] at hspec
        exact hvb ((orbit_zero f v).symm.trans hspec)
      have hfirst : ∀ i, i < Nat.find hex → orbit f i v ≠ b :=
        fun i hi => Nat.find_min hex hi
      refine ⟨Nat.find hex, hj1, ?_⟩
      rw [orbit_link_shadow (a := a) (b := b) v (Nat.find hex) hfirst,
        Nat.find_spec hex, hpb]
    · -- `p v` 不是 `b`：整个 `k`-前缀不碰 `b`，影子直通
      have hspec_ne : orbit f k v ≠ b := fun h => hpb (hkf.symm.trans h)
      have hfirst : ∀ i, i < k → orbit f i v ≠ b := by
        intro i hik hi
        have hstep : orbit f k v = orbit f (k - i) b := by
          have h1 : orbit f k v = orbit f (k - i) (orbit f i v) := by
            rw [← orbit_add f i (k - i) v, Nat.add_sub_cancel' (le_of_lt hik)]
          rw [h1, hi]
        exact hspec_ne (by rw [hstep, orbit_of_fix f hb (k - i)])
      refine ⟨k, hk, ?_⟩
      rw [orbit_link_shadow (a := a) (b := b) v k hfirst, hkf]

/-- `f`-根在快捷层也是根（`p a = a` 的机械来源）。 -/
theorem Shortcut.p_fix_of_f_root {f p : V → V} (hs : Shortcut f p) (hf : OrbitAcyclic f)
    (hp : OrbitAcyclic p) {a : V} (ha : f a = a) : p a = a := by
  have hfa : rootO f hf a = a := by
    have hd : dep f hf a = 0 := by
      by_contra hne
      have hmin := dep_min hf a (Nat.pos_of_ne_zero hne)
      exact hmin (show f (orbit f 0 a) = orbit f 0 a from ha)
    show orbit f (dep f hf a) a = a
    rw [hd]
    rfl
  have hroot : rootO p hp a = a := by
    rw [Shortcut.rootO_eq hs hf hp a, hfa]
  exact fix_of_rootO_self hp hroot

/-! ## 压缩保持快捷层（`f` 不动） -/

/-- **全链压缩只改快捷层**：`Shortcut f p` ⟹ `Shortcut f (compressChain p hp x)`。 -/
theorem shortcut_compressChain {f p : V → V} (hs : Shortcut f p) (hf : OrbitAcyclic f)
    (hp : OrbitAcyclic p) (x : V) : Shortcut f (compressChain p hp x) := by
  intro v
  by_cases hmem : v ∈ chainSet p hp x
  · obtain ⟨j, hj, hjv⟩ := (mem_chainSet hp x v).mp hmem
    have hrootx : rootO p hp v = rootO p hp x := by
      rw [← hjv]
      exact rootO_orbit hp x j
    have hvr : v ≠ rootO f hf v := by
      intro h
      have h1 : rootO p hp v = v := by
        rw [Shortcut.rootO_eq hs hf hp v]
        exact h.symm
      have hv : v = rootO p hp x := by
        rw [← hrootx]
        exact h1.symm
      exact (rootO_not_mem_chainSet hp x) (hv ▸ hmem)
    obtain ⟨k, hk, hkroot⟩ := exists_orbit_rootO_of_ne hf hvr
    refine ⟨k, hk, ?_⟩
    rw [hkroot, compressChain_of_mem hp x hmem, ← hrootx]
    exact (Shortcut.rootO_eq hs hf hp v).symm
  · obtain ⟨k, hk, hkf⟩ := hs v
    exact ⟨k, hk, by rw [compressChain_of_not_mem hp x hmem]; exact hkf⟩

end Session

/-! ## 非空实例：`Fin 2` 平坦层 -/

namespace TwoLayerDemo

open Session

/-- 恒等 `f` 无环（`Fin 2`）。 -/
theorem flat_acyc : OrbitAcyclic (id : Fin 2 → Fin 2) := fun _ _ _ _ => rfl

/-- 平坦层本身就是快捷层（`p = f`）。 -/
theorem flat_sc : Shortcut (id : Fin 2 → Fin 2) id := Shortcut.of_eq rfl

/-- 合并保持：`Shortcut (linkP id 0 1) (linkP id 0 1)`。 -/
theorem flat_link_sc :
    Shortcut (linkP (id : Fin 2 → Fin 2) 0 1) (linkP (id : Fin 2 → Fin 2) 0 1) :=
  Shortcut.linkP flat_sc rfl (by decide)

/-- `f`-根在快捷层也是根：`id 0 = 0`。 -/
theorem flat_p_fix : (id : Fin 2 → Fin 2) 0 = 0 :=
  Shortcut.p_fix_of_f_root flat_sc flat_acyc flat_acyc rfl

/-- 压缩保持（`SizeLevDemo.flatP` 上压缩 `0`）。 -/
theorem flat_compress_sc :
    Shortcut SizeLevDemo.flatP
      (compressChain SizeLevDemo.flatP SizeLevDemo.flatAcyclic 0) :=
  shortcut_compressChain (Shortcut.of_eq rfl) SizeLevDemo.flatAcyclic
    SizeLevDemo.flatAcyclic 0

end TwoLayerDemo

end DLMST
