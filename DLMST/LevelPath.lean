import DLMST.TarjanIter

/-!
# 第四百零八批：层沿路径单调（LevelPath）

Tarjan 的 `idx`/`lev` 充电需要一个结构不变量：**层只升不降**。本批在双层模型的
投影 `PSS` 上机检：

* **`lev_p_ge`**：`lev sz v ≤ lev sz (p v)`（父步不降层；`p v = v` 时平凡，
  否则 `lev_mono_parent`／按大小合并的翻倍事实）；
* **`lev_orbit_mono`**：`i ≤ j ⟹ lev (orbit i) ≤ lev (orbit j)`（沿轨道单调；
  对 `j = i + k` 归纳，步进用 `lev_p_ge`，`orbit_succ` 折叠）；
* **`lev_rootO_ge`**：根处的层不低于起点（`rootO = orbit (dep)`）；
* **`lev_chain_le_lgStar`**：`dep` 之前任一轨道点层 ≤ `log* |V|`（单调 + `PSS.lev_le`）；
* **`lev_compressChain_ge`**：**全链压缩不降任何点的层**——链上点父变到根
  （`compressChain_of_mem` + 单调到 `dep`），链外点父不动（`compressChain_of_not_mem`）。

**边界（诚实）**：本批只给出「层不降」的**结构不变量**（Tanjan 充电的骨架之一），
`idx` 沿层严格增／父层严格增的**充电计数**仍未写（第 400 批已机检排除两条自然猜想）；
`T(m,r) ≤ T(m, log₂ r) + O(m)` 的逐层递推本体未写（第 407 批只做了迭代装配）；
无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 父步不降层。 -/
theorem lev_p_ge (S : PSS V) (v : V) : lev S.sz v ≤ lev S.sz (S.p v) := by
  rcases eq_or_ne (S.p v) v with h | h
  · rw [h]
  · exact lev_mono_parent S.inv h

/-- 沿轨道层单调。 -/
theorem lev_orbit_mono (S : PSS V) (x : V) {i j : ℕ} (hij : i ≤ j) :
    lev S.sz (orbit S.p i x) ≤ lev S.sz (orbit S.p j x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    rw [Nat.add_succ]
    have hstep : lev S.sz (orbit S.p (i + k) x) ≤ lev S.sz (orbit S.p (i + k + 1) x) := by
      simpa [orbit_succ] using lev_p_ge S (orbit S.p (i + k) x)
    exact le_trans (ih (Nat.le_add_right i k)) hstep

/-- 根处的层不低于起点。 -/
theorem lev_rootO_ge (S : PSS V) (x : V) :
    lev S.sz x ≤ lev S.sz (rootO S.p S.ac x) := by
  have h := lev_orbit_mono S x (i := 0) (j := dep S.p S.ac x) (Nat.zero_le _)
  simpa [rootO, orbit_zero] using h

/-- `dep` 之前的轨道点层都不超过 `log* |V|`。 -/
theorem lev_chain_le_lgStar (S : PSS V) (x : V) {i : ℕ}
    (hi : i ≤ dep S.p S.ac x) :
    lev S.sz (orbit S.p i x) ≤ lgStar (Fintype.card V) := by
  have h1 : lev S.sz (orbit S.p i x) ≤ lev S.sz (orbit S.p (dep S.p S.ac x) x) :=
    lev_orbit_mono S x hi
  have h2 := S.lev_le (orbit S.p (dep S.p S.ac x) x)
  exact le_trans h1 h2

/-- **全链压缩不降任何点的层**。 -/
theorem lev_compressChain_ge (S : PSS V) (x z : V) :
    lev S.sz z ≤ lev S.sz (compressChain S.p S.ac x z) := by
  show lev S.sz z ≤ lev S.sz (if z ∈ chainSet S.p S.ac x then rootO S.p S.ac x else S.p z)
  by_cases hz : z ∈ chainSet S.p S.ac x
  · rw [if_pos hz]
    obtain ⟨k, hk, hkv⟩ := (mem_chainSet S.ac x z).mp hz
    rw [← hkv]
    have h1 : lev S.sz (orbit S.p k x) ≤ lev S.sz (orbit S.p (dep S.p S.ac x) x) :=
      lev_orbit_mono S x (by omega)
    simpa [rootO] using h1
  · rw [if_neg hz]
    exact lev_p_ge S z

end Session

/-! ## 非空实例：`Fin 2` 平坦态 -/

namespace LevelPathDemo

open Session

/-- 平坦态：父步不降层。 -/
theorem flat_lev_p (v : Fin 2) :
    lev SizeLevDemo.flatS v ≤ lev SizeLevDemo.flatS (SizeLevDemo.flatP v) :=
  lev_p_ge SizeLevDemo.flatPSS v

/-- 平坦态：根处层不低于起点。 -/
theorem flat_lev_root (v : Fin 2) :
    lev SizeLevDemo.flatS v
      ≤ lev SizeLevDemo.flatS (rootO SizeLevDemo.flatP SizeLevDemo.flatAcyclic v) :=
  lev_rootO_ge SizeLevDemo.flatPSS v

/-- 平坦态：压缩 `0` 不降层。 -/
theorem flat_lev_compress (z : Fin 2) :
    lev SizeLevDemo.flatS z
      ≤ lev SizeLevDemo.flatS (compressChain SizeLevDemo.flatP SizeLevDemo.flatAcyclic 0 z) :=
  lev_compressChain_ge SizeLevDemo.flatPSS 0 z

end LevelPathDemo

end DLMST
