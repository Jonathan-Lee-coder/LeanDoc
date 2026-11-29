import DLMST.DriverCanon

/-!
# 第三百六十三批：B6 计数路线对任意轮数 `t` 的推广（`t = 2` 的实例）

第三百三十五批把 B6 的计数路线跑在 `t = 1` 上。本批两件事：

* **`exists_driverCall_of_hbig`**：对**任意** `t`，逐轮逐顶点的入射计数条件
  `hbig : |P| − 1 < |Bv v (Bcanon … i j)|` 经 `DriverCall.ofCbatchOfSize`
  作为定理导出供给——存在驱动器且批次恰为规范批次（`t = 1` 时退回第 335 批）；
* **`t = 2` 的实例**：两点八平行边图 `Gpar8`（`Fin 8` 条 `0–1` 边），槽映射按 `e % 4`
  分成 4 个规范批次，每批恰 2 条边；两个顶点都入射全部边，故 `hbig`（阈值 `2 − 1 = 1 < 2`）
  逐批成立——**多轮**的计数路线第一次运行。

**边界（诚实）**：`hbig` 仍是 B6 的联合选择内容：本批把它在任意 `t` 下变成可判定的计数条件并
在 `t = 2` 的非平凡实例上机检，但「任意实例都存在满足它的调度/分批」（§3.4 采样论证）仍未证。
`σS`／`conn`／`spokeW`、`hproj`（一般分支）、`hret`／`hsub`、`hBfroz` 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **任意轮数的计数路线**：`hbig` 经计数条件作定理导出供给。 -/
theorem exists_driverCall_of_hbig {P : Finset V} {E₀ : Finset E} {t : ℕ}
    (slot : E → Fin (t ^ 2)) (Pp : Finset V) (hP' : Pp ⊆ P)
    (hbudget : 4 * (Fintype.card (Fin (t ^ 2)) * Pp.card) ≤ P.card)
    (hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P)
    (hP0 : 0 < P.card)
    (hbig : ∀ (i j : Fin t) (v : V), P.card - 1 < (Bv G v (Bcanon E₀ slot i j)).card) :
    ∃ R : DriverCall G P E₀ t, ∀ (i j : Fin t), R.B i j = Bcanon E₀ slot i j :=
  ⟨DriverCall.ofCbatchOfSize slot Pp hP' hbudget hends 1 le_rfl hP0 hbig,
    fun _ _ => rfl⟩

/-! ## `t = 2` 的实例：两点八平行边 -/

/-- 两点、八条平行边（`0–1`）。 -/
def Gpar8 : WGraph (Fin 2) (Fin 8) where
  endpoints _ := (0, 1)
  weight e := ((e : ℕ) : ℝ)

/-- 槽映射：按 `e % 4` 分 4 个规范批次。 -/
def slot8 : Fin 8 → Fin (2 ^ 2) :=
  fun e => ⟨e.val % 4, Nat.mod_lt _ (by norm_num)⟩

/-- 每个规范批恰有两条边。 -/
theorem Gpar8_fiber (k : Fin 4) :
    ((Finset.univ : Finset (Fin 8)).filter (fun e => e.val % 4 = k.val)).card = 2 := by
  fin_cases k <;> decide

/-- 规范批次就是取模纤维。 -/
theorem Gpar8_cbatch (i j : Fin 2) :
    Bcanon (Finset.univ : Finset (Fin 8)) slot8 i j
      = (Finset.univ : Finset (Fin 8)).filter
          (fun e => e.val % 4 = (roundIdx 2 (i, j)).val) := by
  unfold Bcanon cbatch
  refine Finset.filter_congr (fun e _ => ?_)
  exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩

/-- 所有边都入射两个顶点，故 `Bv` 在 `Gpar8` 上不动。 -/
theorem Gpar8_Bv (B : Finset (Fin 8)) (v : Fin 2) : Bv Gpar8 v B = B := by
  ext e
  rw [mem_Bv]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  show (0 : Fin 2) = v ∨ (1 : Fin 2) = v
  fin_cases v <;> simp

/-- `t = 2` 上的计数条件逐批成立（阈值 `1 < 2`）。 -/
theorem hbig_Gpar8 :
    ∀ (i j : Fin 2) (v : Fin 2),
      2 - 1 < (Bv Gpar8 v (Bcanon (Finset.univ : Finset (Fin 8)) slot8 i j)).card := by
  intro i j v
  rw [Gpar8_Bv, Gpar8_cbatch]
  have h := Gpar8_fiber (roundIdx 2 (i, j))
  omega

/-- **多轮计数路线的实例**：`t = 2` 的驱动器存在，批次恰为规范批次。 -/
theorem exists_driverCall_two_Gpar8 :
    ∃ R : DriverCall Gpar8 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 8)) 2,
      ∀ (i j : Fin 2), R.B i j = Bcanon (Finset.univ : Finset (Fin 8)) slot8 i j :=
  exists_driverCall_of_hbig (G := Gpar8) (P := Finset.univ) (E₀ := Finset.univ) (t := 2)
    slot8 ∅ (by simp) (by simp) (by simp) (by simp) hbig_Gpar8

end DLMST