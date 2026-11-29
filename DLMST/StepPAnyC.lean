/-
StepPAnyC.lean —— 第 232 批：GY 上返回集的完全刻画（非空 `C` 全部可行，共 15 种）

231 批在 `GY` 上给出三个返回集见证。本批把它推到极致并给出双向刻画：

* `Y_hCσ_any`：`GY` 上任意边 `f` 的两端辐条（`σZ`）都在 `FY = univ` 里且不重于
  `max (w e0) (pE) = 5`——辐条数据没有任何约束（`e0` 权 5、`e3` 权 3、其余权 1）；
* `Y_hconn_any`：门户图上**每条边**的像都在 `{2,3}` 内（`e0,e1` 给 `2–3`，`e2,e3` 给 `3–2`），
  所以任意非空 `C` 都完成门户连通（取一条 `f ∈ C`，必要时取对称）；
* `demoYC`：任意非空 `C` 都给出满足 `hFs` 的 `StepDataP`（`exists_any_C`）；
* `Y_C_ne_empty`：反向——`GY` 上任何 `StepDataP`（不论 `hFs`）的 `C` 都非空，否则 `hconn`
  在空森林上迫使 `π(0) = π(1)`，与 `2 ≠ 3` 矛盾；
* `Y_C_characterization`：两者的合成——在 `GY` 上「`C` 非空」⟺「存在 `C` 相同的 `StepDataP`」；
* `fifteen_C`：非空子集共 `2⁴ − 1 = 15` 个（机检计数）。

对比：`GZ`（230 批）钉死为 1 种，`GY` 完全自由为 15 种——差别只在 `e3` 的权重（1 vs 3），
机制是「辐条下标/阈值子图」的巧合而非接口约束。B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPFlex

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open Classical

noncomputable section

namespace StepPAnyC

open StepPFlex

/-- `GY` 上任意边的辐条数据都合格：辐条在 `FY = univ` 内，权重 ≤ `max 5 1 = 5`。 -/
theorem Y_hCσ_any (f : Fin 4) :
    StepPHFs.σZ (GY.src f) ∈ FY ∧
    GY.weight (StepPHFs.σZ (GY.src f)) ≤ max (GY.weight (0 : Fin 4)) (pE GY StepPHFs.σZ 0) ∧
    StepPHFs.σZ (GY.dst f) ∈ FY ∧
    GY.weight (StepPHFs.σZ (GY.dst f)) ≤ max (GY.weight 0) (pE GY StepPHFs.σZ 0) := by
  have key : ∀ x : Fin 4,
      StepPHFs.σZ x ∈ FY ∧
      GY.weight (StepPHFs.σZ x) ≤ max (GY.weight (0 : Fin 4)) (pE GY StepPHFs.σZ 0) := by
    intro x
    fin_cases x
    · change StepPHFs.σZ (0 : Fin 4) ∈ FY ∧
        GY.weight (StepPHFs.σZ (0 : Fin 4)) ≤ max (GY.weight (0 : Fin 4)) (pE GY StepPHFs.σZ 0)
      rw [StepPHFs.σZ_0]
      exact ⟨by decide, by rw [GY_w1, maxY]; norm_num⟩
    · change StepPHFs.σZ (1 : Fin 4) ∈ FY ∧
        GY.weight (StepPHFs.σZ (1 : Fin 4)) ≤ max (GY.weight (0 : Fin 4)) (pE GY StepPHFs.σZ 0)
      rw [StepPHFs.σZ_1]
      exact ⟨by decide, by rw [GY_w2, maxY]; norm_num⟩
    · change StepPHFs.σZ (2 : Fin 4) ∈ FY ∧
        GY.weight (StepPHFs.σZ (2 : Fin 4)) ≤ max (GY.weight (0 : Fin 4)) (pE GY StepPHFs.σZ 0)
      rw [StepPHFs.σZ_2]
      exact ⟨by decide, by rw [GY_w3, maxY]; norm_num⟩
    · change StepPHFs.σZ (3 : Fin 4) ∈ FY ∧
        GY.weight (StepPHFs.σZ (3 : Fin 4)) ≤ max (GY.weight (0 : Fin 4)) (pE GY StepPHFs.σZ 0)
      rw [StepPHFs.σZ_3]
      exact ⟨by decide, by rw [GY_w3, maxY]; norm_num⟩
  obtain ⟨h1, h2⟩ := key (GY.src f)
  obtain ⟨h3, h4⟩ := key (GY.dst f)
  exact ⟨h1, h2, h3, h4⟩

/-- 任意非空 `C` 都完成门户连通：门户图上每条边的像都在 `{2,3}` 内。 -/
theorem Y_hconn_any (C : Finset (Fin 4)) (hne : C.Nonempty) :
    Conn (portalGraph GY StepPHFs.σZ) (belowLe GY C (GY.weight 0))
      (portal GY StepPHFs.σZ (GY.src (0 : Fin 4)))
      (portal GY StepPHFs.σZ (GY.dst (0 : Fin 4))) := by
  rw [GY_w0, GY_src0, GY_dst0, portalY_0, portalY_1]
  obtain ⟨f, hf⟩ := hne
  fin_cases f
  · have hmem : (0 : Fin 4) ∈ belowLe GY C (5 : ℝ) :=
      belowLe_mem.mpr ⟨hf, by rw [GY_w0]⟩
    have h := Conn.step (G := portalGraph GY StepPHFs.σZ) (0 : Fin 4) hmem
    rw [src_portalGraph, dst_portalGraph, GY_src0, portalY_0, GY_dst0, portalY_1] at h
    exact h
  · have hmem : (1 : Fin 4) ∈ belowLe GY C (5 : ℝ) :=
      belowLe_mem.mpr ⟨hf, by rw [GY_w1]; norm_num⟩
    have h := Conn.step (G := portalGraph GY StepPHFs.σZ) (1 : Fin 4) hmem
    rw [src_portalGraph, dst_portalGraph, GY_src1, portalY_0, GY_dst1, portalY_2] at h
    exact h
  · have hmem : (2 : Fin 4) ∈ belowLe GY C (5 : ℝ) :=
      belowLe_mem.mpr ⟨hf, by rw [GY_w2]; norm_num⟩
    have h := Conn.step (G := portalGraph GY StepPHFs.σZ) (2 : Fin 4) hmem
    rw [src_portalGraph, dst_portalGraph, GY_src2, portalY_1, GY_dst2, portalY_3] at h
    exact Conn.symm h
  · have hmem : (3 : Fin 4) ∈ belowLe GY C (5 : ℝ) :=
      belowLe_mem.mpr ⟨hf, by rw [GY_w3]; norm_num⟩
    have h := Conn.step (G := portalGraph GY StepPHFs.σZ) (3 : Fin 4) hmem
    rw [src_portalGraph, dst_portalGraph, GY_src3, portalY_2, GY_dst3, portalY_3] at h
    exact Conn.symm h

/-- 任意非空 `C` 的 `StepDataP`。 -/
noncomputable def demoYC (C : Finset (Fin 4)) (hne : C.Nonempty) :
    StepDataP (G := GY) HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2) where
  hcons := HY_consistent
  hproj := HY_pref_slot
  hfroz := fun _ => rfl
  hret := fun _ _ => le_refl FY
  hsub := le_refl FY
  C := C
  hinc := incY
  hCF := fun _ _ => Finset.mem_univ _
  hCσ := fun f _ => Y_hCσ_any f
  heσ := Y_heσ
  hconn := Y_hconn_any C hne

/-- 任意非空 `C` 的见证都被支持（224 批接口）。 -/
theorem demoYC_supported (C : Finset (Fin 4)) (hne : C.Nonempty) :
    supported GY FY (0 : Fin 4) :=
  (demoYC C hne).supported_of_hFs (le_refl FY)

/-- 正向：每个非空 `C` 都是某个 `hFs`-见证的返回集。 -/
theorem exists_any_C (C : Finset (Fin 4)) (hne : C.Nonempty) :
    ∃ (H : History (Fin 4) (Fin 4) 2) (D : StepDataP (G := GY) H 0 FY FY 0 0),
      FY ⊆ H.forest 0 0 ∧ D.C = C :=
  ⟨HY, demoYC C hne, le_refl FY, rfl⟩

/-- 反向：`GY` 上任何 `StepDataP` 的返回集非空（`hconn` 在空森林上迫使门户相等）。 -/
theorem Y_C_ne_empty {F F₁ : Finset (Fin 4)}
    (D : StepDataP (G := GY) HY (0 : Fin 4) F F₁ (0 : Fin 2) (0 : Fin 2)) :
    D.C.Nonempty := by
  by_contra hne
  have hC0 : D.C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  have hconn := D.hconn
  rw [hC0, belowLe_empty_gen] at hconn
  have heq := conn_empty_iff.mp hconn
  change portal GY StepPHFs.σZ (0 : Fin 4) = portal GY StepPHFs.σZ (1 : Fin 4) at heq
  rw [portalY_0, portalY_1] at heq
  exact absurd heq (by decide)

/-- 完全刻画：在 `GY` 上「`C` 非空」⟺「存在返回集为 `C` 的 `StepDataP`」。 -/
theorem Y_C_characterization (C : Finset (Fin 4)) :
    C.Nonempty ↔ ∃ D : StepDataP (G := GY) HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2),
      D.C = C :=
  ⟨fun hne => ⟨demoYC C hne, rfl⟩, fun ⟨D, hC⟩ => hC ▸ Y_C_ne_empty D⟩

/-- 非空返回集共 `2⁴ − 1 = 15` 个。 -/
theorem fifteen_C :
    (Finset.univ.filter (fun C : Finset (Fin 4) => C.Nonempty)).card = 15 := by
  decide

/-- 一致性：231 批的三个见证都是 `demoYC` 的特例。 -/
theorem demoYC_singletons :
    (demoYC {1} (by decide)).C = demoY1.C ∧ (demoYC {2} (by decide)).C = demoY2.C :=
  ⟨rfl, rfl⟩

end StepPAnyC

end

end DLMST