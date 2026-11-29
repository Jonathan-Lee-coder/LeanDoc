/-
StepPZFree.lean —— 第 237 批：GZ 钉死的真正来源是 `hret`，不是门户图

230 批在 GZ 上把返回集钉死为 `C = {e0}`，前提写的是 `hFs : F₁ ⊆ HZ.forest 0 0`。本批把它
拆开：

* `Z_hFs_at_first_slot`：`t = 2`、`r = 0` 时 `hret` 取 `i = 1` 就直接给出 `F₁ ⊆ FZ`——
  230 批的 `hFs` 其实是 `hret` 的推论，不是额外假设；
* `Z_pinned_at_first_slot`：于是首槽上任何 `StepDataP`（不论 `F₁` 取什么）都有 `C = {e0}`；
* `Z_hCσ_any`／`Z_hconn_any`：末槽（`r = 1`，`hret` 空真）取 `F₁ = F = univ` 时，辐条数据
  全合格（辐条权全为 1、阈值 5），且门户 `πZ = (2,3,3,2)` 使**每条边**的像都是 `(2,3)` 或
  `(3,2)`，故任意非空 `C` 都连通被跟踪门户；
* `demoZC`／`exists_any_CZ`／`Z_C_characterization`／`Z_card_15`：末槽上 GZ 的可行族与 232 批
  GY 完全同构——非空 `C` 共 15 种，全部可行；
* `Z_contrast`：同图同历史——首槽唯一可行集 `{0}`，末槽 `univ` 可行。

结论：`GZ` 钉死 / `GY` 自由（231 批 `FY = univ`）的差别不在门户图结构，而在 `hret`
（返回森林必须落在**后续槽位**的森林里）；末槽上 `hret` 空真，两张图都完全放开。
B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPPin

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

namespace StepPZFree

open StepPHFs

/-- `πZ(2) = 3`。 -/
theorem portalZ_2 : portal GZ σZ (2 : Fin 4) = 3 := by
  rw [portal, other, σZ_2, GZ_src3]
  decide

/-- `πZ(3) = 2`。 -/
theorem portalZ_3 : portal GZ σZ (3 : Fin 4) = 2 := by
  rw [portal, other, σZ_3, GZ_src3]
  decide

/-- `GZ` 的每条辐条权都是 1。 -/
theorem Z_spoke_weight (x : Fin 4) : GZ.weight (σZ x) = 1 := by
  fin_cases x
  · change GZ.weight (σZ (0 : Fin 4)) = 1
    rw [σZ_0, GZ_w1]
  · change GZ.weight (σZ (1 : Fin 4)) = 1
    rw [σZ_1, GZ_w2]
  · change GZ.weight (σZ (2 : Fin 4)) = 1
    rw [σZ_2, GZ_w3]
  · change GZ.weight (σZ (3 : Fin 4)) = 1
    rw [σZ_3, GZ_w3]

/-- `F₁ = univ` 时任意边的辐条数据都合格（辐条权全为 1，阈值 `max 5 1 = 5`）。 -/
theorem Z_hCσ_any (f : Fin 4) :
    σZ (GZ.src f) ∈ (Finset.univ : Finset (Fin 4)) ∧
    GZ.weight (σZ (GZ.src f)) ≤ max (GZ.weight (0 : Fin 4)) (pE GZ σZ 0) ∧
    σZ (GZ.dst f) ∈ (Finset.univ : Finset (Fin 4)) ∧
    GZ.weight (σZ (GZ.dst f)) ≤ max (GZ.weight 0) (pE GZ σZ 0) :=
  ⟨Finset.mem_univ _, by rw [Z_spoke_weight, maxZ]; norm_num,
   Finset.mem_univ _, by rw [Z_spoke_weight, maxZ]; norm_num⟩

/-- 门户图上 GZ 的每条边都把 `πZ(0) = 2` 与 `πZ(1) = 3` 相连（方向可能相反），
所以任意非空 `C` 都在阈值 5 上完成连通。 -/
theorem Z_hconn_any (C : Finset (Fin 4)) (hne : C.Nonempty) :
    Conn (portalGraph GZ σZ) (belowLe GZ C (GZ.weight 0))
      (portal GZ σZ (GZ.src (0 : Fin 4)))
      (portal GZ σZ (GZ.dst (0 : Fin 4))) := by
  rw [GZ_w0, GZ_src0, GZ_dst0, portalZ_0, portalZ_1]
  obtain ⟨f, hf⟩ := hne
  fin_cases f
  · have hmem : (0 : Fin 4) ∈ belowLe GZ C (5 : ℝ) :=
      belowLe_mem.mpr ⟨hf, by rw [GZ_w0]⟩
    have h := Conn.step (G := portalGraph GZ σZ) (0 : Fin 4) hmem
    rw [src_portalGraph, dst_portalGraph, GZ_src0, portalZ_0, GZ_dst0, portalZ_1] at h
    exact h
  · have hmem : (1 : Fin 4) ∈ belowLe GZ C (5 : ℝ) :=
      belowLe_mem.mpr ⟨hf, by rw [GZ_w1]; norm_num⟩
    have h := Conn.step (G := portalGraph GZ σZ) (1 : Fin 4) hmem
    rw [src_portalGraph, dst_portalGraph, GZ_src1, portalZ_0, GZ_dst1, portalZ_2] at h
    exact h
  · have hmem : (2 : Fin 4) ∈ belowLe GZ C (5 : ℝ) :=
      belowLe_mem.mpr ⟨hf, by rw [GZ_w2]; norm_num⟩
    have h := Conn.step (G := portalGraph GZ σZ) (2 : Fin 4) hmem
    rw [src_portalGraph, dst_portalGraph, GZ_src2, portalZ_1, GZ_dst2, portalZ_3] at h
    exact Conn.symm h
  · have hmem : (3 : Fin 4) ∈ belowLe GZ C (5 : ℝ) :=
      belowLe_mem.mpr ⟨hf, by rw [GZ_w3]; norm_num⟩
    have h := Conn.step (G := portalGraph GZ σZ) (3 : Fin 4) hmem
    rw [src_portalGraph, dst_portalGraph, GZ_src3, portalZ_2, GZ_dst3, portalZ_3] at h
    exact Conn.symm h

/-- 末槽（`r = 1`）上的动作也是 `project`：`HZ` 各槽动作一致。 -/
theorem HZ_pref_last : HZ.pref (0 : Fin 4) (0 : Fin 2) (1 : Fin 2) = Pref.project := by
  show actOf GZ σZ FZ (0 : Fin 4) = Pref.project
  exact actOf_project not_prefFindZ

/-- 末槽上任意非空 `C` 的 `StepDataP`：`F₁ = F = univ`，`hret` 空真。 -/
noncomputable def demoZC (C : Finset (Fin 4)) (hne : C.Nonempty) :
    StepDataP (G := GZ) HZ (0 : Fin 4) Finset.univ Finset.univ (0 : Fin 2) (1 : Fin 2) where
  hcons := HZ_consistent
  hproj := HZ_pref_last
  hfroz := fun _ => rfl
  hret := fun i hi => by omega
  hsub := le_refl Finset.univ
  C := C
  hinc := incZ
  hCF := fun _ _ => Finset.mem_univ _
  hCσ := fun f _ => Z_hCσ_any f
  heσ := Z_hCσ_any 0
  hconn := Z_hconn_any C hne

/-- 正向：末槽上每个非空 `C` 都是某个见证的返回集。 -/
theorem exists_any_CZ (C : Finset (Fin 4)) (hne : C.Nonempty) :
    ∃ D : StepDataP (G := GZ) HZ (0 : Fin 4) Finset.univ Finset.univ (0 : Fin 2) (1 : Fin 2),
      D.C = C :=
  ⟨demoZC C hne, rfl⟩

/-- 反向：`GZ` 上任何 `StepDataP`（任意槽位、任意 `F₁`）的返回集非空。 -/
theorem Z_C_ne_empty {F F₁ : Finset (Fin 4)} {b r : Fin 2}
    (D : StepDataP (G := GZ) HZ (0 : Fin 4) F F₁ b r) :
    D.C.Nonempty := by
  by_contra hne
  have hC0 : D.C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  have hconn := D.hconn
  rw [hC0, belowLe_empty_gen] at hconn
  have heq := conn_empty_iff.mp hconn
  change portal GZ σZ (0 : Fin 4) = portal GZ σZ (1 : Fin 4) at heq
  rw [portalZ_0, portalZ_1] at heq
  exact absurd heq (by decide)

/-- 末槽上的完全刻画：在 GZ 上「`C` 非空」⟺「存在返回集为 `C` 的末槽 `StepDataP`」。 -/
theorem Z_C_characterization (C : Finset (Fin 4)) :
    C.Nonempty ↔
      ∃ D : StepDataP (G := GZ) HZ (0 : Fin 4) Finset.univ Finset.univ (0 : Fin 2) (1 : Fin 2),
        D.C = C :=
  ⟨fun hne => ⟨demoZC C hne, rfl⟩, fun ⟨D, hC⟩ => hC ▸ Z_C_ne_empty D⟩

/-- 末槽上非空返回集共 `2⁴ − 1 = 15` 个。 -/
theorem Z_card_15 :
    (Finset.univ.filter (fun C : Finset (Fin 4) => C.Nonempty)).card = 15 := by
  decide

/-- **`hFs` 是 `hret` 的推论**：`t = 2`、`r = 0` 时 `hret` 取 `i = 1` 迫使 `F₁ ⊆ FZ`。 -/
theorem Z_hFs_at_first_slot {F F₁ : Finset (Fin 4)}
    (D : StepDataP (G := GZ) HZ (0 : Fin 4) F F₁ (0 : Fin 2) (0 : Fin 2)) :
    F₁ ⊆ HZ.forest (0 : Fin 2) 0 := by
  have h := D.hret (1 : Fin 2) (by norm_num)
  change F₁ ⊆ FZ at h ⊢
  exact h

/-- **首槽钉死，无需 `hFs`**：GZ 上首槽的任何 `StepDataP` 都有 `C = {e0}`。 -/
theorem Z_pinned_at_first_slot {F F₁ : Finset (Fin 4)}
    (D : StepDataP (G := GZ) HZ (0 : Fin 4) F F₁ (0 : Fin 2) (0 : Fin 2)) :
    D.C = ({0} : Finset (Fin 4)) :=
  StepPCSharp.demoZ_C_forced D (Z_hFs_at_first_slot D)

/-- 对照：同图同历史——首槽唯一可行集 `{0}`，末槽 `univ` 可行。 -/
theorem Z_contrast :
    (∀ D : StepDataP (G := GZ) HZ (0 : Fin 4) FZ FZ (0 : Fin 2) (0 : Fin 2),
      D.C = ({0} : Finset (Fin 4))) ∧
    (∃ D : StepDataP (G := GZ) HZ (0 : Fin 4) Finset.univ Finset.univ (0 : Fin 2) (1 : Fin 2),
      D.C = Finset.univ) :=
  ⟨fun D => Z_pinned_at_first_slot D, ⟨demoZC Finset.univ (by decide), rfl⟩⟩

end StepPZFree

end

end DLMST