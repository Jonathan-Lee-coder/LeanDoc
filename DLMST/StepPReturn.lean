/-
StepPReturn.lean —— 第 233 批：返回集的两条一般规则（StepPReturn）

230–232 批在 GZ/GY 上把返回集 `C` 的自由度从「唯一」量到「全体非空子集」。本批给出
两条与具体实例无关的规则，把那些手工构造压回接口层：

* `StepDataP.mono_C`：返回集可以在 `F₁` 内**单调扩张**——`D.C ⊆ C'`、`C' ⊆ F₁`、
  `C'` 的辐条条件成立，则由同一个 `D` 得到返回集 `C'` 的 `StepDataP`
  （`hconn` 由 `conn_belowLe_subset` 抬升）；`C_subset_F` 记录 `C ⊆ F`；
* `IsMSFOf.self_of_forest`：森林是它自己的 MSF（`IsMSFOf G S S`）——任何支撑森林
  `T' ⊆ S` 必须包含森林 `S` 的每条边（否则用 `IsForest.bridge` 与支撑性矛盾），故同权；
* `StepDataP.ofMSF`：若返回边集 `T` 是门户图上某个子实例 `S`（`T ⊆ S`）的 MSF，且
  `S` 在阈值 `w(e)` 上连门户，则 `hconn` 自动成立（`IsMSFOf.below_span_iff` 的
  `S ⟹ T` 方向）。这把「子调用返回」从手工连通性改写为「返回一份 MSF」。

GY 上的应用：`isForest_single`／`msf_self_single`／`hSconn_single` 用 `ofMSF` 重推 231 批的
`demoY1`（`demoY1_MSF_C`）；`msf_pair_single` 证明 `{1}` 是子实例 `{1,2}` 的 MSF，
`hSconn_pair` 在 `S = {1,2}` 上连通，`exists_strict_child` 由此给出**严格子实例**
`T ⊊ S` 的 `StepDataP` 见证（`demoY1_strict`）；`demoYC_mono_12` 用 `mono_C` 把 `C = {1}`
扩到 `{1,2}`，与 232 批的 `demoYC {1,2}` 一致。B1／B7、B2、一般 Lemma 3.7、义务 4 不变。
-/
import DLMST.StepPAnyC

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

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-! ## 1. 返回集在 `F₁` 内的单调扩张 -/

namespace StepDataP

/-- **返回集的单调扩张**：把 `D.C` 换成更大的 `C' ⊆ F₁`（辐条条件随之成立），得到同一
历史、同一槽位的 `StepDataP`；门户连通性由 `conn_belowLe_subset` 抬升。 -/
noncomputable def mono_C (D : StepDataP (G := G) H e F F₁ b r) {C' : Finset E}
    (hCC' : D.C ⊆ C') (hC'F : C' ⊆ F₁)
    (hC'σ : ∀ f ∈ C',
      H.spoke b r (G.src f) ∈ F₁ ∧
      G.weight (H.spoke b r (G.src f)) ≤ max (G.weight e) (pE G (H.spoke b r) e) ∧
      H.spoke b r (G.dst f) ∈ F₁ ∧
      G.weight (H.spoke b r (G.dst f)) ≤ max (G.weight e) (pE G (H.spoke b r) e)) :
    StepDataP (G := G) H e F F₁ b r where
  hcons := D.hcons
  hproj := D.hproj
  hfroz := D.hfroz
  hret := D.hret
  hsub := D.hsub
  C := C'
  hinc := D.hinc
  hCF := hC'F
  hCσ := hC'σ
  heσ := D.heσ
  hconn := conn_belowLe_subset hCC' D.hconn

/-- 返回集总在调用森林 `F` 内：`C ⊆ F₁ ⊆ F`。 -/
theorem C_subset_F (D : StepDataP (G := G) H e F F₁ b r) : D.C ⊆ F :=
  D.hCF.trans D.hsub

/-- 扩张后的返回集与原集同向：`mono_C` 不改变「非空」性。 -/
theorem mono_C_nonempty (D : StepDataP (G := G) H e F F₁ b r) {C' : Finset E}
    (hCC' : D.C ⊆ C') (hC'F : C' ⊆ F₁)
    (hC'σ : ∀ f ∈ C',
      H.spoke b r (G.src f) ∈ F₁ ∧
      G.weight (H.spoke b r (G.src f)) ≤ max (G.weight e) (pE G (H.spoke b r) e) ∧
      H.spoke b r (G.dst f) ∈ F₁ ∧
      G.weight (H.spoke b r (G.dst f)) ≤ max (G.weight e) (pE G (H.spoke b r) e))
    (hne : D.C.Nonempty) : (D.mono_C hCC' hC'F hC'σ).C.Nonempty :=
  hne.mono hCC'

end StepDataP

/-! ## 2. 森林是自己的 MSF -/

/-- **森林是它自己的 MSF**：任何支撑森林 `T' ⊆ S` 必含 `S` 的每条边——若 `e ∈ S` 不在
`T'` 中，则 `T' ⊆ S.erase e`，而 `e` 的支撑性给出的连通与 `IsForest.bridge` 矛盾。 -/
theorem IsMSFOf.self_of_forest {S : Finset E} (hS : IsForest G S) : IsMSFOf G S S := by
  refine ⟨⟨hS, Finset.Subset.refl S, fun e he _ => Conn.step e he⟩, ?_⟩
  intro T' hT'
  obtain ⟨hT'f, hT'S, hT'sp⟩ := hT'
  have hsub : S ⊆ T' := by
    intro e he
    by_contra hmem
    have hT'e : T' ⊆ S.erase e := by
      intro g hg
      rw [Finset.mem_erase]
      exact ⟨fun hge => hmem (hge ▸ hg), hT'S hg⟩
    exact hS.bridge he (Conn.mono hT'e (hT'sp e he (hS.src_ne_dst e he)))
  have heq : T' = S := Finset.Subset.antisymm hT'S hsub
  rw [heq]

/-! ## 3. 由子实例的 MSF 产出 `StepDataP` -/

namespace StepDataP

/-- **返回一份 `MSF`**：若返回边集 `T ⊆ F₁` 是门户图上子实例 `S`（`T ⊆ S`）的 MSF，且
`S` 在阈值 `w(e)` 上把 `e` 的两端门户连通，则门户连通性 `hconn` 自动成立。 -/
noncomputable def ofMSF
    (hcons : H.Consistent (G := G)) (hproj : H.pref e b r = Pref.project)
    (hfroz : ∀ i, H.spoke b i = H.spoke b r)
    (hret : ∀ i, ((r.val + 1 : ℕ) ≤ i.val) → F₁ ⊆ H.forest b i)
    (hsub : F₁ ⊆ F)
    (hinc : ∀ x, incident G x (H.spoke b r x))
    {T : Finset E} (hTF : T ⊆ F₁)
    (hTσ : ∀ f ∈ T,
      H.spoke b r (G.src f) ∈ F₁ ∧
      G.weight (H.spoke b r (G.src f)) ≤ max (G.weight e) (pE G (H.spoke b r) e) ∧
      H.spoke b r (G.dst f) ∈ F₁ ∧
      G.weight (H.spoke b r (G.dst f)) ≤ max (G.weight e) (pE G (H.spoke b r) e))
    (heσ : H.spoke b r (G.src e) ∈ F₁ ∧
      G.weight (H.spoke b r (G.src e)) ≤ max (G.weight e) (pE G (H.spoke b r) e) ∧
      H.spoke b r (G.dst e) ∈ F₁ ∧
      G.weight (H.spoke b r (G.dst e)) ≤ max (G.weight e) (pE G (H.spoke b r) e))
    {S : Finset E}
    (hmsf : IsMSFOf (portalGraph G (H.spoke b r)) S T)
    (hSconn : Conn (portalGraph G (H.spoke b r))
      (belowLe (portalGraph G (H.spoke b r)) S (G.weight e))
      (portal G (H.spoke b r) (G.src e)) (portal G (H.spoke b r) (G.dst e))) :
    StepDataP (G := G) H e F F₁ b r where
  hcons := hcons
  hproj := hproj
  hfroz := hfroz
  hret := hret
  hsub := hsub
  C := T
  hinc := hinc
  hCF := hTF
  hCσ := hTσ
  heσ := heσ
  hconn := IsMSFOf.below_span hmsf hSconn

end StepDataP

/-! ## 4. GY 上的应用：MSF 路线与严格子实例 -/

namespace StepPReturnDemo

open StepPFlex StepPAnyC

/-- `GY` 的四条边权均非负（5 / 1 / 1 / 3）。 -/
theorem GY_weight_nonneg (i : Fin 4) : 0 ≤ GY.weight i := by
  fin_cases i
  · change 0 ≤ GY.weight (0 : Fin 4); rw [GY_w0]; norm_num
  · change 0 ≤ GY.weight (1 : Fin 4); rw [GY_w1]; norm_num
  · change 0 ≤ GY.weight (2 : Fin 4); rw [GY_w2]; norm_num
  · change 0 ≤ GY.weight (3 : Fin 4); rw [GY_w3]; norm_num

/-- 单元素 `{1}` 在门户图上仍是森林：边 1 的像 `π(0) = 2 → π(2) = 3` 非自环。 -/
theorem isForest_single :
    IsForest (portalGraph GY StepPHFs.σZ) ({1} : Finset (Fin 4)) := by
  refine IsForest.insert IsForest.empty ?_ ?_
  · rw [src_portalGraph, dst_portalGraph, GY_src1, GY_dst1, portalY_0, portalY_2]
    decide
  · intro hc
    have heq := conn_empty_iff.mp hc
    rw [src_portalGraph, dst_portalGraph, GY_src1, GY_dst1, portalY_0, portalY_2] at heq
    exact absurd heq (by decide)

/-- `{1}` 是它自己的 MSF。 -/
theorem msf_self_single :
    IsMSFOf (portalGraph GY StepPHFs.σZ) ({1} : Finset (Fin 4)) {1} :=
  IsMSFOf.self_of_forest isForest_single

/-- 阈值 `w(e0) = 5` 下子实例 `{1}` 全在门限内。 -/
theorem belowLe_portal_single :
    belowLe (portalGraph GY StepPHFs.σZ) ({1} : Finset (Fin 4)) (GY.weight 0) = {1} := by
  ext f
  constructor
  · intro h
    obtain ⟨hf, -⟩ := belowLe_mem.mp h
    rw [Finset.mem_singleton] at hf
    rw [Finset.mem_singleton]
    exact hf
  · intro hf
    rw [Finset.mem_singleton] at hf
    subst hf
    refine belowLe_mem.mpr ⟨Finset.mem_singleton_self _, ?_⟩
    change GY.weight 1 ≤ GY.weight 0
    rw [GY_w1, GY_w0]
    norm_num

/-- 子实例 `{1}` 在门限下连通门户 `π(0) = 2` 与 `π(1) = 3`。 -/
theorem hSconn_single :
    Conn (portalGraph GY StepPHFs.σZ)
      (belowLe (portalGraph GY StepPHFs.σZ) ({1} : Finset (Fin 4)) (GY.weight 0))
      (portal GY StepPHFs.σZ (GY.src (0 : Fin 4)))
      (portal GY StepPHFs.σZ (GY.dst (0 : Fin 4))) := by
  rw [GY_src0, GY_dst0, portalY_0, portalY_1, belowLe_portal_single]
  have h := Conn.step (G := portalGraph GY StepPHFs.σZ) (1 : Fin 4)
    (Finset.mem_singleton_self (1 : Fin 4))
  rw [src_portalGraph, dst_portalGraph, GY_src1, GY_dst1, portalY_0, portalY_2] at h
  exact h

/-- 用 `ofMSF` 重推 231 批的 `demoY1`（返回集 `T = {1}`）。 -/
noncomputable def demoY1_via_MSF : StepDataP (G := GY) HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2) :=
  StepDataP.ofMSF (H := HY) (e := (0 : Fin 4)) (F := FY) (F₁ := FY)
    (b := (0 : Fin 2)) (r := (0 : Fin 2))
    HY_consistent HY_pref_slot (fun _ => rfl) (fun _ _ => le_refl FY) (le_refl FY)
    incY (T := ({1} : Finset (Fin 4)))
    (fun _ _ => Finset.mem_univ _) (fun f _ => Y_hCσ_any f) Y_heσ
    (S := ({1} : Finset (Fin 4))) msf_self_single hSconn_single

/-- 重推的见证与原 `demoY1` 的返回集一致。 -/
theorem demoY1_MSF_C : demoY1_via_MSF.C = ({1} : Finset (Fin 4)) := by
  unfold demoY1_via_MSF StepDataP.ofMSF
  rfl

/-- 子实例 `{1,2}`、返回 `{1}` 是支撑森林：`e = 2` 的像 `3 → 2` 由边 1 取对称连上。 -/
theorem span_single_of_pair :
    IsSpanningForestOf (portalGraph GY StepPHFs.σZ) ({1, 2} : Finset (Fin 4)) {1} := by
  refine ⟨isForest_single, ?_, ?_⟩
  · intro f hf
    rw [Finset.mem_singleton] at hf
    subst hf
    decide
  · intro f hf _
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · have h := Conn.step (G := portalGraph GY StepPHFs.σZ) (1 : Fin 4)
        (Finset.mem_singleton_self (1 : Fin 4))
      rw [src_portalGraph, dst_portalGraph, GY_src1, GY_dst1, portalY_0, portalY_2] at h
      exact h
    · rw [src_portalGraph, dst_portalGraph, GY_src2, GY_dst2, portalY_1, portalY_3]
      have h := Conn.step (G := portalGraph GY StepPHFs.σZ) (1 : Fin 4)
        (Finset.mem_singleton_self (1 : Fin 4))
      rw [src_portalGraph, dst_portalGraph, GY_src1, GY_dst1, portalY_0, portalY_2] at h
      exact Conn.symm h

/-- `{1}` 是**严格更大**的子实例 `{1,2}` 的 MSF（两元素同权 1，取最小者不增权）。 -/
theorem msf_pair_single :
    IsMSFOf (portalGraph GY StepPHFs.σZ) ({1, 2} : Finset (Fin 4)) {1} := by
  refine ⟨span_single_of_pair, ?_⟩
  intro T' hT'
  obtain ⟨hT'f, hT'S, hT'sp⟩ := hT'
  have hw1 : wsum (portalGraph GY StepPHFs.σZ) ({1} : Finset (Fin 4)) = 1 := by
    rw [wsum, Finset.sum_singleton]
    change GY.weight 1 = 1
    exact GY_w1
  have hne : T'.Nonempty := by
    by_contra h
    have h0 : T' = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hloop : (portalGraph GY StepPHFs.σZ).src (1 : Fin 4) ≠
        (portalGraph GY StepPHFs.σZ).dst (1 : Fin 4) := by
      rw [src_portalGraph, dst_portalGraph, GY_src1, GY_dst1, portalY_0, portalY_2]
      decide
    have hc := hT'sp (1 : Fin 4) (by decide) hloop
    rw [h0] at hc
    have heq := conn_empty_iff.mp hc
    rw [src_portalGraph, dst_portalGraph, GY_src1, GY_dst1, portalY_0, portalY_2] at heq
    exact absurd heq (by decide)
  obtain ⟨f, hf⟩ := hne
  have hsingle : GY.weight f ≤ wsum (portalGraph GY StepPHFs.σZ) T' := by
    change GY.weight f ≤ T'.sum (fun g => GY.weight g)
    exact Finset.single_le_sum (fun i _ => GY_weight_nonneg i) hf
  have hf12 := hT'S hf
  rw [Finset.mem_insert, Finset.mem_singleton] at hf12
  rcases hf12 with rfl | rfl
  · rw [GY_w1] at hsingle
    rw [hw1]
    exact hsingle
  · rw [GY_w2] at hsingle
    rw [hw1]
    norm_num at hsingle ⊢
    exact hsingle

/-- 严格子实例 `{1,2}` 下门限连通：边 1 的像 `2 → 3` 直达。 -/
theorem hSconn_pair :
    Conn (portalGraph GY StepPHFs.σZ)
      (belowLe (portalGraph GY StepPHFs.σZ) ({1, 2} : Finset (Fin 4)) (GY.weight 0))
      (portal GY StepPHFs.σZ (GY.src (0 : Fin 4)))
      (portal GY StepPHFs.σZ (GY.dst (0 : Fin 4))) := by
  rw [GY_src0, GY_dst0, portalY_0, portalY_1]
  have hmem : (1 : Fin 4) ∈ belowLe (portalGraph GY StepPHFs.σZ)
      ({1, 2} : Finset (Fin 4)) (GY.weight 0) :=
    belowLe_mem.mpr ⟨by decide, by change GY.weight 1 ≤ GY.weight 0; rw [GY_w1, GY_w0]; norm_num⟩
  have h := Conn.step (G := portalGraph GY StepPHFs.σZ) (1 : Fin 4) hmem
  rw [src_portalGraph, dst_portalGraph, GY_src1, GY_dst1, portalY_0, portalY_2] at h
  exact h

/-- 严格子实例 `T ⊊ S` 的 `StepDataP` 见证（`T = {1}`、`S = {1,2}`）。 -/
noncomputable def demoY1_strict : StepDataP (G := GY) HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2) :=
  StepDataP.ofMSF (H := HY) (e := (0 : Fin 4)) (F := FY) (F₁ := FY)
    (b := (0 : Fin 2)) (r := (0 : Fin 2))
    HY_consistent HY_pref_slot (fun _ => rfl) (fun _ _ => le_refl FY) (le_refl FY)
    incY (T := ({1} : Finset (Fin 4)))
    (fun _ _ => Finset.mem_univ _) (fun f _ => Y_hCσ_any f) Y_heσ
    (S := ({1, 2} : Finset (Fin 4))) msf_pair_single hSconn_pair

/-- 存在严格子实例见证：`T ⊊ S`、`T` 是 `S` 的 MSF、返回集 `= T`。 -/
theorem exists_strict_child :
    ∃ (T S : Finset (Fin 4)) (D : StepDataP (G := GY) HY (0 : Fin 4) FY FY (0 : Fin 2) (0 : Fin 2)),
      T ⊂ S ∧ IsMSFOf (portalGraph GY StepPHFs.σZ) S T ∧ D.C = T :=
  ⟨{1}, {1, 2}, demoY1_strict, by decide, msf_pair_single, rfl⟩

/-- `demoY1` 的返回集 `{1}` 落在 `{1,2}` 内。 -/
theorem demoY1_C_sub : demoY1.C ⊆ ({1, 2} : Finset (Fin 4)) := by
  intro f hf
  change f ∈ ({1} : Finset (Fin 4)) at hf
  rw [Finset.mem_singleton] at hf
  subst hf
  decide

/-- `mono_C` 把 231 批的 `C = {1}` 扩到 `{1,2}`，与 232 批的 `demoYC {1,2}` 同集。 -/
theorem demoYC_mono_12 :
    (StepDataP.mono_C (D := (demoY1 : StepDataP (G := GY) HY (0 : Fin 4) FY FY
        (0 : Fin 2) (0 : Fin 2)))
      (C' := ({1, 2} : Finset (Fin 4))) demoY1_C_sub
      (fun _ _ => Finset.mem_univ _) (fun f _ => Y_hCσ_any f)).C
      = (demoYC {1, 2} (by decide)).C := by
  unfold StepDataP.mono_C demoYC
  rfl

end StepPReturnDemo

end

end DLMST