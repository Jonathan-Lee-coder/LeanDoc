import DLMST.OneStep
import DLMST.ForestCard

/-!
# 第 133 批：`StepData` 的 `hmsf`／`hlift` 在一般分支可满足

第 132 批把「`StepData` 的 `hmsf`／`hlift` 在一般分支（`pE > w(e)`）是否可满足」列为唯一未决项。
本批回答它：**可满足**，并且给出一个完整的 `StepData` 见证，其中 `badFor` 非空真地由 `project`
轮次触发。

## 分支二分（一般定理）

`StepData.conn`（第 124 批，Claim 3.6）说明子森林在阈值 `max{w(e), pE}` 上连接 `e` 的两端，
而 `hsub` 把它搬进层级森林 `F`。于是：

* 若 `pE ≤ w(e)`（轻分支），`max = w(e)`，`e` 直接**被支持**（`supported_of_pE_le`）——
  所以任何一个**不支持**边的 `StepData` 都必然落在 `pE > w(e)`（`pE_gt_of_unsupp`）；
* 一般分支 `pE > w(e)` 时，`claim_3_6` 只给出阈值 `pE` 上的连接，与本轮开始时的森林
  `H.forest b r`（`hproj` 的投影判据就作用在它上面）**不相矛盾**：重边连接的“返回”可以在
  本轮之内到达。这正是论文 project 情形的内容。

## 具体见证（一般分支）

顶点 `{0,1,2,3}`，四条边：`e = 0`（`0–1`，权 `1`）、`l = 1`（`2–3`，权 `1`）、
`x = 2`（`0–2`，权 `5`）、`y = 3`（`1–3`，权 `5`）。辐条 `σ = (x, y, l, l)`：

* 两端辐条 `x, y` 重（`5`），故 `pE = 5 > 1 = w(e)`——一般分支；
* 端口 `π(0) = 2`、`π(1) = 3` 不同，本轮开始的森林只含轻边 `{l}`，
  阈值 `pE` 下 `0` 与 `1` 仍不连通，故动作是 `project`（`hproj`）；
* 子实例 `S = F₁ = {l, x, y}`：`F₁` 是自身的 MSF（`hmsf` 取 `S = F₁` 的退化形态），
  提升路径 `es = [l]` 在阈值 `w(e) = 1` 上把端口 `2, 3` 连起来（`hlift`）；
* 层级森林 `F = F₁` 在阈值 `pE = 5` 上连通 `0, 1`（`D.conn` 的结论），但在阈值 `1` 上不连通，
  故 `e` **不被支持**；下一个轮次森林已长到 `F₁`，动作变成 `find`，于是 `(0,0)` 是 `project`
  型坏轮（`badProject`），`badFor` 由 `StepData.badFor` 非空真地得出。

**边界（记账）**：见证里子实例取成子森林本身（`S = F₁`），接口允许但这种形态是退化的——
所有辐条都来自 `F₁` 的边，`S` 严格大于 `F₁` 且批次可实现的版本仍未构造；把该见证提升到
`DriverCall` 层（调用森林与历史必须同时来自扫描/选择集）也仍未做（B1／B7 接口）。
本批只机检：`hmsf`、`hlift`、`hproj` 等字段在一般分支**同时可满足**，且 `badFor` 的推导链
在该见证上确实非空真。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 分支二分：轻分支强制支持 -/

namespace StepData

variable {t : ℕ} {H : History V E t} {e : E} {F F₁ : Finset E} {b r : Fin t}

/-- **`pE ≤ w(e)` 时 `StepData` 直接给出支持。** `D.conn` 在阈值 `max{w(e), pE} = w(e)` 上连接
`e` 的两端，`hsub` 把它搬进层级森林 `F`。因此“不支持”的边不可能有轻辐条的 `StepData`。 -/
theorem supported_of_pE_le (D : StepData (G := G) H e F F₁ b r)
    (hp : pE G (H.spoke b r) e ≤ G.weight e) : supported G F e := by
  have hconn := D.conn
  rw [max_eq_left hp] at hconn
  exact hconn.mono (belowLe_subset D.hsub _)

/-- **不支持的边迫使一般分支**：任何 `StepData` 都满足 `w(e) < pE`。 -/
theorem pE_gt_of_unsupp (D : StepData (G := G) H e F F₁ b r)
    (hnot : ¬ supported G F e) : G.weight e < pE G (H.spoke b r) e :=
  lt_of_not_ge fun hp => hnot (D.supported_of_pE_le hp)

end StepData

/-- **连通性保持一个顶点集上的隶属关系**：若 `F` 的每条边的两端对 `P` 的隶属一致，则 `F`-可达
保持它。第 133 批见证里的所有非连通性断言都由此一次性得到。 -/
theorem conn_iff_mem {F : Finset E} {P : Finset V}
    (hP : ∀ e ∈ F, (G.src e ∈ P ↔ G.dst e ∈ P)) {u v : V} (h : Conn G F u v) :
    (u ∈ P ↔ v ∈ P) := by
  induction h with
  | refl _ => exact Iff.rfl
  | step e he => exact hP e he
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

namespace GeneralWitness

/-! ## 见证图：四条边 `e, l, x, y` -/

/-- 见证图：`e = 0`（`0–1`），`l = 1`（`2–3`），`x = 2`（`0–2`），`y = 3`（`1–3`）。
`e, l` 权 `1`；`x, y` 权 `5`。 -/
def GW : WGraph (Fin 4) (Fin 4) where
  endpoints e :=
    if e = 0 then (0, 1) else if e = 1 then (2, 3) else if e = 2 then (0, 2) else (1, 3)
  weight e := if e = 0 ∨ e = 1 then (1 : ℝ) else 5

theorem GW_src0 : GW.src (0 : Fin 4) = 0 := by decide
theorem GW_dst0 : GW.dst (0 : Fin 4) = 1 := by decide
theorem GW_src1 : GW.src (1 : Fin 4) = 2 := by decide
theorem GW_dst1 : GW.dst (1 : Fin 4) = 3 := by decide
theorem GW_src2 : GW.src (2 : Fin 4) = 0 := by decide
theorem GW_dst2 : GW.dst (2 : Fin 4) = 2 := by decide
theorem GW_src3 : GW.src (3 : Fin 4) = 1 := by decide
theorem GW_dst3 : GW.dst (3 : Fin 4) = 3 := by decide

theorem GW_w0 : GW.weight (0 : Fin 4) = 1 := rfl
theorem GW_w1 : GW.weight (1 : Fin 4) = 1 := rfl
theorem GW_w2 : GW.weight (2 : Fin 4) = 5 := rfl
theorem GW_w3 : GW.weight (3 : Fin 4) = 5 := rfl

/-- 辐条：`σ(0) = x`，`σ(1) = y`（两端重，`pE = 5`），`σ(2) = σ(3) = l`（内点轻，满足 `LiftsLe`
对辐条权重的限制）。 -/
def σW : Fin 4 → Fin 4 := fun x => if x = 0 then 2 else if x = 1 then 3 else 1

theorem σW_0 : σW (0 : Fin 4) = 2 := by decide
theorem σW_1 : σW (1 : Fin 4) = 3 := by decide
theorem σW_2 : σW (2 : Fin 4) = 1 := by decide
theorem σW_3 : σW (3 : Fin 4) = 1 := by decide

theorem portal_0 : portal GW σW (0 : Fin 4) = 2 := by decide
theorem portal_1 : portal GW σW (1 : Fin 4) = 3 := by decide
theorem portal_2 : portal GW σW (2 : Fin 4) = 3 := by decide
theorem portal_3 : portal GW σW (3 : Fin 4) = 2 := by decide

/-- `pE = 5`：两端辐条 `x, y` 的权都是 `5`。 -/
theorem pEW : pE GW σW (0 : Fin 4) = 5 := by
  simp only [pE, pmax, GW_src0, GW_dst0, σW_0, σW_1]
  rw [GW_w2, GW_w3, max_self]

/-- 一般分支：`w(e) = 1 < 5 = pE`。 -/
theorem general_branch : GW.weight (0 : Fin 4) < pE GW σW (0 : Fin 4) := by
  rw [pEW, GW_w0]
  norm_num

/-! ## 非连通性：阈值 `1` 下 `0` 与 `1` 不连通 -/

/-- 阈值 `1` 上的森林只剩轻边 `l`，`0` 不在此分量里。 -/
theorem not_conn_belowLe_one (θ : ℝ) :
    ¬ Conn GW (belowLe GW ({1} : Finset (Fin 4)) θ) (0 : Fin 4) (1 : Fin 4) := by
  intro h
  have hP : ∀ e ∈ belowLe GW ({1} : Finset (Fin 4)) θ,
      (GW.src e ∈ ({0, 2, 3} : Finset (Fin 4)) ↔
        GW.dst e ∈ ({0, 2, 3} : Finset (Fin 4))) := by
    intro e he
    have he1 : e = 1 := Finset.mem_singleton.mp (belowLe_mem.mp he).1
    subst he1
    rw [GW_src1, GW_dst1]
    decide
  have hmem : (0 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) := by decide
  have h1 := (conn_iff_mem hP h).mp hmem
  exact absurd h1 (by decide)

/-- 阈值 `1` 上的森林就是单边 `{l}`：`0` 与 `1` 在该边集上不连通。 -/
theorem not_conn_singleton : ¬ Conn GW ({1} : Finset (Fin 4)) (0 : Fin 4) (1 : Fin 4) := by
  intro h
  have hP : ∀ e ∈ ({1} : Finset (Fin 4)),
      (GW.src e ∈ ({0, 2, 3} : Finset (Fin 4)) ↔
        GW.dst e ∈ ({0, 2, 3} : Finset (Fin 4))) := by
    intro e he
    have he1 : e = 1 := Finset.mem_singleton.mp he
    subst he1
    rw [GW_src1, GW_dst1]
    decide
  have hmem : (0 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) := by decide
  exact absurd ((conn_iff_mem hP h).mp hmem) (by decide)

/-- 层林 `F₁ = {l, x, y}` 在阈值 `w(e) = 1` 上等于 `{l}`。 -/
theorem belowLe_F1 :
    belowLe GW ({1, 2, 3} : Finset (Fin 4)) (GW.weight (0 : Fin 4)) = {1} := by
  ext g
  simp only [belowLe_mem, GW_w0]
  fin_cases g <;> simp [GW]

/-- 见证实例中 `e = 0` 不被支持。 -/
theorem stepW_not_supported : ¬ supported GW ({1, 2, 3} : Finset (Fin 4)) (0 : Fin 4) := by
  intro h
  have h' : Conn GW (belowLe GW ({1, 2, 3} : Finset (Fin 4)) (GW.weight 0)) 0 1 := h
  rw [belowLe_F1] at h'
  exact not_conn_singleton h'

/-! ## 本轮状态：森林 `{l}`，动作 `project` -/

/-- 轮次森林：只有 `(0,0)` 的森林是 `{l}`，其余都是 `F₁ = {l, x, y}`。 -/
def FW : Fin 2 → Fin 2 → Finset (Fin 4) :=
  fun b i => if b = 0 ∧ i = 0 then {1} else {1, 2, 3}

/-- 见证历史：辐条恒为 `σ`，动作按状态定义（`hcons` 因而是 `rfl`）。 -/
noncomputable def HW : History (Fin 4) (Fin 4) 2 where
  spoke := fun _ _ => σW
  forest := FW
  pref := fun e b i => actOf GW σW (FW b i) e

theorem HW_FW_00 : FW (0 : Fin 2) (0 : Fin 2) = {1} := by simp [FW]
theorem HW_FW_01 : FW (0 : Fin 2) (1 : Fin 2) = {1, 2, 3} := by simp [FW]

/-- 本轮开始时的森林 `{l}` 在阈值 `pE = 5` 下不连 `0, 1`，端口 `2 ≠ 3`：动作是 `project`。 -/
theorem not_prefFind_one : ¬ prefFind GW σW ({1} : Finset (Fin 4)) (0 : Fin 4) := by
  intro h
  rcases h with h | h | h | h
  · exact h (Or.inl (by decide))
  · exact h (Or.inl (by decide))
  · rw [GW_src0, GW_dst0, portal_0, portal_1] at h
    exact absurd h (by decide)
  · rw [GW_src0, GW_dst0] at h
    exact not_conn_belowLe_one (pE GW σW 0) h

theorem HW_pref_00 : HW.pref (0 : Fin 4) (0 : Fin 2) (0 : Fin 2) = Pref.project := by
  show actOf GW σW (FW 0 0) (0 : Fin 4) = Pref.project
  rw [HW_FW_00]
  exact actOf_project not_prefFind_one

/-- 本轮之后森林长到 `F₁`，阈值 `pE = 5` 下 `0, 1` 连通：动作变成 `find`。 -/
theorem HW_find_01 : HW.pref (0 : Fin 4) (0 : Fin 2) (1 : Fin 2) = Pref.find := by
  show actOf GW σW (FW 0 1) (0 : Fin 4) = Pref.find
  rw [HW_FW_01]
  apply actOf_find
  refine Or.inr (Or.inr (Or.inr ?_))
  rw [pEW, GW_src0, GW_dst0]
  have h1 : (1 : Fin 4) ∈ belowLe GW ({1, 2, 3} : Finset (Fin 4)) (5 : ℝ) := by
    rw [belowLe_mem]
    exact ⟨by decide, by norm_num [GW_w1]⟩
  have h2 : (2 : Fin 4) ∈ belowLe GW ({1, 2, 3} : Finset (Fin 4)) (5 : ℝ) := by
    rw [belowLe_mem]
    exact ⟨by decide, by norm_num [GW_w2]⟩
  have h3 : (3 : Fin 4) ∈ belowLe GW ({1, 2, 3} : Finset (Fin 4)) (5 : ℝ) := by
    rw [belowLe_mem]
    exact ⟨by decide, by norm_num [GW_w3]⟩
  have c02 : Conn GW (belowLe GW ({1, 2, 3} : Finset (Fin 4)) (5 : ℝ)) 0 2 :=
    Conn.step 2 h2
  have c23 : Conn GW (belowLe GW ({1, 2, 3} : Finset (Fin 4)) (5 : ℝ)) 2 3 :=
    Conn.step 1 h1
  have c31 : Conn GW (belowLe GW ({1, 2, 3} : Finset (Fin 4)) (5 : ℝ)) 3 1 :=
    (Conn.step 3 h3).symm
  exact c02.trans (c23.trans c31)

/-- 见证实例的 `(0,0)` 轮是 `project` 型坏轮（之后同块的轮次是 `find`）。 -/
theorem HW_badProject : badProject (HW.pref (0 : Fin 4)) (0 : Fin 2) (0 : Fin 2) := by
  refine ⟨HW_pref_00, ?_⟩
  intro j hj
  have hj1 : j = (1 : Fin 2) := by
    apply Fin.ext
    show (j : ℕ) = 1
    have := j.isLt
    omega
  rw [hj1]
  exact HW_find_01

/-- 见证实例的 `(0,0)` 轮对 `e = 0` 是坏轮（不需要 `StepData`）。 -/
theorem HW_badFor : HW.badFor (0 : Fin 4) ((0 : Fin 2), (0 : Fin 2)) :=
  Or.inl HW_badProject

/-! ## 子森林 `F₁ = {l, x, y}` 是其自身的 MSF -/

/-- `F₁` 是森林：按 `3, 2, 1` 的顺序可插入（每步两端未连通）。 -/
theorem forest_W : IsForest GW ({1, 2, 3} : Finset (Fin 4)) := by
  have h3 : IsForest GW ({3} : Finset (Fin 4)) :=
    IsForest.add IsForest.empty (by rw [GW_src3, GW_dst3]; decide)
      (by
        intro h
        have h' := conn_empty h
        rw [GW_src3, GW_dst3] at h'
        exact absurd h' (by decide))
  have h23 : IsForest GW ({2, 3} : Finset (Fin 4)) :=
    IsForest.add h3 (by rw [GW_src2, GW_dst2]; decide)
      (by
        intro h
        have hP : ∀ e ∈ ({3} : Finset (Fin 4)),
            (GW.src e ∈ ({0} : Finset (Fin 4)) ↔ GW.dst e ∈ ({0} : Finset (Fin 4))) := by
          intro e he
          have he3 : e = 3 := Finset.mem_singleton.mp he
          subst he3
          rw [GW_src3, GW_dst3]
          decide
        have hmem : (0 : Fin 4) ∈ ({0} : Finset (Fin 4)) := by decide
        have h1 := (conn_iff_mem hP h).mp hmem
        exact absurd h1 (by decide))
  have h123 : IsForest GW (insert (1 : Fin 4) ({2, 3} : Finset (Fin 4))) :=
    IsForest.add h23 (by rw [GW_src1, GW_dst1]; decide)
      (by
        intro h
        have hP : ∀ e ∈ ({2, 3} : Finset (Fin 4)),
            (GW.src e ∈ ({0, 2} : Finset (Fin 4)) ↔
              GW.dst e ∈ ({0, 2} : Finset (Fin 4))) := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | he
          · rw [GW_src2, GW_dst2]
            decide
          · have he3 : e = 3 := Finset.mem_singleton.mp he
            subst he3
            rw [GW_src3, GW_dst3]
            decide
        have hmem : (2 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) := by decide
        have h1 := (conn_iff_mem hP h).mp hmem
        exact absurd h1 (by decide))
  exact h123

/-- **`F₁` 是 `G[S]`（`S = F₁`）的 MSF**：`F₁` 已是生成森林且 `⊆ S` 与最小性都由“生成森林的边数
达到 `|S|`”给出——任何生成森林 `T' ⊆ S` 经分量恒等式必有 `|T'| = 3 = |S|`，故 `T' = S`。 -/
theorem isMSFOf_W :
    IsMSFOf GW ({1, 2, 3} : Finset (Fin 4)) ({1, 2, 3} : Finset (Fin 4)) := by
  refine ⟨⟨forest_W, fun _ h => h, ?_⟩, ?_⟩
  · intro e he _
    exact Conn.step e he
  · intro T' hT'
    obtain ⟨hT'f, hT'S, hT'sp⟩ := hT'
    have h02 : Conn GW T' 0 2 := hT'sp 2 (by decide) (by decide)
    have h23 : Conn GW T' 2 3 := hT'sp 1 (by decide) (by decide)
    have h13 : Conn GW T' 1 3 := hT'sp 3 (by decide) (by decide)
    have h03 : Conn GW T' 0 3 := h02.trans h23
    have h01 : Conn GW T' 0 1 := h03.trans h13.symm
    have hconst : ∀ v : Fin 4, comp GW T' v = comp GW T' 0 := by
      intro v
      fin_cases v
      · rfl
      · exact (comp_eq_of_conn h01).symm
      · exact (comp_eq_of_conn h02).symm
      · exact (comp_eq_of_conn h03).symm
    have hcomp : compCount GW T' = 1 := by
      show (Finset.univ.image (comp GW T')).card = 1
      have himg : (Finset.univ.image (comp GW T')) = {comp GW T' 0} := by
        ext c
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨v, hv⟩
          exact hv.symm.trans (hconst v)
        · intro hc
          exact ⟨0, hc.symm⟩
      rw [himg, Finset.card_singleton]
    have hcard := card_add_compCount hT'f
    rw [show Fintype.card (Fin 4) = 4 from by simp, hcomp] at hcard
    have hT'3 : T'.card = 3 := by omega
    have heq : T' = ({1, 2, 3} : Finset (Fin 4)) :=
      Finset.eq_of_subset_of_card_le hT'S (by rw [hT'3]; decide)
    show wsum GW ({1, 2, 3} : Finset (Fin 4)) ≤ wsum GW T'
    rw [heq]

/-! ## 完整的 `StepData` 见证 -/

/-- **一般分支的 `StepData` 见证**：`pE = 5 > 1 = w(e)`，`hmsf`／`hlift`／`hproj` 同时成立。 -/
noncomputable def stepW :
    StepData (G := GW) HW (0 : Fin 4) ({1, 2, 3} : Finset (Fin 4))
      ({1, 2, 3} : Finset (Fin 4)) (0 : Fin 2) (0 : Fin 2) where
  hcons := fun _ _ _ => rfl
  hproj := HW_pref_00
  hfroz := fun _ => rfl
  hret := by
    intro i hi
    have hi1 : i = (1 : Fin 2) := by
      apply Fin.ext
      show (i : ℕ) = 1
      have := i.isLt
      omega
    rw [hi1]
    show ({1, 2, 3} : Finset (Fin 4)) ⊆ FW 0 1
    rw [HW_FW_01]
  hsub := fun _ h => h
  S := {1, 2, 3}
  es := [1]
  hmsf := isMSFOf_W
  hspoke := by
    intro x
    fin_cases x
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  hlift := by
    show LiftsLe GW σW ({1, 2, 3} : Finset (Fin 4)) (GW.weight (0 : Fin 4))
      (portal GW σW (0 : Fin 4)) [1] (portal GW σW (1 : Fin 4))
    rw [portal_0, portal_1, GW_w0]
    exact LiftsLe.step (q := 2) (p := 3) (a := 3) (b := 2) (f := 1) (es := [])
      ⟨portal_3, portal_2, Or.inr ⟨GW_src1, GW_dst1⟩⟩
      ⟨by decide, by decide, by decide⟩
      ⟨by norm_num [GW_w1], by norm_num [σW_3, GW_w1], by norm_num [σW_2, GW_w1]⟩
      LiftsLe.nil
  hσS := by
    intro x
    fin_cases x <;> decide

/-- 见证的 `hmsf`：`hmsf` 字段在一般分支可满足。 -/
theorem stepW_hmsf :
    IsMSFOf GW ({1, 2, 3} : Finset (Fin 4)) ({1, 2, 3} : Finset (Fin 4)) :=
  stepW.hmsf

/-- 见证的 `hlift`：`hlift` 字段在一般分支可满足（`es = [l]`，阈值 `w(e) = 1`）。 -/
theorem stepW_hlift :
    LiftsLe GW σW ({1, 2, 3} : Finset (Fin 4)) (GW.weight (0 : Fin 4))
      (portal GW σW (GW.src (0 : Fin 4))) [1] (portal GW σW (GW.dst (0 : Fin 4))) :=
  stepW.hlift

/-- **`badFor` 经 `StepData` 非空真地得出**：不支持 + 完整 `StepData` ⟹ `(0,0)` 是坏轮。 -/
theorem stepW_badFor : HW.badFor (0 : Fin 4) ((0 : Fin 2), (0 : Fin 2)) :=
  stepW.badFor stepW_not_supported

end GeneralWitness

end DLMST