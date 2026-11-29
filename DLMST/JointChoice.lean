import DLMST.DriverEvidence
import DLMST.GeneralReturn

/-!
# 第一百三十七批：B6 联合好调度——调度是构造出来的，不是假设出来的

第 115 批的 `EvidenceOn` 里有两项「调用自己的数据」前提：`hgood`（本调用的调度用
`R.sched` 时对所有合法历史都好）和 `hsupply`（每轮每顶点有不入森林的批次边）。第 135 批的
`exists_good_schedule` 只给出**某个** `ρ`，但 `hgood` 要的是 `R.sched` 那一个——这是 B6 的「联合
选择」缺口。本文件的解法是**换方向**：不是把给定的调用凑到好调度，而是**围绕好调度构造调用**。

* `supplyFor ρ`：给定调度 `ρ`，每个顶点都有一条实例边不入最终扫描森林——这就是构造调用所需的
  全部供给数据（论文的 `D` 集）。
* `driverOfGood`：从**任意**调度 `ρ` 出发，取 `slot := schedToSlot ρ`、批次 `B ≡ E₀`、`quota = 1`、
  `Pp = ∅`，构造一个 `DriverCall`。`sched_driverOfGood` 证明它的 `sched` 正是 `ρ`：**任何调度都能
  成为调用的自带调度**，于是 `exists_good_schedule` 的 `ρ` 与「自带」不再冲突。
* `goodSchedule_of_bound`：数值不等式 `|E₀|·log 2 ≤ (2√2+4)t²√(|E₀||P|) + 2|E₀|/t` 直接给出
  `hgood`（经 `lostOn_log_le_of_bound`，无需平均化）。
* `evidenceOn_of_supply` / `card_U_le_number_bound_of_supply` / `…_of_driverOfGood`：把这两项
  接进 §3.5 的每调用计数。**B6 之后剩下的前提只有**：供给（`D` 集）和 Lemma 3.7 的逐边结论
  `edge_ok`/`hbad`。
* 见证（第 134 批的 `GG`）：`supplyFor_G` 给出供给；`hnum_G` 给出数值不等式；
  `hedgeGG` 证明**该见证上 `edge_ok` 无需任何前提**——`GG` 的不支持边只有边 2
  （`not_supported_two`），其余六条都支持（在 `F` 内或经轻边连通），而边 2 恰在自带轮次上坏
  （`callGG_badFor`）。于是 `evidenceGG : EvidenceOn callGG` **无前提**，`card_U_G` 是 §3.5 在该
  调用上的完整结论。

边界（记账）：`hedgeGG` 之所以免费，是因为见证图的不支持集恰为单点、且该点的坏性已有第 134 批的
机检证明；**一般实例**上「不支持边必在自带轮次上坏」仍是论文的算法过程结论（Lemma 3.7 的一般形，
B1／B7 的接口问题不变）。本批消除的是 B6（调度选择），不是 Lemma 3.7。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-! ## 调度与槽位的互逆 -/

/-- **`roundIdx` 与 `schedToSlot` 互逆**（同一 `Fin.cast`）。 -/
theorem roundIdx_schedToSlot (ρ : Sched E t) (e : E) :
    roundIdx t (ρ e) = schedToSlot ρ e := rfl

/-- **调用的 `sched` 与 `slot` 是同一调度**：`schedToSlot R.sched = R.slot`。 -/
theorem schedToSlot_sched (R : DriverCall G P E₀ t) [Nonempty E] :
    schedToSlot R.sched = R.slot := by
  funext e
  rw [← roundIdx_schedToSlot, sched_slot]

/-! ## 供给即调度：围绕调度构造调用 -/

/-- **构造调用所需的供给数据**：固定调度 `ρ`，每个顶点都有一条实例边不入最终扫描森林
（`preF sc t²`）——论文的 `D` 集。 -/
def supplyFor (P : Finset V) (E₀ : Finset E) (t : ℕ) (ρ : Sched E t) : Prop :=
  ∀ v : V, ∃ e ∈ E₀, incident G v e ∧
    e ∉ preF (G := G) (scanOfSlot (schedToSlot ρ) P E₀) (t ^ 2)

/-- **围绕调度构造调用**：`slot := schedToSlot ρ`、批次 `≡ E₀`、`quota = 1`、`Pp = ∅`。供给来自
`supplyFor ρ`，端点几何来自实例。 -/
noncomputable def driverOfGood (P : Finset V) (E₀ : Finset E) (t : ℕ) (ρ : Sched E t)
    (hS : supplyFor (G := G) P E₀ t ρ)
    (hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) : DriverCall G P E₀ t where
  slot := schedToSlot ρ
  Pp := ∅
  hP' := Finset.empty_subset P
  hbudget := by simp
  hends := hends
  B := fun _ _ => E₀
  quota := 1
  hquota := le_refl 1
  hsupply := by
    intro i j v
    obtain ⟨e, he, hinc, hout⟩ := hS v
    exact ⟨e, mem_Bv.mpr ⟨he, hinc⟩, hout⟩

/-- **构造出的调用的自带调度就是 `ρ`。** 这是 B6 的桥：`exists_good_schedule` 给出的调度可被
直接装成一个调用，于是「好调度」与「自带调度」说的是同一个对象。 -/
theorem sched_driverOfGood (P : Finset V) (E₀ : Finset E) (t : ℕ) (ρ : Sched E t)
    (hS : supplyFor (G := G) P E₀ t ρ)
    (hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) [Nonempty E] :
    (driverOfGood (G := G) P E₀ t ρ hS hends).sched = ρ := by
  funext e
  show (roundIdx t).symm (schedToSlot ρ e) = ρ e
  rw [← roundIdx_schedToSlot]
  exact (roundIdx t).symm_apply_apply (ρ e)

/-- 构造出的调用的 `slot` 是 `schedToSlot ρ`（定义展开，便于与已有调用比较）。 -/
theorem slot_driverOfGood (P : Finset V) (E₀ : Finset E) (t : ℕ) (ρ : Sched E t)
    (hS : supplyFor (G := G) P E₀ t ρ)
    (hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) :
    (driverOfGood (G := G) P E₀ t ρ hS hends).slot = schedToSlot ρ := rfl

/-! ## 数值界 ⟹ 好调度 -/

/-- **数值不等式直接给出 `hgood`**：`|E₀|·log 2 ≤ (2√2+4)t²√(|E₀||P|) + 2|E₀|/t` 时，任何调度
都对所有合法历史好（`lostOn ≤ |E₀|`，无需 `exists_good_schedule` 的平均化）。 -/
theorem goodSchedule_of_bound (P : Finset V) (E₀ : Finset E) (t : ℕ) (ρ : Sched E t) {e₀ : E}
    (hnum : (E₀.card : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
        Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ)) :
    ∀ H : History V E t, LegalOn (G := G) P E₀ e₀ H →
      (H.lostOn E₀ ρ : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
            Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ) :=
  fun H _ => lostOn_log_le_of_bound hnum H ρ

/-! ## §3.5 的每调用计数，只剩供给与 Lemma 3.7 -/

/-- **证据，用数值界替代好调度前提**（`hc` 真值、`hlost` 数值、`edge_ok` 逐边）。 -/
noncomputable def evidenceOn_of_supply (R : DriverCall G P E₀ t) (e₀ : E)
    (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card) [Nonempty E]
    (hnum : (E₀.card : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
        Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ))
    (hedge : ∀ e ∈ E₀, ¬ supported G R.roundData.F e →
      R.history.errOf (estOfOn E₀ R.sched (truthCand R)) e (R.sched e)) :
    EvidenceOn R :=
  evidenceOn_of_good_schedule R e₀ hB hP0 (goodSchedule_of_bound P E₀ t R.sched hnum) hedge

/-- **§3.5 的每调用计数**：`hgood` 换成数值不等式，其余同 `card_U_le_number_bound_of_truth`。 -/
theorem card_U_le_number_bound_of_supply (R : DriverCall G P E₀ t) (e₀ : E)
    (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card) (ht : 2 ≤ t) [Nonempty E]
    (hnum : (E₀.card : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
        Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ))
    (hedge : ∀ e ∈ E₀, ¬ supported G R.roundData.F e →
      R.history.errOf (estOfOn E₀ R.sched (truthCand R)) e (R.sched e)) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_truth R e₀ hB hP0 ht
    (goodSchedule_of_bound P E₀ t R.sched hnum) hedge

/-- **构造出的调用的完整计数**：供给 + 数值 + 逐边坏性，结论直接落在 `driverOfGood` 的 `U` 上。 -/
theorem card_U_le_number_bound_of_driverOfGood (P : Finset V) (E₀ : Finset E) (t : ℕ)
    (ρ : Sched E t) (hS : supplyFor (G := G) P E₀ t ρ)
    (hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (e₀ : E)
    (hP0 : 0 < P.card) (ht : 2 ≤ t) [Nonempty E]
    (hnum : (E₀.card : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
        Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) + 2 * (E₀.card : ℝ) / (t : ℝ))
    (hedge : ∀ e ∈ E₀, ¬ supported G (driverOfGood (G := G) P E₀ t ρ hS hends).roundData.F e →
      (driverOfGood (G := G) P E₀ t ρ hS hends).history.errOf
        (estOfOn E₀ (driverOfGood (G := G) P E₀ t ρ hS hends).sched
          (truthCand (driverOfGood (G := G) P E₀ t ρ hS hends))) e
        ((driverOfGood (G := G) P E₀ t ρ hS hends).sched e)) :
    (((driverOfGood (G := G) P E₀ t ρ hS hends).roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_supply (driverOfGood (G := G) P E₀ t ρ hS hends) e₀
    (fun _ _ => Finset.Subset.refl E₀) hP0 ht hnum hedge

end DriverCall

/-! ## 第 134 批见证上的 B6 全流程 -/

namespace JointChoiceDemo

open DriverGeneral

/-- 见证调用的自带调度。 -/
noncomputable def ρG : Sched (Fin 7) 4 := DriverGeneral.callGG.sched

/-- `ρG` 的槽位就是见证调用的槽位。 -/
theorem schedToSlot_ρG : schedToSlot ρG = DriverGeneral.callGG.slot :=
  DriverCall.schedToSlot_sched DriverGeneral.callGG

/-- 见证调用的扫描就是 `scanGG`。 -/
theorem scan_ρG :
    scanOfSlot (schedToSlot ρG) (Finset.univ : Finset (Fin 4))
      (Finset.univ : Finset (Fin 7)) = DriverGeneral.scanGG := by
  show DriverGeneral.callGG.sc = DriverGeneral.scanGG
  exact DriverGeneral.callGG_sc

/-- 最终森林是 `{0,1,3}`。 -/
theorem preF_ρG :
    preF (G := DriverGeneral.GG) (scanOfSlot (schedToSlot ρG)
      (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 7))) (4 ^ 2) =
      ({0, 1, 3} : Finset (Fin 7)) := by
  rw [scan_ρG]
  exact DriverGeneral.preF_sixteen

/-- 见证调用的 `roundData.F` 是 `{0,1,3}`。 -/
theorem F_callGG :
    DriverGeneral.callGG.roundData.F = ({0, 1, 3} : Finset (Fin 7)) := by
  rw [DriverCall.roundData_F]
  exact preF_ρG

/-- **供给在见证图上成立**：每个顶点都有不入森林的实例边（`2/6/4`，边 4 同时服务顶点 2 与 3）。 -/
theorem supplyFor_G :
    DriverCall.supplyFor (G := DriverGeneral.GG) (Finset.univ : Finset (Fin 4))
      (Finset.univ : Finset (Fin 7)) 4 ρG := by
  intro v
  fin_cases v
  · exact ⟨2, Finset.mem_univ _, Or.inl (by decide), by rw [preF_ρG]; decide⟩
  · exact ⟨6, Finset.mem_univ _, Or.inl (by decide), by rw [preF_ρG]; decide⟩
  · exact ⟨4, Finset.mem_univ _, Or.inl (by decide), by rw [preF_ρG]; decide⟩
  · exact ⟨4, Finset.mem_univ _, Or.inr (by decide), by rw [preF_ρG]; decide⟩

/-- 见证实例的端点几何。 -/
theorem hends_G :
    ∀ e ∈ (Finset.univ : Finset (Fin 7)),
      DriverGeneral.GG.src e ∈ (Finset.univ : Finset (Fin 4)) ∧
        DriverGeneral.GG.dst e ∈ (Finset.univ : Finset (Fin 4)) :=
  fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩

/-- **围绕见证调用自己的调度构造的调用**：`slot = schedToSlot ρG = callGG.slot`。 -/
noncomputable def driverGG :
    DriverCall DriverGeneral.GG (Finset.univ : Finset (Fin 4))
      (Finset.univ : Finset (Fin 7)) 4 :=
  DriverCall.driverOfGood (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 7)) 4 ρG
    supplyFor_G hends_G

/-- 构造出的调度与见证调用的调度一致。 -/
theorem sched_driverGG : driverGG.sched = ρG :=
  DriverCall.sched_driverOfGood _ _ _ _ supplyFor_G hends_G

/-- 构造出的槽位与见证调用的槽位一致——联合选择在见证上的相容性检查。 -/
theorem slot_driverGG : driverGG.slot = DriverGeneral.callGG.slot := by
  show schedToSlot ρG = DriverGeneral.callGG.slot
  exact schedToSlot_ρG

/-- **数值不等式在见证上成立**：`7·log 2 ≤ 99.5 ≤ (2√2+4)·16·√28 + 3.5`。 -/
theorem hnum_G :
    ((Finset.univ : Finset (Fin 7)).card : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (4 : ℝ) ^ 2 *
        Real.sqrt (((Finset.univ : Finset (Fin 7)).card : ℝ) *
          ((Finset.univ : Finset (Fin 4)).card : ℝ)) +
        2 * ((Finset.univ : Finset (Fin 7)).card : ℝ) / (4 : ℝ) := by
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h28 : (1 : ℝ) ≤ Real.sqrt 28 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h228 : (0 : ℝ) ≤ Real.sqrt 2 * Real.sqrt 28 :=
    mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 28)
  have hsqrt : Real.sqrt (((Finset.univ : Finset (Fin 7)).card : ℝ) *
      ((Finset.univ : Finset (Fin 4)).card : ℝ)) = Real.sqrt 28 := by
    norm_num
  rw [hsqrt]
  simp only [Finset.card_univ, Fintype.card_fin]
  norm_num
  nlinarith [hlog, h28, h228]

/-! ### 见证上的逐边支持性 -/

/-- 森林内的边自动支持。 -/
theorem supported_of_F_memGG {e : Fin 7} (he : e ∈ ({0, 1, 3} : Finset (Fin 7))) :
    supported DriverGeneral.GG DriverGeneral.callGG.roundData.F e := by
  rw [F_callGG]
  exact Conn.step (G := DriverGeneral.GG) e (Finset.mem_filter.mpr ⟨he, le_refl _⟩)

theorem supported_zero : supported DriverGeneral.GG DriverGeneral.callGG.roundData.F (0 : Fin 7) :=
  supported_of_F_memGG (by simp)

theorem supported_one : supported DriverGeneral.GG DriverGeneral.callGG.roundData.F (1 : Fin 7) := by
  rw [F_callGG]
  exact Conn.step (G := DriverGeneral.GG) 1 (Finset.mem_filter.mpr ⟨by simp, le_refl _⟩)

theorem supported_three : supported DriverGeneral.GG DriverGeneral.callGG.roundData.F (3 : Fin 7) :=
  supported_of_F_memGG (by simp)

/-- 边 4 = (2,3)、权 10，被边 0（权 1）支持。 -/
theorem supported_four : supported DriverGeneral.GG DriverGeneral.callGG.roundData.F (4 : Fin 7) := by
  rw [F_callGG]
  have hmem : (0 : Fin 7) ∈ ({0, 1, 3} : Finset (Fin 7)).filter
      (fun g => DriverGeneral.GG.weight g ≤ DriverGeneral.GG.weight 4) :=
    Finset.mem_filter.mpr ⟨by simp, by rw [DriverGeneral.w_zero, DriverGeneral.w_four]; norm_num⟩
  have h := Conn.step (G := DriverGeneral.GG) (0 : Fin 7) hmem
  rwa [DriverGeneral.src_zero, DriverGeneral.dst_zero] at h

/-- 边 5 = (0,2)、权 200，被边 3（权 100）支持。 -/
theorem supported_five : supported DriverGeneral.GG DriverGeneral.callGG.roundData.F (5 : Fin 7) := by
  rw [F_callGG]
  have hmem : (3 : Fin 7) ∈ ({0, 1, 3} : Finset (Fin 7)).filter
      (fun g => DriverGeneral.GG.weight g ≤ DriverGeneral.GG.weight 5) :=
    Finset.mem_filter.mpr ⟨by simp, by rw [DriverGeneral.w_three, DriverGeneral.w_five]; norm_num⟩
  have h := Conn.step (G := DriverGeneral.GG) (3 : Fin 7) hmem
  rwa [DriverGeneral.src_three, DriverGeneral.dst_three] at h

/-- 边 6 = (1,3)、权 200，被边 1（2–1）与边 0（2–3）支持。 -/
theorem supported_six : supported DriverGeneral.GG DriverGeneral.callGG.roundData.F (6 : Fin 7) := by
  rw [F_callGG]
  have h1mem : (1 : Fin 7) ∈ ({0, 1, 3} : Finset (Fin 7)).filter
      (fun g => DriverGeneral.GG.weight g ≤ DriverGeneral.GG.weight 6) :=
    Finset.mem_filter.mpr ⟨by simp, by rw [DriverGeneral.w_one, DriverGeneral.w_six]; norm_num⟩
  have h0mem : (0 : Fin 7) ∈ ({0, 1, 3} : Finset (Fin 7)).filter
      (fun g => DriverGeneral.GG.weight g ≤ DriverGeneral.GG.weight 6) :=
    Finset.mem_filter.mpr ⟨by simp, by rw [DriverGeneral.w_zero, DriverGeneral.w_six]; norm_num⟩
  have h1 : Conn DriverGeneral.GG
      (({0, 1, 3} : Finset (Fin 7)).filter
        (fun g => DriverGeneral.GG.weight g ≤ DriverGeneral.GG.weight 6))
      (2 : Fin 4) (1 : Fin 4) := by
    have h := Conn.step (G := DriverGeneral.GG) (1 : Fin 7) h1mem
    rwa [DriverGeneral.src_one, DriverGeneral.dst_one] at h
  have h0 : Conn DriverGeneral.GG
      (({0, 1, 3} : Finset (Fin 7)).filter
        (fun g => DriverGeneral.GG.weight g ≤ DriverGeneral.GG.weight 6))
      (2 : Fin 4) (3 : Fin 4) := by
    have h := Conn.step (G := DriverGeneral.GG) (0 : Fin 7) h0mem
    rwa [DriverGeneral.src_zero, DriverGeneral.dst_zero] at h
  exact h1.symm.trans h0

/-- 唯一的不支持边是边 2（第 134 批机检）。 -/
theorem not_supported_two :
    ¬ supported DriverGeneral.GG DriverGeneral.callGG.roundData.F (2 : Fin 7) :=
  DriverGeneral.callGG_not_supported

/-- **`edge_ok` 在见证上无需前提**：不支持边只能是边 2，而它在自带轮次上坏（`callGG_badFor`）。 -/
theorem hedgeGG :
    ∀ e ∈ (Finset.univ : Finset (Fin 7)),
      ¬ supported DriverGeneral.GG DriverGeneral.callGG.roundData.F e →
      DriverGeneral.callGG.history.errOf
        (estOfOn (Finset.univ : Finset (Fin 7)) DriverGeneral.callGG.sched
          (DriverCall.truthCand DriverGeneral.callGG)) e (DriverGeneral.callGG.sched e) := by
  intro e _ hnot
  have he2 : e = 2 := by
    revert hnot
    fin_cases e
    · exact fun h => absurd supported_zero h
    · exact fun h => absurd supported_one h
    · intro _; rfl
    · exact fun h => absurd supported_three h
    · exact fun h => absurd supported_four h
    · exact fun h => absurd supported_five h
    · exact fun h => absurd supported_six h
  subst he2
  exact (DriverCall.errOf_truth_iff DriverGeneral.callGG (Finset.mem_univ _)).mpr
    DriverGeneral.callGG_badFor

/-- **见证调用的证据，无前提。** `hgood` 换成了 `hnum_G`，`edge_ok` 由 `hedgeGG` 免费给出。 -/
noncomputable def evidenceGG : DriverCall.EvidenceOn DriverGeneral.callGG :=
  DriverCall.evidenceOn_of_supply DriverGeneral.callGG (0 : Fin 7)
    (fun _ _ => Finset.subset_univ _) (by simp) hnum_G hedgeGG

/-- **§3.5 的每调用计数在见证上完整成立**（§3.5 全部前提均已消除）。 -/
theorem card_U_G :
    ((DriverGeneral.callGG.roundData.toCall.U).card : ℝ) ≤
      10 * (4 : ℝ) ^ 2 *
        Real.sqrt (((Finset.univ : Finset (Fin 7)).card : ℝ) *
          ((Finset.univ : Finset (Fin 4)).card : ℝ)) +
        4 * ((Finset.univ : Finset (Fin 7)).card : ℝ) / (4 : ℝ) :=
  DriverCall.card_U_le_number_bound_of_supply DriverGeneral.callGG (0 : Fin 7)
    (fun _ _ => Finset.subset_univ _) (by simp) (by norm_num) hnum_G hedgeGG

/-- 同一结论的数値化形式：`|U| ≤ 160·√28 + 7`。 -/
theorem card_U_G' :
    ((DriverGeneral.callGG.roundData.toCall.U).card : ℝ) ≤ 160 * Real.sqrt 28 + 7 := by
  have h := card_U_G
  have hsqrt : Real.sqrt (((Finset.univ : Finset (Fin 7)).card : ℝ) *
      ((Finset.univ : Finset (Fin 4)).card : ℝ)) = Real.sqrt 28 := by
    norm_num
  rw [hsqrt] at h
  norm_num at h
  linarith

end JointChoiceDemo

end DLMST