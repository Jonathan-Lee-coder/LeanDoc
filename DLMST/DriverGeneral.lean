import DLMST.GeneralBranch
import DLMST.NoReturn
import DLMST.DriverCall

/-!
# 第 134 批：`StepData` 的见证提升到 `DriverCall` 层

第 133 批的见证把子实例取成子森林本身（`S = F₁`），并明确记为退化形态。本批消掉这个记账项：
构造一个**真正的 `DriverCall`**——调用森林、历史、辐条全部由扫描集与选择集导出——并在其中给出
一个 `StepData`，其子实例 `S ⊋ F₁` 且 `S` 恰是**本轮的批次可实现的**集合：
`S = F ∪ B(0,2)`（调用森林 ∪ 该轮批次）。

## 见证

顶点 `{0,1,2,3}`，边 `0…6`：

| 边 | 端点 | 权 | 槽位 |
|---|---|---|---|
| 1 | `2–3` | 1 | 1 |
| 1 | `2–1` | 100 | 2 |
| 2 | `0–1` | 50 | 2 |
| 3 | `0–2` | 100 | 0 |
| 4 | `2–3` | 10 | 3 |
| 5 | `0–2` | 200 | 4 |
| 6 | `1–3` | 200 | 5 |

`t = 4`（`16` 个轮次），批次恒为 `B = {4,5,6}`，配额 `2`。Kruskal 前缀森林：`preF 1 = {3}`、
`preF 2 = {0,3}`、`preF 3 = {0,1,3}`，之后恒为 `{0,1,3}`（`4,5,6` 都被已有连接拒绝）：

* 第 2 轮的扫描是 `[1, 2]`（同槽）：先收 `1`（`2–1`），再拒 `2`（`0–1`）——所以 `2` 是**轮内即可实现
  的拒绝**，它的轮次森林（轮开始）是 `{0,3}`，之后（子调用返回）才是 `{0,1,3}`；
* 选择集在同一批次上给出辐条 `σ = (5, 6, 4, 4)`：`repsAt 0 = {5}`、`repsAt 1 = {6}`、
  `repsAt 2 = {4,5}`、`repsAt 3 = {4,6}`，配额 `2` 使 `repsAt ⊆ selAt`，故 `selAt = repsAt`，
  `spokeOf` 取最小表示元；
* 端口 `π = (2, 3, 3, 2)`，`pE = max{w(σ0), w(σ1)} = 200 > 50 = w(2)`——一般分支；
* 在 `(0,2)` 轮：森林 `{0,3}`，阈值 `200` 下 `0,1` 不连通 ⇒ **project**；
  在 `(0,3)` 轮：森林已长到 `{0,1,3}`，`0,1` 连通 ⇒ **find**——`badProject` 成立；
* `2` 在阈值 `w(2) = 50` 上不被支持（`belowLe {0,1,3} 50 = {0}`，`{0}` 不连 `0,1`）；
* 子实例 `S = F ∪ B = {0,1,3,4,5,6}`，`F₁ = {0,1,3}` 是 `G[S]` 的 MSF（权 `201`；任何生成森林
  必须含 `0` 的入射边（权 ≥ 100）、`1` 的入射边（权 ≥ 100）以及第三条边（权 ≥ 1）），
  提升路径 `es = [4]` 在阈值 `50` 上连起端口 `2,3`。

**结论**（全部机检）：`callGG_badFor : callGG.history.badFor 2 (callGG.sched 2)`、`S = F ∪ B`
（`S_eq_F_union_B`）、`F₁ ⊊ S`（`F1_ssubset_S`）。

**边界（记账）**：`hret` 的「返回」仍取模型自己的后续轮次森林（`forest_ge`），不是递归调用的
输出——B1／B7 的过程侧仍未形式化；本批只把 133 批的退化形态（`S = F₁`、自由历史）升级为
「`DriverCall` 导出 + `S = F ∪ B`」，不声称覆盖一般实例的返回存在性。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

set_option maxRecDepth 8000

namespace DriverGeneral

/-! ## 见证图 -/

/-- 见证图：`0 = (2,3)` 权 1，`1 = (2,1)` 权 100，`2 = (0,1)` 权 50，`3 = (0,2)` 权 100，
`4 = (2,3)` 权 10，`5 = (0,2)` 权 200，`6 = (1,3)` 权 200。 -/
def GG : WGraph (Fin 4) (Fin 7) where
  endpoints e :=
    if e = 0 then (2, 3) else if e = 1 then (2, 1) else if e = 2 then (0, 1)
    else if e = 3 then (0, 2) else if e = 4 then (2, 3) else if e = 5 then (0, 2) else (1, 3)
  weight e :=
    if e = 0 then 1 else if e = 1 then 100 else if e = 2 then 50
    else if e = 3 then 100 else if e = 4 then 10 else 200

theorem src_zero : GG.src (0 : Fin 7) = 2 := by decide
theorem dst_zero : GG.dst (0 : Fin 7) = 3 := by decide
theorem src_one : GG.src (1 : Fin 7) = 2 := by decide
theorem dst_one : GG.dst (1 : Fin 7) = 1 := by decide
theorem src_two : GG.src (2 : Fin 7) = 0 := by decide
theorem dst_two : GG.dst (2 : Fin 7) = 1 := by decide
theorem src_three : GG.src (3 : Fin 7) = 0 := by decide
theorem dst_three : GG.dst (3 : Fin 7) = 2 := by decide
theorem src_four : GG.src (4 : Fin 7) = 2 := by decide
theorem dst_four : GG.dst (4 : Fin 7) = 3 := by decide
theorem src_five : GG.src (5 : Fin 7) = 0 := by decide
theorem dst_five : GG.dst (5 : Fin 7) = 2 := by decide
theorem src_six : GG.src (6 : Fin 7) = 1 := by decide
theorem dst_six : GG.dst (6 : Fin 7) = 3 := by decide

theorem w_zero : GG.weight (0 : Fin 7) = 1 := rfl
theorem w_one : GG.weight (1 : Fin 7) = 100 := rfl
theorem w_two : GG.weight (2 : Fin 7) = 50 := rfl
theorem w_three : GG.weight (3 : Fin 7) = 100 := rfl
theorem w_four : GG.weight (4 : Fin 7) = 10 := rfl
theorem w_five : GG.weight (5 : Fin 7) = 200 := rfl
theorem w_six : GG.weight (6 : Fin 7) = 200 := rfl

/-! ## 槽位与扫描 -/

/-- 槽位：`0 ↦ 1`，`1 ↦ 2`，`2 ↦ 2`，`3 ↦ 0`，`4 ↦ 3`，`5 ↦ 4`，`6 ↦ 5`。 -/
def slotGG : Fin 7 → Fin (4 ^ 2) :=
  fun e => if e = 0 then 1 else if e = 1 then 2 else if e = 2 then 2 else if e = 3 then 0
    else if e = 4 then 3 else if e = 5 then 4 else 5

theorem slotGG_zero : slotGG (0 : Fin 7) = 1 := by simp [slotGG]
theorem slotGG_one : slotGG (1 : Fin 7) = 2 := by simp [slotGG]
theorem slotGG_two : slotGG (2 : Fin 7) = 2 := by simp [slotGG]
theorem slotGG_three : slotGG (3 : Fin 7) = 0 := by simp [slotGG]
theorem slotGG_four : slotGG (4 : Fin 7) = 3 := by simp [slotGG]
theorem slotGG_five : slotGG (5 : Fin 7) = 4 := by simp [slotGG]
theorem slotGG_six : slotGG (6 : Fin 7) = 5 := by simp [slotGG]

/-- 扫描表：`[3]`、`[0]`、`[1,2]`、`[4]`、`[5]`、`[6]`、之后为空。 -/
noncomputable def scanGG : ℕ → List (Fin 7) :=
  scanOfSlot (t := 4) slotGG (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 7))

theorem scanGG_nodup (k : ℕ) : (scanGG k).Nodup := by
  unfold scanGG scanOfSlot
  split
  · exact Finset.sort_nodup _ _
  · exact List.nodup_nil

theorem sort_pair : ({1, 2} : Finset (Fin 7)).sort (· ≤ ·) = [1, 2] := by
  have h12 : ({1, 2} : Finset (Fin 7)) = insert (1 : Fin 7) ({2} : Finset (Fin 7)) := rfl
  rw [h12, Finset.sort_insert (· ≤ ·) (fun b hb => by
    rw [Finset.mem_singleton] at hb
    subst hb
    decide) (by decide)]
  simp [Finset.sort_singleton]

theorem scanGG_zero : scanGG 0 = [3] := by
  have hd : (0 : ℕ) < 4 ^ 2 := by norm_num
  unfold scanGG scanOfSlot
  rw [dite_eq_left hd]
  have hf : (Finset.univ.filter (fun e : Fin 7 => slotGG e = (⟨0, hd⟩ : Fin (4 ^ 2))))
      = ({3} : Finset (Fin 7)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases e <;> simp [slotGG]
  rw [hf, Finset.sort_singleton]

theorem scanGG_one : scanGG 1 = [0] := by
  have hd : (1 : ℕ) < 4 ^ 2 := by norm_num
  unfold scanGG scanOfSlot
  rw [dite_eq_left hd]
  have hf : (Finset.univ.filter (fun e : Fin 7 => slotGG e = (⟨1, hd⟩ : Fin (4 ^ 2))))
      = ({0} : Finset (Fin 7)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases e <;> simp [slotGG]
  rw [hf, Finset.sort_singleton]

theorem scanGG_two : scanGG 2 = [1, 2] := by
  have hd : (2 : ℕ) < 4 ^ 2 := by norm_num
  unfold scanGG scanOfSlot
  rw [dite_eq_left hd]
  have hf : (Finset.univ.filter (fun e : Fin 7 => slotGG e = (⟨2, hd⟩ : Fin (4 ^ 2))))
      = ({1, 2} : Finset (Fin 7)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    fin_cases e <;> simp [slotGG]
  rw [hf, sort_pair]

theorem scanGG_three : scanGG 3 = [4] := by
  have hd : (3 : ℕ) < 4 ^ 2 := by norm_num
  unfold scanGG scanOfSlot
  rw [dite_eq_left hd]
  have hf : (Finset.univ.filter (fun e : Fin 7 => slotGG e = (⟨3, hd⟩ : Fin (4 ^ 2))))
      = ({4} : Finset (Fin 7)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases e <;> simp [slotGG]
  rw [hf, Finset.sort_singleton]

theorem scanGG_four : scanGG 4 = [5] := by
  have hd : (4 : ℕ) < 4 ^ 2 := by norm_num
  unfold scanGG scanOfSlot
  rw [dite_eq_left hd]
  have hf : (Finset.univ.filter (fun e : Fin 7 => slotGG e = (⟨4, hd⟩ : Fin (4 ^ 2))))
      = ({5} : Finset (Fin 7)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases e <;> simp [slotGG]
  rw [hf, Finset.sort_singleton]

theorem scanGG_five : scanGG 5 = [6] := by
  have hd : (5 : ℕ) < 4 ^ 2 := by norm_num
  unfold scanGG scanOfSlot
  rw [dite_eq_left hd]
  have hf : (Finset.univ.filter (fun e : Fin 7 => slotGG e = (⟨5, hd⟩ : Fin (4 ^ 2))))
      = ({6} : Finset (Fin 7)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases e <;> simp [slotGG]
  rw [hf, Finset.sort_singleton]

theorem scanGG_nil {k : ℕ} (hk : 6 ≤ k) : scanGG k = [] := by
  by_cases h16 : k < 4 ^ 2
  · unfold scanGG scanOfSlot
    rw [dite_eq_left h16]
    have hne : ∀ e : Fin 7, slotGG e ≠ (⟨k, h16⟩ : Fin (4 ^ 2)) := by
      intro e h
      have hv : ((slotGG e : Fin (4 ^ 2)) : ℕ) = k := by rw [h]
      fin_cases e <;> simp [slotGG] at hv <;> omega
    have hempty : (Finset.univ.filter (fun e : Fin 7 => slotGG e = (⟨k, h16⟩ : Fin (4 ^ 2))))
        = (∅ : Finset (Fin 7)) := by
      rw [Finset.filter_eq_empty_iff]
      intro e _ heq
      exact hne e heq
    rw [hempty, Finset.sort_empty]
  · unfold scanGG scanOfSlot
    rw [dite_eq_right h16]

/-! ## Kruskal 前缀森林 -/

/-- `∅` 上 `0,2` 不连通。 -/
theorem not_conn_empty_zero_two : ¬ Conn GG (∅ : Finset (Fin 7)) (0 : Fin 4) (2 : Fin 4) := by
  intro h
  have h' := conn_empty_eq h
  exact absurd h' (by decide)

/-- `{3} = {(0,2)}` 上 `2,3` 不连通。 -/
theorem not_conn_three : ¬ Conn GG ({3} : Finset (Fin 7)) (2 : Fin 4) (3 : Fin 4) := by
  intro h
  have hP : ∀ e ∈ ({3} : Finset (Fin 7)),
      (GG.src e ∈ Finset.univ.erase (3 : Fin 4) ↔
        GG.dst e ∈ Finset.univ.erase (3 : Fin 4)) := by
    intro e he
    have he3 : e = 3 := Finset.mem_singleton.mp he
    subst he3
    simp [Finset.mem_erase, src_three, dst_three]
  have hmem : (2 : Fin 4) ∈ Finset.univ.erase (3 : Fin 4) := by simp
  exact absurd ((conn_iff_mem hP h).mp hmem) (by simp)

/-- `{0,3} = {(2,3), (0,2)}` 上 `2,1` 不连通。 -/
theorem not_conn_two_one : ¬ Conn GG ({0, 3} : Finset (Fin 7)) (2 : Fin 4) (1 : Fin 4) := by
  intro h
  have hP : ∀ e ∈ ({0, 3} : Finset (Fin 7)),
      (GG.src e ∈ Finset.univ.erase (1 : Fin 4) ↔
        GG.dst e ∈ Finset.univ.erase (1 : Fin 4)) := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · simp [Finset.mem_erase, src_zero, dst_zero]
    · have he3 : e = 3 := Finset.mem_singleton.mp he
      subst he3
      simp [Finset.mem_erase, src_three, dst_three]
  have hmem : (2 : Fin 4) ∈ Finset.univ.erase (1 : Fin 4) := by simp
  exact absurd ((conn_iff_mem hP h).mp hmem) (by simp)

/-- `insert 1 {0,3}` 上 `0,1` 连通（`0 –3– 2 –1– 1`）。 -/
theorem conn_ins : Conn GG (insert (1 : Fin 7) ({0, 3} : Finset (Fin 7))) (0 : Fin 4) (1 : Fin 4) := by
  have h3 : (3 : Fin 7) ∈ insert (1 : Fin 7) ({0, 3} : Finset (Fin 7)) := by simp
  have h1 : (1 : Fin 7) ∈ insert (1 : Fin 7) ({0, 3} : Finset (Fin 7)) := by simp
  have c02 : Conn GG (insert (1 : Fin 7) ({0, 3} : Finset (Fin 7))) (0 : Fin 4) (2 : Fin 4) := by
    have h := Conn.step (G := GG) (3 : Fin 7) h3
    rwa [src_three, dst_three] at h
  have c21 : Conn GG (insert (1 : Fin 7) ({0, 3} : Finset (Fin 7))) (2 : Fin 4) (1 : Fin 4) := by
    have h := Conn.step (G := GG) (1 : Fin 7) h1
    rwa [src_one, dst_one] at h
  exact c02.trans c21

theorem preF_one : preF (G := GG) scanGG 1 = ({3} : Finset (Fin 7)) := by
  rw [preF_succ, preF_zero, scanGG_zero, K_cons]
  rw [step_accept (G := GG) (∅ : Finset (Fin 7)) (3 : Fin 7) (by
    intro h
    have h' : (0 : Fin 4) = (2 : Fin 4) := by
      have h2 : Conn GG (∅ : Finset (Fin 7)) (0 : Fin 4) (2 : Fin 4) := by
        rwa [src_three, dst_three] at h
      exact conn_empty_eq h2
    exact absurd h' (by decide))]
  rw [K_nil]
  ext x
  simp

theorem preF_two : preF (G := GG) scanGG 2 = ({0, 3} : Finset (Fin 7)) := by
  rw [preF_succ, preF_one, scanGG_one, K_cons]
  rw [step_accept (G := GG) ({3} : Finset (Fin 7)) (0 : Fin 7) (by
    intro h
    have h2 : Conn GG ({3} : Finset (Fin 7)) (2 : Fin 4) (3 : Fin 4) := by
      rwa [src_zero, dst_zero] at h
    exact not_conn_three h2)]
  rw [K_nil]

theorem preF_three : preF (G := GG) scanGG 3 = ({0, 1, 3} : Finset (Fin 7)) := by
  rw [preF_succ, preF_two, scanGG_two, K_cons, K_cons]
  rw [step_accept (G := GG) ({0, 3} : Finset (Fin 7)) (1 : Fin 7) (by
    intro h
    have h2 : Conn GG ({0, 3} : Finset (Fin 7)) (2 : Fin 4) (1 : Fin 4) := by
      rwa [src_one, dst_one] at h
    exact not_conn_two_one h2)]
  rw [step_reject (G := GG) (insert (1 : Fin 7) ({0, 3} : Finset (Fin 7))) (2 : Fin 7) (by
    show Conn GG (insert (1 : Fin 7) ({0, 3} : Finset (Fin 7))) (GG.src (2 : Fin 7)) (GG.dst (2 : Fin 7))
    rw [src_two, dst_two]
    exact conn_ins)]
  rw [K_nil]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- `preF 3` 之后每个前缀都是 `{0,1,3}`：扫描到的 `4,5,6` 两端都已被连接。 -/
theorem conn_base {k : ℕ} (hk : 3 ≤ k) :
    ∀ e ∈ ({4, 5, 6} : Finset (Fin 7)),
      Conn GG (preF (G := GG) scanGG k) (GG.src e) (GG.dst e) := by
  have hsub : preF (G := GG) scanGG 3 ⊆ preF (G := GG) scanGG k := preF_mono scanGG hk
  have h0 : (0 : Fin 7) ∈ preF (G := GG) scanGG k := hsub (by rw [preF_three]; decide)
  have h1 : (1 : Fin 7) ∈ preF (G := GG) scanGG k := hsub (by rw [preF_three]; decide)
  have h3 : (3 : Fin 7) ∈ preF (G := GG) scanGG k := hsub (by rw [preF_three]; decide)
  intro e he
  rcases Finset.mem_insert.mp he with rfl | he
  · rw [src_four, dst_four]
    exact Conn.step 0 h0
  rcases Finset.mem_insert.mp he with rfl | he
  · rw [src_five, dst_five]
    exact Conn.step 3 h3
  · have he6 : e = 6 := Finset.mem_singleton.mp he
    subst he6
    rw [src_six, dst_six]
    exact (Conn.step 1 h1).symm.trans (Conn.step 0 h0)

theorem scan_ge_three_mem {k : ℕ} (hk : 3 ≤ k) {e : Fin 7} (he : e ∈ scanGG k) :
    e ∈ ({4, 5, 6} : Finset (Fin 7)) := by
  rcases Nat.lt_or_ge k 6 with h6 | h6
  · interval_cases k
    · rw [scanGG_three] at he
      simp only [List.mem_singleton] at he
      subst he
      decide
    · rw [scanGG_four] at he
      simp only [List.mem_singleton] at he
      subst he
      decide
    · rw [scanGG_five] at he
      simp only [List.mem_singleton] at he
      subst he
      decide
  · rw [scanGG_nil h6] at he
    exact absurd he (List.not_mem_nil)

theorem preF_sub3 : ∀ k : ℕ, preF (G := GG) scanGG k ⊆ ({0, 1, 3} : Finset (Fin 7))
  | 0 => by rw [preF_zero]; exact Finset.empty_subset _
  | 1 => by
      rw [preF_one]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
  | 2 => by
      rw [preF_two]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
  | 3 => by rw [preF_three]
  | k + 4 => by
      intro e he
      have he' : e ∈ K (G := GG) (scanGG (k + 3)) (preF (G := GG) scanGG (k + 3)) :=
        (preF_succ (G := GG) scanGG (k + 3)) ▸ he
      rcases mem_K_or (G := GG) (scanGG (k + 3)) (preF (G := GG) scanGG (k + 3)) he' with hin | hin
      · exact preF_sub3 (k + 3) hin
      · exfalso
        have hmem : e ∈ ({4, 5, 6} : Finset (Fin 7)) := scan_ge_three_mem (by omega) hin
        have hnotmem : e ∉ preF (G := GG) scanGG (k + 3) := by
          intro h
          have h' := preF_sub3 (k + 3) h
          revert hmem h'
          fin_cases e <;> decide
        exact NoReturn.not_mem_K_of_conn (G := GG) (scanGG_nodup (k + 3))
          (conn_base (k := k + 3) (by omega) e hmem) hin (Or.inl ⟨rfl, rfl⟩) hnotmem he

theorem preF_ge_three {k : ℕ} (hk : 3 ≤ k) :
    preF (G := GG) scanGG k = ({0, 1, 3} : Finset (Fin 7)) :=
  Finset.Subset.antisymm (preF_sub3 k) (by
    rw [← preF_three]
    exact preF_mono scanGG hk)

theorem preF_sixteen : preF (G := GG) scanGG 16 = ({0, 1, 3} : Finset (Fin 7)) :=
  preF_ge_three (by norm_num)

theorem not_mem_preF_four : (4 : Fin 7) ∉ preF (G := GG) scanGG 16 := by
  rw [preF_sixteen]; decide

theorem not_mem_preF_five : (5 : Fin 7) ∉ preF (G := GG) scanGG 16 := by
  rw [preF_sixteen]; decide

theorem not_mem_preF_six : (6 : Fin 7) ∉ preF (G := GG) scanGG 16 := by
  rw [preF_sixteen]; decide

/-! ## 调用 -/

/-- 见证调用：实例 `(univ, univ)`，`t = 4`，批次恒为 `{4,5,6}`，配额 `2`。 -/
noncomputable def callGG :
    DriverCall GG (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 7)) 4 where
  slot := slotGG
  Pp := ∅
  hP' := Finset.empty_subset _
  hbudget := by simp
  hends := by intro e _; exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  B := fun _ _ => {4, 5, 6}
  quota := 2
  hquota := by norm_num
  hsupply := by
    intro _ _ v
    fin_cases v
    · exact ⟨5, mem_Bv.mpr ⟨by decide, by simp [incident, src_five, dst_five]⟩,
        by rw [show (4 : ℕ) ^ 2 = 16 from by norm_num]; exact not_mem_preF_five⟩
    · exact ⟨6, mem_Bv.mpr ⟨by decide, by simp [incident, src_six, dst_six]⟩,
        by rw [show (4 : ℕ) ^ 2 = 16 from by norm_num]; exact not_mem_preF_six⟩
    · exact ⟨4, mem_Bv.mpr ⟨by decide, by simp [incident, src_four, dst_four]⟩,
        by rw [show (4 : ℕ) ^ 2 = 16 from by norm_num]; exact not_mem_preF_four⟩
    · exact ⟨4, mem_Bv.mpr ⟨by decide, by simp [incident, src_four, dst_four]⟩,
        by rw [show (4 : ℕ) ^ 2 = 16 from by norm_num]; exact not_mem_preF_four⟩

theorem callGG_B (b i : Fin 4) : callGG.B b i = ({4, 5, 6} : Finset (Fin 7)) := rfl

theorem not_mem_F_four : (4 : Fin 7) ∉ callGG.roundData.F := by
  rw [DriverCall.roundData_F]
  exact not_mem_preF_four

theorem not_mem_F_five : (5 : Fin 7) ∉ callGG.roundData.F := by
  rw [DriverCall.roundData_F]
  exact not_mem_preF_five

theorem not_mem_F_six : (6 : Fin 7) ∉ callGG.roundData.F := by
  rw [DriverCall.roundData_F]
  exact not_mem_preF_six

/-! ## 批次上的选择：`repsAt` 与辐条 -/

/-- 可采纳性：不在调用森林里。 -/
def admGG : Fin 7 → Prop := fun e => e ∉ callGG.roundData.F

theorem adm_four : admGG (4 : Fin 7) := not_mem_F_four
theorem adm_five : admGG (5 : Fin 7) := not_mem_F_five
theorem adm_six : admGG (6 : Fin 7) := not_mem_F_six

theorem bv_zero : Bv GG (0 : Fin 4) ({4, 5, 6} : Finset (Fin 7)) = ({5} : Finset (Fin 7)) := by
  unfold Bv
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  fin_cases e <;>
    simp [incident, src_four, dst_four, src_five, dst_five, src_six, dst_six]

theorem bv_one : Bv GG (1 : Fin 4) ({4, 5, 6} : Finset (Fin 7)) = ({6} : Finset (Fin 7)) := by
  unfold Bv
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  fin_cases e <;>
    simp [incident, src_four, dst_four, src_five, dst_five, src_six, dst_six]

theorem bv_two : Bv GG (2 : Fin 4) ({4, 5, 6} : Finset (Fin 7)) = ({4, 5} : Finset (Fin 7)) := by
  unfold Bv
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  fin_cases e <;>
    simp [incident, src_four, dst_four, src_five, dst_five, src_six, dst_six]

theorem bv_three : Bv GG (3 : Fin 4) ({4, 5, 6} : Finset (Fin 7)) = ({4, 6} : Finset (Fin 7)) := by
  unfold Bv
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  fin_cases e <;>
    simp [incident, src_four, dst_four, src_five, dst_five, src_six, dst_six]

theorem other_two_four : other GG (2 : Fin 4) (4 : Fin 7) = 3 := by decide
theorem other_two_five : other GG (2 : Fin 4) (5 : Fin 7) = 0 := by decide
theorem other_three_four : other GG (3 : Fin 4) (4 : Fin 7) = 2 := by decide
theorem other_three_six : other GG (3 : Fin 4) (6 : Fin 7) = 1 := by decide

theorem repsAt_zero : repsAt GG ({4, 5, 6} : Finset (Fin 7)) admGG (0 : Fin 4)
    = ({5} : Finset (Fin 7)) := by
  simp [repsAt, bv_zero, IsRep, admGG, not_mem_F_five]

theorem repsAt_one : repsAt GG ({4, 5, 6} : Finset (Fin 7)) admGG (1 : Fin 4)
    = ({6} : Finset (Fin 7)) := by
  simp [repsAt, bv_one, IsRep, admGG, not_mem_F_six]

theorem repsAt_two : repsAt GG ({4, 5, 6} : Finset (Fin 7)) admGG (2 : Fin 4)
    = ({4, 5} : Finset (Fin 7)) := by
  simp [repsAt, bv_two, IsRep, admGG, not_mem_F_four, not_mem_F_five,
    other_two_four, other_two_five]

theorem repsAt_three : repsAt GG ({4, 5, 6} : Finset (Fin 7)) admGG (3 : Fin 4)
    = ({4, 6} : Finset (Fin 7)) := by
  simp [repsAt, bv_three, IsRep, admGG, not_mem_F_four, not_mem_F_six,
    other_three_four, other_three_six]

/-! ## 选择集的通用引理 -/

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

theorem selAt_subset_repsAt {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V} :
    selAt G B adm k v ⊆ repsAt G B adm v := by
  intro e he
  exact mem_sortReps.mp (List.mem_of_mem_take (mem_selAt.mp he))

theorem repsAt_subset_selAt {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V}
    (h : (repsAt G B adm v).card ≤ k) : repsAt G B adm v ⊆ selAt G B adm k v := by
  intro e he
  rw [mem_selAt]
  have hlen : (sortReps G B adm v).length ≤ k := by
    unfold sortReps
    rw [Finset.length_sort]
    exact h
  rw [List.take_of_length_le hlen]
  exact mem_sortReps.mpr he

theorem spokeOf_eq_of_selAt {B : Finset E} {adm : E → Prop} {k : ℕ} {v : V} [Nonempty E]
    {a : E} (hne : (selAt G B adm k v).Nonempty) (h : selAt G B adm k v = {a}) :
    spokeOf (G := G) B adm k v = a := by
  have hm := spokeOf_mem (G := G) (B := B) (adm := adm) (k := k) (v := v) hne
  rw [h] at hm
  exact Finset.mem_singleton.mp hm

theorem card_repsAt_le (v : Fin 4) :
    (repsAt GG ({4, 5, 6} : Finset (Fin 7)) admGG v).card ≤ 2 := by
  fin_cases v
  · show (repsAt GG ({4, 5, 6} : Finset (Fin 7)) admGG (0 : Fin 4)).card ≤ 2
    rw [repsAt_zero]; decide
  · show (repsAt GG ({4, 5, 6} : Finset (Fin 7)) admGG (1 : Fin 4)).card ≤ 2
    rw [repsAt_one]; decide
  · show (repsAt GG ({4, 5, 6} : Finset (Fin 7)) admGG (2 : Fin 4)).card ≤ 2
    rw [repsAt_two]; decide
  · show (repsAt GG ({4, 5, 6} : Finset (Fin 7)) admGG (3 : Fin 4)).card ≤ 2
    rw [repsAt_three]; decide

theorem selAt_eq (v : Fin 4) :
    selAt GG ({4, 5, 6} : Finset (Fin 7)) admGG 2 v
      = repsAt GG ({4, 5, 6} : Finset (Fin 7)) admGG v :=
  Finset.Subset.antisymm selAt_subset_repsAt (repsAt_subset_selAt (card_repsAt_le v))

/-! ## 辐条：`σ = (5, 6, 4, 4)` -/

/-- 辐条表：`σ(0) = 5`，`σ(1) = 6`，`σ(2) = σ(3) = 4`。 -/
def σGG : Fin 4 → Fin 7 := fun v => if v = 0 then 5 else if v = 1 then 6 else 4

theorem σGG_0 : σGG (0 : Fin 4) = 5 := by simp [σGG]
theorem σGG_1 : σGG (1 : Fin 4) = 6 := by simp [σGG]
theorem σGG_2 : σGG (2 : Fin 4) = 4 := by simp [σGG]
theorem σGG_3 : σGG (3 : Fin 4) = 4 := by simp [σGG]

theorem callGG_spoke_eq (b i : Fin 4) : callGG.history.spoke b i = σGG := by
  funext v
  show spokeOf (G := GG) (callGG.B b i) (fun e => e ∉ callGG.roundData.F) 2 v = σGG v
  rw [callGG_B]
  fin_cases v
  · show spokeOf (G := GG) ({4, 5, 6} : Finset (Fin 7)) admGG 2 (0 : Fin 4) = (5 : Fin 7)
    exact spokeOf_eq_of_selAt ⟨5, by rw [selAt_eq, repsAt_zero]; exact Finset.mem_singleton_self 5⟩
      (by rw [selAt_eq, repsAt_zero])
  · show spokeOf (G := GG) ({4, 5, 6} : Finset (Fin 7)) admGG 2 (1 : Fin 4) = (6 : Fin 7)
    exact spokeOf_eq_of_selAt ⟨6, by rw [selAt_eq, repsAt_one]; exact Finset.mem_singleton_self 6⟩
      (by rw [selAt_eq, repsAt_one])
  · show spokeOf (G := GG) ({4, 5, 6} : Finset (Fin 7)) admGG 2 (2 : Fin 4) = (4 : Fin 7)
    have hsub : selAt GG ({4, 5, 6} : Finset (Fin 7)) admGG 2 (2 : Fin 4)
        ⊆ ({4, 5} : Finset (Fin 7)) := by
      rw [selAt_eq, repsAt_two]
    have hne : (selAt GG ({4, 5, 6} : Finset (Fin 7)) admGG 2 (2 : Fin 4)).Nonempty :=
      selAt_nonempty_of_adm (G := GG) (B := ({4, 5, 6} : Finset (Fin 7))) (adm := admGG)
        (k := 2) (v := (2 : Fin 4)) (by norm_num)
        ⟨4, mem_Bv.mpr ⟨by decide, by simp [incident, src_four, dst_four]⟩, adm_four⟩
    have h4 : (4 : Fin 7) ∈ selAt GG ({4, 5, 6} : Finset (Fin 7)) admGG 2 (2 : Fin 4) := by
      rw [selAt_eq]
      rw [repsAt_two]
      exact Finset.mem_insert_self 4 {5}
    have hle := spokeOf_le (G := GG) (B := ({4, 5, 6} : Finset (Fin 7))) (adm := admGG)
      (k := 2) (v := (2 : Fin 4)) hne h4
    have hmem := spokeOf_mem (G := GG) (B := ({4, 5, 6} : Finset (Fin 7))) (adm := admGG)
      (k := 2) (v := (2 : Fin 4)) hne
    rcases Finset.mem_insert.mp (hsub hmem) with h | h
    · exact h
    · rw [Finset.mem_singleton] at h
      rw [h] at hle
      exact absurd hle (by decide)
  · show spokeOf (G := GG) ({4, 5, 6} : Finset (Fin 7)) admGG 2 (3 : Fin 4) = (4 : Fin 7)
    have hsub : selAt GG ({4, 5, 6} : Finset (Fin 7)) admGG 2 (3 : Fin 4)
        ⊆ ({4, 6} : Finset (Fin 7)) := by
      rw [selAt_eq, repsAt_three]
    have hne : (selAt GG ({4, 5, 6} : Finset (Fin 7)) admGG 2 (3 : Fin 4)).Nonempty :=
      selAt_nonempty_of_adm (G := GG) (B := ({4, 5, 6} : Finset (Fin 7))) (adm := admGG)
        (k := 2) (v := (3 : Fin 4)) (by norm_num)
        ⟨4, mem_Bv.mpr ⟨by decide, by simp [incident, src_four, dst_four]⟩, adm_four⟩
    have h4 : (4 : Fin 7) ∈ selAt GG ({4, 5, 6} : Finset (Fin 7)) admGG 2 (3 : Fin 4) := by
      rw [selAt_eq]
      rw [repsAt_three]
      exact Finset.mem_insert_self 4 {6}
    have hle := spokeOf_le (G := GG) (B := ({4, 5, 6} : Finset (Fin 7))) (adm := admGG)
      (k := 2) (v := (3 : Fin 4)) hne h4
    have hmem := spokeOf_mem (G := GG) (B := ({4, 5, 6} : Finset (Fin 7))) (adm := admGG)
      (k := 2) (v := (3 : Fin 4)) hne
    rcases Finset.mem_insert.mp (hsub hmem) with h | h
    · exact h
    · rw [Finset.mem_singleton] at h
      rw [h] at hle
      exact absurd hle (by decide)

/-! ## 端口与 `pE` -/

theorem portal_0 : portal GG σGG (0 : Fin 4) = 2 := by decide
theorem portal_1 : portal GG σGG (1 : Fin 4) = 3 := by decide
theorem portal_2 : portal GG σGG (2 : Fin 4) = 3 := by decide
theorem portal_3 : portal GG σGG (3 : Fin 4) = 2 := by decide

theorem pE_two : pE GG σGG (2 : Fin 7) = 200 := by
  simp only [pE, pmax, src_two, dst_two, σGG_0, σGG_1]
  rw [w_five, w_six, max_self]

/-! ## 轮次森林 -/

theorem roundIdx_zero (i : Fin 4) : ((roundIdx 4 ((0 : Fin 4), i) : Fin (4 ^ 2)) : ℕ) = (i : ℕ) := by
  simp [roundIdx, finProdFinEquiv]

theorem roundIdx_zero_two :
    ((roundIdx 4 ((0 : Fin 4), (2 : Fin 4)) : Fin (4 ^ 2)) : ℕ) = 2 := by decide

/-- 前两个轮次片段都落在 `{0,1,3}` 内。 -/
theorem sub_F1_of_lt (p : Fin (4 ^ 2)) (hp : (p : ℕ) ≤ 2) :
    callGG.roundData.Fr p ⊆ ({0, 1, 3} : Finset (Fin 7)) := by
  have hp3 : p = (0 : Fin (4 ^ 2)) ∨ p = (1 : Fin (4 ^ 2)) ∨ p = (2 : Fin (4 ^ 2)) := by
    rcases p with ⟨n, hn⟩
    have hpv : n ≤ 2 := hp
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcases with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hp3 with rfl | rfl | rfl
  · show preF (G := GG) scanGG (0 + 1) ⊆ ({0, 1, 3} : Finset (Fin 7))
    rw [preF_one]
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    decide
  · show preF (G := GG) scanGG (1 + 1) ⊆ ({0, 1, 3} : Finset (Fin 7))
    rw [preF_two]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · have hx3 : x = 3 := Finset.mem_singleton.mp hx
      subst hx3
      decide
  · show preF (G := GG) scanGG (2 + 1) ⊆ ({0, 1, 3} : Finset (Fin 7))
    rw [preF_three]

theorem forest_two : callGG.history.forest (0 : Fin 4) (2 : Fin 4) = ({0, 3} : Finset (Fin 7)) := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro x hx
    have hx' : x ∈ forestUpTo callGG.roundData ((0 : Fin 4), (2 : Fin 4)) := hx
    rw [forestUpTo, Finset.mem_biUnion] at hx'
    obtain ⟨p, hp, hpx⟩ := hx'
    rw [Finset.mem_filter] at hp
    have h2v : (p : ℕ) < ((roundIdx 4 ((0 : Fin 4), (2 : Fin 4)) : Fin (4 ^ 2)) : ℕ) := hp.2
    rw [roundIdx_zero_two] at h2v
    have hp2 : p = (0 : Fin (4 ^ 2)) ∨ p = (1 : Fin (4 ^ 2)) := by
      rcases p with ⟨n, hn⟩
      have hn2 : n < 2 := h2v
      have hcases : n = 0 ∨ n = 1 := by omega
      rcases hcases with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hp2 with rfl | rfl
    · have h : x ∈ preF (G := GG) scanGG (0 + 1) := hpx
      rw [preF_one] at h
      rw [Finset.mem_singleton] at h
      subst h
      decide
    · have h : x ∈ preF (G := GG) scanGG (1 + 1) := hpx
      rw [preF_two] at h
      exact h
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · refine Finset.mem_biUnion.mpr ⟨(1 : Fin (4 ^ 2)), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show ((1 : Fin (4 ^ 2)) : ℕ) < ((roundIdx 4 ((0 : Fin 4), (2 : Fin 4)) : Fin (4 ^ 2)) : ℕ)
        rw [roundIdx_zero_two]
        norm_num
      · show (0 : Fin 7) ∈ preF (G := GG) scanGG (1 + 1)
        rw [preF_two]
        exact Finset.mem_insert_self 0 {3}
    · have hx3 : y = 3 := Finset.mem_singleton.mp hy
      subst hx3
      refine Finset.mem_biUnion.mpr ⟨(1 : Fin (4 ^ 2)), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show ((1 : Fin (4 ^ 2)) : ℕ) < ((roundIdx 4 ((0 : Fin 4), (2 : Fin 4)) : Fin (4 ^ 2)) : ℕ)
        rw [roundIdx_zero_two]
        norm_num
      · show (3 : Fin 7) ∈ preF (G := GG) scanGG (1 + 1)
        rw [preF_two]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 3)

/-- 三轮之后森林恒为 `{0,1,3}`。 -/
theorem forest_ge {i : Fin 4} (hi : 3 ≤ (i : ℕ)) :
    callGG.history.forest (0 : Fin 4) i = ({0, 1, 3} : Finset (Fin 7)) := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro x hx
    have hx' : x ∈ forestUpTo callGG.roundData ((0 : Fin 4), i) := hx
    rw [forestUpTo, Finset.mem_biUnion] at hx'
    obtain ⟨p, hp, hpx⟩ := hx'
    rw [Finset.mem_filter] at hp
    have hpv : (p : ℕ) < (i : ℕ) := by
      have h2v : (p : ℕ) < ((roundIdx 4 ((0 : Fin 4), i) : Fin (4 ^ 2)) : ℕ) := hp.2
      rwa [roundIdx_zero] at h2v
    exact sub_F1_of_lt p (by omega) hpx
  · intro x hx
    have hx' : x ∈ preF (G := GG) scanGG 3 := by
      rw [preF_three]
      exact hx
    have : x ∈ callGG.roundData.Fr (2 : Fin (4 ^ 2)) := hx'
    refine Finset.mem_biUnion.mpr ⟨(2 : Fin (4 ^ 2)), ?_, this⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show ((2 : Fin (4 ^ 2)) : ℕ) < ((roundIdx 4 ((0 : Fin 4), i) : Fin (4 ^ 2)) : ℕ)
    rw [roundIdx_zero]
    have h2v : ((2 : Fin (4 ^ 2)) : ℕ) = 2 := rfl
    omega

/-! ## 本轮的偏好动作：`project` 然后 `find` -/

theorem belowLe_03 : belowLe GG ({0, 3} : Finset (Fin 7)) 200 = ({0, 3} : Finset (Fin 7)) := by
  ext g
  rw [belowLe_mem]
  constructor
  · rintro ⟨hg, -⟩
    exact hg
  · intro hg
    refine ⟨hg, ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hg
    · rw [w_zero]; norm_num
    · have hg3 : g = 3 := Finset.mem_singleton.mp hg
      rw [hg3, w_three]; norm_num

theorem not_conn_03 : ¬ Conn GG ({0, 3} : Finset (Fin 7)) (0 : Fin 4) (1 : Fin 4) := by
  intro h
  have hP : ∀ e ∈ ({0, 3} : Finset (Fin 7)),
      (GG.src e ∈ Finset.univ.erase (1 : Fin 4) ↔
        GG.dst e ∈ Finset.univ.erase (1 : Fin 4)) := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · simp [Finset.mem_erase, src_zero, dst_zero]
    · have he3 : e = 3 := Finset.mem_singleton.mp he
      subst he3
      simp [Finset.mem_erase, src_three, dst_three]
  have hmem : (0 : Fin 4) ∈ Finset.univ.erase (1 : Fin 4) := by simp
  exact absurd ((conn_iff_mem hP h).mp hmem) (by simp)

theorem not_prefFind_two : ¬ prefFind GG σGG ({0, 3} : Finset (Fin 7)) (2 : Fin 7) := by
  intro h
  rcases h with h | h | h | h
  · exact h (by rw [src_two, σGG_0]; simp [incident, src_five, dst_five])
  · exact h (by rw [dst_two, σGG_1]; simp [incident, src_six, dst_six])
  · rw [src_two, dst_two, portal_0, portal_1] at h
    exact absurd h (by decide)
  · rw [src_two, dst_two, pE_two, belowLe_03] at h
    exact not_conn_03 h

theorem callGG_pref_two :
    callGG.history.pref (2 : Fin 7) (0 : Fin 4) (2 : Fin 4) = Pref.project := by
  show actOf GG (callGG.history.spoke (0 : Fin 4) (2 : Fin 4))
    (callGG.history.forest (0 : Fin 4) (2 : Fin 4)) (2 : Fin 7) = Pref.project
  rw [callGG_spoke_eq, forest_two]
  exact actOf_project not_prefFind_two

theorem conn_belowLe_F1 :
    Conn GG (belowLe GG ({0, 1, 3} : Finset (Fin 7)) 200) (0 : Fin 4) (1 : Fin 4) := by
  have hconn : Conn GG ({0, 1, 3} : Finset (Fin 7)) (0 : Fin 4) (1 : Fin 4) := by
    have h0 : (0 : Fin 7) ∈ ({0, 1, 3} : Finset (Fin 7)) := by decide
    have h1 : (1 : Fin 7) ∈ ({0, 1, 3} : Finset (Fin 7)) := by decide
    have h3 : (3 : Fin 7) ∈ ({0, 1, 3} : Finset (Fin 7)) := by decide
    have c02 : Conn GG ({0, 1, 3} : Finset (Fin 7)) (0 : Fin 4) (2 : Fin 4) := by
      have h := Conn.step (G := GG) (3 : Fin 7) h3
      rwa [src_three, dst_three] at h
    have c21 : Conn GG ({0, 1, 3} : Finset (Fin 7)) (2 : Fin 4) (1 : Fin 4) := by
      have h := Conn.step (G := GG) (1 : Fin 7) h1
      rwa [src_one, dst_one] at h
    exact c02.trans c21
  refine Conn.mono ?_ hconn
  intro x hx
  rw [belowLe_mem]
  refine ⟨hx, ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rw [w_zero]; norm_num
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [w_one]; norm_num
    · have hx3 : x = 3 := Finset.mem_singleton.mp hx
      rw [hx3, w_three]; norm_num

theorem callGG_pref_find {i : Fin 4} (hi : 3 ≤ (i : ℕ)) :
    callGG.history.pref (2 : Fin 7) (0 : Fin 4) i = Pref.find := by
  show actOf GG (callGG.history.spoke (0 : Fin 4) i) (callGG.history.forest (0 : Fin 4) i)
    (2 : Fin 7) = Pref.find
  rw [callGG_spoke_eq, forest_ge hi]
  apply actOf_find
  exact Or.inr (Or.inr (Or.inr conn_belowLe_F1))

theorem callGG_badProject :
    badProject (callGG.history.pref (2 : Fin 7)) (0 : Fin 4) (2 : Fin 4) := by
  refine ⟨callGG_pref_two, ?_⟩
  intro j hj
  have hjv : 3 ≤ (j : ℕ) := by
    have h2 : (2 : ℕ) < (j : ℕ) := hj
    omega
  exact callGG_pref_find hjv

/-! ## 排程与不支持 -/

theorem callGG_sched_two : callGG.sched (2 : Fin 7) = ((0 : Fin 4), (2 : Fin 4)) := by
  apply (roundIdx 4).injective
  rw [DriverCall.sched_slot]
  show (roundIdx 4 ((0 : Fin 4), (2 : Fin 4)) : Fin (4 ^ 2)) = slotGG 2
  rw [slotGG_two]
  decide

theorem belowLe_F1_w :
    belowLe GG ({0, 1, 3} : Finset (Fin 7)) (GG.weight (2 : Fin 7)) = ({0} : Finset (Fin 7)) := by
  ext g
  rw [belowLe_mem]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hg, hw⟩
    rcases hg with rfl | rfl | rfl
    · rfl
    · rw [w_one, w_two] at hw
      norm_num at hw
    · rw [w_three, w_two] at hw
      norm_num at hw
  · intro hg
    rw [hg]
    refine ⟨by decide, ?_⟩
    rw [w_zero, w_two]
    norm_num

theorem callGG_sc : callGG.sc = scanGG := funext (fun k => rfl)

theorem callGG_not_supported : ¬ supported GG callGG.roundData.F (2 : Fin 7) := by
  intro hc
  have h' : Conn GG (belowLe GG callGG.roundData.F (GG.weight (2 : Fin 7)))
      (GG.src (2 : Fin 7)) (GG.dst (2 : Fin 7)) := hc
  rw [DriverCall.roundData_F, callGG_sc] at h'
  rw [show (4 : ℕ) ^ 2 = 16 from rfl] at h'
  rw [preF_sixteen, src_two, dst_two, belowLe_F1_w] at h'
  have hP : ∀ e ∈ ({0} : Finset (Fin 7)),
      (GG.src e ∈ Finset.univ.erase (1 : Fin 4) ↔
        GG.dst e ∈ Finset.univ.erase (1 : Fin 4)) := by
    intro e he
    have he0 : e = 0 := Finset.mem_singleton.mp he
    subst he0
    simp [Finset.mem_erase, src_zero, dst_zero]
  have hmem : (0 : Fin 4) ∈ Finset.univ.erase (1 : Fin 4) := by simp
  exact absurd ((conn_iff_mem hP h').mp hmem) (by simp)

/-! ## 子森林 `F₁ = {0,1,3}` 是 `G[S]` 的 MSF -/

theorem forest_F1 : IsForest GG ({0, 1, 3} : Finset (Fin 7)) := by
  have h3 : IsForest GG ({3} : Finset (Fin 7)) :=
    IsForest.add IsForest.empty (by rw [src_three, dst_three]; decide) (by
      intro h
      have h' := conn_empty_eq h
      rw [src_three, dst_three] at h'
      exact absurd h' (by decide))
  have h03 : IsForest GG (insert (0 : Fin 7) ({3} : Finset (Fin 7))) :=
    IsForest.add h3 (by rw [src_zero, dst_zero]; decide) (by
      show ¬ Conn GG ({3} : Finset (Fin 7)) (GG.src (0 : Fin 7)) (GG.dst (0 : Fin 7))
      rw [src_zero, dst_zero]
      exact not_conn_three)
  have h013 : IsForest GG (insert (1 : Fin 7) (insert (0 : Fin 7) ({3} : Finset (Fin 7)))) :=
    IsForest.add h03 (by rw [src_one, dst_one]; decide) (by
      show ¬ Conn GG (insert (0 : Fin 7) ({3} : Finset (Fin 7))) (GG.src (1 : Fin 7)) (GG.dst (1 : Fin 7))
      rw [src_one, dst_one]
      have hsub : insert (0 : Fin 7) ({3} : Finset (Fin 7)) = ({0, 3} : Finset (Fin 7)) := rfl
      rw [hsub]
      exact not_conn_two_one)
  have heq : ({0, 1, 3} : Finset (Fin 7))
      = insert (1 : Fin 7) (insert (0 : Fin 7) ({3} : Finset (Fin 7))) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [heq]
  exact h013

/-- 任何生成森林 `T'` 都含 `0` 的一条入射边（权 ≥ 100）和 `1` 的一条入射边（权 ≥ 100），
且尚有第三条边（权 ≥ 1）：`wsum T' ≥ 201`。 -/
theorem not_inc_both {e : Fin 7} (he : e ∈ ({0, 1, 3, 4, 5, 6} : Finset (Fin 7))) :
    ¬ (incident GG (0 : Fin 4) e ∧ incident GG (1 : Fin 4) e) := by
  intro ⟨h0, h1⟩
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> fin_cases e <;>
    simp_all [src_zero, dst_zero, src_one, dst_one, src_two, dst_two,
      src_three, dst_three, src_four, dst_four, src_five, dst_five, src_six, dst_six]

theorem incident_zero_ge {e : Fin 7} (he : e ∈ ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)))
    (hi : incident GG (0 : Fin 4) e) : (100 : ℝ) ≤ GG.weight e := by
  rcases hi with h | h <;> fin_cases e <;>
    (simp_all [src_zero, dst_zero, src_one, dst_one, src_two, dst_two,
      src_three, dst_three, src_four, dst_four, src_five, dst_five, src_six, dst_six,
      w_zero, w_one, w_two, w_three, w_four, w_five, w_six] <;> norm_num)

theorem incident_one_ge {e : Fin 7} (he : e ∈ ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)))
    (hi : incident GG (1 : Fin 4) e) : (100 : ℝ) ≤ GG.weight e := by
  rcases hi with h | h <;> fin_cases e <;>
    (simp_all [src_zero, dst_zero, src_one, dst_one, src_two, dst_two,
      src_three, dst_three, src_four, dst_four, src_five, dst_five, src_six, dst_six,
      w_zero, w_one, w_two, w_three, w_four, w_five, w_six] <;> norm_num)

/-- 任何生成森林 `T'` 都含 `0` 的一条入射边（权 ≥ 100）和 `1` 的一条入射边（权 ≥ 100），
且尚有第三条边（权 ≥ 1）：`wsum T' ≥ 201`。 -/
theorem wsum_ge_T' {T' : Finset (Fin 7)}
    (hT'S : T' ⊆ ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)))
    (hT'sp : ∀ e ∈ ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)), GG.src e ≠ GG.dst e →
      Conn GG T' (GG.src e) (GG.dst e))
    (hT'card : T'.card = 3) :
    (201 : ℝ) ≤ wsum GG T' := by
  have h02 : Conn GG T' (0 : Fin 4) (2 : Fin 4) := hT'sp 3 (by decide) (by decide)
  have h21 : Conn GG T' (2 : Fin 4) (1 : Fin 4) := hT'sp 1 (by decide) (by decide)
  have hex0 : ∃ f ∈ T', incident GG (0 : Fin 4) f := by
    by_contra h
    push_neg at h
    have hP : ∀ e ∈ T', (GG.src e ∈ Finset.univ.erase (0 : Fin 4) ↔
        GG.dst e ∈ Finset.univ.erase (0 : Fin 4)) := by
      intro e he
      have hs : GG.src e ≠ 0 := fun hc => h e he (Or.inl hc)
      have hd : GG.dst e ≠ 0 := fun hc => h e he (Or.inr hc)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun _ => hd, fun _ => hs⟩
    have hmem : (0 : Fin 4) ∉ Finset.univ.erase (0 : Fin 4) := by simp
    have h2 : (2 : Fin 4) ∈ Finset.univ.erase (0 : Fin 4) := by simp
    exact hmem ((conn_iff_mem hP h02).mpr h2)
  have hex1 : ∃ f ∈ T', incident GG (1 : Fin 4) f := by
    by_contra h
    push_neg at h
    have hP : ∀ e ∈ T', (GG.src e ∈ Finset.univ.erase (1 : Fin 4) ↔
        GG.dst e ∈ Finset.univ.erase (1 : Fin 4)) := by
      intro e he
      have hs : GG.src e ≠ 1 := fun hc => h e he (Or.inl hc)
      have hd : GG.dst e ≠ 1 := fun hc => h e he (Or.inr hc)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun _ => hd, fun _ => hs⟩
    have hmem : (1 : Fin 4) ∉ Finset.univ.erase (1 : Fin 4) := by simp
    have h2 : (2 : Fin 4) ∈ Finset.univ.erase (1 : Fin 4) := by simp
    exact hmem ((conn_iff_mem hP h21.symm).mpr h2)
  obtain ⟨f0, hf0T, hf0inc⟩ := hex0
  obtain ⟨f1, hf1T, hf1inc⟩ := hex1
  have hw0 : (100 : ℝ) ≤ GG.weight f0 := incident_zero_ge (hT'S hf0T) hf0inc
  have hw1 : (100 : ℝ) ≤ GG.weight f1 := incident_one_ge (hT'S hf1T) hf1inc
  have hf01 : f0 ≠ f1 := by
    intro h
    subst f1
    exact not_inc_both (hT'S hf0T) ⟨hf0inc, hf1inc⟩
  have hf3 : ∃ f3 ∈ T', f3 ≠ f0 ∧ f3 ≠ f1 := by
    by_contra h
    push_neg at h
    have hsub : T' ⊆ ({f0, f1} : Finset (Fin 7)) := by
      intro x hx
      have hx' : x = f0 ∨ x = f1 := by
        by_cases hx0 : x = f0
        · exact Or.inl hx0
        · exact Or.inr (h x hx hx0)
      rcases hx' with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hcard2 : ({f0, f1} : Finset (Fin 7)).card ≤ 2 := by
      have hc := Finset.card_insert_le f0 ({f1} : Finset (Fin 7))
      simpa using hc
    have := Finset.card_le_card hsub
    omega
  obtain ⟨f3, hf3T, hf3n0, hf3n1⟩ := hf3
  have hw3 : (1 : ℝ) ≤ GG.weight f3 := by
    fin_cases f3 <;> simp [w_zero, w_one, w_two, w_three, w_four, w_five, w_six]
  have hsub3 : ({f0, f1, f3} : Finset (Fin 7)) ⊆ T' := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hf0T
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hf1T
    · have hx3 : x = f3 := Finset.mem_singleton.mp hx
      rw [hx3]
      exact hf3T
  have hsum : wsum GG ({f0, f1, f3} : Finset (Fin 7)) ≤ wsum GG T' :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun x _ _ => by
      fin_cases x <;> simp [w_zero, w_one, w_two, w_three, w_four, w_five, w_six])
  have hval : wsum GG ({f0, f1, f3} : Finset (Fin 7))
      = GG.weight f0 + GG.weight f1 + GG.weight f3 := by
    show (({f0, f1, f3} : Finset (Fin 7)).sum GG.weight) = _
    rw [Finset.sum_insert (by
          simp [hf01, Ne.symm hf3n0]),
        Finset.sum_insert (by simp [Ne.symm hf3n1]),
        Finset.sum_singleton]
    ring
  linarith

theorem isMSFOf_F1 :
    IsMSFOf GG ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)) ({0, 1, 3} : Finset (Fin 7)) := by
  refine ⟨⟨forest_F1, (by intro e he; revert he; fin_cases e <;> decide), ?_⟩, ?_⟩
  · intro e he _
    have h0 : (0 : Fin 7) ∈ ({0, 1, 3} : Finset (Fin 7)) := by decide
    have h1 : (1 : Fin 7) ∈ ({0, 1, 3} : Finset (Fin 7)) := by decide
    have h3 : (3 : Fin 7) ∈ ({0, 1, 3} : Finset (Fin 7)) := by decide
    fin_cases e
    · show Conn GG ({0, 1, 3} : Finset (Fin 7)) (GG.src (0 : Fin 7)) (GG.dst (0 : Fin 7))
      rw [src_zero, dst_zero]
      exact Conn.step 0 h0
    · show Conn GG ({0, 1, 3} : Finset (Fin 7)) (GG.src (1 : Fin 7)) (GG.dst (1 : Fin 7))
      rw [src_one, dst_one]
      exact Conn.step 1 h1
    · exact absurd he (by decide)
    · show Conn GG ({0, 1, 3} : Finset (Fin 7)) (GG.src (3 : Fin 7)) (GG.dst (3 : Fin 7))
      rw [src_three, dst_three]
      exact Conn.step 3 h3
    · show Conn GG ({0, 1, 3} : Finset (Fin 7)) (GG.src (4 : Fin 7)) (GG.dst (4 : Fin 7))
      rw [src_four, dst_four]
      exact Conn.step 0 h0
    · show Conn GG ({0, 1, 3} : Finset (Fin 7)) (GG.src (5 : Fin 7)) (GG.dst (5 : Fin 7))
      rw [src_five, dst_five]
      exact Conn.step 3 h3
    · show Conn GG ({0, 1, 3} : Finset (Fin 7)) (GG.src (6 : Fin 7)) (GG.dst (6 : Fin 7))
      rw [src_six, dst_six]
      exact (Conn.step 1 h1).symm.trans (Conn.step 0 h0)
  · intro T' hT'
    obtain ⟨hT'f, hT'S, hT'sp⟩ := hT'
    have h02 : Conn GG T' (0 : Fin 4) (2 : Fin 4) := hT'sp 3 (by decide) (by decide)
    have h23 : Conn GG T' (2 : Fin 4) (3 : Fin 4) := hT'sp 0 (by decide) (by decide)
    have h21 : Conn GG T' (2 : Fin 4) (1 : Fin 4) := hT'sp 1 (by decide) (by decide)
    have hconst : ∀ v : Fin 4, comp GG T' v = comp GG T' 2 := by
      intro v
      fin_cases v
      · exact comp_eq_of_conn h02
      · exact (comp_eq_of_conn h21).symm
      · rfl
      · exact (comp_eq_of_conn h23).symm
    have hcomp : compCount GG T' = 1 := by
      show (Finset.univ.image (comp GG T')).card = 1
      have himg : Finset.univ.image (comp GG T') = {comp GG T' 2} := by
        ext c
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨v, hv⟩ => hv.symm.trans (hconst v), fun hc => ⟨2, hc.symm⟩⟩
      rw [himg, Finset.card_singleton]
    have hcard := card_add_compCount (G := GG) hT'f
    rw [show Fintype.card (Fin 4) = 4 from by simp, hcomp] at hcard
    have hT'card : T'.card = 3 := by omega
    have hw := wsum_ge_T' hT'S hT'sp hT'card
    show wsum GG ({0, 1, 3} : Finset (Fin 7)) ≤ wsum GG T'
    have hF1 : wsum GG ({0, 1, 3} : Finset (Fin 7)) = 201 := by
      show (({0, 1, 3} : Finset (Fin 7)).sum GG.weight) = 201
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      rw [w_zero, w_one, w_three]
      norm_num
    rw [hF1]
    exact hw

/-! ## 完整的 `StepData`：`S = F ∪ B` -/

/-- **第 134 批的 `StepData`**：子实例 `S = F ∪ B(0,2) = {0,1,3,4,5,6}` 严格大于 `F₁ = {0,1,3}`，
其余字段全部由 `DriverCall` 的扫描与选择导出。 -/
noncomputable def stepGG :
    StepData (G := GG) callGG.history (2 : Fin 7) callGG.roundData.F
      ({0, 1, 3} : Finset (Fin 7)) (0 : Fin 4) (2 : Fin 4) where
  hcons := callGG.history_consistent
  hproj := callGG_pref_two
  hfroz := by
    intro i
    rw [callGG_spoke_eq, callGG_spoke_eq]
  hret := by
    intro i hi
    have hi3 : 3 ≤ (i : ℕ) := by omega
    rw [forest_ge hi3]
  hsub := by
    intro x hx
    rw [DriverCall.roundData_F, callGG_sc, show (4 : ℕ) ^ 2 = 16 from rfl, preF_sixteen]
    exact hx
  S := {0, 1, 3, 4, 5, 6}
  es := [4]
  hmsf := isMSFOf_F1
  hspoke := by
    intro x
    rw [callGG_spoke_eq]
    fin_cases x <;> simp [σGG, incident, src_four, dst_four, src_five, dst_five,
      src_six, dst_six]
  hlift := by
    rw [callGG_spoke_eq]
    show LiftsLe GG σGG ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)) (GG.weight (2 : Fin 7))
      (portal GG σGG (GG.src (2 : Fin 7))) [4] (portal GG σGG (GG.dst (2 : Fin 7)))
    rw [src_two, dst_two, w_two, portal_0, portal_1]
    exact LiftsLe.step (q := 2) (p := 3) (a := 3) (b := 2) (f := 4) (es := [])
      ⟨portal_3, portal_2, Or.inr ⟨src_four, dst_four⟩⟩
      ⟨by decide, by decide, by decide⟩
      ⟨by norm_num [w_four], by norm_num [σGG_3, w_four], by norm_num [σGG_2, w_four]⟩
      LiftsLe.nil
  hσS := by
    intro x
    rw [callGG_spoke_eq]
    fin_cases x <;> decide

/-- **本批主结论**：`StepData` 的推导在 `DriverCall` 导出的历史上给出坏轮
`2 ↦ (0,2)`——`badFor` 非空真。 -/
theorem callGG_badFor : callGG.history.badFor (2 : Fin 7) (callGG.sched (2 : Fin 7)) := by
  have h := stepGG.badFor callGG_not_supported
  rw [callGG_sched_two]
  exact h

/-- 子实例恰是本轮可实现集合：调用森林 ∪ 本轮批次。 -/
theorem S_eq_F_union_B :
    ({0, 1, 3, 4, 5, 6} : Finset (Fin 7))
      = callGG.roundData.F ∪ callGG.B (0 : Fin 4) (2 : Fin 4) := by
  rw [DriverCall.roundData_F, callGG_sc, show (4 : ℕ) ^ 2 = 16 from rfl, preF_sixteen, callGG_B]
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- 第 133 批的退化形态在本见证里被排除：`F₁ ⊊ S`。 -/
theorem F1_ssubset_S : ({0, 1, 3} : Finset (Fin 7)) ⊂ ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)) := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨by intro x hx; revert hx; fin_cases x <;> decide, ?_⟩
  intro h
  have h4 : (4 : Fin 7) ∈ ({0, 1, 3} : Finset (Fin 7)) := by
    rw [h]
    decide
  exact absurd h4 (by decide)

end DriverGeneral

end DLMST