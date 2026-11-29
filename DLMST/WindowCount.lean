/-
WindowCount.lean —— 第 203 批：窗口计数（鸽笼论证的机检形式）

论文的每一轮只扫描"窗口"内（槽位相等）的边，并且它需要某个窗口里至少有
|E| / t² 条边。本文件把这个纯组合事实写成两层：

1. `exists_dense_fiber`：一般的鸽笼引理——若 f : E → ℕ 在 s 上取值都 < N
   （N > 0），则存在某个纤维 {e ∈ s | f e = k}（k < N）其基数至少是 s.card / N
   的 1/N 倍，即 s.card ≤ N * #纤维。证明走矛盾：纤维基数之和 = s.card，
   若每个纤维都 < s.card/N 则总和严格小于 N * (s.card/N) ≤ s.card。具体地，
   机检版本用 card_eq_sum_card_fiberwise + sum_lt_sum。

2. `exists_dense_window`：把它套到第 198 批的 `scanOfSlot` 上——t ≥ 1 时存在
   轮次 k < t²，使得该轮扫描到的边数 ≥ |E| / t²（形如 |E| ≤ t² * 扫描数）。

在 G4（3 条边、t = 2）上给出具体实例。

诚实的边界：这只是"窗口里边够多"的计数事实；论文用它去推密度/激活论证，
那部分（θ 的取值来源、轮数与 t² 的对应）仍是数据，不是本文件推出的。
-/
import DLMST.ScanOnce
import DLMST.CanonOrder

namespace DLMST

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

open Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  (G : WGraph V E)

/-! ### 1. 鸽笼引理 -/

/-- 若 `f` 在 `s` 上取值都 `< N` 且 `N > 0`，则存在 `k < N`，使得
`s.card ≤ N * #{e ∈ s | f e = k}`。即某个纤维占整体的至少 1/N。 -/
theorem exists_dense_fiber {s : Finset E} {f : E → ℕ} {N : ℕ} (hN : 0 < N)
    (hf : ∀ e ∈ s, f e < N) :
    ∃ k < N, s.card ≤ N * (s.filter fun e => f e = k).card := by
  by_contra h
  push Not at h
  have hsum : s.card = ∑ k ∈ Finset.range N, (s.filter fun e => f e = k).card :=
    Finset.card_eq_sum_card_fiberwise (f := f) (s := s) (t := Finset.range N)
      (fun e he => Finset.mem_range.mpr (hf e he))
  have hmul : N * s.card =
      ∑ k ∈ Finset.range N, N * (s.filter fun e => f e = k).card := by
    rw [hsum, Finset.mul_sum]
  have hconst : (∑ _k ∈ Finset.range N, s.card) = N * s.card := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hlt : (∑ k ∈ Finset.range N, N * (s.filter fun e => f e = k).card) <
      ∑ _k ∈ Finset.range N, s.card := by
    refine Finset.sum_lt_sum (fun k hk => le_of_lt (h k (Finset.mem_range.mp hk))) ?_
    exact ⟨0, Finset.mem_range.mpr hN, h 0 hN⟩
  rw [hconst, ← hmul] at hlt
  exact lt_irrefl _ hlt

/-! ### 2. 套到扫描轮次上 -/

/-- `t ≥ 1` 时存在某一轮 `k < t²`，它扫到的边数至少是 `|E| / t²`
（写成 `|E| ≤ t² * 扫描数`）。 -/
theorem exists_dense_window {t : ℕ} (ht : 0 < t) (slot : E → Fin (t ^ 2))
    (P : Finset V) :
    ∃ k < t ^ 2,
      (Finset.univ : Finset E).card ≤
        t ^ 2 * (scanOfSlot slot P (Finset.univ : Finset E) k).length := by
  have hN : 0 < t ^ 2 := by positivity
  obtain ⟨k, hk, hle⟩ := exists_dense_fiber (s := (Finset.univ : Finset E))
    (f := fun e => (slot e).val) hN (fun e _ => (slot e).isLt)
  refine ⟨k, hk, ?_⟩
  have hnodup : (scanOfSlot slot P (Finset.univ : Finset E) k).Nodup := by
    unfold scanOfSlot
    by_cases h : k < t ^ 2
    · rw [dite_eq_left h]
      exact Finset.sort_nodup _ _
    · rw [dite_eq_right h]
      exact List.nodup_nil
  have hcard := List.toFinset_card_of_nodup hnodup
  rw [← hcard, scanOfSlot_toFinset_eq slot P Finset.univ hk]
  exact hle

/-! ### 3. G4 上的具体实例 -/

namespace WindowCountDemo

/-- G4（3 条边）照 `rankSlotCanon` 分两轮扫，必有一轮扫到 ≥ 3/4 条。 -/
theorem demo_G4_dense :
    ∃ k < 2 ^ 2,
      (Finset.univ : Finset (Fin 3)).card ≤ 2 ^ 2 *
        (scanOfSlot (rankSlotCanon (G := G4) (t := 2) (by simp))
          (Finset.univ : Finset (Fin 4)) Finset.univ k).length :=
  exists_dense_window (E := Fin 3) (t := 2) (by norm_num)
    (rankSlotCanon (G := G4) (t := 2) (by simp))
    (Finset.univ : Finset (Fin 4))

/-- 显式算一遍：全部边放 0 号窗时，0 号轮扫到 3 条，`3 ≤ 4 * 3`。 -/
theorem demo_G4_dense_concrete :
    (Finset.univ : Finset (Fin 3)).card ≤ 2 ^ 2 *
      (scanOfSlot (fun _ => (0 : Fin (2 ^ 2)))
        (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 0).length := by
  have hnodup : (scanOfSlot (fun _ => (0 : Fin (2 ^ 2)))
      (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 3)) 0).Nodup := by
    unfold scanOfSlot
    by_cases h : (0 : ℕ) < 2 ^ 2
    · rw [dite_eq_left h]
      exact Finset.sort_nodup _ _
    · rw [dite_eq_right h]
      exact List.nodup_nil
  rw [← List.toFinset_card_of_nodup hnodup,
    scanOfSlot_toFinset_eq (fun _ => (0 : Fin (2 ^ 2)))
      (Finset.univ : Finset (Fin 4)) Finset.univ (by norm_num)]
  simp

end WindowCountDemo