/-
# 第一百七十八批：逐轮扫描的拼接——权重分带 ⟹ 整段有序 ⟹ 所扫边集的 MSF（KruskalBanded）

§3.4 的调用按块／轮扫边：每轮一张已排序的批次，轮与轮之间按权区分。第 176/177 批把「一整张
排序列表上的 Kruskal」接到了 `preF` 与 `IsMSFOf`，但 `Sorted` 只对单张列表陈述。本批补上拼接层：

* `Sorted.nil`／`Sorted.head_le`／`Sorted.tail` — 空表有序、表头不重于尾部、去头仍有序；
* **`Sorted.append`** — 两张有序表 + 跨界逐对不增（`∀ a ∈ l₁, b ∈ l₂, w a ≤ w b`）⟹ 拼接有序；
* **`Sorted.flatMap_range`** — 逐轮列表 `sc k` 各自有序且权重分带（`i < j` 的轮次逐对不增）时，
  前 `k` 轮拼接 `(range k).flatMap sc` 有序；
* **`isMSFOf_preF_sorted`** — 于是 `preF sc k` 是前 `k` 轮所扫边集 `scannedUpTo sc k` 的 **MSF**
  （第 176 批的 `preF_eq_K_flat` + 177 的 `isMSFOf_K`）；
* `isMSFOf_preF_single` — 单轮特例：一张排序列表 -> `preF` 同一条 MSF；
* `G4` 运行例（`[0,1,2]` 排序 + `preF` 单轮 MSF）。

诚实口径：这是 §3.4「按权分带的逐轮扫描」在**扫描层**的合成——它说明只要驱动提供的各轮列表
有序且分带，`preF` 就是已扫边集的最小生成森林。仍未写的是驱动**同时**产出 `F₁`／`S`／`hlift`
的联合过程，以及分带性本身作为驱动数据的字段（论文的 `D` 集按权取阈，这里以 `hband` 形式假设）。
B1/B2 不变。
-/
import DLMST.KruskalMsfOf

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- 空表有序。 -/
theorem Sorted.nil : Sorted G ([] : List E) :=
  fun as a bs h _ => absurd h (by simp)

/-- 有序表的表头不重于尾部。 -/
theorem Sorted.head_le {a : E} {l : List E} (h : Sorted G (a :: l)) :
    ∀ b ∈ l, G.weight a ≤ G.weight b :=
  fun b hb => h [] a l rfl b hb

/-- 去头仍有序。 -/
theorem Sorted.tail {a : E} {l : List E} (h : Sorted G (a :: l)) : Sorted G l := by
  intro as x bs hsplit b hb
  exact h (a :: as) x bs (by rw [List.cons_append, hsplit]) b hb

/-- **有序表可拼接**：两张有序表，且第一张的每条都不重于第二张的每条时，拼接仍有序。 -/
theorem Sorted.append {l₁ l₂ : List E} (h₁ : Sorted G l₁) (h₂ : Sorted G l₂)
    (hx : ∀ a ∈ l₁, ∀ b ∈ l₂, G.weight a ≤ G.weight b) : Sorted G (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a l₁' ih =>
      have hmin : ∀ b ∈ l₁' ++ l₂, G.weight a ≤ G.weight b := by
        intro b hb
        rcases List.mem_append.mp hb with hb1 | hb2
        · exact Sorted.head_le h₁ b hb1
        · exact hx a List.mem_cons_self b hb2
      have hrec : Sorted G (l₁' ++ l₂) :=
        ih (Sorted.tail h₁)
          (fun a' ha' b hb => hx a' (List.mem_cons_of_mem a ha') b hb)
      exact Sorted.cons a (l₁' ++ l₂) hrec hmin

/-- **逐轮拼接有序**：各轮有序、轮次间权重分带（`i < j` 逐对不增）⟹ 前 `k` 轮拼接有序。 -/
theorem Sorted.flatMap_range (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b) :
    ∀ k, Sorted G ((List.range k).flatMap sc) := by
  intro k
  induction k with
  | zero => simpa using Sorted.nil
  | succ k ih =>
      have hfm : (List.range (k + 1)).flatMap sc = (List.range k).flatMap sc ++ sc k := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      rw [hfm]
      refine Sorted.append ih (hround k) ?_
      intro a ha b hb
      obtain ⟨i, hi, hai⟩ := List.mem_flatMap.mp ha
      exact hband i k (List.mem_range.mp hi) a hai b hb

/-- **分带扫描的 `preF` 是所扫边集的 MSF**：第 176 批的 `preF_eq_K_flat` + 第 177 批 `isMSFOf_K`。 -/
theorem isMSFOf_preF_sorted (sc : ℕ → List E) (hround : ∀ k, Sorted G (sc k))
    (hband : ∀ i j, i < j → ∀ a ∈ sc i, ∀ b ∈ sc j, G.weight a ≤ G.weight b) (k : ℕ) :
    IsMSFOf G (scannedUpTo sc k) (preF (G := G) sc k) := by
  rw [preF_eq_K_flat]
  show IsMSFOf G (((List.range k).flatMap sc).toFinset)
    (K G ((List.range k).flatMap sc) ∅)
  exact isMSFOf_K _ (Sorted.flatMap_range sc hround hband k)

/-- **单轮特例**：一张排序列表首轮扫完后的 `preF` 是其边集的 MSF。 -/
theorem isMSFOf_preF_single (l : List E) (hl : Sorted G l) :
    IsMSFOf G l.toFinset (preF (G := G) (fun k => if k = 0 then l else []) 1) := by
  have hround : ∀ k, Sorted G ((fun k => if k = 0 then l else []) k) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simpa using hl
    · change Sorted G (if k = 0 then l else [])
      split
      · rename_i h; exact absurd h hk
      · exact Sorted.nil
  have hband : ∀ i j, i < j → ∀ a ∈ (fun k => if k = 0 then l else []) i,
      ∀ b ∈ (fun k => if k = 0 then l else []) j, G.weight a ≤ G.weight b := by
    intro i j hij a ha b hb
    have hj : j ≠ 0 := by omega
    simp [hj] at hb
  have hs : scannedUpTo (fun k => if k = 0 then l else []) 1 = l.toFinset := by
    simp [scannedUpTo]
  exact hs ▸ isMSFOf_preF_sorted (fun k => if k = 0 then l else []) hround hband 1

/-- **运行例 `G4` 的排序表**：`[0,1,2]` 按权 `1,1,2` 有序。 -/
theorem sorted_G4_012 : Sorted G4 [0, 1, 2] := by
  refine Sorted.cons 0 [1, 2] ?_ ?_
  · refine Sorted.cons 1 [2] ?_ ?_
    · refine Sorted.cons 2 [] Sorted.nil ?_
      intro b hb
      exact absurd hb (by simp)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · simp [G4_w1, G4_w2]
      · exact absurd hb' (by simp)
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · simp [G4_w0, G4_w1]
    · rcases List.mem_cons.mp hb' with rfl | hb''
      · simp [G4_w0, G4_w2]
      · exact absurd hb'' (by simp)

/-- **运行例 `G4`**：单轮扫完 `[0,1,2]`，`preF` 是全边集的 MSF。 -/
theorem demo_G4_preF_single :
    IsMSFOf G4 (Finset.univ : Finset (Fin 3))
      (preF (G := G4) (fun k => if k = 0 then [0, 1, 2] else []) 1) := by
  have h := isMSFOf_preF_single (G := G4) [0, 1, 2] sorted_G4_012
  have hu : ([0, 1, 2] : List (Fin 3)).toFinset = (Finset.univ : Finset (Fin 3)) := by
    decide
  rw [hu] at h
  exact h

end DLMST