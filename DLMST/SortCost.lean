import DLMST.Greedy
import DLMST.DriverLite

/-!
# 第三百五十四批：B2 的真排序账单——带计数的插入排序，二次上界并可喂给 Kruskal

第 353 批记的是「取最小」；若某层必须真的把批次按权排序，还需要一张账单。本批给出**可执行、
带计数**的插入排序，并证明它足够喂给 `Greedy.kruskal_correct`：

* `SortedL`：按 `G.weight` 的逐对有序（`List.Pairwise`），`sorted_of_sortedL` 把它转成 `Greedy.Sorted`
  （「每个后继都不轻于它」的形状）；
* `insW`：把一个元素插入有序表的比较计数版（每次比较计 1），
  `insW_snd_le`（≤ 表长）、`insW_fst_perm`（结果为 `a :: l` 的排列）、`insW_fst_sorted`（有序性保持）；
* `isortW`：整表的插入排序，`isortW_sorted`（有序）、`isortW_perm`（排列）、
  **`isortW_snd_two_mul_le`**：比较次数满足 `2·cost ≤ n(n+1)`（即 `cost ≤ n(n+1)/2`）；
* `sorted_of_isortW`：输出直接是 `Greedy.Sorted`，`kruskal_correct` 可消费；

**边界（诚实）**：这是**二次**排序账单（插入排序），不是可执行路线所需的 `O(m log m)`
（论文本身**不排序**：只数边权比较 + 成功测试，时间经 [PR02] 归约）；归并排序的
`n log n` 账单与「驱动层真的用它替换 `Finset.sort`」都未做。权重在 Lean 里是 `ℝ`，其比较是
经典可判定（`noncomputable`），所以这里计数的是**单位代价模型里的比较测试**，不声称内核可求值。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : WGraph V E}

/-- 权比较（`Bool`，供带计数的插入排序使用）。 -/
noncomputable def leBW (a b : E) : Bool := decide (G.weight a ≤ G.weight b)

theorem leBW_true {a b : E} : leBW (G := G) a b = true ↔ G.weight a ≤ G.weight b := by
  simp [leBW]

theorem leBW_false {a b : E} (h : leBW (G := G) a b = false) : G.weight b ≤ G.weight a := by
  have h' : ¬ G.weight a ≤ G.weight b := by
    intro hle
    rw [leBW_true.mpr hle] at h
    exact Bool.noConfusion h
  exact (le_total (G.weight a) (G.weight b)).resolve_left h'

/-- 按权逐对有序。 -/
def SortedL (l : List E) : Prop := l.Pairwise (fun a b => G.weight a ≤ G.weight b)

/-- 把 `a` 插入有序表，返回结果与比较次数。 -/
noncomputable def insW (a : E) : List E → List E × ℕ
  | [] => ([a], 0)
  | b :: bs =>
    if leBW (G := G) a b then (a :: b :: bs, 1)
    else
      let r := insW a bs
      (b :: r.1, r.2 + 1)

/-- 插入的「命中」方程。 -/
theorem insW_pos {a b : E} {bs : List E} (h : leBW (G := G) a b = true) :
    insW (G := G) a (b :: bs) = (a :: b :: bs, 1) := by
  simp [insW, h]

/-- 插入的「落底」方程。 -/
theorem insW_neg {a b : E} {bs : List E} (h : leBW (G := G) a b = false) :
    insW (G := G) a (b :: bs) =
      (b :: (insW (G := G) a bs).1, (insW (G := G) a bs).2 + 1) := by
  simp [insW, h]

/-- 插入的比较次数不超过表长。 -/
theorem insW_snd_le : ∀ (l : List E) (a : E), (insW (G := G) a l).2 ≤ l.length := by
  intro l
  induction l with
  | nil => intro a; simp [insW]
  | cons b bs ih =>
    intro a
    by_cases h : leBW (G := G) a b = true
    · rw [insW_pos h]
      simp
    · have h' : leBW (G := G) a b = false := by
        cases hb : leBW (G := G) a b <;> simp_all
      rw [insW_neg h']
      have := ih a
      simp only [List.length_cons]
      omega

/-- 插入结果是 `a :: l` 的排列。 -/
theorem insW_fst_perm : ∀ (l : List E) (a : E), (insW (G := G) a l).1.Perm (a :: l) := by
  intro l
  induction l with
  | nil => intro a; simp [insW]
  | cons b bs ih =>
    intro a
    by_cases h : leBW (G := G) a b = true
    · rw [insW_pos h]
    · have h' : leBW (G := G) a b = false := by
        cases hb : leBW (G := G) a b <;> simp_all
      rw [insW_neg h']
      exact List.Perm.trans (List.Perm.cons b (ih a)) (List.Perm.swap a b bs)

/-- 有序性在插入下保持。 -/
theorem insW_fst_sorted : ∀ (l : List E) (a : E),
    SortedL (G := G) l → SortedL (G := G) (insW (G := G) a l).1 := by
  intro l
  induction l with
  | nil =>
    intro a _
    simp [insW, SortedL]
  | cons b bs ih =>
    intro a h
    have hb_le : ∀ x ∈ bs, G.weight b ≤ G.weight x := (List.pairwise_cons.mp h).1
    have hbs : SortedL (G := G) bs := (List.pairwise_cons.mp h).2
    by_cases hle : leBW (G := G) a b = true
    · rw [insW_pos hle]
      have hwab : G.weight a ≤ G.weight b := leBW_true.mp hle
      exact List.pairwise_cons.mpr ⟨fun x hx =>
        match List.mem_cons.mp hx with
        | Or.inl hxb => hxb ▸ hwab
        | Or.inr hxbs => le_trans hwab (hb_le x hxbs), h⟩
    · have hfalse : leBW (G := G) a b = false := by
        cases hb : leBW (G := G) a b <;> simp_all
      rw [insW_neg hfalse]
      have hwba : G.weight b ≤ G.weight a := leBW_false hfalse
      refine List.pairwise_cons.mpr ⟨?_, ih a hbs⟩
      intro x hx
      have hx' : x = a ∨ x ∈ bs := by
        have := (insW_fst_perm (G := G) bs a).mem_iff.mp hx
        simpa only [List.mem_cons] using this
      rcases hx' with hxa | hxbs
      · exact hxa ▸ hwba
      · exact hb_le x hxbs

/-- 整表的插入排序，返回结果与比较次数。 -/
noncomputable def isortW : List E → List E × ℕ
  | [] => ([], 0)
  | a :: as =>
    let r := isortW as
    let s := insW (G := G) a r.1
    (s.1, r.2 + s.2)

/-- 插入排序的结果有序。 -/
theorem isortW_sorted (l : List E) : SortedL (G := G) (isortW (G := G) l).1 := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    show SortedL (G := G) (insW (G := G) a (isortW (G := G) as).1).1
    exact insW_fst_sorted _ a ih

/-- 插入排序的结果是原表的排列。 -/
theorem isortW_perm (l : List E) : (isortW (G := G) l).1.Perm l := by
  induction l with
  | nil => exact List.Perm.refl []
  | cons a as ih =>
    show (insW (G := G) a (isortW (G := G) as).1).1.Perm (a :: as)
    exact List.Perm.trans (insW_fst_perm _ a) (List.Perm.cons a ih)

/-- **二次上界**：`2·比较次数 ≤ n(n+1)`。 -/
theorem isortW_snd_two_mul_le (l : List E) :
    2 * (isortW (G := G) l).2 ≤ l.length * (l.length + 1) := by
  induction l with
  | nil => simp [isortW]
  | cons a as ih =>
    have hlen : (isortW (G := G) as).1.length = as.length := (isortW_perm as).length_eq
    have hins : (insW (G := G) a (isortW (G := G) as).1).2 ≤ as.length := by
      have := insW_snd_le (G := G) (isortW (G := G) as).1 a
      rw [hlen] at this
      exact this
    show 2 * ((isortW (G := G) as).2 + (insW (G := G) a (isortW (G := G) as).1).2)
      ≤ (as.length + 1) * (as.length + 1 + 1)
    nlinarith

/-- `SortedL` 转成 Kruskal 消费的 `Greedy.Sorted` 形状。 -/
theorem sorted_of_sortedL (l : List E) (h : SortedL (G := G) l) : Sorted G l := by
  intro as a bs hl b hb
  subst hl
  obtain ⟨_, h2, _⟩ := List.pairwise_append.mp h
  exact (List.pairwise_cons.mp h2).1 b hb

/-- **排序输出直接可用**：`isortW` 的结果满足 `kruskal_correct` 的 `Sorted` 前提。 -/
theorem sorted_of_isortW (l : List E) : Sorted G (isortW (G := G) l).1 :=
  sorted_of_sortedL _ (isortW_sorted l)

end DLMST