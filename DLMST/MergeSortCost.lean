import DLMST.SortCost

/-!
# 第三百五十六批：归并排序的 `n log n` 比较账单

第三百五十四／五十五批的排序账单是**二次**的（插入排序）。本批补上「可执行 Kruskal」路线
真正需要的账单形状（**论文本身不排序**——只数比较，靠 exact MSF 子调用与 §3.6 递推）：
**归并排序**，比较数满足 `cost(l) ≤ d·|l|`（只要 `|l| ≤ 2^d`）。

* `mergeW`：两个有序表的比较计数归并（每次比较计 1）：`mergeW_pos`／`mergeW_neg`（方程）、
  `mergeW_perm`、`mergeW_snd_le`（`cost ≤ |l₁|+|l₂|`）、`mergeW_sorted`；
* `msortW`：取半（`take`／`drop`）递归归并，`termination_by l.length`；
* `msortW_sorted`：输出 `SortedL`；`msortW_perm`：输出是原表的排列；
* **`msortW_snd_le_pow`**：`|l| ≤ 2^d ⟹ cost ≤ d·|l|`——取 `d = ⌈log₂ m⌉` 即 `O(m log m)` 的账单。

**边界（诚实）**：这是比较计数（单位代价模型），不是机器级 RAM 模型；与驱动层 `scanOfSlot` 的
替换、以及把 `n log n` 与 §3.5 的误差预算拼在一起尚未做（`scanWFin` 目前用的仍是插入排序），
第 355 批的扫描账单可直接换用本批的 `msortW`（接口同为「有序 + 排列」）。权重仍是 `ℝ`，
比较是经典判定（`noncomputable`）。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## Merge -/

/-- 比较计数归并：合并两个有序表，每次权比较计 1。 -/
noncomputable def mergeW : List E → List E → List E × ℕ
  | [], l => (l, 0)
  | l, [] => (l, 0)
  | a :: as, b :: bs =>
    if leBW (G := G) a b then
      let r := mergeW as (b :: bs)
      (a :: r.1, r.2 + 1)
    else
      let r := mergeW (a :: as) bs
      (b :: r.1, r.2 + 1)
termination_by l₁ l₂ => l₁.length + l₂.length

/-- 归并的「取左」方程。 -/
theorem mergeW_pos {a : E} {as : List E} {b : E} {bs : List E}
    (h : leBW (G := G) a b = true) :
    mergeW (G := G) (a :: as) (b :: bs) =
      (a :: (mergeW (G := G) as (b :: bs)).1, (mergeW (G := G) as (b :: bs)).2 + 1) := by
  rw [mergeW.eq_3 (G := G)]
  exact ite_eq_left h

/-- 归并的「取右」方程。 -/
theorem mergeW_neg {a : E} {as : List E} {b : E} {bs : List E}
    (h : ¬ leBW (G := G) a b = true) :
    mergeW (G := G) (a :: as) (b :: bs) =
      (b :: (mergeW (G := G) (a :: as) bs).1, (mergeW (G := G) (a :: as) bs).2 + 1) := by
  rw [mergeW.eq_3 (G := G)]
  exact ite_eq_right h

/-- 归并的结果是两表拼接的排列。 -/
theorem mergeW_perm : ∀ l₁ l₂ : List E,
    (mergeW (G := G) l₁ l₂).1.Perm (l₁ ++ l₂) := by
  intro l₁ l₂
  induction l₁, l₂ using mergeW.induct with
  | case1 l => rw [mergeW.eq_1 (G := G)]; exact List.Perm.refl _
  | case2 l hl => rw [mergeW.eq_2 (G := G) l hl]; simp only [List.append_nil]; exact List.Perm.refl _
  | case3 a as b bs h ih =>
    rw [mergeW_pos h]
    exact List.Perm.trans (List.Perm.cons a ih) (by simp)
  | case4 a as b bs h ih =>
    rw [mergeW_neg h]
    refine List.Perm.trans (List.Perm.cons b ih) ?_
    simpa [List.append_assoc] using
      (List.Perm.append_right bs (List.perm_append_comm (l₁ := [b]) (l₂ := a :: as)))

/-- 归并的比较数 `≤ |l₁| + |l₂|`。 -/
theorem mergeW_snd_le : ∀ l₁ l₂ : List E,
    (mergeW (G := G) l₁ l₂).2 ≤ l₁.length + l₂.length := by
  intro l₁ l₂
  induction l₁, l₂ using mergeW.induct with
  | case1 l => rw [mergeW.eq_1 (G := G)]; simp
  | case2 l hl => rw [mergeW.eq_2 (G := G) l hl]; simp
  | case3 a as b bs h ih =>
    rw [mergeW_pos h]
    simp only [List.length_cons] at ih ⊢; omega
  | case4 a as b bs h ih =>
    rw [mergeW_neg h]
    simp only [List.length_cons] at ih ⊢; omega

/-- 归并保持有序。 -/
theorem mergeW_sorted : ∀ l₁ l₂ : List E, SortedL (G := G) l₁ → SortedL (G := G) l₂ →
    SortedL (G := G) (mergeW (G := G) l₁ l₂).1 := by
  intro l₁ l₂
  induction l₁, l₂ using mergeW.induct with
  | case1 l => intro _ h2; rw [mergeW.eq_1 (G := G)]; exact h2
  | case2 l hl => intro h1 _; rw [mergeW.eq_2 (G := G) l hl]; exact h1
  | case3 a as b bs h ih =>
    intro h1 h2
    rw [mergeW_pos h]
    have hab : G.weight a ≤ G.weight b := leBW_true.mp h
    have has : SortedL (G := G) as := (List.pairwise_cons.mp h1).2
    have hale : ∀ x ∈ as, G.weight a ≤ G.weight x := (List.pairwise_cons.mp h1).1
    have hbs : SortedL (G := G) (b :: bs) := h2
    have hble : ∀ x ∈ bs, G.weight b ≤ G.weight x := (List.pairwise_cons.mp h2).1
    refine List.pairwise_cons.mpr ⟨?_, ih has hbs⟩
    intro x hx
    have hx' : x ∈ as ++ (b :: bs) := (mergeW_perm as (b :: bs)).mem_iff.mp hx
    rw [List.mem_append] at hx'
    rcases hx' with hxas | hxbb
    · exact hale x hxas
    · rcases List.mem_cons.mp hxbb with hxb | hxbs
      · exact hxb ▸ hab
      · exact le_trans hab (hble x hxbs)
  | case4 a as b bs h ih =>
    intro h1 h2
    rw [mergeW_neg h]
    have hfalse : leBW (G := G) a b = false := by
      cases hb : leBW (G := G) a b <;> simp_all
    have hba : G.weight b ≤ G.weight a := leBW_false hfalse
    have hbs : SortedL (G := G) bs := (List.pairwise_cons.mp h2).2
    have hble : ∀ x ∈ bs, G.weight b ≤ G.weight x := (List.pairwise_cons.mp h2).1
    refine List.pairwise_cons.mpr ⟨?_, ih h1 hbs⟩
    intro x hx
    have hx' : x ∈ (a :: as) ++ bs := (mergeW_perm (a :: as) bs).mem_iff.mp hx
    rw [List.mem_append] at hx'
    rcases hx' with hxaa | hxbs
    · rcases List.mem_cons.mp hxaa with hxa | hxas
      · exact hxa ▸ hba
      · exact le_trans hba ((List.pairwise_cons.mp h1).1 x hxas)
    · exact hble x hxbs

/-! ## The sort -/

include G in
/-- 归并排序：长度 ≤ 1 平凡有序；否则对半分（`take`／`drop`）各自排序后归并。 -/
noncomputable def msortW (l : List E) : List E × ℕ :=
  if l.length ≤ 1 then (l, 0)
  else
    let p₁ := l.take (l.length / 2)
    let p₂ := l.drop (l.length / 2)
    let r₁ := msortW p₁
    let r₂ := msortW p₂
    let m := mergeW (G := G) r₁.1 r₂.1
    (m.1, r₁.2 + r₂.2 + m.2)
termination_by l.length
decreasing_by
  · rw [List.length_take]; omega
  · rw [List.length_drop]; omega

/-- 长度 ≤ 1 的表按权有序。 -/
theorem sortedL_of_length_le_one {l : List E} (h : l.length ≤ 1) : SortedL (G := G) l := by
  match l with
  | [] => exact List.Pairwise.nil
  | [_] => exact List.pairwise_singleton _ _
  | _ :: _ :: _ => simp at h

/-- 对半拼接还原原表。 -/
theorem take_drop_append (l : List E) : l.take (l.length / 2) ++ l.drop (l.length / 2) = l :=
  List.take_append_drop _ _

/-- 前半长度恰为一半。 -/
theorem length_take_half (l : List E) : (l.take (l.length / 2)).length = l.length / 2 := by
  rw [List.length_take, Nat.min_eq_left (Nat.div_le_self l.length 2)]

/-- 后半长度为补。 -/
theorem length_drop_half (l : List E) : (l.drop (l.length / 2)).length = l.length - l.length / 2 := by
  have hsplit := congrArg List.length (take_drop_append l)
  rw [List.length_append, length_take_half] at hsplit
  omega

/-- 归并排序的输出有序。 -/
theorem msortW_sorted (l : List E) : SortedL (G := G) (msortW (G := G) l).1 := by
  have key : ∀ n, ∀ (l : List E), l.length = n →
      SortedL (G := G) (msortW (G := G) l).1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hn
      rw [msortW.eq_def]
      by_cases h1 : l.length ≤ 1
      · rw [ite_eq_left h1]
        exact sortedL_of_length_le_one h1
      · rw [ite_eq_right h1]
        refine mergeW_sorted _ _ ?_ ?_
        · exact ih _ (by rw [length_take_half l]; omega) (l.take (l.length / 2)) rfl
        · exact ih _ (by rw [length_drop_half l]; omega) (l.drop (l.length / 2)) rfl
  exact key l.length l rfl

/-- 归并排序的输出是原表的排列。 -/
theorem msortW_perm (l : List E) : (msortW (G := G) l).1.Perm l := by
  have key : ∀ n, ∀ (l : List E), l.length = n → (msortW (G := G) l).1.Perm l := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hn
      rw [msortW.eq_def]
      by_cases h1 : l.length ≤ 1
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]
        refine List.Perm.trans (mergeW_perm _ _) ?_
        have p1 := ih _ (by rw [length_take_half l]; omega) (l.take (l.length / 2)) rfl
        have p2 := ih _ (by rw [length_drop_half l]; omega) (l.drop (l.length / 2)) rfl
        refine List.Perm.trans (List.Perm.append p1 p2) ?_
        rw [take_drop_append]
  exact key l.length l rfl

/-- **`n log n` 账单**：若 `|l| ≤ 2^d`，归并排序的比较数 `≤ d·|l|`。 -/
theorem msortW_snd_le_pow : ∀ (d : ℕ) (l : List E), l.length ≤ 2 ^ d →
    (msortW (G := G) l).2 ≤ d * l.length := by
  have key : ∀ n, ∀ (l : List E), l.length = n → ∀ d, l.length ≤ 2 ^ d →
      (msortW (G := G) l).2 ≤ d * l.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hn d hd
      rw [msortW.eq_def]
      by_cases h1 : l.length ≤ 1
      · rw [ite_eq_left h1]
        simp
      · rw [ite_eq_right h1]
        cases d with
        | zero =>
          rw [pow_zero] at hd
          exact absurd hd h1
        | succ dp =>
          have hd' : l.length ≤ 2 ^ dp * 2 := by
            rw [pow_succ] at hd
            exact hd
          have hA : (l.take (l.length / 2)).length ≤ 2 ^ dp := by
            rw [length_take_half]
            omega
          have hB : (l.drop (l.length / 2)).length ≤ 2 ^ dp := by
            rw [length_drop_half]
            omega
          have hla : (l.take (l.length / 2)).length < n := by
            rw [length_take_half]
            omega
          have hlb : (l.drop (l.length / 2)).length < n := by
            rw [length_drop_half]
            omega
          have hab : (l.take (l.length / 2)).length + (l.drop (l.length / 2)).length
              = l.length := by
            rw [length_take_half, length_drop_half]
            omega
          have c1 := ih _ hla (l.take (l.length / 2)) rfl dp hA
          have c2 := ih _ hlb (l.drop (l.length / 2)) rfl dp hB
          have cm := mergeW_snd_le (G := G) (msortW (G := G) (l.take (l.length / 2))).1
            (msortW (G := G) (l.drop (l.length / 2))).1
          have hlen : (msortW (G := G) (l.take (l.length / 2))).1.length
              + (msortW (G := G) (l.drop (l.length / 2))).1.length = l.length := by
            rw [(msortW_perm _).length_eq, (msortW_perm _).length_eq]
            rw [← List.length_append, take_drop_append]
          show (msortW (G := G) (l.take (l.length / 2))).2
              + (msortW (G := G) (l.drop (l.length / 2))).2
              + (mergeW (G := G) (msortW (G := G) (l.take (l.length / 2))).1
                  (msortW (G := G) (l.drop (l.length / 2))).1).2
              ≤ (dp + 1) * l.length
          nlinarith [c1, c2, cm, hlen, hab]
  exact fun d l hd => key l.length l rfl d hd

end DLMST