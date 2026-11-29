import DLMST.ProbPaperK

/-!
# 第 272 批：好元组的像集就是分离集——概率路线的 `claim312`

`claim312` 的证明内部有一条直白推论：若 `k` 元组 `s` 不是坏元组，则任何一对「在 `s` 的像上
一致」的候选向量必不差得太多——因为坏元组的定义正是「某个差得太多的一对在整条元组上一致」。
本批把这条推论抽出并接到概率层：

* `sample_separates`：`¬ Bad A q k s` ⟹ 在整条元组上一致的一对，差异 ≤ `q`；
* `image_separates`：`S := s` 的像集时 `|S| ≤ k` 且 `S` 分离 `A`；
* `claim312_via_probability`：用 `exists_good_sample_of_paperK` + `image_separates` 重推
  `claim312` 的结论（同一 `paperK t |A|`），与 `claim312` 的计数路线相互印证；
* `claim312_good_tuple_separates`：把「好元组」与「分离集」打成一条：同一个 `s` 两者兼得。

**诚实边界**：与 `claim312` 相同——`paperK t |A|` 是否为 `O(t√(mn))` 取决于 Lemma 3.10
（义务 3，未写）；本批只增加一条独立的推导路径。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty α]

/-- **好元组即分离**：若 `s` 不在坏元组集合里，则在 `s` 的每个坐标上一致的一对候选向量，
差异坐标数 ≤ `q`。 -/
theorem sample_separates (A : Finset (α → β)) {q k : ℕ} {s : Fin k → α}
    (hs : ¬ Bad A q k s) :
    ∀ a ∈ A, ∀ b ∈ A, (∀ i, a (s i) = b (s i)) →
      (Finset.univ.filter (fun x => a x ≠ b x)).card ≤ q := by
  intro a ha b hb hag
  by_contra hcon
  exact hs ⟨a, ha, b, hb, Nat.lt_of_not_le hcon, hag⟩

/-- **像集分离**：好元组 `s` 的像集 `S` 满足 `|S| ≤ k` 且分离 `A`。 -/
theorem image_separates (A : Finset (α → β)) {q k : ℕ} {s : Fin k → α}
    (hs : ¬ Bad A q k s) :
    (Finset.image s Finset.univ).card ≤ k ∧
    ∀ a ∈ A, ∀ b ∈ A, (∀ x ∈ Finset.image s Finset.univ, a x = b x) →
      (Finset.univ.filter (fun x => a x ≠ b x)).card ≤ q := by
  refine ⟨?_, ?_⟩
  · simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := s)
  · intro a ha b hb hag
    refine sample_separates A hs a ha b hb fun i => ?_
    exact hag (s i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- **概率路线重推 `claim312`**：同一 `paperK t |A|` 下存在分离集。 -/
theorem claim312_via_probability (A : Finset (α → β)) (hA : A.Nonempty) (t q : ℕ)
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t) :
    ∃ S : Finset α, S.card ≤ paperK t A.card ∧
      ∀ a ∈ A, ∀ b ∈ A, (∀ x ∈ S, a x = b x) →
        (Finset.univ.filter (fun x => a x ≠ b x)).card ≤ q := by
  obtain ⟨s, hs⟩ := exists_good_sample_of_paperK A hA ht hq
  obtain ⟨hcard, hsep⟩ := image_separates A hs
  exact ⟨_, hcard, hsep⟩

/-- **同一个好元组既避开坏事件又是分离集**。 -/
theorem claim312_good_tuple_separates (A : Finset (α → β)) (hA : A.Nonempty) (t q : ℕ)
    (ht : 2 ≤ t) (hq : q = Fintype.card α / t) :
    ∃ s : Fin (paperK t A.card) → α, ¬ Bad A q (paperK t A.card) s ∧
      (Finset.image s Finset.univ).card ≤ paperK t A.card ∧
      ∀ a ∈ A, ∀ b ∈ A, (∀ x ∈ Finset.image s Finset.univ, a x = b x) →
        (Finset.univ.filter (fun x => a x ≠ b x)).card ≤ q := by
  obtain ⟨s, hs⟩ := exists_good_sample_of_paperK A hA ht hq
  obtain ⟨hcard, hsep⟩ := image_separates A hs
  exact ⟨s, hs, hcard, hsep⟩

end DLMST