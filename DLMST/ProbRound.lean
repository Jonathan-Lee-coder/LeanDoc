import DLMST.ProbHistory
import DLMST.GeometricHistory

/-!
# 第二百七十四批：论文逐轮的 `O(t√(mn))` 样本量（ProbRound）

第 273 批（`ProbHistory`）把 Lemma 3.10 的**整体历史计数** `log|H| ≤ t²(2√(2mn)+4√(m(n−1)))`
接入概率层，得到 `k = paperKOfLog t L = O(t³√(mn))`。论文的 `|S*| = O(t√(mn))` 用的是
Lemma 3.10 的**第三因子逐轮版**：一轮的候选偏好向量族 `A_r` 只依赖该轮的辐条与森林，行数界为

  `log |A_r| ≤ 4√(2n·m_r)`（`m_r = #{e // slot e = r}`），

已由 `GeometricHistory.log_geomFamily_le` 机检（`geomFamily_card_le` 是 `C(|ground|+m_r−1, m_r)`）。
本批把这一逐轮界送进第 273 批的对数界层：

* `roundLogBound n m := 4√(2nm)`（非负）；
* `log_card_geomFamily_le`：`log |geomFamily H slot eN r| ≤ roundLogBound n m_r`；
* `exists_good_sample_of_round`：`A := geomFamily H slot eN r`、`α := {e // slot e = r}` 时，
  `k := paperKOfLog t (roundLogBound n m_r)` 处有好样本；
* `claim312_round`：同一 `k` 上，好样本与分离集并存；
* `roundK_le_real`：`k ≤ 2t(8√(2n·m_r) + 4)`，即论文的逐轮 `O(t√(mn))`，常数显式。

**诚实边界**：`geomFamily` 的成员资格由一致历史 + 每轮森林 + 「森林无边是辐条」给出
（`geomFamily_nonempty`）；`m_r > 0` 是样本空间非空的条件。历史是否由实际调度产生仍是 §3.4
过程侧（B1/B2 不变）。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-- 一轮的对数界：`4√(2nm)`（`n` 为顶点数上界，`m` 为该轮边数）。 -/
noncomputable def roundLogBound (n m : ℕ) : ℝ := 4 * Real.sqrt ((2 * n : ℝ) * (m : ℝ))

theorem roundLogBound_nonneg (n m : ℕ) : 0 ≤ roundLogBound n m := by
  unfold roundLogBound
  positivity

/-- **Lemma 3.10 第三因子（逐轮）进入对数界层**：`log |A_r| ≤ roundLogBound n m_r`。 -/
theorem log_card_geomFamily_le {n : ℕ} (H : History V E t) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (H.spoke b i) (H.forest b i) ≃
      Fin (Fintype.card (Ground G (H.spoke b i) (H.forest b i))))
    (r : Fin t × Fin t) (hF : IsForest G (H.forest r.1 r.2)) (hV : Fintype.card V ≤ n) :
    Real.log ((geomFamily (G := G) H slot eN r).card : ℝ) ≤
      roundLogBound n (Fintype.card {e : E // slot e = r}) := by
  unfold roundLogBound
  exact log_geomFamily_le (G := G) H slot eN r hF hV

/-- **逐轮好样本存在性**：`k = paperKOfLog t (roundLogBound n m_r)`。 -/
theorem exists_good_sample_of_round {n : ℕ} (H : History V E t) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (H.spoke b i) (H.forest b i) ≃
      Fin (Fintype.card (Ground G (H.spoke b i) (H.forest b i))))
    (r : Fin t × Fin t) (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g)
    (hV : Fintype.card V ≤ n) (hm : 0 < Fintype.card {e : E // slot e = r}) (ht : 2 ≤ t) :
    ∃ s : Fin (paperKOfLog t
        (roundLogBound n (Fintype.card {e : E // slot e = r}))) → {e : E // slot e = r},
      ¬ Bad (geomFamily (G := G) H slot eN r)
        (Fintype.card {e : E // slot e = r} / t)
        (paperKOfLog t (roundLogBound n (Fintype.card {e : E // slot e = r}))) s := by
  haveI : Nonempty {e : E // slot e = r} := Fintype.card_pos_iff.mp hm
  have hA : (geomFamily (G := G) H slot eN r).Nonempty :=
    geomFamily_nonempty (G := G) H hcons hF hFsp slot eN r
  exact exists_good_sample_of_paperKOfLog (geomFamily (G := G) H slot eN r) hA ht rfl
    (log_card_geomFamily_le H slot eN r (hF r.1 r.2) hV)

/-- **Claim 3.12 逐轮版**：同一 `k` 上，好样本与分离集并存。 -/
theorem claim312_round {n : ℕ} (H : History V E t) (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), Ground G (H.spoke b i) (H.forest b i) ≃
      Fin (Fintype.card (Ground G (H.spoke b i) (H.forest b i))))
    (r : Fin t × Fin t) (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : ∀ (b i : Fin t) (g : E), g ∈ H.forest b i → ¬ IsSpoke (H.spoke b i) g)
    (hV : Fintype.card V ≤ n) (hm : 0 < Fintype.card {e : E // slot e = r}) (ht : 2 ≤ t) :
    (∃ s : Fin (paperKOfLog t
        (roundLogBound n (Fintype.card {e : E // slot e = r}))) → {e : E // slot e = r},
      ¬ Bad (geomFamily (G := G) H slot eN r)
        (Fintype.card {e : E // slot e = r} / t)
        (paperKOfLog t (roundLogBound n (Fintype.card {e : E // slot e = r}))) s) ∧
    (∃ S : Finset {e : E // slot e = r},
      S.card ≤ paperKOfLog t (roundLogBound n (Fintype.card {e : E // slot e = r})) ∧
      ∀ a ∈ geomFamily (G := G) H slot eN r, ∀ b ∈ geomFamily (G := G) H slot eN r,
        (∀ x ∈ S, a x = b x) →
          (Finset.univ.filter (fun x => a x ≠ b x)).card ≤
            Fintype.card {e : E // slot e = r} / t) := by
  haveI : Nonempty {e : E // slot e = r} := Fintype.card_pos_iff.mp hm
  have hA : (geomFamily (G := G) H slot eN r).Nonempty :=
    geomFamily_nonempty (G := G) H hcons hF hFsp slot eN r
  exact claim312_of_paperKOfLog (geomFamily (G := G) H slot eN r) hA t
    (Fintype.card {e : E // slot e = r} / t) ht rfl
    (roundLogBound_nonneg n (Fintype.card {e : E // slot e = r}))
    (log_card_geomFamily_le H slot eN r (hF r.1 r.2) hV)

/-- **逐轮实数界**：`k ≤ 2t(8√(2n·m_r) + 4)`，即论文的 `O(t√(mn))`。 -/
theorem roundK_le_real (t n m : ℕ) :
    (paperKOfLog t (roundLogBound n m) : ℝ) ≤
      2 * (t : ℝ) * (8 * Real.sqrt ((2 * n : ℝ) * (m : ℝ)) + 4) := by
  calc (paperKOfLog t (roundLogBound n m) : ℝ)
      ≤ 2 * (t : ℝ) * (2 * roundLogBound n m + 4) :=
        paperKOfLog_le_real (roundLogBound_nonneg n m)
    _ = 2 * (t : ℝ) * (8 * Real.sqrt ((2 * n : ℝ) * (m : ℝ)) + 4) := by
        unfold roundLogBound
        ring

end DLMST