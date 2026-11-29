/-
# 第一百七十二批：驱动历史的合法性——`LegalOn ⇒ Legal`，Lemma 3.10/Claim 3.12 的家族（DriverLegal）

第 171 批把 Claim 3.12 与 Lemma 3.10 接成「合法历史族上的显式界」，但留了一句诚实口径：
「实际调度产生的历史落在 `Legal` 内」未证。本批把它补上：

* `legalOn_legal` — 实例口径的合法历史（`LegalOn`：辐条取自 `E₀` 且关联、森林 ⊆ `E₀` 且 ≤ `|P|−1` 条）
  蕴含 `HistoryCount.Legal`（辐条 `e₀` 或关联、森林 ≤ `|V|−1` 条）；
* `driver_legal` — 由第一百一十五批的 `DriverCall.history_legalOn` 直接得到：批次 ⊆ `E₀` 的驱动调用，
  其历史是 `Legal`；
* `claim312_driverHistories` — 单个驱动调用的历史族（单元素）满足第 171 批的抽样界；
* `claim312_driverFamily` — 更宽的家族口径：凡族中每条历史都是某个（批次 ⊆ `E₀` 的）驱动调用诱导的，
  整族都满足第 171 批的抽样界（`|S| ≤ 2t(⌈L⌉+1)`，差异坐标 ≤ `|α|/t`）。

诚实口径：这只把「历史在计数域内」从前提变成定理；「每一条这样的历史都可由**实际运行的调度**产生」
（§3.4 过程侧）仍不在本批 —— 驱动调用的其余字段（`hsupply` 等）由建模者给，B1/B2 不变。
-/
import DLMST.SamplingCount
import DLMST.DriverEvidence

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-- **实例口径的合法历史是计数域里的历史**：`LegalOn ⟹ Legal`。 -/
theorem legalOn_legal {P : Finset V} {E₀ : Finset E} {e₀ : E} {H : History V E t}
    (h : LegalOn (G := G) P E₀ e₀ H) : Legal (G := G) e₀ (Fintype.card V) H := by
  obtain ⟨hcon, hsp, hfo⟩ := h
  refine ⟨hcon, ?_, ?_⟩
  · intro b i v
    rcases hsp b i v with h | ⟨_, hinc⟩
    · exact Or.inl h
    · exact Or.inr hinc
  · intro b i
    exact (hfo b i).2.trans (Nat.sub_le_sub_right (Finset.card_le_univ P) 1)

/-- **驱动调用的历史是 `Legal`**（批次 ⊆ `E₀`、实例非空）。 -/
theorem driver_legal [Nonempty E] {P : Finset V} {E₀ : Finset E}
    (R : DriverCall G P E₀ t) (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card) :
    Legal (G := G) e₀ (Fintype.card V) R.history :=
  legalOn_legal (DriverCall.history_legalOn R e₀ hB hP0)

/-- **单个驱动调用的抽样界**：其历史族是 `Legal`，故第 171 批的界适用。 -/
theorem claim312_driverHistories [Nonempty E] {P : Finset V} {E₀ : Finset E}
    (R : DriverCall G P E₀ t) (e₀ : E) (hB : ∀ i j, R.B i j ⊆ E₀) (hP0 : 0 < P.card)
    (ht : 2 ≤ t) (q : ℕ) (hq : q = Fintype.card (E × Fin t × Fin t) / t) :
    ∃ S : Finset (E × Fin t × Fin t),
      S.card ≤ 2 * t * (Nat.ceil (historyLogBound V E t) + 1) ∧
      ∀ a ∈ ({R.history} : Finset (History V E t)).image prefVec,
        ∀ b ∈ ({R.history} : Finset (History V E t)).image prefVec,
          (∀ x ∈ S, a x = b x) →
            (Finset.univ.filter (fun x => a x ≠ b x)).card ≤ q := by
  refine claim312_histories (G := G) e₀ {R.history} ?_ (by simp) ht q hq
  intro H hH
  rw [Finset.mem_singleton] at hH
  subst hH
  exact driver_legal R e₀ hB hP0

/-- **驱动诱导的历史族**：族中每条历史都来自某个（批次 ⊆ `E₀` 的）驱动调用时，整族满足第 171 批的
抽样界。 -/
theorem claim312_driverFamily [Nonempty E] (Ds : Finset (History V E t)) (e₀ : E)
    (hw : ∀ H ∈ Ds, ∃ (P : Finset V) (E₀ : Finset E) (R : DriverCall G P E₀ t),
      R.history = H ∧ (∀ i j, R.B i j ⊆ E₀) ∧ 0 < P.card)
    (hpos : 0 < Ds.card) (ht : 2 ≤ t) (q : ℕ)
    (hq : q = Fintype.card (E × Fin t × Fin t) / t) :
    ∃ S : Finset (E × Fin t × Fin t),
      S.card ≤ 2 * t * (Nat.ceil (historyLogBound V E t) + 1) ∧
      ∀ a ∈ Ds.image prefVec, ∀ b ∈ Ds.image prefVec, (∀ x ∈ S, a x = b x) →
        (Finset.univ.filter (fun x => a x ≠ b x)).card ≤ q := by
  refine claim312_histories (G := G) e₀ Ds ?_ hpos ht q hq
  intro H hH
  obtain ⟨P, E₀, R, rfl, hB, hP0⟩ := hw H hH
  exact driver_legal R e₀ hB hP0

end DLMST