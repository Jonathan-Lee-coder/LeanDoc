import DLMST.SpokeHistory

/-!
# 第三百五十一批：驱动历史的偏好保真与块内冻结

两件事把第 350 批的轮首/表值对账接到 §3.3 的动作层：

* **保真**：当第 `(b,i)` 轮的**轮首**辐条（`spokeAtStart`，按 `forestUpTo D (b,i)` 取）在调用
  结束时仍不在 `F` 里时，表值等于轮首值（第 350 批），于是驱动历史记录的动作 `history.pref`
  逐字等于论文第 `i` 轮的规则 `actOf (轮首辐条) (轮首森林)`。这把「模型动作 = 论文动作」从
  口头约定变成等式 `pref_eq_prefStart`，并由它搬运 `badFor`／`goodFor`。
* **冻结**：驱动历史的辐条表只经由批次 `R.B b i` 读树，所以**批次在块内不变**就足以让
  `history.spoke b ·` 在块内恒定（这里用 `b` 本身作为参照轮号，从而不需要 `0 : Fin t` 的
  `NeZero` 实例）。于是 `History.monoRow_of_grow`（§3.3 的 `PPPPFFF`）对驱动历史无条件成立，
  前提只剩「每块批次不变」——正是论文调度要保证的那一条。

**边界（诚实）**：本批只做序/动作层；数据结构代价（B2）、§3.6 的调度选择、几何产出与
`hproj` 一般分支、`σ : V → Option E` 历史、均摊、Lemma 3.7 过程侧不改。义务 4 按指示不做。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ} [Nonempty E]

/-! ## 1. 论文第 `i` 轮的动作：轮首辐条 + 轮首森林 -/

/-- 论文口径的偏好向量：第 `(b,i)` 轮用**轮首**辐条与**轮首**森林。 -/
noncomputable def prefStart (R : DriverLite G P E₀ t) (e : E) : Fin t → Fin t → Pref :=
  fun b i => actOf G (fun v => spokeAtStart R b i v) (forestUpTo R.roundData (b, i)) e

/-- **保真**：轮首辐条在调用末仍未被插入时，驱动历史记录的动作就是论文轮首规则。 -/
theorem pref_eq_actOf_start (R : DriverLite G P E₀ t) (b i : Fin t) (e : E)
    (hq : 1 ≤ R.quota)
    (hne : ∀ v : V,
      (repsAt G (R.B b i) (fun x => x ∉ R.roundData.F) v).Nonempty)
    (hstay : ∀ v : V, spokeAtStart R b i v ∉ R.roundData.F) :
    R.history.pref e b i =
      actOf G (fun v => spokeAtStart R b i v) (forestUpTo R.roundData (b, i)) e := by
  have hσ : R.history.spoke b i = fun v => spokeAtStart R b i v :=
    funext fun v => spokeAtStart_eq_table_of_notMem R b i (hstay v) hq (hne v)
  show actOf G (R.history.spoke b i) (forestUpTo R.roundData (b, i)) e = _
  rw [hσ]

/-- 逐维假设下的**整体**保真：`history.pref` 与论文轮首偏好向量相同。 -/
theorem pref_eq_prefStart (R : DriverLite G P E₀ t) (hq : 1 ≤ R.quota)
    (hne : ∀ (b i : Fin t) (v : V),
      (repsAt G (R.B b i) (fun x => x ∉ R.roundData.F) v).Nonempty)
    (hstay : ∀ (b i : Fin t) (v : V), spokeAtStart R b i v ∉ R.roundData.F) (e : E) :
    R.history.pref e = prefStart R e :=
  funext fun b => funext fun i => pref_eq_actOf_start R b i e hq (hne b i) (hstay b i)

/-- 同一假设下 `badFor` 的搬运：模型说坏轮即论文坏轮。 -/
theorem badFor_iff_prefStart (R : DriverLite G P E₀ t) (hq : 1 ≤ R.quota)
    (hne : ∀ (b i : Fin t) (v : V),
      (repsAt G (R.B b i) (fun x => x ∉ R.roundData.F) v).Nonempty)
    (hstay : ∀ (b i : Fin t) (v : V), spokeAtStart R b i v ∉ R.roundData.F)
    (e : E) (p : Fin t × Fin t) :
    R.history.badFor e p ↔ bad (prefStart R e) p := by
  rw [History.badFor_def, pref_eq_prefStart R hq hne hstay e]

/-- 同一假设下 `goodFor` 的搬运。 -/
theorem goodFor_iff_prefStart (R : DriverLite G P E₀ t) (hq : 1 ≤ R.quota)
    (hne : ∀ (b i : Fin t) (v : V),
      (repsAt G (R.B b i) (fun x => x ∉ R.roundData.F) v).Nonempty)
    (hstay : ∀ (b i : Fin t) (v : V), spokeAtStart R b i v ∉ R.roundData.F)
    (e : E) (p : Fin t × Fin t) :
    R.history.goodFor e p ↔ ¬ bad (prefStart R e) p := by
  rw [History.goodFor_iff, pref_eq_prefStart R hq hne hstay e]

/-! ## 2. 块内冻结：批次不变即辐条不变 -/

/-- **块内批次不变 ⟹ 同一轮的辐条表不变**。参照轮号取 `b` 自身（它同时是块号与轮号）。 -/
theorem history_spoke_eq_of_batch_eq (R : DriverLite G P E₀ t) {b i : Fin t}
    (hB : R.B b i = R.B b b) (v : V) :
    R.history.spoke b i v = R.history.spoke b b v := by
  rw [history_spoke_eq_table, history_spoke_eq_table]
  show spokeOf (G := G) (R.B b i) (fun x => x ∉ R.roundData.F) R.quota v =
    spokeOf (G := G) (R.B b b) (fun x => x ∉ R.roundData.F) R.quota v
  rw [hB]

/-- 每块批次不变 ⟹ 每块存在冻结辐条向量。 -/
theorem exists_frozen_spoke (R : DriverLite G P E₀ t)
    (hB : ∀ (b i : Fin t), R.B b i = R.B b b) (b : Fin t) :
    ∃ σ : V → E, ∀ i : Fin t, R.history.spoke b i = σ :=
  ⟨R.history.spoke b b, fun i =>
    funext fun v => history_spoke_eq_of_batch_eq R (hB b i) v⟩

/-- **§3.3 的 `PPPPFFF` 在驱动历史上导出**：每块批次不变 ⟹ 每条边的动作行在块内单调。 -/
theorem monoRow_history (R : DriverLite G P E₀ t)
    (hB : ∀ (b i : Fin t), R.B b i = R.B b b) (b : Fin t) (e : E) :
    MonoRow (fun _ i => R.history.pref e b i) :=
  History.monoRow_of_grow R.history (R.history_consistent)
    (fun b' => exists_frozen_spoke R hB b')
    (fun _ _i _j hij => forestUpTo_grow R.roundData hij) b e

end DriverLite

end DLMST