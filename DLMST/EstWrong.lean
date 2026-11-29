import DLMST.EstRound

/-!
# 第 276 批：全局估计的拼装与误估集的分轮分解

第 275 批（`EstRound`）在**单轮**上闭合了 §3.5 的语义步：存在分离集 `S`（`|S| ≤ paperKOfLog t (roundLogBound n m_r)`），
凡是与真值在 `S` 上一致的候选估计，在该轮上误估的边数不超过 `m_r / t`。本批把逐轮的估计**拼成全局估计**，
并把全局误估集**精确分解**成逐轮的误估集——这是把 `claim312_round` 接到 `Section36.error_count_le`
的 `err2 ≤ m / t` 的桥。

* `estOf slot c`：逐轮选定 `c r : {e // slot e = r} → Pref` 后，边 `e` 取轮 `slot e` 的估计在该轮限制下的值；
* `estOf_subtype`：在轮 `r` 上，`estOf slot c` 在纤维 `{e // slot e = r}` 上的限制就是 `c r`（定义展开 + 等式消去）；
* `misSet`：全局误估集 `{e | estOf slot c e ≠ H.pref e (slot e).1 (slot e).2}`；
* `misCount`：逐轮误估数之和 `Σ_r #{e ∈ 轮 r | c r e ≠ 真值}`；
* **`misSet_card_eq_misCount`**：`|misSet| = misCount`——用 `Finset.card_eq_sum_card_fiberwise` 按 `slot`
  分纤维求和，再对每个纤维用 `Finset.card_bij` 把子类型计数与边集计数对应（`Subtype.val` / `⟨e, ·⟩` 互逆）。

**诚实边界**：本批只有组合分解，尚不含任何估计；`misCount ≤ m/t` 需要第 277 批（逐轮上界求和）与
第 278 批（`Σ m_r = |E|`，即 `sum_roundEdges_card`）。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {t : ℕ}

/-- **全局估计的拼装**：逐轮选定 `c r` 后，边 `e` 的估计值取轮 `slot e` 上 `c` 在该轮纤维上的值。 -/
def estOf (slot : E → Fin t × Fin t)
    (c : ∀ r : Fin t × Fin t, {e : E // slot e = r} → Pref) : E → Pref :=
  fun e => c (slot e) ⟨e, rfl⟩

/-- 在轮 `r` 的纤维上，全局估计 `estOf slot c` 的限制就是该轮选定的 `c r`。 -/
theorem estOf_subtype (slot : E → Fin t × Fin t)
    (c : ∀ r : Fin t × Fin t, {e : E // slot e = r} → Pref)
    (r : Fin t × Fin t) (x : {e : E // slot e = r}) :
    estOf slot c x.1 = c r x := by
  obtain ⟨e, h⟩ := x
  cases h
  rfl

/-- **全局误估集**：估计与真值在该边所在轮上不一致的边。 -/
noncomputable def misSet (H : History V E t) (slot : E → Fin t × Fin t)
    (c : ∀ r : Fin t × Fin t, {e : E // slot e = r} → Pref) : Finset E :=
  Finset.univ.filter (fun e => estOf slot c e ≠ H.pref e (slot e).1 (slot e).2)

/-- **逐轮误估数之和**：每轮纤维上 `c r` 与真值不一致的边数。 -/
noncomputable def misCount (H : History V E t) (slot : E → Fin t × Fin t)
    (c : ∀ r : Fin t × Fin t, {e : E // slot e = r} → Pref) : ℕ :=
  ∑ r : Fin t × Fin t,
    ((Finset.univ : Finset {e : E // slot e = r}).filter
      (fun x => c r x ≠ H.pref x.1 r.1 r.2)).card

/-- **误估集的分轮分解**：`|misSet| = misCount`——全局误估数恰是逐轮误估数之和。 -/
theorem misSet_card_eq_misCount (H : History V E t) (slot : E → Fin t × Fin t)
    (c : ∀ r : Fin t × Fin t, {e : E // slot e = r} → Pref) :
    (misSet H slot c).card = misCount H slot c := by
  classical
  unfold misSet misCount
  rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter
      (fun e => estOf slot c e ≠ H.pref e (slot e).1 (slot e).2))
    (t := (Finset.univ : Finset (Fin t × Fin t))) (f := slot) (fun e _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine (Finset.card_bij'
    (fun (x : {e : E // slot e = r}) (_ : x ∈ (Finset.univ : Finset {e : E // slot e = r}).filter
      (fun x => c r x ≠ H.pref x.1 r.1 r.2)) => x.1)
    (fun (e : E) (he : e ∈ (Finset.univ.filter
        (fun e => estOf slot c e ≠ H.pref e (slot e).1 (slot e).2)).filter
        (fun e => slot e = r)) => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_).symm
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, x.2⟩
    rw [estOf_subtype slot c r x, x.2]
    exact hx'
  · intro e he
    have hw := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    have hsr : slot e = r := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← estOf_subtype slot c r ⟨e, hsr⟩]
    rw [hsr] at hw
    exact hw
  · intro x hx
    exact Subtype.ext rfl
  · intro e he
    rfl

end DLMST