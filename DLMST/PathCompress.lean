import DLMST.FindCost

/-!
# 第三百六十六批：B2 的路径压缩（单点）——根保持、无环保持、二次查找 2 步（PathCompress）

第 321 批的缺口是「路径压缩及其分摊」。本批先做**单点压缩**的语义层（不是整个路径、也不做
分摊分析）：

* `compress U x`：把 `x` 的父指针直接指向 `findC x`（根），秩不变；`step_le` 由秩严格下降
  （`anc_rank_lt` + 首个不动点）重新证出——`compress` 对**任意** `UF`（不需无环）都有定义；
* `compress_par_self`／`compress_par_of_ne`：压缩只改 `x` 一处；
* **`compress_findC_eq`**：无环时压缩**保持所有查询结果**（`(compress U x).findC y = U.findC y`）；
* **`compress_acyclic`**：无环保持；
* **`compress_find_work`**：压缩后对 `x` 的查找至多 **2** 次测试；
* `U3` 实例：`compress 0` 后 `par 0 = 2`、`findCW 0 = (2, 2)`、`findC 1` 不变。

配套的通用引理：`anc_of_fix`、`fix_unique`（同一出发点的两个不动点相同）、
`findNat_eq_anc_first`（查找沿父链停**在第一个**不动点）、`findNat_eq_of_anc_fix`
（有不动点即可提前算完）、`anc_ne_of_no_fix_rank`（无不动点段祖先互异，只用 `step_le`）。

**边界（诚实）**：只压缩 `x` 一点，不是整条路径；**分摊分析（逆 Ackermann）未做**——
重复压缩下的总代价仍未证；仍是抽象 `UF` 模型（无 RAM 计时）；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

set_option linter.unusedSectionVars false

namespace UF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 不动点之后的父链原地不动。 -/
theorem anc_of_fix (U : UF V) {z : V} (hz : U.par z = z) :
    ∀ t : ℕ, U.anc t z = z := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [anc_succ, ih, hz]

/-- 同一出发点的两条父链若都停在不动点，则不动点相同。 -/
theorem fix_unique (U : UF V) {y z₁ z₂ : V} {k j : ℕ}
    (h₁ : U.anc k y = z₁) (f₁ : U.par z₁ = z₁)
    (h₂ : U.anc j y = z₂) (f₂ : U.par z₂ = z₂) : z₁ = z₂ := by
  rcases Nat.le_total k j with hkj | hjk
  · have hj : U.anc j y = U.anc (j - k) (U.anc k y) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkj]
      rw [anc_add]
    rw [hj, h₁] at h₂
    rw [← h₂, anc_of_fix U f₁]
  · have hk : U.anc k y = U.anc (k - j) (U.anc j y) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjk]
      rw [anc_add]
    rw [hk, h₂] at h₁
    rw [← h₁, anc_of_fix U f₂]

/-- **查找停在第一个不动点**：返回 `k` 满足 `findNat n y = anc k y`，且 `k` 前无不动点；
并且 `k = 0` 时要么燃料为 0，要么 `y` 本身是根。 -/
theorem findNat_eq_anc_first (U : UF V) :
    ∀ (n : ℕ) (y : V), ∃ k, k ≤ n ∧ U.findNat n y = U.anc k y ∧
      (∀ j, j < k → U.par (U.anc j y) ≠ U.anc j y) ∧
      (k = 0 → n = 0 ∨ U.par y = y) := by
  intro n
  induction n with
  | zero =>
    intro y
    exact ⟨0, le_rfl, rfl, by omega, fun _ => Or.inl rfl⟩
  | succ n ih =>
    intro y
    by_cases hy : U.par y = y
    · exact ⟨0, Nat.zero_le _, by simp [findNat, hy], by omega, fun _ => Or.inr hy⟩
    · obtain ⟨k, hk, hval, hfirst, _⟩ := ih (U.par y)
      refine ⟨k + 1, by omega, ?_, ?_, fun hk0 => by omega⟩
      · have hstep : U.findNat (n + 1) y = U.findNat n (U.par y) := by
          change (if U.par y = y then y else U.findNat n (U.par y)) = _
          rw [ite_eq_right hy]
        rw [hstep, hval]
        exact (anc_succ'_apply U k y).symm
      · intro j hj
        cases j with
        | zero => simpa using hy
        | succ j =>
          rw [anc_succ'_apply U j y]
          exact hfirst j (by omega)

/-- **有不动点即可提前算完**：若第 `k` 步（`k ≤ n`）已是不动点，则 `findNat n y = anc k y`。 -/
theorem findNat_eq_of_anc_fix (U : UF V) :
    ∀ (k : ℕ) (y : V) (n : ℕ), k ≤ n →
      U.par (U.anc k y) = U.anc k y → U.findNat n y = U.anc k y := by
  intro k
  induction k with
  | zero =>
    intro y n _ hfix
    have hy : U.par y = y := by simpa using hfix
    rw [U.findNat_of_root hy n]
    rfl
  | succ k ih =>
    intro y n hkn hfix
    by_cases hy : U.par y = y
    · rw [U.findNat_of_root hy n]
      exact (anc_of_fix U hy (k + 1)).symm
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hstep : U.findNat (m + 1) y = U.findNat m (U.par y) := by
        change (if U.par y = y then y else U.findNat m (U.par y)) = _
        rw [ite_eq_right hy]
      rw [hstep]
      have hfix' : U.par (U.anc k (U.par y)) = U.anc k (U.par y) := by
        rw [← anc_succ'_apply U k y]
        exact hfix
      rw [ih (U.par y) m (by omega) hfix']
      exact (anc_succ'_apply U k y).symm

/-- **无不动点段的祖先互异**（只用 `step_le`，不需无环）：沿父链每步秩严格降，回到旧顶点即
形成秩严格下降的回路。 -/
theorem anc_ne_of_no_fix_rank (U : UF V) (x : V) :
    ∀ (n : ℕ), (∀ k, k < n → U.par (U.anc k x) ≠ U.anc k x) →
      ∀ i j, i < j → j ≤ n → U.anc i x ≠ U.anc j x := by
  intro n hn i j hij hjn heq
  have hpos : 0 < j - i := Nat.sub_pos_of_lt hij
  have hcyc : U.anc (j - i) (U.anc i x) = U.anc i x := by
    rw [← anc_add, Nat.add_sub_of_le (Nat.le_of_lt hij), heq]
  have hno : ∀ k, k < j - i → U.par (U.anc k (U.anc i x)) ≠ U.anc k (U.anc i x) := by
    intro k hk
    have hik : i + k < n := by omega
    have h := hn (i + k) hik
    rwa [anc_add] at h
  have hrank := U.anc_rank_lt (U.anc i x) (j - i) hno
  rw [hcyc] at hrank
  omega

/-- 路径压缩（单点）：把 `x` 的父指针直接指向根（其余不变，秩不变）。 -/
noncomputable def compress (U : UF V) (x : V) : UF V :=
  if h : U.par x = x then U
  else
    { par := fun y => if y = x then U.findC x else U.par y
      rk := U.rk
      step_le := by
        intro y
        by_cases hy : y = x
        · subst y
          right
          obtain ⟨k, -, hval, hfirst, hk0⟩ := findNat_eq_anc_first U (Fintype.card V) x
          have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
          have hkpos : 0 < k := by
            rcases Nat.eq_zero_or_pos k with h0 | hpos
            · rcases hk0 h0 with hn0 | hpx
              · omega
              · exact absurd hpx h
            · exact hpos
          have hrank := U.anc_rank_lt x k hfirst
          rw [ite_eq_left rfl]
          change U.rk (U.findNat (Fintype.card V) x) < U.rk x
          rw [hval]
          omega
        · rw [ite_eq_right hy]
          exact U.step_le y }

/-- 压缩后 `x` 的父指针就是根。 -/
theorem compress_par_self (U : UF V) (x : V) (h : U.par x ≠ x) :
    (U.compress x).par x = U.findC x := by
  unfold compress
  rw [dite_eq_right h]
  show (if x = x then U.findC x else U.par x) = U.findC x
  rw [ite_eq_left rfl]

/-- 压缩只改 `x` 一处。 -/
theorem compress_par_of_ne (U : UF V) (x : V) {y : V} (hy : y ≠ x) :
    (U.compress x).par y = U.par y := by
  unfold compress
  by_cases h : U.par x = x
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]
    show (if y = x then U.findC x else U.par y) = U.par y
    rw [ite_eq_right hy]

/-- 无环时，非根的 `findC` 不是自己。 -/
theorem findC_ne_self (U : UF V) (hac : U.Acyclic) (x : V) (hx : U.par x ≠ x) :
    U.findC x ≠ x := by
  intro he
  apply hx
  rw [← he]
  exact U.findC_fix hac x

/-- **压缩保持所有查询结果**（无环时）。 -/
theorem compress_findC_eq (U : UF V) (hac : U.Acyclic) (x y : V) :
    (U.compress x).findC y = U.findC y := by
  by_cases hx : U.par x = x
  · have hc : U.compress x = U := by
      unfold compress
      rw [dite_eq_left hx]
    rw [hc]
  · classical
    obtain ⟨k, hk, hval, hfirst, _⟩ := findNat_eq_anc_first U (Fintype.card V) y
    have hfixy : U.par (U.anc k y) = U.anc k y := by
      rw [← hval]
      exact U.findC_fix hac y
    have hrfix : U.par (U.findC x) = U.findC x := U.findC_fix hac x
    have hrne : U.findC x ≠ x := findC_ne_self U hac x hx
    have hrfix' : (U.compress x).par (U.findC x) = U.findC x := by
      rw [compress_par_of_ne U x hrne]
      exact hrfix
    by_cases hhit : ∃ i, i ≤ Fintype.card V ∧ U.anc i y = x
    · let P : ℕ → Prop := fun i => U.anc i y = x
      have hexP : ∃ i, P i := by
        obtain ⟨i, -, hi⟩ := hhit
        exact ⟨i, hi⟩
      have hi₀ : U.anc (Nat.find hexP) y = x := Nat.find_spec hexP
      have hmin : ∀ j < Nat.find hexP, U.anc j y ≠ x := fun j hj =>
        Nat.find_min hexP hj
      have hno : ∀ j < Nat.find hexP, U.par (U.anc j y) ≠ U.anc j y := by
        intro j hj hfixj
        have hstuck : U.anc (Nat.find hexP) y = U.anc j y := by
          conv_lhs => rw [← Nat.add_sub_of_le (le_of_lt hj)]
          rw [anc_add]
          exact anc_of_fix U hfixj (Nat.find hexP - j)
        exact hmin j hj (by rw [← hstuck]; exact hi₀)
      have hshadow : ∀ j, j ≤ Nat.find hexP → (U.compress x).anc j y = U.anc j y := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hne : U.anc j y ≠ x := hmin j (by omega)
          rw [anc_succ, hprev, compress_par_of_ne U x hne]
          rfl
      have hU'i₀ : (U.compress x).anc (Nat.find hexP) y = x := by
        rw [hshadow (Nat.find hexP) le_rfl]
        exact hi₀
      have hU'1 : (U.compress x).anc (Nat.find hexP + 1) y = U.findC x := by
        show (U.compress x).par ((U.compress x).anc (Nat.find hexP) y) = U.findC x
        rw [hU'i₀, compress_par_self U x hx]
      have hdistinct : ∀ i j, i < j → j ≤ Nat.find hexP → U.anc i y ≠ U.anc j y :=
        anc_ne_of_no_fix_rank U y (Nat.find hexP) hno
      have hinj : Function.Injective
          (fun i : Fin (Nat.find hexP + 1) => U.anc i.val y) := by
        intro i j hij
        by_contra hne
        rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact hdistinct i.val j.val hlt (by omega) hij
        · exact hne (Fin.ext heq)
        · exact hdistinct j.val i.val hgt (by omega) hij.symm
      have hcardle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hcardle
      have hfix' : (U.compress x).par ((U.compress x).anc (Nat.find hexP + 1) y)
          = (U.compress x).anc (Nat.find hexP + 1) y := by
        rw [hU'1]
        exact hrfix'
      have hfin := findNat_eq_of_anc_fix (U.compress x) (Nat.find hexP + 1) y
        (Fintype.card V) (by omega) hfix'
      have hreq : U.findC x = U.findC y := by
        obtain ⟨k₂, -, hval₂, -, -⟩ := findNat_eq_anc_first U (Fintype.card V) x
        have hreach : U.anc (Nat.find hexP + k₂) y = U.findC x := by
          rw [anc_add, hi₀]
          exact hval₂.symm
        exact (fix_unique U hreach hrfix rfl hfixy).trans hval.symm
      show (U.compress x).findNat (Fintype.card V) y = U.findNat (Fintype.card V) y
      rw [hfin, hU'1, hreq]
      rfl
    · have hshadow : ∀ j, j ≤ Fintype.card V → (U.compress x).anc j y = U.anc j y := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hne : U.anc j y ≠ x := by
            intro he
            exact hhit ⟨j, by omega, he⟩
          rw [anc_succ, hprev, compress_par_of_ne U x hne]
          rfl
      have hnete : U.anc k y ≠ x := by
        intro he
        exact hhit ⟨k, hk, he⟩
      have hfix' : (U.compress x).par ((U.compress x).anc k y)
          = (U.compress x).anc k y := by
        rw [hshadow k hk, compress_par_of_ne U x hnete]
        exact hfixy
      have hfin := findNat_eq_of_anc_fix (U.compress x) k y (Fintype.card V) hk hfix'
      show (U.compress x).findNat (Fintype.card V) y = U.findNat (Fintype.card V) y
      rw [hfin, hshadow k hk, ← hval]

/-- **压缩保持无环**。 -/
theorem compress_acyclic (U : UF V) (hac : U.Acyclic) (x : V) :
    (U.compress x).Acyclic := by
  intro y n hn hcyc
  by_cases hx : U.par x = x
  · have hc : U.compress x = U := by
      unfold compress
      rw [dite_eq_left hx]
    rw [hc] at hcyc ⊢
    exact hac y n hn hcyc
  · have hrne : U.findC x ≠ x := findC_ne_self U hac x hx
    have hrfix : U.par (U.findC x) = U.findC x := U.findC_fix hac x
    have hrfix' : (U.compress x).par (U.findC x) = U.findC x := by
      rw [compress_par_of_ne U x hrne]
      exact hrfix
    by_cases hyx : y = x
    · subst y
      have hanx : ∀ m, (U.compress x).anc (m + 1) x = U.findC x := by
        intro m
        induction m with
        | zero =>
          show (U.compress x).par ((U.compress x).anc 0 x) = U.findC x
          rw [anc_zero]
          exact compress_par_self U x hx
        | succ m ih =>
          show (U.compress x).par ((U.compress x).anc (m + 1) x) = U.findC x
          rw [ih]
          exact hrfix'
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hanx m] at hcyc
      exact absurd hcyc hrne
    · by_cases hhit : ∃ i, i ≤ n ∧ (U.compress x).anc i y = x
      · obtain ⟨i, hin, hi⟩ := hhit
        have hstay : ∀ t, (U.compress x).anc (i + (t + 1)) y = U.findC x := by
          intro t
          induction t with
          | zero =>
            show (U.compress x).par ((U.compress x).anc i y) = U.findC x
            rw [hi, compress_par_self U x hx]
          | succ t ih =>
            show (U.compress x).par ((U.compress x).anc (i + (t + 1)) y) = U.findC x
            rw [ih]
            exact hrfix'
        obtain ⟨t, ht⟩ : ∃ t, n = i + t := ⟨n - i, by omega⟩
        rcases t with _ | t'
        · rw [ht] at hcyc
          rw [Nat.add_zero] at hcyc
          rw [hi] at hcyc
          exact absurd hcyc.symm hyx
        · rw [ht] at hcyc
          rw [compress_par_of_ne U x hyx]
          rw [hstay t'] at hcyc
          rw [← hcyc]
          exact hrfix
      · have hshadow : ∀ j, j ≤ n → (U.compress x).anc j y = U.anc j y := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ih =>
            intro hj
            have hprev := ih (by omega)
            have hne : U.anc j y ≠ x := by
              intro he
              exact hhit ⟨j, by omega, by rw [hprev]; exact he⟩
            rw [anc_succ, hprev, compress_par_of_ne U x hne]
            rfl
        rw [hshadow n le_rfl] at hcyc
        rw [compress_par_of_ne U x hyx]
        exact hac y n hn hcyc

/-- **压缩后查找 `x` 至多 2 次测试**（无环时）。 -/
theorem compress_find_work (U : UF V) (hac : U.Acyclic) (x : V) :
    ((U.compress x).findCW x).2 ≤ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 :=
    ⟨Fintype.card V - 1, by
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
      omega⟩
  by_cases hx : U.par x = x
  · have hc : U.compress x = U := by
      unfold compress
      rw [dite_eq_left hx]
    rw [hc]
    show (U.findNatW (Fintype.card V) x).2 ≤ 2
    rw [hm]
    cases m with
    | zero => simp [UF.findNatW, hx]
    | succ m' => simp [UF.findNatW, hx]
  · have hrne : U.findC x ≠ x := findC_ne_self U hac x hx
    have hrfix' : (U.compress x).par (U.findC x) = U.findC x := by
      rw [compress_par_of_ne U x hrne]
      exact U.findC_fix hac x
    show ((U.compress x).findNatW (Fintype.card V) x).2 ≤ 2
    rw [hm]
    cases m with
    | zero => simp [UF.findNatW, compress_par_self U x hx, hrne]
    | succ m' => simp [UF.findNatW, compress_par_self U x hx, hrne, hrfix']

end UF

/-! ## `U3` 实例 -/

/-- 压缩后 `0` 直接指向根 `2`。 -/
theorem U3_compress_par0 : (U3.compress 0).par 0 = 2 := by decide

/-- 压缩后 `0` 的查找仍是 `2`。 -/
theorem U3_compress_find0 : (U3.compress 0).findC 0 = 2 := by decide

/-- 压缩没有改变 `1` 的查询结果。 -/
theorem U3_compress_find1 : (U3.compress 0).findC 1 = U3.findC 1 := by decide

/-- 压缩后 `0` 的查找只需 2 次测试（原本要 3 次）。 -/
theorem U3_compress_work : ((U3.compress 0).findCW 0).2 = 2 := by decide

/-- 压缩保持无环（在 `U3` 上）。 -/
theorem U3_compress_acyclic : (U3.compress 0).Acyclic :=
  UF.compress_acyclic U3 U3_acyclic 0

end DLMST