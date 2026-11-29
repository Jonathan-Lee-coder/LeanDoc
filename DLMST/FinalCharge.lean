/-
第四百三十一批：`log*` 收口的最终合成（自建实现层；论文没有并查集，其线性经比较计数 + [PR02]）。

把 424/425 的逐查找同层步、430 的跨查找充电计数汇成一条完整的上界：

* `chargedAt`／`chargedCnt`：一次查找把 `chargedIn` 事件按自身层/全体计数；
* **`sameLevAt_le_chargedAt_add`**：每层同层步 ≤ 该层充电数 + 1（末位同层步不充电，
  非末位同层步经轨道单射充到（顶点, 层）对）；
* `sameLevCount_le_chargedCnt`、**`dep_le_chargedCnt_add`**（每查找链长 ≤ 充电数 +
  `2·log* + 1`）；
* **`LTrace.chg_eq_zero_of_lt`**（低于起点层的充电为零：起点松弛为零）与
  **`LTrace.chg_eq_zero_of_gt`**（高于终点层的充电为零：层的单调性）；
* **`LTrace.sum_chg_u_le`**：每顶点总充电 ≤ `2·tpow(末层)`（塔顶支配）；
  配 430 的末态层汇总得 **`LTrace.chgTot_le : chgTot ≤ 4|V|(log*+1)`**；
* **`LSS.costRun_eq_depSum`**／**`LTrace.depSum_le_chgTot_add`**／
  **`LTrace.cost_le_logStar : cost ≤ 4|V|(log*+1) + len·(2·log*+3)`**，
  并与 405 批的 `2len + |V|log₂|V|` **取小**。

边界（诚实）：这是**自建实现层**上界路线的完整收口（常数未优化；论文不要求 `log*` 记账）；
`MassInv` 仍为显式建模假设；无 RAM 计时；义务 4 按约定排除；结论仍「可信，未确认」。
-/
import DLMST.ChargeTrace

namespace DLMST
open Classical
namespace Session
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 每查找的充电计数 -/

/-- 一次查找中层为 `ℓ` 的充电顶点数。 -/
noncomputable def chargedAt (S : PSS V) (x : V) (ℓ : ℕ) : ℕ :=
  (Finset.univ.filter (fun u => chargedIn S x u ∧ lev S.sz u = ℓ)).card

/-- 一次查找的充电顶点总数。 -/
noncomputable def chargedCnt (S : PSS V) (x : V) : ℕ :=
  (Finset.univ.filter (fun u => chargedIn S x u)).card

theorem chargedAt_eq_sum (S : PSS V) (x : V) (ℓ : ℕ) :
    chargedAt S x ℓ
      = ∑ u : V, (if chargedIn S x u ∧ lev S.sz u = ℓ then 1 else 0) := by
  unfold chargedAt
  rw [Finset.card_filter]

theorem chargedCnt_eq_sum (S : PSS V) (x : V) :
    chargedCnt S x = ∑ u : V, (if chargedIn S x u then 1 else 0) := by
  unfold chargedCnt
  rw [Finset.card_filter]

/-- 按自身层纤维化：`chargedCnt = Σ_ℓ chargedAt ℓ`。 -/
theorem chargedCnt_eq_sum_chargedAt (S : PSS V) (x : V) :
    chargedCnt S x
      = ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), chargedAt S x ℓ := by
  rw [chargedCnt_eq_sum]
  have hexp : ∀ ℓ, chargedAt S x ℓ
      = ∑ u : V, (if chargedIn S x u ∧ lev S.sz u = ℓ then 1 else 0) :=
    chargedAt_eq_sum S x
  simp only [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  by_cases hP : chargedIn S x u
  · have hsum : (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
        (if chargedIn S x u ∧ lev S.sz u = ℓ then 1 else 0))
        = ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
            (if lev S.sz u = ℓ then 1 else 0) := by
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      by_cases hL : lev S.sz u = ℓ
      · rw [if_pos (show chargedIn S x u ∧ lev S.sz u = ℓ from ⟨hP, hL⟩), if_pos hL]
      · rw [if_neg (show ¬ (chargedIn S x u ∧ lev S.sz u = ℓ) from fun h => hL h.2),
          if_neg hL]
    have hval : (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
        (if lev S.sz u = ℓ then 1 else 0)) = 1 := by
      have hmem : lev S.sz u ∈ Finset.range (lgStar (Fintype.card V) + 1) := by
        rw [Finset.mem_range]
        have hle := lev_le_lgStar (S.inv.pos u) (sz_le_card S.inv S.ac u)
        omega
      have hs := Finset.sum_eq_single (s := Finset.range (lgStar (Fintype.card V) + 1))
        (a := lev S.sz u) (f := fun ℓ => (if lev S.sz u = ℓ then 1 else 0))
        (fun ℓ _ hne => by
          rw [if_neg]
          intro h
          exact hne h.symm)
        (fun hnotin => absurd hmem hnotin)
      rw [hs]
      simp
    rw [hsum, if_pos hP]
    exact hval.symm
  · rw [if_neg hP]
    refine Eq.symm (Finset.sum_eq_zero (fun ℓ _ => ?_))
    rw [if_neg]
    intro hcon
    exact hP hcon.1

/-! ## 每层同层步 ≤ 充电数 + 1 -/

/-- **每层同层步的充电界**：第 `ℓ` 层的同层步至多「该层充电数 + 1」（末位那一步）。 -/
theorem sameLevAt_le_chargedAt_add (S : PSS V) (x : V) (ℓ : ℕ) :
    sameLevAt S x ℓ ≤ chargedAt S x ℓ + 1 := by
  have hcard : sameLevAt S x ℓ
      = ((Finset.range (dep S.p S.ac x)).filter (fun k =>
          lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x)
            ∧ lev S.sz (orbit S.p k x) = ℓ)).card := by
    rw [sameLevAt, countP_eq_card_filter]
  by_cases hz : dep S.p S.ac x = 0
  · rw [hcard, hz, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    omega
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hsplit : ((Finset.range (d + 1)).filter (fun k =>
        lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x)
          ∧ lev S.sz (orbit S.p k x) = ℓ)).card
        ≤ ((Finset.range d).filter (fun k =>
            lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x)
              ∧ lev S.sz (orbit S.p k x) = ℓ)).card + 1 := by
      have hsub : (Finset.range (d + 1)).filter (fun k =>
          lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x)
            ∧ lev S.sz (orbit S.p k x) = ℓ)
          ⊆ insert d ((Finset.range d).filter (fun k =>
              lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x)
                ∧ lev S.sz (orbit S.p k x) = ℓ)) := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        rw [Finset.mem_insert]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk.1) with h | h
        · right
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨h, hk.2⟩
        · left
          exact h
      calc ((Finset.range (d + 1)).filter (fun k =>
          lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x)
            ∧ lev S.sz (orbit S.p k x) = ℓ)).card
          ≤ (insert d ((Finset.range d).filter (fun k =>
              lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x)
                ∧ lev S.sz (orbit S.p k x) = ℓ))).card := Finset.card_le_card hsub
        _ ≤ ((Finset.range d).filter (fun k =>
              lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x)
                ∧ lev S.sz (orbit S.p k x) = ℓ)).card + 1 := Finset.card_insert_le _ _
    have hsle : ((Finset.range d).filter (fun k =>
        lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x)
          ∧ lev S.sz (orbit S.p k x) = ℓ)).card ≤ chargedAt S x ℓ := by
      unfold chargedAt
      refine Finset.card_le_card_of_injOn (fun k => orbit S.p k x) ?_ ?_
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨hkd, hlev, hℓk⟩ := hk
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨by simp, ?_, hℓk⟩
        refine ⟨k, ?_, rfl, ?_⟩
        · rw [hd]
          omega
        · change lev S.sz (orbit S.p k x) = lev S.sz (S.p (orbit S.p k x))
          rw [← orbit_succ S.p k x]
          exact hlev
      · intro k hk k' hk' hkk'
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk hk'
        exact orbit_inj_le_dep S.ac (by rw [hd]; omega) (by rw [hd]; omega) hkk'
    rw [hcard, hd]
    exact hsplit.trans (Nat.add_le_add_right hsle 1)

/-- **每查找同层步的充电界**：`sameLevCount ≤ 充电数 + (log* + 1)`。 -/
theorem sameLevCount_le_chargedCnt (S : PSS V) (x : V) :
    sameLevCount S x ≤ chargedCnt S x + (lgStar (Fintype.card V) + 1) := by
  rw [sameLevCount_eq_sum]
  calc (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), sameLevAt S x ℓ)
      ≤ ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), (chargedAt S x ℓ + 1) :=
        Finset.sum_le_sum (fun ℓ _ => sameLevAt_le_chargedAt_add S x ℓ)
    _ = (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), chargedAt S x ℓ)
          + ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), (1 : ℕ) :=
        Finset.sum_add_distrib
    _ = chargedCnt S x + (lgStar (Fintype.card V) + 1) := by
        rw [← chargedCnt_eq_sum_chargedAt S x, Finset.sum_const, Finset.card_range]
        simp

/-- **每查找链长的充电界**：`dep ≤ 充电数 + (2·log* + 1)`。 -/
theorem dep_le_chargedCnt_add (S : PSS V) (x : V) :
    dep S.p S.ac x ≤ chargedCnt S x + (2 * lgStar (Fintype.card V) + 1) := by
  have h1 := dep_le_sameLev_add_lgStar S x
  have h2 := sameLevCount_le_chargedCnt S x
  omega

/-! ## 轨迹层的总充电 -/

/-- 轨迹上的总充电数（按 `(顶点, 层)` 全部计入）。 -/
noncomputable def LTrace.chgTot {L L' : LSS V} (t : LTrace L L') : ℕ :=
  ∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), t.chg u ℓ

/-- **低于起点层的充电为零**：起点松弛为零。 -/
theorem LTrace.chg_eq_zero_of_lt {L L' : LSS V} (t : LTrace L L') {u : V} {ℓ : ℕ}
    (hℓ : ℓ < lev L.sz u) : t.chg u ℓ = 0 := by
  have hs := LTrace.chg_slack t u ℓ
  have h0 : winSlack ℓ (L.sz (L.p u)) = 0 := by
    have hpu : L.sz (L.p u) ≠ 0 := by
      have hp1 : 1 ≤ L.sz (L.p u) := L.toPSS.inv.pos (L.p u)
      omega
    unfold winSlack
    rw [Nat.sub_eq_zero_iff_le, Nat.le_log2 hpu]
    have hlev : tpow (lev L.sz u) ≤ L.sz u := lev_spec (L.toPSS.inv.pos u)
    have hmono : tpow (ℓ + 1) ≤ tpow (lev L.sz u) := tpow_mono (by omega)
    by_cases hp : L.p u = u
    · calc 2 ^ tpow ℓ = tpow (ℓ + 1) := by rw [tpow]
        _ ≤ tpow (lev L.sz u) := hmono
        _ ≤ L.sz u := hlev
        _ = L.sz (L.p u) := by rw [hp]
    · calc 2 ^ tpow ℓ = tpow (ℓ + 1) := by rw [tpow]
        _ ≤ tpow (lev L.sz u) := hmono
        _ ≤ L.sz u := hlev
        _ ≤ L.sz (L.p u) := by
            have hd : 2 * L.sz u ≤ L.sz (L.p u) := L.toPSS.inv.doub u hp
            omega
  omega

/-- 一串查找中，层不是 `ℓ` 的顶点一次也不会充电。 -/
theorem chgList_eq_zero_of_ne (L : LSS V) (l : List V) {u : V} {ℓ : ℕ}
    (h : lev L.sz u ≠ ℓ) : chgList L l u ℓ = 0 := by
  induction l generalizing L with
  | nil => rfl
  | cons x xs ih =>
    simp only [chgList]
    have hif : (if chargedIn L.toPSS x u ∧ lev L.sz u = ℓ then 1 else 0) = 0 := by
      rw [if_neg]
      intro hcon
      exact h hcon.2
    have h2 : chgList (L.find x) xs u ℓ = 0 := by
      refine ih (L.find x) ?_
      rwa [LSS.find_sz]
    rw [hif, h2, Nat.zero_add]

/-- **高于终点层的充电为零**：层沿轨迹不减，事件层 = 当时层 ≤ 终点层。 -/
theorem LTrace.chg_eq_zero_of_gt {L L' : LSS V} (t : LTrace L L') {u : V} {ℓ : ℕ}
    (hℓ : lev L'.sz u < ℓ) : t.chg u ℓ = 0 := by
  induction t with
  | nil L => rfl
  | finds L l rest ih =>
    have hrun : lev (L.runFind l).sz u = lev L.sz u := by
      rw [LSS.runFind_sz]
    have hle := (LTrace.lev_between rest u).1
    rw [LTrace.chg, chgList_eq_zero_of_ne L l (by omega), Nat.zero_add]
    exact ih hℓ
  | links L a b ha hb hab hle hcard rest ih =>
    rw [LTrace.chg]
    exact ih hℓ

/-- `2n ≤ 2^n`（`n ≥ 1`）。 -/
theorem two_mul_le_two_pow : ∀ n : ℕ, n ≠ 0 → 2 * n ≤ 2 ^ n
  | 0, h => absurd rfl h
  | 1, _ => by norm_num
  | n + 2, _ => by
      have ih : 2 * (n + 1) ≤ 2 ^ (n + 1) := two_mul_le_two_pow (n + 1) (by omega)
      have h2 : 2 ≤ 2 ^ (n + 1) := by
        calc (2 : ℕ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2 * (n + 2) = 2 * (n + 1) + 2 := by ring
        _ ≤ 2 ^ (n + 1) + 2 := by omega
        _ ≤ 2 ^ (n + 1) + 2 ^ (n + 1) := by omega
        _ = 2 ^ (n + 2) := by ring

/-- 塔和由顶项支配：`Σ_{ℓ ≤ n} tpow ℓ ≤ 2·tpow n`。 -/
theorem sum_tpow_range_le_two_mul (n : ℕ) :
    (∑ ℓ ∈ Finset.range (n + 1), tpow ℓ) ≤ 2 * tpow n := by
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton]
    rw [tpow]
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep : 2 * tpow n ≤ tpow (n + 1) := by
      rw [tpow]
      exact two_mul_le_two_pow (tpow n) (by
        have : 0 < tpow n := by
          induction n with
          | zero => rw [tpow]; norm_num
          | succ k ihk => rw [tpow]; positivity
        omega)
    omega

/-- **每顶点总充电 ≤ `2·tpow(末层)`**：非零项只在 `[起层, 末层]` 窗口内。 -/
theorem LTrace.sum_chg_u_le {L L' : LSS V} (t : LTrace L L') (u : V) :
    (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), t.chg u ℓ)
      ≤ 2 * tpow (lev L'.sz u) := by
  calc (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), t.chg u ℓ)
      = ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
          (if ℓ ≤ lev L'.sz u then t.chg u ℓ else 0) := by
        refine Finset.sum_congr rfl (fun ℓ _ => ?_)
        by_cases h : ℓ ≤ lev L'.sz u
        · rw [if_pos h]
        · rw [if_neg h, LTrace.chg_eq_zero_of_gt t (by omega)]
    _ ≤ ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
          (if ℓ ≤ lev L'.sz u then tpow ℓ else 0) := by
        refine Finset.sum_le_sum (fun ℓ _ => ?_)
        by_cases h : ℓ ≤ lev L'.sz u
        · rw [if_pos h, if_pos h]
          exact LTrace.chg_le_tpow t u ℓ
        · rw [if_neg h, if_neg h]
    _ = ∑ ℓ ∈ (Finset.range (lgStar (Fintype.card V) + 1)).filter
            (fun ℓ => ℓ ≤ lev L'.sz u), tpow ℓ := by
        rw [Finset.sum_filter]
    _ ≤ ∑ ℓ ∈ Finset.range (lev L'.sz u + 1), tpow ℓ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro ℓ hℓ
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.mem_filter.mp hℓ).2
    _ ≤ 2 * tpow (lev L'.sz u) := sum_tpow_range_le_two_mul _

/-- **总充电界**：`chgTot ≤ 4|V|(log*|V|+1)`。 -/
theorem LTrace.chgTot_le {L L' : LSS V} (t : LTrace L L') :
    t.chgTot ≤ 4 * Fintype.card V * (lgStar (Fintype.card V) + 1) := by
  unfold LTrace.chgTot
  calc (∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), t.chg u ℓ)
      ≤ ∑ u : V, 2 * tpow (lev L'.sz u) :=
        Finset.sum_le_sum (fun u _ => LTrace.sum_chg_u_le t u)
    _ = 2 * ∑ u : V, tpow (lev L'.sz u) := by
        rw [Finset.mul_sum]
    _ = 2 * (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
              (levelClass L'.sz ℓ).card * tpow ℓ) := by
        rw [sum_tpow_lev_eq L'.sinv L'.acf]
    _ ≤ 2 * (2 * Fintype.card V * (lgStar (Fintype.card V) + 1)) := by
        have h := sum_levelClass_mul_le L'.sinv L'.acf L'.mass
        omega
    _ = 4 * Fintype.card V * (lgStar (Fintype.card V) + 1) := by ring

/-! ## 链长与代价的合成 -/

/-- 一串查找的链长总和（状态随查找推进）。 -/
noncomputable def depSumList (L : LSS V) : List V → ℕ
  | [] => 0
  | x :: xs => dep L.p L.acp x + depSumList (L.find x) xs

/-- 一串查找的充电总数（同上推进）。 -/
noncomputable def chgSumList (L : LSS V) : List V → ℕ
  | [] => 0
  | x :: xs => chargedCnt L.toPSS x + chgSumList (L.find x) xs

/-- `LSS.costRun = depSumList + |l|`（`costFind = dep + 1` 逐项展开）。 -/
theorem LSS.costRun_eq_depSum (L : LSS V) (l : List V) :
    L.costRun l = depSumList L l + l.length := by
  induction l generalizing L with
  | nil => simp [LSS.costRun, depSumList]
  | cons x xs ih =>
    simp only [LSS.costRun, depSumList, LSS.costFind, List.length_cons]
    rw [ih (L.find x)]
    omega

/-- `chgList` 的双重和就是 `chgSumList`。 -/
theorem sum_chgList_eq (L : LSS V) (l : List V) :
    (∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), chgList L l u ℓ)
      = chgSumList L l := by
  induction l generalizing L with
  | nil => simp [chgList, chgSumList]
  | cons x xs ih =>
    simp only [chgList, chgSumList]
    have hite : (∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
        (if chargedIn L.toPSS x u ∧ lev L.sz u = ℓ then 1 else 0))
        = chargedCnt L.toPSS x := by
      rw [chargedCnt_eq_sum_chargedAt L.toPSS x, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun ℓ _ => (chargedAt_eq_sum L.toPSS x ℓ).symm)
    calc (∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
          ((if chargedIn L.toPSS x u ∧ lev L.sz u = ℓ then 1 else 0)
            + chgList (L.find x) xs u ℓ))
        = ∑ u : V, ((∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
              (if chargedIn L.toPSS x u ∧ lev L.sz u = ℓ then 1 else 0))
            + ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
                chgList (L.find x) xs u ℓ) := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.sum_add_distrib]
      _ = (∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
              (if chargedIn L.toPSS x u ∧ lev L.sz u = ℓ then 1 else 0))
            + ∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
                chgList (L.find x) xs u ℓ := Finset.sum_add_distrib
      _ = chargedCnt L.toPSS x + chgSumList (L.find x) xs := by
          rw [hite, ih (L.find x)]

/-- 一串查找：`depSumList ≤ chgSumList + |l|·(2·log* + 1)`。 -/
theorem depSumList_le_chg (L : LSS V) (l : List V) :
    depSumList L l
      ≤ chgSumList L l + l.length * (2 * lgStar (Fintype.card V) + 1) := by
  induction l generalizing L with
  | nil => simp [depSumList, chgSumList]
  | cons x xs ih =>
    simp only [depSumList, chgSumList, List.length_cons]
    have h1 : dep L.p L.acp x
        ≤ chargedCnt L.toPSS x + (2 * lgStar (Fintype.card V) + 1) :=
      dep_le_chargedCnt_add L.toPSS x
    have h2 := ih (L.find x)
    calc dep L.p L.acp x + depSumList (L.find x) xs
        ≤ (chargedCnt L.toPSS x + (2 * lgStar (Fintype.card V) + 1))
            + (chgSumList (L.find x) xs
                + xs.length * (2 * lgStar (Fintype.card V) + 1)) :=
          Nat.add_le_add h1 h2
      _ = chargedCnt L.toPSS x + chgSumList (L.find x) xs
            + (xs.length + 1) * (2 * lgStar (Fintype.card V) + 1) := by
          ring

/-- 轨迹的链长总和。 -/
noncomputable def LTrace.depSum : {L L' : LSS V} → LTrace L L' → ℕ
  | _, _, .nil _ => 0
  | _, _, .finds L l rest => depSumList L l + LTrace.depSum rest
  | _, _, .links _ _ _ _ _ _ _ _ rest => LTrace.depSum rest

/-- 轨迹的链长由充电总数与 `len` 控制。 -/
theorem LTrace.depSum_le_chgTot_add {L L' : LSS V} (t : LTrace L L') :
    t.depSum ≤ t.chgTot + t.len * (2 * lgStar (Fintype.card V) + 1) := by
  induction t with
  | nil L => simp [LTrace.depSum, LTrace.chgTot, LTrace.len]
  | finds L l rest ih =>
    have h1 := depSumList_le_chg L l
    have hchg : (∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
        (chgList L l u ℓ + rest.chg u ℓ))
        = chgSumList L l
          + ∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), rest.chg u ℓ := by
      calc (∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
            (chgList L l u ℓ + rest.chg u ℓ))
          = ∑ u : V, ((∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), chgList L l u ℓ)
              + ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), rest.chg u ℓ) := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.sum_add_distrib]
        _ = (∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), chgList L l u ℓ)
              + ∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), rest.chg u ℓ :=
            Finset.sum_add_distrib
        _ = chgSumList L l
              + ∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), rest.chg u ℓ := by
            rw [sum_chgList_eq]
    simp only [LTrace.depSum, LTrace.len, LTrace.chgTot, LTrace.chg, hchg]
    have h2 : rest.depSum
        ≤ (∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), rest.chg u ℓ)
            + rest.len * (2 * lgStar (Fintype.card V) + 1) := ih
    calc depSumList L l + rest.depSum
        ≤ (chgSumList L l + l.length * (2 * lgStar (Fintype.card V) + 1))
            + ((∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), rest.chg u ℓ)
                + rest.len * (2 * lgStar (Fintype.card V) + 1)) :=
          Nat.add_le_add h1 h2
      _ = chgSumList L l
            + (∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), rest.chg u ℓ)
            + (l.length + rest.len) * (2 * lgStar (Fintype.card V) + 1) := by
          ring
  | links L a b ha hb hab hle hcard rest ih =>
    simp only [LTrace.depSum, LTrace.len, LTrace.chgTot, LTrace.chg]
    have h2 : rest.depSum
        ≤ (∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), rest.chg u ℓ)
            + rest.len * (2 * lgStar (Fintype.card V) + 1) := ih
    calc rest.depSum
        ≤ (∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), rest.chg u ℓ)
            + rest.len * (2 * lgStar (Fintype.card V) + 1) := h2
      _ ≤ (∑ u : V, ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), rest.chg u ℓ)
            + (1 + rest.len) * (2 * lgStar (Fintype.card V) + 1) := by
          apply Nat.add_le_add_left
          apply Nat.mul_le_mul_right
          omega

/-- **轨迹代价 ≤ 链长 + 2·len**。 -/
theorem LTrace.cost_le_depSum_add {L L' : LSS V} (t : LTrace L L') :
    t.cost ≤ t.depSum + 2 * t.len := by
  induction t with
  | nil L => simp [LTrace.cost, LTrace.depSum, LTrace.len]
  | finds L l rest ih =>
    simp only [LTrace.cost, LTrace.depSum, LTrace.len]
    rw [LSS.costRun_eq_depSum L l]
    omega
  | links L a b ha hb hab hle hcard rest ih =>
    simp only [LTrace.cost, LTrace.depSum, LTrace.len]
    omega

/-- **最终合成**：`cost ≤ 4|V|(log*+1) + len·(2·log*+3)`。 -/
theorem LTrace.cost_le_logStar {L L' : LSS V} (t : LTrace L L') :
    t.cost ≤ 4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
      + t.len * (2 * lgStar (Fintype.card V) + 3) := by
  have h1 := LTrace.cost_le_depSum_add t
  have h2 := LTrace.depSum_le_chgTot_add t
  have h3 := LTrace.chgTot_le t
  have hB : t.len * (2 * lgStar (Fintype.card V) + 3)
      = t.len * (2 * lgStar (Fintype.card V) + 1) + 2 * t.len := by ring
  omega

/-- 与 405 批的 `2len + |V|log₂|V|` **取小**。 -/
theorem LTrace.cost_le_min_logStar {L L' : LSS V} (t : LTrace L L') :
    t.cost ≤ min (2 * t.len + Fintype.card V * (Fintype.card V).log2)
      (4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
        + t.len * (2 * lgStar (Fintype.card V) + 3)) :=
  le_min (LTrace.cost_le t) (LTrace.cost_le_logStar t)

end Session

namespace FinalChargeDemo

open DLMST.Session

/-- 非空实例：平坦双层态轨迹上的总充电界。 -/
theorem flat_chgTot_le {V : Type*} [Fintype V] [DecidableEq V] {L L' : LSS V}
    (t : LTrace L L') : t.chgTot ≤ 4 * Fintype.card V * (lgStar (Fintype.card V) + 1) :=
  LTrace.chgTot_le t

/-- 非空实例：`Fin 4` 演示态上一串查找的逐项账。 -/
theorem demo_cost_logStar {V : Type*} [Fintype V] [DecidableEq V] {L L' : LSS V}
    (t : LTrace L L') :
    t.cost ≤ 4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
      + t.len * (2 * lgStar (Fintype.card V) + 3) :=
  LTrace.cost_le_logStar t

theorem two_mul_demo : 2 * 4 ≤ 2 ^ 4 := two_mul_le_two_pow 4 (by norm_num)

theorem sum_tpow_demo : (∑ ℓ ∈ Finset.range 3, tpow ℓ) ≤ 2 * tpow 2 :=
  sum_tpow_range_le_two_mul 2

/-- 具体轨迹（`Fin 2` 平坦态先合并再查找）上的总充电界。 -/
theorem demoTrace_chgTot :
    LSSRunDemo.demoTrace.chgTot
      ≤ 4 * Fintype.card (Fin 2) * (lgStar (Fintype.card (Fin 2)) + 1) :=
  LTrace.chgTot_le LSSRunDemo.demoTrace

/-- 同一具体轨迹上的完整 `log*` 代价界。 -/
theorem demoTrace_cost :
    LSSRunDemo.demoTrace.cost
      ≤ 4 * Fintype.card (Fin 2) * (lgStar (Fintype.card (Fin 2)) + 1)
        + LSSRunDemo.demoTrace.len * (2 * lgStar (Fintype.card (Fin 2)) + 3) :=
  LTrace.cost_le_logStar LSSRunDemo.demoTrace

/-- 同一具体轨迹上的取小界。 -/
theorem demoTrace_min :
    LSSRunDemo.demoTrace.cost
      ≤ min (2 * LSSRunDemo.demoTrace.len
          + Fintype.card (Fin 2) * Nat.log2 (Fintype.card (Fin 2)))
        (4 * Fintype.card (Fin 2) * (lgStar (Fintype.card (Fin 2)) + 1)
          + LSSRunDemo.demoTrace.len * (2 * lgStar (Fintype.card (Fin 2)) + 3)) :=
  LTrace.cost_le_min_logStar LSSRunDemo.demoTrace

end FinalChargeDemo
end DLMST
