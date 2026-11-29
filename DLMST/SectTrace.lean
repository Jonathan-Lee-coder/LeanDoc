import DLMST.SectCharge
import DLMST.ScanUF

/-!
# 第四百七十一批：端口集 `S` 上的轨迹层充电账（SectTrace）

边界（ii）收紧（`log₂ → log*`）的第三块：把第 430/431 批的**轨迹层**账
（`chgTot`、`cost ≤ 4|V|(log*+1) + len·(2log*+3)`）整套限制到端口集 `S` 上。

一致性谓词 `LTrace.good t S`：轨迹的每个节点状态满足 `PInv S `，且每次查找的参数都在 `S`。
（扫描轨迹满足它是第 472 批的任务；本批把它作为显式前提。）

* **`chgList_eq_zero_off_S`**：`S` 外的点在一次查找中零充电（目标在轨道上）；
* `chargedCnt_eq_chargedCntIn`：`S` 外的充电事件不存在，总数不变；
* **`sum_event_eq_chargedCntIn`**：`Σ_{u∈S} Σ_ℓ 1_{事件} = chargedCntIn`；
* **`sum_chgList_eq_S`**：`Σ_{u∈S} Σ_ℓ chgList = chgSumListIn`（`S` 口径的双重和）；
* **`depSumList_le_chgIn`**：一串查找 `depSum ≤ chgSumListIn + |l|·(2log*|S|+1)`；
* **`LTrace.chg_eq_zero_off_S`**：轨迹上 `S` 外的点零充电；
* **`LTrace.sum_chg_u_le_S`**：每（`S` 内）顶点总充电 ≤ `2·tpow(末层)`；
* **`sum_tpow_lev_S_eq`** 与 **`LSS.sum_levelClassIn_mul_le`**：
  `Σ_{u∈S} tpow (lev u) = Σ_ℓ #(levelClassIn ℓ)·tpow ℓ ≤ 2|S|(log*|S|+1)`；
* **`LTrace.chgTotInS_le`**：`chgTotInS ≤ 4|S|(log*|S|+1)`；
* **`LTrace.chgTotInS_eq_chgSumIn`**、**`LTrace.depSum_le_chgSumIn_add`**、
  **`LTrace.cost_le_logStar_S`**：`cost ≤ 4|S|(log*|S|+1) + len·(2log*|S|+3)`。

**边界（诚实）**：`good` 前提在本批是显式输入；扫描轨迹的 `good`（第 472 批）与
`BudgetP` 的换装**未写**。机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

namespace Session

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. 轨迹一致性：每个节点 `PInv S`，每次查找在 `S` 内 -/

/-- 轨迹的 `S`-一致性：每个节点状态满足 `PInv S`，每次查找的参数在 `S` 内。 -/
noncomputable def LTrace.good : {L L' : LSS V} → LTrace L L' → Finset V → Prop
  | _, _, .nil L, S => PInv S L
  | _, _, .finds L l rest, S => PInv S L ∧ (∀ x ∈ l, x ∈ S) ∧ LTrace.good rest S
  | _, _, .links L a b ha hb hab hle hcard rest, S => PInv S L ∧ LTrace.good rest S

/-- `good` 蕴含起始状态的 `PInv`。 -/
theorem LTrace.good_init : ∀ {L L' : LSS V} (t : LTrace L L') {S : Finset V},
    t.good S → PInv S L
  | _, _, .nil L, S, h => h
  | _, _, .finds L l rest, S, h => h.1
  | _, _, .links L a b ha hb hab hle hcard rest, S, h => h.1

/-- `good` 蕴含终点状态的 `PInv`。 -/
theorem LTrace.good_final : ∀ {L L' : LSS V} (t : LTrace L L') {S : Finset V},
    t.good S → PInv S L'
  | _, _, .nil L, S, h => h
  | _, _, .finds L l rest, S, h => LTrace.good_final rest h.2.2
  | _, _, .links L a b ha hb hab hle hcard rest, S, h => LTrace.good_final rest h.2

/-! ## 2. `S` 外的充电事件不存在 -/

/-- `S` 外的点在一次查找中零充电。 -/
theorem chgList_eq_zero_off_S (L : LSS V) {S : Finset V} (hS : PInv S L) (l : List V)
    (hl : ∀ x ∈ l, x ∈ S) {u : V} (hu : u ∉ S) (ℓ : ℕ) :
    chgList L l u ℓ = 0 := by
  induction l generalizing L with
  | nil => rfl
  | cons x xs ih =>
    simp only [chgList]
    have hx : x ∈ S := hl x List.mem_cons_self
    have hev : (if chargedIn L.toPSS x u ∧ lev L.sz u = ℓ then 1 else 0) = 0 := by
      rw [if_neg]
      intro hcon
      exact hu (chargedIn_mem_of_PInv L hS hx hcon.1)
    rw [hev, Nat.zero_add]
    exact ih (L.find x) (hS.find hx) (fun y hy => hl y (List.mem_cons_of_mem x hy))

/-- `S` 外的充电事件不存在：两种计数相等。 -/
theorem chargedCnt_eq_chargedCntIn (L : LSS V) {S : Finset V} (hS : PInv S L) {x : V}
    (hx : x ∈ S) : chargedCnt L.toPSS x = chargedCntIn S L.toPSS x := by
  unfold chargedCnt chargedCntIn
  have heq : (Finset.univ.filter (fun u => chargedIn L.toPSS x u))
      = (Finset.univ.filter (fun u => chargedIn L.toPSS x u ∧ u ∈ S)) := by
    apply Finset.filter_congr
    intro u _
    exact ⟨fun h => ⟨h, chargedIn_mem_of_PInv L hS hx h⟩, fun h => h.1⟩
  rw [heq]

/-- **事件和 = `S` 内充电数**：`Σ_{u∈S} Σ_ℓ 1_{事件} = chargedCntIn`。 -/
theorem sum_event_eq_chargedCntIn (L : LSS V) {S : Finset V} (hS : PInv S L) {x : V}
    (hx : x ∈ S) :
    (∑ u ∈ S, ∑ ℓ ∈ Finset.range (lgStar S.card + 1),
        (if chargedIn L.toPSS x u ∧ lev L.toPSS.sz u = ℓ then 1 else 0))
      = chargedCntIn S L.toPSS x := by
  have h1 : (∑ u ∈ S, ∑ ℓ ∈ Finset.range (lgStar S.card + 1),
        (if chargedIn L.toPSS x u ∧ lev L.toPSS.sz u = ℓ then 1 else 0))
      = ∑ u : V, ∑ ℓ ∈ Finset.range (lgStar S.card + 1),
          (if chargedIn L.toPSS x u ∧ lev L.toPSS.sz u = ℓ then 1 else 0) := by
    refine Finset.sum_subset (Finset.subset_univ S) (fun u _ hu => ?_)
    refine Finset.sum_eq_zero (fun ℓ _ => ?_)
    rw [if_neg]
    intro hcon
    exact hu (chargedIn_mem_of_PInv L hS hx hcon.1)
  rw [h1, Finset.sum_comm]
  rw [LSS.chargedCntIn_eq_sum_chargedAtIn L hS x]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  rw [chargedAtIn_eq_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  by_cases hA : chargedIn L.toPSS x u ∧ lev L.toPSS.sz u = ℓ
  · have huS : u ∈ S := chargedIn_mem_of_PInv L hS hx hA.1
    rw [if_pos hA, if_pos (show chargedIn L.toPSS x u ∧ lev L.toPSS.sz u = ℓ ∧ u ∈ S from
      ⟨hA.1, hA.2, huS⟩)]
  · rw [if_neg hA, if_neg (show ¬ (chargedIn L.toPSS x u ∧ lev L.toPSS.sz u = ℓ ∧ u ∈ S)
      from fun h => hA ⟨h.1, h.2.1⟩)]

/-! ## 3. `S` 口径的双重和 -/

/-- 一串查找的 `S` 内充电总数（状态随查找推进）。 -/
noncomputable def chgSumListIn (S : Finset V) (L : LSS V) : List V → ℕ
  | [] => 0
  | x :: xs => chargedCntIn S L.toPSS x + chgSumListIn S (L.find x) xs

/-- **`S` 口径的双重和**：`Σ_{u∈S} Σ_ℓ chgList = chgSumListIn`。 -/
theorem sum_chgList_eq_S (L : LSS V) {S : Finset V} (hS : PInv S L) :
    ∀ (l : List V), (∀ x ∈ l, x ∈ S) →
      (∑ u ∈ S, ∑ ℓ ∈ Finset.range (lgStar S.card + 1), chgList L l u ℓ)
        = chgSumListIn S L l
  | [], _ => by simp [chgList, chgSumListIn]
  | x :: xs, hl => by
    have hx : x ∈ S := hl x List.mem_cons_self
    have hxl : ∀ y ∈ xs, y ∈ S := fun y hy => hl y (List.mem_cons_of_mem x hy)
    have h1 : (∑ u ∈ S, ∑ ℓ ∈ Finset.range (lgStar S.card + 1),
          (if chargedIn L.toPSS x u ∧ lev L.toPSS.sz u = ℓ then 1 else 0))
        = chargedCntIn S L.toPSS x := sum_event_eq_chargedCntIn L hS hx
    have h1' : (∑ u ∈ S, ∑ ℓ ∈ Finset.range (lgStar S.card + 1),
          (if chargedIn L.toPSS x u ∧ lev L.sz u = ℓ then 1 else 0))
        = chargedCntIn S L.toPSS x := h1
    have h2 := sum_chgList_eq_S (L.find x) (hS.find hx) xs hxl
    calc (∑ u ∈ S, ∑ ℓ ∈ Finset.range (lgStar S.card + 1), chgList L (x :: xs) u ℓ)
        = ∑ u ∈ S, ((∑ ℓ ∈ Finset.range (lgStar S.card + 1),
              (if chargedIn L.toPSS x u ∧ lev L.sz u = ℓ then 1 else 0))
            + ∑ ℓ ∈ Finset.range (lgStar S.card + 1), chgList (L.find x) xs u ℓ) := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          have hinner : (∑ ℓ ∈ Finset.range (lgStar S.card + 1), chgList L (x :: xs) u ℓ)
              = (∑ ℓ ∈ Finset.range (lgStar S.card + 1),
                  (if chargedIn L.toPSS x u ∧ lev L.sz u = ℓ then 1 else 0))
                + ∑ ℓ ∈ Finset.range (lgStar S.card + 1), chgList (L.find x) xs u ℓ := by
            rw [show (∑ ℓ ∈ Finset.range (lgStar S.card + 1), chgList L (x :: xs) u ℓ)
                = ∑ ℓ ∈ Finset.range (lgStar S.card + 1),
                    ((if chargedIn L.toPSS x u ∧ lev L.sz u = ℓ then 1 else 0)
                      + chgList (L.find x) xs u ℓ) from
              Finset.sum_congr rfl (fun ℓ _ => by simp only [chgList])]
            rw [Finset.sum_add_distrib]
          rw [hinner]
      _ = (∑ u ∈ S, ∑ ℓ ∈ Finset.range (lgStar S.card + 1),
              (if chargedIn L.toPSS x u ∧ lev L.sz u = ℓ then 1 else 0))
            + ∑ u ∈ S, ∑ ℓ ∈ Finset.range (lgStar S.card + 1),
                chgList (L.find x) xs u ℓ := Finset.sum_add_distrib
      _ = chargedCntIn S L.toPSS x + chgSumListIn S (L.find x) xs := by rw [h1', h2]
      _ = chgSumListIn S L (x :: xs) := rfl

/-- 一串查找：`depSum ≤ chgSumListIn + |l|·(2·log* |S| + 1)`。 -/
theorem depSumList_le_chgIn (L : LSS V) {S : Finset V} (hS : PInv S L) (l : List V)
    (hl : ∀ x ∈ l, x ∈ S) :
    depSumList L l ≤ chgSumListIn S L l + l.length * (2 * lgStar S.card + 1) := by
  induction l generalizing L with
  | nil => simp [depSumList, chgSumListIn]
  | cons x xs ih =>
    have hx : x ∈ S := hl x List.mem_cons_self
    have hxl : ∀ y ∈ xs, y ∈ S := fun y hy => hl y (List.mem_cons_of_mem x hy)
    have h1 : dep L.p L.acp x ≤ chargedCntIn S L.toPSS x + (2 * lgStar S.card + 1) :=
      LSS.dep_le_chargedCntIn_add L hS hx
    have h2 := ih (L.find x) (hS.find hx) hxl
    simp only [depSumList, chgSumListIn, List.length_cons]
    calc dep L.p L.acp x + depSumList (L.find x) xs
        ≤ (chargedCntIn S L.toPSS x + (2 * lgStar S.card + 1))
          + (chgSumListIn S (L.find x) xs
              + xs.length * (2 * lgStar S.card + 1)) := Nat.add_le_add h1 h2
      _ = chargedCntIn S L.toPSS x + chgSumListIn S (L.find x) xs
            + (xs.length + 1) * (2 * lgStar S.card + 1) := by ring

/-! ## 4. 轨迹层的 `S` 内总充电 -/

/-- 轨迹的 `S` 内总充电数。 -/
noncomputable def LTrace.chgTotInS {L L' : LSS V} (t : LTrace L L') (S : Finset V) : ℕ :=
  S.sum (fun u => ∑ ℓ ∈ Finset.range (lgStar S.card + 1), t.chg u ℓ)

/-- 轨迹的 `S` 内充电总数（按查找累加，`S` 口径）。 -/
noncomputable def LTrace.chgSumIn : {L L' : LSS V} → LTrace L L' → Finset V → ℕ
  | _, _, .nil _, _ => 0
  | _, _, .finds L l rest, S => chgSumListIn S L l + LTrace.chgSumIn rest S
  | _, _, .links L a b ha hb hab hle hcard rest, S => LTrace.chgSumIn rest S

/-- 轨迹上 `S` 外的点零充电。 -/
theorem LTrace.chg_eq_zero_off_S : ∀ {L L' : LSS V} (t : LTrace L L') {S : Finset V},
    t.good S → ∀ {u : V}, u ∉ S → ∀ ℓ, t.chg u ℓ = 0
  | _, _, .nil L, S, _, _, _, _ => rfl
  | _, _, .finds L l rest, S, h, u, hu, ℓ => by
    have hS : PInv S L := h.1
    have hl : ∀ x ∈ l, x ∈ S := h.2.1
    simp only [LTrace.chg]
    rw [chgList_eq_zero_off_S L hS l hl hu ℓ,
      LTrace.chg_eq_zero_off_S rest h.2.2 hu ℓ, Nat.zero_add]
  | _, _, .links L a b ha hb hab hle hcard rest, S, h, u, hu, ℓ => by
    simp only [LTrace.chg]
    exact LTrace.chg_eq_zero_off_S rest h.2 hu ℓ

/-- **每（`S` 内）顶点总充电 ≤ `2·tpow(末层)`**（非零项在窗口内，与 `S` 无关）。 -/
theorem LTrace.sum_chg_u_le_S {L L' : LSS V} (t : LTrace L L') (S : Finset V) (u : V) :
    (∑ ℓ ∈ Finset.range (lgStar S.card + 1), t.chg u ℓ)
      ≤ 2 * tpow (lev L'.sz u) := by
  calc (∑ ℓ ∈ Finset.range (lgStar S.card + 1), t.chg u ℓ)
      = ∑ ℓ ∈ Finset.range (lgStar S.card + 1),
          (if ℓ ≤ lev L'.sz u then t.chg u ℓ else 0) := by
        refine Finset.sum_congr rfl (fun ℓ _ => ?_)
        by_cases h : ℓ ≤ lev L'.sz u
        · rw [if_pos h]
        · rw [if_neg h, LTrace.chg_eq_zero_of_gt t (by omega)]
    _ ≤ ∑ ℓ ∈ Finset.range (lgStar S.card + 1),
          (if ℓ ≤ lev L'.sz u then tpow ℓ else 0) := by
        refine Finset.sum_le_sum (fun ℓ _ => ?_)
        by_cases h : ℓ ≤ lev L'.sz u
        · rw [if_pos h, if_pos h]
          exact LTrace.chg_le_tpow t u ℓ
        · rw [if_neg h, if_neg h]
    _ = ∑ ℓ ∈ (Finset.range (lgStar S.card + 1)).filter
            (fun ℓ => ℓ ≤ lev L'.sz u), tpow ℓ := by
        rw [Finset.sum_filter]
    _ ≤ ∑ ℓ ∈ Finset.range (lev L'.sz u + 1), tpow ℓ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro ℓ hℓ
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.mem_filter.mp hℓ).2
    _ ≤ 2 * tpow (lev L'.sz u) := sum_tpow_range_le_two_mul _

/-! ## 5. `S` 内的塔和与层类计数 -/

/-- `S` 内的层滤波就是 `levelClassIn`。 -/
theorem filter_lev_eq_levelClassIn {sz : V → ℕ} {S : Finset V} (ℓ : ℕ) :
    S.filter (fun i => lev sz i = ℓ) = levelClassIn sz S ℓ := by
  ext i
  rw [Finset.mem_filter, mem_levelClassIn]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- **`S` 内塔和按层拆**：`Σ_{u∈S} tpow (lev u) = Σ_ℓ #(levelClassIn ℓ)·tpow ℓ`。 -/
theorem sum_tpow_lev_S_eq {sz : V → ℕ} {S : Finset V}
    (hlevS : ∀ v ∈ S, lev sz v ≤ lgStar S.card) :
    (∑ u ∈ S, tpow (lev sz u))
      = ∑ ℓ ∈ Finset.range (lgStar S.card + 1), (levelClassIn sz S ℓ).card * tpow ℓ := by
  have hmap : ∀ u ∈ S, lev sz u ∈ Finset.range (lgStar S.card + 1) :=
    fun u hu => Finset.mem_range.mpr (Nat.lt_succ_of_le (hlevS u hu))
  have hfib := Finset.sum_fiberwise_of_maps_to (s := S)
    (t := Finset.range (lgStar S.card + 1)) (g := fun u => lev sz u)
    (f := fun u => tpow (lev sz u)) hmap
  rw [← hfib]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  show (∑ i ∈ S.filter (fun i => lev sz i = ℓ), tpow (lev sz i))
      = (levelClassIn sz S ℓ).card * tpow ℓ
  rw [filter_lev_eq_levelClassIn (sz := sz) (S := S) ℓ]
  rw [Finset.sum_congr rfl (fun i hi => by rw [(mem_levelClassIn.mp hi).1])]
  rw [Finset.sum_const, smul_eq_mul]

/-- `S` 内层类计数逐层求和：`Σ_ℓ #·tpow ℓ ≤ 2|S|·(log*|S|+1)`。 -/
theorem LSS.sum_levelClassIn_mul_le (L : LSS V) {S : Finset V} (hS : PInv S L) :
    (∑ ℓ ∈ Finset.range (lgStar S.card + 1), (levelClassIn L.sz S ℓ).card * tpow ℓ)
      ≤ 2 * S.card * (lgStar S.card + 1) := by
  have h1 : (∑ ℓ ∈ Finset.range (lgStar S.card + 1), (levelClassIn L.sz S ℓ).card * tpow ℓ)
      ≤ ∑ _ℓ ∈ Finset.range (lgStar S.card + 1), 2 * S.card :=
    Finset.sum_le_sum (fun ℓ _ => LSS.levelClassIn_card_mul_le L hS ℓ)
  have h2 : (∑ _ℓ ∈ Finset.range (lgStar S.card + 1), 2 * S.card)
      = 2 * S.card * (lgStar S.card + 1) := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  omega

/-- **`S` 内总充电界**：`chgTotInS ≤ 4|S|(log*|S|+1)`。 -/
theorem LTrace.chgTotInS_le {L L' : LSS V} (t : LTrace L L') {S : Finset V}
    (hg : t.good S) :
    t.chgTotInS S ≤ 4 * S.card * (lgStar S.card + 1) := by
  have hS' : PInv S L' := t.good_final hg
  unfold LTrace.chgTotInS
  calc S.sum (fun u => ∑ ℓ ∈ Finset.range (lgStar S.card + 1), t.chg u ℓ)
      ≤ S.sum (fun u => 2 * tpow (lev L'.sz u)) :=
        Finset.sum_le_sum (fun u _ => t.sum_chg_u_le_S S u)
    _ = 2 * S.sum (fun u => tpow (lev L'.sz u)) := by
        rw [Finset.mul_sum]
    _ = 2 * (∑ ℓ ∈ Finset.range (lgStar S.card + 1),
            (levelClassIn L'.sz S ℓ).card * tpow ℓ) := by
        rw [sum_tpow_lev_S_eq (sz := L'.sz) (S := S)
          (fun v hv => LSS.lev_le_lgStar_of_PInv L' hS' hv)]
    _ ≤ 2 * (2 * S.card * (lgStar S.card + 1)) :=
        Nat.mul_le_mul_left _ (LSS.sum_levelClassIn_mul_le L' hS')
    _ = 4 * S.card * (lgStar S.card + 1) := by ring

/-! ## 6. 双重和一致与最终代价界 -/

/-- **双重和一致**：`chgTotInS = chgSumIn`（`S` 外零充电，`S` 内逐个对齐）。 -/
theorem LTrace.chgTotInS_eq_chgSumIn : ∀ {L L' : LSS V} (t : LTrace L L') {S : Finset V},
    t.good S → t.chgTotInS S = t.chgSumIn S
  | _, _, .nil L, S, _ => by simp [LTrace.chgTotInS, LTrace.chgSumIn, LTrace.chg]
  | _, _, .finds L l rest, S, h => by
    have hS : PInv S L := h.1
    have hl : ∀ x ∈ l, x ∈ S := h.2.1
    have h1 := sum_chgList_eq_S L hS l hl
    have h2 := LTrace.chgTotInS_eq_chgSumIn rest h.2.2
    simp only [LTrace.chgTotInS, LTrace.chgSumIn, LTrace.chg]
    have hstep : ∀ u, (∑ ℓ ∈ Finset.range (lgStar S.card + 1),
        (chgList L l u ℓ + rest.chg u ℓ))
        = (∑ ℓ ∈ Finset.range (lgStar S.card + 1), chgList L l u ℓ)
          + ∑ ℓ ∈ Finset.range (lgStar S.card + 1), rest.chg u ℓ :=
      fun u => Finset.sum_add_distrib
    have h2' : (∑ x ∈ S, ∑ ℓ ∈ Finset.range (lgStar S.card + 1), rest.chg x ℓ)
        = rest.chgSumIn S := h2
    simp only [hstep]
    rw [Finset.sum_add_distrib, h1, h2']
  | _, _, .links L a b ha hb hab hle hcard rest, S, h => by
    have h2 := LTrace.chgTotInS_eq_chgSumIn rest h.2
    simp only [LTrace.chgTotInS, LTrace.chgSumIn, LTrace.chg]
    exact h2

/-- 轨迹的链长由 `S` 内充电与 `len` 控制。 -/
theorem LTrace.depSum_le_chgSumIn_add : ∀ {L L' : LSS V} (t : LTrace L L')
    {S : Finset V}, t.good S →
    t.depSum ≤ t.chgSumIn S + t.len * (2 * lgStar S.card + 1)
  | _, _, .nil L, S, _ => by simp [LTrace.depSum, LTrace.chgSumIn, LTrace.len]
  | _, _, .finds L l rest, S, h => by
    have h1 := depSumList_le_chgIn L h.1 l h.2.1
    have h2 := LTrace.depSum_le_chgSumIn_add rest h.2.2
    simp only [LTrace.depSum, LTrace.chgSumIn, LTrace.len]
    calc depSumList L l + rest.depSum
        ≤ (chgSumListIn S L l + l.length * (2 * lgStar S.card + 1))
          + (rest.chgSumIn S + rest.len * (2 * lgStar S.card + 1)) :=
          Nat.add_le_add h1 h2
      _ = chgSumListIn S L l + rest.chgSumIn S
            + (l.length + rest.len) * (2 * lgStar S.card + 1) := by ring
  | _, _, .links L a b ha hb hab hle hcard rest, S, h => by
    have h2 := LTrace.depSum_le_chgSumIn_add rest h.2
    simp only [LTrace.depSum, LTrace.chgSumIn, LTrace.len]
    calc rest.depSum ≤ rest.chgSumIn S + rest.len * (2 * lgStar S.card + 1) := h2
      _ ≤ rest.chgSumIn S + (1 + rest.len) * (2 * lgStar S.card + 1) := by
          apply Nat.add_le_add_left
          apply Nat.mul_le_mul_right
          omega

/-- **最终合成（`S` 口径）**：`cost ≤ 4|S|(log*|S|+1) + len·(2·log*|S|+3)`。 -/
theorem LTrace.cost_le_logStar_S {L L' : LSS V} (t : LTrace L L') {S : Finset V}
    (hg : t.good S) :
    t.cost ≤ 4 * S.card * (lgStar S.card + 1) + t.len * (2 * lgStar S.card + 3) := by
  have h1 := LTrace.cost_le_depSum_add t
  have h2 := LTrace.depSum_le_chgSumIn_add t hg
  have h3 := LTrace.chgTotInS_le t hg
  have h4 := LTrace.chgTotInS_eq_chgSumIn t hg
  rw [← h4] at h2
  calc t.cost ≤ t.depSum + 2 * t.len := h1
    _ ≤ (t.chgTotInS S + t.len * (2 * lgStar S.card + 1)) + 2 * t.len :=
        Nat.add_le_add h2 (Nat.le_refl _)
    _ = t.chgTotInS S + t.len * (2 * lgStar S.card + 3) := by ring
    _ ≤ 4 * S.card * (lgStar S.card + 1) + t.len * (2 * lgStar S.card + 3) :=
        Nat.add_le_add h3 (Nat.le_refl _)

/-! ## 7. 非空实例 -/

/-- 空轨迹在平坦态上满足 `good`（`PInv univ` 自动）。 -/
theorem demo_nil_good : (LTrace.nil (initLSS (V := Fin 2))).good Finset.univ :=
  PInv.univ _

/-- 空轨迹的代价界实例。 -/
theorem demo_nil_cost_le :
    (LTrace.nil (initLSS (V := Fin 2))).cost
      ≤ 4 * (Finset.univ : Finset (Fin 2)).card *
          (lgStar (Finset.univ : Finset (Fin 2)).card + 1)
        + (LTrace.nil (initLSS (V := Fin 2))).len *
            (2 * lgStar (Finset.univ : Finset (Fin 2)).card + 3) :=
  LTrace.cost_le_logStar_S _ demo_nil_good

/-- 一次两元素查找的轨迹在平坦态上满足 `good`（非空轨迹实例）。 -/
theorem demo_find_good :
    (LTrace.finds (initLSS (V := Fin 2)) [(0 : Fin 2), 1]
      (LTrace.nil ((initLSS (V := Fin 2)).runFind [(0 : Fin 2), 1]))).good Finset.univ := by
  refine ⟨PInv.univ _, (fun _ _ => Finset.mem_univ _), ?_⟩
  exact PInv.runFind (PInv.univ (initLSS (V := Fin 2))) [(0 : Fin 2), 1]
    (fun _ _ => Finset.mem_univ _)

/-- 一次两元素查找的代价界实例。 -/
theorem demo_find_cost_le :
    (LTrace.finds (initLSS (V := Fin 2)) [(0 : Fin 2), 1]
      (LTrace.nil ((initLSS (V := Fin 2)).runFind [(0 : Fin 2), 1]))).cost
      ≤ 4 * (Finset.univ : Finset (Fin 2)).card *
          (lgStar (Finset.univ : Finset (Fin 2)).card + 1)
        + (LTrace.finds (initLSS (V := Fin 2)) [(0 : Fin 2), 1]
            (LTrace.nil ((initLSS (V := Fin 2)).runFind [(0 : Fin 2), 1]))).len *
            (2 * lgStar (Finset.univ : Finset (Fin 2)).card + 3) :=
  LTrace.cost_le_logStar_S _ demo_find_good

end Session

end DLMST
