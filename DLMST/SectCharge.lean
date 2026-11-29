import DLMST.FinalCharge
import DLMST.SectCount

/-!
# 第四百七十批：端口集 `S` 上的逐查找充电（SectCharge）

边界（ii）收紧（`log₂ → log*`）的第二块：把第 424–431 批的**逐查找充电账**
（`chargedIn`／`sameLevAt`／`sameLevCount`／`dep ≤ 充电数 + 2·log* + 1`）
整套限制到端口集 `S` 上——`log* |V|` 换成 `log* |S|`。

分层：共享引理在裸 `PSS` 上、假设只写「`S` 闭合」「轨道层 ≤ `log* |S|」；
`LSS` 包装从 `PInv S L` + `x ∈ S` 直接给出这些假设（第 469 批的 `lev_le_lgStar_of_PInv`
与 `orbit_mem_of_closed`）：

* **`chargedIn_mem_of_PInv`**：充电的目标点必在 `S`（轨道成员）；
* `chargedAtIn`／`chargedCntIn`：把充电事件再按 `u ∈ S` 过滤的计数；
* **`sameLevAt_le_chargedAtIn_add`**：第 `ℓ` 层同层步 ≤ 该层（`S` 内）充电数 + 1
  （照抄第 431 批的轨道单射证明，像点补上「像落在 `S`」一条）；
* **`chargedCntIn_eq_sum_chargedAtIn`**：按自身层纤维化（上界用 `lgStar |S|`）；
* **`sameLevCount_eq_sum_S`**：同层步总数 = 按 `ℓ < log* |S| + 1` 的层和；
* **`riseStepCount_le_of_top`**（一般形）与 **`riseStepCount_le_lgStar_S`**；
* **`sameLevCount_le_chargedCntIn`**：同层步 ≤ `S` 内充电数 + `(log* |S| + 1)`；
* **`dep_le_chargedCntIn_add`**：`dep ≤ chargedCntIn + (2·log* |S| + 1)`；
* `chargedCntIn_le_card`：`S` 内充电数 ≤ `|S|`。

**边界（诚实）**：本批是**逐查找**账；轨迹级求和（`chg` 在 `S` 外的消失、
`chgTotInS ≤ 4|S|(log*|S|+1)`、代价界）与扫描层（`BudgetP`）的换装
（第 471–472 批）**未写**。机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. 充电事件的 `S`-成员性与 `S` 内计数 -/

/-- 充电的目标点必在 `S`（它在 `x` 的轨道上，而轨道留在 `S`）。 -/
theorem chargedIn_mem_of_PInv (L : LSS V) {S : Finset V} (hS : PInv S L) {x u : V}
    (hx : x ∈ S) (hc : chargedIn L.toPSS x u) : u ∈ S := by
  obtain ⟨k, _, hku, _⟩ := hc
  rw [← hku]
  exact orbit_mem_of_closed hS.p_closed hx k

/-- 一次查找中第 `ℓ` 层、目标在 `S` 内的充电顶点数。 -/
noncomputable def chargedAtIn (S : Finset V) (St : PSS V) (x : V) (ℓ : ℕ) : ℕ :=
  (Finset.univ.filter (fun u => chargedIn St x u ∧ lev St.sz u = ℓ ∧ u ∈ S)).card

/-- 一次查找中目标在 `S` 内的充电顶点总数。 -/
noncomputable def chargedCntIn (S : Finset V) (St : PSS V) (x : V) : ℕ :=
  (Finset.univ.filter (fun u => chargedIn St x u ∧ u ∈ S)).card

theorem chargedAtIn_eq_sum (S : Finset V) (St : PSS V) (x : V) (ℓ : ℕ) :
    chargedAtIn S St x ℓ
      = ∑ u : V, (if chargedIn St x u ∧ lev St.sz u = ℓ ∧ u ∈ S then 1 else 0) := by
  unfold chargedAtIn
  rw [Finset.card_filter]

theorem chargedCntIn_eq_sum (S : Finset V) (St : PSS V) (x : V) :
    chargedCntIn S St x = ∑ u : V, (if chargedIn St x u ∧ u ∈ S then 1 else 0) := by
  unfold chargedCntIn
  rw [Finset.card_filter]

/-- `S` 内充电数不超过 `|S|`。 -/
theorem chargedCntIn_le_card (S : Finset V) (St : PSS V) (x : V) :
    chargedCntIn S St x ≤ S.card := by
  unfold chargedCntIn
  have hsub : Finset.univ.filter (fun u => chargedIn St x u ∧ u ∈ S) ⊆ S := by
    intro u hu
    exact (Finset.mem_filter.mp hu).2.2
  exact Finset.card_le_card hsub

/-! ## 2. 每层同层步 ≤ `S` 内充电数 + 1 -/

/-- **每层同层步的 `S` 内充电界**：第 `ℓ` 层同层步 ≤ 该层（`S` 内）充电数 + 1。 -/
theorem sameLevAt_le_chargedAtIn_add (St : PSS V) {S : Finset V}
    (hcl : ∀ v ∈ S, St.p v ∈ S) {x : V} (hx : x ∈ S) (ℓ : ℕ) :
    sameLevAt St x ℓ ≤ chargedAtIn S St x ℓ + 1 := by
  have hcard : sameLevAt St x ℓ
      = ((Finset.range (dep St.p St.ac x)).filter (fun k =>
          lev St.sz (orbit St.p k x) = lev St.sz (orbit St.p (k + 1) x)
            ∧ lev St.sz (orbit St.p k x) = ℓ)).card := by
    rw [sameLevAt, countP_eq_card_filter]
  by_cases hz : dep St.p St.ac x = 0
  · rw [hcard, hz, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    omega
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hsplit : ((Finset.range (d + 1)).filter (fun k =>
        lev St.sz (orbit St.p k x) = lev St.sz (orbit St.p (k + 1) x)
          ∧ lev St.sz (orbit St.p k x) = ℓ)).card
        ≤ ((Finset.range d).filter (fun k =>
            lev St.sz (orbit St.p k x) = lev St.sz (orbit St.p (k + 1) x)
              ∧ lev St.sz (orbit St.p k x) = ℓ)).card + 1 := by
      have hsub : (Finset.range (d + 1)).filter (fun k =>
          lev St.sz (orbit St.p k x) = lev St.sz (orbit St.p (k + 1) x)
            ∧ lev St.sz (orbit St.p k x) = ℓ)
          ⊆ insert d ((Finset.range d).filter (fun k =>
              lev St.sz (orbit St.p k x) = lev St.sz (orbit St.p (k + 1) x)
                ∧ lev St.sz (orbit St.p k x) = ℓ)) := by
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
          lev St.sz (orbit St.p k x) = lev St.sz (orbit St.p (k + 1) x)
            ∧ lev St.sz (orbit St.p k x) = ℓ)).card
          ≤ (insert d ((Finset.range d).filter (fun k =>
              lev St.sz (orbit St.p k x) = lev St.sz (orbit St.p (k + 1) x)
                ∧ lev St.sz (orbit St.p k x) = ℓ))).card := Finset.card_le_card hsub
        _ ≤ ((Finset.range d).filter (fun k =>
              lev St.sz (orbit St.p k x) = lev St.sz (orbit St.p (k + 1) x)
                ∧ lev St.sz (orbit St.p k x) = ℓ)).card + 1 := Finset.card_insert_le _ _
    have hsle : ((Finset.range d).filter (fun k =>
        lev St.sz (orbit St.p k x) = lev St.sz (orbit St.p (k + 1) x)
          ∧ lev St.sz (orbit St.p k x) = ℓ)).card ≤ chargedAtIn S St x ℓ := by
      unfold chargedAtIn
      refine Finset.card_le_card_of_injOn (fun k => orbit St.p k x) ?_ ?_
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨hkd, hlev, hℓk⟩ := hk
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨by simp, ?_, hℓk, orbit_mem_of_closed hcl hx k⟩
        refine ⟨k, ?_, rfl, ?_⟩
        · rw [hd]
          omega
        · change lev St.sz (orbit St.p k x) = lev St.sz (St.p (orbit St.p k x))
          rw [← orbit_succ St.p k x]
          exact hlev
      · intro k hk k' hk' hkk'
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk hk'
        exact orbit_inj_le_dep St.ac (by rw [hd]; omega) (by rw [hd]; omega) hkk'
    rw [hcard, hd]
    exact hsplit.trans (Nat.add_le_add_right hsle 1)

/-! ## 3. 按自身层纤维化（`log* |S|` 上界） -/

/-- **按自身层纤维化（`S` 内）**：`chargedCntIn = Σ_{ℓ ≤ log* |S|} chargedAtIn ℓ`。 -/
theorem chargedCntIn_eq_sum_chargedAtIn (St : PSS V) {S : Finset V}
    (hlevS : ∀ v ∈ S, lev St.sz v ≤ lgStar S.card) (x : V) :
    chargedCntIn S St x
      = ∑ ℓ ∈ Finset.range (lgStar S.card + 1), chargedAtIn S St x ℓ := by
  rw [chargedCntIn_eq_sum]
  have hexp : ∀ ℓ, chargedAtIn S St x ℓ
      = ∑ u : V, (if chargedIn St x u ∧ lev St.sz u = ℓ ∧ u ∈ S then 1 else 0) :=
    chargedAtIn_eq_sum S St x
  simp only [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  by_cases hP : chargedIn St x u ∧ u ∈ S
  · have hsum : (∑ ℓ ∈ Finset.range (lgStar S.card + 1),
        (if chargedIn St x u ∧ lev St.sz u = ℓ ∧ u ∈ S then 1 else 0))
        = ∑ ℓ ∈ Finset.range (lgStar S.card + 1),
            (if lev St.sz u = ℓ then 1 else 0) := by
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      by_cases hL : lev St.sz u = ℓ
      · rw [if_pos (show chargedIn St x u ∧ lev St.sz u = ℓ ∧ u ∈ S from
          ⟨hP.1, hL, hP.2⟩), if_pos hL]
      · rw [if_neg (show ¬ (chargedIn St x u ∧ lev St.sz u = ℓ ∧ u ∈ S) from
          fun h => hL h.2.1), if_neg hL]
    have hval : (∑ ℓ ∈ Finset.range (lgStar S.card + 1),
        (if lev St.sz u = ℓ then 1 else 0)) = 1 := by
      have hmem : lev St.sz u ∈ Finset.range (lgStar S.card + 1) := by
        rw [Finset.mem_range]
        have hle := hlevS u hP.2
        omega
      have hs := Finset.sum_eq_single (s := Finset.range (lgStar S.card + 1))
        (a := lev St.sz u) (f := fun ℓ => (if lev St.sz u = ℓ then 1 else 0))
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
    exact hP ⟨hcon.1, hcon.2.2⟩

/-! ## 4. 同层步总数按 `log* |S|` 拆层 -/

/-- **同层步总数按层求和（`S` 口径）**：`sameLevCount = Σ_{ℓ ≤ log* |S|} sameLevAt ℓ`。 -/
theorem sameLevCount_eq_sum_S (St : PSS V) {S : Finset V} {x : V}
    (hlevO : ∀ k, lev St.sz (orbit St.p k x) ≤ lgStar S.card) :
    sameLevCount St x
      = ∑ ℓ ∈ Finset.range (lgStar S.card + 1), sameLevAt St x ℓ := by
  unfold sameLevCount sameLevAt
  refine countP_eq_sum_range
    (Q := fun k => lev St.sz (orbit St.p k x) = lev St.sz (orbit St.p (k + 1) x))
    (f := fun k => lev St.sz (orbit St.p k x))
    (B := lgStar S.card + 1) (fun k _ => ?_)
  have h1 := hlevO k
  omega

/-- **升层步的一般上界**：顶端层 ≤ `B` ⟹ 升层步 ≤ `B`。 -/
theorem riseStepCount_le_of_top (St : PSS V) (x : V) {B : ℕ}
    (hB : lev St.sz (orbit St.p (dep St.p St.ac x) x) ≤ B) :
    riseStepCount St x ≤ B := by
  have hmono : ∀ k < dep St.p St.ac x,
      lev St.sz (orbit St.p k x) ≤ lev St.sz (orbit St.p (k + 1) x) :=
    fun k _ => lev_orbit_mono St x (Nat.le_succ k)
  have hrec := riseCount_le hmono
  have hle : riseStepCount St x
      ≤ riseCount (fun i => lev St.sz (orbit St.p i x)) (dep St.p St.ac x) := by
    unfold riseStepCount
    exact countP_le_riseCount
      (fun k => lev St.sz (orbit St.p k x) < lev St.sz (orbit St.p (k + 1) x))
      (fun _ _ hk => hk)
  omega

/-- **同层步的 `S` 内充电界**：`sameLevCount ≤ chargedCntIn + (log* |S| + 1)`。 -/
theorem sameLevCount_le_chargedCntIn (St : PSS V) {S : Finset V} {x : V}
    (hcl : ∀ v ∈ S, St.p v ∈ S) (hx : x ∈ S)
    (hlevS : ∀ v ∈ S, lev St.sz v ≤ lgStar S.card)
    (hlevO : ∀ k, lev St.sz (orbit St.p k x) ≤ lgStar S.card) :
    sameLevCount St x ≤ chargedCntIn S St x + (lgStar S.card + 1) := by
  rw [sameLevCount_eq_sum_S St hlevO]
  calc (∑ ℓ ∈ Finset.range (lgStar S.card + 1), sameLevAt St x ℓ)
      ≤ ∑ ℓ ∈ Finset.range (lgStar S.card + 1), (chargedAtIn S St x ℓ + 1) :=
        Finset.sum_le_sum (fun ℓ _ => sameLevAt_le_chargedAtIn_add St hcl hx ℓ)
    _ = (∑ ℓ ∈ Finset.range (lgStar S.card + 1), chargedAtIn S St x ℓ)
          + ∑ ℓ ∈ Finset.range (lgStar S.card + 1), (1 : ℕ) :=
        Finset.sum_add_distrib
    _ = chargedCntIn S St x + (lgStar S.card + 1) := by
        rw [← chargedCntIn_eq_sum_chargedAtIn St hlevS x, Finset.sum_const, Finset.card_range]
        simp

/-- **逐查找链长的 `S` 内充电界**：`dep ≤ chargedCntIn + (2·log* |S| + 1)`。 -/
theorem dep_le_chargedCntIn_add (St : PSS V) {S : Finset V} {x : V}
    (hcl : ∀ v ∈ S, St.p v ∈ S) (hx : x ∈ S)
    (hlevS : ∀ v ∈ S, lev St.sz v ≤ lgStar S.card)
    (hlevO : ∀ k, lev St.sz (orbit St.p k x) ≤ lgStar S.card) :
    dep St.p St.ac x ≤ chargedCntIn S St x + (2 * lgStar S.card + 1) := by
  have htop : lev St.sz (orbit St.p (dep St.p St.ac x) x) ≤ lgStar S.card :=
    hlevO _
  have h1 : dep St.p St.ac x ≤ sameLevCount St x + lgStar S.card := by
    have hs := sameLev_add_rise St x
    have hr := riseStepCount_le_of_top St x htop
    omega
  have h2 := sameLevCount_le_chargedCntIn St hcl hx hlevS hlevO
  omega

/-! ## 5. `LSS` 包装（由 `PInv S L` + `x ∈ S` 直接给出） -/

/-- 轨道点的层不超过 `lgStar |S|`（`PInv` 下）。 -/
theorem LSS.lev_orbit_le_S (L : LSS V) {S : Finset V} (hS : PInv S L) {x : V}
    (hx : x ∈ S) (k : ℕ) : lev L.toPSS.sz (orbit L.toPSS.p k x) ≤ lgStar S.card :=
  LSS.lev_le_lgStar_of_PInv L hS (orbit_mem_of_closed hS.p_closed hx k)

/-- `PInv` 下：`S` 内点的层 ≤ `lgStar |S|`（对 `toPSS.sz` 表述）。 -/
theorem LSS.lev_le_lgStar_S (L : LSS V) {S : Finset V} (hS : PInv S L) :
    ∀ v ∈ S, lev L.toPSS.sz v ≤ lgStar S.card :=
  fun _v hv => LSS.lev_le_lgStar_of_PInv L hS hv

/-- `PInv` 下：第 `ℓ` 层同层步 ≤ 该层（`S` 内）充电数 + 1。 -/
theorem LSS.sameLevAt_le_chargedAtIn_add (L : LSS V) {S : Finset V} (hS : PInv S L)
    {x : V} (hx : x ∈ S) (ℓ : ℕ) :
    sameLevAt L.toPSS x ℓ ≤ chargedAtIn S L.toPSS x ℓ + 1 :=
  _root_.DLMST.Session.sameLevAt_le_chargedAtIn_add L.toPSS hS.p_closed hx ℓ

/-- `PInv` 下：按自身层纤维化（`S` 口径）。 -/
theorem LSS.chargedCntIn_eq_sum_chargedAtIn (L : LSS V) {S : Finset V} (hS : PInv S L)
    (x : V) :
    chargedCntIn S L.toPSS x
      = ∑ ℓ ∈ Finset.range (lgStar S.card + 1), chargedAtIn S L.toPSS x ℓ :=
  _root_.DLMST.Session.chargedCntIn_eq_sum_chargedAtIn L.toPSS (LSS.lev_le_lgStar_S L hS) x

/-- `PInv` 下：同层步总数按 `ℓ < log* |S| + 1` 拆层。 -/
theorem LSS.sameLevCount_eq_sum_S (L : LSS V) {S : Finset V} (hS : PInv S L) {x : V}
    (hx : x ∈ S) :
    sameLevCount L.toPSS x
      = ∑ ℓ ∈ Finset.range (lgStar S.card + 1), sameLevAt L.toPSS x ℓ :=
  _root_.DLMST.Session.sameLevCount_eq_sum_S L.toPSS (LSS.lev_orbit_le_S L hS hx)

/-- `PInv` 下：升层步 ≤ `log* |S|`。 -/
theorem LSS.riseStepCount_le_lgStar_S (L : LSS V) {S : Finset V} (hS : PInv S L) {x : V}
    (hx : x ∈ S) : riseStepCount L.toPSS x ≤ lgStar S.card :=
  riseStepCount_le_of_top L.toPSS x (LSS.lev_orbit_le_S L hS hx _)

/-- `PInv` 下：同层步 ≤ `S` 内充电数 + `(log* |S| + 1)`。 -/
theorem LSS.sameLevCount_le_chargedCntIn (L : LSS V) {S : Finset V} (hS : PInv S L) {x : V}
    (hx : x ∈ S) :
    sameLevCount L.toPSS x ≤ chargedCntIn S L.toPSS x + (lgStar S.card + 1) :=
  _root_.DLMST.Session.sameLevCount_le_chargedCntIn L.toPSS hS.p_closed hx
    (LSS.lev_le_lgStar_S L hS) (LSS.lev_orbit_le_S L hS hx)

/-- `PInv` 下：`dep ≤ chargedCntIn + (2·log* |S| + 1)`。 -/
theorem LSS.dep_le_chargedCntIn_add (L : LSS V) {S : Finset V} (hS : PInv S L) {x : V}
    (hx : x ∈ S) :
    dep L.toPSS.p L.toPSS.ac x ≤ chargedCntIn S L.toPSS x + (2 * lgStar S.card + 1) :=
  _root_.DLMST.Session.dep_le_chargedCntIn_add L.toPSS hS.p_closed hx
    (LSS.lev_le_lgStar_S L hS) (LSS.lev_orbit_le_S L hS hx)

/-! ## 6. 非空实例 -/

/-- 平坦态（`Fin 2` 恒等）上的链长-充电界实例。 -/
theorem demo_flat_dep (x : Fin 2) :
    dep (initLSS (V := Fin 2)).toPSS.p (initLSS (V := Fin 2)).toPSS.ac x
      ≤ chargedCntIn Finset.univ (initLSS (V := Fin 2)).toPSS x
        + (2 * lgStar (Finset.univ : Finset (Fin 2)).card + 1) :=
  LSS.dep_le_chargedCntIn_add (initLSS (V := Fin 2)) (PInv.univ _) (Finset.mem_univ x)

/-- 任意状态：`S` 内充电数 ≤ `|S|`（`Fin 4` 全集实例，数值形）。 -/
theorem demo_charged_le (St : PSS (Fin 4)) (x : Fin 4) :
    chargedCntIn Finset.univ St x ≤ 4 := by
  have h := chargedCntIn_le_card Finset.univ St x
  rwa [Finset.card_univ, Fintype.card_fin] at h

end Session

end DLMST
