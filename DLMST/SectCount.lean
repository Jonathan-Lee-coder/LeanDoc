import DLMST.BudgetP
import DLMST.LevelCard

/-!
# 第四百六十九批：端口集 `S` 上的静态秩/层计数（SectCount）

边界（ii）收紧（`log₂ → log*`）的第一块：把第 396/397/426 批的**秩计数**与**层类几何衰减**
整套限制到端口集 `S` 上——全集 `|V|` 换成 `S.card`。需要的输入全部从 `PInv`
（`BudgetP`）导出，不需要任何新假设：

* **`fix_of_pfix`**：`Shortcut f p` + `OrbitAcyclic f` 下 `p w = w ⟹ f w = w`
  （快捷层的根自动是冻结层的根）；
* **`pfix_off`**：`PInv` 的非根条件给出 `w ∉ S ⟹ p w = w`；
* **`desc_subset_of_mem`**：`q ∈ S` ⟹ `desc f q ⊆ S`
  （`w ∉ S` 时 `f w = w`，从 `w` 出发的轨道恒为 `w`，故不可能到达 `q`）；
* **`sz_le_card_of_mem`**：`q ∈ S` ⟹ `sz q ≤ S.card`（`MassInv` + 上一条）；
* `rootsIn`（`S` 内的 `f`-根）与其成员刻画、**`rootsIn_biUnion`**
  （`S = ⋃_{rootsIn} desc f`）与 **`rootsIn_sum_eq`**（`Σ_{rootsIn} sz = S.card`）；
* `rankClassIn`（`S` 内秩 `log₂ = r` 的点）、**`rankClassIn_sum_le`**
  （后代不交 + 后代落 `S` ⟹ 规模总和 `≤ S.card`）、
  **`rankClassIn_card_mul_le`**（`card · 2^r ≤ S.card`）与 **`rankClassIn_card_le`**；
* `levelClassIn`（`S` 内层恰为 `ℓ` 的点）、**`levelClassIn_card_mul_le`**
  （`card · tpow ℓ ≤ 2 · S.card`，照抄第 426 批的 `a₀`-拆分证明，尾部换成 `rankClassIn_card_le`）；
* **`lev_le_lgStar_finset`**：`sz v ≤ S.card` ⟹ `lev sz v ≤ lgStar S.card`；
* `LSS` 包装：以上全部由 `PInv S L` 直接给出（无额外假设）；
* 非空实例：`Fin 4` 常函数（`S = univ`）与 `initLSS`（`S ⊊ V`，`S = {0,1}`）。

**边界（诚实）**：本批只做**静态计数**；逐查找/轨迹层的 `S` 充电与最终
`cost ≤ 4|S|(log*|S|+1) + len·(2log*|S|+3)` 形（第 470–472 批）**未写**。
机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. 固定点传递与 `S`-闭包 -/

/-- **固定点从快捷层传回冻结层**：`p w = w` 且 `p` 是 `f` 的快捷 ⟹ `f w = w`。 -/
theorem fix_of_pfix {f p : V → V} (hac : OrbitAcyclic f) (hsc : Shortcut f p) {w : V}
    (hw : p w = w) : f w = w := by
  obtain ⟨k, hk1, hk⟩ := hsc w
  exact hac w k (by omega) (hk.trans hw)

/-- 自身固定的点，其轨道恒不动。 -/
theorem orbit_eq_of_self {p : V → V} {w : V} (hw : p w = w) (k : ℕ) :
    orbit p k w = w := by
  induction k with
  | zero => rw [orbit_zero]
  | succ k ih => rw [orbit_succ, ih, hw]

/-- **后代集合落在 `S` 内**：`q ∈ S`，`S` 之外的点都是快捷层根。 -/
theorem desc_subset_of_mem {f p : V → V} {S : Finset V} (hac : OrbitAcyclic f)
    (hsc : Shortcut f p) (hpn : ∀ w, w ∉ S → p w = w) {q : V} (hq : q ∈ S) :
    desc f q ⊆ S := by
  intro w hw
  by_contra hwS
  rw [mem_desc] at hw
  obtain ⟨k, hk⟩ := hw
  have hfw : f w = w := fix_of_pfix hac hsc (hpn w hwS)
  rw [orbit_eq_of_self hfw k] at hk
  exact hwS (hk ▸ hq)

/-- `S` 内点的规模不超过 `S.card`。 -/
theorem sz_le_card_of_mem {f p : V → V} {sz : V → ℕ} {S : Finset V}
    (hac : OrbitAcyclic f) (hsc : Shortcut f p) (hpn : ∀ w, w ∉ S → p w = w)
    (hmass : MassInv f sz) {q : V} (hq : q ∈ S) : sz q ≤ S.card := by
  rw [hmass q]
  exact Finset.card_le_card (desc_subset_of_mem hac hsc hpn hq)

/-! ## 2. `S` 内的根与划分 -/

/-- `S` 内的 `f`-根集。 -/
def rootsIn (p : V → V) (S : Finset V) : Finset V :=
  (roots p).filter (fun v => v ∈ S)

/-- `rootsIn` 的成员刻画。 -/
theorem mem_rootsIn {p : V → V} {S : Finset V} {v : V} :
    v ∈ rootsIn p S ↔ (p v = v ∧ v ∈ S) := by
  rw [rootsIn, Finset.mem_filter, roots, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Finset.mem_univ _, h.1⟩, h.2⟩⟩

/-- **`S` 内的根划分 `S`**：`S = ⋃_{r ∈ rootsIn} desc f r`。 -/
theorem rootsIn_biUnion {f p : V → V} {S : Finset V} (hac : OrbitAcyclic f)
    (hsc : Shortcut f p) (hpn : ∀ w, w ∉ S → p w = w)
    (hfc : ∀ v ∈ S, f v ∈ S) :
    (rootsIn f S).biUnion (desc f) = S := by
  apply Finset.Subset.antisymm
  · intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨u, hu, hwu⟩ := hw
    exact desc_subset_of_mem hac hsc hpn (mem_rootsIn.mp hu).2 hwu
  · intro w hw
    rw [Finset.mem_biUnion]
    refine ⟨rootO f hac w, ?_, desc_rootO_self hac w⟩
    rw [mem_rootsIn]
    exact ⟨rootO_fix hac w, rootO_mem_of_closed hac hfc hw⟩

/-- **`S` 内根规模总和 = `|S|`**：`Σ_{rootsIn} sz = S.card`。 -/
theorem rootsIn_sum_eq {f p : V → V} {sz : V → ℕ} {S : Finset V} (hac : OrbitAcyclic f)
    (hsc : Shortcut f p) (hpn : ∀ w, w ∉ S → p w = w)
    (hfc : ∀ v ∈ S, f v ∈ S) (hmass : MassInv f sz) :
    (rootsIn f S).sum sz = S.card := by
  have hpd : (↑(rootsIn f S) : Set V).PairwiseDisjoint (desc f) := by
    intro a ha b hb hne
    exact desc_disjoint_roots (mem_rootsIn.mp ha).1 (mem_rootsIn.mp hb).1 hne
  have hcard : ((rootsIn f S).biUnion (desc f)).card
      = (rootsIn f S).sum (fun v => (desc f v).card) :=
    Finset.card_biUnion hpd
  calc (rootsIn f S).sum sz = (rootsIn f S).sum (fun v => (desc f v).card) := by
        apply Finset.sum_congr rfl
        intro v _
        exact hmass v
    _ = ((rootsIn f S).biUnion (desc f)).card := hcard.symm
    _ = S.card := by rw [rootsIn_biUnion hac hsc hpn hfc]

/-! ## 3. `S` 内的秩计数 -/

/-- `S` 内秩 `log₂ (sz v) = r` 的点。 -/
noncomputable def rankClassIn (sz : V → ℕ) (S : Finset V) (r : ℕ) : Finset V :=
  (rankClass sz r).filter (fun v => v ∈ S)

/-- `rankClassIn` 的成员刻画。 -/
theorem mem_rankClassIn {sz : V → ℕ} {S : Finset V} {r : ℕ} {v : V} :
    v ∈ rankClassIn sz S r ↔ (Nat.log2 (sz v) = r ∧ v ∈ S) := by
  rw [rankClassIn, Finset.mem_filter, rankClass, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Finset.mem_univ _, h.1⟩, h.2⟩⟩

/-- **`S` 内秩类的规模总和 ≤ `|S|`**：不交后代嵌入 `S`。 -/
theorem rankClassIn_sum_le {f p : V → V} {sz : V → ℕ} {S : Finset V}
    (hwf : SizeInv f sz) (hac : OrbitAcyclic f) (hsc : Shortcut f p)
    (hpn : ∀ w, w ∉ S → p w = w) (hmass : MassInv f sz) (r : ℕ) :
    (rankClassIn sz S r).sum sz ≤ S.card := by
  have hpd : (↑(rankClassIn sz S r) : Set V).PairwiseDisjoint (desc f) := by
    intro a ha b hb hne
    have ha' : Nat.log2 (sz a) = r := (mem_rankClassIn.mp ha).1
    have hb' : Nat.log2 (sz b) = r := (mem_rankClassIn.mp hb).1
    exact desc_disjoint_of_log2_eq hwf hac hne (by rw [ha', hb'])
  have hcard : ((rankClassIn sz S r).biUnion (desc f)).card
      = (rankClassIn sz S r).sum (fun v => (desc f v).card) :=
    Finset.card_biUnion hpd
  have hsub : (rankClassIn sz S r).biUnion (desc f) ⊆ S := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨u, hu, hwu⟩ := hw
    exact desc_subset_of_mem hac hsc hpn (mem_rankClassIn.mp hu).2 hwu
  have hle : (rankClassIn sz S r).sum (fun v => (desc f v).card) ≤ S.card := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  calc (rankClassIn sz S r).sum sz = (rankClassIn sz S r).sum (fun v => (desc f v).card) := by
        apply Finset.sum_congr rfl
        intro v _
        exact hmass v
    _ ≤ S.card := hle

/-- **`S` 内秩类计数（乘法形）**：`#{秩 r} · 2^r ≤ |S|`。 -/
theorem rankClassIn_card_mul_le {f p : V → V} {sz : V → ℕ} {S : Finset V}
    (hwf : SizeInv f sz) (hac : OrbitAcyclic f) (hsc : Shortcut f p)
    (hpn : ∀ w, w ∉ S → p w = w) (hmass : MassInv f sz) (r : ℕ) :
    (rankClassIn sz S r).card * 2 ^ r ≤ S.card := by
  have h1 : (rankClassIn sz S r).sum sz ≤ S.card :=
    rankClassIn_sum_le hwf hac hsc hpn hmass r
  have h2 : (rankClassIn sz S r).card * 2 ^ r ≤ (rankClassIn sz S r).sum sz := by
    have hconst : (rankClassIn sz S r).sum (fun _ => 2 ^ r)
        = (rankClassIn sz S r).card * 2 ^ r := by
      rw [Finset.sum_const, smul_eq_mul]
    rw [← hconst]
    apply Finset.sum_le_sum
    intro v hv
    have hlog : Nat.log2 (sz v) = r := (mem_rankClassIn.mp hv).1
    have hpos : sz v ≠ 0 := by have := hwf.pos v; omega
    exact ((Nat.log2_eq_iff hpos).mp hlog).1
  omega

/-- **`S` 内秩计数引理**：`#{v ∈ S : log₂ (sz v) = r} ≤ |S| / 2^r`。 -/
theorem rankClassIn_card_le {f p : V → V} {sz : V → ℕ} {S : Finset V}
    (hwf : SizeInv f sz) (hac : OrbitAcyclic f) (hsc : Shortcut f p)
    (hpn : ∀ w, w ∉ S → p w = w) (hmass : MassInv f sz) (r : ℕ) :
    (rankClassIn sz S r).card ≤ S.card / 2 ^ r := by
  have h := rankClassIn_card_mul_le hwf hac hsc hpn hmass r
  have hp : 0 < 2 ^ r := Nat.pow_pos (by norm_num)
  exact (Nat.le_div_iff_mul_le hp).mpr h

/-! ## 4. `S` 内的层类几何衰减 -/

/-- `S` 内层恰为 `ℓ` 的点。 -/
noncomputable def levelClassIn (sz : V → ℕ) (S : Finset V) (ℓ : ℕ) : Finset V :=
  (levelClass sz ℓ).filter (fun v => v ∈ S)

/-- `levelClassIn` 的成员刻画。 -/
theorem mem_levelClassIn {sz : V → ℕ} {S : Finset V} {ℓ : ℕ} {v : V} :
    v ∈ levelClassIn sz S ℓ ↔ (lev sz v = ℓ ∧ v ∈ S) := by
  rw [levelClassIn, Finset.mem_filter, mem_levelClass]

/-- **`S` 内的层类计数**：`(levelClassIn).card · tpow ℓ ≤ 2 · |S|`。 -/
theorem levelClassIn_card_mul_le {f p : V → V} {sz : V → ℕ} {S : Finset V}
    (hwf : SizeInv f sz) (hac : OrbitAcyclic f) (hsc : Shortcut f p)
    (hpn : ∀ w, w ∉ S → p w = w) (hmass : MassInv f sz) (ℓ : ℕ) :
    (levelClassIn sz S ℓ).card * tpow ℓ ≤ 2 * S.card := by
  rcases Nat.eq_zero_or_pos ℓ with h0 | hℓ
  · subst h0
    have h1 : (levelClassIn sz S 0).card ≤ S.card := by
      apply Finset.card_le_card
      intro v hv
      exact (mem_levelClassIn.mp hv).2
    show (levelClassIn sz S 0).card * 1 ≤ 2 * S.card
    omega
  · set a₀ := tpow (ℓ - 1) with ha₀
    set a := tpow ℓ with ha
    have hmap : ∀ v ∈ levelClassIn sz S ℓ, Nat.log2 (sz v) ∈ Finset.range a := by
      intro v hv
      rw [Finset.mem_range, ha]
      exact log2_lt_tpow_of_lev (hwf.pos v) (mem_levelClass.mp (Finset.mem_filter.mp hv).1)
    have hpart : (levelClassIn sz S ℓ).card
        = ∑ r ∈ Finset.range a,
            ((levelClassIn sz S ℓ).filter (fun v => Nat.log2 (sz v) = r)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    have ha₀a : a₀ ≤ a := tpow_mono (Nat.sub_le ℓ 1)
    have hsplit :
        (∑ r ∈ Finset.range a,
            ((levelClassIn sz S ℓ).filter (fun v => Nat.log2 (sz v) = r)).card)
          = (∑ r ∈ Finset.range a₀,
              ((levelClassIn sz S ℓ).filter (fun v => Nat.log2 (sz v) = r)).card)
            + ∑ j ∈ Finset.range (a - a₀),
                ((levelClassIn sz S ℓ).filter (fun v => Nat.log2 (sz v) = a₀ + j)).card := by
      have h := sum_range_add'
        (fun r => ((levelClassIn sz S ℓ).filter (fun v => Nat.log2 (sz v) = r)).card) a₀ (a - a₀)
      rwa [Nat.add_sub_of_le ha₀a] at h
    -- 头段为空：秩下界 `tpow (ℓ−1) ≤ r`
    have hhead : (∑ r ∈ Finset.range a₀,
        ((levelClassIn sz S ℓ).filter (fun v => Nat.log2 (sz v) = r)).card) = 0 := by
      refine Finset.sum_eq_zero (fun r hr => ?_)
      have hempty : (levelClassIn sz S ℓ).filter (fun v => Nat.log2 (sz v) = r) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr (fun v hv hlog => ?_)
        have hlow := tpow_le_log2_of_lev (sz := sz) (v := v) (hwf.pos v) hℓ
          (mem_levelClass.mp (Finset.mem_filter.mp hv).1)
        rw [← ha₀] at hlow
        have hr' : r < a₀ := Finset.mem_range.mp hr
        omega
      rw [hempty]
      simp
    -- 尾段几何界
    have htail : (∑ j ∈ Finset.range (a - a₀),
        ((levelClassIn sz S ℓ).filter (fun v => Nat.log2 (sz v) = a₀ + j)).card)
        ≤ 2 * (S.card / 2 ^ a₀) := by
      have step : ∀ j ∈ Finset.range (a - a₀),
          ((levelClassIn sz S ℓ).filter (fun v => Nat.log2 (sz v) = a₀ + j)).card
            ≤ S.card / 2 ^ a₀ / 2 ^ j := by
        intro j _
        have h1 : ((levelClassIn sz S ℓ).filter (fun v => Nat.log2 (sz v) = a₀ + j)).card
            ≤ (rankClassIn sz S (a₀ + j)).card := by
          apply Finset.card_le_card
          intro v hv
          rw [Finset.mem_filter] at hv
          exact mem_rankClassIn.mpr ⟨hv.2, (Finset.mem_filter.mp hv.1).2⟩
        have h2 : (rankClassIn sz S (a₀ + j)).card ≤ S.card / 2 ^ (a₀ + j) :=
          rankClassIn_card_le hwf hac hsc hpn hmass (a₀ + j)
        have h3 : S.card / 2 ^ (a₀ + j) = S.card / 2 ^ a₀ / 2 ^ j :=
          div_pow_shift _ _ _
        omega
      calc (∑ j ∈ Finset.range (a - a₀),
          ((levelClassIn sz S ℓ).filter (fun v => Nat.log2 (sz v) = a₀ + j)).card)
          ≤ ∑ j ∈ Finset.range (a - a₀), S.card / 2 ^ a₀ / 2 ^ j :=
            Finset.sum_le_sum step
        _ ≤ 2 * (S.card / 2 ^ a₀) := geom_div_le _ _
    have hcard : (levelClassIn sz S ℓ).card ≤ 2 * (S.card / 2 ^ a₀) := by
      rw [hpart, hsplit, hhead, Nat.zero_add]
      exact htail
    -- 乘回 `tpow ℓ = 2 ^ a₀`
    have hpow : tpow ℓ = 2 ^ a₀ := by
      have h' : ℓ - 1 + 1 = ℓ := Nat.succ_pred_eq_of_pos hℓ
      rw [← h', ha₀]
      rfl
    rw [ha, hpow]
    calc (levelClassIn sz S ℓ).card * 2 ^ a₀
        ≤ (2 * (S.card / 2 ^ a₀)) * 2 ^ a₀ := Nat.mul_le_mul_right _ hcard
      _ = 2 * ((S.card / 2 ^ a₀) * 2 ^ a₀) := Nat.mul_assoc _ _ _
      _ ≤ 2 * S.card := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- **`S` 内的层上界**：`sz v ≤ |S|` ⟹ `lev sz v ≤ lgStar |S|`。 -/
theorem lev_le_lgStar_finset {sz : V → ℕ} {S : Finset V} {v : V}
    (h1 : 1 ≤ sz v) (hle : sz v ≤ S.card) : lev sz v ≤ lgStar S.card := by
  have hc : 1 ≤ S.card := le_trans h1 hle
  rw [lgStar_ge_iff hc]
  exact le_trans (lev_spec h1) hle

/-! ## 5. `LSS` 包装（由 `PInv S L` 直接给出，无新假设） -/

/-- `PInv` 的非根条件给出：`S` 之外的快捷层点都是根。 -/
theorem LSS.pfix_off (L : LSS V) {S : Finset V} (hS : PInv S L) :
    ∀ w, w ∉ S → L.p w = w := fun w hw => by
  by_contra hne
  exact hw (hS.p_nonroot w hne)

/-- `PInv` 下：`S` 内点的冻结层后代仍落在 `S`。 -/
theorem LSS.desc_subset_of_PInv (L : LSS V) {S : Finset V} (hS : PInv S L) {q : V}
    (hq : q ∈ S) : desc L.f q ⊆ S :=
  desc_subset_of_mem L.acf L.hsc (L.pfix_off hS) hq

/-- `PInv` 下：`S` 内点的规模不超过 `S.card`。 -/
theorem LSS.sz_le_card_of_PInv (L : LSS V) {S : Finset V} (hS : PInv S L) {q : V}
    (hq : q ∈ S) : L.sz q ≤ S.card :=
  sz_le_card_of_mem L.acf L.hsc (L.pfix_off hS) L.mass hq

/-- `PInv` 下：`S` 内根规模总和 = `S.card`。 -/
theorem LSS.rootsIn_sum_eq (L : LSS V) {S : Finset V} (hS : PInv S L) :
    (rootsIn L.f S).sum L.sz = S.card :=
  _root_.DLMST.Session.rootsIn_sum_eq L.acf L.hsc (L.pfix_off hS) hS.f_closed L.mass

/-- `PInv` 下：`S` 内秩类计数。 -/
theorem LSS.rankClassIn_card_le (L : LSS V) {S : Finset V} (hS : PInv S L) (r : ℕ) :
    (rankClassIn L.sz S r).card ≤ S.card / 2 ^ r :=
  _root_.DLMST.Session.rankClassIn_card_le L.sinv L.acf L.hsc (L.pfix_off hS) L.mass r

/-- `PInv` 下：`S` 内层类几何衰减。 -/
theorem LSS.levelClassIn_card_mul_le (L : LSS V) {S : Finset V} (hS : PInv S L) (ℓ : ℕ) :
    (levelClassIn L.sz S ℓ).card * tpow ℓ ≤ 2 * S.card :=
  _root_.DLMST.Session.levelClassIn_card_mul_le L.sinv L.acf L.hsc (L.pfix_off hS) L.mass ℓ

/-- `PInv` 下：`S` 内点的层不超过 `lgStar |S|`。 -/
theorem LSS.lev_le_lgStar_of_PInv (L : LSS V) {S : Finset V} (hS : PInv S L) {v : V}
    (hv : v ∈ S) : lev L.sz v ≤ lgStar S.card := by
  have h1 : 1 ≤ L.sz v := L.sinv.pos v
  have h2 : L.sz v ≤ S.card := L.sz_le_card_of_PInv hS hv
  exact lev_le_lgStar_finset h1 h2

/-! ## 6. 非空实例 -/

/-- 全集情形（`Fin 4` 常函数）：`Σ_{rootsIn univ} sz = 4`。 -/
theorem demo_univ_rootsSum : (rootsIn demoP Finset.univ).sum demoSz = 4 := by
  have h := rootsIn_sum_eq (sz := demoSz) (p := demoP) (S := Finset.univ)
    (OrbitAcyclic_const 2) (Shortcut.of_eq rfl)
    (fun w hw => absurd (Finset.mem_univ w) hw)
    (fun _ _ => Finset.mem_univ _) demo_mass
  rw [Finset.card_univ] at h
  exact h

/-- 全集情形：`(levelClassIn).card · tpow 2 ≤ 8`。 -/
theorem demo_univ_level :
    (levelClassIn demoSz Finset.univ 2).card * tpow 2 ≤ 8 := by
  have h := levelClassIn_card_mul_le (p := demoP) (hwf := demo_size)
    (OrbitAcyclic_const 2) (Shortcut.of_eq rfl)
    (fun w hw => absurd (Finset.mem_univ w) hw) (S := Finset.univ) demo_mass 2
  rw [Finset.card_univ, Fintype.card_fin] at h
  norm_num at h
  exact h

/-- 真子集情形（`initLSS`，`S = {0,1}`）：根规模总和 = `|S|`。 -/
theorem demo_proper_rootsSum :
    (rootsIn (initLSS (V := Fin 4)).f {0, 1}).sum (initLSS (V := Fin 4)).sz
      = ({0, 1} : Finset (Fin 4)).card :=
  LSS.rootsIn_sum_eq (initLSS (V := Fin 4)) (PInv.init {0, 1})

/-- 真子集情形：层类计数照常成立。 -/
theorem demo_proper_level :
    (levelClassIn (initLSS (V := Fin 4)).sz {0, 1} 0).card * tpow 0
      ≤ 2 * ({0, 1} : Finset (Fin 4)).card :=
  LSS.levelClassIn_card_mul_le (initLSS (V := Fin 4)) (PInv.init {0, 1}) 0

end Session

end DLMST
