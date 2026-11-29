import DLMST.WindowChain

/-!
# 第四百三十批：跨查找的充电计数（ChargeTrace）

第 429 批给了 `log*` 收口的两个**静态因子**；本批把**跨查找的事件计数**机检落位：
沿任意交错轨迹 `LTrace` 记录「每个顶点在每个层上的真实压缩次数」，并证明它
不超过该层的**窗口松弛**。

## 势函数

对层 `ℓ` 与当前父规模 `s`，定义**窗口松弛**

`winSlack ℓ s := tpow ℓ − Nat.log2 s`。

* `winSlack_le`：`winSlack ℓ s ≤ tpow ℓ`；
* `winSlack_mono`：`s ≤ s'` ⟹ `winSlack ℓ s' ≤ winSlack ℓ s`（单调不增）；
* **`winSlack_decr`**：`s ≠ 0`、`s < tpow (ℓ+1)`（在窗口内）、`2·s ≤ s'` ⟹
  `winSlack ℓ s' + 1 ≤ winSlack ℓ s`——**一次翻倍至少耗掉 1 单位松弛**。

这是「同层步在父规模翻倍下受限」的算术核（第 429 批 `doubling_chain_window`
的连续型版本；连续形式让轨迹归纳可以直接进行）。

## 单步单调

* `LSS.sz_p_find_ge`：查找（只压 `p`）后 `u` 的父规模不减——链上点的新父是根；
* `LSS.sz_p_link_ge`：合并后 `u` 的父规模不减——`linkP` 只改 `b` 的父，`sizeLink`
  只增大 `a`；`b ↦ a` 时 `sz a + sz b ≥ sz b`。

于是 `winSlack ℓ (sz (p u))` 沿**任何**一步不增（`winSlack_mono`）。

## 充电与轨迹记账

* `chargedIn S x u`：一次查找中 `u` 是**真实压缩事件**的链点——位于 `x` 的轨道上
  且有后继（`k + 1 < dep`，故父非根），且父层＝自身层（同层步）；
* `charge_rootO`：真实事件下 `2 · sz (p u) ≤ sz (rootO)`（父非根 + `doub` + 链单调）；
* `charge_win`：真实事件下 `sz (p u) < tpow (lev (sz u) + 1)`（同层 ⟹ 父在窗口内）；
* `chgList`／`LTrace.chg`：按 `(顶点, 层)` 计数充电事件（事件的层取自身层）；
* **`find_slack`**：单次查找中 `1_{充电于 ℓ} + winSlack ℓ (新) ≤ winSlack ℓ (旧)`
  （充电走 `winSlack_decr`；未充电走单调）；
* **`chgList_slack`**／**`LTrace.chg_slack`**：
  **`chg u ℓ + winSlack ℓ (末) ≤ winSlack ℓ (初)`**（对轨迹归纳）；
* **`LTrace.chg_le_tpow`**：**`chg u ℓ ≤ tpow ℓ`**；
* **`sum_tpow_lev_eq`**：`Σ_u tpow (lev (sz u)) = Σ_{ℓ≤log*} #(层类 ℓ · tpow ℓ`
  （层纤维求和，`Finset.sum_fiberwise_of_maps_to`）；
* **`chgAll_le`**：**`Σ_u chg u (lev (末 sz u)) ≤ 2|V|·(log*|V| + 1)`**——
  非根规模冻结保证事件的层恰是自身层（第 431 批接入 `sameLevCount` 时用）。

## 边界（诚实）

本批把**充电计数**与**松弛势**机检到轨迹层；但与 `sameLevCount`／`cost` 的
**最终合成**（每次查找「同层步 ≤ 充电 + 1」，升层步 `≤ log*`，合计
`cost ≤ 2|V|(log*+1) + len·(log*+2)` 的非正式算术）是**第 431 批**的事，本批
不宣称 `O(m α)` 已证。`MassInv` 仍为显式假设（经 426 的层类界）；无 RAM 计时；
义务 4 不变；结论仍「可信，未确认」。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 窗口松弛 -/

/-- 窗口松弛：父规模 `s` 在第 `ℓ` 层窗口 `[tpow ℓ, tpow (ℓ+1))` 内还可翻倍多少次（以上界计）。 -/
def winSlack (ℓ s : ℕ) : ℕ := tpow ℓ - Nat.log2 s

/-- 松弛不超过窗口指数。 -/
theorem winSlack_le (ℓ s : ℕ) : winSlack ℓ s ≤ tpow ℓ :=
  Nat.sub_le _ _

/-- 父规模不减 ⟹ 松弛不增。 -/
theorem winSlack_mono {ℓ s s' : ℕ} (h : s ≤ s') : winSlack ℓ s' ≤ winSlack ℓ s := by
  unfold winSlack
  have := log2_le_log2 h
  omega

/-- **一次翻倍至少耗 1 单位松弛**（窗口内）。 -/
theorem winSlack_decr {ℓ s s' : ℕ} (h0 : s ≠ 0) (hwin : s < tpow (ℓ + 1))
    (h2 : 2 * s ≤ s') : winSlack ℓ s' + 1 ≤ winSlack ℓ s := by
  have hs : 0 < s := Nat.pos_of_ne_zero h0
  have hlt : Nat.log2 s < tpow ℓ := by
    rw [Nat.log2_lt h0]
    exact hwin
  have hnat : Nat.log2 s + 1 ≤ Nat.log2 s' := by
    have h2' : Nat.log2 (2 * s) ≤ Nat.log2 s' := log2_le_log2 h2
    rwa [Nat.log2_two_mul h0] at h2'
  unfold winSlack
  omega

/-! ## 单步父规模单调 -/

/-- 查找后父规模不减。 -/
theorem LSS.sz_p_find_ge (L : LSS V) (x u : V) :
    L.sz (L.p u) ≤ (L.find x).sz ((L.find x).p u) := by
  by_cases hmem : u ∈ chainSet L.p L.acp x
  · obtain ⟨k, hk, hku⟩ := (mem_chainSet L.acp x u).mp hmem
    rw [LSS.find_p, LSS.find_sz, compressChain_of_mem L.acp x hmem]
    have hpu : L.p u = orbit L.p (k + 1) x := by
      rw [← hku]
      exact (orbit_succ L.p k x).symm
    rw [hpu]
    have hinv : SizeInv L.p L.sz := L.toPSS.inv
    exact sz_orbit_le_root hinv L.acp x (k := k + 1) (by omega)
  · rw [LSS.find_p, LSS.find_sz, compressChain_of_not_mem L.acp x hmem]

/-- 合并后父规模不减。 -/
theorem LSS.sz_p_link_ge (L : LSS V) (a b : V) (ha : L.f a = a) (hb : L.f b = b)
    (hab : a ≠ b) (hle : L.sz b ≤ L.sz a) (hcard : L.sz a + L.sz b ≤ Fintype.card V)
    (u : V) :
    L.sz (L.p u) ≤ (L.link a b ha hb hab hle hcard).sz ((L.link a b ha hb hab hle hcard).p u) := by
  rw [LSS.link_p, LSS.link_sz]
  by_cases hub : u = b
  · rw [hub, linkP_b, sizeLink_a]
    have hpb : L.p b = b := LSS.p_fix_of_f_root L hb
    rw [hpb]
    omega
  · rw [linkP_of_ne hub]
    by_cases hpa : L.p u = a
    · rw [hpa, sizeLink_a]
      omega
    · rw [sizeLink_of_ne hpa]

/-! ## 充电事件 -/

/-- 一次查找中 `u` 是**真实压缩事件**的链点：有后继（父非根）且已是同层步。 -/
noncomputable def chargedIn (S : PSS V) (x u : V) : Prop :=
  ∃ k, k + 1 < dep S.p S.ac x ∧ orbit S.p k x = u
    ∧ lev S.sz u = lev S.sz (S.p u)

/-- 真实事件下父规模翻倍仍在根之内：`2 · sz (p u) ≤ sz (rootO)`。 -/
theorem charge_rootO (S : PSS V) (x : V) {u : V} (hc : chargedIn S x u) :
    2 * S.sz (S.p u) ≤ S.sz (rootO S.p S.ac x) := by
  obtain ⟨k, hk1, hku, -⟩ := hc
  have hpu : S.p u = orbit S.p (k + 1) x := by
    rw [← hku]
    exact (orbit_succ S.p k x).symm
  have hstep : 2 * S.sz (orbit S.p (k + 1) x) ≤ S.sz (orbit S.p (k + 2) x) := by
    have hne : S.p (orbit S.p (k + 1) x) ≠ orbit S.p (k + 1) x :=
      dep_min S.ac x hk1
    have h := S.inv.doub (orbit S.p (k + 1) x) hne
    rw [← orbit_succ S.p (k + 1) x] at h
    exact h
  have hle : S.sz (orbit S.p (k + 2) x) ≤ S.sz (rootO S.p S.ac x) :=
    sz_orbit_le_root S.inv S.ac x (k := k + 2) (by omega)
  rw [hpu]
  omega

/-- 真实事件下父在窗口内：`sz (p u) < tpow (lev (sz u) + 1)`。 -/
theorem charge_win (S : PSS V) (x : V) {u : V} (hc : chargedIn S x u) :
    S.sz (S.p u) < tpow (lev S.sz u + 1) := by
  obtain ⟨-, -, -, hsame⟩ := hc
  have h := lev_lt (S.inv.pos (S.p u)) (sz := S.sz) (v := S.p u)
  rw [← hsame] at h
  exact h

/-! ## 计数定义 -/

/-- 一串查找中 `(u, ℓ)` 的充电次数（事件的层＝自身层）。 -/
noncomputable def chgList (L : LSS V) : List V → V → ℕ → ℕ
  | [], _, _ => 0
  | x :: xs, u, ℓ =>
      (if chargedIn L.toPSS x u ∧ lev L.sz u = ℓ then 1 else 0)
        + chgList (L.find x) xs u ℓ

/-- 轨迹上 `(u, ℓ)` 的充电次数。 -/
noncomputable def LTrace.chg : {L L' : LSS V} → LTrace L L' → V → ℕ → ℕ
  | _, _, .nil _, _, _ => 0
  | _, _, .finds L l rest, u, ℓ => chgList L l u ℓ + LTrace.chg rest u ℓ
  | _, _, .links _ _ _ _ _ _ _ _ rest, u, ℓ => LTrace.chg rest u ℓ

/-- 轨迹的总充电数（每个顶点记在**末态**的自身层上）。 -/
noncomputable def LTrace.chgAll {L L' : LSS V} (t : LTrace L L') : ℕ :=
  Finset.univ.sum (fun u : V => LTrace.chg (L := L) (L' := L') t u (lev L'.sz u))

/-! ## 单步与轨迹的不变式 -/

/-- **单次查找的松弛账**：`1_{充电于 ℓ} + 松弛(新) ≤ 松弛(旧)`。 -/
theorem find_slack (L : LSS V) (x u : V) (ℓ : ℕ) :
    (if chargedIn L.toPSS x u ∧ lev L.sz u = ℓ then 1 else 0)
        + winSlack ℓ ((L.find x).sz ((L.find x).p u)) ≤ winSlack ℓ (L.sz (L.p u)) := by
  by_cases hcharge : chargedIn L.toPSS x u ∧ lev L.sz u = ℓ
  · rw [if_pos hcharge]
    obtain ⟨k, hk1, hku, -⟩ := hcharge.1
    have hlev : lev L.sz u = ℓ := hcharge.2
    have h2 : 2 * L.sz (L.p u) ≤ L.sz (rootO L.p L.acp x) :=
      charge_rootO L.toPSS x hcharge.1
    have hwin : L.sz (L.p u) < tpow (ℓ + 1) := by
      have h : L.sz (L.p u) < tpow (lev L.sz u + 1) :=
        charge_win L.toPSS x hcharge.1
      rw [hlev] at h
      exact h
    have hpos : L.sz (L.p u) ≠ 0 := by
      have hp : 1 ≤ L.sz (L.p u) := L.toPSS.inv.pos (L.p u)
      omega
    have hku' : orbit L.p k x = u := hku
    have hk1' : k + 1 < dep L.p L.acp x := hk1
    have hmem : u ∈ chainSet L.p L.acp x :=
      (mem_chainSet L.acp x u).mpr ⟨k, by omega, hku'⟩
    rw [LSS.find_p, LSS.find_sz, compressChain_of_mem L.acp x hmem]
    have := winSlack_decr hpos hwin h2
    omega
  · rw [if_neg hcharge]
    have := winSlack_mono (ℓ := ℓ) (LSS.sz_p_find_ge L x u)
    omega

/-- **一串查找的松弛账**。 -/
theorem chgList_slack (L : LSS V) (l : List V) (u : V) (ℓ : ℕ) :
    chgList L l u ℓ
        + winSlack ℓ ((L.runFind l).sz ((L.runFind l).p u)) ≤ winSlack ℓ (L.sz (L.p u)) := by
  induction l generalizing L with
  | nil => simp [chgList, LSS.runFind]
  | cons x xs ih =>
    have hstep := find_slack L x u ℓ
    have hrec := ih (L.find x)
    simp only [chgList, LSS.runFind]
    omega

/-- **轨迹松弛账**：`chg + 末松弛 ≤ 初松弛`。 -/
theorem LTrace.chg_slack {L L' : LSS V} (t : LTrace L L') (u : V) (ℓ : ℕ) :
    t.chg u ℓ + winSlack ℓ (L'.sz (L'.p u)) ≤ winSlack ℓ (L.sz (L.p u)) := by
  induction t with
  | nil L => simp [LTrace.chg]
  | finds L l rest ih =>
    have h1 := chgList_slack L l u ℓ
    simp only [LTrace.chg]
    omega
  | links L a b ha hb hab hle hcard rest ih =>
    have hmono := winSlack_mono (ℓ := ℓ) (LSS.sz_p_link_ge L a b ha hb hab hle hcard u)
    simp only [LTrace.chg]
    omega

/-- **逐层充电上限**：`chg u ℓ ≤ tpow ℓ`。 -/
theorem LTrace.chg_le_tpow {L L' : LSS V} (t : LTrace L L') (u : V) (ℓ : ℕ) :
    t.chg u ℓ ≤ tpow ℓ := by
  have h := t.chg_slack u ℓ
  have h2 : t.chg u ℓ ≤ winSlack ℓ (L.sz (L.p u)) := by omega
  exact le_trans h2 (winSlack_le ℓ _)

/-! ## 按层的松驰求和 -/

/-- 层纤维求和：`Σ_u tpow (lev (sz u)) = Σ_{ℓ≤log*} #(层类 ℓ)·tpow ℓ`。 -/
theorem sum_tpow_lev_eq {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) :
    (∑ u, tpow (lev sz u))
      = ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
          (levelClass sz ℓ).card * tpow ℓ := by
  have hB : ∀ u : V, lev sz u ≤ lgStar (Fintype.card V) := by
    intro u
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    exact (lgStar_ge_iff hpos).mpr (le_trans (lev_spec (hwf.pos u)) (sz_le_card hwf hac u))
  have hmap : ∀ u ∈ (Finset.univ : Finset V),
      lev sz u ∈ Finset.range (lgStar (Fintype.card V) + 1) :=
    fun u _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hB u))
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset V))
    (t := Finset.range (lgStar (Fintype.card V) + 1)) (g := fun u => lev sz u)
    (f := fun u => tpow (lev sz u)) hmap
  rw [← hfib]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  show (∑ i ∈ Finset.univ.filter (fun i : V => lev sz i = ℓ), tpow (lev sz i))
      = (levelClass sz ℓ).card * tpow ℓ
  rw [show (Finset.univ.filter (fun i : V => lev sz i = ℓ)) = levelClass sz ℓ from rfl]
  rw [Finset.sum_congr rfl (fun i hi => by rw [mem_levelClass.mp hi])]
  rw [Finset.sum_const, smul_eq_mul]

/-- 层类计数逐层求和：`Σ_{ℓ≤log*} #·tpow ℓ ≤ 2|V|·(log*+1)`。 -/
theorem sum_levelClass_mul_le {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (hmass : MassInv p sz) :
    (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
        (levelClass sz ℓ).card * tpow ℓ)
      ≤ 2 * Fintype.card V * (lgStar (Fintype.card V) + 1) := by
  have h1 : (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
        (levelClass sz ℓ).card * tpow ℓ)
      ≤ ∑ _ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), 2 * Fintype.card V :=
    Finset.sum_le_sum (fun ℓ _ => levelClass_card_mul_le hwf hac hmass ℓ)
  have h2 : (∑ _ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1), 2 * Fintype.card V)
      = 2 * Fintype.card V * (lgStar (Fintype.card V) + 1) := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  omega

/-- **总充电界**：`chgAll ≤ 2|V|·(log*|V| + 1)`。 -/
theorem LTrace.chgAll_le {L L' : LSS V} (t : LTrace L L') :
    t.chgAll ≤ 2 * Fintype.card V * (lgStar (Fintype.card V) + 1) := by
  unfold LTrace.chgAll
  refine le_trans (Finset.sum_le_sum (fun u _ => t.chg_le_tpow u (lev L'.sz u))) ?_
  rw [sum_tpow_lev_eq L'.sinv L'.acf]
  exact sum_levelClass_mul_le L'.sinv L'.acf L'.mass

end Session

/-! ## 非空实例 -/

namespace ChargeTraceDemo

open Session

/-- 松弛在 `ℓ=0, s=1`：`1 − log₂ 1 = 1`。 -/
theorem winSlack_zero : winSlack 0 1 = 1 := by
  show tpow 0 - Nat.log2 1 = 1
  decide

/-- 翻倍降格：`s = 2 ↦ s' = 4` 在第 2 层窗口内，耗 1 单位。 -/
theorem winSlack_demo : winSlack 2 4 + 1 ≤ winSlack 2 2 :=
  winSlack_decr (by norm_num) (by decide) (by norm_num)

/-- 平坦双层态轨迹的总充电界（`chgAll` 由轨迹归纳给出）。 -/
theorem flat_chgAll_le :
    LSSRunDemo.demoTrace.chgAll ≤ 2 * Fintype.card (Fin 2) * (lgStar (Fintype.card (Fin 2)) + 1) :=
  LSSRunDemo.demoTrace.chgAll_le

end ChargeTraceDemo

end DLMST
