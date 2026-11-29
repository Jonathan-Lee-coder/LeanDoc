import DLMST.LevelCard
import DLMST.RankGrad

/-!
# 第四百二十七批：同层步的父点单射（ChargeInj）

第 425 批把一次查找的残量拆到层（`sameLevAt ℓ`），第 426 批给了层类顶点数的
几何界。本批把两者**焊起来**：一次查找里第 `ℓ` 层的每个同层步，其**父点**
（`orbit (k+1) x`）都落在层 `ℓ` 类里，且不同步的父点互不相同——于是

* **`countP_eq_card_filter`**：`countP Q N = #((range N).filter Q)`（计数与过滤基数）；
* **`orbit_inj_le_dep`**：轨道在 `[0, dep]` 上单射（把 400 批的 `orbit_inj_below`
  补到端点 `dep`：端点处是根，`dep` 之前不可能不动）；
* **`sameLevAt_le_levelClass`**：**`sameLevAt S x ℓ ≤ (levelClass S.sz ℓ).card`**
  （`k ↦ k+1` 把同层步集映到过滤集，`j ↦ orbit j x` 再映入层类，两次都是单射）；
* **`sameLevAt_le_card_bound`**：配 426 批 ⟹ `sameLevAt ℓ ≤ 2|V| / tpow ℓ`
  （`MassInv` 显式传入）；
* **`sameLevAt_le_min`**：与 425 批的 `≤ tpow ℓ` 取小：`≤ min (tpow ℓ) (2|V|/tpow ℓ)`；
* **`sameLevCount_le_sum_min`** 与 **`dep_le_sum_min_add_lgStar`**：
  `sameLevCount ≤ Σ_ℓ min (tpow ℓ) (2|V|/tpow ℓ)`、`dep ≤ Σ min + log* |V|`；
* `LSS` 包装：`LSS.sameLevAt_le_levelClass`。

实例（非空洞）：`Fin 8` 链 `1→0` 上唯一同层步的父点（根 `0`）计入层 `2` 类
（`s8_charge`）；`Fin 4` 常函数上的 `demo_levelClass`／`demo_min`；求和界落位。

**边界（诚实）**：本批仍是**单次查找内**的计数（把「同层步」变成「层类顶点」的
单射）。真正把 `O(m α)` 收口的**块融合记账**——每层同层步随森林增长至多引发
「块规模翻倍」，跨查找求和（`Σ_ℓ #块 ≤ 4|V|`）并接第 395/407 批的 `T(m,r)`／
`iter_logStar`——**仍未写**（~150–300 行，2–3 批）；`MassInv` 仍是显式语义假设；
本批不含 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 计数与过滤基数一致：`countP Q N = #((range N).filter Q)`。 -/
theorem countP_eq_card_filter {Q : ℕ → Prop} [DecidablePred Q] :
    ∀ {N : ℕ}, countP Q N = ((Finset.range N).filter Q).card
  | 0 => by
    show 0 = ((Finset.range 0).filter Q).card
    simp
  | N + 1 => by
    rw [show countP Q (N + 1) = countP Q N + (if Q N then 1 else 0) from rfl,
      countP_eq_card_filter (Q := Q) (N := N),
      Finset.range_add_one, Finset.filter_insert]
    by_cases hq : Q N
    · rw [if_pos hq, if_pos hq, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg hq, if_neg hq]
      omega

/-- 轨道在 `[0, dep]` 上单射：`i, j ≤ dep` 且同点 ⟹ `i = j`。 -/
theorem orbit_inj_le_dep {p : V → V} (hac : OrbitAcyclic p) {x : V} {i j : ℕ}
    (hi : i ≤ dep p hac x) (hj : j ≤ dep p hac x) (h : orbit p i x = orbit p j x) :
    i = j := by
  rcases Nat.lt_or_eq_of_le hi with hi' | hi'
  · rcases Nat.lt_or_eq_of_le hj with hj' | hj'
    · exact orbit_inj_below hac hi' hj' h
    · exfalso
      rw [hj'] at h
      have hroot : orbit p i x = rootO p hac x := h
      have hfix : p (orbit p i x) = orbit p i x := by
        rw [hroot]
        exact rootO_fix hac x
      exact dep_min hac x hi' hfix
  · rw [hi'] at h ⊢
    rcases Nat.lt_or_eq_of_le hj with hj' | hj'
    · exfalso
      have hroot : orbit p j x = rootO p hac x := by
        rw [← h]
        exact orbit_eq_rootO hac le_rfl
      have hfix : p (orbit p j x) = orbit p j x := by
        rw [hroot]
        exact rootO_fix hac x
      exact dep_min hac x hj' hfix
    · exact hj'.symm

/-- **同层步的父点计入层类**：`sameLevAt S x ℓ ≤ (levelClass S.sz ℓ).card`。 -/
theorem sameLevAt_le_levelClass (S : PSS V) (x : V) (ℓ : ℕ) :
    sameLevAt S x ℓ ≤ (levelClass S.sz ℓ).card := by
  have hbridge : sameLevAt S x ℓ
      = (((Finset.range (dep S.p S.ac x)).filter (fun k =>
          lev S.sz (orbit S.p k x) = lev S.sz (orbit S.p (k + 1) x)
            ∧ lev S.sz (orbit S.p k x) = ℓ)).image (· + 1)).card := by
    rw [sameLevAt, countP_eq_card_filter,
      ← Finset.card_image_of_injOn (f := (· + 1))
        (fun a _ b _ hab => Nat.succ.inj hab)]
  rw [hbridge]
  refine Finset.card_le_card_of_injOn (fun j => orbit S.p j x) ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_image] at hj
    obtain ⟨k, hk, rfl⟩ := hj
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_coe, mem_levelClass]
    rw [← hk.2.1]
    exact hk.2.2
  · intro j hj j' hj' hjj'
    simp only [Finset.mem_coe, Finset.mem_image] at hj hj'
    obtain ⟨k, hk, rfl⟩ := hj
    obtain ⟨k', hk', rfl⟩ := hj'
    rw [Finset.mem_filter] at hk hk'
    have hkdep : k < dep S.p S.ac x := Finset.mem_range.mp hk.1
    have hk'dep : k' < dep S.p S.ac x := Finset.mem_range.mp hk'.1
    have h := orbit_inj_le_dep S.ac (by omega) (by omega) hjj'
    omega

/-- 与 426 焊接：`MassInv` 下 `sameLevAt ℓ ≤ 2|V| / tpow ℓ`。 -/
theorem sameLevAt_le_card_bound (S : PSS V) (hmass : MassInv S.p S.sz) (x : V) (ℓ : ℕ) :
    sameLevAt S x ℓ ≤ 2 * Fintype.card V / tpow ℓ :=
  le_trans (sameLevAt_le_levelClass S x ℓ) (levelClass_card_le S.inv S.ac hmass ℓ)

/-- 两种界取小：`sameLevAt ℓ ≤ min (tpow ℓ) (2|V| / tpow ℓ)`。 -/
theorem sameLevAt_le_min (S : PSS V) (hmass : MassInv S.p S.sz) (x : V) (ℓ : ℕ) :
    sameLevAt S x ℓ ≤ min (tpow ℓ) (2 * Fintype.card V / tpow ℓ) :=
  le_min (sameLevAt_le_tpow S x ℓ) (sameLevAt_le_card_bound S hmass x ℓ)

/-- 残量总和的取小界：`sameLevCount ≤ Σ_ℓ min (tpow ℓ) (2|V|/tpow ℓ)`。 -/
theorem sameLevCount_le_sum_min (S : PSS V) (hmass : MassInv S.p S.sz) (x : V) :
    sameLevCount S x
      ≤ ∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
          min (tpow ℓ) (2 * Fintype.card V / tpow ℓ) := by
  rw [sameLevCount_eq_sum]
  exact Finset.sum_le_sum (fun ℓ _ => sameLevAt_le_min S hmass x ℓ)

/-- 链长界（取小版）：`dep ≤ Σ_ℓ min (tpow ℓ) (2|V|/tpow ℓ) + log* |V|`。 -/
theorem dep_le_sum_min_add_lgStar (S : PSS V) (hmass : MassInv S.p S.sz) (x : V) :
    dep S.p S.ac x
      ≤ (∑ ℓ ∈ Finset.range (lgStar (Fintype.card V) + 1),
          min (tpow ℓ) (2 * Fintype.card V / tpow ℓ)) + lgStar (Fintype.card V) := by
  have h1 := dep_le_sameLev_add_lgStar S x
  have h2 := sameLevCount_le_sum_min S hmass x
  omega

/-- 双层态：同层步的父点计入层类（经 `toPSS`）。 -/
theorem LSS.sameLevAt_le_levelClass (L : LSS V) (x : V) (ℓ : ℕ) :
    sameLevAt L.toPSS x ℓ ≤ (levelClass L.toPSS.sz ℓ).card :=
  _root_.DLMST.Session.sameLevAt_le_levelClass L.toPSS x ℓ

end Session

/-! ## 实例：`Fin 8` 链与 `Fin 4` 常函数 -/

namespace ChargeInjDemo

open Session

/-- `Fin 8` 链 `1→0`：唯一同层步的父点（根 `0`）计入层 `2` 类。 -/
theorem s8_charge : sameLevAt LevelSplitDemo.S8 (1 : Fin 8) 2
    ≤ (levelClass LevelSplitDemo.S8.sz 2).card :=
  sameLevAt_le_levelClass LevelSplitDemo.S8 1 2

/-- `Fin 4` 常函数的 `PSS` 包装（`demoP ≡ 2`）。 -/
def S4 : PSS (Fin 4) :=
  ⟨demoP, OrbitAcyclic_const 2, demoSz, demo_size⟩

/-- 层类界在 `S4` 上落位。 -/
theorem demo_levelClass (ℓ : ℕ) :
    sameLevAt S4 (0 : Fin 4) ℓ ≤ (levelClass demoSz ℓ).card :=
  sameLevAt_le_levelClass S4 0 ℓ

/-- `MassInv` 下的取小界在 `S4` 上落位。 -/
theorem demo_min (ℓ : ℕ) :
    sameLevAt S4 (0 : Fin 4) ℓ ≤ min (tpow ℓ) (2 * Fintype.card (Fin 4) / tpow ℓ) :=
  sameLevAt_le_min S4 demo_mass 0 ℓ

/-- 求和取小界在 `S4` 上落位。 -/
theorem demo_sum_min :
    sameLevCount S4 (0 : Fin 4)
      ≤ ∑ ℓ ∈ Finset.range (lgStar (Fintype.card (Fin 4)) + 1),
          min (tpow ℓ) (2 * Fintype.card (Fin 4) / tpow ℓ) :=
  sameLevCount_le_sum_min S4 demo_mass 0

/-- 链长取小界在 `S4` 上落位。 -/
theorem demo_dep_min :
    dep S4.p S4.ac (0 : Fin 4)
      ≤ (∑ ℓ ∈ Finset.range (lgStar (Fintype.card (Fin 4)) + 1),
          min (tpow ℓ) (2 * Fintype.card (Fin 4) / tpow ℓ)) + lgStar (Fintype.card (Fin 4)) :=
  dep_le_sum_min_add_lgStar S4 demo_mass 0

end ChargeInjDemo

end DLMST
