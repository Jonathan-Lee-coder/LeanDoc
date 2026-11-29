/-
# 第四百三十四批：`P`-限制的秩上限——全算法计数账收到「线性×log₂」（BudgetP）

第 433 批的全算法计数账是「环境顶点型」的：每份调用的并查集账单带 `|V|·log₂|V|`
（`rankBudget` 的上限取环境 `|V|`），逐层求和后总量是 `(4 + |V|log₂|V|) × §3.6 工作量`。
与论文无关——论文没有并查集（只数比较与成功测试，时间经 [PR02] 归约）；本层为自建可选实现。本批把**上限换成实例自身的端口集 `P`**：

* 第 432/433 批的预算账是 `cost + rankBudget(末) ≤ 4|es| + rankBudget(初)`，而
  `initLSS` 处 `rankUsed = 0`（`rankUsed_init`），两端的**环境常数 `C` 相消**：
  `cost ≤ 4|es| + rankUsed(末)`——真正需要的只是末态的秩势；
* `PInv S L`（三条不变量）：`f` 把 `S` 映入 `S`、`p` 把 `S` 映入 `S`、`p` 的非根都在 `S`；
  * `PInv.find`／`PInv.link`：压缩只改 `p`（链上点、根都在 `S`），合并只改 `a`／`b` 两点；
  * `PInv.runFind`／`PInv.scanStep`／`PInv.scanRun`：扫描只碰边的端点（`src`／`dst` 与
    它们的根），故「边端点在 `S`」足以推进整串不变量；
* **`rankUsed_le_cardFinset`**：`PInv S L ⟹ rankUsed ≤ |S|·log₂|S|`——非根都在 `S`；
  `S` 外的点在快捷层是根（`p v = v`），由 `Shortcut`＋冻结森林无环得 `f v = v`，
  于是 `S` 内点的后代都在 `S` 内（`desc ⊆ S`），`sz ≤ |S|`（`MassInv`）；
* `scanTrace_cost_le_S`：从 `initLSS` 扫「端点在 `S`」的边表，`cost ≤ 4|es| + |S|log₂|S|`；
* `DriverLite.scan_cost_le_P`：一份驱动实例（`hends` 给端点在 `P`）的账单
  `≤ 4|E₀| + |P|·log₂|P|`；
* `callBill_le_P`／`level_bill_le_P`／`family_bill_le_P`／`family_bill_real_le_P`：
  逐实例、逐层、逐族求和，常数从 `|V|log₂|V|` 收到 `log₂|V|`；
* **`whole_algo_bill_linear`**：全算法计数账 `≤ (4 + log₂|V|) × §3.6 工作量线性界`
  ——量级 `O((n+m)·log₂ n)`；与第 348 批的工作量线性界合成后即为「线性×log₂」。

**边界（诚实）**：本批消掉的是**环境顶点因子 `|V|`**（每份调用现在只按自己的端口集 `P`
计费），剩余因子是 `log₂|V|`——这是秩毕业账（第 400/401 批）的固有 `log₂` 粒度，**不是**
论文命题的一部分——论文没有并查集，也没有 α 记账。把 `log₂` 换成 `log*`（本层自选的收紧方向，非论文要求）
需要把第 421–431 批的「层窗口充电」整套**限制到 `S`**（充电事件只发生在 `S` 内的链点上，
层类计数要在 `S` 内重做一遍 `class_card_le` 一族）——**未写，约 600–800 行**，是收紧项
（与 ③ Tarjan 收紧同级），不是替代方案。另：本批的 `P` 是**每份调用自带**的端口集
（驱动实例的 `P` 字段），不是把并查集状态建在子类型 `↾ P_a` 上；后者能得到子实例级
`|P_a| log₂|P_a|` 的同一结论，但需重造 `LSS` 的顶点类型，本批用不变量绕开。常数未优化；
`MassInv` 由第 432 批 `initLSS` 在扫描层落地；义务 4 按约定排除。

机检结果：`lake env lean` 通过，无 `sorry`。
-/
import DLMST.DrvRam

namespace DLMST

open Session

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : WGraph V E}

namespace Session

/-! ## 1. `P`-不变量与它在查找/合并/扫描下的保持 -/

/-- 端口集 `S` 上的三条不变量：冻结森林与快捷层都把 `S` 映入 `S`，且非根都在 `S`。 -/
structure PInv (S : Finset V) (L : LSS V) : Prop where
  /-- 冻结森林把 `S` 映入 `S`。 -/
  f_closed : ∀ v ∈ S, L.f v ∈ S
  /-- 快捷层把 `S` 映入 `S`。 -/
  p_closed : ∀ v ∈ S, L.p v ∈ S
  /-- 快捷层的非根都在 `S`。 -/
  p_nonroot : ∀ v, L.p v ≠ v → v ∈ S

/-- 全集上的不变量是自动的。 -/
theorem PInv.univ (L : LSS V) : PInv Finset.univ L where
  f_closed := fun _ _ => Finset.mem_univ _
  p_closed := fun _ _ => Finset.mem_univ _
  p_nonroot := fun _ _ => Finset.mem_univ _

/-- 初始态上任意端口集满足不变量（两层都是恒等）。 -/
theorem PInv.init (S : Finset V) : PInv S (initLSS (V := V)) where
  f_closed := fun _ hv => hv
  p_closed := fun _ hv => hv
  p_nonroot := fun v h => absurd (rfl : (initLSS (V := V)).p v = v) h

/-- 从 `S` 出发的轨道整段留在 `S`（只需一步闭合）。 -/
theorem orbit_mem_of_closed {p : V → V} {S : Finset V} (hcl : ∀ v ∈ S, p v ∈ S) {x : V}
    (hx : x ∈ S) : ∀ k, orbit p k x ∈ S := by
  intro k
  induction k with
  | zero => rw [orbit_zero]; exact hx
  | succ k ih => rw [orbit_succ]; exact hcl _ ih

/-- 根留在 `S`（`f`-根或 `p`-根同理）。 -/
theorem rootO_mem_of_closed {p : V → V} (ac : OrbitAcyclic p) {S : Finset V}
    (hcl : ∀ v ∈ S, p v ∈ S) {x : V} (hx : x ∈ S) : rootO p ac x ∈ S :=
  orbit_mem_of_closed hcl hx (dep p ac x)

/-- 查找保持 `P`-不变量（压缩只把链上点挂到根，根与链都在 `S`）。 -/
theorem PInv.find {S : Finset V} {L : LSS V} (hS : PInv S L) {x : V} (hx : x ∈ S) :
    PInv S (L.find x) where
  f_closed := hS.f_closed
  p_closed := by
    intro v hv
    show compressChain L.p L.acp x v ∈ S
    by_cases hc : v ∈ chainSet L.p L.acp x
    · rw [compressChain_of_mem L.acp x hc]
      exact rootO_mem_of_closed L.acp hS.p_closed hx
    · rw [compressChain_of_not_mem L.acp x hc]
      exact hS.p_closed v hv
  p_nonroot := by
    intro v hne
    by_cases hc : v ∈ chainSet L.p L.acp x
    · obtain ⟨k, _, hk⟩ := (mem_chainSet L.acp x v).mp hc
      rw [← hk]
      exact orbit_mem_of_closed hS.p_closed hx k
    · change compressChain L.p L.acp x v ≠ v at hne
      rw [compressChain_of_not_mem L.acp x hc] at hne
      exact hS.p_nonroot v hne

/-- 合并保持 `P`-不变量（两层都只在 `v = b` 处改成 `a`，`a, b ∈ S`）。 -/
theorem PInv.link {S : Finset V} {L : LSS V} (hS : PInv S L) {a b : V} (haS : a ∈ S)
    (hbS : b ∈ S) (ha : L.f a = a) (hb : L.f b = b) (hab : a ≠ b)
    (hle : L.sz b ≤ L.sz a) (hcard : L.sz a + L.sz b ≤ Fintype.card V) :
    PInv S (L.link a b ha hb hab hle hcard) where
  f_closed := by
    intro v hv
    show linkP L.f a b v ∈ S
    unfold linkP
    by_cases hvb : v = b
    · rw [if_pos hvb]; exact haS
    · rw [if_neg hvb]; exact hS.f_closed v hv
  p_closed := by
    intro v hv
    show linkP L.p a b v ∈ S
    unfold linkP
    by_cases hvb : v = b
    · rw [if_pos hvb]; exact haS
    · rw [if_neg hvb]; exact hS.p_closed v hv
  p_nonroot := by
    intro v hne
    change linkP L.p a b v ≠ v at hne
    unfold linkP at hne
    by_cases hvb : v = b
    · rw [hvb]; exact hbS
    · rw [if_neg hvb] at hne
      exact hS.p_nonroot v hne

/-- 一串查找保持 `P`-不变量（查找点都在 `S` 内）。 -/
theorem PInv.runFind {S : Finset V} {L : LSS V} (hS : PInv S L) :
    ∀ (l : List V), (∀ x ∈ l, x ∈ S) → PInv S (L.runFind l) := by
  intro l
  induction l generalizing L with
  | nil => intro _; exact hS
  | cons x xs ih =>
    intro hl
    show PInv S ((L.find x).runFind xs)
    exact ih (hS.find (hl x List.mem_cons_self))
      (fun y hy => hl y (List.mem_cons_of_mem x hy))

/-- 一步扫描保持 `P`-不变量（只需两端点在 `S`）。 -/
theorem PInv.scanStep {S : Finset V} {L : LSS V} (hS : PInv S L) (G : WGraph V E) {e : E}
    (hs : G.src e ∈ S) (hd : G.dst e ∈ S) : PInv S (scanStep G L e) := by
  have hL1 : PInv S (scanL1 G L e) := by
    show PInv S (L.runFind [G.src e, G.dst e])
    apply hS.runFind
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hs
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact hd
      · exact absurd hx'' List.not_mem_nil
  show PInv S (scanStepT G L e).1
  unfold scanStepT
  by_cases hc : scanA G L e = scanB G L e
  · rw [dif_pos hc]; exact hL1
  · rw [dif_neg hc]
    have hA : scanA G L e ∈ S := rootO_mem_of_closed (scanL1 G L e).acf hL1.f_closed hs
    have hB : scanB G L e ∈ S := rootO_mem_of_closed (scanL1 G L e).acf hL1.f_closed hd
    by_cases hle : (scanL1 G L e).sz (scanB G L e) ≤ (scanL1 G L e).sz (scanA G L e)
    · rw [dif_pos hle]
      exact hL1.link hA hB (scanHa G L e) (scanHb G L e) hc hle (scanHcard G L e hc)
    · rw [dif_neg hle]
      exact hL1.link hB hA (scanHb G L e) (scanHa G L e) (Ne.symm hc)
        (Nat.le_of_not_le hle) (scanHcardSwap G L e hc)

/-- 整串扫描保持 `P`-不变量（只需每条边的端点在 `S`）。 -/
theorem PInv.scanRun {S : Finset V} {L : LSS V} (hS : PInv S L) (G : WGraph V E) :
    ∀ (es : List E), (∀ e ∈ es, G.src e ∈ S ∧ G.dst e ∈ S) →
      PInv S (scanRun G L es) := by
  intro es
  induction es generalizing L with
  | nil => intro _; exact hS
  | cons e es ih =>
    intro he
    show PInv S (Session.scanRun G (Session.scanStep G L e) es)
    exact ih (hS.scanStep G (he e List.mem_cons_self).1 (he e List.mem_cons_self).2)
      (fun f hf => he f (List.mem_cons_of_mem e hf))

/-! ## 2. `P`-限制的秩上限 -/

/-- 初始态的秩势为零。 -/
theorem rankUsed_init : rankUsed (initLSS (V := V)).toPSS.p (initLSS (V := V)).toPSS.sz = 0 := by
  unfold rankUsed
  apply Finset.sum_eq_zero
  intro v _
  exact if_pos rfl

/-- **`P`-限制的秩势上界**：`PInv S L ⟹ rankUsed ≤ |S|·log₂|S|`。 -/
theorem rankUsed_le_cardFinset {S : Finset V} {L : LSS V} (hS : PInv S L) :
    rankUsed L.p L.sz ≤ S.card * Nat.log2 S.card := by
  unfold rankUsed
  have hterm : ∀ v : V,
      (if L.p v = v then 0 else Nat.log2 (L.sz (L.p v))) ≤ Nat.log2 S.card := by
    intro v
    by_cases h : L.p v = v
    · rw [if_pos h]; exact Nat.zero_le _
    · rw [if_neg h]
      apply log2_le_log2
      rw [L.mass (L.p v)]
      apply Finset.card_le_card
      intro w hw
      rw [mem_desc] at hw
      obtain ⟨k, hk⟩ := hw
      by_contra hwS
      have hpw : L.p w = w := by
        by_contra hne
        exact hwS (hS.p_nonroot w hne)
      obtain ⟨j, hj1, hjo⟩ := L.hsc w
      have hfo : L.f w = w := L.acf w j hj1 (hjo.trans hpw)
      rw [orbit_of_fix L.f hfo k] at hk
      exact hwS (by rw [hk]; exact hS.p_closed v (hS.p_nonroot v h))
  have hsplit : S.sum (fun v => (if L.p v = v then 0 else Nat.log2 (L.sz (L.p v))))
      = Finset.univ.sum (fun v => (if L.p v = v then 0 else Nat.log2 (L.sz (L.p v)))) :=
    Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => by
      have hpv : L.p v = v := by
        by_contra hne
        exact hv (hS.p_nonroot v hne)
      rw [if_pos hpv])
  calc Finset.univ.sum (fun v => (if L.p v = v then 0 else Nat.log2 (L.sz (L.p v))))
      = S.sum (fun v => (if L.p v = v then 0 else Nat.log2 (L.sz (L.p v)))) := hsplit.symm
    _ ≤ S.sum (fun _ => Nat.log2 S.card) := Finset.sum_le_sum (fun v _ => hterm v)
    _ = S.card * Nat.log2 S.card := by rw [Finset.sum_const, smul_eq_mul]

/-- **`P`-限制的整串扫描账单**：从 `initLSS` 出发扫端点在 `S` 的边表，
`cost ≤ 4|es| + |S|·log₂|S|`（环境常数在预算账两端相消）。 -/
theorem scanTrace_cost_le_S (G : WGraph V E) (es : List E) {S : Finset V}
    (hends : ∀ e ∈ es, G.src e ∈ S ∧ G.dst e ∈ S) :
    (scanTrace G (initLSS (V := V)) es).2.cost
      ≤ 4 * es.length + S.card * Nat.log2 S.card := by
  have hb := scanTrace_budget G (initLSS (V := V)) es
  have hPinv : PInv S (scanTrace G (initLSS (V := V)) es).1 := by
    rw [scanTrace_fst]
    exact (PInv.init S).scanRun G es hends
  have hR : rankUsed (scanTrace G (initLSS (V := V)) es).1.toPSS.p
      (scanTrace G (initLSS (V := V)) es).1.toPSS.sz ≤ S.card * Nat.log2 S.card :=
    rankUsed_le_cardFinset hPinv
  have hRc : rankUsed (scanTrace G (initLSS (V := V)) es).1.toPSS.p
      (scanTrace G (initLSS (V := V)) es).1.toPSS.sz
      ≤ Fintype.card V * Nat.log2 (Fintype.card V) :=
    rankUsed_le_card (scanTrace G (initLSS (V := V)) es).1.toPSS.inv
      (scanTrace G (initLSS (V := V)) es).1.toPSS.ac
  have hPcap : S.card * Nat.log2 S.card ≤ Fintype.card V * Nat.log2 (Fintype.card V) :=
    Nat.mul_le_mul (Finset.card_le_univ S) (log2_le_log2 (Finset.card_le_univ S))
  have hPi := rankUsed_init (V := V)
  unfold rankBudget at hb
  rw [hPi] at hb
  omega

end Session

/-! ## 3. 驱动实例：每份调用的 `P`-账单 -/

namespace DriverLite

variable [LinearOrder E] [Nonempty E] {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- `flat` 的每条边都是实例边，故端点在 `P`（`hends`）。 -/
theorem flat_ends (R : DriverLite G P E₀ t) {e : E} (he : e ∈ R.flat) :
    G.src e ∈ P ∧ G.dst e ∈ P :=
  R.hends e (by rw [← R.flat_toFinset, List.mem_toFinset]; exact he)

/-- **每份调用的 `P`-账单**：`≤ 4|E₀| + |P|·log₂|P|`。 -/
theorem scan_cost_le_P (R : DriverLite G P E₀ t) :
    (scanTrace G (initLSS (V := V)) R.flat).2.cost ≤ 4 * E₀.card + P.card * Nat.log2 P.card := by
  have h := scanTrace_cost_le_S (S := P) G R.flat (fun e he => R.flat_ends he)
  rwa [R.flat_length] at h

end DriverLite

end DLMST

/-! ## 4. 逐实例、逐层、逐族求和（常数 `log₂|V|`） -/

namespace DLMST

open Session

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  [Nonempty E] {G : WGraph V E}

namespace AlgoBill

variable {tOf : Finset V → Finset E → ℕ}

/-- **按实例的 `P`-账单**：`≤ 4|E₀| + |P|·log₂|P|`。 -/
theorem callBill_le_P
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) (a : Inst V E) :
    callBill DL a ≤ 4 * a.2.card + a.1.card * Nat.log2 a.1.card :=
  DriverLite.scan_cost_le_P (DL a.1 a.2)

/-- **层的 `P`-账单和**：`≤ 4·edges + log₂|V|·verts`。 -/
theorem level_bill_le_P
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) (L : Level V E) :
    L.insts.sum (fun a => callBill DL a)
      ≤ 4 * L.edges + Nat.log2 (Fintype.card V) * L.verts := by
  have h := Finset.sum_le_sum (fun a (_ : a ∈ L.insts) => callBill_le_P DL a)
  have h2 : L.insts.sum (fun a => 4 * a.2.card + a.1.card * Nat.log2 a.1.card)
      ≤ L.insts.sum (fun a => 4 * a.2.card + Nat.log2 (Fintype.card V) * a.1.card) := by
    apply Finset.sum_le_sum
    intro a _
    have hK : a.1.card * Nat.log2 a.1.card ≤ Nat.log2 (Fintype.card V) * a.1.card := by
      calc a.1.card * Nat.log2 a.1.card = Nat.log2 a.1.card * a.1.card := Nat.mul_comm _ _
        _ ≤ Nat.log2 (Fintype.card V) * a.1.card :=
            Nat.mul_le_mul_right _ (log2_le_log2 (Finset.card_le_univ a.1))
    omega
  have hsum : L.insts.sum (fun a => 4 * a.2.card + Nat.log2 (Fintype.card V) * a.1.card)
      = 4 * L.edges + Nat.log2 (Fintype.card V) * L.verts := by
    unfold Level.edges Level.verts
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have := le_trans h h2
  rwa [hsum] at this

/-- **逐层求和的 `P`-账单账**：`≤ (4 + log₂|V|)·Σ(verts+edges)`。 -/
theorem family_bill_le_P
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (Ls : ℕ → Level V E) (D : ℕ) :
    (∑ d ∈ Finset.range D, (Ls d).insts.sum (fun a => callBill DL a))
      ≤ (4 + Nat.log2 (Fintype.card V)) *
          ∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges) := by
  have h := Finset.sum_le_sum (fun d (_ : d ∈ Finset.range D) => level_bill_le_P DL (Ls d))
  have hstep : ∀ d ∈ Finset.range D,
      4 * (Ls d).edges + Nat.log2 (Fintype.card V) * (Ls d).verts
        ≤ (4 + Nat.log2 (Fintype.card V)) * ((Ls d).verts + (Ls d).edges) := by
    intro d _
    have e : (4 + Nat.log2 (Fintype.card V)) * ((Ls d).verts + (Ls d).edges)
        = 4 * (Ls d).verts + 4 * (Ls d).edges
          + Nat.log2 (Fintype.card V) * (Ls d).verts
          + Nat.log2 (Fintype.card V) * (Ls d).edges := by
      ring
    rw [e]
    omega
  have h2 := Finset.sum_le_sum hstep
  have h3 : (∑ d ∈ Finset.range D,
        (4 + Nat.log2 (Fintype.card V)) * ((Ls d).verts + (Ls d).edges))
      = (4 + Nat.log2 (Fintype.card V)) *
          ∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges) := by
    rw [Finset.mul_sum]
  have := le_trans h h2
  rwa [h3] at this

/-- **实数版 `P`-账单**：给定层和界 `B`，计数账 `≤ (4 + log₂|V|)·B`。 -/
theorem family_bill_real_le_P
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (Ls : ℕ → Level V E) (D : ℕ) {B : ℝ}
    (hW : (∑ d ∈ Finset.range D, (((Ls d).verts : ℝ) + ((Ls d).edges : ℝ))) ≤ B) :
    ((∑ d ∈ Finset.range D, (Ls d).insts.sum (fun a => callBill DL a) : ℕ) : ℝ)
      ≤ (4 + (Nat.log2 (Fintype.card V) : ℝ)) * B := by
  have h := family_bill_le_P DL Ls D
  have hcast : ((∑ d ∈ Finset.range D, (Ls d).insts.sum (fun a => callBill DL a) : ℕ) : ℝ)
      ≤ ((4 + Nat.log2 (Fintype.card V)) *
          ∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges) : ℕ) := by
    exact_mod_cast h
  have hmul : (((4 + Nat.log2 (Fintype.card V)) *
        (∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges)) : ℕ) : ℝ)
      = (4 + (Nat.log2 (Fintype.card V) : ℝ)) *
        (∑ d ∈ Finset.range D, (((Ls d).verts : ℝ) + ((Ls d).edges : ℝ))) := by
    push_cast
    ring
  have hnonneg : (0 : ℝ) ≤ 4 + (Nat.log2 (Fintype.card V) : ℝ) := by positivity
  calc ((∑ d ∈ Finset.range D, (Ls d).insts.sum (fun a => callBill DL a) : ℕ) : ℝ)
      ≤ ((4 + Nat.log2 (Fintype.card V)) *
          ∑ d ∈ Finset.range D, ((Ls d).verts + (Ls d).edges) : ℕ) := hcast
    _ = (4 + (Nat.log2 (Fintype.card V) : ℝ)) *
        (∑ d ∈ Finset.range D, (((Ls d).verts : ℝ) + ((Ls d).edges : ℝ))) := hmul
    _ ≤ (4 + (Nat.log2 (Fintype.card V) : ℝ)) * B :=
        mul_le_mul_of_nonneg_left hW hnonneg

/-- **全算法计数账（线性×`log₂` 形）**：驱动策略各层的扫描账单总和
`≤ (4 + log₂|V|) × §3.6 的工作量线性界`。 -/
theorem whole_algo_bill_linear
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), DriverLite.EvidenceOn (DL P E₀))
    (hne : ∀ (P : Finset V) (E₀ : Finset E) (i j : Fin (tOf P E₀)) (v : V),
      (selAt G ((DL P E₀).B i j) (fun x => x ∉ (DL P E₀).roundData.F)
        (DL P E₀).quota v).Nonempty)
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).sched e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).sched
        (geomFamilyOn (G := G) (DL P E₀).history (DL P E₀).sched E₀ (DL P E₀).eN) r →
      (EvOn P E₀).c ((DL P E₀).sched x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).history.pref x.1 r.1 r.2)
    (KB : ∀ (P : Finset V) (E₀ : Finset E), DriverLite.KidBound (DL P E₀))
    (P : Finset V) (E₀ : Finset E) {γ : ℝ} (hγ16 : 16 ≤ γ)
    (htd : ∀ (d : ℕ), ∀ a ∈ (Level.chain P E₀ (DriverLite.driverStrategyL DL)
      (DriverLite.driverStrategyL_wf DL) d).insts,
      (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ∀ D : ℕ, ((∑ d ∈ Finset.range D,
        (Level.chain P E₀ (DriverLite.driverStrategyL DL)
          (DriverLite.driverStrategyL_wf DL) d).insts.sum (fun a => callBill DL a) : ℕ) : ℝ) ≤
      (4 + (Nat.log2 (Fintype.card V) : ℝ)) *
        (4 / 3 * (P.card : ℝ) + 4 / 3 * ((E₀.card : ℝ) +
          (10 * (γ ^ 2 * 40000 * Real.sqrt ((E₀.card : ℝ) * (P.card : ℝ))) +
            (64 * γ ^ 7 * ((202 : ℝ) ^ 21 * 2) + 2 * (40000 * γ ^ 2) + 40000 * γ) *
              (P.card : ℝ)))) := by
  intro D
  exact family_bill_real_le_P DL
    (fun d => Level.chain P E₀ (DriverLite.driverStrategyL DL)
      (DriverLite.driverStrategyL_wf DL) d) D
    (DriverLite.work_linear_of_driver_lite DL EvOn hne htOf agree KB P E₀ hγ16 htd D)

end AlgoBill

/-! ## 5. 非空实例 -/

namespace BudgetPDemo

open Session

/-- 初始态上 `{0, 1}` 满足 `P`-不变量。 -/
theorem demo_pinv_init : PInv ({0, 1} : Finset (Fin 3)) (initLSS (V := Fin 3)) :=
  PInv.init _

/-- 真扫描一步后 `univ` 仍满足 `P`-不变量（`PInv.scanRun` 在真实图上运行）。 -/
theorem demo_pinv_step :
    PInv Finset.univ
      (scanRun ScanUFDemo.Gpath3 (initLSS (V := Fin 3)) [(0 : Fin 2)]) := by
  apply (PInv.init Finset.univ).scanRun
  intro e he
  rw [List.mem_singleton] at he
  subst he
  exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩

/-- 初始态秩势为零，故 `≤ |{0,1}|·log₂|{0,1}| = 2`。 -/
theorem demo_rankUsed_le :
    rankUsed (initLSS (V := Fin 3)).p (initLSS (V := Fin 3)).sz
      ≤ ({0, 1} : Finset (Fin 3)).card * Nat.log2 ({0, 1} : Finset (Fin 3)).card :=
  rankUsed_le_cardFinset (PInv.init _)

/-- 真实扫描（一条边）的 `P`-账单：`≤ 4·1 + 3·log₂3`（`V = Fin 3`）。 -/
theorem demo_scan_P :
    (scanTrace ScanUFDemo.Gpath3 (initLSS (V := Fin 3)) [(0 : Fin 2)]).2.cost
      ≤ 4 * 1 + 3 * Nat.log2 3 := by
  have h := scanTrace_cost_le_S (S := Finset.univ) ScanUFDemo.Gpath3 [(0 : Fin 2)]
    (fun e he => by
      rw [List.mem_singleton] at he
      subst he
      exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  simpa using h

/-- 自环实例上的 `P`-账单：`≤ 4·1 + 1·log₂1 = 4`。 -/
theorem demo_scanBill_P_val :
    AlgoBill.scanBill (G := Gloop) (P := Finset.univ) (E₀ := Finset.univ) (t := 1) exLite ≤ 4 := by
  have h := DriverLite.scan_cost_le_P (G := Gloop) (P := Finset.univ) (E₀ := Finset.univ)
    (t := 1) exLite
  have h2 : (scanTrace Gloop (initLSS (V := Fin 1)) exLite.flat).2.cost ≤ 4 := by
    simpa using h
  exact h2

end BudgetPDemo

end DLMST
