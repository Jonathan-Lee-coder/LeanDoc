import DLMST.KidsDisplay
import DLMST.OptDriver
import DLMST.LinearMain

/-!
# 第四百四十五批：§4 收尾链落到 `⊥` 忠实的驱动上——`treeCost ≤ 2k·m` 端到端

第四百四十一批把 §4 的显示重参数化到收缩点数 `n′ = |kidsVerts|`，第四百四十四批把 §3.6 的
每条结论搬到了 `⊥` 忠实的 `Option` 驱动上（无 `hne`／无 `hadm`／无 `[Nonempty E]`）。两支之间
一直缺一段显式的拼装：驱动给出的 §3.6 数（`herrU`、`hrnd`）如何在同一策略上兑现 §4 的逐节点
显示，进而得到可执行代价的线性界。本批把这段接上，**策略固定在带论文基例的叶化驱动**

`driverLeaf DL = Strategy.ofRoundDataTLeaf tOf (fun P E₀ => (DL P E₀).roundData)`

上（`E₀ = ∅` 返回空调用，这是 Algorithm 2 的「若 G′ = ∅ 返回 S」），逐条产出：

* `KidBoundKids`／`KidBoundKids.hrnd`——p. 24 输入计数在**收缩点数** `n′` 上的版本，与
  `DriverLite.KidBound` 逐字同形（`sum_kidE_le_display_form` 的 `n` 本就是自由的）；
* `driverLeaf_eq_of_ne`／`kidsVerts_driverLeaf_of_ne`／`kidsVerts_driverStrategyL`——叶化策略在
  非空实例上与 `driverStrategyL` 一致，其 `n′` 就是 `roundData.toCall.callVerts`（`reindex` 不改
  收缩点集，`callVerts_reindex`）；
* `card_U_le_number_bound_of_tableOpt_n`／`EvidenceOpt.card_U_le_number_bound_kids`——§3.5 的
  `Option` 表界在**任意** `n` 上的副本（原 `card_U_le_number_bound_of_tableOpt` 固定在 `|P|`；
  `card_U_le_number_bound_of_queriesOnOpt` 的 `n` 本就自由），以及它在 `n = n′` 上的驱动包装；
* `herrU_driverLeaf_kids`／`hrounds_driverLeaf_kids`——逐实例的 §3.5／p. 24 数在 `n′` 上：
  `hU` 由 `EvidenceOpt.card_U_le_number_bound_kids` 给出（`hlostKids` 输入）；`hrnd` 由
  `KidBoundKids` 给出；
* `display_driverLeaf_kids`——§4 的逐节点显示 `Σ|Eᵢ| ≤ (1/8)m + displayC γ·√(m·n′)`，经
  `Strategy.display_of_strategy_kids_of_counts`（第四百四十一批）兑现，空实例走空调用分支；
* `strict_driverLeaf`——终止性由显示 + 收缩率经 `children_shrink_kids`（`Σ ≤ m/2`）再经
  `Strategy.strict_of_shrink` 得出，不额外要假设；
* `theorem_4_1_driver_opt`——组装 `linear_time`：`∃ c′, 0 ≤ c′ ∧ ∀ P E₀,
  treeCost (driverLeaf DL) k P E₀ ≤ c′·|E₀|`，常数 `c′ = 2k`。

**边界（诚实，含一处机检揪出的方向错误）**——论文的 §3.5 计数在**那次调用自己的** `n_c` 上陈述
（p. 24–25），§4 的显示在**收缩后**的 `n′` 上（p. 27–28，Lemma 3.1 作用于 `G′`）。本批初稿曾
打算把第四百四十四批的自有-`n` 界沿 `n′ ≤ |P|` 的 `√` 单调性「降到」`n′`——**这是反的**：
`n′ ≤ |P|` 使 `√(|E₀|·n′) ≤ √(|E₀|·|P|)`，`n′` 上的界是**更强**的命题，自有-`n` 界推不出它
（`lake env lean` 在 `linarith` 处如实报错）。正确路线正是论文的：Lemma 3.11 在 `G′` 上重跑，
即 `hlostKids`（`lostOn·log 2 ≤ (2√2+4)t²√(|E₀|·n′) + 2|E₀|/t`）作为 §3.5 在 `n′` 上的输入；
`card_U_le_number_bound_of_tableOpt_n` 把它转成 `herrU`。反向（自有-`n` 显示）已在第四百四十四批
`display_of_driver_opt` 里独立成立，两者不互相推导。其余逐节点前提都保持为论文自己的输入：
`EvOn`（§3.5 证据；其 `hlost` 是自有-`n` 版，可由 `lemma311_onOpt` 兑现）、`hlostKids`（§3.5 在
`G′` 上的 `lostOn` 界）、`agree`（算法对自己查询的回答，§3.5 输入）、`KidBoundKids`（p. 24 输入
数据）、`hFkids`（`|F| ≤ n′`，Certificate 的生成树性）、`hnK`（层级收缩级数 `n_d·4^d ≤ n′`）、
`hnm`（`n ≤ 2m`）、`hhalve`（Borůvka 相位的 `n′ ≤ n/2^{2j}`，`LinearMain.kidsVerts_halve_of_phases`
可从 `BoruvkaHalving` 兑现）、`htd`（层级时间戳 `t = γ(d+1)³`，B2 的记录在案注记）。义务 4 不做。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-! ## 1. `reindex` 不改收缩点集 -/

namespace CallOut

/-- 重标号孩子后收缩点集不变：`n′` 是对 `⋃ kidV` 取的。 -/
theorem callVerts_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (O : CallOut G ι) : (O.reindex e).callVerts = O.callVerts := by
  ext v
  rw [mem_callVerts, mem_callVerts]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e.symm i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨e i, by simpa [CallOut.reindex] using hi⟩

end CallOut

section TableOptN

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ} {P : Finset V} {E₀ : Finset E}

/-- **表史的 §3.5 界（`Option` 版），任意 `n`**：`card_U_le_number_bound_of_tableOpt` 的
`n`-自由副本——`card_U_le_number_bound_of_queriesOnOpt` 的 `n` 本就自由，只需把 `hlost`
放在同一个 `n` 上。§4 的显示要求在 `n = n′` 上取值（论文把 Lemma 3.11 作用于 `G′`）。 -/
theorem card_U_le_number_bound_of_historyOpt_n (D : CallOut.RoundData G P E₀ ι t)
    (H : HistoryOpt V E t)
    (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), E ≃ Fin (Fintype.card E))
    (hcons : H.Consistent (G := G))
    (hF : ∀ b i, IsForest G (H.forest b i))
    (hFsp : H.hFsp)
    (c : ∀ r : Fin t × Fin t, {e : E // e ∈ E₀ ∧ slot e = r} → Pref)
    (hc : ∀ r, c r ∈ geomFamilyOnOpt (G := G) H slot E₀ eN r)
    (ht : 2 ≤ t) {n : ℝ} (hn : 0 ≤ n)
    (h : ∀ e ∈ E₀, ¬ supported G D.F e →
      H.errOf (estOfOn E₀ slot c) e (slot e))
    (hlost : (H.lostOn E₀ slot : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * n) +
        2 * (E₀.card : ℝ) / (t : ℝ))
    (hagree : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ slot e = r}),
      x ∈ sampleSetsOn E₀ ht slot
        (geomFamilyOnOpt (G := G) H slot E₀ eN) r →
      c (slot x.1) ⟨x.1, x.2.1, rfl⟩ =
        H.pref x.1 r.1 r.2) :
    ((D.toCall.U).card : ℝ) ≤ 10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * n) +
      4 * (E₀.card : ℝ) / (t : ℝ) := by
  set A := geomFamilyOnOpt (G := G) H slot E₀ eN with hA
  have htr : ∀ r : Fin t × Fin t,
      (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => H.pref x.1 (slot x.1).1 (slot x.1).2) ∈ A r :=
    truth_of_historyOpt_slotOn (G := G) H E₀ hcons hF hFsp slot eN
  have hest : ∀ r : Fin t × Fin t,
      (fun x : {e : E // e ∈ E₀ ∧ slot e = r} => estOfOn E₀ slot c x.1) ∈ A r :=
    est_of_choiceOnOpt (G := G) H slot E₀ eN c hc
  have hagree' : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ slot e = r}),
      x ∈ sampleSetsOn E₀ ht slot A r →
        estOfOn E₀ slot c x.1 = H.pref x.1 (slot x.1).1 (slot x.1).2 := by
    intro r x hx
    obtain ⟨e', hE, he⟩ := x
    rw [estOfOn_of_mem E₀ slot c hE]
    cases he
    exact hagree (slot e') ⟨e', hE, rfl⟩ hx
  have hmain := CallOut.RoundData.card_U_le_number_bound_of_queriesOnOpt (D := D) H
    (estOfOn E₀ slot c) slot ht (Nat.cast_nonneg _) hn le_rfl A htr hest
    hagree' h hlost
  rw [congrArg Finset.card (CallOut.RoundData.toCall_U_eq D)]
  exact hmain

/-- 表史版（`historyOptOfTable` 的三个结构事实自动给出）。 -/
theorem card_U_le_number_bound_of_tableOpt_n (D : CallOut.RoundData G P E₀ ι t)
    (B : Fin t → Fin t → Finset E) (k : ℕ)
    (slot : E → Fin t × Fin t)
    (eN : ∀ (b i : Fin t), E ≃ Fin (Fintype.card E))
    (c : ∀ r : Fin t × Fin t, {e : E // e ∈ E₀ ∧ slot e = r} → Pref)
    (hc : ∀ r, c r ∈ geomFamilyOnOpt (G := G) (historyOptOfTable D B k) slot E₀ eN r)
    (ht : 2 ≤ t) {n : ℝ} (hn : 0 ≤ n)
    (h : ∀ e ∈ E₀, ¬ supported G D.F e →
      (historyOptOfTable D B k).errOf (estOfOn E₀ slot c) e (slot e))
    (hlost : ((historyOptOfTable D B k).lostOn E₀ slot : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * n) +
        2 * (E₀.card : ℝ) / (t : ℝ))
    (hagree : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ slot e = r}),
      x ∈ sampleSetsOn E₀ ht slot
        (geomFamilyOnOpt (G := G) (historyOptOfTable D B k) slot E₀ eN) r →
      c (slot x.1) ⟨x.1, x.2.1, rfl⟩ =
        (historyOptOfTable D B k).pref x.1 r.1 r.2) :
    ((D.toCall.U).card : ℝ) ≤ 10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * n) +
      4 * (E₀.card : ℝ) / (t : ℝ) :=
  card_U_le_number_bound_of_historyOpt_n D (historyOptOfTable D B k) slot eN
    (historyOptOfRoundData_consistent D _)
    (isForest_historyOptOfRoundData D _)
    (historyOptOfTable_hFsp D B k)
    c hc ht hn h hlost hagree

end TableOptN

namespace Strategy

/-- 轮数据策略的收缩点集就是其调用的收缩点集。 -/
theorem kidsVerts_ofRoundDataT {k : ℕ} (tOf : Finset V → Finset E → ℕ)
    (RD : ∀ (P : Finset V) (E₀ : Finset E), CallOut.RoundData G P E₀ (Fin k) (tOf P E₀))
    (P : Finset V) (E₀ : Finset E) :
    kidsVerts (ofRoundDataT tOf RD) P E₀ = (RD P E₀).toCall.callVerts := by
  show ((RD P E₀).toCall.reindex finProdFinEquiv).callVerts = _
  exact CallOut.callVerts_reindex finProdFinEquiv (RD P E₀).toCall

end Strategy

namespace DriverLite

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-! ## 2. p. 24 的输入计数，在收缩点数 `n′` 上 -/

/-- **p. 24 输入数据（`⊥` 忠实驱动，`n′` 版）**：与 `KidBound` 逐字同形，只是每条估算落在
`n′ = |callVerts|` 上。 -/
structure KidBoundKids (R : DriverLite G P E₀ t) where
  roundIn : Fin (t ^ 2) → Finset E
  blkIn : Fin t → Finset E
  hsub : ∀ p : Fin (t ^ 2) × Fin 1,
    R.roundData.inp' p ⊆
      R.roundData.toCall.U ∪ (Finset.univ.biUnion roundIn ∪ Finset.univ.biUnion blkIn)
  hround : ∀ i, (roundIn i).card ≤ 2 * (R.roundData.toCall.callVerts.card - 1)
  hblk : ∀ b, (blkIn b).card ≤ (R.roundData.toCall.callVerts.card - 1) +
    (8 * t ^ 3) ^ 2 * R.roundData.toCall.callVerts.card

/-- **§3.6 的每调用输入计数在 `n′` 上**：`sum_kidE_le_display_form` 的 `n` 自由，逐字实例化。 -/
theorem KidBoundKids.hrnd (R : DriverLite G P E₀ t) (KB : KidBoundKids R) :
    (∑ i, (R.roundData.toCall.kidE i).card) ≤
      (R.roundData.toCall.U).card + 2 * t ^ 2 * (R.roundData.toCall.callVerts.card - 1) +
        t * ((R.roundData.toCall.callVerts.card - 1) +
          (8 * t ^ 3) ^ 2 * R.roundData.toCall.callVerts.card) :=
  CallOut.RoundData.sum_kidE_le_display_form (D := R.roundData)
    (roundIn := KB.roundIn) (blkIn := KB.blkIn) (r := 8 * t ^ 3)
    (n := R.roundData.toCall.callVerts.card) KB.hsub KB.hround KB.hblk

/-- 同一条计数的实数形式。 -/
theorem KidBoundKids.hrnd_cast (R : DriverLite G P E₀ t) (KB : KidBoundKids R) :
    (((∑ i, (R.roundData.toCall.kidE i).card) : ℕ) : ℝ) ≤
      ((R.roundData.toCall.U).card : ℝ) +
        2 * (t : ℝ) ^ 2 * (((R.roundData.toCall.callVerts.card - 1 : ℕ) : ℝ)) +
          (t : ℝ) * ((((R.roundData.toCall.callVerts.card - 1 : ℕ) : ℝ)) +
            (8 * (t : ℝ) ^ 3) ^ 2 * (R.roundData.toCall.callVerts.card : ℝ)) := by
  exact_mod_cast KB.hrnd R

/-- **§3.5 的每调用界，`n′` 版（`Option`）**：`historyOpt` 的表界在 `n = |callVerts|` 上取值，
即 §4 显示要的 `herrU` 形状；`hlost` 是论文 Lemma 3.11 在收缩图 `G′` 上的输入。 -/
theorem EvidenceOpt.card_U_le_number_bound_kids {R : DriverLite G P E₀ t} (Ev : EvidenceOpt R)
    (ht : 2 ≤ t)
    (hlostKids : (R.historyOpt.lostOn E₀ R.schedOpt : ℝ) * Real.log 2 ≤
      (2 * Real.sqrt 2 + 4) * (t : ℝ) ^ 2 *
        Real.sqrt ((E₀.card : ℝ) * ((R.roundData.toCall.callVerts).card : ℝ)) +
        2 * (E₀.card : ℝ) / (t : ℝ))
    (agree : ∀ (r : Fin t × Fin t) (x : {e : E // e ∈ E₀ ∧ R.schedOpt e = r}),
      x ∈ sampleSetsOn E₀ ht R.schedOpt
        (geomFamilyOnOpt (G := G) R.historyOpt R.schedOpt E₀ R.eNOpt) r →
      Ev.c (R.schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ = R.historyOpt.pref x.1 r.1 r.2) :
    ((R.roundData.toCall.U).card : ℝ) ≤
      10 * (t : ℝ) ^ 2 * Real.sqrt ((E₀.card : ℝ) * ((R.roundData.toCall.callVerts).card : ℝ)) +
        4 * (E₀.card : ℝ) / (t : ℝ) := by
  exact card_U_le_number_bound_of_historyOpt_n R.roundData R.historyOpt R.schedOpt R.eNOpt
    R.historyOpt_consistent R.historyOpt_isForest R.historyOpt_hFsp
    Ev.c Ev.hc ht (Nat.cast_nonneg _) Ev.edge_ok hlostKids agree

namespace LeafDriver

variable {tOf : Finset V → Finset E → ℕ}

/-! ## 3. 叶化驱动：定义与结构事实 -/

/-- **带论文基例的驱动策略**：`E₀ = ∅` 返回空调用（Algorithm 2 的基例），其余实例是
`Strategy.ofRoundDataT`。 -/
noncomputable def driverLeaf
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) : Strategy G :=
  Strategy.ofRoundDataTLeaf tOf (fun P E₀ => (DL P E₀).roundData)

theorem driverLeaf_wf
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) :
    Strategy.Wf (driverLeaf DL) :=
  Strategy.ofRoundDataTLeaf_wf tOf (fun P E₀ => (DL P E₀).roundData)

theorem driverLeaf_leaf
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀)) :
    Strategy.Leaf (driverLeaf DL) :=
  Strategy.ofRoundDataTLeaf_leaf tOf (fun P E₀ => (DL P E₀).roundData)

/-- `Leaf`（arity 零）实例上孩子求和为零。 -/
theorem arity_zero_sum (S : Strategy G) (hleaf : Strategy.Leaf S) (P : Finset V) :
    (∑ i : Fin ((S P ∅).1), ((S P ∅).2.kidE i).card) = 0 := by
  have h0 : (S P ∅).1 = 0 := hleaf P
  have : IsEmpty (Fin ((S P ∅).1)) := by
    rw [h0]
    exact ⟨fun i => i.elim0⟩
  simp

/-- `Leaf`（arity 零）实例上收缩点集为空。 -/
theorem arity_zero_kidsVerts (S : Strategy G) (hleaf : Strategy.Leaf S) (P : Finset V) :
    (Strategy.kidsVerts S P ∅).card = 0 := by
  have h0 : (S P ∅).1 = 0 := hleaf P
  have : IsEmpty (Fin ((S P ∅).1)) := by
    rw [h0]
    exact ⟨fun i => i.elim0⟩
  unfold Strategy.kidsVerts
  simp

/-- 在非空实例上，叶化驱动就是 `driverStrategyL`。 -/
theorem driverLeaf_eq_of_ne
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    {P : Finset V} {E₀ : Finset E} (h : E₀ ≠ ∅) :
    driverLeaf DL P E₀ = driverStrategyL DL P E₀ := by
  unfold driverLeaf Strategy.ofRoundDataTLeaf driverStrategyL driverRoundDataL
  rw [dite_eq_right h]

theorem kidsVerts_driverLeaf_of_ne
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    {P : Finset V} {E₀ : Finset E} (h : E₀ ≠ ∅) :
    Strategy.kidsVerts (driverLeaf DL) P E₀ =
      Strategy.kidsVerts (driverStrategyL DL) P E₀ := by
  unfold Strategy.kidsVerts
  rw [driverLeaf_eq_of_ne DL h]

/-- `driverStrategyL` 的收缩点集就是轮数据调用的收缩点集。 -/
theorem kidsVerts_driverStrategyL
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (P : Finset V) (E₀ : Finset E) :
    Strategy.kidsVerts (driverStrategyL DL) P E₀ = (DL P E₀).roundData.toCall.callVerts := by
  unfold driverStrategyL driverRoundDataL
  exact Strategy.kidsVerts_ofRoundDataT tOf (fun P E₀ => (DL P E₀).roundData) P E₀

/-! ## 4. §3.5 的每调用界在 `n′` 上 -/

/-- **§3.5 的每调用界，`n′` 版**：`EvidenceOpt.card_U_le_number_bound_kids` 在收缩点数上给出界
（`hlostKids` 是论文 Lemma 3.11 在 `G′` 上的输入）。空实例走空调用（`U = ∅`）。

注意方向：`n′ ≤ |P|` 使 `√(|E₀|·n′) ≤ √(|E₀|·|P|)`，所以 `n′` 上的界**更强**，不能从第四百四十四批
的自有-`n` 界借单调性得到——§4 的显示确实要求 §3.5 在 `G′` 上重跑一遍。 -/
theorem herrU_driverLeaf_kids
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), EvidenceOpt (DL P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).schedOpt e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).schedOpt
        (geomFamilyOnOpt (G := G) (DL P E₀).historyOpt (DL P E₀).schedOpt E₀ (DL P E₀).eNOpt) r →
      (EvOn P E₀).c ((DL P E₀).schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).historyOpt.pref x.1 r.1 r.2)
    (hlostKids : ∀ (P : Finset V) (E₀ : Finset E),
      ((DL P E₀).historyOpt.lostOn E₀ (DL P E₀).schedOpt : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (((DL P E₀).roundData.toCall.callVerts).card : ℝ)) +
          2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (P : Finset V) (E₀ : Finset E) :
    (((driverLeaf DL P E₀).2.U).card : ℝ) ≤
      10 * ((tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * ((Strategy.kidsVerts (driverLeaf DL) P E₀).card : ℝ))) +
        4 * (E₀.card : ℝ) / (tOf P E₀ : ℝ) := by
  by_cases h : E₀ = ∅
  · subst h
    have hU0 : ((driverLeaf DL P ∅).2.U).card = 0 := by
      unfold driverLeaf Strategy.ofRoundDataTLeaf
      rw [dite_eq_left rfl]
      show ((Strategy.leafCall (G := G) P).U).card = 0
      have hU : (Strategy.leafCall (G := G) P).U = ∅ := by
        unfold CallOut.U
        rw [show (Strategy.leafCall (G := G) P).E₀ = ∅ from rfl]
        simp
      rw [hU]
      simp
    have hkv0 : (Strategy.kidsVerts (driverLeaf DL) P ∅).card = 0 :=
      arity_zero_kidsVerts (driverLeaf DL) (driverLeaf_leaf DL) P
    rw [hU0, hkv0]
    simp
  · have hshape := driverLeaf_eq_of_ne (P := P) DL h
    have hkv := kidsVerts_driverLeaf_of_ne (P := P) DL h
    have hU : (driverStrategyL DL P E₀).2.U = (DL P E₀).roundData.toCall.U :=
      driverStrategyL_U_opt DL P E₀
    have hkv2 : (Strategy.kidsVerts (driverStrategyL DL) P E₀).card =
        (DL P E₀).roundData.toCall.callVerts.card := by
      rw [kidsVerts_driverStrategyL]
    rw [hshape, hkv, hU, hkv2]
    simpa only [mul_assoc] using
      (EvOn P E₀).card_U_le_number_bound_kids (htOf P E₀) (hlostKids P E₀) (agree P E₀)

/-! ## 5. p. 24 的输入计数在 `n′` 上 -/

/-- **p. 24 输入计数，`n′` 版**：非空实例经 `KidBoundKids.hrnd`（reindex 不改 `U`／`Σ kidE`／
`n′`），空实例由空调用给出 `0 ≤ 0`。 -/
theorem hrounds_driverLeaf_kids
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (KBk : ∀ (P : Finset V) (E₀ : Finset E), KidBoundKids (DL P E₀))
    (P : Finset V) (E₀ : Finset E) :
    (((∑ i, ((driverLeaf DL P E₀).2.kidE i).card) : ℕ) : ℝ) ≤
      (((driverLeaf DL P E₀).2.U).card : ℝ) +
        2 * (tOf P E₀ : ℝ) ^ 2 *
          ((((Strategy.kidsVerts (driverLeaf DL) P E₀).card - 1 : ℕ) : ℝ)) +
          (tOf P E₀ : ℝ) *
            ((((Strategy.kidsVerts (driverLeaf DL) P E₀).card - 1 : ℕ) : ℝ) +
              (8 * (tOf P E₀ : ℝ) ^ 3) ^ 2 *
                ((Strategy.kidsVerts (driverLeaf DL) P E₀).card : ℝ)) := by
  by_cases h : E₀ = ∅
  · subst h
    have hsum0 : (∑ i : Fin ((driverLeaf DL P ∅).1),
        ((driverLeaf DL P ∅).2.kidE i).card) = 0 :=
      arity_zero_sum (driverLeaf DL) (driverLeaf_leaf DL) P
    have hU0 : ((driverLeaf DL P ∅).2.U).card = 0 := by
      unfold driverLeaf Strategy.ofRoundDataTLeaf
      rw [dite_eq_left rfl]
      show ((Strategy.leafCall (G := G) P).U).card = 0
      have hU : (Strategy.leafCall (G := G) P).U = ∅ := by
        unfold CallOut.U
        rw [show (Strategy.leafCall (G := G) P).E₀ = ∅ from rfl]
        simp
      rw [hU]
      simp
    have hkv0 : (Strategy.kidsVerts (driverLeaf DL) P ∅).card = 0 :=
      arity_zero_kidsVerts (driverLeaf DL) (driverLeaf_leaf DL) P
    rw [hsum0, hU0, hkv0]
    simp
  · have hshape := driverLeaf_eq_of_ne (P := P) DL h
    have hkv := kidsVerts_driverLeaf_of_ne (P := P) DL h
    have hsum : ((∑ i, ((driverStrategyL DL P E₀).2.kidE i).card : ℕ) : ℝ) =
        (((∑ i, ((DL P E₀).roundData.toCall.kidE i).card) : ℕ) : ℝ) :=
      congrArg (fun n : ℕ => (n : ℝ)) (sum_kidE_driverStrategyL_opt DL P E₀)
    have hU : (driverStrategyL DL P E₀).2.U = (DL P E₀).roundData.toCall.U :=
      driverStrategyL_U_opt DL P E₀
    have hkv2 : (Strategy.kidsVerts (driverStrategyL DL) P E₀).card =
        (DL P E₀).roundData.toCall.callVerts.card := by
      rw [kidsVerts_driverStrategyL]
    rw [hshape, hkv, hsum, hU, hkv2]
    exact (KBk P E₀).hrnd_cast (DL P E₀)

/-! ## 6. §4 的逐节点显示 -/

/-- **§4 的显示（`n′` 版，`ε = 1/8`）**：叶化驱动的每个实例满足
`Σ|Eᵢ| ≤ (1/8)m + displayC γ·√(m·n′)`。非空实例由 §3.5（`n′` 上的 `U` 界）、p. 24（`n′` 上的输入
计数）与 `t = γ(d+1)³` 的层级时间戳经 `display_of_strategy_kids_of_counts` 兑现；空实例是空调用。 -/
theorem display_driverLeaf_kids
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), EvidenceOpt (DL P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).schedOpt e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).schedOpt
        (geomFamilyOnOpt (G := G) (DL P E₀).historyOpt (DL P E₀).schedOpt E₀ (DL P E₀).eNOpt) r →
      (EvOn P E₀).c ((DL P E₀).schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).historyOpt.pref x.1 r.1 r.2)
    (hlostKids : ∀ (P : Finset V) (E₀ : Finset E),
      ((DL P E₀).historyOpt.lostOn E₀ (DL P E₀).schedOpt : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (((DL P E₀).roundData.toCall.callVerts).card : ℝ)) +
          2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (KBk : ∀ (P : Finset V) (E₀ : Finset E), KidBoundKids (DL P E₀))
    (P : Finset V) (E₀ : Finset E) {γ : ℝ} (hγ128 : 128 ≤ γ)
    (hnm : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ))
    (hFkids : (driverLeaf DL P E₀).2.F.card ≤ (Strategy.kidsVerts (driverLeaf DL) P E₀).card)
    (hnK : ∀ d, d ≤ E₀.card →
      ((Strategy.levelKids (driverLeaf DL) P E₀ (driverLeaf_wf DL) d : ℕ) : ℝ) * 4 ^ d ≤
        ((Strategy.kidsVerts (driverLeaf DL) P E₀).card : ℝ))
    (htd : ∀ (d : ℕ), d ≤ E₀.card →
      ∀ a ∈ (Level.chain P E₀ (driverLeaf DL) (driverLeaf_wf DL) d).insts,
        (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    ((∑ i, ((driverLeaf DL P E₀).2.kidE i).card : ℕ) : ℝ) ≤
      (1 / 8 : ℝ) * (E₀.card : ℝ) +
        displayC γ * Real.sqrt ((E₀.card : ℝ) * ((Strategy.kidsVerts (driverLeaf DL) P E₀).card : ℝ)) := by
  have hγ1 : (1 : ℝ) ≤ γ := by linarith
  have hε : (0 : ℝ) < 1 / 8 := by norm_num
  have hγε : 16 ≤ (1 / 8 : ℝ) * γ := by linarith
  have hS := driverLeaf_wf DL
  have hnmK : ((Strategy.kidsVerts (driverLeaf DL) P E₀).card : ℝ) ≤
      2 * ((driverLeaf DL P E₀).2.E₀.card : ℝ) := by
    have h1 : ((Strategy.kidsVerts (driverLeaf DL) P E₀).card : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast Strategy.kidsVerts_card_le_P _ hS P E₀
    have h2 : (driverLeaf DL P E₀).2.E₀ = E₀ := (hS P E₀).2
    rw [h2]
    linarith
  have key := Strategy.display_of_strategy_kids_of_counts P E₀ (driverLeaf DL) hS
    hγ1 hε hγε hnmK hFkids hnK (fun d hd a ha => ?_) (fun d hd a ha => ?_)
  · rw [show Real.sqrt 2 + γ ^ 2 * 800000 +
        Real.sqrt 2 * ((2 * γ ^ 2 + γ + 64 * γ ^ 7) * ((202 : ℝ) ^ 21 * 2)) = displayC γ
      from rfl] at key
    rw [(hS P E₀).2] at key
    have hF : (0 : ℝ) ≤ ((driverLeaf DL P E₀).2.F.card : ℝ) := Nat.cast_nonneg _
    have hU : (0 : ℝ) ≤ (((driverLeaf DL P E₀).2.U).card : ℝ) := Nat.cast_nonneg _
    linarith
  · -- §3.5 的每调用界，沿链
    by_cases h : a.2 = ∅
    · rw [h]
      have hU0 : ((driverLeaf DL a.1 ∅).2.U).card = 0 := by
        unfold driverLeaf Strategy.ofRoundDataTLeaf
        rw [dite_eq_left rfl]
        show ((Strategy.leafCall (G := G) a.1).U).card = 0
        have hU : (Strategy.leafCall (G := G) a.1).U = ∅ := by
          unfold CallOut.U
          rw [show (Strategy.leafCall (G := G) a.1).E₀ = ∅ from rfl]
          simp
        rw [hU]
        simp
      have hkv0 : (Strategy.kidsVerts (driverLeaf DL) a.1 ∅).card = 0 :=
        arity_zero_kidsVerts (driverLeaf DL) (driverLeaf_leaf DL) a.1
      rw [hU0, hkv0]
      simp
    · have h1 := herrU_driverLeaf_kids DL EvOn htOf agree hlostKids a.1 a.2
      rw [htd d hd a ha] at h1
      exact h1
  · -- p. 24 的输入计数，沿链
    by_cases h : a.2 = ∅
    · rw [h]
      have hsum0 : (∑ i : Fin ((driverLeaf DL a.1 ∅).1),
          ((driverLeaf DL a.1 ∅).2.kidE i).card) = 0 :=
        arity_zero_sum (driverLeaf DL) (driverLeaf_leaf DL) a.1
      have hU0 : ((driverLeaf DL a.1 ∅).2.U).card = 0 := by
        unfold driverLeaf Strategy.ofRoundDataTLeaf
        rw [dite_eq_left rfl]
        show ((Strategy.leafCall (G := G) a.1).U).card = 0
        have hU : (Strategy.leafCall (G := G) a.1).U = ∅ := by
          unfold CallOut.U
          rw [show (Strategy.leafCall (G := G) a.1).E₀ = ∅ from rfl]
          simp
        rw [hU]
        simp
      have hkv0 : (Strategy.kidsVerts (driverLeaf DL) a.1 ∅).card = 0 :=
        arity_zero_kidsVerts (driverLeaf DL) (driverLeaf_leaf DL) a.1
      rw [hsum0, hU0, hkv0]
      simp
    · have h1 := hrounds_driverLeaf_kids DL KBk a.1 a.2
      rw [htd d hd a ha] at h1
      simpa only [mul_assoc] using h1

/-! ## 7. 终止性：由显示与收缩率得出 -/

/-- **`Strict` 是推出的**：逐节点显示（`n′` 版）＋ `n′ ≤ n/2^{2j}` ＋ `n ≤ 2m` 给出
`Σ|Eᵢ| ≤ m/2`（`children_shrink_kids`），进而 `strict_of_shrink`；空实例由 `Leaf` 直接给 `0 ≤ 0`。 -/
theorem strict_driverLeaf
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), EvidenceOpt (DL P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).schedOpt e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).schedOpt
        (geomFamilyOnOpt (G := G) (DL P E₀).historyOpt (DL P E₀).schedOpt E₀ (DL P E₀).eNOpt) r →
      (EvOn P E₀).c ((DL P E₀).schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).historyOpt.pref x.1 r.1 r.2)
    (hlostKids : ∀ (P : Finset V) (E₀ : Finset E),
      ((DL P E₀).historyOpt.lostOn E₀ (DL P E₀).schedOpt : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (((DL P E₀).roundData.toCall.callVerts).card : ℝ)) +
          2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (KBk : ∀ (P : Finset V) (E₀ : Finset E), KidBoundKids (DL P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ) {j : ℕ}
    (hj : displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8)
    (hnm : ∀ (P : Finset V) (E₀ : Finset E),
      ((driverLeaf DL P E₀).2.P.card : ℝ) ≤ 2 * ((driverLeaf DL P E₀).2.E₀.card : ℝ))
    (hhalve : ∀ (P : Finset V) (E₀ : Finset E),
      ((Strategy.kidsVerts (driverLeaf DL) P E₀).card : ℝ) ≤
        ((driverLeaf DL P E₀).2.P.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (hFkids : ∀ (P : Finset V) (E₀ : Finset E),
      (driverLeaf DL P E₀).2.F.card ≤ (Strategy.kidsVerts (driverLeaf DL) P E₀).card)
    (hnK : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), d ≤ E₀.card →
      ((Strategy.levelKids (driverLeaf DL) P E₀ (driverLeaf_wf DL) d : ℕ) : ℝ) * 4 ^ d ≤
        ((Strategy.kidsVerts (driverLeaf DL) P E₀).card : ℝ))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), d ≤ E₀.card →
      ∀ a ∈ (Level.chain P E₀ (driverLeaf DL) (driverLeaf_wf DL) d).insts,
        (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3) :
    Strategy.Strict (driverLeaf DL) := by
  have hγ0 : (0 : ℝ) ≤ γ := by linarith
  have hS := driverLeaf_wf DL
  refine Strategy.strict_of_shrink _ (fun P E₀ => ?_)
  by_cases h : E₀ = ∅
  · subst h
    have h0 : (driverLeaf DL P ∅).1 = 0 := driverLeaf_leaf DL P
    simp [h0]
  · refine Strategy.children_shrink_kids _ P E₀ (C := displayC γ) (ε := 1 / 8) (j := j)
      (displayC_nonneg hγ0) (le_refl _) hj ?_ ?_ (hhalve P E₀)
    · have h' := hnm P E₀
      rwa [(hS P E₀).2] at h'
    · have hnmP : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) := by
        have h' := hnm P E₀
        rw [(hS P E₀).1, (hS P E₀).2] at h'
        exact h'
      exact display_driverLeaf_kids DL EvOn htOf agree hlostKids KBk P E₀ hγ128 hnmP
        (hFkids P E₀) (hnK P E₀) (htd P E₀)

/-! ## 8. Theorem 4.1 端到端 -/

/-- **§4 的线性界，落在 `⊥` 忠实的叶化驱动上**：逐节点显示（`n′` 版）、收缩点率、
`n ≤ 2m`、层级级数与时间戳全部作为逐节点事实给出（均为论文自己的输入），可执行代价
`treeCost` 在每个实例上 `≤ 2k·|E₀|`。`Strict`／`Leaf`／`Wf` 都由结构推出。 -/
theorem theorem_4_1_driver_opt
    (DL : ∀ (P : Finset V) (E₀ : Finset E), DriverLite G P E₀ (tOf P E₀))
    (EvOn : ∀ (P : Finset V) (E₀ : Finset E), EvidenceOpt (DL P E₀))
    (htOf : ∀ (P : Finset V) (E₀ : Finset E), 2 ≤ tOf P E₀)
    (agree : ∀ (P : Finset V) (E₀ : Finset E) (r : Fin (tOf P E₀) × Fin (tOf P E₀))
      (x : {e : E // e ∈ E₀ ∧ (DL P E₀).schedOpt e = r}),
      x ∈ sampleSetsOn E₀ (htOf P E₀) (DL P E₀).schedOpt
        (geomFamilyOnOpt (G := G) (DL P E₀).historyOpt (DL P E₀).schedOpt E₀ (DL P E₀).eNOpt) r →
      (EvOn P E₀).c ((DL P E₀).schedOpt x.1) ⟨x.1, x.2.1, rfl⟩ =
        (DL P E₀).historyOpt.pref x.1 r.1 r.2)
    (hlostKids : ∀ (P : Finset V) (E₀ : Finset E),
      ((DL P E₀).historyOpt.lostOn E₀ (DL P E₀).schedOpt : ℝ) * Real.log 2 ≤
        (2 * Real.sqrt 2 + 4) * (tOf P E₀ : ℝ) ^ 2 *
          Real.sqrt ((E₀.card : ℝ) * (((DL P E₀).roundData.toCall.callVerts).card : ℝ)) +
          2 * (E₀.card : ℝ) / (tOf P E₀ : ℝ))
    (KBk : ∀ (P : Finset V) (E₀ : Finset E), KidBoundKids (DL P E₀))
    {γ : ℝ} (hγ128 : 128 ≤ γ) {j : ℕ}
    (hj : displayC γ * 2 / (2 : ℝ) ^ j ≤ 3 / 8)
    (hnm : ∀ (P : Finset V) (E₀ : Finset E),
      ((driverLeaf DL P E₀).2.P.card : ℝ) ≤ 2 * ((driverLeaf DL P E₀).2.E₀.card : ℝ))
    (hhalve : ∀ (P : Finset V) (E₀ : Finset E),
      ((Strategy.kidsVerts (driverLeaf DL) P E₀).card : ℝ) ≤
        ((driverLeaf DL P E₀).2.P.card : ℝ) / (2 : ℝ) ^ (2 * j))
    (hFkids : ∀ (P : Finset V) (E₀ : Finset E),
      (driverLeaf DL P E₀).2.F.card ≤ (Strategy.kidsVerts (driverLeaf DL) P E₀).card)
    (hnK : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), d ≤ E₀.card →
      ((Strategy.levelKids (driverLeaf DL) P E₀ (driverLeaf_wf DL) d : ℕ) : ℝ) * 4 ^ d ≤
        ((Strategy.kidsVerts (driverLeaf DL) P E₀).card : ℝ))
    (htd : ∀ (P : Finset V) (E₀ : Finset E) (d : ℕ), d ≤ E₀.card →
      ∀ a ∈ (Level.chain P E₀ (driverLeaf DL) (driverLeaf_wf DL) d).insts,
        (tOf a.1 a.2 : ℝ) = γ * ((d : ℝ) + 1) ^ 3)
    (kn : ℕ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (P : Finset V) (E₀ : Finset E),
      ((treeCost (driverLeaf DL) kn P E₀ : ℕ) : ℝ) ≤ c' * (E₀.card : ℝ) :=
  linear_time (driverLeaf DL) (driverLeaf_wf DL)
    (strict_driverLeaf DL EvOn htOf agree hlostKids KBk hγ128 hj hnm hhalve hFkids hnK htd)
    (driverLeaf_leaf DL) hγ128 hj hnm hhalve
    (fun P E₀ => by
      have hnmP : (P.card : ℝ) ≤ 2 * (E₀.card : ℝ) := by
        have h' := hnm P E₀
        rw [(driverLeaf_wf DL P E₀).1, (driverLeaf_wf DL P E₀).2] at h'
        exact h'
      exact display_driverLeaf_kids DL EvOn htOf agree hlostKids KBk P E₀ hγ128 hnmP
        (hFkids P E₀) (hnK P E₀) (htd P E₀))
    kn

end LeafDriver

end DriverLite

end DLMST
