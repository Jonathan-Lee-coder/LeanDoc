import DLMST.RankCount

/-!
# 第四百批：秩毕业引擎——全链查找的会话级总账 `≤ 2m + |V|·log₂|V|`（RankGrad）

边界 (ii)（逆 Ackermann 记账）的**动态组合层**：把全链压缩的「父规模秩」上升做成
势函数，逐步核算一串查找的总代价。第 396 批的秩计数是**静态**的（单状态同秩类计数），
本批把它接到**运行**上：

* `log2_parent_lt_root`：链上点 `v` 若其旧父不是根（`p v ≠ rootO`），则压缩后父的
  `log₂` 秩**严格上升**（沿轨道倍增 `log2_sz_lt_of_reach`）——每个顶点至多毕业
  `log₂|V|` 次；
* `rankUsed p sz := Σ_{v} (if p v = v then 0 else log₂ (sz (p v)))`（已用秩势）；
* `rankUsed_le_card`：`rankUsed ≤ |V| · log₂|V|`（每次 `sz ≤ |V|`）；
* `rankUsed_step`：压缩**不降**任何一点的秩势（链外不动；链上父规模升到根）；
* `gradSet p ac x`：链上前 `dep−1` 个点（根的直子除外）——这些点必然毕业；
  `gradSet_card`（基数 `dep−1`，用轨道在 `dep` 之前的单射性）、`mem_gradSet`；
* `rankUsed_grad_step`：`gradSet` 的点秩势 `+1` 以上；
* **`compress_pot_add`**：`rankUsed + |gradSet| ≤ rankUsed'`（逐点不等式求和）；
* **`compress_find_budget`**：`dep + 1 + rankUsed ≤ rankUsed' + 2`——一次查找的
  `dep+1` 次测试至多 `2` 次「自付」，其余全部毕业；
* 运行层：`costFind`／`runCompress`／`costRun`（状态随查找推进）；**`run_budget`**
  （`cost + 末预算 ≤ 初预算 + 2m`，递减预算形，对列表归纳）、**`run_cost_le`**
  （**`costRun ≤ 2m + |V|·log₂|V|`**——会话级总账）；
* 非空实例 `tP`（`0→1→3, 2→3, 3→3`，`sz = 1,2,1,4`）：`dep 0 = 2`、`gradSet = {0}`、
  `rankUsed = 5 → 6`（毕业确实发生），`t_graduation`。

**边界（诚实）**：这是 `log₂` 秩的毕业账（路径压缩单用的经典 `O(m + n log n)` 界），
**不是**自建实现层的 `T(m,r) ≤ T(m, log₂ r) + O(m)` 递推迭代到 `log*` 的记账（论文没有
并查集，也没有 `T(m,r)`；论文的线性经比较计数 + [PR02] 归约）——把 `log₂` 秩换成
`lev`/`idx` 的逐层递推（`hrec` 实例化）**未写**；合并段（`link`）的势增用第 386 批
`pot_linkP_le` 的粗界（`≤ |V|` 每次）仍非精细；无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 单步：父秩严格上升 -/

/-- 链上点若其旧父不是根，则压缩后父的 `log₂` 秩严格上升。 -/
theorem log2_parent_lt_root {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) {x v : V} (hz : v ∈ chainSet p hac x)
    (hne : p v ≠ rootO p hac x) :
    Nat.log2 (sz (p v)) < Nat.log2 (sz (rootO p hac x)) := by
  obtain ⟨k, hk, hkv⟩ := (mem_chainSet hac x v).mp hz
  have hsucc : p v = orbit p (k + 1) x := by
    rw [← hkv]
    exact (orbit_succ p k x).symm
  have hk1 : k + 1 < dep p hac x := by
    rcases Nat.lt_or_ge (k + 1) (dep p hac x) with h | h
    · exact h
    · exact absurd (by rw [hsucc, orbit_eq_rootO hac h]) hne
  have hreach : orbit p (dep p hac x - (k + 1)) (p v) = rootO p hac x := by
    rw [hsucc]
    rw [orbit_add_reach (p := p) (w := x) (k₁ := k + 1) (k₂ := dep p hac x) (le_of_lt hk1)]
    exact orbit_eq_rootO hac le_rfl
  exact log2_sz_lt_of_reach hwf hac (v := p v) (u := rootO p hac x)
    ⟨dep p hac x - (k + 1), by omega, hreach⟩ hne.symm

/-- 轨道在 `dep` 之前单射：`i, j < dep` 且同点 ⟹ `i = j`。 -/
theorem orbit_inj_below {p : V → V} (hac : OrbitAcyclic p) {x : V} {i j : ℕ}
    (hi : i < dep p hac x) (hj : j < dep p hac x) (h : orbit p i x = orbit p j x) :
    i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exfalso
    have hpos : 0 < j - i := by omega
    have h1 := orbit_add_reach (p := p) (w := x) (k₁ := i) (k₂ := j) (le_of_lt hlt)
    rw [← h] at h1
    exact dep_min hac x hi (hac (orbit p i x) (j - i) hpos h1)
  · exact heq
  · exfalso
    have hpos : 0 < i - j := by omega
    have h1 := orbit_add_reach (p := p) (w := x) (k₁ := j) (k₂ := i) (le_of_lt hgt)
    rw [h] at h1
    exact dep_min hac x hj (hac (orbit p j x) (i - j) hpos h1)

/-! ## 秩势 -/

/-- 已用秩势：非根点父规模的 `log₂` 之和。 -/
def rankUsed (p : V → V) (sz : V → ℕ) : ℕ :=
  ∑ v : V, if p v = v then 0 else Nat.log2 (sz (p v))

/-- 秩势上界：`≤ |V| · log₂|V|`。 -/
theorem rankUsed_le_card {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) :
    rankUsed p sz ≤ Fintype.card V * Nat.log2 (Fintype.card V) := by
  unfold rankUsed
  have h1 : ∀ v : V,
      (if p v = v then 0 else Nat.log2 (sz (p v))) ≤ Nat.log2 (Fintype.card V) := by
    intro v
    by_cases h : p v = v
    · rw [if_pos h]
      exact Nat.zero_le _
    · rw [if_neg h]
      exact log2_le_log2 (sz_le_card hwf hac (p v))
  calc ∑ v : V, (if p v = v then 0 else Nat.log2 (sz (p v)))
      ≤ ∑ _v : V, Nat.log2 (Fintype.card V) := Finset.sum_le_sum (fun v _ => h1 v)
    _ = Fintype.card V * Nat.log2 (Fintype.card V) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- 压缩不降秩势（逐点）。 -/
theorem rankUsed_step {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (x : V) (v : V) :
    (if p v = v then 0 else Nat.log2 (sz (p v)))
      ≤ (if (compressChain p hac x) v = v then 0
          else Nat.log2 (sz ((compressChain p hac x) v))) := by
  by_cases hz : v ∈ chainSet p hac x
  · rw [compressChain_of_mem hac x hz]
    by_cases hrv : rootO p hac x = v
    · have hpv : p v = v := by rw [← hrv]; exact rootO_fix hac x
      rw [if_pos hrv, if_pos hpv]
    · rw [if_neg hrv]
      by_cases hpv : p v = v
      · rw [if_pos hpv]
        exact Nat.zero_le _
      · rw [if_neg hpv]
        obtain ⟨k, hk, hkv⟩ := (mem_chainSet hac x v).mp hz
        rw [show p v = orbit p (k + 1) x from by rw [← hkv]; exact (orbit_succ p k x).symm]
        exact log2_le_log2 (sz_orbit_le_root hwf hac x (k := k + 1) (by omega))
  · rw [compressChain_of_not_mem hac x hz]

/-! ## 毕业集 -/

/-- 毕业集：链上前 `dep−1` 个点（根的直子不在其中）。 -/
noncomputable def gradSet (p : V → V) (hac : OrbitAcyclic p) (x : V) : Finset V :=
  (Finset.range (dep p hac x - 1)).image (fun k => orbit p k x)

/-- 毕业集的成员刻画。 -/
theorem mem_gradSet {p : V → V} (hac : OrbitAcyclic p) {x v : V} :
    v ∈ gradSet p hac x ↔ ∃ k, k < dep p hac x - 1 ∧ orbit p k x = v := by
  unfold gradSet
  simp only [Finset.mem_image, Finset.mem_range]

/-- 毕业集基数 = `dep − 1`。 -/
theorem gradSet_card (p : V → V) (hac : OrbitAcyclic p) (x : V) :
    (gradSet p hac x).card = dep p hac x - 1 := by
  unfold gradSet
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_range]
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    exact orbit_inj_below hac (by have := dep_le hac x; omega) (by have := dep_le hac x; omega) hij

/-- 毕业集的点必然使秩势 `+1` 以上。 -/
theorem rankUsed_grad_step {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) {x v : V} (hv : v ∈ gradSet p hac x) :
    (if p v = v then 0 else Nat.log2 (sz (p v))) + 1
      ≤ (if (compressChain p hac x) v = v then 0
          else Nat.log2 (sz ((compressChain p hac x) v))) := by
  obtain ⟨k, hk, hkv⟩ := (mem_gradSet hac).mp hv
  have hkdep : k < dep p hac x := by omega
  have hmem : v ∈ chainSet p hac x := (mem_chainSet hac x v).mpr ⟨k, hkdep, hkv⟩
  have hfix : p v ≠ v := by
    rw [← hkv]
    exact dep_min hac x hkdep
  have hpv : p v = orbit p (k + 1) x := by
    rw [← hkv]
    exact (orbit_succ p k x).symm
  have hpv_ne : p v ≠ rootO p hac x := by
    rw [hpv]
    intro h
    exact dep_min hac x (show k + 1 < dep p hac x by omega) (by rw [h]; exact rootO_fix hac x)
  have hvne : v ≠ rootO p hac x := by
    rw [← hkv]
    intro h
    exact dep_min hac x hkdep (by rw [h]; exact rootO_fix hac x)
  rw [compressChain_of_mem hac x hmem, if_neg (Ne.symm hvne), if_neg hfix]
  have := log2_parent_lt_root hwf hac hmem hpv_ne
  omega

/-- **压缩的秩势收支**：`rankUsed + |gradSet| ≤ rankUsed'`。 -/
theorem compress_pot_add {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (x : V) :
    rankUsed p sz + (gradSet p hac x).card ≤ rankUsed (compressChain p hac x) sz := by
  have hpt : ∀ v : V,
      (if p v = v then 0 else Nat.log2 (sz (p v))) + (if v ∈ gradSet p hac x then 1 else 0)
        ≤ (if (compressChain p hac x) v = v then 0
            else Nat.log2 (sz ((compressChain p hac x) v))) := by
    intro v
    by_cases hv : v ∈ gradSet p hac x
    · rw [if_pos hv]
      exact rankUsed_grad_step hwf hac hv
    · rw [if_neg hv, Nat.add_zero]
      exact rankUsed_step hwf hac x v
  have hsum_ind : (∑ v : V, (if v ∈ gradSet p hac x then (1 : ℕ) else 0))
      = (gradSet p hac x).card := by
    rw [Finset.sum_ite_mem]
    simp
  calc rankUsed p sz + (gradSet p hac x).card
      = ∑ v : V,
          ((if p v = v then 0 else Nat.log2 (sz (p v)))
            + (if v ∈ gradSet p hac x then 1 else 0)) := by
        rw [Finset.sum_add_distrib, hsum_ind]
        rfl
    _ ≤ ∑ v : V, (if (compressChain p hac x) v = v then 0
            else Nat.log2 (sz ((compressChain p hac x) v))) :=
        Finset.sum_le_sum (fun v _ => hpt v)
    _ = rankUsed (compressChain p hac x) sz := rfl

/-- **一次全链查找的预算**：`dep + 1 + rankUsed ≤ rankUsed' + 2`。 -/
theorem compress_find_budget {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (x : V) :
    dep p hac x + 1 + rankUsed p sz ≤ rankUsed (compressChain p hac x) sz + 2 := by
  have h := compress_pot_add hwf hac x
  have hc := gradSet_card p hac x
  omega

/-! ## 运行层：一串全链查找 -/

/-- 一次全链查找的代价：`dep + 1` 次测试。 -/
noncomputable def costFind (S : PSS V) (x : V) : ℕ := dep S.p S.ac x + 1

/-- 按序执行一串全链查找（状态随查找推进）。 -/
noncomputable def runCompress (S : PSS V) : List V → PSS V
  | [] => S
  | x :: xs => runCompress (S.compress x) xs

/-- 一串查找的总代价。 -/
noncomputable def costRun (S : PSS V) : List V → ℕ
  | [] => 0
  | x :: xs => costFind S x + costRun (S.compress x) xs

/-- 剩余秩预算：`|V|·log₂|V| − rankUsed`（压缩使其减少）。 -/
def rankBudget (p : V → V) (sz : V → ℕ) : ℕ :=
  Fintype.card V * Nat.log2 (Fintype.card V) - rankUsed p sz

/-- **一次全链查找的预算（递减形）**：`dep + 1 + 预算' ≤ 预算 + 2`。 -/
theorem find_budget_decr {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz)
    (hac : OrbitAcyclic p) (x : V) :
    dep p hac x + 1 + rankBudget (compressChain p hac x) sz ≤ rankBudget p sz + 2 := by
  have h := compress_pot_add hwf hac x
  have hc := gradSet_card p hac x
  have hcap : rankUsed p sz ≤ Fintype.card V * Nat.log2 (Fintype.card V) :=
    rankUsed_le_card hwf hac
  have hcap' : rankUsed (compressChain p hac x) sz
      ≤ Fintype.card V * Nat.log2 (Fintype.card V) :=
    rankUsed_le_card (SizeInv_compressChain hwf hac x) (compressChain_acyclic hac x)
  unfold rankBudget
  omega

/-- **运行收支（递减预算）**：`cost + 末预算 ≤ 初预算 + 2m`。 -/
theorem run_budget (S : PSS V) (l : List V) :
    costRun S l + rankBudget (runCompress S l).p (runCompress S l).sz
      ≤ rankBudget S.p S.sz + 2 * l.length := by
  induction l generalizing S with
  | nil =>
    simp [runCompress, costRun]
  | cons x xs ih =>
    have hstep : dep S.p S.ac x + 1 + rankBudget (S.compress x).p (S.compress x).sz
        ≤ rankBudget S.p S.sz + 2 :=
      find_budget_decr S.inv S.ac x
    have hih := ih (S.compress x)
    simp only [runCompress, costRun, costFind, List.length_cons] at hih ⊢
    omega

/-- **会话级总账**：`m` 次全链查找 ≤ `2m + |V|·log₂|V|`。 -/
theorem run_cost_le (S : PSS V) (l : List V) :
    costRun S l ≤ 2 * l.length + Fintype.card V * Nat.log2 (Fintype.card V) := by
  have h := run_budget S l
  have hcap := rankUsed_le_card S.inv S.ac
  unfold rankBudget at h
  omega

/-! ## 非空实例：`0 → 1 → 3`，`2 → 3`，`3 → 3`（`Fin 4`） -/

/-- 实例父函数：`0 ↦ 1`，其余非根 `↦ 3`。 -/
def tP : Fin 4 → Fin 4 := fun v => if v = 0 then 1 else 3

/-- 实例规模表（按大小合并可产生的树：`0` 的子树并入 `3`，`3` 的规模 4）。 -/
def tSz : Fin 4 → ℕ := fun v => if v = 0 then 1 else if v = 1 then 2 else if v = 2 then 1 else 4

theorem tP_zero : tP 0 = 1 := by decide

theorem tP_two : tP 2 = 3 := by decide

theorem tP_three : tP 3 = 3 := by decide

/-- `0` 出发的轨道：`0, 1, 3, 3, …`。 -/
theorem tOrbit0 (k : ℕ) :
    orbit tP k 0 = if k = 0 then 0 else if k = 1 then 1 else 3 := by
  induction k with
  | zero => rw [orbit_zero]; simp
  | succ k ih =>
    rw [orbit_succ, ih]
    by_cases h0 : k = 0
    · subst h0
      simp [tP]
    · rw [if_neg h0]
      by_cases h1 : k = 1
      · subst h1
        simp [tP]
      · rw [if_neg h1]
        rw [if_neg (by omega : ¬ (k + 1 = 0)), if_neg (by omega : ¬ (k + 1 = 1))]
        simp [tP]

/-- `1` 出发的轨道：`1, 3, 3, …`。 -/
theorem tOrbit1 (k : ℕ) : orbit tP k 1 = if k = 0 then 1 else 3 := by
  induction k with
  | zero => rw [orbit_zero]; simp
  | succ k ih =>
    rw [orbit_succ, ih]
    by_cases h0 : k = 0
    · subst h0
      simp [tP]
    · rw [if_neg h0]
      rw [if_neg (by omega : ¬ (k + 1 = 0))]
      simp [tP]

/-- `2` 出发的轨道：`2, 3, 3, …`。 -/
theorem tOrbit2 (k : ℕ) : orbit tP k 2 = if k = 0 then 2 else 3 := by
  induction k with
  | zero => rw [orbit_zero]; simp
  | succ k ih =>
    rw [orbit_succ, ih]
    by_cases h0 : k = 0
    · subst h0
      simp [tP]
    · rw [if_neg h0]
      rw [if_neg (by omega : ¬ (k + 1 = 0))]
      simp [tP]

theorem fin4_two (y : Fin 4) (h0 : y ≠ 0) (h1 : y ≠ 1) : y = 2 ∨ y = 3 :=
  (by decide : ∀ y : Fin 4, y ≠ 0 → y ≠ 1 → y = 2 ∨ y = 3) y h0 h1

theorem t_acyclic : OrbitAcyclic tP := by
  intro x k hk hcyc
  by_cases h0 : x = 0
  · subst h0
    rw [tOrbit0 k] at hcyc
    by_cases k0 : k = 0
    · omega
    rw [if_neg k0] at hcyc
    by_cases k1 : k = 1
    · rw [if_pos k1] at hcyc
      exact absurd hcyc (by decide)
    · rw [if_neg k1] at hcyc
      exact absurd hcyc (by decide)
  · by_cases h1 : x = 1
    · subst h1
      rw [tOrbit1 k] at hcyc
      by_cases k0 : k = 0
      · omega
      rw [if_neg k0] at hcyc
      exact absurd hcyc (by decide)
    · rcases fin4_two x h0 h1 with hx2 | hx3
      · subst hx2
        rw [tOrbit2 k] at hcyc
        by_cases k0 : k = 0
        · omega
        rw [if_neg k0] at hcyc
        exact absurd hcyc (by decide)
      · subst hx3
        rw [orbit_of_fix tP tP_three k] at hcyc
        exact tP_three

theorem t_size : SizeInv tP tSz where
  pos := by decide
  card_le := by decide
  doub := by decide

/-- `dep 0 ≥ 2`（`0`、`1` 都不是不动点）。 -/
theorem t_dep_ge : 2 ≤ dep tP t_acyclic 0 := by
  by_contra h
  have hd : dep tP t_acyclic 0 = 0 ∨ dep tP t_acyclic 0 = 1 := by omega
  have hfix' := dep_fix t_acyclic (0 : Fin 4)
  rcases hd with h0 | h1
  · rw [h0, orbit_zero] at hfix'
    exact absurd hfix' (by decide)
  · rw [h1, orbit_one] at hfix'
    exact absurd hfix' (by decide)

/-- `dep 0 ≤ 2`（`orbit 2 0 = 3` 已是不动点）。 -/
theorem t_dep_le : dep tP t_acyclic 0 ≤ 2 := by
  by_contra h
  exact dep_min t_acyclic (0 : Fin 4) (by omega : 2 < dep tP t_acyclic 0) (by
    rw [tOrbit0 2]
    rw [if_neg (by decide), if_neg (by decide)]
    exact tP_three)

theorem t_dep_eq : dep tP t_acyclic 0 = 2 := by
  have h1 := t_dep_ge
  have h2 := t_dep_le
  omega

theorem t_rootO : rootO tP t_acyclic 0 = 3 := by
  show orbit tP (dep tP t_acyclic 0) 0 = 3
  rw [t_dep_eq, tOrbit0]
  rw [if_neg (by decide), if_neg (by decide)]

theorem t_mem0 : (0 : Fin 4) ∈ chainSet tP t_acyclic 0 :=
  (mem_chainSet t_acyclic 0 0).mpr ⟨0, by have := t_dep_ge; omega, orbit_zero tP 0⟩

theorem t_mem1 : (1 : Fin 4) ∈ chainSet tP t_acyclic 0 :=
  (mem_chainSet t_acyclic 0 1).mpr ⟨1, by have := t_dep_ge; omega, by
    rw [orbit_one]
    exact tP_zero⟩

/-- 压缩 `0` 后全体映到 `3`。 -/
theorem t_compress : compressChain tP t_acyclic 0 = fun _ => (3 : Fin 4) := by
  funext z
  by_cases hz0 : z = 0
  · subst hz0
    rw [compressChain_of_mem t_acyclic 0 t_mem0]
    exact t_rootO
  · by_cases hz1 : z = 1
    · subst hz1
      rw [compressChain_of_mem t_acyclic 0 t_mem1]
      exact t_rootO
    · have hz : z ∉ chainSet tP t_acyclic 0 := by
        intro hmem
        obtain ⟨k, hk, hkv⟩ := (mem_chainSet t_acyclic 0 z).mp hmem
        have hk2 : k < 2 := by
          have := t_dep_le
          omega
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · rw [orbit_zero] at hkv
          exact hz0 hkv.symm
        · rw [orbit_one] at hkv
          rw [tP_zero] at hkv
          exact hz1 hkv.symm
      rw [compressChain_of_not_mem t_acyclic 0 hz]
      rcases fin4_two z hz0 hz1 with h2 | h3
      · subst h2
        exact tP_two
      · subst h3
        exact tP_three

theorem t_rankUsed : rankUsed tP tSz = 5 := by
  unfold rankUsed
  decide

theorem t_rankUsed' : rankUsed (compressChain tP t_acyclic 0) tSz = 6 := by
  rw [t_compress]
  unfold rankUsed
  decide

/-- 毕业集是单点 `{0}`。 -/
theorem t_gradSet_card : (gradSet tP t_acyclic 0).card = 1 := by
  rw [gradSet_card]
  have := t_dep_ge
  have := t_dep_le
  omega

/-- 实例上的收支：`5 + 1 ≤ 6`（毕业确实把秩势推高）。 -/
theorem t_graduation : rankUsed tP tSz + 1 ≤ rankUsed (compressChain tP t_acyclic 0) tSz := by
  have h := compress_pot_add t_size t_acyclic 0
  rw [t_gradSet_card] at h
  have h5 := t_rankUsed
  have h6 := t_rankUsed'
  omega

/-- 实例状态。 -/
noncomputable def tPSS : PSS (Fin 4) := ⟨tP, t_acyclic, tSz, t_size⟩

/-- 实例上的总账：`[0, 1]` 两次查找 ≤ `2·2 + 4·log₂4`。 -/
theorem t_run_cost :
    costRun tPSS [0, 1] ≤ 2 * ([0, 1] : List (Fin 4)).length
      + Fintype.card (Fin 4) * Nat.log2 (Fintype.card (Fin 4)) :=
  run_cost_le tPSS [0, 1]

end Session

end DLMST
