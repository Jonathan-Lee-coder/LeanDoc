import DLMST.ConnDecide

/-!
# 第三百一十八批：B2 第二块——单位代价模型与**带计数的**可执行 Kruskal（CostModel）

第 317 批把 Kruskal 的连通判定做成计算（`reachC`／`stepK`／`KK`）。本批给它配一个
**显式代价模型**，并把「这段代码要做多少次成员测试」证成定理：

* `Op`／`Op.cost`／`cost`——单位代价 RAM 的操作枚举与代价（本批只用到测试 `test`）；
* `growW`／`reachNW`／`reachCW`——与 `grow`／`reachN`／`reachC` **同值**（`reachCW_fst`）
  且带计数：每轮恰好测 `|F|` 条边（`reachCW_work : 计数 = |V|·|F|`）；
* `stepKW`——`stepK` 的计数版（`stepKW_fst`、`stepKW_work : 计数 = |V|·|F| + 1`）；
* `KKW`——计数版累加器（`KKW_fst` 与 `KK` 同值；`KKW_isMSFOf` 其输出是 MSF）；
* **`KKW_bound`**／**`KKW_bound_univ`**：扫描 `l` 的测试数
  `≤ |l|·(|V|·|F ∪ l| + 1) ≤ |l|·(|V|·|E| + 1)`——这是对**可执行代码**的模型内计数上界；
* `cost_trace`：把计数读成测试操作的代价（`cost (replicate n test) = n`）；
* `decide` 见证：`Gpc` 上 `KKW [0,1] ∅` 的输出 `{0,1}` 与计数 `5`。

**诚实结论（这是自建实现层的剩余内容，不是论文的一环）**：本批的闭包判定每轮全扫 `F`，故整条
Kruskal 是 `Θ(|l|·|V|·|E|)` 次测试——**二次**。**论文不规定连通性数据结构、也不为此计费**
（只数边权比较与成功 admissibility 测试，时间经 Pettie–Ramachandran [PR02] 归约，外部引用、
未机检）；要让本层的可执行 Kruskal 真正运行，需要近线性连通结构（并查集＋路径压缩/秩），
其代价分析未写（约 600–900 行，且仍带 log 因子）。因此「模型内可执行」已落地、「模型内线性
上界」仍未落地——但后者不是论文线性命题的一环。义务 4 不在范围。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-! ### 1. 单位代价模型 -/

/-- 本批用到的操作种类：成员测试与写入（各计价 1）。 -/
inductive Op where
  | test
  | write
  deriving DecidableEq, Repr

/-- 单位代价：每次操作计价 1。 -/
def Op.cost : Op → ℕ
  | .test => 1
  | .write => 1

/-- 一段操作序列的代价。 -/
def cost (l : List Op) : ℕ := (l.map Op.cost).sum

/-- `n` 次测试的代价恰为 `n`。 -/
theorem cost_replicate_test : ∀ n : ℕ, cost (List.replicate n Op.test) = n
  | 0 => rfl
  | n + 1 => by
    have ih : (List.map Op.cost (List.replicate n Op.test)).sum = n := cost_replicate_test n
    show 1 + (List.map Op.cost (List.replicate n Op.test)).sum = n + 1
    omega

/-! ### 2. 带计数的闭包（与第 317 批同值） -/

/-- 一轮闭包的计数版：值与 `grow` 相同，计数为 `|F|`（每条边测一次）。 -/
def growW (G : WGraph V E) (s : Finset V) (F : Finset E) : Finset V × ℕ :=
  (grow G s F, F.card)

/-- 迭代的计数版。 -/
def reachNW (G : WGraph V E) (F : Finset E) : ℕ → Finset V → Finset V × ℕ
  | 0, s => (s, 0)
  | n + 1, s => (grow G (reachNW G F n s).1 F, (reachNW G F n s).2 + F.card)

/-- `|V|` 轮闭包的计数版。 -/
def reachCW (G : WGraph V E) (F : Finset E) (a : V) : Finset V × ℕ :=
  reachNW G F (Fintype.card V) {a}

theorem reachNW_fst (G : WGraph V E) (F : Finset E) :
    ∀ (n : ℕ) (s : Finset V), (reachNW G F n s).1 = reachN G F n s
  | 0, s => rfl
  | n + 1, s => by
    show grow G (reachNW G F n s).1 F = grow G (reachN G F n s) F
    rw [reachNW_fst G F n s]

theorem reachNW_work (G : WGraph V E) (F : Finset E) :
    ∀ (n : ℕ) (s : Finset V), (reachNW G F n s).2 = n * F.card
  | 0, s => by
    show (0 : ℕ) = 0 * F.card
    rw [Nat.zero_mul]
  | n + 1, s => by
    show (reachNW G F n s).2 + F.card = (n + 1) * F.card
    rw [reachNW_work G F n s, Nat.succ_mul]

theorem reachCW_fst (G : WGraph V E) (F : Finset E) (a : V) :
    (reachCW G F a).1 = reachC G F a :=
  reachNW_fst G F _ _

/-- **闭包的实际测试次数**：`|V|·|F|`。 -/
theorem reachCW_work (G : WGraph V E) (F : Finset E) (a : V) :
    (reachCW G F a).2 = Fintype.card V * F.card := by
  show (reachNW G F (Fintype.card V) {a}).2 = Fintype.card V * F.card
  rw [reachNW_work]

/-! ### 3. 带计数的 Kruskal 步与累加器 -/

/-- `stepK` 的计数版：一次闭包 ＋ 一次成员测试。 -/
def stepKW (G : WGraph V E) (F : Finset E) (e : E) : Finset E × ℕ :=
  (stepK G F e, (reachCW G F (G.src e)).2 + 1)

theorem stepKW_fst (G : WGraph V E) (F : Finset E) (e : E) :
    (stepKW G F e).1 = stepK G F e := rfl

/-- **一步的实际测试次数**：`|V|·|F| + 1`。 -/
theorem stepKW_work (G : WGraph V E) (F : Finset E) (e : E) :
    (stepKW G F e).2 = Fintype.card V * F.card + 1 := by
  show (reachCW G F (G.src e)).2 + 1 = Fintype.card V * F.card + 1
  rw [reachCW_work]

/-- 计数版累加器：与 `KK` 逐个同值（`KKW_fst`），并记录测试总次数。 -/
def KKW (G : WGraph V E) : List E → Finset E → Finset E × ℕ
  | [], F => (F, 0)
  | a :: as, F =>
    ((KKW G as (stepK G F a)).1,
      (stepKW G F a).2 + (KKW G as (stepK G F a)).2)

theorem KKW_fst (G : WGraph V E) : ∀ (l : List E) (F : Finset E),
    (KKW G l F).1 = KK G l F
  | [], F => rfl
  | a :: as, F => by
    show (KKW G as (stepK G F a)).1 = KK G as (stepK G F a)
    exact KKW_fst G as (stepK G F a)

/-- **模型内计数上界**：初集 `F`、目标容器 `S`（`F ∪ l ⊆ S`）时，
扫描 `l` 的测试数 `≤ |l|·(|V|·|S| + 1)`。 -/
theorem KKW_bound (G : WGraph V E) : ∀ (l : List E) (F S : Finset E),
    F ∪ l.toFinset ⊆ S →
    (KKW G l F).2 ≤ l.length * (Fintype.card V * S.card + 1)
  | [], F, S, hS => by
    show 0 ≤ 0 * (Fintype.card V * S.card + 1)
    rw [Nat.zero_mul]
  | a :: as, F, S, hS => by
    have hstep_sub : stepK G F a ∪ as.toFinset ⊆ S := by
      intro x hx
      apply hS
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases stepK_eq_or_conn G F a with ⟨hr, _⟩ | ⟨ha, _⟩
        · rw [hr] at hx
          exact Finset.mem_union.mpr (Or.inl hx)
        · rw [ha] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_union.mpr (Or.inr (by simp))
          · exact Finset.mem_union.mpr (Or.inl hx)
      · exact Finset.mem_union.mpr
          (Or.inr (List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hx))))
    have hFsub : F ⊆ S := fun x hx => hS (Finset.mem_union.mpr (Or.inl hx))
    have hFcard : F.card ≤ S.card := Finset.card_le_card hFsub
    have hw : (stepKW G F a).2 ≤ Fintype.card V * S.card + 1 := by
      rw [stepKW_work]
      have := Nat.mul_le_mul_left (Fintype.card V) hFcard
      omega
    have ih' := KKW_bound G as (stepK G F a) S hstep_sub
    have hrec : (KKW G (a :: as) F).2 =
        (stepKW G F a).2 + (KKW G as (stepK G F a)).2 := rfl
    rw [hrec]
    set K := Fintype.card V * S.card + 1 with hK
    have h1 : (stepKW G F a).2 ≤ K := hw
    have h2 : (KKW G as (stepK G F a)).2 ≤ as.length * K := ih'
    calc (stepKW G F a).2 + (KKW G as (stepK G F a)).2
        ≤ K + as.length * K := Nat.add_le_add h1 h2
      _ = (as.length + 1) * K := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ = (a :: as).length * (Fintype.card V * S.card + 1) := rfl

/-- 全边容器上的计数上界：`≤ |l|·(|V|·|E| + 1)`。 -/
theorem KKW_bound_univ (G : WGraph V E) (l : List E) (F : Finset E) :
    (KKW G l F).2 ≤ l.length * (Fintype.card V * Fintype.card E + 1) := by
  have h := KKW_bound G l F Finset.univ (by intro x _; exact Finset.mem_univ x)
  simpa [Finset.card_univ] using h

/-- 计数的是**同一段**代码：`KKW` 的输出就是 `KK` 的输出。 -/
theorem KKW_isMSFOf (G : WGraph V E) [LinearOrder E] (l : List E)
    (hsorted : Sorted G l) : IsMSFOf G l.toFinset (KKW G l ∅).1 := by
  rw [KKW_fst]
  exact isMSFOf_KK G l hsorted

/-- 把测试计数读成模型代价：`n` 次 `test` 的代价为 `n`。 -/
theorem cost_trace_KKW (G : WGraph V E) (l : List E) (F : Finset E) :
    cost (List.replicate (KKW G l F).2 Op.test) = (KKW G l F).2 :=
  cost_replicate_test _

/-! ### 4. 内核计算见证 -/

/-- 三点路径图（同第 317 批）。 -/
def Gpc2 : WGraph (Fin 3) (Fin 2) where
  endpoints e := if e = 0 then (0, 1) else (1, 2)
  weight _ := 0

/-- 计数版输出与 `KK` 相同（`{0,1}`）。 -/
example : (KKW Gpc2 [0, 1] (∅ : Finset (Fin 2))).1 = {0, 1} := by decide

/-- 实际测试次数：`1 + (3·1 + 1) = 5`。 -/
example : (KKW Gpc2 [0, 1] (∅ : Finset (Fin 2))).2 = 5 := by decide

/-- 一次闭包步的测试次数为 `3·1 = 3`。 -/
example : (reachCW Gpc2 ({0} : Finset (Fin 2)) (0 : Fin 3)).2 = 3 := by decide

/-- 上界在具体实例上成立且不紧：`5 ≤ 2·(3·2+1) = 14`。 -/
example : (KKW Gpc2 [0, 1] (∅ : Finset (Fin 2))).2 ≤
    2 * (Fintype.card (Fin 3) * Fintype.card (Fin 2) + 1) := by decide

end DLMST