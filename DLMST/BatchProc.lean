import DLMST.DriverCall
import DLMST.SelBridge
import DLMST.InputCount
import DLMST.RoundScan
import DLMST.VertexCost

/-!
# 第 306 批：T2——驱动器数据由调度与选择过程产出

`DriverCall` 目前把批次 `B`、配额与供给假设 `hsupply` 都当字段。本批把它们接到
**调度 + 选择过程**上：

* `cbatch`：调度 `slot` 的规范批次（该轮的实例边），`scanOfSlot` 恰是它的排序
  （`scanOfSlot_eq_sort_cbatch`）；`cbatch_cover`：全体批次覆盖实例。
* `Bcanon`：`(i,j)` 轮的规范批次 = `cbatch` 在 `roundIdx t (i,j)` 处；覆盖性
  （`Bcanon_cover`）与「是实例边」（`Bcanon_sub`）。
* `DriverCall.ofCbatch`：只由调度、门户集、配额与供给假设构造驱动器；其余字段
  （`sc`、`roundData`、`history`）照旧由上一批的推导给出。
* **供给的规模充分条件**（`supply_of_card_gt`）：若某顶点在某轮的批内入射数
  `> |P|−1`，则其中必有非保留森林的边——森林在 `P` 上至多 `|P|−1` 条
  （`card_le_card_sub_one_of_isForest_of_ends`）。由此 `ofCbatchOfSize`：规模够大时
  供给是**定理**而非假设。
* `batchAt_eq_Bv`：第 296 批的逐顶点入射集 `batchAt` 与 §3.2 的 `Bv` 是同一个集合。

**边界**：`hbig`（或等价的供给）仍是调度与批次**联合选择**的产物（B6）；本批把它
降成可判定的计数条件，没有证明存在满足它的调度。`selAt` 的具体实现仍是排序
（第 305 批的语义桥），可执行性与中位查找代价是 B1 其余／B2。
-/

namespace DLMST
open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : WGraph V E} [LinearOrder E]

/-- 调度 `slot` 的规范批次：第 `k` 轮扫描的实例边集（未排序）。 -/
noncomputable def cbatch (E₀ : Finset E) {t : ℕ} (slot : E → Fin (t ^ 2))
    (k : Fin (t ^ 2)) : Finset E :=
  E₀.filter fun e => slot e = k

theorem mem_cbatch {E₀ : Finset E} {t : ℕ} {slot : E → Fin (t ^ 2)} {k : Fin (t ^ 2)}
    {e : E} :
    e ∈ cbatch E₀ slot k ↔ e ∈ E₀ ∧ slot e = k :=
  Finset.mem_filter

theorem cbatch_sub (E₀ : Finset E) {t : ℕ} (slot : E → Fin (t ^ 2)) (k : Fin (t ^ 2)) :
    cbatch E₀ slot k ⊆ E₀ :=
  Finset.filter_subset _ _

/-- 扫描的第 `k` 轮恰是规范批次的排序。 -/
theorem scanOfSlot_eq_sort_cbatch {E₀ : Finset E} {P : Finset V} {t : ℕ}
    (slot : E → Fin (t ^ 2)) (k : Fin (t ^ 2)) :
    scanOfSlot slot P E₀ k.val = (cbatch E₀ slot k).sort (· ≤ ·) := by
  unfold scanOfSlot cbatch
  rw [dite_eq_left k.isLt]

/-- 规范批次覆盖实例。 -/
theorem cbatch_cover (E₀ : Finset E) {t : ℕ} (slot : E → Fin (t ^ 2)) :
    Finset.univ.biUnion (fun k : Fin (t ^ 2) => cbatch E₀ slot k) = E₀ := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp he
    exact (mem_cbatch.mp hk).1
  · intro he
    exact Finset.mem_biUnion.mpr ⟨slot e, Finset.mem_univ _, mem_cbatch.mpr ⟨he, rfl⟩⟩

/-- `(i,j)` 轮的规范批次。 -/
noncomputable def Bcanon (E₀ : Finset E) {t : ℕ} (slot : E → Fin (t ^ 2))
    (i j : Fin t) : Finset E :=
  cbatch E₀ slot (roundIdx t (i, j))

theorem Bcanon_sub (E₀ : Finset E) {t : ℕ} (slot : E → Fin (t ^ 2)) (i j : Fin t) :
    Bcanon E₀ slot i j ⊆ E₀ :=
  cbatch_sub E₀ slot (roundIdx t (i, j))

/-- 每个实例边都落在某一轮的规范批次里。 -/
theorem Bcanon_cover (E₀ : Finset E) {t : ℕ} (slot : E → Fin (t ^ 2)) {e : E}
    (he : e ∈ E₀) : ∃ i j : Fin t, e ∈ Bcanon E₀ slot i j := by
  classical
  let p : Fin t × Fin t := (roundIdx t).symm (slot e)
  have hp : roundIdx t p = slot e := Equiv.apply_symm_apply (roundIdx t) (slot e)
  exact ⟨p.1, p.2, mem_cbatch.mpr ⟨he, hp.symm⟩⟩

/-- 逐顶点入射集与 §3.2 的 `Bv` 是同一个集合。 -/
theorem batchAt_eq_Bv (B : Finset E) (v : V) :
    batchAt G.src G.dst B v = Bv G v B := by
  ext e
  rw [batchAt, mem_Bv, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  simp only [incident]
  tauto

/-! ## 供给的规模充分条件 -/

/-- **批内入射数超过 `|P|−1` 就有非森林边**：保留森林在 `P` 上至多 `|P|−1` 条边，
故多于这个数的入射边不可能全在森林里。 -/
theorem supply_of_card_gt {sc : ℕ → List E} {B : Finset E} {P : Finset V} {t : ℕ} {v : V}
    (E₀ : Finset E) (hB : B ⊆ E₀)
    (hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P) (hP0 : 0 < P.card)
    (hbig : P.card - 1 < (Bv G v B).card) :
    ∃ e ∈ Bv G v B, e ∉ preF (G := G) sc (t ^ 2) := by
  classical
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  have hsub : Bv G v B ⊆ preF (G := G) sc (t ^ 2) := fun e he => hno e he
  have hF : IsForest G (Bv G v B) :=
    (isForest_preF (G := G) sc (t ^ 2)).hereditary _ hsub
  have hendsBv : ∀ e ∈ Bv G v B, G.src e ∈ P ∧ G.dst e ∈ P :=
    fun e he => hends e (hB (mem_Bv.mp he).1)
  have hfin := card_le_card_sub_one_of_isForest_of_ends (G := G) (F := Bv G v B) (P := P)
    hF hendsBv hP0
  omega

/-! ## 由调度构造驱动器 -/

/-- **驱动器数据由调度产出**：给定调度、门户集、配额与供给，`B` 取规范批次。 -/
noncomputable def DriverCall.ofCbatch {P : Finset V} {E₀ : Finset E} {t : ℕ}
    (slot : E → Fin (t ^ 2)) (Pp : Finset V) (hP' : Pp ⊆ P)
    (hbudget : 4 * (Fintype.card (Fin (t ^ 2)) * Pp.card) ≤ P.card)
    (hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P)
    (quota : ℕ) (hquota : 1 ≤ quota)
    (hsupply : ∀ (i j : Fin t) (v : V),
      ∃ e ∈ Bv G v (Bcanon E₀ slot i j),
        e ∉ preF (G := G) (scanOfSlot slot P E₀) (t ^ 2)) :
    DriverCall G P E₀ t where
  slot := slot
  Pp := Pp
  hP' := hP'
  hbudget := hbudget
  hends := hends
  B := fun i j => Bcanon E₀ slot i j
  quota := quota
  hquota := hquota
  hsupply := hsupply

namespace DriverCall

variable {P : Finset V} {E₀ : Finset E} {t : ℕ}

theorem ofCbatch_B {slot : E → Fin (t ^ 2)} {Pp : Finset V} {hP' : Pp ⊆ P}
    {hbudget : 4 * (Fintype.card (Fin (t ^ 2)) * Pp.card) ≤ P.card}
    {hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P} {quota : ℕ} {hquota : 1 ≤ quota}
    {hsupply : ∀ (i j : Fin t) (v : V),
      ∃ e ∈ Bv G v (Bcanon E₀ slot i j),
        e ∉ preF (G := G) (scanOfSlot slot P E₀) (t ^ 2)} (i j : Fin t) :
    (DriverCall.ofCbatch slot Pp hP' hbudget hends quota hquota hsupply).B i j =
      Bcanon E₀ slot i j := rfl

/-- 规范驱动器满足 `hB`（批次是实例边）：直接由 `history_legalOn` 所需的形式给出。 -/
theorem ofCbatch_hB {slot : E → Fin (t ^ 2)} {Pp : Finset V} {hP' : Pp ⊆ P}
    {hbudget : 4 * (Fintype.card (Fin (t ^ 2)) * Pp.card) ≤ P.card}
    {hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P} {quota : ℕ} {hquota : 1 ≤ quota}
    {hsupply : ∀ (i j : Fin t) (v : V),
      ∃ e ∈ Bv G v (Bcanon E₀ slot i j),
        e ∉ preF (G := G) (scanOfSlot slot P E₀) (t ^ 2)} :
    ∀ i j, (DriverCall.ofCbatch slot Pp hP' hbudget hends quota hquota hsupply).B i j ⊆ E₀ :=
  fun i j => Bcanon_sub E₀ slot i j

/-- 规范驱动器的扫描恰是批次的排序。 -/
theorem ofCbatch_sc {slot : E → Fin (t ^ 2)} {Pp : Finset V} {hP' : Pp ⊆ P}
    {hbudget : 4 * (Fintype.card (Fin (t ^ 2)) * Pp.card) ≤ P.card}
    {hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P} {quota : ℕ} {hquota : 1 ≤ quota}
    {hsupply : ∀ (i j : Fin t) (v : V),
      ∃ e ∈ Bv G v (Bcanon E₀ slot i j),
        e ∉ preF (G := G) (scanOfSlot slot P E₀) (t ^ 2)} (i j : Fin t) :
    (DriverCall.ofCbatch slot Pp hP' hbudget hends quota hquota hsupply).sc
        (roundIdx t (i, j)).val =
      (Bcanon E₀ slot i j).sort (· ≤ ·) :=
  scanOfSlot_eq_sort_cbatch slot (roundIdx t (i, j))

/-- **规模够大时供给自动成立**：由此驱动器只依赖调度。 -/
noncomputable def ofCbatchOfSize {P : Finset V} {E₀ : Finset E} {t : ℕ}
    (slot : E → Fin (t ^ 2)) (Pp : Finset V) (hP' : Pp ⊆ P)
    (hbudget : 4 * (Fintype.card (Fin (t ^ 2)) * Pp.card) ≤ P.card)
    (hends : ∀ e ∈ E₀, G.src e ∈ P ∧ G.dst e ∈ P)
    (quota : ℕ) (hquota : 1 ≤ quota) (hP0 : 0 < P.card)
    (hbig : ∀ (i j : Fin t) (v : V), P.card - 1 < (Bv G v (Bcanon E₀ slot i j)).card) :
    DriverCall G P E₀ t :=
  DriverCall.ofCbatch slot Pp hP' hbudget hends quota hquota
    (fun i j v => supply_of_card_gt (G := G) (sc := scanOfSlot slot P E₀) (B := Bcanon E₀ slot i j)
      (t := t) E₀ (Bcanon_sub E₀ slot i j) hends hP0 (hbig i j v))

end DriverCall

end DLMST