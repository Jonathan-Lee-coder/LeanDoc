/-
# 第一百六十四批：§3.2 辐条与 Lemma 3.2 的批量级组装（SpokeProv）

`Batch.lean` 的 `batch_supported_or_project` 是 Lemma 3.2 的逐边形式，但它把 `SpokeSpec`（候选辐条
与新旧辐条的取轻）当作**输入**。第 163 批已把门户覆盖接到 `Sv` 上（`exists_cnd_of_portals`），于是
候选辐条存在，`SpokeSpec` 可以**构造**出来：

* `cndOf` — 由门户覆盖在每个满配额顶点选出候选辐条（非满配额处取任意边）；
* `cndOf_mem`／`cndOf_other_mem`／`cndOf_incident` — 三条逐点事实；
* `spokeSpecOfCover` — 以 `σ := cnd` 组装 `SpokeSpec`：候选边在 `sel v` 内（故关联 `v`）、另一端是
  门户、且 `w(σ v) = w(cnd v)` 取等；
* `exists_spokeSpec_of_portals` — 把门户集、`cnd`、`σ` 一并产出；
* `lemma_3_2_counts` — Lemma 3.2 的两条计数（`|D| ≤ kn`、`r·|P′| ≤ 2n`）与 `SpokeSpec` 同时成立；
* `exists_spoke_dichotomy` — **不再假设** `SpokeSpec` 的逐边二分：每个允许边要么被支持，要么两端
  有真正辐条且 `p(e) ≤ w(e)`。

诚实口径：`σ := cnd` 只满足 `SpokeSpec` 的第三条（关联、不重于候选），即「本层只取候选、不取旧辐条」的
最弱数据；论文的更新取新旧两者之轻，只会让 `p(e)` 更小（对结论有利）。本文件不涉及旧辐条，也不声称
这就是算法实际输出的 `σ`。`hw : OrderedByWeight` 仍是前提（权重与顺序相容，由 `wOrd_weight` 一类构造提供）。
-/
import DLMST.PortalProv

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  [Nonempty E] {G : WGraph V E} {B : Finset E} {adm : E → Prop} {k r : ℕ} {sel : V → Finset E}

/-- **候选辐条**：由门户覆盖在满配额顶点选出的一条被选中边（非满配额处取任意边）。 -/
noncomputable def cndOf (P : Finset V)
    (hcover : ∀ v, (sel v).card = k → ∃ f ∈ sel v, other G v f ∈ P) (v : V) : E :=
  if hv : (sel v).card = k then (hcover v hv).choose else Classical.arbitrary E

theorem cndOf_mem {P : Finset V}
    {hcover : ∀ v, (sel v).card = k → ∃ f ∈ sel v, other G v f ∈ P} {v : V}
    (hv : (sel v).card = k) : cndOf (G := G) P hcover v ∈ sel v := by
  classical
  unfold cndOf
  rw [dite_eq_left hv]
  exact (hcover v hv).choose_spec.1

theorem cndOf_other_mem {P : Finset V}
    {hcover : ∀ v, (sel v).card = k → ∃ f ∈ sel v, other G v f ∈ P} {v : V}
    (hv : (sel v).card = k) : other G v (cndOf (G := G) P hcover v) ∈ P := by
  classical
  unfold cndOf
  rw [dite_eq_left hv]
  exact (hcover v hv).choose_spec.2

theorem cndOf_incident (hsel : BatchSpec G B adm k sel) {P : Finset V}
    {hcover : ∀ v, (sel v).card = k → ∃ f ∈ sel v, other G v f ∈ P} {v : V}
    (hv : (sel v).card = k) : incident G v (cndOf (G := G) P hcover v) :=
  (mem_Bv.mp (hsel.sel_sub v (cndOf_mem hv))).2

/-- **`SpokeSpec` 由门户覆盖构造**：取 `cnd = σ = cndOf`，第三条的权重约束取等。 -/
theorem spokeSpecOfCover (P : Finset V)
    (hcover : ∀ v, (sel v).card = k → ∃ f ∈ sel v, other G v f ∈ P) (hsel : BatchSpec G B adm k sel) :
    SpokeSpec G sel k P (cndOf (G := G) P hcover) (cndOf (G := G) P hcover) :=
  ⟨fun _ hv => cndOf_mem hv,
    fun _ hv => cndOf_other_mem hv,
    fun _ hv => ⟨cndOf_incident hsel hv, le_refl _⟩⟩

/-- **门户集与辐条一并产出**（第 163 批的覆盖 ⟹ `SpokeSpec`，不需要把后者当输入）。 -/
theorem exists_spokeSpec_of_portals (hsel : BatchSpec G B adm k sel) (hr : 0 < r) (hrk : r * r ≤ k) :
    ∃ (P : Finset V) (cnd σ : V → E),
      SpokeSpec G sel k P cnd σ ∧
        (∀ v, (sel v).card = k → ∃ f ∈ sel v, other G v f ∈ P) ∧
          r * P.card ≤ 2 * Fintype.card V := by
  obtain ⟨P, hcover, hcard⟩ := exists_cnd_of_portals hsel hr hrk
  exact ⟨P, cndOf P hcover, cndOf P hcover, spokeSpecOfCover P hcover hsel, hcover, hcard⟩

/-- **Lemma 3.2 的两条计数与 `SpokeSpec` 同时成立**：`|D| ≤ kn`、`r·|P′| ≤ 2n`、辐条规格。 -/
theorem lemma_3_2_counts (hsel : BatchSpec G B adm k sel) (hr : 0 < r) (hrk : r * r ≤ k) :
    ∃ (P : Finset V) (cnd σ : V → E),
      SpokeSpec G sel k P cnd σ ∧
        (Dcl sel).card ≤ k * Fintype.card V ∧
          r * P.card ≤ 2 * Fintype.card V := by
  obtain ⟨P, cnd, σ, hsp, -, hcard⟩ := exists_spokeSpec_of_portals hsel hr hrk
  exact ⟨P, cnd, σ, hsp, card_Dcl_le hsel, hcard⟩

/-- **Lemma 3.2 的逐边二分，不再假设 `SpokeSpec`**：存在门户集 `P` 与辐条 `σ`（由门户覆盖构造），
使每个允许边要么被 `F₁` 支持，要么两端有真正辐条且 `p(e) ≤ w(e)`。 -/
theorem exists_spoke_dichotomy (hw : OrderedByWeight G) (hsel : BatchSpec G B adm k sel)
    (hr : 0 < r) (hrk : r * r ≤ k)
    {F F₁ D : Finset E} (hDec : Dcl sel ⊆ D) (hT₁ : IsMSFOf G (F ∪ D) F₁)
    (e : E) (heB : e ∈ B) (hadm : adm e) :
    ∃ (P : Finset V) (σ : V → E),
      r * P.card ≤ 2 * Fintype.card V ∧
        (supported G F₁ e ∨
          (incident G (G.src e) (σ (G.src e)) ∧ incident G (G.dst e) (σ (G.dst e)) ∧
            pmax G σ (G.src e) (G.dst e) ≤ G.weight e)) := by
  obtain ⟨P, hcover, hcard⟩ := exists_cnd_of_portals hsel hr hrk
  refine ⟨P, cndOf P hcover, hcard, ?_⟩
  exact batch_supported_or_project hw hsel (spokeSpecOfCover P hcover hsel) hDec hT₁ e heB hadm

end DLMST