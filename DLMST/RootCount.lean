import DLMST.TraceLevel
import DLMST.MergeRoot

/-!
# 第四百一十五批：根变更的跨时间翻倍计数（RootCount）

第 413 批文末点名的两个剩余项之一：「压缩目标树大小沿运行逐次翻倍」的**跨时间计数**
（需合并历史的规模链）。本批把它机检下来——单看**合并步**：

* **`LTrace.changes v`**：轨迹中「`v` 的根在合并步上改变」的次数（查找步不改变根
  ——第 412 批——故不计）；
* **`LTrace.root_double`**：沿任意轨迹前推，**`2 ^ (c + changes) ≤ 末态根的规模`**
  （给定 `2 ^ c ≤ 初态根的规模`）。合并步两支：根是 `b` 时新根 `a` 的规模
  `= sz a + sz b ≥ 2·sz b`（`hle`＋`sizeLink_a`，即**翻倍**）且根迁到 `a`
  （第 413 批 `LSS.link_rootO`）；根不是 `b` 时根不动、规模不减
  （`sizeLink_self_le`）；
* **`LTrace.changes_le`**：**`changes v ≤ log₂ |V|`**——每个顶点沿整条运行至多
  「被挂」`log₂ |V|` 次（规模从 1 起每次翻倍、封顶 `|V|`）。

实例（`Fin 2` 平坦层）：`flat_trace`（合并 `1 ↦ 0`）上 `flat_link_changes = 1`
（贴边：`2^1 = 2 = |V|`）、`flat_link_changes_root = 0`（新根一侧不动）、
`flat_changes_le`。

**边界（诚实）**：这是**合并侧**的 `log₂` 计数（每次根变更翻倍）。查找侧的对应物
（同一顶点被有效压缩的次数 ≤ `log₂|V|`）**未写**（需沿轨迹追踪「哪些查找的链含 `v`」）；
Tarjan `idx` 层的 α 核计（`O(m α)`）仍未写（第 414 批已把两条自然猜想机检反驳）；
无 RAM 计时；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 轨迹中「`v` 的根在合并步上改变」的次数（查找步不改根，不计）。 -/
noncomputable def LTrace.changes {L L' : LSS V} : LTrace L L' → V → ℕ
  | .nil _, _ => 0
  | .finds _ _ rest, v => LTrace.changes rest v
  | .links L _a b _ _ _ _ _ rest, v =>
      (if rootO L.p L.acp v = b then 1 else 0) + LTrace.changes rest v

/-- **跨时间翻倍**：`2 ^ c ≤ 初态根的规模` ⟹ `2 ^ (c + changes) ≤ 末态根的规模`。 -/
theorem LTrace.root_double {L L' : LSS V} (T : LTrace L L') (v : V) (c : ℕ)
    (hc : 2 ^ c ≤ L.sz (rootO L.p L.acp v)) :
    2 ^ (c + T.changes v) ≤ L'.sz (rootO L'.p L'.acp v) := by
  induction T generalizing v c with
  | nil L =>
    show 2 ^ (c + 0) ≤ L.sz (rootO L.p L.acp v)
    simpa using hc
  | finds L l rest ih =>
    have hsz := LSS.runFind_sz L l
    have hroot := LSS.runFind_rootO L l v
    have hc' : 2 ^ c ≤ (L.runFind l).sz
        (rootO (L.runFind l).p (L.runFind l).acp v) := by
      rw [hsz, hroot]
      exact hc
    exact ih v c hc'
  | links L a b ha hb hab hle hcard rest ih =>
    by_cases hrb : rootO L.p L.acp v = b
    · have hrootA : rootO (L.link a b ha hb hab hle hcard).p
          (L.link a b ha hb hab hle hcard).acp v = a := by
        rw [LSS.link_rootO L a b ha hb hab hle hcard v, if_pos hrb]
      have hszA : (L.link a b ha hb hab hle hcard).sz a = L.sz a + L.sz b := by
        rw [LSS.link_sz]
        exact sizeLink_a L.sz a b
      have hc' : 2 ^ (c + 1) ≤ (L.link a b ha hb hab hle hcard).sz
          (rootO (L.link a b ha hb hab hle hcard).p
            (L.link a b ha hb hab hle hcard).acp v) := by
        rw [hrootA, hszA]
        have hb' : 2 ^ c ≤ L.sz b := by rwa [hrb] at hc
        rw [pow_succ]
        calc 2 ^ c * 2 ≤ L.sz b * 2 := Nat.mul_le_mul_right 2 hb'
          _ ≤ L.sz a + L.sz b := by omega
      have hstep := ih v (c + 1) hc'
      show 2 ^ (c + ((if rootO L.p L.acp v = b then 1 else 0)
        + LTrace.changes rest v)) ≤ _
      rw [if_pos hrb]
      convert hstep using 2
      omega
    · have hrootA : rootO (L.link a b ha hb hab hle hcard).p
          (L.link a b ha hb hab hle hcard).acp v = rootO L.p L.acp v := by
        rw [LSS.link_rootO L a b ha hb hab hle hcard v, if_neg hrb]
      have hc' : 2 ^ c ≤ (L.link a b ha hb hab hle hcard).sz
          (rootO (L.link a b ha hb hab hle hcard).p
            (L.link a b ha hb hab hle hcard).acp v) := by
        rw [hrootA, LSS.link_sz]
        exact le_trans hc (sizeLink_self_le L.sz a b _)
      show 2 ^ (c + ((if rootO L.p L.acp v = b then 1 else 0)
        + LTrace.changes rest v)) ≤ _
      rw [if_neg hrb]
      simpa using ih v c hc'

/-- **每个顶点沿整条轨迹至多被挂 `log₂ |V|` 次**。 -/
theorem LTrace.changes_le {L L' : LSS V} (T : LTrace L L') (v : V) :
    T.changes v ≤ Nat.log2 (Fintype.card V) := by
  have h0 : 2 ^ (0 : ℕ) ≤ L.sz (rootO L.p L.acp v) := by
    simpa using L.sinv.pos (rootO L.p L.acp v)
  have h := LTrace.root_double T v 0 h0
  rw [Nat.zero_add] at h
  have hcard : L'.sz (rootO L'.p L'.acp v) ≤ Fintype.card V := by
    rw [Shortcut.rootO_eq L'.hsc L'.acf L'.acp v]
    exact L'.sinv.card_le _ (rootO_fix L'.acf v)
  have h2 : 2 ^ T.changes v ≤ Fintype.card V := le_trans h hcard
  have hne : Fintype.card V ≠ 0 := Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨v⟩)
  exact (Nat.le_log2 hne).mpr h2

end Session

/-! ## 非空实例：`Fin 2` 平坦层上的合并 -/

namespace RootCountDemo

open Session

/-- 一步合并 `1 ↦ 0` 的轨迹。 -/
noncomputable def flatTrace : LTrace LSSDemo.flatLSS
    (LSSDemo.flatLSS.link 0 1 rfl rfl (by decide) (by decide) (by decide)) :=
  LTrace.links LSSDemo.flatLSS 0 1 rfl rfl (by decide) (by decide) (by decide)
    (LTrace.nil _)

/-- 被挂点 `1` 的根改变一次。 -/
theorem flat_link_changes : flatTrace.changes 1 = 1 := by
  have h : rootO LSSDemo.flatLSS.p LSSDemo.flatLSS.acp (1 : Fin 2) = 1 :=
    rootO_of_fix LSSDemo.flatLSS.acp rfl
  show (if rootO LSSDemo.flatLSS.p LSSDemo.flatLSS.acp (1 : Fin 2) = 1 then 1 else 0)
      + LTrace.changes (LTrace.nil _) 1 = 1
  rw [h]
  simp [LTrace.changes]

/-- 新根 `0` 的根不变。 -/
theorem flat_link_changes_root : flatTrace.changes 0 = 0 := by
  have h : rootO LSSDemo.flatLSS.p LSSDemo.flatLSS.acp (0 : Fin 2) = 0 :=
    rootO_of_fix LSSDemo.flatLSS.acp rfl
  show (if rootO LSSDemo.flatLSS.p LSSDemo.flatLSS.acp (0 : Fin 2) = 1 then 1 else 0)
      + LTrace.changes (LTrace.nil _) 0 = 0
  rw [h]
  simp [LTrace.changes]

/-- 贴边实例：改变次数恰为 `log₂ |V| = 1`。 -/
theorem flat_changes_le : flatTrace.changes 1 ≤ Nat.log2 (Fintype.card (Fin 2)) :=
  LTrace.changes_le flatTrace 1

end RootCountDemo

end DLMST
