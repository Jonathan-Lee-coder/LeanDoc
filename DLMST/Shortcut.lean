import DLMST.MassDyn

/-!
# 第三百九十九批：双层模型——快捷指针 `Shortcut f p`（Shortcut）

第 398 批的机检结论：`MassInv` 在并下保持、在压缩下被破坏。因此秩计数（第 396/397 批）
必须挂在**冻结的合并森林** `f` 上；压缩后的快捷指针 `p` 另起一层，二者以
「`p` 的每一步都是 `f` 的一段（≥1 步）上坡」相连：

* **`Shortcut f p`**：`∀ v, ∃ k, 1 ≤ k ∧ orbit f k v = p v`；
* **`orbit_shortcut`**：`orbit p t v` 是 `v` 的 `f`-祖先，且到达它的 `f`-步数 `≥ t`
  （快捷指针从不多走、只会跳级）；
* **`Shortcut.acyclic`**：`f` 无环 ⟹ `p` 无环（周期 = `f`-周期，被 `f` 的首次不动点吸收）；
* **`Shortcut.rootO_eq`**：两层的根相同 `rootO p = rootO f`；
* **`sz_orbit_mono_from`**：冻结森林上规模沿轨道单调（`k ≤ j ⟹ sz (orbit k) ≤ sz (orbit j)`）；
* **`Shortcut.sz_mono`**：`sz v ≤ sz (p v)`——压缩只向大规模方向跳；
* **`sizeInv_of_shortcut`**：`SizeInv f sz` ⟹ `SizeInv p sz`（`doub` 支：`p v ≠ v ⟹ f v ≠ v`，
  再用 `orbit 1` 的翻倍与轨道单调）；故 `PSS` 可直接在压缩指针上成立；
* **`Shortcut.lev_le`**：`lev sz v ≤ lev sz (p v)`（层随压缩不减）；
* **`Shortcut.trans`**／`Shortcut.of_eq`：快捷层对复合与恒等封闭；
* **`compressChain_shortcut`**：第 394 批的全链压缩**就是**一个 `Shortcut`
  （链上点 `k = dep` 跳到根，链外 `k = 1` 不动——两条语义在此接死）。

**边界（诚实）**：本批是双层模型的**结构层**（关系、传输、闭合性）。运行级双层状态
（合并改变 `f`、压缩改变 `p`、`p` 始终 `Shortcut f`）与 `idx` 沿层的记账实例化
（`T(m,r)` 会合）**未写**；义务 4 不变。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 快捷指针：`p` 的每一步都是 `f` 的一段（≥1 步）上坡。 -/
def Shortcut (f p : V → V) : Prop := ∀ v, ∃ k, 1 ≤ k ∧ orbit f k v = p v

/-- 恒等快捷：`p = f`。 -/
theorem Shortcut.of_eq {f p : V → V} (h : p = f) : Shortcut f p := by
  intro v
  exact ⟨1, le_rfl, by rw [h]; exact orbit_one f v⟩

/-- **轨道提升**：`p` 走 `t` 步所到的点，是 `v` 的 `f`-祖先，代价 `≥ t`。 -/
theorem orbit_shortcut {f p : V → V} (hs : Shortcut f p) (v : V) :
    ∀ t, ∃ k, t ≤ k ∧ orbit f k v = orbit p t v := by
  intro t
  induction t with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ t ih =>
    obtain ⟨k, hkt, hk⟩ := ih
    obtain ⟨j, hj, hjp⟩ := hs (orbit p t v)
    refine ⟨k + j, by omega, ?_⟩
    rw [orbit_add f k j v, hk, hjp, orbit_succ]

/-- 快捷层的复合仍是快捷层。 -/
theorem Shortcut.trans {f p q : V → V} (h1 : Shortcut f p) (h2 : Shortcut p q) :
    Shortcut f q := by
  intro v
  obtain ⟨j, hj, hjp⟩ := h2 v
  obtain ⟨k, hkj, hk⟩ := orbit_shortcut h1 v j
  exact ⟨k, by omega, hk.trans hjp⟩

/-- `f` 无环 ⟹ `p` 无环。 -/
theorem Shortcut.acyclic {f p : V → V} (hs : Shortcut f p) (hf : OrbitAcyclic f) :
    OrbitAcyclic p := by
  intro x t ht hcyc
  obtain ⟨k, hkt, hk⟩ := orbit_shortcut hs x t
  have h1 : orbit f k x = x := hk.trans hcyc
  have hfx : f x = x := hf x k (by omega) h1
  obtain ⟨j, -, hjp⟩ := hs x
  rw [← hjp]
  exact orbit_of_fix f hfx j

/-- 冻结森林上规模沿轨道单调（`k ≤ j`）。 -/
theorem sz_orbit_mono_from {p : V → V} {sz : V → ℕ} (hwf : SizeInv p sz) (v : V)
    {k j : ℕ} (h : k ≤ j) : sz (orbit p k v) ≤ sz (orbit p j v) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = k + d := ⟨j - k, by omega⟩
  clear h
  induction d with
  | zero => rw [Nat.add_zero]
  | succ d ih =>
    rw [Nat.add_succ]
    exact le_trans ih (sz_orbit_step_le hwf v (k + d))

/-- 压缩只向大规模方向跳：`sz v ≤ sz (p v)`。 -/
theorem Shortcut.sz_mono {f p : V → V} (hs : Shortcut f p) {sz : V → ℕ}
    (hwf : SizeInv f sz) (v : V) : sz v ≤ sz (p v) := by
  obtain ⟨j, -, hjp⟩ := hs v
  rw [← hjp]
  exact sz_orbit_mono hwf v j

/-- **两层的根相同**。 -/
theorem Shortcut.rootO_eq {f p : V → V} (hs : Shortcut f p) (hf : OrbitAcyclic f)
    (hp : OrbitAcyclic p) (x : V) : rootO p hp x = rootO f hf x := by
  show orbit p (dep p hp x) x = rootO f hf x
  obtain ⟨k, hkge, hk⟩ := orbit_shortcut hs x (dep p hp x)
  have hwp : p (orbit f k x) = orbit f k x := by
    rw [hk]
    exact dep_fix hp x
  have hfix' : f (orbit f k x) = orbit f k x := by
    obtain ⟨j, hj, hjp⟩ := hs (orbit f k x)
    have h1 : orbit f j (orbit f k x) = orbit f k x := hjp.trans hwp
    exact hf (orbit f k x) j hj h1
  have hdeple : dep f hf x ≤ k := by
    by_contra hlt
    exact dep_min hf x (by omega) hfix'
  rw [← hk, orbit_eq_rootO hf hdeple]

/-- **`SizeInv` 传输**：冻结森林的规模不变量在压缩指针上仍成立。 -/
theorem sizeInv_of_shortcut {f p : V → V} (hs : Shortcut f p) (hf : OrbitAcyclic f)
    {sz : V → ℕ} (hwf : SizeInv f sz) : SizeInv p sz := by
  refine ⟨hwf.pos, ?_, ?_⟩
  · intro v _
    exact sz_le_card hwf hf v
  · intro v hne
    obtain ⟨j, hj, hjp⟩ := hs v
    have hfv : f v ≠ v := by
      intro hv
      exact hne (by rw [← hjp]; exact orbit_of_fix f hv j)
    have h2 : 2 * sz v ≤ sz (orbit f 1 v) := by
      have h := hwf.doub v hfv
      rwa [← orbit_one f v] at h
    have h3 : sz (orbit f 1 v) ≤ sz (orbit f j v) := sz_orbit_mono_from hwf v hj
    have h4 : sz (orbit f j v) = sz (p v) := by rw [hjp]
    omega

/-- 层随压缩不减。 -/
theorem Shortcut.lev_le {f p : V → V} (hs : Shortcut f p) {sz : V → ℕ}
    (hwf : SizeInv f sz) (v : V) : lev sz v ≤ lev sz (p v) :=
  lev_mono (Shortcut.sz_mono hs hwf v) (hwf.pos v)

/-- **全链压缩是快捷层**（第 394 批的 `compressChain` 与本批语义接死）。 -/
theorem compressChain_shortcut {f : V → V} (ac : OrbitAcyclic f) (x : V) :
    Shortcut f (compressChain f ac x) := by
  intro v
  by_cases hmem : v ∈ chainSet f ac x
  · -- 链上：`dep x` 步直达链首的根
    have hne : f v ≠ v := by
      obtain ⟨k, hk, hkv⟩ := (mem_chainSet ac x v).mp hmem
      intro hfix
      exact dep_min ac x hk (hkv ▸ hfix)
    have hdne : dep f ac x ≠ 0 := by
      obtain ⟨k, hk, -⟩ := (mem_chainSet ac x v).mp hmem
      omega
    refine ⟨dep f ac x, by omega, ?_⟩
    rw [compressChain_of_mem ac x hmem]
    obtain ⟨k, hk, hkv⟩ := (mem_chainSet ac x v).mp hmem
    rw [← hkv]
    have hcomp : orbit f (dep f ac x) (orbit f k x) = orbit f (k + dep f ac x) x := by
      rw [orbit_add f k (dep f ac x) x]
    rw [hcomp, orbit_eq_rootO ac (by omega)]
  · -- 链外：不动
    refine ⟨1, le_rfl, ?_⟩
    rw [orbit_one, compressChain_of_not_mem ac x hmem]

/-! ## 实例：第 398 批的链压缩满足快捷层 -/

theorem chain_shortcut : Shortcut chainP (compressChain chainP chain_acyclic 0) :=
  compressChain_shortcut chain_acyclic 0

/-- 链压缩是快捷层，但不是冻结层：`desc` 语义被破坏（对照 `mass_compress_fails`）。 -/
theorem chain_shortcut_not_mass :
    ¬ MassInv (compressChain chainP chain_acyclic 0) chainSz :=
  mass_compress_fails

end Session

end DLMST
