import DLMST.KruskalConn

/-!
# 第三百二十六批：B2 第九块——路径压缩（Path compression）

并查集的第二次优化：把 `x` 直接挂到它的根上。本批给出**定义与语义**：

* `compress p x`：把 `x` 的父指针改成 `findOf p x`（其余节点不动）；定义上就是
  `linkp p (findOf p x) x`；
* **`compress_orbitAcyclic`**：无环保持。若 `x` 本就是根则 `compress = p`；否则用第 325
  批升级后的 `linkp_orbitAcyclic`（该引理的「`b` 是根」假设其实用不到，已删去）；
* **`compress_findOf`**：压缩**不改任何节点的根**——
  `findOf (compress p x) y = findOf p y`。分两种：`y` 的 `p`-轨道在前 `|V|` 步内碰到
  `x`（首次命中 `j < |V|`，此后恒为根 `a = findOf p x`；`j = |V|` 与 `findOf'` 的不动点性
  矛盾），或碰不到（`linkp` 逐点等于 `p`，轨道不变）；
* `compress_one_step`：压缩后 `x` 一步到根——这正是压缩的收益；
* 见证：`Fin 3` 上的两步链 `2 ↦ 1 ↦ 0`，压缩 `2` 后 `2 ↦ 0`（内核可算）。

诚实边界：**逆 Ackermann 分摊没有写**（需要秩 + 势函数的整条分析，约 600–900 行，且本库
`UF` 的秩条件只是 `step_le` 的弱形式，均摊上界无法在此口径下陈述）；本批只有「压缩语义 +
无环保持 + 一步收益」。义务 4 不变。
-/

namespace DLMST

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 路径压缩：把 `x` 的父指针改为它的根。 -/
def compress (p : V → V) (x : V) : V → V := fun y => if y = x then findOf p x else p y

theorem compress_of_ne {p : V → V} {x y : V} (h : y ≠ x) : compress p x y = p y := by
  simp [compress, h]

theorem compress_x (p : V → V) (x : V) : compress p x x = findOf p x := by
  simp [compress]

/-- 压缩就是把 `x` 连到它的根上。 -/
theorem compress_eq_linkp (p : V → V) (x : V) :
    compress p x = linkp p (findOf p x) x := rfl

/-- `x` 是根时压缩无效。 -/
theorem compress_eq_self (p : V → V) (hac : OrbitAcyclic p) {x : V}
    (h : findOf p x = x) : compress p x = p := by
  have hpx : p x = x := by rw [← h]; exact findOf_fix p hac x
  funext y
  by_cases hy : y = x
  · subst hy; rw [compress_x, h, hpx]
  · rw [compress_of_ne hy]

/-- **压缩保持无环**。 -/
theorem compress_orbitAcyclic (p : V → V) (hac : OrbitAcyclic p) (x : V) :
    OrbitAcyclic (compress p x) := by
  by_cases hfix : findOf p x = x
  · rw [compress_eq_self p hac hfix]
    exact hac
  · rw [compress_eq_linkp]
    exact linkp_orbitAcyclic p hac (findOf_fix p hac x) hfix

/-- **压缩不改任何节点的根**。 -/
theorem compress_findOf (p : V → V) (hac : OrbitAcyclic p) {x : V}
    (hnr : findOf p x ≠ x) (y : V) :
    findOf (compress p x) y = findOf p y := by
  have hac' : OrbitAcyclic (compress p x) := compress_orbitAcyclic p hac x
  have hafix : p (findOf p x) = findOf p x := findOf_fix p hac x
  have hax : findOf p x ≠ x := hnr
  have hpa : compress p x (findOf p x) = findOf p x := by
    rw [compress_of_ne (x := x) (y := findOf p x) hax, hafix]
  by_cases hS : ∃ k, k ≤ Fintype.card V ∧ orbit p k y = x
  · let j := Nat.find hS
    have hjle : j ≤ Fintype.card V := (Nat.find_spec hS).1
    have hjP : orbit p j y = x := (Nat.find_spec hS).2
    have hjmin : ∀ i, i < j → orbit p i y ≠ x := by
      intro i hi hP
      exact Nat.find_min hS hi ⟨by omega, hP⟩
    have hhit : orbit (compress p x) j y = x := by
      rw [compress_eq_linkp]
      rw [orbit_linkp_of_avoid p (findOf p x) x j y hjmin, hjP]
    have hstep : orbit (compress p x) (j + 1) y = findOf p x := by
      rw [orbit_succ, hhit, compress_x]
    have hjlt : j < Fintype.card V := by
      rcases Nat.lt_or_ge j (Fintype.card V) with h | h
      · exact h
      · exfalso
        have hjV : j = Fintype.card V := by omega
        have hfix' := findOf_fix (compress p x) hac' y
        unfold findOf at hfix'
        rw [← hjV] at hfix'
        rw [hhit, compress_x] at hfix'
        exact hnr hfix'
    have hstab' : ∀ t, orbit (compress p x) (j + 1 + t) y = findOf p x := by
      intro t
      induction t with
      | zero => rw [Nat.add_zero]; exact hstep
      | succ t ih => rw [Nat.add_succ, orbit_succ, ih, hpa]
    have hle : j + 1 ≤ Fintype.card V := by omega
    have hreach : ∃ t, orbit p t y = findOf p x := by
      refine ⟨j + 1 + Fintype.card V, ?_⟩
      rw [orbit_add]
      rw [show orbit p (j + 1) y = p x by rw [orbit_succ, hjP]]
      exact findOf_par p hac x
    have hfind : findOf p y = findOf p x :=
      findOf_eq_of_reach_fix p hac hafix hreach
    have hL : findOf (compress p x) y = findOf p x := by
      show orbit (compress p x) (Fintype.card V) y = findOf p x
      rw [← Nat.add_sub_of_le hle, hstab' _]
    rw [hL, hfind]
  · push Not at hS
    unfold findOf
    rw [compress_eq_linkp]
    exact orbit_linkp_of_avoid p (findOf p x) x (Fintype.card V) y
      (fun i hi => hS i (by omega))

/-- 压缩后 `x` 一步到根。 -/
theorem compress_one_step (p : V → V) (x : V) :
    orbit (compress p x) 1 x = findOf p x := by
  rw [orbit_one, compress_x]

/-! ## 见证：`Fin 3` 上的两步链 -/

/-- `2 ↦ 1 ↦ 0`。 -/
def P3 : Fin 3 → Fin 3 := linkp (linkp (id : Fin 3 → Fin 3) 1 2) 0 1

theorem P3_acyclic : OrbitAcyclic P3 := by
  unfold P3
  have h1 : OrbitAcyclic (linkp (id : Fin 3 → Fin 3) 1 2) :=
    linkp_orbitAcyclic (id : Fin 3 → Fin 3) orbitAcyclic_id (a := 1) (b := 2) rfl (by decide)
  exact linkp_orbitAcyclic _ h1 (a := 0) (b := 1) (by simp [linkp]) (by decide)

theorem P3_find2 : findOf P3 2 = 0 := by decide

/-- 压缩前 `2` 走一步到 `1`。 -/
theorem P3_step_before : orbit P3 1 2 = 1 := by decide

/-- 压缩后 `2` 一步到根 `0`。 -/
theorem P3_step_after : orbit (compress P3 2) 1 2 = 0 := by decide

theorem P3_compress_find : findOf (compress P3 2) 2 = 0 := by decide

theorem P3_compress_acyclic : OrbitAcyclic (compress P3 2) :=
  compress_orbitAcyclic P3 P3_acyclic 2

end DLMST