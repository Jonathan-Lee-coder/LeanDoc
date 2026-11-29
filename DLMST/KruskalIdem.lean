/-
# 第一百八十六批：Kruskal 扫描幂等（KruskalIdem）

论文的扫描在拼接处反复经过同一批边（一轮结束后续扫、子调用回来后重扫），需要「扫过的列表再扫一遍
不变」。本批机检：

* **`K_idem`** — `K G l (K G l F) = K G l F`：从 `F` 起扫 `l` 得到 `K l F`，再扫一遍 `l` 结果不动；
* `K_idem_empty` — 空集起步的版本；
* **`preF_rescan`** — 已扫前缀拼成列表，从 `preF sc k` 再扫不变；
* **`roundUpdate_idem`** — 本轮批次更新出 `preF sc (k+1)` 后再扫本轮批次仍是 `preF sc (k+1)`；
* `G4` 运行例。

证明只用 `mem_or_conn_of_mem`：扫第二遍时，`l` 的每条边或者在 `K l F` 里（此时两端已连），
或者已被它连通——两种情形 `step` 都不动。

诚实口径：这是扫描层的幂等；驱动如何拼接子调用的返回（B1/B7）不在本批；B2 不变。
-/
import DLMST.KruskalRoot

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **Kruskal 扫描幂等**：把 `l` 扫两遍与扫一遍同结果。 -/
theorem K_idem (l : List E) (F : Finset E) : K G l (K G l F) = K G l F := by
  induction l generalizing F with
  | nil => rfl
  | cons a as ih =>
    have hfix : step G (K G (a :: as) F) a = K G (a :: as) F := by
      rcases step_eq_or_conn G F a with ⟨hr, hconn⟩ | ⟨ha, hacc⟩
      · refine step_reject _ _ _ ?_
        rw [K_cons, hr]
        exact Conn.mono (K_mono as F) hconn
      · refine step_reject _ _ _ ?_
        rw [K_cons, ha]
        exact Conn.mono (K_mono as (insert a F))
          (Conn.step a (Finset.mem_insert_self a F))
    rw [K_cons, hfix]
    exact ih (step G F a)

/-- 空集起步的幂等。 -/
theorem K_idem_empty (l : List E) : K G l (K G l ∅) = K G l ∅ := K_idem l ∅

/-- **已扫前缀再扫不变**：从 `preF sc k` 起把前 `k` 轮拼成的列表再扫一遍，结果不动。 -/
theorem preF_rescan (sc : ℕ → List E) (k : ℕ) :
    K G ((List.range k).flatMap sc) (preF (G := G) sc k) = preF (G := G) sc k := by
  have h : preF (G := G) sc k = K G ((List.range k).flatMap sc) ∅ :=
    preF_eq_K_flat (G := G) sc k
  rw [h]
  exact K_idem _ _

/-- **本轮批次再扫不变**：更新出 `preF sc (k+1)` 后重扫 `sc k`，结果仍是 `preF sc (k+1)`。 -/
theorem roundUpdate_idem (sc : ℕ → List E) (k : ℕ) :
    K G (sc k) (preF (G := G) sc (k + 1)) = preF (G := G) sc (k + 1) := by
  rw [roundUpdate_eq]
  exact K_idem (sc k) (preF (G := G) sc k)

/-- **运行例 `G4`**：扫描 `[0,1,2]` 后再扫一遍，森林不动。 -/
theorem demo_G4_idem : K G4 [0, 1, 2] (K G4 [0, 1, 2] ∅) = K G4 [0, 1, 2] ∅ :=
  K_idem_empty [0, 1, 2]

end DLMST