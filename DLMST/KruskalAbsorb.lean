/-
# 第一百八十七批：吸收已支持的边（KruskalAbsorb）

§3.1 的 `drop` 把已支持边从递归里拿掉：这些边**再扫一遍也不改森林**。第 186 批的幂等是本批的
特例。本批证明一般形态：

* **`K_absorb`** — 若列表 `l'` 的每条边都在 `F` 里或已被 `F` 连通，则 `K G l' F = F`；
* `K_absorb_of_mem_or_conn` — 以 `K G l F` 为 `F` 的常用特例（即幂等的来历）；
* **`K_absorb_subset`** — `l'` 的边全出自 `l` 时，`K G l' (K G l ∅) = K G l ∅`（丢弃 `l` 中的已扫边）；
* **`preF_absorb_of_subset`** — `l'` 的边全出自前 `k` 轮所扫集时，`K G l' (preF sc k) = preF sc k`
  （驱动可以放心把已支持边从续扫中删去）；
* `batch_absorb` — 同上，`l'` 出自本轮批次；
* `G4` 运行例。

诚实口径：这是「删边不改森林」的扫描层代数；驱动何时删、删哪些（`U` 的递归）不在本批（B1/B7）；B2 不变。
-/
import DLMST.KruskalIdem

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E}

/-- **吸收**：每条边或在 `F` 里、或已被 `F` 连通时，扫完什么都不改。 -/
theorem K_absorb (l' : List E) (F : Finset E)
    (h : ∀ e ∈ l', e ∈ F ∨ Conn G F (G.src e) (G.dst e)) : K G l' F = F := by
  induction l' with
  | nil => rfl
  | cons a as ih =>
    have hstep : step G F a = F := by
      rcases h a List.mem_cons_self with hF | hc
      · exact step_reject _ _ _ (Conn.step a hF)
      · exact step_reject _ _ _ hc
    rw [K_cons, hstep]
    exact ih (fun e he => h e (List.mem_cons_of_mem a he))

/-- 幂等的来历：`K G l F` 的每条已扫边都在它里面或已被它连通。 -/
theorem K_absorb_of_mem_or_conn (l : List E) (F : Finset E)
    (l' : List E) (h : ∀ e ∈ l', e ∈ l) :
    K G l' (K G l F) = K G l F :=
  K_absorb l' (K G l F) fun e he =>
    mem_or_conn_of_mem l F e (h e he)

/-- **丢弃已扫边**：`l'` 的边全出自 `l` 时，再扫 `l'` 不改 `l` 的 Kruskal 输出。 -/
theorem K_absorb_subset (l l' : List E) (hsub : l' ⊆ l) :
    K G l' (K G l ∅) = K G l ∅ :=
  K_absorb_of_mem_or_conn l ∅ l' (fun _ hx => hsub hx)

/-- **丢弃前 `k` 轮已扫的边**：`l'` 的边全出自已扫集时，再扫不改 `preF sc k`。 -/
theorem preF_absorb_of_subset (sc : ℕ → List E) (k : ℕ) (l' : List E)
    (hsub : ∀ e ∈ l', e ∈ scannedUpTo sc k) :
    K G l' (preF (G := G) sc k) = preF (G := G) sc k := by
  have hpre : preF (G := G) sc k = K G ((List.range k).flatMap sc) ∅ :=
    preF_eq_K_flat (G := G) sc k
  rw [hpre]
  refine K_absorb l' _ ?_
  intro e he
  have hmem : e ∈ ((List.range k).flatMap sc).toFinset := hsub e he
  exact mem_or_conn_of_mem _ ∅ e
    (List.mem_toFinset.mp (show e ∈ ((List.range k).flatMap sc).toFinset from hmem))

/-- **丢弃本轮批次的边**：`l'` 的边全出自 `sc k` 时，再扫不改 `preF sc (k+1)`。 -/
theorem batch_absorb (sc : ℕ → List E) (k : ℕ) (l' : List E)
    (hsub : ∀ e ∈ l', e ∈ (sc k).toFinset) :
    K G l' (preF (G := G) sc (k + 1)) = preF (G := G) sc (k + 1) := by
  rw [roundUpdate_eq]
  refine K_absorb l' _ ?_
  intro e he
  have hmem : e ∈ sc k :=
    List.mem_toFinset.mp (show e ∈ (sc k).toFinset from hsub e he)
  exact mem_or_conn_of_mem (sc k) (preF (G := G) sc k) e hmem

/-- **运行例 `G4`**：把 `[0,1,2]` 的已扫边（全部）再扫一遍不改输出。 -/
theorem demo_G4_absorb : K G4 [0, 1, 2] (K G4 [0, 1, 2] ∅) = K G4 [0, 1, 2] ∅ :=
  K_absorb_subset [0, 1, 2] [0, 1, 2] (fun _ hx => hx)

end DLMST