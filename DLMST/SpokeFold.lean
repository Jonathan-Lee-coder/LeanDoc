/-
# 第一百七十三批：辐条沿候选表的折叠——不增性与稳定（SpokeFold）

第 168 批把 §3.2 的单步辐条更新写成 `spokeUpd`（新旧取轻），并证了它只改善投影界。
但 §3.4 的记账是**一轮接一轮**的：每轮扫一批边、给出一张候选表，辐条按更新规则逐轮演进。
本批把这一迭代写成对候选表列表的折叠，并证记账需要的三条性质：

* `foldSpoke` — `foldSpoke G cs s` 依次用候选 `cs` 更新辐条向量 `s`；
* `foldSpoke_cons` / `foldSpoke_nil` / `foldSpoke_single` / `foldSpoke_append` — 折叠的结构方程
  （单步即 `spokeUpd`，两段表可拼接）；
* `foldSpoke_incident` — 初始辐条与每个候选都关联所在顶点时，折叠后仍关联；
* `foldSpoke_weight_le` — 折叠后的辐条不重于初始辐条（每步只改善）；
* `foldSpoke_weight_le_cand` — 折叠后的辐条不重于**任何一个**候选（不只是最后一步）；
* `foldSpoke_weight_eq_of_all_ge` — 稳定：若每个候选都不轻于当前辐条（逐个顶点、逐轮成立），
  则折叠不改变辐条权重——对应 §3.4「本块内辐条冻结」的权重层面。

诚实口径：本批只是把「每轮更新」的迭代写清并机检其单调性/稳定性；它**不**证明论文
§3.4 中「哪一轮更新哪个辐条、何时解冻」的组合规则本身（那属于 `ProcChain`/一般 Lemma 3.7
的过程侧，仍未写）。`foldSpoke` 是纯记账层，不引入新假设。B1/B2 不变。
-/
import DLMST.SpokeUpd

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E] [Nonempty E]
  {G : WGraph V E}

/-- **辐条折叠**：按候选表列表逐轮执行 `spokeUpd`。 -/
noncomputable def foldSpoke (G : WGraph V E) : List (V → E) → (V → E) → (V → E)
  | [], s => s
  | c :: rest, s => foldSpoke G rest (fun v => spokeUpd G s c v)

@[simp] theorem foldSpoke_nil (s : V → E) : foldSpoke G [] s = s := rfl

@[simp] theorem foldSpoke_cons (c : V → E) (cs : List (V → E)) (s : V → E) :
    foldSpoke G (c :: cs) s = foldSpoke G cs (fun v => spokeUpd G s c v) := rfl

/-- 单轮折叠就是一次 `spokeUpd`。 -/
theorem foldSpoke_single (c : V → E) (s : V → E) :
    foldSpoke G [c] s = fun v => spokeUpd G s c v := by
  rw [foldSpoke_cons, foldSpoke_nil]

/-- 两段候选表的折叠可拼接。 -/
theorem foldSpoke_append (cs₁ cs₂ : List (V → E)) (s : V → E) :
    foldSpoke G (cs₁ ++ cs₂) s = foldSpoke G cs₂ (foldSpoke G cs₁ s) := by
  induction cs₁ generalizing s with
  | nil => rfl
  | cons c rest ih => rw [List.cons_append, foldSpoke_cons, ih, foldSpoke_cons]

/-- **关联性保持**：初始辐条和每个候选都关联所在顶点时，折叠后逐点仍关联。 -/
theorem foldSpoke_incident (cs : List (V → E)) (s : V → E)
    (hs : ∀ v, incident G v (s v)) (hc : ∀ c ∈ cs, ∀ v, incident G v (c v)) :
    ∀ v, incident G v (foldSpoke G cs s v) := by
  induction cs generalizing s with
  | nil => simpa using hs
  | cons c rest ih =>
      rw [foldSpoke_cons]
      refine ih _ ?_ (fun c' hc' => hc c' (List.mem_cons_of_mem c hc'))
      intro v
      exact spokeUpd_incident G s c (hs v) (hc c List.mem_cons_self v)

/-- **不增性**：折叠后的辐条不重于初始辐条。 -/
theorem foldSpoke_weight_le (cs : List (V → E)) (s : V → E) (v : V) :
    G.weight (foldSpoke G cs s v) ≤ G.weight (s v) := by
  induction cs generalizing s with
  | nil => exact le_refl _
  | cons c rest ih =>
      rw [foldSpoke_cons]
      have hstep : G.weight (foldSpoke G rest (fun v => spokeUpd G s c v) v) ≤
          G.weight (spokeUpd G s c v) := ih _
      have hupd : G.weight (spokeUpd G s c v) ≤ G.weight (s v) := by
        unfold spokeUpd
        split
        · rename_i h
          exact h
        · exact le_refl _
      exact hstep.trans hupd

/-- **不重于任何候选**：折叠后的辐条不重于表中的每一个候选（逐顶点）。 -/
theorem foldSpoke_weight_le_cand (cs : List (V → E)) (s : V → E) :
    ∀ c ∈ cs, ∀ v, G.weight (foldSpoke G cs s v) ≤ G.weight (c v) := by
  induction cs generalizing s with
  | nil => intro c hc; cases hc
  | cons hd tl ih =>
      rw [foldSpoke_cons]
      intro c hc v
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact (foldSpoke_weight_le (G := G) tl _ v).trans (spokeUpd_weight_le_cnd G s c v)
      · exact ih _ c hrest v

/-- **稳定（权重层面）**：若每个候选都不轻于当前辐条，则折叠不改变辐条权重。 -/
theorem foldSpoke_weight_eq_of_all_ge (cs : List (V → E)) :
    ∀ (s : V → E), (∀ c ∈ cs, ∀ v, G.weight (s v) ≤ G.weight (c v)) →
      ∀ v, G.weight (foldSpoke G cs s v) = G.weight (s v) := by
  induction cs with
  | nil => intro s _ v; rfl
  | cons c rest ih =>
      intro s h v
      rw [foldSpoke_cons]
      have hstep : ∀ v, G.weight (spokeUpd G s c v) = G.weight (s v) := by
        intro v
        unfold spokeUpd
        split
        · rename_i hle
          exact le_antisymm hle (h c List.mem_cons_self v)
        · rfl
      have hrest : ∀ c' ∈ rest, ∀ v, G.weight (spokeUpd G s c v) ≤ G.weight (c' v) := by
        intro c' hc' v
        rw [hstep v]
        exact h c' (List.mem_cons_of_mem c hc') v
      have hih := ih (fun v => spokeUpd G s c v) hrest v
      rw [hih, hstep v]

/-- 运行例 `G4` 上的初始辐条：`v ↦ (if v < 2 then 0 else 1)`
（边 0 = (0,1)、边 1 = (2,3)），每个顶点都关联。 -/
def s0G4 : Fin 4 → Fin 3 := fun v => if (v : ℕ) < 2 then 0 else 1

/-- **运行例 `G4`**：候选表重复 `s0G4` 两轮，折叠后逐点仍关联、且不重于初始辐条。 -/
theorem demo_G4_foldSpoke :
    (∀ v, incident G4 v (foldSpoke G4 [s0G4, s0G4] s0G4 v)) ∧
      G4.weight (foldSpoke G4 [s0G4, s0G4] s0G4 (0 : Fin 4)) ≤
        G4.weight (s0G4 (0 : Fin 4)) := by
  have hs0 : ∀ v, incident G4 v (s0G4 v) := by
    intro v
    fin_cases v <;> simp [s0G4, incident, G4, WGraph.src, WGraph.dst]
  constructor
  · refine foldSpoke_incident (G := G4) _ _ hs0 ?_
    intro c hc v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h <;> rw [h] <;> exact hs0 v
  · exact foldSpoke_weight_le (G := G4) _ _ _

end DLMST