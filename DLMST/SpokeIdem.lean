/-
# 第一百七十四批：冻结批次下的折叠幂等（SpokeIdem）

第 173 批把辐条更新迭代成折叠 `foldSpoke`；第 122 批已证「块内批次相同 ⟹ 块内辐条相同」
（`DriverCall.history_spoke_frozen`，因为 `spokeTable` 只读批次与配额）。本批补上**折叠层**的对应物：

* `spokeUpd_idem` — 连续两次用同一候选表更新与一次更新等价（逐点）；
* `foldSpoke_eq_of_forall_eq` — 表中每个候选都等于 `c₀` 时，折叠整张表等价于只折一次 `c₀`；
* `foldSpoke_replicate` — `foldSpoke [c, …, c] s = foldSpoke [c] s`；
* `foldSpoke_ofFn_of_const` — 常值下标族 `g : Fin n → (V → E)`（`n > 0`）的折叠同样化为单次；
* `demo_G4_foldSpoke_replicate` — `G4` 上三轮重复候选的运行例。

诚实口径：这是第 173 批折叠层的幂等律，对应 §3.4「块内辐条冻结」在**数据/权重**上的效果；
论文「哪一轮更新哪个辐条、何时解冻」的组合规则（`ProcChain`/一般 Lemma 3.7 过程侧）仍未写，
它也不声称 `historyOfTable` 的逐轮辐条就是折叠值。B1/B2 不变。
-/
import DLMST.SpokeFold

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  [Nonempty E] {G : WGraph V E}

/-- **单步更新的幂等**：同一候选表更新两次 = 一次。 -/
theorem spokeUpd_idem (s c : V → E) (v : V) :
    spokeUpd G (fun w => spokeUpd G s c w) c v = spokeUpd G s c v := by
  unfold spokeUpd
  split <;> split <;> simp_all

/-- **全表同候选时的折叠**：若表中每个候选都等于 `c₀`（表非空），折叠整张表就等于只折一次。 -/
theorem foldSpoke_eq_of_forall_eq (cs : List (V → E)) (c₀ : V → E) (s : V → E)
    (hne : cs ≠ []) (h : ∀ c ∈ cs, c = c₀) :
    foldSpoke G cs s = foldSpoke G [c₀] s := by
  induction cs generalizing s with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
      have hhd : hd = c₀ := h hd List.mem_cons_self
      rw [hhd]
      rw [foldSpoke_cons]
      by_cases hrest : tl = []
      · subst hrest
        rw [foldSpoke_nil, foldSpoke_cons, foldSpoke_nil]
      · have ih' := ih (fun w => spokeUpd G s c₀ w) hrest
          (fun c' hc' => h c' (List.mem_cons_of_mem hd hc'))
        rw [ih']
        rw [foldSpoke_cons, foldSpoke_nil, foldSpoke_cons, foldSpoke_nil]
        funext w
        exact spokeUpd_idem s c₀ w

/-- **重复候选表的折叠**：`[c, …, c]`（`n+1` 个）折叠等于只折一次 `c`。 -/
theorem foldSpoke_replicate (n : ℕ) (c : V → E) (s : V → E) :
    foldSpoke G (List.replicate (n + 1) c) s = foldSpoke G [c] s := by
  refine foldSpoke_eq_of_forall_eq _ c s ?_ ?_
  · simp
  · intro d hd
    exact List.eq_of_mem_replicate hd

/-- **常值下标族**：`n > 0` 且 `g` 恒为 `c₀` 时，`foldSpoke` 作用于 `List.ofFn g` 等于只折一次。 -/
theorem foldSpoke_ofFn_of_const {n : ℕ} (g : Fin n → V → E) (hn : 0 < n) {c₀ : V → E}
    (h : ∀ i, g i = c₀) (s : V → E) :
    foldSpoke G (List.ofFn g) s = foldSpoke G [c₀] s := by
  have hlen : (List.ofFn g).length = n := by simp
  refine foldSpoke_eq_of_forall_eq _ c₀ s ?_ ?_
  · intro hnil
    rw [hnil, List.length_nil] at hlen
    exact (Nat.pos_iff_ne_zero.mp hn) hlen.symm
  · intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact h i

/-- **运行例 `G4`**：三轮重复候选的折叠等于单轮。 -/
theorem demo_G4_foldSpoke_replicate :
    foldSpoke G4 (List.replicate 3 s0G4) s0G4 = foldSpoke G4 [s0G4] s0G4 :=
  foldSpoke_replicate 2 s0G4 s0G4

end DLMST