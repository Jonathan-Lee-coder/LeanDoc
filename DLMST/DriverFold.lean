/-
# 第一百七十五批：真实驱动的块内折叠——冻结批次只更新一次（DriverFold）

第 173/174 批在抽象层证了折叠的不增性与幂等；第 122 批证了真实驱动「块内批次相同 ⟹ 块内辐条相同」
（`DriverCall.history_spoke_frozen`）。本批把三者接到一起，落在真实 `DriverCall` 的历史上：

* `history_spoke_spokeOf` — 驱动的历史辐条就是该轮批次的 `spokeOf`（定义展开级）；
* `foldSpoke_cand_block_of_frozen` — 块内批次冻结时，**候选表**（`spokeTable`）沿该块各轮的折叠
  等价于只折一次；
* `foldSpoke_history_block_of_frozen` — 同一结论落到 `R.history.spoke` 上（该块各轮的历史辐条向量）；
* `callPar2_fold_block` — `t = 2` 见证 `callPar2`（批次恒为 `univ`）的块内折叠运行例。

诚实口径：这把「块内冻结」从 122 的逐轮辐条相等升级为 173/174 的折叠语言——冻结块在折叠视角下
只是**一次**更新。它仍不声称论文的组合更新/解冻规则（§3.4 过程侧、一般 Lemma 3.7）已形式化；
`historyOfTable` 的逐轮辐条仍是逐轮独立读批次，而非由折叠产生——那正是仍未写的算法过程。B1/B2 不变。
-/
import DLMST.SpokeIdem
import DLMST.SmallInstance

namespace DLMST

set_option linter.unusedSectionVars false

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  [Nonempty E] {G : WGraph V E} {t : ℕ} {P : Finset V} {E₀ : Finset E}

/-- 驱动的历史辐条就是该轮批次的 `spokeOf`（定义展开级）。 -/
theorem history_spoke_spokeOf (R : DriverCall G P E₀ t) (b i : Fin t) (v : V) :
    R.history.spoke b i v =
      spokeOf (G := G) (R.B b i) (fun e => e ∉ R.roundData.F) R.quota v := rfl

/-- 驱动的历史辐条向量就是该轮批次的 `spokeTable` 行（定义展开级）。 -/
theorem history_spoke_eq_table (R : DriverCall G P E₀ t) (b i : Fin t) :
    R.history.spoke b i =
      spokeTable (G := G) R.B (fun e => e ∉ R.roundData.F) R.quota b i := rfl

/-- 块内批次相同 ⟹ 该块两轮的历史辐条向量相同（经 `spokeOf` 的批次参数）。 -/
theorem history_spoke_eq_of_batch_eq (R : DriverCall G P E₀ t) (b i j : Fin t)
    (hB : R.B b i = R.B b j) : R.history.spoke b i = R.history.spoke b j := by
  funext v
  show spokeOf (G := G) (R.B b i) (fun e => e ∉ R.roundData.F) R.quota v =
    spokeOf (G := G) (R.B b j) (fun e => e ∉ R.roundData.F) R.quota v
  rw [hB]

/-- **候选表的块内折叠**：块内批次冻结时，该块各轮候选表的折叠等价于只折一次。 -/
theorem foldSpoke_cand_block_of_frozen (R : DriverCall G P E₀ t) (b : Fin t) (ht : 0 < t)
    (hB : ∀ i j, R.B b i = R.B b j) (s : V → E) :
    foldSpoke G (List.ofFn (fun i =>
        spokeTable (G := G) R.B (fun e => e ∉ R.roundData.F) R.quota b i)) s =
      foldSpoke G [spokeTable (G := G) R.B (fun e => e ∉ R.roundData.F) R.quota b
        ⟨0, ht⟩] s := by
  refine foldSpoke_ofFn_of_const (g := fun i =>
    spokeTable (G := G) R.B (fun e => e ∉ R.roundData.F) R.quota b i) ht ?_ s
  intro i
  funext v
  show spokeOf (G := G) (R.B b i) (fun e => e ∉ R.roundData.F) R.quota v =
    spokeOf (G := G) (R.B b ⟨0, ht⟩) (fun e => e ∉ R.roundData.F) R.quota v
  rw [hB i ⟨0, ht⟩]

/-- **历史辐条的块内折叠**：块内批次冻结时，该块各轮历史辐条向量的折叠等价于只折一次。 -/
theorem foldSpoke_history_block_of_frozen (R : DriverCall G P E₀ t) (b : Fin t) (ht : 0 < t)
    (hB : ∀ i j, R.B b i = R.B b j) (s : V → E) :
    foldSpoke G (List.ofFn (fun i => R.history.spoke b i)) s =
      foldSpoke G [R.history.spoke b ⟨0, ht⟩] s := by
  refine foldSpoke_ofFn_of_const (g := fun i => R.history.spoke b i) ht ?_ s
  intro i
  exact history_spoke_eq_of_batch_eq R b i ⟨0, ht⟩ (hB i ⟨0, ht⟩)

end DLMST

namespace DLMST

namespace DriverFoldDemo

/-- **运行例**：`t = 2` 见证 `callPar2`（批次恒为 `univ`）的块内折叠 = 单次更新。 -/
theorem callPar2_fold_block (b : Fin 2) (s : Fin 2 → Fin 5) :
    foldSpoke DriverWitness.Gpar
        (List.ofFn (fun i => DriverWitness.callPar2.history.spoke b i)) s =
      foldSpoke DriverWitness.Gpar
        [DriverWitness.callPar2.history.spoke b ⟨0, by norm_num⟩] s :=
  foldSpoke_history_block_of_frozen (G := DriverWitness.Gpar) DriverWitness.callPar2 b
    (by norm_num) (fun _ _ => rfl) s

end DriverFoldDemo

end DLMST