import DLMST.S4Admissible

/-!
# 第四百八十批：p. 24 输入数据的论文原形——两片森林分解 ⟹ `KidBound`

§4 表面的 `KB : ∀ P E₀, KidBound (blockBatch (DL P E₀))` 此前只有数字形（`roundIn`／`blkIn`
的规模表，`DriverLiteDerived.KidBound`）。论文 p. 24 的原话是**结构**的：

* 每轮的输入 = 旧森林 `Fold` ＋ 本轮新森林 `Fnew`，各至多 `n−1` 条（`n = |P|`）；
* 每个块的输入 = 旧森林 `Fold` ＋ portal 边 `Dset`，`|Dset| ≤ r²n`，`r = 8t³`。

本批给出 `KidBound.ofForests`：把上述结构分解（含派发包含 `hsub`）直接变成 `KidBound`——两张
数字表由 `InputCount.card_roundIn_le`／`card_blkIn_le` **推出**，不再是输入。于是表面上的
`KB` 可以用论文自己的语句兑现（调用方构造 `KidBound.ofForests` 后传入），剩下的唯一输入是
派发包含 `hsub`（B1 的覆盖声明：被派发的轮边 ∈ `U(F)` ∪ 轮输入 ∪ 块输入）。

**边界（诚实）**：这是接口的论文原形化，不是新证明义务；`hsub`（逐轮/逐块的覆盖）与
`Fold`／`Fnew`／`Dset` 的具体取值仍是驱动要产出的数据（本模型不记录逐轮 MSF 调用）。
义务 4 不动。
-/

namespace DLMST

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {P : Finset V} {E₀ : Finset E} {t : ℕ}

namespace DriverLite

/-- **p. 24 输入数据，论文原形**：轮输入 ⊆ `Fold ∪ Fnew i`、块输入 ⊆ `Fold ∪ Dset b`、
`|Fold|`／`|Fnew i| ≤ n−1`、`|Dset b| ≤ r²n`、`r = 8t³`，加上派发包含 `hsub`，给出 `KidBound`。
两张数字表（`2(n−1)` 与 `(n−1)+r²n`）由 `card_roundIn_le`／`card_blkIn_le` 推出。 -/
noncomputable def KidBound.ofForests (R : DriverLite G P E₀ t)
    {roundIn : Fin (t ^ 2) → Finset E} {blkIn : Fin t → Finset E}
    {Fold : Finset E} {Fnew : Fin (t ^ 2) → Finset E} {Dset : Fin t → Finset E} {r : ℕ}
    (hsub : ∀ p : Fin (t ^ 2) × Fin 1,
      R.roundData.inp' p ⊆
        R.roundData.toCall.U ∪ (Finset.univ.biUnion roundIn ∪ Finset.univ.biUnion blkIn))
    (hround : ∀ i, roundIn i ⊆ Fold ∪ Fnew i)
    (hblk : ∀ b, blkIn b ⊆ Fold ∪ Dset b)
    (hFold : Fold.card ≤ P.card - 1) (hFnew : ∀ i, (Fnew i).card ≤ P.card - 1)
    (hD : ∀ b, (Dset b).card ≤ r ^ 2 * P.card)
    (hr : r = 8 * t ^ 3) :
    KidBound R where
  roundIn := roundIn
  blkIn := blkIn
  hsub := hsub
  hround := fun i => card_roundIn_le (hround i) hFold (hFnew i)
  hblk := fun b => by
    rw [← hr]
    exact card_blkIn_le (hblk b) hFold (hD b)

/-- **论文原形的 §3.6 输入计数**：`hsub` ＋ 森林分解直接给出 p. 24 的
`Σ|Eᵢ| ≤ |U(F)| + 2t²(n−1) + t((n−1) + (8t³)²n)`（`RoundData.sum_kidE_le_display_form_of_forests`
逐实例的 `KidBound` 包装）。 -/
theorem KidBound.hrnd_ofForests (R : DriverLite G P E₀ t)
    {roundIn : Fin (t ^ 2) → Finset E} {blkIn : Fin t → Finset E}
    {Fold : Finset E} {Fnew : Fin (t ^ 2) → Finset E} {Dset : Fin t → Finset E} {r : ℕ}
    (hsub : ∀ p : Fin (t ^ 2) × Fin 1,
      R.roundData.inp' p ⊆
        R.roundData.toCall.U ∪ (Finset.univ.biUnion roundIn ∪ Finset.univ.biUnion blkIn))
    (hround : ∀ i, roundIn i ⊆ Fold ∪ Fnew i)
    (hblk : ∀ b, blkIn b ⊆ Fold ∪ Dset b)
    (hFold : Fold.card ≤ P.card - 1) (hFnew : ∀ i, (Fnew i).card ≤ P.card - 1)
    (hD : ∀ b, (Dset b).card ≤ r ^ 2 * P.card)
    (hr : r = 8 * t ^ 3) :
    (∑ i, (R.roundData.toCall.kidE i).card) ≤
      (R.roundData.toCall.U).card + 2 * t ^ 2 * (P.card - 1) +
        t * ((P.card - 1) + (8 * t ^ 3) ^ 2 * P.card) :=
  (KidBound.ofForests R hsub hround hblk hFold hFnew hD hr).hrnd R

end DriverLite

end DLMST
