import DLMST.SectTrace
import DLMST.ScanUF

/-!
# 第四百七十二批：扫描轨迹的 `S`-一致性与 `S` 口径代价界（SectScanTrace）

边界（ii）收紧（`log₂ → log*`）的最后一块拼装：把第 471 批的轨迹层 `S` 口径账
接到**真实扫描轨迹** `scanTrace` 上。

* **`LTrace.trans_good`**：两段一致轨迹的接连仍一致；
* **`scanStepT_good`**：一步扫描（两次查找＋至多一次合并）在 `PInv S` 与
  两端点 `∈ S` 下产出一致轨迹；
* **`scanTrace_good`**：整串扫描（每条边两端点 `∈ S`）产出一致轨迹——
  这正是 `BudgetP` 的 `hends` 假设；
* **`scanTrace_cost_le_logStar_S`**：
  `(scanTrace G L es).2.cost ≤ 4|S|(log*|S|+1) + (scanTrace G L es).2.len·(2log*|S|+3)`。

与第 434 批 `scanTrace_cost_le_S`（`≤ 4|es| + |S|·log₂|S|`，经 `scanTrace_len_le`
折算）**并列可取小**；两者都只是实现层选择，论文原样层（§2–§4）不依赖它。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

open Classical

namespace Session

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Type*} [Fintype E] [DecidableEq E]

/-! ## 1. 轨迹接连保持 `S`-一致性 -/

/-- 两段一致轨迹的接连仍一致。 -/
theorem LTrace.trans_good : ∀ {L L' L'' : LSS V} (t₁ : LTrace L L') (t₂ : LTrace L' L'')
    {S : Finset V}, t₁.good S → t₂.good S → (LTrace.trans t₁ t₂).good S
  | _, _, _, .nil L, _, _, _, h₂ => h₂
  | _, _, _, .finds L l rest, t₂, S, h₁, h₂ => by
    show (LTrace.finds L l (LTrace.trans rest t₂)).good S
    exact ⟨h₁.1, h₁.2.1, LTrace.trans_good rest t₂ h₁.2.2 h₂⟩
  | _, _, _, .links L a b ha hb hab hle hcard rest, t₂, S, h₁, h₂ => by
    show (LTrace.links L a b ha hb hab hle hcard (LTrace.trans rest t₂)).good S
    exact ⟨h₁.1, LTrace.trans_good rest t₂ h₁.2 h₂⟩

/-! ## 2. 一步扫描产出一致轨迹 -/

/-- 一步扫描产出一致轨迹（`PInv S` ＋ 两端点在 `S`）。 -/
theorem scanStepT_good (G : WGraph V E) (L : LSS V) (e : E) {S : Finset V}
    (hS : PInv S L) (hs : G.src e ∈ S) (hd : G.dst e ∈ S) :
    (scanStepT G L e).2.good S := by
  have hrun : PInv S (scanL1 G L e) := by
    show PInv S (L.runFind [G.src e, G.dst e])
    apply hS.runFind
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hs
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact hd
      · exact absurd hx'' List.not_mem_nil
  have hl : ∀ x ∈ [G.src e, G.dst e], x ∈ S := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hs
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact hd
      · exact absurd hx'' List.not_mem_nil
  unfold scanStepT
  by_cases hc : scanA G L e = scanB G L e
  · rw [dif_pos hc]
    exact ⟨hS, hl, hrun⟩
  · rw [dif_neg hc]
    have hA : scanA G L e ∈ S := rootO_mem_of_closed (scanL1 G L e).acf hrun.f_closed hs
    have hB : scanB G L e ∈ S := rootO_mem_of_closed (scanL1 G L e).acf hrun.f_closed hd
    by_cases hle : (scanL1 G L e).sz (scanB G L e) ≤ (scanL1 G L e).sz (scanA G L e)
    · rw [dif_pos hle]
      exact ⟨hS, hl, hrun,
        hrun.link hA hB (scanHa G L e) (scanHb G L e) hc hle (scanHcard G L e hc)⟩
    · rw [dif_neg hle]
      exact ⟨hS, hl, hrun,
        hrun.link hB hA (scanHb G L e) (scanHa G L e) (Ne.symm hc)
          (Nat.le_of_not_le hle) (scanHcardSwap G L e hc)⟩

/-! ## 3. 整串扫描产出一致轨迹 -/

/-- 整串扫描产出一致轨迹（每条边两端点在 `S`，即 `BudgetP` 的 `hends`）。 -/
theorem scanTrace_good (G : WGraph V E) (L : LSS V) {S : Finset V} :
    ∀ (es : List E), PInv S L → (∀ e ∈ es, G.src e ∈ S ∧ G.dst e ∈ S) →
      (scanTrace G L es).2.good S
  | [], hS, _ => hS
  | e :: es, hS, he => by
    show (LTrace.trans (scanStepT G L e).2 (scanTrace G (scanStepT G L e).1 es).2).good S
    refine LTrace.trans_good _ _
      (scanStepT_good G L e hS (he e List.mem_cons_self).1
        (he e List.mem_cons_self).2) ?_
    exact scanTrace_good G (scanStepT G L e).1 es
      (hS.scanStep G (he e List.mem_cons_self).1 (he e List.mem_cons_self).2)
      (fun f hf => he f (List.mem_cons_of_mem e hf))

/-! ## 4. 扫描轨迹的 `S` 口径代价界 -/

/-- **扫描轨迹 `S` 口径代价界**：与第 434 批的 `log₂` 形式并列取小。 -/
theorem scanTrace_cost_le_logStar_S (G : WGraph V E) (L : LSS V) (es : List E)
    {S : Finset V} (hS : PInv S L) (he : ∀ e ∈ es, G.src e ∈ S ∧ G.dst e ∈ S) :
    (scanTrace G L es).2.cost
      ≤ 4 * S.card * (lgStar S.card + 1)
        + (scanTrace G L es).2.len * (2 * lgStar S.card + 3) :=
  LTrace.cost_le_logStar_S _ (scanTrace_good G L es hS he)

/-! ## 5. 非空实例（`Fin 2` 单边图） -/

/-- `Fin 2` 上的单边自环图。 -/
def demoG : WGraph (Fin 2) (Fin 1) where
  endpoints := fun _ => ((0 : Fin 2), (0 : Fin 2))
  weight := fun _ => 0

/-- 单边扫描轨迹一致。 -/
theorem demo_scanTrace_good :
    (scanTrace demoG (initLSS (V := Fin 2)) [(0 : Fin 1)]).2.good Finset.univ :=
  scanTrace_good demoG _ [(0 : Fin 1)] (PInv.univ _)
    (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)

/-- 单边扫描轨迹的 `S` 口径代价界（`S = univ`）。 -/
theorem demo_scanTrace_cost :
    (scanTrace demoG (initLSS (V := Fin 2)) [(0 : Fin 1)]).2.cost
      ≤ 4 * (Finset.univ : Finset (Fin 2)).card *
          (lgStar (Finset.univ : Finset (Fin 2)).card + 1)
        + (scanTrace demoG (initLSS (V := Fin 2)) [(0 : Fin 1)]).2.len *
            (2 * lgStar (Finset.univ : Finset (Fin 2)).card + 3) :=
  scanTrace_cost_le_logStar_S demoG _ [(0 : Fin 1)] (PInv.univ _)
    (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)

/-! ## 6. 驱动级「取小」接线：与 `scan_cost_le_P` 并列的 `log*` 版 -/

namespace DriverLite

variable [LinearOrder E] [Nonempty E] {G : WGraph V E} {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- **每份调用的 `P`-账单（`log*` 版）**：与 `scan_cost_le_P`
（`≤ 4|E₀| + |P|·log₂|P|`）并列，二者取小；`cost ≤ 4|P|(log*|P|+1) + 3|E₀|(2log*|P|+3)`。 -/
theorem scan_cost_le_P_logStar (R : DriverLite G P E₀ t) :
    (scanTrace G (initLSS (V := V)) R.flat).2.cost
      ≤ 4 * P.card * (lgStar P.card + 1) + 3 * E₀.card * (2 * lgStar P.card + 3) := by
  have h := scanTrace_cost_le_logStar_S (S := P) G (initLSS (V := V)) R.flat
    (PInv.init P) (fun e he => R.flat_ends he)
  have hlen : (scanTrace G (initLSS (V := V)) R.flat).2.len ≤ 3 * E₀.card := by
    have h0 := scanTrace_len_le G (initLSS (V := V)) R.flat
    rw [R.flat_length] at h0
    exact h0
  have hmono : (scanTrace G (initLSS (V := V)) R.flat).2.len * (2 * lgStar P.card + 3)
      ≤ 3 * E₀.card * (2 * lgStar P.card + 3) :=
    Nat.mul_le_mul_right _ hlen
  calc (scanTrace G (initLSS (V := V)) R.flat).2.cost
      ≤ 4 * P.card * (lgStar P.card + 1)
          + (scanTrace G (initLSS (V := V)) R.flat).2.len * (2 * lgStar P.card + 3) := h
    _ ≤ 4 * P.card * (lgStar P.card + 1) + 3 * E₀.card * (2 * lgStar P.card + 3) :=
        Nat.add_le_add_left hmono _

end DriverLite

end Session

end DLMST
